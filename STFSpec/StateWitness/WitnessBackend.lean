/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Commit.Decoder
import STFSpec.Commit.IncrementalRoot
import STFSpec.Commit.Lookup
import STFSpec.Commit.Set
import STFSpec.State.PreState
import STFSpec.State.Structural
import STFSpec.StateCommit.Account
import STFSpec.StateCommit.AccountDecode
import STFSpec.StateCommit.Storage
import STFSpec.StateCommit.StorageDecode
import STFSpec.StateWitness.CodeDB

/-!
# Witness trie reads and replay

Library `EthStateWitness`. Account and storage reads share one success-only memo of
secured tries. The address table records the storage roots of successful account reads.
The private provider carries both tables in pure `StateM`. Replay prepares the
storage roots before freshly acquiring the parent mutation trie. Finalization applies
explicit writes to the supplied account trie and commits its root. Replay composes
these steps around implicit rewrites in a supplied eligible order.
Spec guidance: `STFSpec/informal/modules/EthStateWitness.md` W2–W4, W6, W10 and §7.
-/

namespace STFSpec.StateWitness.WitnessBackend

open STFSpec.Base STFSpec.Commit STFSpec.Hash STFSpec.State
open STFSpec.StateCommit (decodeAccountLeaf decodeStorageLeaf encodeStorage)

/-- The fixed context of every read: the caller's hash constants and the witness node
database. -/
private structure ReadContext where
  /-- The caller-acquired hash constants (F20). -/
  consts : HashConsts
  /-- The node database built from the witness state. -/
  nodes : NodeDB

/-- The success-only read memo, keyed by trie root (F6). -/
private abbrev ReadMemo := Std.HashMap Hash32 IncrementalMPT

section

variable (ctx : ReadContext)
local notation "EMPTY_TRIE_ROOT" => ctx.consts.emptyTrieRoot

/-- Decode the secured trie at `root` from the node database, with no memo. EELS also passes
`default=b""`, which reads never consult.
EELS `src/ethereum/forks/amsterdam/witness_state.py:87–93` at the pin. -/
private def freshReadTrie (root : Hash32) : Except TrieError IncrementalMPT :=
  Id.run (decodeWitnessToMpt EMPTY_TRIE_ROOT ctx.nodes root true)

end

/-- Reuse a cached trie or insert the complete result of a successful decode.
EELS `src/ethereum/forks/amsterdam/witness_state.py:83–94` at the pin. -/
private def acquireReadTrie (ctx : ReadContext) (root : Hash32) :
    StateM ReadMemo (Except TrieError IncrementalMPT) := fun memo ↦
  match memo[root]? with
  | some trie => (.ok trie, memo)
  | none =>
    match freshReadTrie ctx root with
    | .error problem => (.error problem, memo)
    | .ok trie => (.ok trie, memo.insert root trie)

/-- Separate acquisition and reached-path failures until the caller adapts them. -/
private abbrev ReadPathResult := Except TrieError (Except TrieError (Option ByteArray))

/-- Hash the key and walk the path after acquiring the trie.
EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:366–402` at the pin. -/
private def readTriePath (ctx : ReadContext) (root : Hash32) (key : ByteArray) :
    StateM ReadMemo ReadPathResult := do
  match ← acquireReadTrie ctx root with
  | .error problem => return .error problem
  | .ok trie =>
    let digest ← KeccakQuery.keccak key
    return .ok (lookup trie.root (bytesToNibbleList digest.toBytes.toByteArray))

/-- Every memo entry is the successful fresh decode of its root. -/
private def ReadMemo.Sound (ctx : ReadContext) (memo : ReadMemo) : Prop :=
  ∀ root trie, memo[root]? = some trie → freshReadTrie ctx root = .ok trie

/-- On a hit, `acquireReadTrie` returns the stored trie and keeps the memo. On a miss it
decodes the root, keeps the memo after a failure and inserts the trie after a success. -/
private theorem acquireReadTrie_run (ctx : ReadContext) (root : Hash32) (memo : ReadMemo) :
    (acquireReadTrie ctx root).run memo =
      match memo[root]? with
      | some trie => (.ok trie, memo)
      | none =>
        match freshReadTrie ctx root with
        | .error problem => (.error problem, memo)
        | .ok trie => (.ok trie, memo.insert root trie) := rfl

/-- The empty memo is sound. -/
private theorem ReadMemo.empty_sound (ctx : ReadContext) : ReadMemo.Sound ctx ∅ := by
  intro root trie stored
  simp at stored

/-- Inserting the successful fresh decode of `root` into a sound memo keeps it sound. -/
private theorem ReadMemo.insert_sound (ctx : ReadContext) (memo : ReadMemo) (root : Hash32)
    (trie : IncrementalMPT) (sound : ReadMemo.Sound ctx memo)
    (fresh : freshReadTrie ctx root = .ok trie) : ReadMemo.Sound ctx (memo.insert root trie) := by
  intro other actual stored
  have lookup : (memo.insert root trie)[other]? =
      if root = other then some trie else memo[other]? := by
    simpa only [beq_iff_eq] using
      (Std.HashMap.getElem?_insert (m := memo) (k := root) (a := other) (v := trie))
  rw [lookup] at stored
  by_cases same : root = other
  · subst other
    replace stored := Option.some.inj (by simpa only [ite_true] using stored)
    cases stored
    exact fresh
  · exact sound _ _ (by simpa only [ite_eq_right same] using stored)

/-- From a sound memo, `acquireReadTrie` returns the fresh decode of `root` and leaves a sound
memo. -/
private theorem acquireReadTrie_correct (ctx : ReadContext) (root : Hash32) (memo : ReadMemo)
    (sound : ReadMemo.Sound ctx memo) :
    let result := (acquireReadTrie ctx root).run memo
    result.1 = freshReadTrie ctx root ∧ ReadMemo.Sound ctx result.2 := by
  rw [acquireReadTrie_run]
  cases stored : memo[root]? with
  | some trie => exact ⟨(sound root trie stored).symm, sound⟩
  | none =>
    cases obtained : freshReadTrie ctx root with
    | error _ => exact ⟨rfl, sound⟩
    | ok trie => exact ⟨rfl, ReadMemo.insert_sound ctx memo root trie sound obtained⟩

/-- `readTriePath` acquires the trie, then looks up the hashed key in it. An acquisition
failure returns with the reached memo. -/
private theorem readTriePath_run (ctx : ReadContext) (root : Hash32) (key : ByteArray)
    (memo : ReadMemo) :
    (readTriePath ctx root key).run memo =
      let (reply, reached) := (acquireReadTrie ctx root).run memo
      (reply.map fun trie ↦
        lookup trie.root
          (bytesToNibbleList (Id.run (KeccakQuery.keccak key)).toBytes.toByteArray),
        reached) := by
  rw [readTriePath, StateT.run_bind]
  generalize equation : (acquireReadTrie ctx root).run memo = observed
  obtain ⟨reply, reached⟩ := observed
  cases reply <;> rfl

/-- From a sound memo, `readTriePath` returns the lookup of the hashed `key` in the fresh
decode of `root`, or its decode error, and leaves a sound memo. -/
private theorem readTriePath_correct (ctx : ReadContext) (root : Hash32) (key : ByteArray)
    (memo : ReadMemo) (sound : ReadMemo.Sound ctx memo) :
    let result := (readTriePath ctx root key).run memo
    result.1 = (freshReadTrie ctx root).map (fun trie ↦
      lookup trie.root
        (bytesToNibbleList (Id.run (KeccakQuery.keccak key)).toBytes.toByteArray)) ∧
      ReadMemo.Sound ctx result.2 := by
  rw [readTriePath_run]
  have agrees := acquireReadTrie_correct ctx root memo sound
  generalize equation : (acquireReadTrie ctx root).run memo = observed at agrees ⊢
  cases observed with
  | mk result reached =>
    exact ⟨congrArg (fun reply : Except TrieError IncrementalMPT ↦ reply.map
      (fun trie ↦ lookup trie.root
        (bytesToNibbleList (Id.run (KeccakQuery.keccak key)).toBytes.toByteArray))) agrees.1,
      agrees.2⟩

/-- On a memo miss, a failed decode of `root` returns its error and keeps the memo. -/
private theorem readTriePath_failed_acquisition (ctx : ReadContext) (root : Hash32)
    (key : ByteArray) (memo : ReadMemo) (problem : TrieError)
    (cold : memo[root]? = none) (failure : freshReadTrie ctx root = .error problem) :
    (readTriePath ctx root key).run memo = (.error problem, memo) := by
  rw [readTriePath_run]
  simp only [acquireReadTrie_run, cold, failure, Except.map]

/-- On a memo miss, a successful decode of `root` is inserted into the memo. -/
private theorem readTriePath_keeps_cold_success (ctx : ReadContext) (root : Hash32)
    (key : ByteArray) (memo : ReadMemo) (trie : IncrementalMPT)
    (cold : memo[root]? = none) (fresh : freshReadTrie ctx root = .ok trie) :
    ((readTriePath ctx root key).run memo).2 = memo.insert root trie := by
  rw [readTriePath_run]
  simp only [acquireReadTrie_run, cold, fresh]

/-- Storage roots recorded by successful account reads. -/
private abbrev AddressRoots := Std.HashMap Address Hash32

/-- Project the reached trie error. The malformed payload carries the requested root (Q145). -/
private def trieReadError (requestedRoot : Hash32) : TrieError → WitnessError
  | .missingRoot missing => .missing (.node missing)
  | .unresolved child => .unresolved child
  | .malformed _ => .malformed (.node requestedRoot)

/-- The result of one account read: a witness error or the optional account. -/
private abbrev AccountRead := Except WitnessError (Option Account)

/-- Finish an account read from its reached path. A path error maps through
`trieReadError` at the parent root. An absent path records the empty trie root, a decoded
leaf records its storage root, and a leaf decode error leaves the table unchanged. -/
private def finishAccountRead (consts : HashConsts) (parent : Hash32) (address : Address)
    (roots : AddressRoots) (path : ReadPathResult) : AccountRead × AddressRoots :=
  match path with
  | .error problem | .ok (.error problem) =>
    (.error (trieReadError parent problem), roots)
  | .ok (.ok none) => (.ok none, roots.insert address consts.emptyTrieRoot)
  | .ok (.ok (some leaf)) =>
    match decodeAccountLeaf consts leaf with
    | .error problem => (.error problem, roots)
    | .ok (account, storageRoot) => (.ok (some account), roots.insert address storageRoot)

/-- Read the account through the parent state root. Record its storage root or the empty
root on absence. EELS `src/ethereum/forks/amsterdam/witness_state.py:96–110` at the pin. -/
private def readAccount (ctx : ReadContext) (parent : Hash32) (address : Address)
    (roots : AddressRoots) : StateM ReadMemo (AccountRead × AddressRoots) := do
  let path ← readTriePath ctx parent address.toBytes.toByteArray
  return finishAccountRead ctx.consts parent address roots path

/-- Finish a storage read from its reached path. A path error maps through `trieReadError`
at the selected root, an absent path gives zero and a present leaf is decoded. -/
private def finishStorageRead (root : Hash32) (path : ReadPathResult) : Except WitnessError U256 :=
  match path with
  | .error problem | .ok (.error problem) => .error (trieReadError root problem)
  | .ok (.ok none) => .ok U256.zero
  | .ok (.ok (some leaf)) => decodeStorageLeaf leaf

/-- Read a storage slot under a selected storage root. The empty trie root returns zero
before any trie acquisition. EELS
`src/ethereum/forks/amsterdam/witness_state.py:121–127` at the pin. -/
private def readStorageAtRoot (ctx : ReadContext) (root : Hash32) (slot : Bytes32) :
    StateM ReadMemo (Except WitnessError U256) := do
  if root = ctx.consts.emptyTrieRoot then return .ok U256.zero
  let path ← readTriePath ctx root slot.toBytes.toByteArray
  return finishStorageRead root path

/-- Meet the account prerequisite before reading storage on an address-table miss.
EELS `src/ethereum/forks/amsterdam/witness_state.py:112–127` at the pin. -/
private def readStorage (ctx : ReadContext) (parent : Hash32) (address : Address)
    (slot : Bytes32) (roots : AddressRoots) :
    StateM ReadMemo (Except WitnessError U256 × AddressRoots) := do
  match roots[address]? with
  | some root => return (← readStorageAtRoot ctx root slot, roots)
  | none =>
    let (observed, reached) ← readAccount ctx parent address roots
    match observed with
    | .error problem => return (.error problem, reached)
    | .ok _ =>
      let root := reached[address]?.getD ctx.consts.emptyTrieRoot
      return (← readStorageAtRoot ctx root slot, reached)

/-- Finish the reached account path with its complete memo. -/
private theorem readAccount_run (ctx : ReadContext) (parent : Hash32) (address : Address)
    (roots : AddressRoots) (memo : ReadMemo) :
    (readAccount ctx parent address roots).run memo =
      let (path, reached) := (readTriePath ctx parent address.toBytes.toByteArray).run memo
      (finishAccountRead ctx.consts parent address roots path, reached) := by
  rw [readAccount, StateT.run_bind]
  generalize equation : (readTriePath ctx parent address.toBytes.toByteArray).run memo = observed
  cases observed
  rfl

/-- Empty storage returns zero with the original trie memo. -/
private theorem readStorage_empty (ctx : ReadContext) (slot : Bytes32) (memo : ReadMemo) :
    (readStorageAtRoot ctx ctx.consts.emptyTrieRoot slot).run memo = (.ok U256.zero, memo) := by
  simp only [readStorageAtRoot, ↓reduceIte, StateT.run_pure]
  rfl

/-- Forward a failed account prerequisite with its reached tables. -/
private theorem readStorage_forwards_account_failure (ctx : ReadContext) (parent : Hash32)
    (address : Address) (slot : Bytes32) (roots updated : AddressRoots)
    (memo reached : ReadMemo) (absent : roots[address]? = none) (problem : WitnessError)
    (failed :
      (readAccount ctx parent address roots).run memo = ((.error problem, updated), reached)) :
    (readStorage ctx parent address slot roots).run memo =
      ((.error problem, updated), reached) := by
  unfold readStorage
  simp only [absent, StateT.run_bind, failed]
  rfl

/-- The two read tables in one concrete witness execution (F6). -/
private structure ProviderReadCache where
  /-- Storage roots recorded by successful account reads. -/
  addresses : AddressRoots
  /-- Secured tries recorded by successful acquisitions. -/
  tries : ReadMemo

/-- The startup cache of a witness execution: an empty address table and an empty trie
memo. -/
private def ProviderReadCache.empty : ProviderReadCache := ⟨∅, ∅⟩

/-- The initial address table has no bindings and the initial trie memo is sound. -/
private theorem ProviderReadCache.empty_sound (ctx : ReadContext) :
    (∀ address : Address, ProviderReadCache.empty.addresses[address]? = none) ∧
      ReadMemo.Sound ctx ProviderReadCache.empty.tries := by
  refine ⟨?_, ReadMemo.empty_sound ctx⟩
  intro address
  simp [ProviderReadCache.empty]

/-- A state root action over the complete block diff, run in the provider's cache monad.
The caller supplies it. -/
private abbrev RootProvider := BlockDiff → StateM ProviderReadCache (Except WitnessError Hash32)

private def readCachedAccount (ctx : ReadContext) (parent : Hash32) (address : Address) :
    StateM ProviderReadCache AccountRead := fun cache ↦
  let ((observed, addresses), tries) :=
    (readAccount ctx parent address cache.addresses).run cache.tries
  (observed, ⟨addresses, tries⟩)

/-- Install the witness reads in the existing `PreState` fields and forward the supplied
root action. EELS `src/ethereum/forks/amsterdam/witness_state.py:75–81,96–137` at the pin. -/
private def cachedProvider (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) : PreState (StateM ProviderReadCache) :=
  { getAccount? := readCachedAccount ctx parent
    getStorage := fun address slot cache ↦
      let ((observed, addresses), tries) :=
        (readStorage ctx parent address slot cache.addresses).run cache.tries
      (observed, ⟨addresses, tries⟩)
    getCode := fun digest cache ↦ (codes.getCode ctx.consts digest, cache)
    stateRoot := root }

/-- Running the account field on a cache runs `readAccount` on its address table and trie
memo and returns the reader's complete result with both reached tables. -/
private theorem cachedProvider_getAccount_run (ctx : ReadContext) (parent : Hash32)
    (codes : CodeDB) (root : RootProvider) (address : Address) (cache : ProviderReadCache) :
    ((cachedProvider ctx parent codes root).getAccount? address).run cache =
      let ((observed, addresses), tries) :=
        (readAccount ctx parent address cache.addresses).run cache.tries
      (observed, ⟨addresses, tries⟩) := rfl

/-- Running the storage field on a cache runs `readStorage` on its address table and trie
memo and returns the reader's complete result with both reached tables. -/
private theorem cachedProvider_getStorage_run (ctx : ReadContext) (parent : Hash32)
    (codes : CodeDB) (root : RootProvider) (address : Address) (slot : Bytes32)
    (cache : ProviderReadCache) :
    ((cachedProvider ctx parent codes root).getStorage address slot).run cache =
      let ((observed, addresses), tries) :=
        (readStorage ctx parent address slot cache.addresses).run cache.tries
      (observed, ⟨addresses, tries⟩) := rfl

/-- Running the code field on a cache returns `CodeDB.getCode` with the caller's
constants and leaves the cache unchanged. -/
private theorem cachedProvider_getCode_run (ctx : ReadContext) (parent : Hash32)
    (codes : CodeDB) (root : RootProvider) (digest : Hash32) (cache : ProviderReadCache) :
    ((cachedProvider ctx parent codes root).getCode digest).run cache =
      (codes.getCode ctx.consts digest, cache) := rfl

/-- The root field is the supplied root action. -/
private theorem cachedProvider_stateRoot (ctx : ReadContext) (parent : Hash32)
    (codes : CodeDB) (root : RootProvider) :
    (cachedProvider ctx parent codes root).stateRoot = root :=
  rfl

/-! W6 steps 1 and 2. B1 supplies storage order, Q145 owns the account
prerequisite and Q146 owns the fresh replay acquisitions.
EELS `src/ethereum/forks/amsterdam/witness_state.py:139–178` at the pin. -/

private inductive PreparationFailure where
  | prerequisite (address : Address) (error : WitnessError)
  | storageAcquisition (address : Address) (requestedRoot : Hash32) (error : WitnessError)
  | storageWrite (address : Address) (requestedRoot : Hash32) (slot : Bytes32) (error : TrieError)
  | parentAcquisition (requestedRoot : Hash32) (error : WitnessError)

private structure OrderedStoragePatch where
  address : Address
  cleared : Bool
  slots : List (Bytes32 × U256)

private def selectedStorageSlots (patch : Std.ExtTreeMap Bytes32 U256) (order : List Bytes32) :
    List (Bytes32 × U256) :=
  order.filterMap fun slot ↦ patch[slot]?.map (slot, ·)

private def orderedSlots (patch : Std.ExtTreeMap Bytes32 U256) (order : List Bytes32) :
    List (Bytes32 × U256) :=
  let (writes, deletes) := (selectedStorageSlots patch order).partition fun entry ↦ entry.2 != U256.zero
  writes ++ deletes

private def materializeStoragePatches (diff : BlockDiff) (order : List Address) :
    List OrderedStoragePatch :=
  order.filterMap fun address ↦
    diff.storageChanges[address]?.map fun patch ↦
      ⟨address, decide (address ∈ diff.storageClears),
        orderedSlots patch (diff.storageSlotOrder[address]?.getD [])⟩

private def chooseStorageReplayRoot (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cleared : Bool) : StateM ProviderReadCache (Except WitnessError Hash32) :=
  fun cache ↦
    if cleared then (.ok ctx.consts.emptyTrieRoot, cache)
    else match cache.addresses[address]? with
      | some root => (.ok root, cache)
      | none =>
        let (observed, reached) := (readCachedAccount ctx parent address).run cache
        (observed.map fun _ ↦ reached.addresses[address]?.getD ctx.consts.emptyTrieRoot, reached)

/-- Use the fresh secured decoder and the Q146 requested-root projection. -/
private def acquireReplayTrie (ctx : ReadContext) (requestedRoot : Hash32) :
    Except WitnessError IncrementalMPT :=
  (freshReadTrie ctx requestedRoot).mapError (trieReadError requestedRoot)

private def replayStorageEdits (emptyRoot : Hash32) (address : Address) (requestedRoot : Hash32) :
    IncrementalMPT → List (Bytes32 × U256) → Except PreparationFailure Hash32
  | current, [] => .ok (mptRoot (m := Id) emptyRoot current)
  | current, (slot, word) :: later =>
    let value := if word == U256.zero then none else some (encodeStorage word)
    match mptSet (m := Id) current slot.toBytes.toByteArray value with
    | .error problem => .error (.storageWrite address requestedRoot slot problem)
    | .ok next => replayStorageEdits emptyRoot address requestedRoot next later

private def replayStoragePatch (ctx : ReadContext) (parent : Hash32) (patch : OrderedStoragePatch) :
    StateM ProviderReadCache (Except PreparationFailure Hash32) := fun cache ↦
  match (chooseStorageReplayRoot ctx parent patch.address patch.cleared).run cache with
  | (.error problem, reached) => (.error (.prerequisite patch.address problem), reached)
  | (.ok requested, reached) =>
    match acquireReplayTrie ctx requested with
    | .error problem => (.error (.storageAcquisition patch.address requested problem), reached)
    | .ok trie => (replayStorageEdits ctx.consts.emptyTrieRoot patch.address requested trie patch.slots,
        reached)

private abbrev ComputedStorageRoots := Std.ExtTreeMap Address Hash32

private def replayOrderedStorage (ctx : ReadContext) (parent : Hash32) :
    List OrderedStoragePatch → ComputedStorageRoots →
      StateM ProviderReadCache (Except PreparationFailure ComputedStorageRoots)
  | [], roots => pure (.ok roots)
  | patch :: later, roots => fun cache ↦
    match (replayStoragePatch ctx parent patch).run cache with
    | (.error problem, reached) => (.error problem, reached)
    | (.ok root, reached) => (replayOrderedStorage ctx parent later (roots.insert patch.address root)).run reached

private def replayBlockDiffPrefix (ctx : ReadContext) (parent : Hash32) (diff : BlockDiff) :
    StateM ProviderReadCache (Except PreparationFailure (ComputedStorageRoots × IncrementalMPT)) :=
  fun cache ↦
    match (replayOrderedStorage ctx parent
        (materializeStoragePatches diff diff.storageAddressOrder) ∅).run cache with
    | (.error problem, reached) => (.error problem, reached)
    | (.ok roots, reached) =>
      let acquired := acquireReplayTrie ctx parent
      ((acquired.map (roots, ·)).mapError (.parentAcquisition parent), reached)

private theorem selectedStorageSlots_keys (patch : Std.ExtTreeMap Bytes32 U256)
    (order : List Bytes32) (present : ∀ slot ∈ order, patch[slot]?.isSome = true) :
    (selectedStorageSlots patch order).map Prod.fst = order := by
  induction order with
  | nil => rfl
  | cons slot later ih =>
    have head := present slot List.mem_cons_self
    cases entry : patch[slot]? with
    | none => simp [entry] at head
    | some word =>
      simp only [selectedStorageSlots, List.filterMap_cons, entry, Option.map_some, List.map_cons]
      exact congrArg (slot :: ·) (ih fun key member ↦ present key (List.mem_cons_of_mem slot member))

/-- The two passes retain the order induced by each filter. -/
private theorem orderedSlots_eq (patch : Std.ExtTreeMap Bytes32 U256) (order : List Bytes32) :
    orderedSlots patch order =
      (selectedStorageSlots patch order).filter (fun entry ↦ entry.2 != U256.zero) ++
      (selectedStorageSlots patch order).filter (fun entry ↦ entry.2 == U256.zero) := by
  simp [orderedSlots, List.partition_eq_filter_filter, Function.comp_def, bne]

private theorem materializeStoragePatches_addresses (diff : BlockDiff) (order : List Address)
    (present : ∀ address ∈ order, diff.storageChanges[address]?.isSome = true) :
    (materializeStoragePatches diff order).map OrderedStoragePatch.address = order := by
  induction order with
  | nil => rfl
  | cons address later ih =>
    have head := present address List.mem_cons_self
    cases entry : diff.storageChanges[address]? with
    | none => simp [entry] at head
    | some patch =>
      simp only [materializeStoragePatches, List.filterMap_cons, entry, Option.map_some, List.map_cons]
      exact congrArg (address :: ·)
        (ih fun key member ↦ present key (List.mem_cons_of_mem address member))

private theorem materializeStoragePatches_blockDiff_addresses (model : MathState) (diff : BlockDiff)
    (wellFormed : BlockDiff.WF model diff) :
    (materializeStoragePatches diff diff.storageAddressOrder).map OrderedStoragePatch.address =
      diff.storageAddressOrder :=
  materializeStoragePatches_addresses diff diff.storageAddressOrder
    (fun address listed ↦ ((BlockDiff.wf_iff model diff).mp wellFormed).2.2.1.2 address |>.mp listed)

private theorem selectedStorageSlots_blockDiff_keys (model : MathState) (diff : BlockDiff)
    (wellFormed : BlockDiff.WF model diff) (address : Address) (patch : Std.ExtTreeMap Bytes32 U256)
    (present : diff.storageChanges[address]? = some patch) :
    (selectedStorageSlots patch (diff.storageSlotOrder[address]?.getD [])).map Prod.fst =
      diff.storageSlotOrder[address]?.getD [] :=
  selectedStorageSlots_keys patch _
    (fun slot listed ↦ (((BlockDiff.wf_iff model diff).mp wellFormed).2.2.2 address patch present).2 slot
      |>.mp listed)

private theorem chooseStorageReplayRoot_clear (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cache : ProviderReadCache) :
    (chooseStorageReplayRoot ctx parent address true).run cache = (.ok ctx.consts.emptyTrieRoot, cache) :=
  rfl

private theorem chooseStorageReplayRoot_hit (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cache : ProviderReadCache) (root : Hash32)
    (found : cache.addresses[address]? = some root) :
    (chooseStorageReplayRoot ctx parent address false).run cache = (.ok root, cache) := by
  simp only [chooseStorageReplayRoot, StateT.run, Bool.false_eq_true, ite_false, found]

private theorem chooseStorageReplayRoot_cold (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cache reached : ProviderReadCache) (observed : AccountRead)
    (missing : cache.addresses[address]? = none)
    (read : (readCachedAccount ctx parent address).run cache = (observed, reached)) :
    (chooseStorageReplayRoot ctx parent address false).run cache =
      (observed.map fun _ ↦ reached.addresses[address]?.getD ctx.consts.emptyTrieRoot, reached) := by
  simp only [StateT.run] at read
  simp only [chooseStorageReplayRoot, StateT.run, Bool.false_eq_true, ite_false, missing, read]

private theorem replayStoragePatch_prerequisite_failure (ctx : ReadContext) (parent : Hash32)
    (address : Address) (slots : List (Bytes32 × U256)) (cache reached : ProviderReadCache)
    (problem : WitnessError) (missing : cache.addresses[address]? = none)
    (read : (readCachedAccount ctx parent address).run cache = (.error problem, reached)) :
    (replayStoragePatch ctx parent ⟨address, false, slots⟩).run cache =
      (.error (.prerequisite address problem), reached) := by
  have selected := chooseStorageReplayRoot_cold ctx parent address cache reached (.error problem) missing read
  simp only [StateT.run] at selected
  simp only [replayStoragePatch, StateT.run, selected, Except.map]

private theorem replayStoragePatch_after_selection (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (cache reached : ProviderReadCache) (requested : Hash32)
    (selected : (chooseStorageReplayRoot ctx parent patch.address patch.cleared).run cache =
      (.ok requested, reached)) :
    (replayStoragePatch ctx parent patch).run cache =
      (match decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes requested true with
       | .error problem => .error (.storageAcquisition patch.address requested
           (trieReadError requested problem))
       | .ok trie => replayStorageEdits ctx.consts.emptyTrieRoot patch.address requested trie patch.slots,
       reached) := by
  simp only [StateT.run] at selected
  simp only [replayStoragePatch, StateT.run, selected, acquireReplayTrie, freshReadTrie]
  cases decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes requested true <;> rfl

private theorem replayStoragePatch_empty_slots_acquisition_failure (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cleared : Bool) (cache reached : ProviderReadCache) (requested : Hash32)
    (selected : (chooseStorageReplayRoot ctx parent address cleared).run cache = (.ok requested, reached))
    (problem : TrieError)
    (failed : decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes requested true = .error problem) :
    (replayStoragePatch ctx parent ⟨address, cleared, []⟩).run cache =
      (.error (.storageAcquisition address requested (trieReadError requested problem)), reached) := by
  rw [replayStoragePatch_after_selection ctx parent ⟨address, cleared, []⟩ cache reached requested selected, failed]

private theorem replayStorageEdits_first_failure (emptyRoot : Hash32) (address : Address)
    (requested : Hash32) (trie : IncrementalMPT) (slot : Bytes32) (word : U256)
    (later : List (Bytes32 × U256)) (problem : TrieError)
    (failed : mptSet (m := Id) trie slot.toBytes.toByteArray
      (if word == U256.zero then none else some (encodeStorage word)) = .error problem) :
    replayStorageEdits emptyRoot address requested trie ((slot, word) :: later) =
      .error (.storageWrite address requested slot problem) := by
  rw [replayStorageEdits, failed]

private theorem replayOrderedStorage_first_failure (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (later : List OrderedStoragePatch) (roots : ComputedStorageRoots)
    (cache reached : ProviderReadCache) (problem : PreparationFailure)
    (failed : (replayStoragePatch ctx parent patch).run cache = (.error problem, reached)) :
    (replayOrderedStorage ctx parent (patch :: later) roots).run cache = (.error problem, reached) := by
  simp only [StateT.run] at failed
  simp only [replayOrderedStorage, StateT.run, failed]

private theorem replayBlockDiffPrefix_first_failure (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (cache reached : ProviderReadCache) (problem : PreparationFailure)
    (failed : (replayOrderedStorage ctx parent
      (materializeStoragePatches diff diff.storageAddressOrder) ∅).run cache = (.error problem, reached)) :
    (replayBlockDiffPrefix ctx parent diff).run cache = (.error problem, reached) := by
  simp only [StateT.run] at failed
  simp only [replayBlockDiffPrefix, StateT.run, failed]

private theorem replayBlockDiffPrefix_parent_acquisition (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (cache reached : ProviderReadCache) (roots : ComputedStorageRoots)
    (completed : (replayOrderedStorage ctx parent
      (materializeStoragePatches diff diff.storageAddressOrder) ∅).run cache = (.ok roots, reached)) :
    (replayBlockDiffPrefix ctx parent diff).run cache =
      (match decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes parent true with
       | .error problem => .error (.parentAcquisition parent (trieReadError parent problem))
       | .ok trie => .ok (roots, trie),
       reached) := by
  simp only [StateT.run] at completed
  simp only [replayBlockDiffPrefix, StateT.run, completed, acquireReplayTrie, freshReadTrie]
  cases decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes parent true <;> rfl


/-! W6 steps 4 and 5 use the trie and read tables reached after step 3. -/

private structure ExplicitReplayFailure where
  address : Address
  error : TrieError

private abbrev ExplicitAccountWrite := Address × Option Account

private def orderedAccountWrites (diff : BlockDiff) (order : List Address) :
    List ExplicitAccountWrite :=
  order.filterMap fun address ↦ diff.accountChanges[address]?.map (address, ·)

private theorem orderedAccountWrites_order (diff : BlockDiff) (order : List Address)
    (present : ∀ address ∈ order, diff.accountChanges[address]?.isSome = true) :
    (orderedAccountWrites diff order).map Prod.fst = order := by
  induction order with
  | nil => rfl
  | cons address later ih =>
    have head := present address List.mem_cons_self
    cases entry : diff.accountChanges[address]? with
    | none => simp [entry] at head
    | some change =>
      simp only [orderedAccountWrites, List.filterMap_cons, entry, Option.map_some, List.map_cons]
      exact congrArg (address :: ·)
        (ih fun key member ↦ present key (List.mem_cons_of_mem address member))

private theorem orderedAccountWrites_contains (diff : BlockDiff) (order : List Address)
    (address : Address) (change : Option Account) :
    (address, change) ∈ orderedAccountWrites diff order ↔
      address ∈ order ∧ diff.accountChanges[address]? = some change := by
  simp only [orderedAccountWrites, List.mem_filterMap]
  constructor
  · intro ⟨key, listed, entry⟩
    cases found : diff.accountChanges[key]? with
    | none => simp only [found, Option.map_none, reduceCtorEq] at entry
    | some value =>
      simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at entry
      obtain ⟨rfl, rfl⟩ := entry
      exact ⟨listed, found⟩
  · intro ⟨listed, found⟩
    exact ⟨address, listed, by rw [found, Option.map_some]⟩

private theorem orderedAccountWrites_admitted (model : MathState) (diff : BlockDiff)
    (wellFormed : BlockDiff.WF model diff) :
    (orderedAccountWrites diff diff.accountOrder).map Prod.fst = diff.accountOrder ∧
      ∀ address change, (address, change) ∈ orderedAccountWrites diff diff.accountOrder ↔
        diff.accountChanges[address]? = some change := by
  have domain := ((BlockDiff.wf_iff model diff).mp wellFormed).2.1.2
  refine ⟨orderedAccountWrites_order diff _ (fun address listed ↦ (domain address).mp listed), ?_⟩
  intro address change
  rw [orderedAccountWrites_contains]
  exact ⟨And.right, fun found ↦ ⟨(domain address).mpr (by rw [found]; rfl), found⟩⟩

private def explicitStorageRoot (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address) : Hash32 :=
  match computed[address]? with
  | some root => root
  | none => if address ∈ diff.storageClears then emptyRoot else recorded[address]?.getD emptyRoot

private theorem explicitStorageRoot_computed (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address) (root : Hash32)
    (found : computed[address]? = some root) :
    explicitStorageRoot emptyRoot diff computed recorded address = root := by
  simp only [explicitStorageRoot, found]

private theorem explicitStorageRoot_clear (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address)
    (missing : computed[address]? = none) (cleared : address ∈ diff.storageClears) :
    explicitStorageRoot emptyRoot diff computed recorded address = emptyRoot := by
  simp only [explicitStorageRoot, missing, ite_eq_left cleared]

private theorem explicitStorageRoot_recorded (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address)
    (missing : computed[address]? = none) (uncleared : address ∉ diff.storageClears) :
    explicitStorageRoot emptyRoot diff computed recorded address = recorded[address]?.getD emptyRoot := by
  simp only [explicitStorageRoot, missing, ite_eq_right uncleared]

private def explicitAccountValue (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (entry : ExplicitAccountWrite) :
    Option ByteArray :=
  entry.2.map fun account ↦
    STFSpec.StateCommit.encodeAccount account (explicitStorageRoot emptyRoot diff computed recorded entry.1)

private theorem explicitAccountValue_tombstone (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address) :
    explicitAccountValue emptyRoot diff computed recorded (address, none) = none :=
  rfl

private def setExplicitAccount (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots)
    (current : IncrementalMPT) (entry : ExplicitAccountWrite) :
    Except ExplicitReplayFailure IncrementalMPT :=
  (mptSet (m := Id) current entry.1.toBytes.toByteArray
    (explicitAccountValue emptyRoot diff computed recorded entry)).mapError (⟨entry.1, ·⟩)

/-- Apply explicit account writes, then commit the resulting account trie.
EELS `src/ethereum/forks/amsterdam/witness_state.py:192–202` at the pin. -/
private def replayExplicitAccounts (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots)
    (afterImplicit : IncrementalMPT) (entries : List ExplicitAccountWrite) :
    Except ExplicitReplayFailure Hash32 :=
  (entries.foldlM (setExplicitAccount emptyRoot diff computed recorded) afterImplicit).map
    (mptRoot (m := Id) emptyRoot)

private theorem replayExplicitAccounts_nil (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (current : IncrementalMPT) :
    replayExplicitAccounts emptyRoot diff computed recorded current [] =
      .ok (mptRoot (m := Id) emptyRoot current) :=
  rfl

private theorem replayExplicitAccounts_finished (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (current reached : IncrementalMPT)
    (entries : List ExplicitAccountWrite)
    (completed : entries.foldlM (setExplicitAccount emptyRoot diff computed recorded) current = .ok reached) :
    replayExplicitAccounts emptyRoot diff computed recorded current entries =
      .ok (mptRoot (m := Id) emptyRoot reached) := by
  rw [replayExplicitAccounts, completed]
  rfl

private theorem replayExplicitAccounts_first_failure (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (initial reached : IncrementalMPT)
    (earlier later : List ExplicitAccountWrite) (entry : ExplicitAccountWrite) (problem : TrieError)
    (prefixDone : earlier.foldlM (setExplicitAccount emptyRoot diff computed recorded) initial = .ok reached)
    (failed : mptSet (m := Id) reached entry.1.toBytes.toByteArray
      (explicitAccountValue emptyRoot diff computed recorded entry) = .error problem) :
    replayExplicitAccounts emptyRoot diff computed recorded initial (earlier ++ entry :: later) =
      .error ⟨entry.1, problem⟩ := by
  simp only [replayExplicitAccounts, List.foldlM_append, prefixDone]
  change ((entry :: later).foldlM (setExplicitAccount emptyRoot diff computed recorded) reached).map _ = _
  rw [List.foldlM_cons, setExplicitAccount, failed]
  rfl

private def finalizeBlockDiff (consts : HashConsts) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (afterImplicit : IncrementalMPT) :
    StateM ProviderReadCache (Except ExplicitReplayFailure Hash32) :=
  fun cache ↦
    (replayExplicitAccounts consts.emptyTrieRoot diff computed cache.addresses afterImplicit
      (orderedAccountWrites diff diff.accountOrder), cache)

private theorem finalizeBlockDiff_run (consts : HashConsts) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (afterImplicit : IncrementalMPT) (cache : ProviderReadCache) :
    (finalizeBlockDiff consts diff computed afterImplicit).run cache =
      (replayExplicitAccounts consts.emptyTrieRoot diff computed cache.addresses afterImplicit
        (orderedAccountWrites diff diff.accountOrder), cache) :=
  rfl

private theorem finalizeBlockDiff_preserves_cache (consts : HashConsts) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (afterImplicit : IncrementalMPT) (cache : ProviderReadCache) :
    ((finalizeBlockDiff consts diff computed afterImplicit).run cache).2 = cache :=
  rfl

/-! W6 step 3 and composition on a supplied eligible address order. -/

private inductive ImplicitReplayFailure where
  | originalAccount (address : Address) (error : WitnessError)
  | accountWrite (address : Address) (error : TrieError)

/-- Read the original account before rewriting its storage root.
EELS `src/ethereum/forks/amsterdam/witness_state.py:179–190` at the pin. -/
private def rewriteImplicitAccount (ctx : ReadContext) (parent : Hash32) (computed : ComputedStorageRoots)
    (address : Address) (current : IncrementalMPT) :
    StateM ProviderReadCache (Except ImplicitReplayFailure IncrementalMPT) := fun cache ↦
  let (found, reached) := (readCachedAccount ctx parent address).run cache
  match found with
  | .error problem => (.error (.originalAccount address problem), reached)
  | .ok none => (.ok current, reached)
  | .ok (some account) =>
    let storageRoot := (computed[address]?).getD ctx.consts.emptyTrieRoot
    let encoded := STFSpec.StateCommit.encodeAccount account storageRoot
    ((mptSet (m := Id) current address.toBytes.toByteArray (some encoded)).mapError (.accountWrite address),
      reached)

private def replaySuppliedImplicit (ctx : ReadContext) (parent : Hash32) (computed : ComputedStorageRoots) :
    List Address → IncrementalMPT → StateM ProviderReadCache (Except ImplicitReplayFailure IncrementalMPT)
  | [], current => pure (.ok current)
  | address :: later, current => fun cache ↦
    match (rewriteImplicitAccount ctx parent computed address current).run cache with
    | (.error problem, reached) => (.error problem, reached)
    | (.ok next, reached) => (replaySuppliedImplicit ctx parent computed later next).run reached

private theorem rewriteImplicitAccount_read_failure (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (current : IncrementalMPT)
    (before reached : ProviderReadCache) (problem : WitnessError)
    (failed : (readCachedAccount ctx parent address).run before = (.error problem, reached)) :
    (rewriteImplicitAccount ctx parent computed address current).run before =
      (.error (.originalAccount address problem), reached) := by
  simp only [StateT.run] at failed
  simp only [rewriteImplicitAccount, StateT.run, failed]

private theorem rewriteImplicitAccount_absent (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (current : IncrementalMPT)
    (before reached : ProviderReadCache)
    (absent : (readCachedAccount ctx parent address).run before = (.ok none, reached)) :
    (rewriteImplicitAccount ctx parent computed address current).run before = (.ok current, reached) := by
  simp only [StateT.run] at absent
  simp only [rewriteImplicitAccount, StateT.run, absent]

private theorem rewriteImplicitAccount_present (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (current : IncrementalMPT)
    (before reached : ProviderReadCache) (account : Account)
    (found : (readCachedAccount ctx parent address).run before = (.ok (some account), reached)) :
    (rewriteImplicitAccount ctx parent computed address current).run before =
      ((mptSet (m := Id) current address.toBytes.toByteArray
        (some (STFSpec.StateCommit.encodeAccount account ((computed[address]?).getD ctx.consts.emptyTrieRoot)))).mapError
          (.accountWrite address), reached) := by
  simp only [StateT.run] at found
  simp only [rewriteImplicitAccount, StateT.run, found]

private theorem replaySuppliedImplicit_first_failure (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (later : List Address) (current : IncrementalMPT)
    (before reached : ProviderReadCache) (problem : ImplicitReplayFailure)
    (failed : (rewriteImplicitAccount ctx parent computed address current).run before = (.error problem, reached)) :
    (replaySuppliedImplicit ctx parent computed (address :: later) current).run before =
      (.error problem, reached) := by
  simp only [StateT.run] at failed
  simp only [replaySuppliedImplicit, StateT.run, failed]

private theorem replaySuppliedImplicit_append (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (earlier later : List Address) (current : IncrementalMPT)
    (cache : ProviderReadCache) :
    (replaySuppliedImplicit ctx parent computed (earlier ++ later) current).run cache =
      match (replaySuppliedImplicit ctx parent computed earlier current).run cache with
      | (.error problem, reached) => (.error problem, reached)
      | (.ok changed, reached) => (replaySuppliedImplicit ctx parent computed later changed).run reached := by
  induction earlier generalizing current cache with
  | nil => rfl
  | cons address earlier ih =>
    simp only [List.cons_append, replaySuppliedImplicit, StateT.run]
    cases rewriteImplicitAccount ctx parent computed address current cache with
    | mk observed reached =>
      cases observed with
      | error _ => rfl
      | ok changed => exact ih changed reached

private theorem replaySuppliedImplicit_first_reached_failure (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (earlier later : List Address) (address : Address)
    (current prepared : IncrementalMPT) (entry reached after : ProviderReadCache)
    (problem : ImplicitReplayFailure)
    (earlierDone : (replaySuppliedImplicit ctx parent computed earlier current).run entry = (.ok prepared, reached))
    (failed : (rewriteImplicitAccount ctx parent computed address prepared).run reached = (.error problem, after)) :
    (replaySuppliedImplicit ctx parent computed (earlier ++ address :: later) current).run entry =
      (.error problem, after) := by
  rw [replaySuppliedImplicit_append, earlierDone]
  exact replaySuppliedImplicit_first_failure ctx parent computed address later prepared reached after problem failed

private inductive SuppliedRootReplayFailure where
  | preparation (problem : PreparationFailure)
  | implicitAccount (problem : ImplicitReplayFailure)
  | explicitAccount (problem : ExplicitReplayFailure)

/-- Replay the block diff with the caller's eligible order for the implicit rewrites. -/
private def replaySuppliedRoot (ctx : ReadContext) (parent : Hash32) (diff : BlockDiff)
    (schedule : List Address) : StateM ProviderReadCache (Except SuppliedRootReplayFailure Hash32) := fun cache ↦
  match (replayBlockDiffPrefix ctx parent diff).run cache with
  | (.error problem, reached) => (.error (.preparation problem), reached)
  | (.ok (roots, accounts), reached) =>
    match (replaySuppliedImplicit ctx parent roots schedule accounts).run reached with
    | (.error problem, after) => (.error (.implicitAccount problem), after)
    | (.ok changed, after) =>
      let (final, retained) := (finalizeBlockDiff ctx.consts diff roots changed).run after
      (final.mapError .explicitAccount, retained)

private theorem replaySuppliedRoot_preparation_failure (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (schedule : List Address) (cache reached : ProviderReadCache)
    (problem : PreparationFailure)
    (failed : (replayBlockDiffPrefix ctx parent diff).run cache = (.error problem, reached)) :
    (replaySuppliedRoot ctx parent diff schedule).run cache = (.error (.preparation problem), reached) := by
  simp only [StateT.run] at failed
  simp only [replaySuppliedRoot, StateT.run, failed]

private theorem replaySuppliedRoot_implicit_failure (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (schedule : List Address) (cache reached after : ProviderReadCache)
    (roots : ComputedStorageRoots) (accounts : IncrementalMPT) (problem : ImplicitReplayFailure)
    (prefixDone : (replayBlockDiffPrefix ctx parent diff).run cache = (.ok (roots, accounts), reached))
    (failed : (replaySuppliedImplicit ctx parent roots schedule accounts).run reached = (.error problem, after)) :
    (replaySuppliedRoot ctx parent diff schedule).run cache = (.error (.implicitAccount problem), after) := by
  simp only [StateT.run] at prefixDone failed
  simp only [replaySuppliedRoot, StateT.run, prefixDone, failed]

private theorem replaySuppliedRoot_complete_suffix (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (schedule : List Address) (cache reached after : ProviderReadCache)
    (roots : ComputedStorageRoots) (accounts changed : IncrementalMPT)
    (prefixDone : (replayBlockDiffPrefix ctx parent diff).run cache = (.ok (roots, accounts), reached))
    (implicitDone : (replaySuppliedImplicit ctx parent roots schedule accounts).run reached = (.ok changed, after)) :
    (replaySuppliedRoot ctx parent diff schedule).run cache =
      (((finalizeBlockDiff ctx.consts diff roots changed).run after).1.mapError .explicitAccount, after) := by
  have kept := finalizeBlockDiff_preserves_cache ctx.consts diff roots changed after
  simp only [StateT.run] at prefixDone implicitDone kept
  simp only [replaySuppliedRoot, StateT.run, prefixDone, implicitDone]
  cases observed : finalizeBlockDiff ctx.consts diff roots changed after with
  | mk result retained =>
    rw [observed] at kept
    exact Prod.ext rfl kept

end STFSpec.StateWitness.WitnessBackend
