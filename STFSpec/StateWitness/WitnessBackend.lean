/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Commit.Decoder
import STFSpec.Commit.IncrementalRoot
import STFSpec.Commit.Lookup
import STFSpec.Commit.Set
import STFSpec.State.ModelsLookups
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

/-- An account read result paired with the decoded storage root of a present account. -/
private abbrev AccountReadWithRoot := Except WitnessError (Option (Account × Hash32))

/-- Finish the reached account path and return a present account with its decoded storage root.
Absence records the empty trie root. A read or leaf decode error leaves the table unchanged. -/
private def finishAccountReadWithRoot (consts : HashConsts) (parent : Hash32)
    (address : Address) (roots : AddressRoots) (path : ReadPathResult) :
    AccountReadWithRoot × AddressRoots :=
  match path with
  | .error problem | .ok (.error problem) =>
    (.error (trieReadError parent problem), roots)
  | .ok (.ok none) => (.ok none, roots.insert address consts.emptyTrieRoot)
  | .ok (.ok (some leaf)) =>
    match decodeAccountLeaf consts leaf with
    | .error problem => (.error problem, roots)
    | .ok (account, storageRoot) =>
      (.ok (some (account, storageRoot)), roots.insert address storageRoot)

/-- Finish the account read for the existing account provider field. -/
private def finishAccountRead (consts : HashConsts) (parent : Hash32) (address : Address)
    (roots : AddressRoots) (path : ReadPathResult) : AccountRead × AddressRoots :=
  let (observed, reached) := finishAccountReadWithRoot consts parent address roots path
  (observed.map (Option.map Prod.fst), reached)

/-- The storage root of a returned account, or the empty trie root on absence. -/
private def accountReadStorageRoot (consts : HashConsts) (observed : Option (Account × Hash32)) :
    Hash32 :=
  (observed.map Prod.snd).getD consts.emptyTrieRoot

/-- The returned storage root agrees with the root recorded in the reached table. -/
private theorem finishAccount_readStorageRoot (consts : HashConsts) (parent : Hash32)
    (address : Address) (roots : AddressRoots) (path : ReadPathResult) :
    let (observed, reached) := finishAccountReadWithRoot consts parent address roots path
    observed.map (accountReadStorageRoot consts) =
      (observed.map (Option.map Prod.fst)).map
        (fun _ ↦ reached[address]?.getD consts.emptyTrieRoot) := by
  rcases path with fault | (fault | (_ | leaf))
  · rfl
  · rfl
  · simp [finishAccountReadWithRoot, Except.map, accountReadStorageRoot]
  · cases decoded : decodeAccountLeaf consts leaf with
    | error problem => simp [finishAccountReadWithRoot, decoded, Except.map]
    | ok reached =>
      obtain ⟨account, storage⟩ := reached
      simp [finishAccountReadWithRoot, decoded, Except.map, accountReadStorageRoot]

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

/-- Run `readAccount` on the address table and trie memo of the cache. Return the account read
with both reached tables.
EELS `src/ethereum/forks/amsterdam/witness_state.py:96–110` at the pin. -/
private def readCachedAccount (ctx : ReadContext) (parent : Hash32) (address : Address) :
    StateM ProviderReadCache AccountRead := fun cache ↦
  let ((observed, addresses), tries) :=
    (readAccount ctx parent address cache.addresses).run cache.tries
  (observed, ⟨addresses, tries⟩)

/-- Read the original account with its selected root and keep both reached tables.
EELS `src/ethereum/forks/amsterdam/witness_state.py:96–110` at the pin. -/
private def readCachedAccountWithRoot (ctx : ReadContext) (parent : Hash32) (address : Address) :
    StateM ProviderReadCache AccountReadWithRoot := fun cache ↦
  let (path, tries) := (readTriePath ctx parent address.toBytes.toByteArray).run cache.tries
  let (observed, roots) := finishAccountReadWithRoot ctx.consts parent address cache.addresses path
  (observed, ⟨roots, tries⟩)

/-- Dropping the root gives the existing account read and both reached tables. -/
private theorem readCachedAccountWithRoot_projects (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cache : ProviderReadCache) :
    let enriched := (readCachedAccountWithRoot ctx parent address).run cache
    (enriched.1.map (Option.map Prod.fst), enriched.2) =
      (readCachedAccount ctx parent address).run cache := by
  dsimp only
  unfold readCachedAccountWithRoot readCachedAccount
  simp only [StateT.run]
  have reached := readAccount_run ctx parent address cache.addresses cache.tries
  simp only [StateT.run] at reached
  rw [reached]
  generalize readTriePath ctx parent address.toBytes.toByteArray cache.tries = selection
  rcases selection with ⟨path, tries⟩
  cases finished : finishAccountReadWithRoot ctx.consts parent address cache.addresses path with
  | mk observed roots => simp only [finishAccountRead, finished]

/-- The returned root equals the root that the existing read records, with the same tables. -/
private theorem readCachedAccountWithRoot_selectedRoot (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cache : ProviderReadCache) :
    let enriched := (readCachedAccountWithRoot ctx parent address).run cache
    let thin := (readCachedAccount ctx parent address).run cache
    (enriched.1.map (accountReadStorageRoot ctx.consts), enriched.2) =
      (thin.1.map (fun _ ↦ thin.2.addresses[address]?.getD ctx.consts.emptyTrieRoot), thin.2) := by
  dsimp only
  unfold readCachedAccountWithRoot readCachedAccount
  simp only [StateT.run]
  have reached := readAccount_run ctx parent address cache.addresses cache.tries
  simp only [StateT.run] at reached
  rw [reached]
  generalize readTriePath ctx parent address.toBytes.toByteArray cache.tries = selection
  rcases selection with ⟨path, tries⟩
  have agreement := finishAccount_readStorageRoot ctx.consts parent address cache.addresses path
  cases finished : finishAccountReadWithRoot ctx.consts parent address cache.addresses path with
  | mk observed roots =>
    simp only [finishAccountRead, finished]
    exact Prod.ext (by simpa only [finished] using agreement) rfl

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

/-! Fixed-context account and storage read memo laws. -/

/-- Acquire the trie at `root` afresh and look up the hashed `key` in it. -/
private def freshTriePath (ctx : ReadContext) (root : Hash32) (key : ByteArray) :
    ReadPathResult :=
  (freshReadTrie ctx root).map (fun trie ↦
    lookup trie.root (bytesToNibbleList (Id.run (KeccakQuery.keccak key)).toBytes.toByteArray))

/-- Read `address` in the parent trie with a fresh path and an empty address table. Return
the account result and the reached address table. -/
private def freshAccountRead (ctx : ReadContext) (parent : Hash32) (address : Address) :
    AccountRead × AddressRoots :=
  finishAccountRead (ReadContext.consts ctx) parent address ∅
    (freshTriePath ctx parent address.toBytes.toByteArray)

/-- Each remembered storage root equals the root that a fresh account read of the same
address records. -/
private def AddressRoots.Sound (ctx : ReadContext) (parent : Hash32) (roots : AddressRoots) :
    Prop :=
  ∀ address root, roots[address]? = some root →
    (freshAccountRead ctx parent address).2[address]? = some root

/-- The address table agrees with fresh account reads and the trie memo agrees with fresh
acquisitions in the same fixed context. -/
private def ProviderReadCache.Sound (ctx : ReadContext) (parent : Hash32)
    (cache : ProviderReadCache) : Prop :=
  AddressRoots.Sound ctx parent (ProviderReadCache.addresses cache) ∧
  ReadMemo.Sound ctx (ProviderReadCache.tries cache)

/-- The empty provider cache is sound. -/
private theorem providerReadCache_empty_sound (ctx : ReadContext) (parent : Hash32) :
    ProviderReadCache.Sound ctx parent ProviderReadCache.empty := by
  obtain ⟨addresses, tries⟩ := ProviderReadCache.empty_sound ctx
  refine ⟨?_, tries⟩
  intro address root found
  rw [addresses] at found
  cases found

/-- Finishing an account read leaves the entries of other addresses unchanged. -/
private theorem finishAccount_keepsBinding (consts : HashConsts) (parent : Hash32)
    (address selected : Address) (roots : AddressRoots) (path : ReadPathResult)
    (different : selected ≠ address) :
    (finishAccountRead consts parent address roots path).2[selected]? = roots[selected]? := by
  unfold finishAccountRead finishAccountReadWithRoot
  rcases path with fault | (fault | (_ | leaf))
  · rfl
  · rfl
  · simp [Std.HashMap.getElem?_insert, Ne.symm different]
  · cases decoded : decodeAccountLeaf consts leaf with
    | error problem => simp [decoded]
    | ok reached =>
      obtain ⟨account, storage⟩ := reached
      simp [decoded, Std.HashMap.getElem?_insert, Ne.symm different]

/-- The entry of the read address is the one recorded from an empty table, or the existing
entry when that read records none. -/
private theorem finishAccount_selectedBinding (consts : HashConsts) (parent : Hash32)
    (address : Address) (roots : AddressRoots) (path : ReadPathResult) :
    (finishAccountRead consts parent address roots path).2[address]? =
    ((finishAccountRead consts parent address ∅ path).2[address]?).or roots[address]? := by
  unfold finishAccountRead finishAccountReadWithRoot
  rcases path with fault | (fault | (_ | leaf))
  · simp
  · simp
  · simp
  · cases decoded : decodeAccountLeaf consts leaf with
    | error problem => simp [decoded]
    | ok reached =>
      obtain ⟨account, storage⟩ := reached
      simp [decoded]

/-- Finishing an account read on the fresh path keeps the address table sound. -/
private theorem cachedRoot_afterAccount (ctx : ReadContext) (parent : Hash32)
    (address : Address) (roots : AddressRoots) (sound : AddressRoots.Sound ctx parent roots) :
    AddressRoots.Sound ctx parent
      (finishAccountRead (ReadContext.consts ctx) parent address roots
        (freshTriePath ctx parent address.toBytes.toByteArray)).2 := by
  intro selected root observed
  by_cases same : selected = address
  · subst selected
    rw [finishAccount_selectedBinding] at observed
    change ((freshAccountRead ctx parent address).2[address]?).or roots[address]? =
      some root at observed
    cases binding : (freshAccountRead ctx parent address).2[address]? with
    | none =>
      rw [binding] at observed
      exact binding.symm.trans (sound _ _ observed)
    | some answer =>
      rw [binding] at observed
      change some answer = some root at observed
      exact observed
  · rw [finishAccount_keepsBinding _ _ _ _ _ _ same] at observed
    exact sound _ _ observed

/-- `readAccount` keeps the address table and the trie memo sound. -/
private theorem readAccount_sound (ctx : ReadContext) (parent : Hash32) (address : Address)
    (roots : AddressRoots) (tries : ReadMemo)
    (addresses : AddressRoots.Sound ctx parent roots) (sound : ReadMemo.Sound ctx tries) :
    let reached := (readAccount ctx parent address roots).run tries
    AddressRoots.Sound ctx parent reached.1.2 ∧ ReadMemo.Sound ctx reached.2 := by
  rw [readAccount_run]
  have correct := readTriePath_correct ctx parent address.toBytes.toByteArray tries sound
  generalize eq : (readTriePath ctx parent address.toBytes.toByteArray).run tries = reached
    at correct ⊢
  obtain ⟨path, memo⟩ := reached
  have reachedPath : path = freshTriePath ctx parent address.toBytes.toByteArray := correct.1
  exact ⟨reachedPath.symm ▸ cachedRoot_afterAccount ctx parent address roots addresses,
    correct.2⟩

/-- `readStorageAtRoot` keeps the trie memo sound. -/
private theorem readStorageAtRoot_sound (ctx : ReadContext) (root : Hash32) (slot : Bytes32)
    (tries : ReadMemo) (sound : ReadMemo.Sound ctx tries) :
    ReadMemo.Sound ctx ((readStorageAtRoot ctx root slot).run tries).2 := by
  unfold readStorageAtRoot
  split
  · exact sound
  · rw [StateT.run_bind]
    exact (readTriePath_correct ctx root slot.toBytes.toByteArray tries sound).2

/-- `readStorage` keeps the address table and the trie memo sound. -/
private theorem readStorage_sound (ctx : ReadContext) (parent : Hash32) (address : Address)
    (slot : Bytes32) (roots : AddressRoots) (tries : ReadMemo)
    (addresses : AddressRoots.Sound ctx parent roots) (sound : ReadMemo.Sound ctx tries) :
    let reached := (readStorage ctx parent address slot roots).run tries
    AddressRoots.Sound ctx parent reached.1.2 ∧ ReadMemo.Sound ctx reached.2 := by
  unfold readStorage
  split
  · rename_i root found
    rw [StateT.run_bind]
    exact ⟨addresses, readStorageAtRoot_sound ctx root slot tries sound⟩
  · rw [StateT.run_bind]
    have afterAccount := readAccount_sound ctx parent address roots tries addresses sound
    generalize read : (readAccount ctx parent address roots).run tries = reached
      at afterAccount ⊢
    obtain ⟨⟨outcome, reachedRoots⟩, reachedTries⟩ := reached
    cases outcome with
    | error problem => exact afterAccount
    | ok account =>
      exact ⟨afterAccount.1, readStorageAtRoot_sound ctx
        (reachedRoots[address]?.getD (ReadContext.consts ctx).emptyTrieRoot) slot reachedTries
        afterAccount.2⟩

/-- A provider account read keeps a sound cache sound. -/
private theorem providerAccount_sound (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) (address : Address) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent
      (((cachedProvider ctx parent codes root).getAccount? address).run cache).2 := by
  rw [cachedProvider_getAccount_run]
  exact readAccount_sound ctx parent address (ProviderReadCache.addresses cache)
    (ProviderReadCache.tries cache) sound.1 sound.2

/-- A provider storage read keeps a sound cache sound. -/
private theorem providerStorage_sound (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) (address : Address) (slot : Bytes32) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent
      (((cachedProvider ctx parent codes root).getStorage address slot).run cache).2 := by
  rw [cachedProvider_getStorage_run]
  exact readStorage_sound ctx parent address slot (ProviderReadCache.addresses cache)
    (ProviderReadCache.tries cache) sound.1 sound.2

/-- A provider code read leaves the cache unchanged, so a sound cache stays sound. -/
private theorem providerCode_sound (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) (hash : Hash32) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent
      (((cachedProvider ctx parent codes root).getCode hash).run cache).2 :=
  sound

/-- The account result of `finishAccountRead` does not depend on the address table. -/
private theorem finishAccount_result (consts : HashConsts) (parent : Hash32)
    (address : Address) (roots : AddressRoots) (path : ReadPathResult) :
    (finishAccountRead consts parent address roots path).1 =
      (finishAccountRead consts parent address ∅ path).1 := by
  unfold finishAccountRead finishAccountReadWithRoot
  rcases path with fault | (fault | (_ | leaf))
  · rfl
  · rfl
  · rfl
  · cases decoded : decodeAccountLeaf consts leaf with
    | error problem => simp [decoded]
    | ok reached =>
      obtain ⟨account, storage⟩ := reached
      simp [decoded]

/-- A failed account read from an empty table records no entry for its address. -/
private theorem finishAccount_failure_binding (consts : HashConsts) (parent : Hash32)
    (address : Address) (path : ReadPathResult) (problem : WitnessError)
    (failed : (finishAccountRead consts parent address ∅ path).1 = .error problem) :
    (finishAccountRead consts parent address ∅ path).2[address]? = none := by
  unfold finishAccountRead finishAccountReadWithRoot
  unfold finishAccountRead finishAccountReadWithRoot at failed
  rcases path with fault | (fault | (_ | leaf))
  · simp
  · simp
  · cases failed
  · cases decoded : decodeAccountLeaf consts leaf with
    | error failure => simp [decoded]
    | ok reached =>
      obtain ⟨account, storage⟩ := reached
      simp only [decoded] at failed
      cases failed

/-- From a sound trie memo, `readAccount` returns the fresh account result. The entry of the
read address is the fresh one, or the existing entry when the fresh read records none. -/
private theorem readAccount_result (ctx : ReadContext) (parent : Hash32) (address : Address)
    (roots : AddressRoots) (tries : ReadMemo) (sound : ReadMemo.Sound ctx tries) :
    let reached := (readAccount ctx parent address roots).run tries
    reached.1.1 = (freshAccountRead ctx parent address).1 ∧
    reached.1.2[address]? =
      ((freshAccountRead ctx parent address).2[address]?).or roots[address]? := by
  rw [readAccount_run]
  have correct := readTriePath_correct ctx parent address.toBytes.toByteArray tries sound
  generalize eq : (readTriePath ctx parent address.toBytes.toByteArray).run tries = reached
    at correct ⊢
  obtain ⟨path, memo⟩ := reached
  have reachedPath : path = freshTriePath ctx parent address.toBytes.toByteArray := correct.1
  subst path
  exact ⟨finishAccount_result _ _ _ _ _, finishAccount_selectedBinding _ _ _ _ _⟩

/-- Read `slot` under the storage `root` with a fresh trie acquisition. The empty root
gives zero without an acquisition. -/
private def storageAt (ctx : ReadContext) (root : Hash32) (slot : Bytes32) :
    Except WitnessError U256 :=
  if root = (ReadContext.consts ctx).emptyTrieRoot then .ok U256.zero
  else finishStorageRead root (freshTriePath ctx root slot.toBytes.toByteArray)

/-- From a sound trie memo, `readStorageAtRoot` returns the fresh storage result. -/
private theorem storageAt_correct (ctx : ReadContext) (root : Hash32) (slot : Bytes32)
    (tries : ReadMemo) (sound : ReadMemo.Sound ctx tries) :
    ((readStorageAtRoot ctx root slot).run tries).1 = storageAt ctx root slot := by
  unfold storageAt
  unfold readStorageAtRoot
  split
  · rfl
  · rw [StateT.run_bind]
    have agrees := (readTriePath_correct ctx root slot.toBytes.toByteArray tries sound).1
    change finishStorageRead root _ = finishStorageRead root _
    rw [agrees]
    rfl

/-- Read `slot` of `address` with a fresh account read followed by a fresh storage read
under the recorded root. A failed account read is returned unchanged. -/
private def coldStorage (ctx : ReadContext) (parent : Hash32) (address : Address)
    (slot : Bytes32) : Except WitnessError U256 :=
  let observed := freshAccountRead ctx parent address
  match observed.1 with
  | .error problem => .error problem
  | .ok _ =>
    storageAt ctx (observed.2[address]?.getD (ReadContext.consts ctx).emptyTrieRoot) slot

/-- From a sound address table and trie memo, `readStorage` returns the fresh storage
result, on an address-table hit and on a miss. -/
private theorem readStorage_result (ctx : ReadContext) (parent : Hash32) (address : Address)
    (slot : Bytes32) (roots : AddressRoots) (tries : ReadMemo)
    (addresses : AddressRoots.Sound ctx parent roots) (sound : ReadMemo.Sound ctx tries) :
    ((readStorage ctx parent address slot roots).run tries).1.1 =
      coldStorage ctx parent address slot := by
  unfold readStorage
  split
  · rename_i root stored
    rw [StateT.run_bind]
    change ((readStorageAtRoot ctx root slot).run tries).1 = _
    rw [storageAt_correct ctx root slot tries sound]
    have agrees := addresses address root stored
    unfold coldStorage
    cases read : (freshAccountRead ctx parent address).1 with
    | error problem =>
      have missing := finishAccount_failure_binding (ReadContext.consts ctx)
        parent address (freshTriePath ctx parent address.toBytes.toByteArray) problem read
      change ((freshAccountRead ctx parent address).2[address]?) = none at missing
      rw [agrees] at missing
      cases missing
    | ok account =>
      simp only [read, agrees, Option.getD_some]
  · rename_i absent
    rw [StateT.run_bind]
    have result := readAccount_result ctx parent address roots tries sound
    have soundness := readAccount_sound ctx parent address roots tries addresses sound
    generalize entered : (readAccount ctx parent address roots).run tries = reached
      at result soundness ⊢
    obtain ⟨⟨answer, reachedRoots⟩, reachedTries⟩ := reached
    have same := result.1
    have binding := result.2
    unfold coldStorage
    dsimp only
    change answer = (freshAccountRead ctx parent address).1 at same
    rw [← same]
    cases answer with
    | error problem => rfl
    | ok account =>
      change ((readStorageAtRoot ctx
        (reachedRoots[address]?.getD (ReadContext.consts ctx).emptyTrieRoot) slot).run
          reachedTries).1 = _
      rw [storageAt_correct _ _ _ _ soundness.2]
      change reachedRoots[address]? =
        ((freshAccountRead ctx parent address).2[address]?).or roots[address]? at binding
      rw [absent, Option.or_none] at binding
      rw [binding]

/-- From a sound cache, a provider storage read returns the fresh storage result. -/
private theorem providerStorage_result (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) (address : Address) (slot : Bytes32) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    (((cachedProvider ctx parent codes root).getStorage address slot).run cache).1 =
      coldStorage ctx parent address slot := by
  rw [cachedProvider_getStorage_run]
  exact readStorage_result ctx parent address slot (ProviderReadCache.addresses cache)
    (ProviderReadCache.tries cache) sound.1 sound.2

/-- From a sound cache, a provider account read returns the fresh account result. -/
private theorem providerAccount_result (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) (address : Address) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    (((cachedProvider ctx parent codes root).getAccount? address).run cache).1 =
      (freshAccountRead ctx parent address).1 := by
  rw [cachedProvider_getAccount_run]
  exact (readAccount_result ctx parent address (ProviderReadCache.addresses cache)
    (ProviderReadCache.tries cache) sound.2).1

/-- A finite sequence of reads. Each next request can depend on the complete previous reply. -/
private inductive ReadProgram (α : Type) where
  | done (value : α)
  | account (address : Address) (next : Except WitnessError (Option Account) → ReadProgram α)
  | storage (address : Address) (slot : Bytes32) (next : Except WitnessError U256 → ReadProgram α)
  | code (digest : Hash32) (next : Except WitnessError ByteArray → ReadProgram α)

/-- One read request and its complete reply. -/
private inductive ReadObservation where
  | account (address : Address) (answer : Except WitnessError (Option Account))
  | storage (address : Address) (slot : Bytes32) (answer : Except WitnessError U256)
  | code (digest : Hash32) (answer : Except WitnessError ByteArray)

/-- `previous` holds earlier observations, newest first. Make the same requests as `program`
and return those observations and each new request with its reply, all in request order. -/
private def recordReads {α : Type} (previous : List ReadObservation) :
    ReadProgram α → ReadProgram (α × List ReadObservation)
  | .done value => .done (value, previous.reverse)
  | .account address next =>
    .account address (fun answer ↦
      recordReads (.account address answer :: previous) (next answer))
  | .storage address slot next =>
    .storage address slot (fun answer ↦
      recordReads (.storage address slot answer :: previous) (next answer))
  | .code digest next =>
    .code digest (fun answer ↦ recordReads (.code digest answer :: previous) (next answer))

/-- Make the same requests as `program` and also return every request with its reply in
request order. -/
private def withReadObservations {α : Type} (program : ReadProgram α) :
    ReadProgram (α × List ReadObservation) :=
  recordReads [] program

/-- Answer each request of `program` with the cached provider, threading the cache. -/
private def runCached {α : Type} (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) : ReadProgram α → StateM ProviderReadCache α
  | .done value => pure value
  | .account address next => do
    let answer ← (cachedProvider ctx parent codes root).getAccount? address
    runCached ctx parent codes root (next answer)
  | .storage address slot next => do
    let answer ← (cachedProvider ctx parent codes root).getStorage address slot
    runCached ctx parent codes root (next answer)
  | .code digest next => do
    let answer ← (cachedProvider ctx parent codes root).getCode digest
    runCached ctx parent codes root (next answer)

/-- Answer each request of `program` with a fresh read and no cache. -/
private def runFresh {α : Type} (ctx : ReadContext) (parent : Hash32) (codes : CodeDB) :
    ReadProgram α → α
  | .done value => value
  | .account address next =>
    runFresh ctx parent codes (next (freshAccountRead ctx parent address).1)
  | .storage address slot next =>
    runFresh ctx parent codes (next (coldStorage ctx parent address slot))
  | .code digest next =>
    runFresh ctx parent codes (next (codes.getCode (ReadContext.consts ctx) digest))

/-- Starting with a sound cache, the cached program returns the fresh result and leaves a sound
cache. -/
private theorem exactReadProgram {α : Type} (ctx : ReadContext) (parent : Hash32)
    (codes : CodeDB) (root : RootProvider) (program : ReadProgram α) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    let reached := (runCached ctx parent codes root program).run cache
    reached.1 = runFresh ctx parent codes program ∧
      ProviderReadCache.Sound ctx parent reached.2 := by
  induction program generalizing cache with
  | done value => exact ⟨rfl, sound⟩
  | account address next ih =>
    let reached := ((cachedProvider ctx parent codes root).getAccount? address).run cache
    have agrees := providerAccount_result ctx parent codes root address cache sound
    have preserved := providerAccount_sound ctx parent codes root address cache sound
    change reached.1 = (freshAccountRead ctx parent address).1 at agrees
    change ProviderReadCache.Sound ctx parent reached.2 at preserved
    simp only [runCached, runFresh, StateT.run_bind]
    rw [← agrees]
    exact ih reached.1 reached.2 preserved
  | storage address slot next ih =>
    let reached := ((cachedProvider ctx parent codes root).getStorage address slot).run cache
    have agrees := providerStorage_result ctx parent codes root address slot cache sound
    have preserved := providerStorage_sound ctx parent codes root address slot cache sound
    change reached.1 = coldStorage ctx parent address slot at agrees
    change ProviderReadCache.Sound ctx parent reached.2 at preserved
    simp only [runCached, runFresh, StateT.run_bind]
    rw [← agrees]
    exact ih reached.1 reached.2 preserved
  | code digest next ih =>
    have exactCode := cachedProvider_getCode_run ctx parent codes root digest cache
    simp only [runCached, runFresh, StateT.run_bind, exactCode]
    exact ih _ cache sound

/-- From an empty cache, the cached program returns the fresh result and leaves a sound
cache. -/
private theorem exactReadProgram_fromEmpty {α : Type} (ctx : ReadContext) (parent : Hash32)
    (codes : CodeDB) (root : RootProvider) (program : ReadProgram α) :
    let reached := (runCached ctx parent codes root program).run ProviderReadCache.empty
    reached.1 = runFresh ctx parent codes program ∧
      ProviderReadCache.Sound ctx parent reached.2 :=
  exactReadProgram ctx parent codes root program ProviderReadCache.empty
    (providerReadCache_empty_sound ctx parent)

/-- From an empty cache, the cached program and the fresh program agree on the result and all
ordered replies. -/
private theorem exactReadObservations_fromEmpty {α : Type} (ctx : ReadContext)
    (parent : Hash32) (codes : CodeDB) (root : RootProvider) (program : ReadProgram α) :
    let traced := withReadObservations program
    let reached := (runCached ctx parent codes root traced).run ProviderReadCache.empty
    reached.1 = runFresh ctx parent codes traced ∧
      ProviderReadCache.Sound ctx parent reached.2 :=
  exactReadProgram_fromEmpty ctx parent codes root (withReadObservations program)

/-- The fresh witness reads as a `PreState Id`, with the supplied root action. -/
private def freshReadView (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : BlockDiff → Id (Except WitnessError Hash32)) : PreState Id where
  getAccount? address := (freshAccountRead ctx parent address).1
  getStorage address slot := coldStorage ctx parent address slot
  getCode digest := codes.getCode ctx.consts digest
  stateRoot := root

/-- The reads of `model` as a `PreState Id`, with a missing-code error when `model` has no
code for the digest. -/
private def mathematicalReadView (consts : HashConsts) (model : MathState)
    (root : BlockDiff → Id (Except WitnessError Hash32)) : PreState Id where
  getAccount? address := .ok (model.account? address)
  getStorage address slot := .ok (model.storageAt address slot)
  getCode digest :=
    match model.code? consts digest with
    | some bytes => .ok bytes
    | none => .error (.missing (.code digest))
  stateRoot := root

/-- Answer each request of the program from `provider`. -/
private def runFullReads {α : Type} (provider : PreState Id) : ReadProgram α → α
  | .done value => value
  | .account address next => runFullReads provider (next (provider.getAccount? address).run)
  | .storage address slot next =>
    runFullReads provider (next (provider.getStorage address slot).run)
  | .code digest next => runFullReads provider (next (provider.getCode digest).run)

/-- Every fresh witness read that the program reaches succeeds. -/
private def freshReadsSucceed {α : Type} (ctx : ReadContext) (parent : Hash32) (codes : CodeDB) :
    ReadProgram α → Prop
  | .done _ => True
  | .account address next =>
    ∃ value, (freshAccountRead ctx parent address).1 = .ok value ∧
      freshReadsSucceed ctx parent codes (next (.ok value))
  | .storage address slot next =>
    ∃ value, coldStorage ctx parent address slot = .ok value ∧
      freshReadsSucceed ctx parent codes (next (.ok value))
  | .code digest next =>
    ∃ value, codes.getCode ctx.consts digest = .ok value ∧
      freshReadsSucceed ctx parent codes (next (.ok value))

/-- Every fresh witness read that the program reaches succeeds, and `model` gives the same
value. -/
private def freshReachedReadsAgree {α : Type} (ctx : ReadContext) (parent : Hash32)
    (codes : CodeDB) (model : MathState) : ReadProgram α → Prop
  | .done _ => True
  | .account address next =>
    ∃ value, (freshAccountRead ctx parent address).1 = .ok value ∧
      model.account? address = value ∧
      freshReachedReadsAgree ctx parent codes model (next (.ok value))
  | .storage address slot next =>
    ∃ value, coldStorage ctx parent address slot = .ok value ∧
      model.storageAt address slot = value ∧
      freshReachedReadsAgree ctx parent codes model (next (.ok value))
  | .code digest next =>
    ∃ value, codes.getCode ctx.consts digest = .ok value ∧
      model.code? ctx.consts digest = some value ∧
      freshReachedReadsAgree ctx parent codes model (next (.ok value))

/-- Success-only `ModelsLookups` and success of every reached read give the agreement
premise. -/
private theorem freshReachedReadsAgree_of_model {α : Type} (ctx : ReadContext) (parent : Hash32)
    (codes : CodeDB) (model : MathState)
    (referenceRoot : BlockDiff → Id (Except WitnessError Hash32))
    (program : ReadProgram α)
    (agreement : ModelsLookups ctx.consts (freshReadView ctx parent codes referenceRoot) model)
    (complete : freshReadsSucceed ctx parent codes program) :
    freshReachedReadsAgree ctx parent codes model program := by
  induction program with
  | done _ => trivial
  | account address next ih =>
    obtain ⟨value, answer, rest⟩ := complete
    exact ⟨value, answer, agreement.1 _ _ answer, ih (.ok value) rest⟩
  | storage address slot next ih =>
    obtain ⟨value, answer, rest⟩ := complete
    exact ⟨value, answer, agreement.2.1 _ _ _ answer, ih (.ok value) rest⟩
  | code digest next ih =>
    obtain ⟨value, answer, rest⟩ := complete
    exact ⟨value, answer, agreement.2.2 _ _ answer, ih (.ok value) rest⟩

/-- Success-only agreement on selected reads is sufficient for the full backend to
follow the witness program and return its complete ordered observations. -/
private theorem fullRead_observations_of_reached {α : Type} (ctx : ReadContext)
    (parent : Hash32) (codes : CodeDB) (model : MathState)
    (referenceRoot : BlockDiff → Id (Except WitnessError Hash32))
    (program : ReadProgram α)
    (agreement : freshReachedReadsAgree ctx parent codes model program)
    (previous : List ReadObservation) :
    runFullReads (mathematicalReadView ctx.consts model referenceRoot)
        (recordReads previous program) =
      runFresh ctx parent codes (recordReads previous program) := by
  induction program generalizing previous with
  | done _ => rfl
  | account address next ih =>
    obtain ⟨value, answer, visible, rest⟩ := agreement
    have provider :
        (mathematicalReadView ctx.consts model referenceRoot).getAccount? address = .ok value := by
      change Except.ok (model.account? address) = .ok value
      rw [visible]
    simp only [recordReads, runFullReads, runFresh]
    rw [answer, provider]
    exact ih (.ok value) rest (.account address (.ok value) :: previous)
  | storage address slot next ih =>
    obtain ⟨value, answer, visible, rest⟩ := agreement
    have provider :
        (mathematicalReadView ctx.consts model referenceRoot).getStorage address slot =
          .ok value := by
      change Except.ok (model.storageAt address slot) = .ok value
      rw [visible]
    simp only [recordReads, runFullReads, runFresh]
    rw [answer, provider]
    exact ih (.ok value) rest (.storage address slot (.ok value) :: previous)
  | code digest next ih =>
    obtain ⟨value, answer, visible, rest⟩ := agreement
    have provider :
        (mathematicalReadView ctx.consts model referenceRoot).getCode digest = .ok value := by
      change (match model.code? ctx.consts digest with
        | some bytes => Except.ok bytes
        | none => Except.error (WitnessError.missing (.code digest))) = .ok value
      rw [visible]
    simp only [recordReads, runFullReads, runFresh]
    rw [answer, provider]
    exact ih (.ok value) rest (.code digest (.ok value) :: previous)

/-- The successful dependent read trace agrees with the full backend at any
sound entry cache. The reached cache satisfies the existing soundness predicate. -/
private theorem fullCachedRead_observations_of_reached {α : Type} (ctx : ReadContext)
    (parent : Hash32) (codes : CodeDB) (root : RootProvider) (model : MathState)
    (referenceRoot : BlockDiff → Id (Except WitnessError Hash32))
    (program : ReadProgram α)
    (cache : ProviderReadCache) (sound : ProviderReadCache.Sound ctx parent cache)
    (agreement : freshReachedReadsAgree ctx parent codes model program) :
    let traced := withReadObservations program
    let reached := (runCached ctx parent codes root traced).run cache
    reached.1 = runFullReads (mathematicalReadView ctx.consts model referenceRoot) traced ∧
      ProviderReadCache.Sound ctx parent reached.2 := by
  have observed :=
    exactReadProgram ctx parent codes root (withReadObservations program) cache sound
  have same :=
    fullRead_observations_of_reached ctx parent codes model referenceRoot program agreement []
  exact ⟨observed.1.trans same.symm, observed.2⟩

/-- From a sound entry cache, success-only `ModelsLookups` and success of every reached read
make the cached trace agree with the mathematical view and keep the reached cache sound. -/
private theorem fullCachedRead_observations_of_success {α : Type} (ctx : ReadContext)
    (parent : Hash32) (codes : CodeDB) (root : RootProvider) (model : MathState)
    (referenceRoot : BlockDiff → Id (Except WitnessError Hash32))
    (program : ReadProgram α)
    (cache : ProviderReadCache) (sound : ProviderReadCache.Sound ctx parent cache)
    (agreement : ModelsLookups ctx.consts
      (freshReadView ctx parent codes referenceRoot) model)
    (complete : freshReadsSucceed ctx parent codes program) :
    let traced := withReadObservations program
    let reached := (runCached ctx parent codes root traced).run cache
    reached.1 = runFullReads (mathematicalReadView ctx.consts model referenceRoot) traced ∧
      ProviderReadCache.Sound ctx parent reached.2 := by
  exact fullCachedRead_observations_of_reached ctx parent codes root model referenceRoot program
    cache sound
    (freshReachedReadsAgree_of_model ctx parent codes model referenceRoot program agreement
      complete)

/-- The storage root that `cache` records for `address`, if any. -/
private def recordedStorageRoot (cache : ProviderReadCache) (address : Address) :
    Option Hash32 :=
  (ProviderReadCache.addresses cache)[address]?

/-- The storage root that a fresh account read of `address` records, if any. -/
private def freshStorageRoot (ctx : ReadContext) (parent : Hash32) (address : Address) :
    Option Hash32 :=
  (freshAccountRead ctx parent address).2[address]?

/-- Account lookup updates the queried address when the fresh read records a root. -/
private theorem accountReadRecordedRoots (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) (address : Address) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) (key : Address) :
    let provider := cachedProvider ctx parent codes root
    recordedStorageRoot ((provider.getAccount? address).run cache).2 key =
      if key = address then (freshStorageRoot ctx parent key).or (recordedStorageRoot cache key)
      else recordedStorageRoot cache key := by
  dsimp only
  rw [cachedProvider_getAccount_run]
  let addresses := ProviderReadCache.addresses cache
  let tries := ProviderReadCache.tries cache
  have selected := readAccount_result ctx parent address addresses tries sound.2
  have other : ∀ key, key ≠ address →
      ((readAccount ctx parent address addresses).run tries).1.2[key]? = addresses[key]? := by
    intro selectedKey different
    rw [readAccount_run]
    generalize (readTriePath ctx parent address.toBytes.toByteArray).run tries = reached
    obtain ⟨path, acquired⟩ := reached
    exact finishAccount_keepsBinding _ _ _ _ _ _ different
  change recordedStorageRoot (let ((answer, roots), trieMemo) :=
      (readAccount ctx parent address addresses).run tries
    (answer, ProviderReadCache.mk roots trieMemo)).2 key = _
  generalize (readAccount ctx parent address addresses).run tries = reached
    at selected other ⊢
  obtain ⟨⟨answer, reachedAddresses⟩, reachedTries⟩ := reached
  by_cases same : key = address
  · subst key
    rw [ite_eq_left rfl]
    exact selected.2
  · rw [ite_eq_right same]
    exact other key same

/-- An exact opening of the selected account gives the typed result and records the
root supplied in the leaf, or the empty root on absence. Other address entries stay
unchanged and the reached cache stays sound. -/
private theorem accountRead_of_openedLeaf (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) (address : Address) (cache : ProviderReadCache) (model : MathState)
    (storageRoot : Hash32) (sound : ProviderReadCache.Sound ctx parent cache)
    (opened : freshTriePath ctx parent address.toBytes.toByteArray =
      .ok (.ok ((model.account? address).map
        (fun account ↦ STFSpec.StateCommit.encodeAccount account storageRoot))))
    (domain : ∀ account, model.account? address = some account →
      STFSpec.Codec.Rlp.Encodable (.list [STFSpec.Codec.Rlp.ofNat account.nonce,
        STFSpec.Codec.Rlp.ofNat account.balance.toNat, .bytes storageRoot.toBytes.toByteArray,
        .bytes account.codeHash.toBytes.toByteArray])) :
    let reached := ((cachedProvider ctx parent codes root).getAccount? address).run cache
    let expectedRoot :=
      if (model.account? address).isSome then storageRoot else ctx.consts.emptyTrieRoot
    reached.1 = .ok (model.account? address) ∧
      recordedStorageRoot reached.2 address = some expectedRoot ∧
      (∀ key, key ≠ address → recordedStorageRoot reached.2 key = recordedStorageRoot cache key) ∧
      ProviderReadCache.Sound ctx parent reached.2 := by
  have fresh :
      (freshAccountRead ctx parent address).1 = .ok (model.account? address) ∧
      freshStorageRoot ctx parent address =
        some (if (model.account? address).isSome then storageRoot
          else ctx.consts.emptyTrieRoot) := by
    unfold freshStorageRoot freshAccountRead
    rw [opened]
    cases found : model.account? address with
    | none => simp [finishAccountRead, finishAccountReadWithRoot, Except.map]
    | some account =>
      have decoded := STFSpec.StateCommit.decodeAccountLeaf_encodeAccount ctx.consts account
        storageRoot (domain account found)
      simp [finishAccountRead, finishAccountReadWithRoot, Except.map, decoded]
  refine ⟨(providerAccount_result ctx parent codes root address cache sound).trans fresh.1, ?_, ?_,
    providerAccount_sound ctx parent codes root address cache sound⟩
  · have selected := accountReadRecordedRoots ctx parent codes root address cache sound address
    rw [ite_eq_left rfl, fresh.2, Option.some_or] at selected
    exact selected
  · intro key other
    simpa only [ite_eq_right other] using
      accountReadRecordedRoots ctx parent codes root address cache sound key

/-- Storage lookup records the same account root. On a hit, cache soundness
identifies the recorded root with the fresh account read. -/
private theorem storageReadRecordedRoots (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) (address : Address) (slot : Bytes32) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) (key : Address) :
    let provider := cachedProvider ctx parent codes root
    recordedStorageRoot ((provider.getStorage address slot).run cache).2 key =
      if key = address then (freshStorageRoot ctx parent key).or (recordedStorageRoot cache key)
      else recordedStorageRoot cache key := by
  dsimp only
  have account := accountReadRecordedRoots ctx parent codes root address cache sound key
  dsimp only at account
  rw [cachedProvider_getAccount_run] at account
  rw [cachedProvider_getStorage_run]
  let addresses := ProviderReadCache.addresses cache
  let tries := ProviderReadCache.tries cache
  change recordedStorageRoot (let ((answer, roots), trieMemo) :=
      (readStorage ctx parent address slot addresses).run tries
    (answer, ProviderReadCache.mk roots trieMemo)).2 key = _
  unfold readStorage
  cases recorded : addresses[address]? with
  | none =>
    simp only [StateT.run_bind]
    change recordedStorageRoot _ key = _
    change recordedStorageRoot (let ((answer, roots), trieMemo) :=
        (readAccount ctx parent address addresses).run tries
      (answer, ProviderReadCache.mk roots trieMemo)).2 key = _ at account
    generalize (readAccount ctx parent address addresses).run tries = reached at account ⊢
    obtain ⟨⟨answer, reachedAddresses⟩, reachedTries⟩ := reached
    cases answer with
    | error problem => exact account
    | ok value =>
      generalize (readStorageAtRoot ctx
        (reachedAddresses[address]?.getD (ReadContext.consts ctx).emptyTrieRoot) slot).run
          reachedTries = storage
      cases storage
      exact account
  | some storageRoot =>
    simp only [StateT.run_bind, StateT.run_pure]
    generalize (readStorageAtRoot ctx storageRoot slot).run tries = storage
    cases storage
    by_cases same : key = address
    · subst key
      rw [ite_eq_left rfl]
      have fresh : freshStorageRoot ctx parent address = some storageRoot :=
        sound.1 address storageRoot recorded
      change recordedStorageRoot cache address =
        (freshStorageRoot ctx parent address).or (recordedStorageRoot cache address)
      rw [fresh]
      exact recorded
    · rw [ite_eq_right same]
      rfl

/-- Account and storage addresses visited by the fresh run, in request order. -/
private def visitedAddresses {α : Type} (ctx : ReadContext) (parent : Hash32) (codes : CodeDB) :
    ReadProgram α → List Address
  | .done _ => []
  | .account address next =>
    address :: visitedAddresses ctx parent codes (next (freshAccountRead ctx parent address).1)
  | .storage address slot next =>
    address :: visitedAddresses ctx parent codes (next (coldStorage ctx parent address slot))
  | .code digest next =>
    visitedAddresses ctx parent codes (next (codes.getCode (ReadContext.consts ctx) digest))

/-- One visit to `visited` followed by visits to `later` updates a binding as one visit to
the whole list does. -/
private theorem recordedRootAfterVisit (key visited : Address) (later : List Address)
    (base fresh : Option Hash32) :
    let updated := if key = visited then fresh.or base else base
    (if key ∈ later then fresh.or updated else updated) =
      if key ∈ visited :: later then fresh.or base else base := by
  by_cases same : key = visited <;> by_cases subsequent : key ∈ later <;>
    cases fresh <;> simp [same, subsequent]

/-- A read program preserves each old binding unless a visited account or storage
request supplies a fresh binding for that address. -/
private theorem recordedReadProgramRoots {α : Type} (ctx : ReadContext) (parent : Hash32)
    (codes : CodeDB) (root : RootProvider) (program : ReadProgram α) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) (key : Address) :
    let reached := (runCached ctx parent codes root program).run cache
    recordedStorageRoot reached.2 key =
      if key ∈ visitedAddresses ctx parent codes program then
        (freshStorageRoot ctx parent key).or (recordedStorageRoot cache key)
      else recordedStorageRoot cache key := by
  induction program generalizing cache with
  | done value =>
    change recordedStorageRoot cache key = _
    simp [visitedAddresses]
  | account address next ih =>
    let step := ((cachedProvider ctx parent codes root).getAccount? address).run cache
    have answer : step.1 = (freshAccountRead ctx parent address).1 :=
      providerAccount_result ctx parent codes root address cache sound
    have keeps : ProviderReadCache.Sound ctx parent step.2 :=
      providerAccount_sound ctx parent codes root address cache sound
    have updates := accountReadRecordedRoots ctx parent codes root address cache sound key
    dsimp only at updates
    change recordedStorageRoot step.2 key = _ at updates
    simp only [runCached, StateT.run_bind, visitedAddresses]
    change recordedStorageRoot ((runCached ctx parent codes root (next step.1)).run step.2).2
      key = _
    rw [ih step.1 step.2 keeps, updates]
    exact (recordedRootAfterVisit key address (visitedAddresses ctx parent codes (next step.1))
      (recordedStorageRoot cache key) (freshStorageRoot ctx parent key)).trans
        (congrArg (fun reply ↦
          if key ∈ address :: visitedAddresses ctx parent codes (next reply) then
            (freshStorageRoot ctx parent key).or (recordedStorageRoot cache key)
          else recordedStorageRoot cache key) answer)
  | storage address slot next ih =>
    let step := ((cachedProvider ctx parent codes root).getStorage address slot).run cache
    have answer : step.1 = coldStorage ctx parent address slot :=
      providerStorage_result ctx parent codes root address slot cache sound
    have keeps : ProviderReadCache.Sound ctx parent step.2 :=
      providerStorage_sound ctx parent codes root address slot cache sound
    have updates := storageReadRecordedRoots ctx parent codes root address slot cache sound key
    dsimp only at updates
    change recordedStorageRoot step.2 key = _ at updates
    simp only [runCached, StateT.run_bind, visitedAddresses]
    change recordedStorageRoot ((runCached ctx parent codes root (next step.1)).run step.2).2
      key = _
    rw [ih step.1 step.2 keeps, updates]
    exact (recordedRootAfterVisit key address (visitedAddresses ctx parent codes (next step.1))
      (recordedStorageRoot cache key) (freshStorageRoot ctx parent key)).trans
        (congrArg (fun reply ↦
          if key ∈ address :: visitedAddresses ctx parent codes (next reply) then
            (freshStorageRoot ctx parent key).or (recordedStorageRoot cache key)
          else recordedStorageRoot cache key) answer)
  | code digest next ih =>
    simp only [runCached, StateT.run_bind, cachedProvider_getCode_run, visitedAddresses]
    exact ih _ cache sound

/-- From the empty cache, only visited addresses can have a recorded root. For a
visited address the table agrees with the fresh account read, including failure. -/
private theorem recordedReadProgramRootsFromEmpty {α : Type} (ctx : ReadContext)
    (parent : Hash32) (codes : CodeDB) (root : RootProvider) (program : ReadProgram α)
    (key : Address) :
    let reached := (runCached ctx parent codes root program).run ProviderReadCache.empty
    recordedStorageRoot reached.2 key =
      if key ∈ visitedAddresses ctx parent codes program then freshStorageRoot ctx parent key
      else none := by
  have observed := recordedReadProgramRoots ctx parent codes root program ProviderReadCache.empty
    (providerReadCache_empty_sound ctx parent) key
  dsimp only at observed ⊢
  rw [observed]
  have noRecord : recordedStorageRoot ProviderReadCache.empty key = none :=
    (ProviderReadCache.empty_sound ctx).1 key
  rw [noRecord]
  split <;> simp

/-- Control: an absent account, then a zero storage word, then the empty code. The traced
cached run returns the three ordered replies and records one root and one trie. -/
private def emptyReadProgramControl : Bool :=
  let consts := HashConsts.query (m := Id)
  let ctx : ReadContext := ⟨consts, ⟨∅⟩⟩
  let address := Address.ofNat 23
  let slot : Bytes32 := FixedBytes.ofNat 7
  let parent := consts.emptyTrieRoot
  let program : ReadProgram Bool := .account address fun result ↦
    match result with
    | .ok none => .storage address slot fun answer ↦
      match answer with
      | .ok word => if word = U256.zero then .code consts.emptyCodeHash fun code ↦
          match code with
          | .ok bytes => .done bytes.isEmpty
          | .error _ => .done false
        else .done false
      | .error _ => .done false
    | _ => .done false
  let ((value, observations), reached) :=
    (runCached ctx parent ⟨∅⟩ (fun _ ↦ pure (.ok parent))
      (withReadObservations program)).run ProviderReadCache.empty
  match observations with
  | [.account account (.ok none), .storage storage observedSlot (.ok word),
      .code digest (.ok code)] =>
    value && account == address && storage == address && observedSlot == slot &&
      word == U256.zero && digest == consts.emptyCodeHash && code.isEmpty &&
      reached.addresses[address]? == some parent && reached.tries.size == 1
  | _ => false

/-- Control: a storage read under a missing parent node, then a missing code. The traced
cached run returns both failures in order and leaves both tables empty. -/
private def failedReadProgramControl : Bool :=
  let ctx : ReadContext := ⟨HashConsts.query (m := Id), ⟨∅⟩⟩
  let address := Address.ofNat 23
  let slot : Bytes32 := FixedBytes.ofNat 7
  let parent := Hash32.ofBytes32 (FixedBytes.ofNat 19)
  let digest := Hash32.ofBytes32 (FixedBytes.ofNat 29)
  let program : ReadProgram Bool := .storage address slot fun result ↦
    match result with
    | .error (.missing (.node missing)) => if missing == parent then .code digest fun code ↦
        match code with
        | .error (.missing (.code unavailable)) => .done (unavailable == digest)
        | _ => .done false
      else .done false
    | _ => .done false
  let ((value, observations), reached) :=
    (runCached ctx parent ⟨∅⟩ (fun _ ↦ pure (.ok parent))
      (withReadObservations program)).run ProviderReadCache.empty
  match observations with
  | [.storage storage observedSlot (.error (.missing (.node missing))),
      .code observedDigest (.error (.missing (.code unavailable)))] =>
    value && storage == address && observedSlot == slot && missing == parent &&
      observedDigest == digest && unavailable == digest && reached.addresses[address]?.isNone &&
      reached.tries.isEmpty
  | _ => false

/-- Control: the parent is the empty trie, so every account is absent and an account or
storage read records the empty storage root. The first storage read records it, the code
read adds no address and the account read records the second address. The repeated storage
read hits the first entry. The control checks both recorded values, which are equal, and
that the unvisited address has no entry. -/
private def repeatedReadRecordsControl : Bool :=
  let consts := HashConsts.query (m := Id)
  let ctx : ReadContext := ⟨consts, ⟨∅⟩⟩
  let first := Address.ofNat 23
  let second := Address.ofNat 24
  let unvisited := Address.ofNat 25
  let slot : Bytes32 := FixedBytes.ofNat 7
  let parent := consts.emptyTrieRoot
  let codes : CodeDB := ⟨∅⟩
  let program : ReadProgram Unit := .storage first slot fun _ ↦
    .code consts.emptyCodeHash fun _ ↦
      .account second fun _ ↦ .storage first slot fun _ ↦ .done ()
  let reached :=
    (runCached ctx parent codes (fun _ ↦ pure (.ok parent)) program).run ProviderReadCache.empty
  visitedAddresses ctx parent codes program == [first, second, first] &&
    recordedStorageRoot reached.2 first == some consts.emptyTrieRoot &&
    recordedStorageRoot reached.2 second == some consts.emptyTrieRoot &&
    (recordedStorageRoot reached.2 unvisited).isNone

#guard emptyReadProgramControl
#guard failedReadProgramControl
#guard repeatedReadRecordsControl

/-! W6 steps 1 and 2. B1 supplies storage order, Q145 owns the account
prerequisite and Q146 owns the fresh replay acquisitions.
EELS `src/ethereum/forks/amsterdam/witness_state.py:139–178` at the pin. -/

/-- The first reached failure of W6 steps 1 and 2. -/
private inductive PreparationFailure where
  /-- The account read that selects the storage root of `address` failed. -/
  | prerequisite (address : Address) (error : WitnessError)
  /-- The fresh decode of the selected storage root failed. -/
  | storageAcquisition (address : Address) (requestedRoot : Hash32) (error : WitnessError)
  /-- The setter for `slot` failed with a raw `TrieError`. -/
  | storageWrite (address : Address) (requestedRoot : Hash32) (slot : Bytes32)
      (error : TrieError)
  /-- The fresh decode of the parent state root failed. -/
  | parentAcquisition (requestedRoot : Hash32) (error : WitnessError)

/-- One storage patch of W6 step 1 with its slot writes in replay order. -/
private structure OrderedStoragePatch where
  /-- The address whose storage the patch changes. -/
  address : Address
  /-- Whether the block diff clears the storage of the address. -/
  cleared : Bool
  /-- The slot writes in replay order. -/
  slots : List (Bytes32 × U256)

/-- The entries of `patch` at the slots of `order` that `patch` contains, in the order of
`order`. -/
private def selectedStorageSlots (patch : Std.ExtTreeMap Bytes32 U256) (order : List Bytes32) :
    List (Bytes32 × U256) :=
  order.filterMap fun slot ↦ patch[slot]?.map (slot, ·)

/-- The selected entries of `patch` with nonzero words first and zero words last. Each group
keeps the order of `order`.
EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:445–463` at the pin. -/
private def orderedSlots (patch : Std.ExtTreeMap Bytes32 U256) (order : List Bytes32) :
    List (Bytes32 × U256) :=
  let (writes, deletes) :=
    (selectedStorageSlots patch order).partition fun entry ↦ entry.2 != U256.zero
  writes ++ deletes

/-- One `OrderedStoragePatch` for each address of `order` that has a storage patch in `diff`,
in the order of `order`. Each patch records whether `diff` clears the address and orders its
slots with `orderedSlots` on the recorded slot order of the address.
EELS `src/ethereum/forks/amsterdam/witness_state.py:151–169` at the pin. -/
private def materializeStoragePatches (diff : BlockDiff) (order : List Address) :
    List OrderedStoragePatch :=
  order.filterMap fun address ↦
    diff.storageChanges[address]?.map fun patch ↦
      ⟨address, decide (address ∈ diff.storageClears),
        orderedSlots patch (diff.storageSlotOrder[address]?.getD [])⟩

/-- Select the storage root that W6 step 1 replays for `address`. A cleared address selects the
empty trie root with no read. An uncleared address uses its recorded root. On a miss it reads the
original account and uses the root returned with it, or the empty trie root on absence. A failed
account read returns its error with the reached tables.
EELS `src/ethereum/forks/amsterdam/witness_state.py:152–161` at the pin. -/
private def chooseStorageReplayRoot (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cleared : Bool) : StateM ProviderReadCache (Except WitnessError Hash32) :=
  fun cache ↦
    if cleared then (.ok ctx.consts.emptyTrieRoot, cache)
    else match cache.addresses[address]? with
      | some root => (.ok root, cache)
      | none =>
        let reached := (readCachedAccountWithRoot ctx parent address).run cache
        (reached.1.map (accountReadStorageRoot ctx.consts), reached.2)

/-- Use the fresh secured decoder and the Q146 requested-root projection.
EELS `src/ethereum/forks/amsterdam/witness_state.py:162–167` and
`src/ethereum/forks/amsterdam/witness_state.py:171–178` at the pin. -/
private def acquireReplayTrie (ctx : ReadContext) (requestedRoot : Hash32) :
    Except WitnessError IncrementalMPT :=
  (freshReadTrie ctx requestedRoot).mapError (trieReadError requestedRoot)

/-- Apply the slot writes in list order to the storage trie, then commit its root. A zero word
deletes its slot and a nonzero word sets its encoded value. The first failed setter returns
the address, the requested root, the slot and the raw `TrieError`.
EELS `src/ethereum/forks/amsterdam/witness_state.py:168–169`,
`src/ethereum/forks/amsterdam/incremental_mpt.py:405–442` and
`src/ethereum/forks/amsterdam/incremental_mpt.py:824–849` at the pin. -/
private def replayStorageEdits (emptyRoot : Hash32) (address : Address) (requestedRoot : Hash32) :
    IncrementalMPT → List (Bytes32 × U256) → Except PreparationFailure Hash32
  | current, [] => .ok (mptRoot (m := Id) emptyRoot current)
  | current, (slot, word) :: later =>
    let value := if word == U256.zero then none else some (encodeStorage word)
    match mptSet (m := Id) current slot.toBytes.toByteArray value with
    | .error problem => .error (.storageWrite address requestedRoot slot problem)
    | .ok next => replayStorageEdits emptyRoot address requestedRoot next later

/-- Replay one storage patch. Select its storage root, acquire that trie freshly and apply the
slot writes. Each failure names its phase and keeps the reached tables.
EELS `src/ethereum/forks/amsterdam/witness_state.py:152–169` at the pin. -/
private def replayStoragePatch (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) :
    StateM ProviderReadCache (Except PreparationFailure Hash32) := fun cache ↦
  match (chooseStorageReplayRoot ctx parent patch.address patch.cleared).run cache with
  | (.error problem, reached) => (.error (.prerequisite patch.address problem), reached)
  | (.ok requested, reached) =>
    match acquireReplayTrie ctx requested with
    | .error problem => (.error (.storageAcquisition patch.address requested problem), reached)
    | .ok trie =>
      (replayStorageEdits ctx.consts.emptyTrieRoot patch.address requested trie patch.slots,
        reached)

/-- The storage roots that W6 step 1 computes, keyed by address.
EELS `new_storage_roots` (`src/ethereum/forks/amsterdam/witness_state.py:149`) at the pin. -/
private abbrev ComputedStorageRoots := Std.ExtTreeMap Address Hash32

/-- Replay the storage patches in list order and record each computed root. The first failed
patch stops the fold with its reached tables.
EELS `src/ethereum/forks/amsterdam/witness_state.py:151–169` at the pin. -/
private def replayOrderedStorage (ctx : ReadContext) (parent : Hash32) :
    List OrderedStoragePatch → ComputedStorageRoots →
      StateM ProviderReadCache (Except PreparationFailure ComputedStorageRoots)
  | [], roots => pure (.ok roots)
  | patch :: later, roots => fun cache ↦
    match (replayStoragePatch ctx parent patch).run cache with
    | (.error problem, reached) => (.error problem, reached)
    | (.ok root, reached) =>
      (replayOrderedStorage ctx parent later (roots.insert patch.address root)).run reached

/-- W6 steps 1 and 2. Replay the storage patches of `diff` in its storage-address order from
an empty root table. Then acquire the parent account trie freshly. Return the computed storage
roots and that trie with the reached tables. The first failed patch returns its failure, and a
failed parent decode returns `parentAcquisition`, each with the reached tables.
EELS `src/ethereum/forks/amsterdam/witness_state.py:149–178` at the pin. -/
private def replayBlockDiffPrefix (ctx : ReadContext) (parent : Hash32) (diff : BlockDiff) :
    StateM ProviderReadCache (Except PreparationFailure (ComputedStorageRoots × IncrementalMPT)) :=
  fun cache ↦
    match (replayOrderedStorage ctx parent
        (materializeStoragePatches diff diff.storageAddressOrder) ∅).run cache with
    | (.error problem, reached) => (.error problem, reached)
    | (.ok roots, reached) =>
      let acquired := acquireReplayTrie ctx parent
      ((acquired.map (roots, ·)).mapError (.parentAcquisition parent), reached)

/-- If `patch` has an entry at every slot of `order`, then the keys of the selected entries are
exactly `order`. -/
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
      exact congrArg (slot :: ·)
        (ih fun key member ↦ present key (List.mem_cons_of_mem slot member))

/-- The two passes retain the order induced by each filter. -/
private theorem orderedSlots_eq (patch : Std.ExtTreeMap Bytes32 U256) (order : List Bytes32) :
    orderedSlots patch order =
      (selectedStorageSlots patch order).filter (fun entry ↦ entry.2 != U256.zero) ++
      (selectedStorageSlots patch order).filter (fun entry ↦ entry.2 == U256.zero) := by
  simp [orderedSlots, List.partition_eq_filter_filter, Function.comp_def, bne]

/-- If `diff` has a storage patch at every address of `order`, then the materialized patches
have exactly the addresses of `order`. -/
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
      simp only [materializeStoragePatches, List.filterMap_cons, entry, Option.map_some,
        List.map_cons]
      exact congrArg (address :: ·)
        (ih fun key member ↦ present key (List.mem_cons_of_mem address member))

/-- For a well-formed block diff, the patches materialized on its storage-address order have
exactly the addresses of that order. -/
private theorem materializeStoragePatches_blockDiff_addresses (model : MathState)
    (diff : BlockDiff) (wellFormed : BlockDiff.WF model diff) :
    (materializeStoragePatches diff diff.storageAddressOrder).map OrderedStoragePatch.address =
      diff.storageAddressOrder :=
  materializeStoragePatches_addresses diff diff.storageAddressOrder
    (fun address listed ↦
      ((BlockDiff.wf_iff model diff).mp wellFormed).2.2.1.2 address |>.mp listed)

/-- For a well-formed block diff and an address with storage patch `patch`, the selected entries
on the recorded slot order of the address have exactly the keys of that order. -/
private theorem selectedStorageSlots_blockDiff_keys (model : MathState) (diff : BlockDiff)
    (wellFormed : BlockDiff.WF model diff) (address : Address)
    (patch : Std.ExtTreeMap Bytes32 U256) (present : diff.storageChanges[address]? = some patch) :
    (selectedStorageSlots patch (diff.storageSlotOrder[address]?.getD [])).map Prod.fst =
      diff.storageSlotOrder[address]?.getD [] :=
  selectedStorageSlots_keys patch _
    (fun slot listed ↦
      (((BlockDiff.wf_iff model diff).mp wellFormed).2.2.2 address patch present).2 slot
        |>.mp listed)

/-- A cleared address selects the empty trie root and leaves the cache unchanged. -/
private theorem chooseStorageReplayRoot_clear (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cache : ProviderReadCache) :
    (chooseStorageReplayRoot ctx parent address true).run cache =
      (.ok ctx.consts.emptyTrieRoot, cache) :=
  rfl

/-- An uncleared address with recorded root `root` selects `root` and leaves the cache
unchanged. -/
private theorem chooseStorageReplayRoot_hit (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cache : ProviderReadCache) (root : Hash32)
    (found : cache.addresses[address]? = some root) :
    (chooseStorageReplayRoot ctx parent address false).run cache = (.ok root, cache) := by
  simp only [chooseStorageReplayRoot, StateT.run, Bool.false_eq_true, ite_false, found]

/-- For an uncleared address with no recorded root, suppose that `readCachedAccount` returns
`observed` with cache `reached`. Then the selection maps a successful read to the recorded root
of `reached`, with the empty trie root as the fallback, and keeps a read error. It returns
`reached`. -/
private theorem chooseStorageReplayRoot_cold (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cache reached : ProviderReadCache) (observed : AccountRead)
    (missing : cache.addresses[address]? = none)
    (read : (readCachedAccount ctx parent address).run cache = (observed, reached)) :
    (chooseStorageReplayRoot ctx parent address false).run cache =
      (observed.map fun _ ↦ reached.addresses[address]?.getD ctx.consts.emptyTrieRoot,
        reached) := by
  have selection := readCachedAccountWithRoot_selectedRoot ctx parent address cache
  simp only [StateT.run] at read selection
  simp only [chooseStorageReplayRoot, StateT.run, Bool.false_eq_true, ite_false, missing]
  simpa only [read] using selection

/-- For an uncleared patch whose address has no recorded root, a failed account read returns
`.prerequisite` with the address and the complete error, and the reached cache. -/
private theorem replayStoragePatch_prerequisite_failure (ctx : ReadContext) (parent : Hash32)
    (address : Address) (slots : List (Bytes32 × U256)) (cache reached : ProviderReadCache)
    (problem : WitnessError) (missing : cache.addresses[address]? = none)
    (read : (readCachedAccount ctx parent address).run cache = (.error problem, reached)) :
    (replayStoragePatch ctx parent ⟨address, false, slots⟩).run cache =
      (.error (.prerequisite address problem), reached) := by
  have selected :=
    chooseStorageReplayRoot_cold ctx parent address cache reached (.error problem) missing read
  simp only [StateT.run] at selected
  simp only [replayStoragePatch, StateT.run, selected, Except.map]

/-- Suppose that the root selection returns `requested` with cache `reached`. Then the patch
decodes `requested` freshly. A decode error returns `.storageAcquisition` with the error
projected at `requested`. A decoded trie receives the slot writes. Both cases return
`reached`. -/
private theorem replayStoragePatch_after_selection (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (cache reached : ProviderReadCache) (requested : Hash32)
    (selected : (chooseStorageReplayRoot ctx parent patch.address patch.cleared).run cache =
      (.ok requested, reached)) :
    (replayStoragePatch ctx parent patch).run cache =
      (match decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes requested true with
       | .error problem => .error (.storageAcquisition patch.address requested
           (trieReadError requested problem))
       | .ok trie =>
         replayStorageEdits ctx.consts.emptyTrieRoot patch.address requested trie patch.slots,
       reached) := by
  simp only [StateT.run] at selected
  simp only [replayStoragePatch, StateT.run, selected, acquireReplayTrie, freshReadTrie]
  cases decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes requested true <;> rfl

/-- A patch with no slot writes still acquires its storage trie. Suppose that the root selection
returns `requested` with cache `reached` and the fresh decode of `requested` fails. Then the
patch returns `.storageAcquisition` with the error projected at `requested`, and `reached`. -/
private theorem replayStoragePatch_empty_slots_acquisition_failure (ctx : ReadContext)
    (parent : Hash32) (address : Address) (cleared : Bool) (cache reached : ProviderReadCache)
    (requested : Hash32)
    (selected : (chooseStorageReplayRoot ctx parent address cleared).run cache =
      (.ok requested, reached))
    (problem : TrieError)
    (failed : decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes requested true =
      .error problem) :
    (replayStoragePatch ctx parent ⟨address, cleared, []⟩).run cache =
      (.error (.storageAcquisition address requested (trieReadError requested problem)),
        reached) := by
  rw [replayStoragePatch_after_selection ctx parent ⟨address, cleared, []⟩ cache reached requested
    selected, failed]

/-- If the setter for the first slot write fails, the replay returns `.storageWrite` with the
address, the requested root, the slot and the raw error for every list `later`. -/
private theorem replayStorageEdits_first_failure (emptyRoot : Hash32) (address : Address)
    (requested : Hash32) (trie : IncrementalMPT) (slot : Bytes32) (word : U256)
    (later : List (Bytes32 × U256)) (problem : TrieError)
    (failed : mptSet (m := Id) trie slot.toBytes.toByteArray
      (if word == U256.zero then none else some (encodeStorage word)) = .error problem) :
    replayStorageEdits emptyRoot address requested trie ((slot, word) :: later) =
      .error (.storageWrite address requested slot problem) := by
  rw [replayStorageEdits, failed]

/-- If the first patch fails with cache `reached`, the fold returns that failure and
`reached`. -/
private theorem replayOrderedStorage_first_failure (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (later : List OrderedStoragePatch) (roots : ComputedStorageRoots)
    (cache reached : ProviderReadCache) (problem : PreparationFailure)
    (failed : (replayStoragePatch ctx parent patch).run cache = (.error problem, reached)) :
    (replayOrderedStorage ctx parent (patch :: later) roots).run cache =
      (.error problem, reached) := by
  simp only [StateT.run] at failed
  simp only [replayOrderedStorage, StateT.run, failed]

/-- A cached account read keeps the recorded storage root of every other address. -/
private theorem readCachedAccount_keepsBinding (ctx : ReadContext) (parent : Hash32)
    (address key : Address) (before : ProviderReadCache) (different : key ≠ address) :
    recordedStorageRoot ((readCachedAccount ctx parent address).run before).2 key =
      recordedStorageRoot before key := by
  change ((readAccount ctx parent address (ProviderReadCache.addresses before)).run
    (ProviderReadCache.tries before)).1.2[key]? = (ProviderReadCache.addresses before)[key]?
  rw [readAccount_run]
  generalize (readTriePath ctx parent address.toBytes.toByteArray).run
    (ProviderReadCache.tries before) = observed
  obtain ⟨path, _⟩ := observed
  exact finishAccount_keepsBinding (ReadContext.consts ctx)
    parent address key (ProviderReadCache.addresses before) path different

/-- Storage-root selection for one address keeps the recorded storage root of every other
address. -/
private theorem chooseStorageReplayRoot_keepsBinding (ctx : ReadContext) (parent : Hash32)
    (address key : Address) (cleared : Bool) (before : ProviderReadCache)
    (different : key ≠ address) :
    recordedStorageRoot ((chooseStorageReplayRoot ctx parent address cleared).run before).2 key =
      recordedStorageRoot before key := by
  cases cleared with
  | true => rw [chooseStorageReplayRoot_clear]
  | false =>
    cases stored : (ProviderReadCache.addresses before)[address]? with
    | some root => rw [chooseStorageReplayRoot_hit ctx parent address before root stored]
    | none =>
      have kept := readCachedAccount_keepsBinding ctx parent address key before different
      cases read : (readCachedAccount ctx parent address).run before with
      | mk reply reached =>
        rw [chooseStorageReplayRoot_cold ctx parent address before reached reply stored read]
        simpa only [read] using kept

/-- Replaying one storage patch keeps the recorded storage root of every address other than
the patched one. -/
private theorem replayStoragePatch_keepsBinding (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (before : ProviderReadCache) (key : Address)
    (different : key ≠ OrderedStoragePatch.address patch) :
    recordedStorageRoot ((replayStoragePatch ctx parent patch).run before).2 key =
      recordedStorageRoot before key := by
  have kept := chooseStorageReplayRoot_keepsBinding ctx parent
    (OrderedStoragePatch.address patch) key (OrderedStoragePatch.cleared patch) before different
  simp only [StateT.run, replayStoragePatch.eq_def]
  simp only [StateT.run] at kept
  generalize chooseStorageReplayRoot ctx parent (OrderedStoragePatch.address patch)
    (OrderedStoragePatch.cleared patch) before = choice at kept ⊢
  obtain ⟨answer, reached⟩ := choice
  cases answer with
  | error problem => exact kept
  | ok root =>
    dsimp only
    split <;> exact kept

/-- Replaying ordered storage patches keeps the recorded storage root of every address that
no patch names. -/
private theorem replayOrderedStorage_keepsUnlistedRecord (ctx : ReadContext) (parent : Hash32)
    (patches : List OrderedStoragePatch) (roots : ComputedStorageRoots)
    (before : ProviderReadCache) (key : Address)
    (unlisted : ∀ patch ∈ patches, key ≠ OrderedStoragePatch.address patch) :
    recordedStorageRoot ((replayOrderedStorage ctx parent patches roots).run before).2 key =
      recordedStorageRoot before key := by
  induction patches generalizing roots before with
  | nil => rfl
  | cons patch later ih =>
    have kept := replayStoragePatch_keepsBinding ctx parent patch before key
      (unlisted patch List.mem_cons_self)
    rw [replayOrderedStorage.eq_def]
    simp only [StateT.run]
    simp only [StateT.run] at kept
    generalize replayStoragePatch ctx parent patch before = observed at kept ⊢
    obtain ⟨answer, reached⟩ := observed
    cases answer with
    | error problem => exact kept
    | ok root =>
      exact (ih (roots.insert (OrderedStoragePatch.address patch) root) reached
        (fun next member ↦ unlisted next (List.mem_cons_of_mem _ member))).trans kept

/-- An address without storage changes in the diff has no materialized storage patch. -/
private theorem materializeStoragePatches_noPatchAt (diff : BlockDiff) (key : Address)
    (absent : diff.storageChanges[key]? = none) :
    ∀ patch ∈ materializeStoragePatches diff diff.storageAddressOrder, key ≠ patch.address := by
  intro patch listed
  simp only [materializeStoragePatches.eq_def, List.mem_filterMap] at listed
  obtain ⟨address, _, entry⟩ := listed
  cases found : diff.storageChanges[address]? with
  | none => simp [found] at entry
  | some slots =>
    simp only [found, Option.map_some, Option.some.injEq] at entry
    intro same
    have sameKey : key = address := same.trans (congrArg OrderedStoragePatch.address entry).symm
    subst address
    rw [absent] at found
    cases found

/-- Root preparation preserves the recorded root for a key without a storage patch.
The invariant holds for each reached failure as well as a successful prefix.
EELS `src/ethereum/forks/amsterdam/witness_state.py:149–178`. -/
private theorem replayBlockDiffPrefix_keepsUnpatchedRecord (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (before : ProviderReadCache) (key : Address)
    (absent : diff.storageChanges[key]? = none) :
    recordedStorageRoot ((replayBlockDiffPrefix ctx parent diff).run before).2 key =
      recordedStorageRoot before key := by
  have kept := replayOrderedStorage_keepsUnlistedRecord ctx parent
    (materializeStoragePatches diff diff.storageAddressOrder) ∅ before key
    (materializeStoragePatches_noPatchAt diff key absent)
  simp only [StateT.run, replayBlockDiffPrefix.eq_def]
  simp only [StateT.run] at kept
  generalize replayOrderedStorage ctx parent
    (materializeStoragePatches diff diff.storageAddressOrder) ∅ before = observed at kept ⊢
  obtain ⟨answer, reached⟩ := observed
  cases answer <;> exact kept

/-- If the storage fold fails with cache `reached`, the prefix returns that failure and
`reached` without acquiring the parent trie. -/
private theorem replayBlockDiffPrefix_first_failure (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (cache reached : ProviderReadCache) (problem : PreparationFailure)
    (failed : (replayOrderedStorage ctx parent
      (materializeStoragePatches diff diff.storageAddressOrder) ∅).run cache =
        (.error problem, reached)) :
    (replayBlockDiffPrefix ctx parent diff).run cache = (.error problem, reached) := by
  simp only [StateT.run] at failed
  simp only [replayBlockDiffPrefix, StateT.run, failed]

/-- Suppose that the storage fold returns `roots` with cache `reached`. Then the prefix decodes
the parent root freshly. A decode error returns `.parentAcquisition` with the error projected
at the parent root. A decoded trie returns with `roots`. Both cases return `reached`. -/
private theorem replayBlockDiffPrefix_parent_acquisition (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (cache reached : ProviderReadCache) (roots : ComputedStorageRoots)
    (completed : (replayOrderedStorage ctx parent
      (materializeStoragePatches diff diff.storageAddressOrder) ∅).run cache =
        (.ok roots, reached)) :
    (replayBlockDiffPrefix ctx parent diff).run cache =
      (match decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes parent true with
       | .error problem => .error (.parentAcquisition parent (trieReadError parent problem))
       | .ok trie => .ok (roots, trie),
       reached) := by
  simp only [StateT.run] at completed
  simp only [replayBlockDiffPrefix, StateT.run, completed, acquireReplayTrie, freshReadTrie]
  cases decodeWitnessToMpt (m := Id) ctx.consts.emptyTrieRoot ctx.nodes parent true <;> rfl

/-- Storage-root selection keeps the cache sound at the original parent. A cleared or
cached address leaves the cache unchanged. Otherwise the account read keeps it sound. -/
private theorem chooseStorageReplayRoot_sound (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cleared : Bool) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent
      ((chooseStorageReplayRoot ctx parent address cleared).run cache).2 := by
  simp only [chooseStorageReplayRoot, StateT.run]
  split
  · exact sound
  · split
    · exact sound
    · exact readAccount_sound ctx parent address cache.addresses cache.tries sound.1 sound.2

/-- Replaying one storage patch keeps the cache sound at the original parent. Only root
selection can change the cache, and the later steps leave the reached cache in place. -/
private theorem replayStoragePatch_sound (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent ((replayStoragePatch ctx parent patch).run cache).2 := by
  have kept := chooseStorageReplayRoot_sound ctx parent patch.address patch.cleared cache sound
  simp only [replayStoragePatch, StateT.run]
  simp only [StateT.run] at kept
  generalize chooseStorageReplayRoot ctx parent patch.address patch.cleared cache =
    selection at kept ⊢
  obtain ⟨error | requested, reached⟩ := selection
  · exact kept
  · dsimp only
    split <;> exact kept

/-- Replaying the ordered storage patches keeps the cache sound at the original parent,
by induction over the patches. -/
private theorem replayOrderedStorage_sound (ctx : ReadContext) (parent : Hash32)
    (patches : List OrderedStoragePatch) (roots : ComputedStorageRoots) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent
      ((replayOrderedStorage ctx parent patches roots).run cache).2 := by
  induction patches generalizing roots cache with
  | nil => exact sound
  | cons patch remaining ih =>
    have kept := replayStoragePatch_sound ctx parent patch cache sound
    rw [replayOrderedStorage]
    simp only [StateT.run] at kept ⊢
    generalize replayStoragePatch ctx parent patch cache = result at kept ⊢
    obtain ⟨error | root, reached⟩ := result
    · exact kept
    · exact ih _ reached kept

/-- Every reply from W6 steps 1 and 2 keeps the cache sound at the original parent.
Storage-root selection can read an account. Fresh trie acquisition and trie writes
leave the reached tables in place. EELS `src/ethereum/forks/amsterdam/witness_state.py:149–178`. -/
private theorem replayBlockDiffPrefix_sound (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent ((replayBlockDiffPrefix ctx parent diff).run cache).2 := by
  have kept := replayOrderedStorage_sound ctx parent
    (materializeStoragePatches diff diff.storageAddressOrder) ∅ cache sound
  simp only [replayBlockDiffPrefix, StateT.run]
  simp only [StateT.run] at kept
  generalize replayOrderedStorage ctx parent
    (materializeStoragePatches diff diff.storageAddressOrder) ∅ cache = storage at kept ⊢
  obtain ⟨error | roots, reached⟩ := storage <;> exact kept

/-- Changing the diagnostic address preserves success and its complete storage root. -/
private theorem replayStorageEdits_toOption_address_irrel (empty requested : Hash32)
    (left right : Address) (opened : IncrementalMPT) (slots : List (Bytes32 × U256)) :
    (replayStorageEdits empty left requested opened slots).toOption =
      (replayStorageEdits empty right requested opened slots).toOption := by
  induction slots generalizing opened with
  | nil => rfl
  | cons first later ih =>
    rw [replayStorageEdits.eq_def, replayStorageEdits.eq_def]
    dsimp only
    split
    · rfl
    · rename_i next seen
      exact ih next

/-- A successful fresh account read, mapped to the fresh storage root, observes exactly
that root. -/
private theorem freshAccountRead_root_toOption (ctx : ReadContext) (parent : Hash32)
    (address : Address) :
    ((freshAccountRead ctx parent address).1.map
      (fun _ ↦ (freshStorageRoot ctx parent address).getD ctx.consts.emptyTrieRoot)).toOption =
      freshStorageRoot ctx parent address := by
  simp only [freshStorageRoot.eq_def, freshAccountRead.eq_def]
  rcases path : freshTriePath ctx parent address.toBytes.toByteArray with
    issue | (issue | (_ | leaf))
  · simp [finishAccountRead.eq_def, finishAccountReadWithRoot.eq_def, Except.map,
      Except.toOption]
  · simp [finishAccountRead.eq_def, finishAccountReadWithRoot.eq_def, Except.map,
      Except.toOption]
  · simp [finishAccountRead.eq_def, finishAccountReadWithRoot.eq_def, Except.map,
      Except.toOption]
  · rcases decoded : decodeAccountLeaf ctx.consts leaf with error | ⟨account, storage⟩ <;>
      simp [finishAccountRead.eq_def, finishAccountReadWithRoot.eq_def, decoded, Except.map,
        Except.toOption]

/-- Select the empty trie root after a clear. Otherwise use the original-account storage root. -/
private def requestedStorageRootModel (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cleared : Bool) : Option Hash32 :=
  if cleared then some ctx.consts.emptyTrieRoot else freshStorageRoot ctx parent address

/-- At a sound memo, root selection agrees with the private input model after erasing
its error detail. EELS `src/ethereum/forks/amsterdam/witness_state.py:152–161` at the pin. -/
private theorem chooseStorageReplayRoot_toOption_eq_model (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cleared : Bool) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ((chooseStorageReplayRoot ctx parent address cleared).run cache).1.toOption =
      requestedStorageRootModel ctx parent address cleared := by
  cases cleared
  · rw [requestedStorageRootModel]
    simp only [Bool.false_eq_true, ite_false]
    cases recorded : recordedStorageRoot cache address with
    | some root =>
      rw [chooseStorageReplayRoot_hit ctx parent address cache root recorded]
      exact (sound.1 address root recorded).symm
    | none =>
      rcases read : (readCachedAccount ctx parent address).run cache with ⟨observed, reached⟩
      rw [chooseStorageReplayRoot_cold ctx parent address cache reached observed recorded read]
      let codes : CodeDB := ⟨∅⟩
      let noRoot : RootProvider := fun _ ↦ pure (.ok parent)
      have reachedReply := providerAccount_result ctx parent codes noRoot address cache sound
      change ((readCachedAccount ctx parent address).run cache).1 = _ at reachedReply
      rw [read] at reachedReply
      change observed = _ at reachedReply
      have reachedRoot :=
        accountReadRecordedRoots ctx parent codes noRoot address cache sound address
      change recordedStorageRoot ((readCachedAccount ctx parent address).run cache).2 address =
        (if address = address then (freshStorageRoot ctx parent address).or
          (recordedStorageRoot cache address)
        else recordedStorageRoot cache address) at reachedRoot
      simp only [read, ite_true, recorded, Option.or_none] at reachedRoot
      change (observed.map (fun _ ↦ (recordedStorageRoot reached address).getD
        ctx.consts.emptyTrieRoot)).toOption = _
      rw [reachedRoot, reachedReply]
      exact freshAccountRead_root_toOption ctx parent address
  · rfl

/-- Compute the optional storage root from a selected starting root and the ordered slot
edits. Only the diagnostic address is arbitrary. -/
private def storageRootFromPatchInputs (ctx : ReadContext) (selection : Option Hash32)
    (slots : List (Bytes32 × U256)) : Option Hash32 := do
  let chosen ← selection
  let trie ← (freshReadTrie ctx chosen).toOption
  (replayStorageEdits ctx.consts.emptyTrieRoot (Address.ofNat 0) chosen trie slots).toOption

/-- The optional storage root of one patch from its selected starting root and slots. -/
private def storagePatchRootModel (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) : Option Hash32 :=
  storageRootFromPatchInputs ctx (requestedStorageRootModel ctx parent patch.address
    patch.cleared) patch.slots

/-- At a sound memo, one storage patch replay agrees with the patch model after erasing
its error detail. -/
private theorem replayStoragePatch_toOption_eq_model (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ((replayStoragePatch ctx parent patch).run cache).1.toOption =
      storagePatchRootModel ctx parent patch := by
  let address := patch.address
  let cleared := patch.cleared
  have observed :=
    chooseStorageReplayRoot_toOption_eq_model ctx parent address cleared cache sound
  unfold storagePatchRootModel
  change _ =
    storageRootFromPatchInputs ctx (requestedStorageRootModel ctx parent address cleared) _
  rw [← observed]
  rcases selection : (chooseStorageReplayRoot ctx parent address cleared).run cache with
    ⟨problem | base, reached⟩
  · simp only [StateT.run, replayStoragePatch.eq_def] at selection ⊢
    rw [selection]
    rfl
  · rw [replayStoragePatch_after_selection ctx parent patch cache reached base selection]
    let slots := patch.slots
    change (match freshReadTrie ctx base with
      | .error problem => Except.error
        (PreparationFailure.storageAcquisition address base (trieReadError base problem))
      | .ok trie =>
        replayStorageEdits ctx.consts.emptyTrieRoot address base trie slots).toOption =
      ((freshReadTrie ctx base).toOption.bind fun trie ↦
        (replayStorageEdits ctx.consts.emptyTrieRoot (Address.ofNat 0) base trie
          slots).toOption)
    cases acquired : freshReadTrie ctx base with
    | error problem => rfl
    | ok opened =>
      exact replayStorageEdits_toOption_address_irrel ctx.consts.emptyTrieRoot base address _
        opened slots

/-- Follow the materialized patch order, replacing any earlier root for the same address. -/
private def storageRootsFromPatchInputs (ctx : ReadContext) (parent : Hash32)
    (patches : List OrderedStoragePatch) (initial : ComputedStorageRoots) :
    Option ComputedStorageRoots :=
  patches.foldlM (fun roots patch ↦
    (storagePatchRootModel ctx parent patch).map (fun root ↦ roots.insert patch.address root))
    initial

/-- The actual ordered storage replay has the model's complete table on success, and
the model rejects when the reached storage fold fails. -/
private theorem replayOrderedStorage_toOption_eq_model (ctx : ReadContext) (parent : Hash32)
    (patches : List OrderedStoragePatch) (initial : ComputedStorageRoots)
    (cache : ProviderReadCache) (sound : ProviderReadCache.Sound ctx parent cache) :
    ((replayOrderedStorage ctx parent patches initial).run cache).1.toOption =
      storageRootsFromPatchInputs ctx parent patches initial := by
  induction patches generalizing initial cache with
  | nil => rfl
  | cons patch remaining ih =>
    have root := replayStoragePatch_toOption_eq_model ctx parent patch cache sound
    have kept := replayStoragePatch_sound ctx parent patch cache sound
    rw [replayOrderedStorage.eq_def, storageRootsFromPatchInputs, List.foldlM_cons, ← root]
    rcases step : (replayStoragePatch ctx parent patch).run cache with ⟨problem | root, reached⟩
    · change (match replayStoragePatch ctx parent patch cache with
        | (.error problem, reached) => (Except.error problem, reached)
        | (.ok root, reached) => replayOrderedStorage ctx parent remaining
            (initial.insert patch.address root) reached).1.toOption = none
      simp only [StateT.run] at step
      rw [step]
      rfl
    · rw [step] at kept
      change (match replayStoragePatch ctx parent patch cache with
        | (.error problem, reached) => (Except.error problem, reached)
        | (.ok root, reached) => replayOrderedStorage ctx parent remaining
            (initial.insert patch.address root) reached).1.toOption =
        storageRootsFromPatchInputs ctx parent remaining (initial.insert patch.address root)
      simp only [StateT.run] at step
      rw [step]
      exact ih _ reached kept

/-- Select the last materialized patch for this address in the supplied order. -/
private def lastMaterializedStoragePatch (key : Address) :
    List OrderedStoragePatch → Option OrderedStoragePatch
  | [] => none
  | patch :: remaining =>
    (lastMaterializedStoragePatch key remaining).or
      (if patch.address = key then some patch else none)

/-- A successful model fold has, at each address, the model root of its last materialized
patch, or its initial entry when no patch names it. -/
private theorem storageRootsFromPatchInputs_lookup (ctx : ReadContext) (parent : Hash32)
    (key : Address)
    (patches : List OrderedStoragePatch) (initial computed : ComputedStorageRoots)
    (completed : storageRootsFromPatchInputs ctx parent patches initial = some computed) :
    computed[key]? = match lastMaterializedStoragePatch key patches with
      | none => initial[key]?
      | some patch => storagePatchRootModel ctx parent patch := by
  induction patches generalizing initial with
  | nil =>
    have equal : initial = computed := Option.some.inj completed
    subst computed
    rfl
  | cons patch remaining ih =>
    rw [storageRootsFromPatchInputs, List.foldlM_cons] at completed
    cases checked : storagePatchRootModel ctx parent patch with
    | none =>
      rw [checked] at completed
      cases completed
    | some root =>
      rw [checked] at completed
      change storageRootsFromPatchInputs ctx parent remaining
        (initial.insert patch.address root) = some computed at completed
      rw [ih _ completed, lastMaterializedStoragePatch]
      cases tail : lastMaterializedStoragePatch key remaining with
      | some last => rfl
      | none =>
        by_cases present : patch.address = key
        · simp [present, checked]
        · simp [present, Std.ExtTreeMap.getElem?_insert]

/-- The model root of the last materialized patch for an address, or the empty root. -/
private def selectedStorageRootModel (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (key : Address) : Hash32 :=
  let patches := materializeStoragePatches diff diff.storageAddressOrder
  ((lastMaterializedStoragePatch key patches).bind (storagePatchRootModel ctx parent)).getD
    ctx.consts.emptyTrieRoot

/-- On successful preparation at a sound memo, select the last materialized patch's
model root or the empty root for a missing patch. -/
private theorem replayBlockDiffPrefix_root_eq_model (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (entry reached : ProviderReadCache) (computed : ComputedStorageRoots)
    (opened : IncrementalMPT) (sound : ProviderReadCache.Sound ctx parent entry)
    (completed :
      (replayBlockDiffPrefix ctx parent diff).run entry = (.ok (computed, opened), reached))
    (key : Address) : (computed[key]?).getD ctx.consts.emptyTrieRoot =
      selectedStorageRootModel ctx parent diff key := by
  let patches := materializeStoragePatches diff diff.storageAddressOrder
  rcases storage : (replayOrderedStorage ctx parent patches ∅).run entry with
    ⟨error | table, afterStorage⟩
  · rw [replayBlockDiffPrefix_first_failure ctx parent diff entry afterStorage error
      storage] at completed
    cases congrArg Prod.fst completed
  · rw [replayBlockDiffPrefix_parent_acquisition ctx parent diff entry afterStorage table
      storage] at completed
    split at completed
    · cases congrArg Prod.fst completed
    · have value := Except.ok.inj (congrArg Prod.fst completed)
      have same : table = computed := congrArg Prod.fst value
      have model := replayOrderedStorage_toOption_eq_model ctx parent patches ∅ entry sound
      rw [storage] at model
      change (computed[key]?).getD _ =
        ((lastMaterializedStoragePatch key patches).bind
          (storagePatchRootModel ctx parent)).getD _
      rw [← same, storageRootsFromPatchInputs_lookup ctx parent key patches ∅ table model.symm]
      cases lastMaterializedStoragePatch key patches <;> rfl

/-- The selected starting-root observation and slot sequence of the last materialized patch. -/
private def selectedStoragePatchInputs (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (key : Address) : Option (Option Hash32 × List (Bytes32 × U256)) :=
  let patches := materializeStoragePatches diff diff.storageAddressOrder
  (lastMaterializedStoragePatch key patches).map fun patch ↦
    (requestedStorageRootModel ctx parent patch.address patch.cleared,
      patch.slots)

/-- The selected model root is the root computed from the selected patch inputs, or the
empty root when no patch names the address. -/
private theorem selectedStorageRootModel_eq_inputs (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (key : Address) : selectedStorageRootModel ctx parent diff key =
      ((selectedStoragePatchInputs ctx parent diff key).bind fun chosen ↦
        storageRootFromPatchInputs ctx chosen.1 chosen.2).getD ctx.consts.emptyTrieRoot := by
  unfold selectedStorageRootModel selectedStoragePatchInputs
  dsimp only
  generalize lastMaterializedStoragePatch key
    (materializeStoragePatches diff diff.storageAddressOrder) = seen
  cases seen <;> rfl

/-- Equal selected storage inputs give equal complete roots for the two addresses on
the same successful preparation. -/
private theorem replayBlockDiffPrefix_same_root_of_equal_patch_inputs (ctx : ReadContext)
    (parent : Hash32) (diff : BlockDiff) (entry reached : ProviderReadCache)
    (computed : ComputedStorageRoots) (opened : IncrementalMPT)
    (sound : ProviderReadCache.Sound ctx parent entry)
    (completed :
      (replayBlockDiffPrefix ctx parent diff).run entry = (.ok (computed, opened), reached))
    (left right : Address)
    (same :
      selectedStoragePatchInputs ctx parent diff left =
        selectedStoragePatchInputs ctx parent diff right) :
    (computed[left]?).getD ctx.consts.emptyTrieRoot =
      (computed[right]?).getD ctx.consts.emptyTrieRoot := by
  rw [replayBlockDiffPrefix_root_eq_model ctx parent diff entry reached computed opened sound
      completed left,
    replayBlockDiffPrefix_root_eq_model ctx parent diff entry reached computed opened sound
      completed right,
    selectedStorageRootModel_eq_inputs, selectedStorageRootModel_eq_inputs, same]

/-- Compare the private model and actual preparation with the pinned W6 storage roots.
Both patches write the same slot from an empty root. Only the uncleared patch reads
the original account. The clear without a patch keeps the empty fallback. -/
private def storagePatchInputModelControl : Bool :=
  let consts := HashConsts.query (m := Id)
  let ctx : ReadContext := ⟨consts, ⟨∅⟩⟩
  let parent := consts.emptyTrieRoot
  let cold := Address.ofNat 23
  let cleared := Address.ofNat 41
  let absent := Address.ofNat 42
  let slot : Bytes32 := FixedBytes.ofNat 9
  let patch := (∅ : Std.ExtTreeMap Bytes32 U256).insert slot (U256.ofNat 29)
  let diff : BlockDiff :=
    ⟨∅, [], ((∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).insert cold patch).insert
      cleared patch, [cold, cleared],
      ((∅ : Std.ExtTreeMap Address (List Bytes32)).insert cold [slot]).insert cleared [slot],
      ∅, ((∅ : Std.ExtTreeSet Address).insert cleared).insert absent⟩
  let expected := Hash32.ofBytes32 (FixedBytes.ofNat
    0x89b575515eb98cfe301bf15530fcdd99684387e2250019aa7236afa6c9eb8c55)
  let modeled := storageRootsFromPatchInputs ctx parent
    (materializeStoragePatches diff diff.storageAddressOrder) ∅
  match (replayBlockDiffPrefix ctx parent diff).run ProviderReadCache.empty, modeled with
  | (.ok (roots, _), reached), some model =>
    roots.toList == model.toList && roots[cold]? == some expected &&
      roots[cleared]? == some expected && roots[absent]?.isNone &&
      selectedStorageRootModel ctx parent diff cold == expected &&
      selectedStorageRootModel ctx parent diff cleared == expected &&
      selectedStorageRootModel ctx parent diff absent == parent &&
      recordedStorageRoot reached cold == some parent &&
      (recordedStorageRoot reached cleared).isNone && (recordedStorageRoot reached absent).isNone
  | _, _ => false

#guard storagePatchInputModelControl

/-! W6 steps 4 and 5 use the trie and read tables reached after step 3. -/

/-- The first failed account setter of W6 step 4. -/
private structure ExplicitReplayFailure where
  /-- The address of the failed write. -/
  address : Address
  /-- The raw setter error. -/
  error : TrieError

/-- One explicit account change: the address and its new account, or `none` for a
tombstone. -/
private abbrev ExplicitAccountWrite := Address × Option Account

/-- The account changes of `diff` at the addresses of `order` that `diff` changes, in the order
of `order`. EELS `account_changes.items()` (`src/ethereum/forks/amsterdam/witness_state.py:199`)
at the pin. -/
private def orderedAccountWrites (diff : BlockDiff) (order : List Address) :
    List ExplicitAccountWrite :=
  order.filterMap fun address ↦ diff.accountChanges[address]?.map (address, ·)

/-- If `diff` has an account change at every address of `order`, then the writes have exactly
the addresses of `order`. -/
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

/-- A write `(address, change)` is in the list exactly when `address` is in `order` and `diff`
maps `address` to `change`. -/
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

/-- For a well-formed block diff, the writes on its account order have exactly the addresses of
that order. They contain exactly the entries of `accountChanges`, including tombstones. -/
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

/-- The storage root of an explicit account write. Use the computed root if present, otherwise
the empty trie root for a cleared address, otherwise the recorded root with the empty trie root
as the fallback. This selection makes no account read.
EELS `get_storage_root` (`src/ethereum/forks/amsterdam/witness_state.py:192–197`) at the pin. -/
private def explicitStorageRoot (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address) : Hash32 :=
  match computed[address]? with
  | some root => root
  | none => if address ∈ diff.storageClears then emptyRoot else recorded[address]?.getD emptyRoot

/-- A computed root is the selected root. -/
private theorem explicitStorageRoot_computed (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address) (root : Hash32)
    (found : computed[address]? = some root) :
    explicitStorageRoot emptyRoot diff computed recorded address = root := by
  simp only [explicitStorageRoot, found]

/-- With no computed root, a cleared address selects the empty trie root. -/
private theorem explicitStorageRoot_clear (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address)
    (missing : computed[address]? = none) (cleared : address ∈ diff.storageClears) :
    explicitStorageRoot emptyRoot diff computed recorded address = emptyRoot := by
  simp only [explicitStorageRoot, missing, ite_eq_left cleared]

/-- With no computed root, an uncleared address selects its recorded root with the empty trie
root as the fallback. -/
private theorem explicitStorageRoot_recorded (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address)
    (missing : computed[address]? = none) (uncleared : address ∉ diff.storageClears) :
    explicitStorageRoot emptyRoot diff computed recorded address =
      recorded[address]?.getD emptyRoot := by
  simp only [explicitStorageRoot, missing, ite_eq_right uncleared]

/-- The leaf value of an explicit account write. A present account encodes with the root of
`explicitStorageRoot`, and a tombstone gives no value.
EELS `src/ethereum/forks/amsterdam/witness_state.py:199–200` and
`src/ethereum/forks/amsterdam/incremental_mpt.py:425–429` at the pin. -/
private def explicitAccountValue (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (entry : ExplicitAccountWrite) :
    Option ByteArray :=
  entry.2.map fun account ↦
    STFSpec.StateCommit.encodeAccount account
      (explicitStorageRoot emptyRoot diff computed recorded entry.1)

/-- A tombstone gives no leaf value. -/
private theorem explicitAccountValue_tombstone (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (address : Address) :
    explicitAccountValue emptyRoot diff computed recorded (address, none) = none :=
  rfl

/-- Set the leaf value of one explicit account write at its address. No value deletes the
account. A setter error returns with the address.
EELS `src/ethereum/forks/amsterdam/witness_state.py:200` and
`src/ethereum/forks/amsterdam/incremental_mpt.py:405–442` at the pin. -/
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

/-- With no writes, the replay commits the supplied trie. -/
private theorem replayExplicitAccounts_nil (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (current : IncrementalMPT) :
    replayExplicitAccounts emptyRoot diff computed recorded current [] =
      .ok (mptRoot (m := Id) emptyRoot current) :=
  rfl

/-- If every write succeeds and reaches trie `reached`, the replay commits `reached`. -/
private theorem replayExplicitAccounts_finished (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (current reached : IncrementalMPT)
    (entries : List ExplicitAccountWrite)
    (completed :
      entries.foldlM (setExplicitAccount emptyRoot diff computed recorded) current = .ok reached) :
    replayExplicitAccounts emptyRoot diff computed recorded current entries =
      .ok (mptRoot (m := Id) emptyRoot reached) := by
  rw [replayExplicitAccounts, completed]
  rfl

/-- Suppose that the writes of `earlier` reach trie `reached` and the setter for `entry` fails on
`reached`. Then the replay returns the address of `entry` with the raw error for every list
`later`. -/
private theorem replayExplicitAccounts_first_failure (emptyRoot : Hash32) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (recorded : AddressRoots) (initial reached : IncrementalMPT)
    (earlier later : List ExplicitAccountWrite) (entry : ExplicitAccountWrite)
    (problem : TrieError)
    (prefixDone :
      earlier.foldlM (setExplicitAccount emptyRoot diff computed recorded) initial = .ok reached)
    (failed : mptSet (m := Id) reached entry.1.toBytes.toByteArray
      (explicitAccountValue emptyRoot diff computed recorded entry) = .error problem) :
    replayExplicitAccounts emptyRoot diff computed recorded initial (earlier ++ entry :: later) =
      .error ⟨entry.1, problem⟩ := by
  simp only [replayExplicitAccounts, List.foldlM_append, prefixDone]
  change ((entry :: later).foldlM (setExplicitAccount emptyRoot diff computed recorded)
    reached).map _ = _
  rw [List.foldlM_cons, setExplicitAccount, failed]
  rfl

/-- W6 steps 4 and 5. Apply the account changes of `diff` in its account order with the address
table of the cache, then commit the root. The cache is unchanged on success and failure.
EELS `src/ethereum/forks/amsterdam/witness_state.py:192–202` at the pin. -/
private def finalizeBlockDiff (consts : HashConsts) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (afterImplicit : IncrementalMPT) :
    StateM ProviderReadCache (Except ExplicitReplayFailure Hash32) :=
  fun cache ↦
    (replayExplicitAccounts consts.emptyTrieRoot diff computed cache.addresses afterImplicit
      (orderedAccountWrites diff diff.accountOrder), cache)

/-- Finalization runs `replayExplicitAccounts` on the ordered account writes with the address
table of the cache and returns the cache. -/
private theorem finalizeBlockDiff_run (consts : HashConsts) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (afterImplicit : IncrementalMPT)
    (cache : ProviderReadCache) :
    (finalizeBlockDiff consts diff computed afterImplicit).run cache =
      (replayExplicitAccounts consts.emptyTrieRoot diff computed cache.addresses afterImplicit
        (orderedAccountWrites diff diff.accountOrder), cache) :=
  rfl

/-- Finalization returns the input cache. -/
private theorem finalizeBlockDiff_preserves_cache (consts : HashConsts) (diff : BlockDiff)
    (computed : ComputedStorageRoots) (afterImplicit : IncrementalMPT)
    (cache : ProviderReadCache) :
    ((finalizeBlockDiff consts diff computed afterImplicit).run cache).2 = cache :=
  rfl

/-! W6 step 3 and composition on a supplied eligible address order. -/

/-- The first failed implicit account rewrite of W6 step 3. -/
private inductive ImplicitReplayFailure where
  /-- The original account read of `address` failed. -/
  | originalAccount (address : Address) (error : WitnessError)
  /-- The setter for the rewritten account leaf failed with a raw `TrieError`. -/
  | accountWrite (address : Address) (error : TrieError)

/-- Read the original account before rewriting its storage root.
EELS `src/ethereum/forks/amsterdam/witness_state.py:183–190` at the pin. -/
private def rewriteImplicitAccount (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (current : IncrementalMPT) :
    StateM ProviderReadCache (Except ImplicitReplayFailure IncrementalMPT) := fun cache ↦
  let (found, reached) := (readCachedAccount ctx parent address).run cache
  match found with
  | .error problem => (.error (.originalAccount address problem), reached)
  | .ok none => (.ok current, reached)
  | .ok (some account) =>
    let storageRoot := (computed[address]?).getD ctx.consts.emptyTrieRoot
    let encoded := STFSpec.StateCommit.encodeAccount account storageRoot
    ((mptSet (m := Id) current address.toBytes.toByteArray (some encoded)).mapError
        (.accountWrite address),
      reached)

/-- W6 step 3 on a supplied address order. Rewrite each address in list order, and pass the trie
and the reached tables to the next address. The first failure stops the replay.
EELS `src/ethereum/forks/amsterdam/witness_state.py:180–190` at the pin. -/
private def replaySuppliedImplicit (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) :
    List Address → IncrementalMPT →
      StateM ProviderReadCache (Except ImplicitReplayFailure IncrementalMPT)
  | [], current => pure (.ok current)
  | address :: later, current => fun cache ↦
    match (rewriteImplicitAccount ctx parent computed address current).run cache with
    | (.error problem, reached) => (.error problem, reached)
    | (.ok next, reached) => (replaySuppliedImplicit ctx parent computed later next).run reached

/-- Record the exact W3 address key after successful read-trie acquisition.
EELS `src/ethereum/forks/amsterdam/witness_state.py:102–104,180–184`. -/
private def reachedReadKey (ctx : ReadContext) (parent : Hash32) (address : Address)
    (cache : ProviderReadCache) : List ByteArray :=
  match ((acquireReadTrie ctx parent).run cache.tries).1 with
  | .error _ => []
  | .ok _ => [address.toBytes.toByteArray]

/-- The existing implicit replay outcome and its reached read cache. -/
private abbrev ImplicitTraceResult :=
  Except ImplicitReplayFailure IncrementalMPT × ProviderReadCache

/-- Collect the ordered W3 keys of a supplied implicit schedule and stop at its first
failure. This private observation model projects to the existing replay. -/
private def tracedSuppliedImplicit (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) :
    List Address → IncrementalMPT → ProviderReadCache → List ByteArray × ImplicitTraceResult
  | [], current, cache => ([], (.ok current, cache))
  | address :: later, current, cache =>
    let keys := reachedReadKey ctx parent address cache
    match (rewriteImplicitAccount ctx parent computed address current).run cache with
    | (.error problem, reached) => (keys, (.error problem, reached))
    | (.ok next, reached) =>
      let (tailKeys, result) := tracedSuppliedImplicit ctx parent computed later next reached
      (keys ++ tailKeys, result)

/-- Dropping the address observation retains the complete replay result and reached cache. -/
private theorem tracedSuppliedImplicit_erases (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (schedule : List Address) (current : IncrementalMPT)
    (cache : ProviderReadCache) :
    (tracedSuppliedImplicit ctx parent computed schedule current cache).2 =
      (replaySuppliedImplicit ctx parent computed schedule current).run cache := by
  induction schedule generalizing current cache with
  | nil => rfl
  | cons address later ih =>
    simp only [tracedSuppliedImplicit, replaySuppliedImplicit, StateT.run]
    cases rewriteImplicitAccount ctx parent computed address current cache with
    | mk observed reached =>
      cases observed with
      | error _ => rfl
      | ok next =>
        exact ih next reached

/-- A sound memo and a successful fresh parent acquisition give the exact address key. -/
private theorem reachedReadKey_exact (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cache : ProviderReadCache) (sound : ReadMemo.Sound ctx cache.tries)
    (trie : IncrementalMPT) (fresh : freshReadTrie ctx parent = .ok trie) :
    reachedReadKey ctx parent address cache = [address.toBytes.toByteArray] := by
  have actual := (acquireReadTrie_correct ctx parent cache.tries sound).1
  rw [fresh] at actual
  rw [reachedReadKey, actual]

/-- A reached failure returns the current address observation and stops before the tail. -/
private theorem tracedSuppliedImplicit_first_failure (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (later : List Address)
    (current : IncrementalMPT) (before reached : ProviderReadCache)
    (problem : ImplicitReplayFailure)
    (failed : (rewriteImplicitAccount ctx parent computed address current).run before =
      (.error problem, reached)) :
    tracedSuppliedImplicit ctx parent computed (address :: later) current before =
      (reachedReadKey ctx parent address before, (.error problem, reached)) := by
  rw [tracedSuppliedImplicit, failed]

/-- A successful prefix appends the remaining observations. A failed prefix keeps its
observations, error and reached cache. -/
private theorem tracedSuppliedImplicit_append (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (earlier later : List Address) (current : IncrementalMPT)
    (cache : ProviderReadCache) :
    tracedSuppliedImplicit ctx parent computed (earlier ++ later) current cache =
      match tracedSuppliedImplicit ctx parent computed earlier current cache with
      | (keys, (.error problem, reached)) => (keys, (.error problem, reached))
      | (keys, (.ok changed, reached)) =>
        let (laterKeys, result) := tracedSuppliedImplicit ctx parent computed later changed reached
        (keys ++ laterKeys, result) := by
  induction earlier generalizing current cache with
  | nil =>
    simp only [List.nil_append, tracedSuppliedImplicit]
  | cons address earlier ih =>
    simp only [List.cons_append, tracedSuppliedImplicit, StateT.run]
    cases rewriteImplicitAccount ctx parent computed address current cache with
    | mk observed reached =>
      cases observed with
      | error _ => rfl
      | ok changed =>
        dsimp only
        rw [ih]
        cases tracedSuppliedImplicit ctx parent computed earlier changed reached with
        | mk keys details =>
          cases details with
          | mk outcome after =>
            cases outcome with
            | error _ => rfl
            | ok next =>
              cases tracedSuppliedImplicit ctx parent computed later next after
              simp only [List.append_assoc]

/-- Control for two absent accounts in supplied order and a failed acquisition before the
first address key. -/
private def tracedSuppliedImplicit_control : Bool :=
  let consts := HashConsts.query (m := Id)
  let ctx : ReadContext := ⟨consts, ⟨∅⟩⟩
  let first := Address.ofNat 23
  let second := Address.ofNat 17
  let missing := Hash32.ofBytes32 (FixedBytes.ofNat 19)
  let cache := ProviderReadCache.empty
  match freshReadTrie ctx consts.emptyTrieRoot with
  | .error _ => false
  | .ok trie =>
    let observed := tracedSuppliedImplicit ctx consts.emptyTrieRoot ∅ [first, second] trie cache
    let failed := tracedSuppliedImplicit ctx missing ∅ [first, second] trie cache
    match observed, failed with
    | (keys, (.ok _, reached)),
        ([], (.error (.originalAccount address (.missing (.node root))), after)) =>
      keys == [first.toBytes.toByteArray, second.toBytes.toByteArray] &&
        reached.addresses[first]? == some consts.emptyTrieRoot &&
        reached.addresses[second]? == some consts.emptyTrieRoot &&
        address == first && root == missing && after.addresses.isEmpty && after.tries.isEmpty
    | _, _ => false

#guard tracedSuppliedImplicit_control

/-- A failed original account read returns `.originalAccount` with the address and the
complete error, and the reached cache. -/
private theorem rewriteImplicitAccount_read_failure (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (current : IncrementalMPT)
    (before reached : ProviderReadCache) (problem : WitnessError)
    (failed : (readCachedAccount ctx parent address).run before = (.error problem, reached)) :
    (rewriteImplicitAccount ctx parent computed address current).run before =
      (.error (.originalAccount address problem), reached) := by
  simp only [StateT.run] at failed
  simp only [rewriteImplicitAccount, StateT.run, failed]

/-- An absent original account keeps the trie and returns the reached cache. -/
private theorem rewriteImplicitAccount_absent (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (current : IncrementalMPT)
    (before reached : ProviderReadCache)
    (absent : (readCachedAccount ctx parent address).run before = (.ok none, reached)) :
    (rewriteImplicitAccount ctx parent computed address current).run before =
      (.ok current, reached) := by
  simp only [StateT.run] at absent
  simp only [rewriteImplicitAccount, StateT.run, absent]

/-- A present original account is rewritten with the computed root of its address, with the
empty trie root as the fallback. A setter error returns `.accountWrite` with the address. Both
cases return the reached cache. -/
private theorem rewriteImplicitAccount_present (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (current : IncrementalMPT)
    (before reached : ProviderReadCache) (account : Account)
    (found : (readCachedAccount ctx parent address).run before = (.ok (some account), reached)) :
    (rewriteImplicitAccount ctx parent computed address current).run before =
      ((mptSet (m := Id) current address.toBytes.toByteArray
        (some (STFSpec.StateCommit.encodeAccount account
          ((computed[address]?).getD ctx.consts.emptyTrieRoot)))).mapError
          (.accountWrite address), reached) := by
  simp only [StateT.run] at found
  simp only [rewriteImplicitAccount, StateT.run, found]

/-- A successful implicit rewrite acquired the original account read trie for its address. -/
private theorem reachedReadKey_of_rewrite_success (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (current next : IncrementalMPT)
    (before reached : ProviderReadCache)
    (success : (rewriteImplicitAccount ctx parent computed address current).run before =
      (.ok next, reached)) :
    reachedReadKey ctx parent address before = [address.toBytes.toByteArray] := by
  cases acquisition : (acquireReadTrie ctx parent).run before.tries with
  | mk outcome memo =>
    cases outcome with
    | ok trie => simp only [reachedReadKey.eq_def, acquisition]
    | error problem =>
      have readFailure : (readCachedAccount ctx parent address).run before =
          (.error (trieReadError parent problem),
            ⟨before.addresses, memo⟩) := by
        change (let observed := (readAccount ctx parent address before.addresses).run before.tries
          (observed.1.1, ProviderReadCache.mk observed.1.2 observed.2)) = _
        rw [readAccount_run, readTriePath_run, acquisition]
        rfl
      have rewriteFailure :=
        rewriteImplicitAccount_read_failure ctx parent computed address current before _ _
          readFailure
      rw [rewriteFailure] at success
      cases success

/-- Successful implicit replay contributes exactly one W3 key per supplied address, in order. -/
private theorem tracedSuppliedImplicit_success_keys (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (schedule : List Address)
    (current final : IncrementalMPT) (cache reached : ProviderReadCache)
    (success : (tracedSuppliedImplicit ctx parent computed schedule current cache).2 =
      (.ok final, reached)) :
    (tracedSuppliedImplicit ctx parent computed schedule current cache).1 =
      schedule.map (fun address ↦ address.toBytes.toByteArray) := by
  induction schedule generalizing current cache with
  | nil => rfl
  | cons address later ih =>
    cases step : (rewriteImplicitAccount ctx parent computed address current).run cache with
    | mk outcome after =>
      cases outcome with
      | error problem =>
        simp only [tracedSuppliedImplicit.eq_2, step] at success
        cases success
      | ok next =>
        have key := reachedReadKey_of_rewrite_success ctx parent computed address current next
          cache after step
        have tailSuccess : (tracedSuppliedImplicit ctx parent computed later next after).2 =
            (.ok final, reached) := by
          simpa only [tracedSuppliedImplicit.eq_2, step] using success
        have tailKeys := ih next after tailSuccess
        simp only [tracedSuppliedImplicit.eq_2, step, key, tailKeys, List.map_cons,
          List.singleton_append]

/-- If the rewrite of the first address fails, the replay returns that failure and the reached
cache. -/
private theorem replaySuppliedImplicit_first_failure (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (later : List Address)
    (current : IncrementalMPT) (before reached : ProviderReadCache)
    (problem : ImplicitReplayFailure)
    (failed : (rewriteImplicitAccount ctx parent computed address current).run before =
      (.error problem, reached)) :
    (replaySuppliedImplicit ctx parent computed (address :: later) current).run before =
      (.error problem, reached) := by
  simp only [StateT.run] at failed
  simp only [replaySuppliedImplicit, StateT.run, failed]

/-- The replay of `earlier ++ later` replays `earlier`. A failure returns with its reached
cache. A success continues with `later` on the reached trie and cache. -/
private theorem replaySuppliedImplicit_append (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (earlier later : List Address) (current : IncrementalMPT)
    (cache : ProviderReadCache) :
    (replaySuppliedImplicit ctx parent computed (earlier ++ later) current).run cache =
      match (replaySuppliedImplicit ctx parent computed earlier current).run cache with
      | (.error problem, reached) => (.error problem, reached)
      | (.ok changed, reached) =>
        (replaySuppliedImplicit ctx parent computed later changed).run reached := by
  induction earlier generalizing current cache with
  | nil => rfl
  | cons address earlier ih =>
    simp only [List.cons_append, replaySuppliedImplicit, StateT.run]
    cases rewriteImplicitAccount ctx parent computed address current cache with
    | mk observed reached =>
      cases observed with
      | error _ => rfl
      | ok changed => exact ih changed reached

/-- Suppose that the replay of `earlier` reaches trie `prepared` with cache `reached`, and the
rewrite of `address` on `prepared` fails with cache `after`. Then the replay of
`earlier ++ address :: later` returns that failure and `after`. -/
private theorem replaySuppliedImplicit_first_reached_failure (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (earlier later : List Address) (address : Address)
    (current prepared : IncrementalMPT) (entry reached after : ProviderReadCache)
    (problem : ImplicitReplayFailure)
    (earlierDone : (replaySuppliedImplicit ctx parent computed earlier current).run entry =
      (.ok prepared, reached))
    (failed : (rewriteImplicitAccount ctx parent computed address prepared).run reached =
      (.error problem, after)) :
    (replaySuppliedImplicit ctx parent computed (earlier ++ address :: later) current).run entry =
      (.error problem, after) := by
  rw [replaySuppliedImplicit_append, earlierDone]
  exact replaySuppliedImplicit_first_failure ctx parent computed address later prepared reached
    after problem failed

/-- The reached cache preserves the recorded storage root of every address outside the supplied
implicit order, even when replay fails. -/
private theorem implicitKeepsUnlistedRecord (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (order : List Address) (current : IncrementalMPT)
    (cache : ProviderReadCache) (key : Address) (unlisted : key ∉ order) :
    recordedStorageRoot ((replaySuppliedImplicit ctx parent computed order current).run cache).2
        key = recordedStorageRoot cache key := by
  have rewriteKeeps (address : Address) (trie : IncrementalMPT) (before : ProviderReadCache)
      (different : key ≠ address) :
      recordedStorageRoot ((rewriteImplicitAccount ctx parent computed address trie).run before).2
          key = recordedStorageRoot before key := by
    have readKeeps := readCachedAccount_keepsBinding ctx parent address key before different
    generalize read : (readCachedAccount ctx parent address).run before = observed at readKeeps
    obtain ⟨answer, reached⟩ := observed
    rcases answer with problem | (_ | account)
    · rw [rewriteImplicitAccount_read_failure _ _ _ _ _ _ _ _ read]
      exact readKeeps
    · rw [rewriteImplicitAccount_absent _ _ _ _ _ _ _ read]
      exact readKeeps
    · rw [rewriteImplicitAccount_present _ _ _ _ _ _ _ _ read]
      exact readKeeps
  induction order generalizing current cache with
  | nil => rfl
  | cons address later ih =>
    have neither : key ≠ address ∧ key ∉ later := by
      simpa only [List.mem_cons, not_or] using unlisted
    have kept := rewriteKeeps address current cache neither.1
    change recordedStorageRoot
      (match (rewriteImplicitAccount ctx parent computed address current).run cache with
      | (.error problem, reached) => (Except.error problem, reached)
      | (.ok next, reached) =>
        (replaySuppliedImplicit ctx parent computed later next).run reached).2 key =
      recordedStorageRoot cache key
    generalize (rewriteImplicitAccount ctx parent computed address current).run cache =
      observed at kept ⊢
    obtain ⟨answer, reached⟩ := observed
    cases answer with
    | error problem => exact kept
    | ok next => exact (ih next reached neither.2).trans kept

/-- The storage root selected for a listed explicit write agrees before and after implicit
replay when every address in the supplied implicit order has no explicit account change. -/
private theorem orderedExplicitRootAfterImplicit (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (computed : ComputedStorageRoots) (order : List Address)
    (current : IncrementalMPT) (cache : ProviderReadCache) (entry : ExplicitAccountWrite)
    (eligible : ∀ address ∈ order, diff.accountChanges[address]? = none)
    (listed : entry ∈ orderedAccountWrites diff diff.accountOrder) :
    let reached := ((replaySuppliedImplicit ctx parent computed order current).run cache).2
    explicitStorageRoot ctx.consts.emptyTrieRoot diff computed reached.addresses entry.1 =
      explicitStorageRoot ctx.consts.emptyTrieRoot diff computed cache.addresses entry.1 := by
  let reached := ((replaySuppliedImplicit ctx parent computed order current).run cache).2
  let empty := ctx.consts.emptyTrieRoot
  change explicitStorageRoot empty diff computed reached.addresses entry.1 =
    explicitStorageRoot empty diff computed cache.addresses entry.1
  cases found : computed[entry.1]? with
  | some storageRoot =>
    rw [explicitStorageRoot_computed empty diff computed reached.addresses _ storageRoot found,
      explicitStorageRoot_computed empty diff computed cache.addresses _ storageRoot found]
  | none =>
    by_cases cleared : entry.1 ∈ diff.storageClears
    · rw [explicitStorageRoot_clear empty diff computed reached.addresses _ found cleared,
        explicitStorageRoot_clear empty diff computed cache.addresses _ found cleared]
    · have unlisted : entry.1 ∉ order := by
        intro member
        have changed := ((orderedAccountWrites_contains diff diff.accountOrder
          entry.1 entry.2).mp listed).2
        rw [eligible entry.1 member] at changed
        cases changed
      have kept :=
        implicitKeepsUnlistedRecord ctx parent computed order current cache entry.1 unlisted
      rw [explicitStorageRoot_recorded empty diff computed reached.addresses _ found cleared,
        explicitStorageRoot_recorded empty diff computed cache.addresses _ found cleared]
      exact congrArg (fun binding : Option Hash32 ↦ binding.getD empty) kept

/-- The first failure of `replaySuppliedRoot`, tagged by its phase. -/
private inductive SuppliedRootReplayFailure where
  /-- W6 steps 1 and 2 failed. -/
  | preparation (problem : PreparationFailure)
  /-- W6 step 3 failed. -/
  | implicitAccount (problem : ImplicitReplayFailure)
  /-- W6 step 4 failed. -/
  | explicitAccount (problem : ExplicitReplayFailure)

/-- Replay the block diff with the caller's eligible order for the implicit rewrites.
EELS `src/ethereum/forks/amsterdam/witness_state.py:139–202` at the pin. -/
private def replaySuppliedRoot (ctx : ReadContext) (parent : Hash32) (diff : BlockDiff)
    (schedule : List Address) :
    StateM ProviderReadCache (Except SuppliedRootReplayFailure Hash32) := fun cache ↦
  match (replayBlockDiffPrefix ctx parent diff).run cache with
  | (.error problem, reached) => (.error (.preparation problem), reached)
  | (.ok (roots, accounts), reached) =>
    match (replaySuppliedImplicit ctx parent roots schedule accounts).run reached with
    | (.error problem, after) => (.error (.implicitAccount problem), after)
    | (.ok changed, after) =>
      let (final, retained) := (finalizeBlockDiff ctx.consts diff roots changed).run after
      (final.mapError .explicitAccount, retained)

/-- Project the first reached replay failure. Setter diagnostics retain the root of their
original trie acquisition and earlier typed failures pass through. -/
private def projectWitnessReplayError (parent : Hash32) : SuppliedRootReplayFailure → WitnessError
  | .preparation (.prerequisite _ error) => error
  | .preparation (.storageAcquisition _ _ error) => error
  | .preparation (.storageWrite _ requested _ error) => trieReadError requested error
  | .preparation (.parentAcquisition _ error) => error
  | .implicitAccount (.originalAccount _ error) => error
  | .implicitAccount (.accountWrite _ error) => trieReadError parent error
  | .explicitAccount reached => trieReadError parent reached.error

/-- Replay the whole supplied-order root computation and project its first failure, keeping the
reached read cache. -/
private def replayRootWithError (ctx : ReadContext) (parent : Hash32) (diff : BlockDiff)
    (schedule : List Address) :
    StateM ProviderReadCache (Except WitnessError Hash32) := fun cache ↦
  let (result, reached) := (replaySuppliedRoot ctx parent diff schedule).run cache
  (result.mapError (projectWitnessReplayError parent), reached)

/-- Projecting the result keeps the complete cache returned by the replay. -/
private theorem replayRootWithError_run (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (schedule : List Address) (cache : ProviderReadCache) :
    (replayRootWithError ctx parent diff schedule).run cache =
      let (result, reached) := (replaySuppliedRoot ctx parent diff schedule).run cache
      (result.mapError (projectWitnessReplayError parent), reached) := rfl

/-- A failed preparation returns `.preparation` with its failure and the reached cache. -/
private theorem replaySuppliedRoot_preparation_failure (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (schedule : List Address) (cache reached : ProviderReadCache)
    (problem : PreparationFailure)
    (failed : (replayBlockDiffPrefix ctx parent diff).run cache = (.error problem, reached)) :
    (replaySuppliedRoot ctx parent diff schedule).run cache =
      (.error (.preparation problem), reached) := by
  simp only [StateT.run] at failed
  simp only [replaySuppliedRoot, StateT.run, failed]

/-- If preparation succeeds and the implicit rewrites fail with cache `after`, the replay
returns `.implicitAccount` with that failure and `after`. -/
private theorem replaySuppliedRoot_implicit_failure (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (schedule : List Address) (cache reached after : ProviderReadCache)
    (roots : ComputedStorageRoots) (accounts : IncrementalMPT) (problem : ImplicitReplayFailure)
    (prefixDone : (replayBlockDiffPrefix ctx parent diff).run cache =
      (.ok (roots, accounts), reached))
    (failed : (replaySuppliedImplicit ctx parent roots schedule accounts).run reached =
      (.error problem, after)) :
    (replaySuppliedRoot ctx parent diff schedule).run cache =
      (.error (.implicitAccount problem), after) := by
  simp only [StateT.run] at prefixDone failed
  simp only [replaySuppliedRoot, StateT.run, prefixDone, failed]

/-- If preparation and the implicit rewrites succeed with cache `after`, the replay returns
the finalization result with its failure tagged `.explicitAccount`, and `after`. -/
private theorem replaySuppliedRoot_complete_suffix (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (schedule : List Address) (cache reached after : ProviderReadCache)
    (roots : ComputedStorageRoots) (accounts changed : IncrementalMPT)
    (prefixDone : (replayBlockDiffPrefix ctx parent diff).run cache =
      (.ok (roots, accounts), reached))
    (implicitDone : (replaySuppliedImplicit ctx parent roots schedule accounts).run reached =
      (.ok changed, after)) :
    (replaySuppliedRoot ctx parent diff schedule).run cache =
      (((finalizeBlockDiff ctx.consts diff roots changed).run after).1.mapError .explicitAccount,
        after) := by
  have kept := finalizeBlockDiff_preserves_cache ctx.consts diff roots changed after
  simp only [StateT.run] at prefixDone implicitDone kept
  simp only [replaySuppliedRoot, StateT.run, prefixDone, implicitDone]
  cases observed : finalizeBlockDiff ctx.consts diff roots changed after with
  | mk result retained =>
    rw [observed] at kept
    exact Prod.ext rfl kept

/-- An implicit rewrite from a sound memo returns a sound memo, the one reached by its
original-account read. -/
private theorem rewriteImplicitAccount_sound (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (address : Address) (current : IncrementalMPT)
    (cache : ProviderReadCache) (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent
      ((rewriteImplicitAccount ctx parent computed address current).run cache).2 := by
  have readSound : ProviderReadCache.Sound ctx parent
      ((readCachedAccount ctx parent address).run cache).2 :=
    readAccount_sound ctx parent address cache.addresses cache.tries sound.1 sound.2
  change ProviderReadCache.Sound ctx parent
    (rewriteImplicitAccount ctx parent computed address current cache).2
  rw [rewriteImplicitAccount.eq_def]
  rcases observed : (readCachedAccount ctx parent address).run cache with ⟨reply, reached⟩
  rw [observed] at readSound
  cases reply with
  | error problem => exact readSound
  | ok account =>
    cases account with
    | none => exact readSound
    | some account => exact readSound

/-- Each reached implicit rewrite keeps the memo sound, including the first failed rewrite. -/
private theorem replaySuppliedImplicit_sound (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots) (schedule : List Address) (current : IncrementalMPT)
    (cache : ProviderReadCache) (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent
      ((replaySuppliedImplicit ctx parent computed schedule current).run cache).2 := by
  induction schedule generalizing current cache with
  | nil => exact sound
  | cons address later ih =>
    have stepSound := rewriteImplicitAccount_sound ctx parent computed address current cache sound
    rcases seen : (rewriteImplicitAccount ctx parent computed address current).run cache with
      ⟨reply, reached⟩
    rw [seen] at stepSound
    change ProviderReadCache.Sound ctx parent (match
      (rewriteImplicitAccount ctx parent computed address current).run cache with
      | (.error problem, reached) =>
        ((.error problem, reached) :
          Except ImplicitReplayFailure IncrementalMPT × ProviderReadCache)
      | (.ok next, reached) =>
        (replaySuppliedImplicit ctx parent computed later next).run reached).2
    rw [seen]
    cases reply with
    | error problem => exact stepSound
    | ok next => exact ih next reached stepSound

/-- W6 keeps the read memo sound at the original parent for every reached reply.
Preparation and implicit replay preserve soundness. Finalization keeps the reached memo. -/
private theorem replaySuppliedRoot_sound (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (schedule : List Address) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ProviderReadCache.Sound ctx parent
      ((replaySuppliedRoot ctx parent diff schedule).run cache).2 := by
  have prefixSound := replayBlockDiffPrefix_sound ctx parent diff cache sound
  rcases prefixRun : (replayBlockDiffPrefix ctx parent diff).run cache with
    ⟨problem | ⟨roots, accounts⟩, reached⟩
  · rw [replaySuppliedRoot_preparation_failure ctx parent diff schedule cache reached problem
      prefixRun]
    simpa only [prefixRun] using prefixSound
  · rw [prefixRun] at prefixSound
    have implicitSound :=
      replaySuppliedImplicit_sound ctx parent roots schedule accounts reached prefixSound
    rcases implicit : (replaySuppliedImplicit ctx parent roots schedule accounts).run reached with
      ⟨problem | changed, after⟩
    · rw [replaySuppliedRoot_implicit_failure ctx parent diff schedule cache reached after roots
        accounts problem prefixRun implicit]
      simpa only [implicit] using implicitSound
    · rw [replaySuppliedRoot_complete_suffix ctx parent diff schedule cache reached after roots
        accounts changed prefixRun implicit]
      simpa only [implicit] using implicitSound

/-- The complete root selection result from a clear or a fresh original-account
observation. -/
private def requestedStorageRootResult (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cleared : Bool) : Except WitnessError Hash32 :=
  if cleared then .ok ctx.consts.emptyTrieRoot
  else (freshAccountRead ctx parent address).1.map
    (fun _ ↦ (freshStorageRoot ctx parent address).getD ctx.consts.emptyTrieRoot)

/-- Root selection at a sound memo returns the fresh typed result. A recorded root
supplies a successful original-account observation. -/
private theorem chooseStorageReplayRoot_result_eq_fresh (ctx : ReadContext) (parent : Hash32)
    (address : Address) (cleared : Bool) (cache : ProviderReadCache)
    (sound : ProviderReadCache.Sound ctx parent cache) :
    ((chooseStorageReplayRoot ctx parent address cleared).run cache).1 =
      requestedStorageRootResult ctx parent address cleared := by
  cases cleared
  · rw [requestedStorageRootResult]
    simp only [Bool.false_eq_true, ite_false]
    cases recorded : recordedStorageRoot cache address with
    | some root =>
      rw [chooseStorageReplayRoot_hit ctx parent address cache root recorded]
      have fresh : freshStorageRoot ctx parent address = some root :=
        sound.1 address root recorded
      have agrees := freshAccountRead_root_toOption ctx parent address
      rw [fresh] at agrees ⊢
      generalize (freshAccountRead ctx parent address).1 = observed at agrees ⊢
      cases observed <;> (first | rfl | cases agrees)
    | none =>
      rcases read : (readCachedAccount ctx parent address).run cache with ⟨observed, reached⟩
      rw [chooseStorageReplayRoot_cold ctx parent address cache reached observed recorded read]
      let codes : CodeDB := ⟨∅⟩
      let noRoot : RootProvider := fun _ ↦ pure (.ok parent)
      have reachedReply := providerAccount_result ctx parent codes noRoot address cache sound
      change ((readCachedAccount ctx parent address).run cache).1 = _ at reachedReply
      rw [read] at reachedReply
      change observed = _ at reachedReply
      have reachedRoot :=
        accountReadRecordedRoots ctx parent codes noRoot address cache sound address
      change recordedStorageRoot ((readCachedAccount ctx parent address).run cache).2 address =
        (if address = address then (freshStorageRoot ctx parent address).or
          (recordedStorageRoot cache address)
        else recordedStorageRoot cache address) at reachedRoot
      simp only [read, ite_true, recorded, Option.or_none] at reachedRoot
      change observed.map (fun _ ↦ (recordedStorageRoot reached address).getD
        ctx.consts.emptyTrieRoot) = _
      rw [reachedRoot, reachedReply]
  · rfl

/-- At two sound memos, one storage patch replay returns the same typed result. -/
private theorem replayStoragePatch_result_eq (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch)
    (left right : ProviderReadCache)
    (leftSound : ProviderReadCache.Sound ctx parent left)
    (rightSound : ProviderReadCache.Sound ctx parent right) :
    ((replayStoragePatch ctx parent patch).run left).1 =
      ((replayStoragePatch ctx parent patch).run right).1 := by
  let address := patch.address
  let cleared := patch.cleared
  have same :=
    (chooseStorageReplayRoot_result_eq_fresh ctx parent address cleared left leftSound).trans
      (chooseStorageReplayRoot_result_eq_fresh ctx parent address cleared right rightSound).symm
  rcases first : (chooseStorageReplayRoot ctx parent address cleared).run left with
    ⟨problem | base, reachedLeft⟩ <;>
    rcases second : (chooseStorageReplayRoot ctx parent address cleared).run right with
      ⟨error | other, reachedRight⟩
  all_goals rw [first, second] at same
  · obtain rfl := Except.error.inj same
    simp only [StateT.run] at first second ⊢
    rw [replayStoragePatch.eq_def, replayStoragePatch.eq_def]
    change (match chooseStorageReplayRoot ctx parent address cleared left with
        | (.error problem, reached) =>
          (Except.error (PreparationFailure.prerequisite address problem), reached)
        | (.ok requested, reached) => _).1 =
      (match chooseStorageReplayRoot ctx parent address cleared right with
        | (.error problem, reached) =>
          (Except.error (PreparationFailure.prerequisite address problem), reached)
        | (.ok requested, reached) => _).1
    rw [first, second]
  · cases same
  · cases same
  · obtain rfl := Except.ok.inj same
    rw [replayStoragePatch_after_selection ctx parent patch left reachedLeft base first,
      replayStoragePatch_after_selection ctx parent patch right reachedRight base second]

/-- At two sound memos, the ordered storage replay returns the same typed result. -/
private theorem replayOrderedStorage_result_eq (ctx : ReadContext) (parent : Hash32)
    (rows : List OrderedStoragePatch)
    (initial : ComputedStorageRoots) (left right : ProviderReadCache)
    (leftSound : ProviderReadCache.Sound ctx parent left)
    (rightSound : ProviderReadCache.Sound ctx parent right) :
    ((replayOrderedStorage ctx parent rows initial).run left).1 =
      ((replayOrderedStorage ctx parent rows initial).run right).1 := by
  induction rows generalizing initial left right with
  | nil => rfl
  | cons patch remaining ih =>
    have same := replayStoragePatch_result_eq ctx parent patch left right leftSound rightSound
    have leftKept := replayStoragePatch_sound ctx parent patch left leftSound
    have rightKept := replayStoragePatch_sound ctx parent patch right rightSound
    simp only [StateT.run] at same leftKept rightKept ⊢
    rw [replayOrderedStorage.eq_def]
    dsimp only
    split <;> rename_i actualA
    all_goals
      split <;> rename_i actualB
      all_goals
        simp only [StateT.run] at actualA actualB
        rw [actualA, actualB] at same
        rw [actualA] at leftKept
        rw [actualB] at rightKept
        cases same <;> (first | rfl | exact ih _ _ _ leftKept rightKept)

/-- For the same storage order, sound memos give the same typed preparation result,
including its complete root table and opened parent on success. -/
private theorem replayBlockDiffPrefix_result_eq (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff)
    (left right : ProviderReadCache)
    (leftSound : ProviderReadCache.Sound ctx parent left)
    (rightSound : ProviderReadCache.Sound ctx parent right) :
    ((replayBlockDiffPrefix ctx parent diff).run left).1 =
      ((replayBlockDiffPrefix ctx parent diff).run right).1 := by
  let rows := materializeStoragePatches diff diff.storageAddressOrder
  have same := replayOrderedStorage_result_eq ctx parent rows ∅ left right leftSound rightSound
  rcases first : (replayOrderedStorage ctx parent rows ∅).run left with
    ⟨error | table, reachedA⟩ <;>
    rcases second : (replayOrderedStorage ctx parent rows ∅).run right with
      ⟨fault | roots, reachedB⟩
  all_goals rw [first, second] at same
  · obtain rfl := Except.error.inj same
    rw [replayBlockDiffPrefix_first_failure ctx parent diff left reachedA error first,
      replayBlockDiffPrefix_first_failure ctx parent diff right reachedB error second]
  · cases same
  · cases same
  · obtain rfl := Except.ok.inj same
    rw [replayBlockDiffPrefix_parent_acquisition ctx parent diff left reachedA table first,
      replayBlockDiffPrefix_parent_acquisition ctx parent diff right reachedB table second]

/-- At two sound memos, one implicit account rewrite returns the same typed result. -/
private theorem rewriteImplicitAccount_result_eq (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots)
    (address : Address) (opened : IncrementalMPT) (left right : ProviderReadCache)
    (leftSound : ProviderReadCache.Sound ctx parent left)
    (rightSound : ProviderReadCache.Sound ctx parent right) :
    ((rewriteImplicitAccount ctx parent computed address opened).run left).1 =
      ((rewriteImplicitAccount ctx parent computed address opened).run right).1 := by
  let codes : CodeDB := ⟨∅⟩
  let unused : RootProvider := fun _ ↦ pure (.ok parent)
  have readLeft := providerAccount_result ctx parent codes unused address left leftSound
  have readRight := providerAccount_result ctx parent codes unused address right rightSound
  have same := readLeft.trans readRight.symm
  change ((readCachedAccount ctx parent address).run left).1 =
    ((readCachedAccount ctx parent address).run right).1 at same
  rcases first : (readCachedAccount ctx parent address).run left with ⟨leftResult, leftMemo⟩
  rcases second : (readCachedAccount ctx parent address).run right with ⟨rightResult, rightMemo⟩
  rw [first, second] at same
  change leftResult = rightResult at same
  subst rightResult
  simp only [StateT.run] at first second ⊢
  simp only [rewriteImplicitAccount.eq_def, StateT.run, first, second]
  cases leftResult with
  | error problem => rfl
  | ok account => cases account <;> rfl

/-- At two sound memos, the supplied implicit rewrites return the same typed result. -/
private theorem replaySuppliedImplicit_result_eq (ctx : ReadContext) (parent : Hash32)
    (computed : ComputedStorageRoots)
    (ordered : List Address) (opened : IncrementalMPT) (left right : ProviderReadCache)
    (leftSound : ProviderReadCache.Sound ctx parent left)
    (rightSound : ProviderReadCache.Sound ctx parent right) :
    ((replaySuppliedImplicit ctx parent computed ordered opened).run left).1 =
      ((replaySuppliedImplicit ctx parent computed ordered opened).run right).1 := by
  induction ordered generalizing opened left right with
  | nil => rfl
  | cons address remaining ih =>
    have same := rewriteImplicitAccount_result_eq ctx parent computed address opened left right
      leftSound rightSound
    have leftKept :=
      rewriteImplicitAccount_sound ctx parent computed address opened left leftSound
    have rightKept :=
      rewriteImplicitAccount_sound ctx parent computed address opened right rightSound
    simp only [StateT.run] at same leftKept rightKept ⊢
    rw [replaySuppliedImplicit.eq_def]
    dsimp only
    split <;> rename_i actualA
    all_goals
      split <;> rename_i actualB
      all_goals
        simp only [StateT.run] at actualA actualB
        rw [actualA, actualB] at same
        rw [actualA] at leftKept
        rw [actualB] at rightKept
        cases same <;> (first | rfl | exact ih _ _ _ leftKept rightKept)

/-- The finalizer's memo premise compares recorded roots for reached present explicit
writes that have neither a computed storage root nor a storage clear. -/
private def ReachedExplicitRootBindingsAgree (diff : BlockDiff)
    (computed : ComputedStorageRoots) (left right : ProviderReadCache) : Prop :=
  ∀ address account, (address, some account) ∈ orderedAccountWrites diff diff.accountOrder →
    computed[address]? = none → address ∉ diff.storageClears →
    recordedStorageRoot left address = recordedStorageRoot right address

/-- Under the binding premise, a selected explicit write has the same value at both memos. -/
private theorem explicitAccountValue_eq_of_bindingsAgree (consts : HashConsts)
    (diff : BlockDiff) (computed : ComputedStorageRoots) (left right : ProviderReadCache)
    (bindings : ReachedExplicitRootBindingsAgree diff computed left right)
    (entry : Address × Option Account)
    (selected : entry ∈ orderedAccountWrites diff diff.accountOrder) :
    explicitAccountValue consts.emptyTrieRoot diff computed
      left.addresses entry =
    explicitAccountValue consts.emptyTrieRoot diff computed
      right.addresses entry := by
  rcases entry with ⟨address, value⟩
  cases value with
  | none =>
    rw [explicitAccountValue_tombstone, explicitAccountValue_tombstone]
  | some account =>
    simp only [explicitAccountValue.eq_def, explicitStorageRoot.eq_def]
    cases found : computed[address]? with
    | some root => rfl
    | none =>
      by_cases cleared : address ∈ diff.storageClears
      · simp [cleared]
      · have same := bindings address account selected found cleared
        simp only [recordedStorageRoot.eq_def] at same
        simp only [cleared, ite_false, same]

/-- Under the binding premise, folding selected explicit writes gives the same action at
both memos. -/
private theorem foldExplicitAccounts_eq_of_bindingsAgree (consts : HashConsts)
    (diff : BlockDiff) (computed : ComputedStorageRoots) (left right : ProviderReadCache)
    (bindings : ReachedExplicitRootBindingsAgree diff computed left right)
    (entries : List (Address × Option Account)) (opened : IncrementalMPT)
    (members : ∀ entry ∈ entries, entry ∈ orderedAccountWrites diff diff.accountOrder) :
    entries.foldlM (setExplicitAccount consts.emptyTrieRoot diff computed
      left.addresses) opened =
    entries.foldlM (setExplicitAccount consts.emptyTrieRoot diff computed
      right.addresses) opened := by
  induction entries generalizing opened with
  | nil => simp only [List.foldlM_nil]
  | cons first later ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    have same := explicitAccountValue_eq_of_bindingsAgree consts diff computed left right
      bindings first (members first List.mem_cons_self)
    have step : setExplicitAccount consts.emptyTrieRoot diff computed
        left.addresses opened first =
      setExplicitAccount consts.emptyTrieRoot diff computed
        right.addresses opened first := by
      simp only [setExplicitAccount.eq_def, same]
    rw [step]
    apply congrArg (fun continuation ↦
      setExplicitAccount consts.emptyTrieRoot diff computed
        right.addresses opened first >>= continuation)
    funext next
    exact ih next (fun entry member ↦ members entry (List.mem_cons_of_mem _ member))

/-- Under the binding premise, finalization returns the same typed result at both memos. -/
private theorem finalizeBlockDiff_result_eq_of_bindingsAgree (consts : HashConsts)
    (diff : BlockDiff) (computed : ComputedStorageRoots)
    (opened : IncrementalMPT) (left right : ProviderReadCache)
    (bindings : ReachedExplicitRootBindingsAgree diff computed left right) :
    ((finalizeBlockDiff consts diff computed opened).run left).1 =
      ((finalizeBlockDiff consts diff computed opened).run right).1 := by
  rw [finalizeBlockDiff_run, finalizeBlockDiff_run]
  dsimp only
  simp only [replayExplicitAccounts.eq_def,
    foldExplicitAccounts_eq_of_bindingsAgree consts diff computed left right bindings _ opened
      (fun _ member ↦ member)]

/-- Compare the required fallback bindings at the two successful finalizer entries. -/
private def ReachedReplayBindingsAgree (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff)
    (ordered : List Address) (left right : ProviderReadCache) : Prop :=
  ∀ roots opened updated preparedA preparedB finishedA finishedB,
    (replayBlockDiffPrefix ctx parent diff).run left = (.ok (roots, opened), preparedA) →
    (replayBlockDiffPrefix ctx parent diff).run right = (.ok (roots, opened), preparedB) →
    (replaySuppliedImplicit ctx parent roots ordered opened).run preparedA =
      (.ok updated, finishedA) →
    (replaySuppliedImplicit ctx parent roots ordered opened).run preparedB =
      (.ok updated, finishedB) →
    ReachedExplicitRootBindingsAgree diff roots finishedA finishedB

/-- At one fixed supplied schedule, sound memos and the reached fallback premise give
the same complete replay result. Each phase propagates its first reached typed failure.
EELS `src/ethereum/forks/amsterdam/witness_state.py:149–202` at the pin. -/
private theorem replaySuppliedRoot_result_eq_of_bindingsAgree (ctx : ReadContext)
    (parent : Hash32) (diff : BlockDiff)
    (ordered : List Address) (left right : ProviderReadCache)
    (soundA : ProviderReadCache.Sound ctx parent left)
    (soundB : ProviderReadCache.Sound ctx parent right)
    (bindings : ReachedReplayBindingsAgree ctx parent diff ordered left right) :
    ((replaySuppliedRoot ctx parent diff ordered).run left).1 =
      ((replaySuppliedRoot ctx parent diff ordered).run right).1 := by
  have prefixSame := replayBlockDiffPrefix_result_eq ctx parent diff left right soundA soundB
  have prefixSoundA := replayBlockDiffPrefix_sound ctx parent diff left soundA
  have prefixSoundB := replayBlockDiffPrefix_sound ctx parent diff right soundB
  rcases prefixA : (replayBlockDiffPrefix ctx parent diff).run left with
    ⟨error | outA, preparedA⟩ <;>
    rcases prefixB : (replayBlockDiffPrefix ctx parent diff).run right with
      ⟨fault | outB, preparedB⟩
  all_goals rw [prefixA, prefixB] at prefixSame
  · obtain rfl := Except.error.inj prefixSame
    rw [replaySuppliedRoot_preparation_failure ctx parent diff ordered left preparedA error
        prefixA,
      replaySuppliedRoot_preparation_failure ctx parent diff ordered right preparedB error
        prefixB]
  · cases prefixSame
  · cases prefixSame
  · obtain rfl := Except.ok.inj prefixSame
    obtain ⟨roots, opened⟩ := outA
    rw [prefixA] at prefixSoundA
    rw [prefixB] at prefixSoundB
    have implicitSame := replaySuppliedImplicit_result_eq ctx parent roots ordered opened
      preparedA preparedB prefixSoundA prefixSoundB
    rcases implicitA :
        (replaySuppliedImplicit ctx parent roots ordered opened).run preparedA with
      ⟨error | changedA, finishedA⟩ <;>
      rcases implicitB :
          (replaySuppliedImplicit ctx parent roots ordered opened).run preparedB with
        ⟨fault | changedB, finishedB⟩
    all_goals rw [implicitA, implicitB] at implicitSame
    · obtain rfl := Except.error.inj implicitSame
      rw [replaySuppliedRoot_implicit_failure ctx parent diff ordered left preparedA finishedA
        roots opened error prefixA implicitA,
        replaySuppliedRoot_implicit_failure ctx parent diff ordered right preparedB finishedB
          roots opened error prefixB implicitB]
    · cases implicitSame
    · cases implicitSame
    · obtain rfl := Except.ok.inj implicitSame
      rw [replaySuppliedRoot_complete_suffix ctx parent diff ordered left preparedA finishedA
        roots opened changedA prefixA implicitA,
        replaySuppliedRoot_complete_suffix ctx parent diff ordered right preparedB finishedB
          roots opened changedA prefixB implicitB]
      exact congrArg (Except.mapError SuppliedRootReplayFailure.explicitAccount)
        (finalizeBlockDiff_result_eq_of_bindingsAgree ctx.consts diff roots changedA finishedA
          finishedB (bindings roots opened changedA preparedA preparedB finishedA finishedB
            prefixA prefixB implicitA implicitB))

/-- The fixed-schedule result equality also holds after the maintained W9 error
projection. -/
private theorem replayRootWithError_result_eq_of_bindingsAgree (ctx : ReadContext)
    (parent : Hash32) (diff : BlockDiff)
    (ordered : List Address) (left right : ProviderReadCache)
    (soundA : ProviderReadCache.Sound ctx parent left)
    (soundB : ProviderReadCache.Sound ctx parent right)
    (bindings : ReachedReplayBindingsAgree ctx parent diff ordered left right) :
    ((replayRootWithError ctx parent diff ordered).run left).1 =
      ((replayRootWithError ctx parent diff ordered).run right).1 := by
  rw [replayRootWithError_run, replayRootWithError_run]
  rcases first : (replaySuppliedRoot ctx parent diff ordered).run left with
    ⟨firstResult, firstMemo⟩
  rcases second : (replaySuppliedRoot ctx parent diff ordered).run right with
    ⟨secondResult, secondMemo⟩
  have same := replaySuppliedRoot_result_eq_of_bindingsAgree ctx parent diff ordered left right
    soundA soundB bindings
  rw [first, second] at same
  exact congrArg (Except.mapError (projectWitnessReplayError parent)) same

/-- Warm the same original account with the maintained read. The complete witness returns
the pinned root. Omitting the original storage preimage makes both runs stop at its
acquisition. -/
private def fixedScheduleTypedReplayControl : Bool :=
  let consts := HashConsts.query (m := Id)
  let parent := Hash32.ofBytes32 (FixedBytes.ofNat
    0xdf016a61d319feee31eaeed7a3d9fc6b28eebb94137fde0b988f5722c890ac3c)
  let storage := Hash32.ofBytes32 (FixedBytes.ofNat
    0x10bcc9c3948eb36093f069bb660c5c6268a506e0fa7fa40d812d3f43dc7e99cd)
  let expected := Hash32.ofBytes32 (FixedBytes.ofNat
    0x426109c00fabe7248a65398e86331ce708d5e8926e7bb4434f729c8f8b0dc188)
  let parentBytes : ByteArray := ⟨#[
    0xf8, 0x6a, 0xa1, 0x20, 0x4e, 0x09, 0x55, 0x0d, 0xa9, 0xca, 0x55, 0xba, 0x37, 0x5e,
    0x56, 0xc5, 0x25, 0xb4, 0x9b, 0x27, 0x81, 0x4d, 0x20, 0x16, 0x55, 0x28, 0xe4, 0xe7,
    0xf3, 0x09, 0x87, 0x82, 0x21, 0xb2, 0x87, 0x8b, 0xb8, 0x46, 0xf8, 0x44, 0x03, 0x13,
    0xa0, 0x10, 0xbc, 0xc9, 0xc3, 0x94, 0x8e, 0xb3, 0x60, 0x93, 0xf0, 0x69, 0xbb, 0x66,
    0x0c, 0x5c, 0x62, 0x68, 0xa5, 0x06, 0xe0, 0xfa, 0x7f, 0xa4, 0x0d, 0x81, 0x2d, 0x3f,
    0x43, 0xdc, 0x7e, 0x99, 0xcd, 0xa0, 0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c,
    0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0, 0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82,
    0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70]⟩
  let storageBytes : ByteArray := ⟨#[
    0xe3, 0xa1, 0x20, 0x6e, 0x15, 0x40, 0x17, 0x1b, 0x6c, 0x0c, 0x96, 0x0b, 0x71, 0xa7,
    0x02, 0x0d, 0x9f, 0x60, 0x07, 0x7f, 0x6a, 0xf9, 0x31, 0xa8, 0xbb, 0xf5, 0x90, 0xda,
    0x02, 0x23, 0xda, 0xcf, 0x75, 0xc7, 0xaf, 0x0b]⟩
  let address := Address.ofNat 87
  let slot : Bytes32 := FixedBytes.ofNat 9
  let patch := (∅ : Std.ExtTreeMap Bytes32 U256).insert slot (U256.ofNat 29)
  let diff : BlockDiff :=
    ⟨∅, [], (∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).insert address patch,
      [address], (∅ : Std.ExtTreeMap Address (List Bytes32)).insert address [slot], ∅, ∅⟩
  let compare := fun (preimages : Array ByteArray)
      (check : Except SuppliedRootReplayFailure Hash32 → Bool) ↦
    let ctx : ReadContext := ⟨consts, NodeDB.build (m := Id) preimages⟩
    let cold := ProviderReadCache.empty
    match (readCachedAccount ctx parent address).run cold with
    | (.ok (some _), warm) =>
      recordedStorageRoot warm address == some storage &&
        check ((replaySuppliedRoot ctx parent diff [address]).run cold).1 &&
        check ((replaySuppliedRoot ctx parent diff [address]).run warm).1
    | _ => false
  let succeeds : Except SuppliedRootReplayFailure Hash32 → Bool := fun
    | .ok root => root == expected
    | .error _ => false
  let fails : Except SuppliedRootReplayFailure Hash32 → Bool := fun
    | .error (.preparation (.storageAcquisition key requested (.missing (.node missing)))) =>
      key == address && requested == storage && missing == storage
    | _ => false
  compare #[parentBytes, storageBytes] succeeds && compare #[parentBytes] fails

#guard fixedScheduleTypedReplayControl

/-- Control helper: the node preimages from the pinned Amsterdam `test_max_stack` SSTORE
witness at block index zero. Both the blockchain and engine records supply this node list. -/
private def maxStackSstoreNodes : Array ByteArray :=
  #[
    ⟨#[0xe8, 0xa1, 0x20, 0xb1, 0x0e, 0x2d, 0x52, 0x76, 0x12, 0x07, 0x3b, 0x26, 0xee, 0xcd, 0xfd,
      0x71, 0x7e, 0x6a, 0x32, 0x0c, 0xf4, 0x4b, 0x4a, 0xfa, 0xc2, 0xb0, 0x73, 0x2d, 0x9f, 0xcb,
      0xe2, 0xb7, 0xfa, 0x0c, 0xf6, 0x85, 0x84, 0xde, 0xad, 0xbe, 0xef]⟩,
    ⟨#[0xf8, 0x51, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0xa0,
      0x31, 0x35, 0x7c, 0x4a, 0x13, 0x86, 0x24, 0xe3, 0x00, 0x15, 0x9f, 0xc6, 0x31, 0x21, 0x1a,
      0x29, 0xd8, 0x37, 0x3d, 0xb4, 0xbd, 0xf5, 0x9b, 0x80, 0xda, 0xd6, 0xe8, 0x16, 0x59, 0x3d,
      0x0b, 0xcb, 0x80, 0x80, 0xa0, 0xb5, 0x79, 0x0f, 0xf1, 0x43, 0x63, 0xbe, 0xe5, 0xd4, 0x0c,
      0x4a, 0x9f, 0xd9, 0xd6, 0xa5, 0x15, 0xfc, 0x44, 0x68, 0x3c, 0xc4, 0xd4, 0x66, 0x66, 0xb4,
      0xd9, 0xc7, 0x75, 0xdd, 0xed, 0x10, 0x17, 0x80]⟩,
    ⟨#[0xf8, 0x51, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0xa0, 0x64, 0xf9,
      0x0f, 0xd9, 0x20, 0xc4, 0x87, 0xaf, 0xce, 0x0f, 0x7d, 0xbe, 0x6d, 0x9c, 0x8f, 0xc7, 0xa9,
      0xb9, 0x33, 0x66, 0xb1, 0x00, 0x21, 0xad, 0x40, 0x15, 0x5a, 0xed, 0x5d, 0x29, 0xcd, 0xad,
      0x80, 0x80, 0xa0, 0xf2, 0x15, 0xe6, 0xbc, 0x9c, 0xa8, 0x59, 0x72, 0xbc, 0x24, 0x88, 0x94,
      0x3d, 0xca, 0x80, 0x31, 0x3a, 0x01, 0x9f, 0x5e, 0xb5, 0x69, 0xcc, 0x6e, 0xe3, 0xdc, 0x8c,
      0x2a, 0xf6, 0x87, 0x34, 0xaf, 0x80, 0x80, 0x80]⟩,
    ⟨#[0xf8, 0x51, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0xa0, 0xf8, 0x31, 0xfc, 0x03, 0xdc,
      0x86, 0xbf, 0x67, 0x48, 0x60, 0xdd, 0x72, 0xb4, 0xa6, 0xd6, 0x2c, 0x4c, 0xc6, 0x77, 0xa6,
      0x11, 0x71, 0xad, 0xdd, 0x17, 0xfc, 0xca, 0x87, 0x73, 0x98, 0x46, 0x74, 0x80, 0x80, 0x80,
      0x80, 0x80, 0x80, 0x80, 0xa0, 0x10, 0x5b, 0xaf, 0xd3, 0xbf, 0xbb, 0x01, 0xdd, 0x5f, 0x28,
      0xaf, 0xe0, 0x6b, 0x31, 0x4c, 0xcf, 0x6d, 0x5f, 0x1b, 0xdd, 0xd1, 0xe2, 0x13, 0x5d, 0xcc,
      0x01, 0x0c, 0xb3, 0xae, 0xdd, 0x1d, 0x43, 0x80]⟩,
    ⟨#[0xf8, 0x69, 0xa0, 0x20, 0x01, 0xb9, 0x91, 0x0c, 0x37, 0xf1, 0x4b, 0xab, 0x44, 0x94, 0x40,
      0xf4, 0x9a, 0x72, 0xbd, 0x39, 0x23, 0x57, 0xc7, 0x4b, 0xe0, 0xc6, 0x87, 0x3d, 0x1c, 0x15,
      0x76, 0x28, 0x5d, 0xc4, 0xeb, 0xb8, 0x46, 0xf8, 0x44, 0x01, 0x80, 0xa0, 0x56, 0xe8, 0x1f,
      0x17, 0x1b, 0xcc, 0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e, 0x5b, 0x48,
      0xe0, 0x1b, 0x99, 0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63, 0xb4, 0x21, 0xa0,
      0x90, 0xa0, 0xb2, 0x4e, 0xb1, 0x90, 0xd6, 0xc5, 0x0f, 0x00, 0xf6, 0xf7, 0x51, 0xdc, 0x4c,
      0x27, 0x78, 0x65, 0x8a, 0xbf, 0x36, 0x31, 0xac, 0xeb, 0x80, 0x58, 0x6c, 0x43, 0xf8, 0xbd,
      0x9f, 0x2f]⟩,
    ⟨#[0xf8, 0x69, 0xa0, 0x20, 0x6a, 0xea, 0x58, 0x1b, 0x22, 0x05, 0x79, 0xa2, 0xb9, 0x98, 0x19,
      0x29, 0x9d, 0xd3, 0x2c, 0x7c, 0x28, 0xa4, 0x20, 0x01, 0x8e, 0xcb, 0x0b, 0xde, 0x93, 0xaf,
      0x00, 0x7a, 0xd8, 0x9a, 0x31, 0xb8, 0x46, 0xf8, 0x44, 0x01, 0x80, 0xa0, 0x56, 0xe8, 0x1f,
      0x17, 0x1b, 0xcc, 0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e, 0x5b, 0x48,
      0xe0, 0x1b, 0x99, 0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63, 0xb4, 0x21, 0xa0,
      0x78, 0xc6, 0xcb, 0x52, 0x02, 0x68, 0x52, 0x28, 0xbb, 0xcb, 0xfb, 0x99, 0x2b, 0x1c, 0x4e,
      0x11, 0x6c, 0x7e, 0xc5, 0xef, 0x11, 0xe2, 0x5b, 0x8e, 0x92, 0x71, 0x6c, 0xfc, 0x62, 0x8d,
      0xdd, 0x60]⟩,
    ⟨#[0xf8, 0x69, 0xa0, 0x20, 0x86, 0xc5, 0x81, 0xc7, 0xd7, 0xb4, 0x4e, 0xec, 0xbb, 0x92, 0xfd,
      0x9e, 0x58, 0x67, 0x94, 0x5e, 0xc1, 0xac, 0xdc, 0x0e, 0xa5, 0xbb, 0xab, 0xda, 0x21, 0xd1,
      0x7d, 0xdd, 0xf0, 0x64, 0x73, 0xb8, 0x46, 0xf8, 0x44, 0x01, 0x80, 0xa0, 0x56, 0xe8, 0x1f,
      0x17, 0x1b, 0xcc, 0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e, 0x5b, 0x48,
      0xe0, 0x1b, 0x99, 0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63, 0xb4, 0x21, 0xa0,
      0x03, 0x45, 0xa3, 0x65, 0xd2, 0xf4, 0xc5, 0x97, 0x5b, 0x9f, 0x15, 0x99, 0xab, 0xe0, 0xa2,
      0xee, 0x76, 0xb7, 0xa3, 0xa7, 0x31, 0xbc, 0x68, 0x78, 0x1b, 0xd0, 0x4c, 0x84, 0xe4, 0x85,
      0x8f, 0x50]⟩,
    ⟨#[0xf8, 0x69, 0xa0, 0x20, 0x9d, 0x57, 0xbe, 0x05, 0xdd, 0x69, 0x37, 0x1c, 0x4d, 0xd2, 0xe8,
      0x71, 0xbc, 0xe6, 0xe9, 0xf4, 0x12, 0x42, 0x36, 0x82, 0x5b, 0xb6, 0x12, 0xee, 0x18, 0xa4,
      0x5e, 0x56, 0x75, 0xbe, 0x51, 0xb8, 0x46, 0xf8, 0x44, 0x01, 0x80, 0xa0, 0x56, 0xe8, 0x1f,
      0x17, 0x1b, 0xcc, 0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e, 0x5b, 0x48,
      0xe0, 0x1b, 0x99, 0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63, 0xb4, 0x21, 0xa0,
      0x6e, 0x49, 0xe6, 0x67, 0x82, 0x03, 0x7c, 0x05, 0x55, 0x89, 0x78, 0x70, 0xe2, 0x9f, 0xa5,
      0xe5, 0x52, 0xda, 0xf4, 0x71, 0x95, 0x52, 0x13, 0x1a, 0x0a, 0xbc, 0xe7, 0x79, 0xda, 0xec,
      0x0a, 0x5d]⟩,
    ⟨#[0xf8, 0x69, 0xa0, 0x20, 0xa5, 0xe2, 0xd3, 0x85, 0x31, 0x64, 0x6b, 0xec, 0x92, 0x06, 0x60,
      0x02, 0xc6, 0xf6, 0x51, 0xe5, 0x63, 0x29, 0x9d, 0xc2, 0x0f, 0x8f, 0xc8, 0x4d, 0xe8, 0x9d,
      0x14, 0xaf, 0xfb, 0x69, 0x96, 0xb8, 0x46, 0xf8, 0x44, 0x01, 0x80, 0xa0, 0x56, 0xe8, 0x1f,
      0x17, 0x1b, 0xcc, 0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e, 0x5b, 0x48,
      0xe0, 0x1b, 0x99, 0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63, 0xb4, 0x21, 0xa0,
      0x1d, 0xd2, 0x9c, 0x1e, 0x0d, 0xbc, 0x3a, 0xb6, 0x70, 0xd2, 0x29, 0xdb, 0xd3, 0x43, 0x80,
      0x03, 0xec, 0x90, 0x15, 0xc1, 0xdf, 0x90, 0x58, 0xbe, 0xeb, 0x64, 0xff, 0x30, 0x1b, 0x60,
      0xb9, 0x8d]⟩,
    ⟨#[0xf8, 0x69, 0xa0, 0x37, 0xd6, 0x5e, 0xaa, 0x92, 0xc6, 0xbc, 0x4c, 0x13, 0xa5, 0xec, 0x45,
      0x52, 0x7f, 0x0c, 0x18, 0xea, 0x89, 0x32, 0x58, 0x87, 0x28, 0x76, 0x9e, 0xc7, 0xae, 0xcf,
      0xe6, 0xd9, 0xf3, 0x2e, 0x42, 0xb8, 0x46, 0xf8, 0x44, 0x01, 0x80, 0xa0, 0x56, 0xe8, 0x1f,
      0x17, 0x1b, 0xcc, 0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e, 0x5b, 0x48,
      0xe0, 0x1b, 0x99, 0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63, 0xb4, 0x21, 0xa0,
      0xf5, 0x7a, 0xcd, 0x40, 0x25, 0x98, 0x72, 0x60, 0x6d, 0x76, 0x19, 0x7e, 0xf0, 0x52, 0xf3,
      0xd3, 0x55, 0x88, 0xda, 0xdf, 0x91, 0x9e, 0xe1, 0xf0, 0xe3, 0xcb, 0x9b, 0x62, 0xd3, 0xf4,
      0xb0, 0x2c]⟩,
    ⟨#[0xf8, 0x69, 0xa0, 0x3c, 0x9b, 0x68, 0xae, 0x1c, 0x7b, 0x90, 0x65, 0xc8, 0x3c, 0x9c, 0x08,
      0xdd, 0x67, 0xd5, 0x0b, 0x08, 0x92, 0x39, 0x25, 0xd4, 0xb4, 0xe7, 0x00, 0xb6, 0x71, 0x38,
      0x47, 0xb5, 0x7b, 0xdb, 0x70, 0xb8, 0x46, 0xf8, 0x44, 0x01, 0x80, 0xa0, 0x2a, 0x2e, 0xc9,
      0x5a, 0x7e, 0x53, 0x60, 0xe7, 0xe4, 0xbe, 0xe7, 0xc2, 0x04, 0xbb, 0xdf, 0xdb, 0x16, 0xad,
      0x55, 0x0f, 0x1e, 0x3e, 0x53, 0xd2, 0xee, 0x2f, 0xaf, 0xa3, 0x1d, 0xfb, 0x40, 0x13, 0xa0,
      0x65, 0x60, 0xd8, 0x36, 0x9a, 0xdc, 0xb0, 0x59, 0x16, 0xa4, 0x8c, 0xe5, 0xc8, 0x7d, 0x34,
      0xa3, 0xd0, 0xea, 0xe3, 0x34, 0xc1, 0x24, 0x6d, 0x47, 0x2f, 0x6d, 0x0e, 0x5b, 0xe1, 0xe9,
      0x8f, 0x13]⟩,
    ⟨#[0xf8, 0x75, 0xa0, 0x31, 0x18, 0x2c, 0xa0, 0x86, 0x5c, 0x06, 0xf8, 0x30, 0x36, 0x82, 0xe7,
      0x65, 0x4d, 0x42, 0x26, 0x5e, 0x1c, 0x4e, 0x86, 0xb9, 0x49, 0x37, 0xd0, 0xfa, 0xcf, 0x17,
      0x55, 0x8d, 0xb7, 0x9c, 0xc9, 0xb8, 0x52, 0xf8, 0x50, 0x80, 0x8c, 0x03, 0x3b, 0x2e, 0x3c,
      0x9f, 0xd0, 0x80, 0x3c, 0xe8, 0x00, 0x00, 0x00, 0xa0, 0x56, 0xe8, 0x1f, 0x17, 0x1b, 0xcc,
      0x55, 0xa6, 0xff, 0x83, 0x45, 0xe6, 0x92, 0xc0, 0xf8, 0x6e, 0x5b, 0x48, 0xe0, 0x1b, 0x99,
      0x6c, 0xad, 0xc0, 0x01, 0x62, 0x2f, 0xb5, 0xe3, 0x63, 0xb4, 0x21, 0xa0, 0xc5, 0xd2, 0x46,
      0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0, 0xe5, 0x00,
      0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70]⟩,
    ⟨#[0xf8, 0xf1, 0xa0, 0xb6, 0xa6, 0xf2, 0x2c, 0x2c, 0xf6, 0xb4, 0xb2, 0x06, 0x2f, 0xc4, 0x52,
      0xb9, 0x89, 0x45, 0xf8, 0x45, 0x1d, 0xec, 0xa4, 0xce, 0x2c, 0xe3, 0xf2, 0x8c, 0x34, 0x10,
      0xa8, 0xcd, 0x6f, 0x5f, 0xec, 0x80, 0x80, 0xa0, 0x66, 0xa6, 0x4e, 0x47, 0xba, 0xe9, 0x7c,
      0x0f, 0xcc, 0xdc, 0x26, 0x0c, 0x76, 0xb1, 0xc9, 0x87, 0xc8, 0x95, 0x60, 0xcb, 0x40, 0xe8,
      0x6e, 0xa1, 0x7a, 0x1d, 0x5f, 0xd4, 0x9e, 0x35, 0xbe, 0xbe, 0xa0, 0xaa, 0x67, 0xa1, 0xdb,
      0xdb, 0xf9, 0xf3, 0x11, 0x64, 0x94, 0x79, 0xca, 0x08, 0x71, 0xcd, 0x27, 0x4a, 0x36, 0xfe,
      0x84, 0xde, 0x87, 0x2b, 0x4f, 0xe9, 0x4b, 0x97, 0x9a, 0x61, 0x4e, 0xef, 0xdc, 0x80, 0xa0,
      0x39, 0xe4, 0x71, 0x4d, 0x1e, 0xb6, 0xe1, 0xd5, 0xb2, 0x1c, 0xa2, 0xbf, 0xfd, 0x56, 0x33,
      0x3a, 0x7c, 0xd6, 0x97, 0x59, 0x6f, 0xf6, 0x43, 0x17, 0xd1, 0xae, 0x21, 0xff, 0xd0, 0x48,
      0xe6, 0xca, 0x80, 0x80, 0x80, 0x80, 0xa0, 0x33, 0x22, 0x07, 0x1a, 0xcd, 0x1d, 0xce, 0xef,
      0xd2, 0x9e, 0xf7, 0xc4, 0x4c, 0x88, 0x61, 0x0c, 0xca, 0x30, 0x7a, 0x9c, 0x99, 0x4d, 0x29,
      0x40, 0xc0, 0xd1, 0x8a, 0x9b, 0x19, 0xa1, 0xae, 0xb8, 0xa0, 0x20, 0x1c, 0xf5, 0x37, 0x46,
      0x86, 0x8a, 0x8b, 0x4f, 0xcc, 0x74, 0x29, 0xa8, 0x9e, 0xdb, 0x60, 0xa6, 0xd2, 0x30, 0x68,
      0xdb, 0x34, 0x7b, 0x30, 0x5e, 0x08, 0xb1, 0x33, 0x2e, 0xdf, 0x78, 0x83, 0xa0, 0x9b, 0x46,
      0x85, 0x89, 0x2e, 0x72, 0xca, 0x65, 0x14, 0xd2, 0xed, 0xd9, 0xdb, 0x60, 0x48, 0xb0, 0x65,
      0x26, 0x9a, 0xe7, 0x99, 0xdf, 0x7e, 0x33, 0x0f, 0x9f, 0x11, 0xbb, 0x73, 0xb7, 0x20, 0x33,
      0x80, 0x80, 0x80]⟩]

/-- Control helper: the two explicit account writes of the `test_max_stack` SSTORE diff. Both
accounts are present and have the empty code hash. -/
private def maxStackSstoreAccounts : List (Address × Option Account) :=
  [(Address.ofNat 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff,
     some ⟨1, U256.ofNat 999999999999999999999687460, HashConsts.literals.emptyCodeHash⟩),
   (Address.ofNat 0x2adc25665018aa1fe0e6bc666dac8fc2697ff9ba,
     some ⟨0, U256.ofNat 93762, HashConsts.literals.emptyCodeHash⟩)]

/-- Control helper: the storage writes of the `test_max_stack` SSTORE diff. Each of the seven
addresses has its slot and word pairs in supplied slot order, with 21 pairs in all. -/
private def maxStackSstoreSlots : List (Address × List (Bytes32 × U256)) :=
  [(Address.ofNat 0x000f3df6d732807ef1319fb7b8bb8522d0beac02,
     [(1000, 1000), (9191, 0)].map fun (slot, word) ↦
       (FixedBytes.ofNat slot, U256.ofNat word)),
   (Address.ofNat 0x0000f90827f1c53a10cb7a02335b175320002935,
     [(0, 48159102339491919304101981862282530117332620613174402137135726281637377781883)].map
       fun (slot, word) ↦ (FixedBytes.ofNat slot, U256.ofNat word)),
   (Address.ofNat 0xc3237fe888b8ed9de6ee2ae43a9578ad7d6d7118,
     [(1, 1), (0, 0)].map fun (slot, word) ↦
       (FixedBytes.ofNat slot, U256.ofNat word)),
   (Address.ofNat 0x00000961ef480eb55e80d19ad83579a64c007002,
     [(2, 0), (3, 0), (0, 0), (1, 0)].map fun (slot, word) ↦
       (FixedBytes.ofNat slot, U256.ofNat word)),
   (Address.ofNat 0x0000bbddc7ce488642fb579f8b00f3a590007251,
     [(2, 0), (3, 0), (0, 0), (1, 0)].map fun (slot, word) ↦
       (FixedBytes.ofNat slot, U256.ofNat word)),
   (Address.ofNat 0x0000bff46984e3725691fa540a8c7589300d8282,
     [(2, 0), (3, 0), (0, 0), (1, 0)].map fun (slot, word) ↦
       (FixedBytes.ofNat slot, U256.ofNat word)),
   (Address.ofNat 0x000064d678505ad48f8ccb093bc65613800e8282,
     [(2, 0), (3, 0), (0, 0), (1, 0)].map fun (slot, word) ↦
       (FixedBytes.ofNat slot, U256.ofNat word))]

/-- Control helper: the block diff of `maxStackSstoreAccounts` and `maxStackSstoreSlots`.
The account order and the storage-address order follow those lists, and each address lists
its slots in list order. The diff has no code changes and no storage clears. -/
private def maxStackSstoreDiff : BlockDiff :=
  ⟨Std.ExtTreeMap.ofList maxStackSstoreAccounts, maxStackSstoreAccounts.map Prod.fst,
    Std.ExtTreeMap.ofList (maxStackSstoreSlots.map fun (address, slots) ↦
      (address, Std.ExtTreeMap.ofList slots)),
    maxStackSstoreSlots.map Prod.fst,
    Std.ExtTreeMap.ofList (maxStackSstoreSlots.map fun (address, slots) ↦
      (address, slots.map Prod.fst)), ∅, ∅⟩

/-- Control helper: two supplied orders of the seven storage addresses for the implicit
account rewrites of W6 step 3. -/
private def maxStackSstoreSchedules : List (List Address) :=
  [([0x0000bbddc7ce488642fb579f8b00f3a590007251,
    0x0000bff46984e3725691fa540a8c7589300d8282,
    0x000f3df6d732807ef1319fb7b8bb8522d0beac02,
    0x00000961ef480eb55e80d19ad83579a64c007002,
    0xc3237fe888b8ed9de6ee2ae43a9578ad7d6d7118,
    0x0000f90827f1c53a10cb7a02335b175320002935,
    0x000064d678505ad48f8ccb093bc65613800e8282].map Address.ofNat),
   ([0x000f3df6d732807ef1319fb7b8bb8522d0beac02,
    0x0000bbddc7ce488642fb579f8b00f3a590007251,
    0x0000bff46984e3725691fa540a8c7589300d8282,
    0x00000961ef480eb55e80d19ad83579a64c007002,
    0x000064d678505ad48f8ccb093bc65613800e8282,
    0x0000f90827f1c53a10cb7a02335b175320002935,
    0xc3237fe888b8ed9de6ee2ae43a9578ad7d6d7118].map Address.ofNat)]

/-- Control helper: the expected address table after the replay. It maps six storage
addresses to the empty trie root and `0xc3237fe888b8ed9de6ee2ae43a9578ad7d6d7118` to a
nonempty storage root. -/
private def maxStackSstoreReachedAddresses : List (Address × Hash32) :=
  [(Address.ofNat 0x00000961ef480eb55e80d19ad83579a64c007002,
     HashConsts.literals.emptyTrieRoot),
   (Address.ofNat 0x000064d678505ad48f8ccb093bc65613800e8282,
     HashConsts.literals.emptyTrieRoot),
   (Address.ofNat 0x0000bbddc7ce488642fb579f8b00f3a590007251,
     HashConsts.literals.emptyTrieRoot),
   (Address.ofNat 0x0000bff46984e3725691fa540a8c7589300d8282,
     HashConsts.literals.emptyTrieRoot),
   (Address.ofNat 0x0000f90827f1c53a10cb7a02335b175320002935,
     HashConsts.literals.emptyTrieRoot),
   (Address.ofNat 0x000f3df6d732807ef1319fb7b8bb8522d0beac02,
     HashConsts.literals.emptyTrieRoot),
   (Address.ofNat 0xc3237fe888b8ed9de6ee2ae43a9578ad7d6d7118,
     Hash32.ofBytes32 (FixedBytes.ofNat
       0x2a2ec95a7e5360e7e4bee7c204bbdfdb16ad550f1e3e53d2ee2fafa31dfb4013))]

/-- Control: replay `maxStackSstoreDiff` on the archived nodes from the parent state root, once
for each supplied order and each time from the empty cache. Every replay returns the expected
post-state root and records exactly the roots of `maxStackSstoreReachedAddresses`. Each
replay also leaves one trie in the memo, keyed by the parent state root. -/
private def maxStackSstoreReplayControl : Bool :=
  let parent := Hash32.ofBytes32
    (FixedBytes.ofNat 0x0e4843a875f4593ee4bbeb4e75d14295a2d89a017b4040695f8fe5058dc65f63)
  let expected := Hash32.ofBytes32
    (FixedBytes.ofNat 0x22b2bb78bafbcbe6854d84420f0acb645b6629a97b4be283c556fd5c06ed87fe)
  let consts := (HashConsts.query : Id HashConsts)
  let nodes := (NodeDB.build maxStackSstoreNodes : Id NodeDB)
  maxStackSstoreSchedules.all fun schedule ↦
    match (replaySuppliedRoot ⟨consts, nodes⟩ parent maxStackSstoreDiff schedule).run
          ProviderReadCache.empty with
    | (.error _, _) => false
    | (.ok root, reached) =>
      root == expected && reached.addresses.size == maxStackSstoreReachedAddresses.length &&
        maxStackSstoreReachedAddresses.all (fun (address, root) ↦
          reached.addresses[address]? == some root) &&
        reached.tries.size == 1 && (reached.tries[parent]?).isSome

#guard maxStackSstoreReplayControl

/-- W6.1 runs an original-account read only for an uncleared address with no recorded root.
The W3 key is reached only after acquisition.
EELS `src/ethereum/forks/amsterdam/witness_state.py:151–161` at the pin. -/
private def preparationReadKey (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (cache : ProviderReadCache) : List ByteArray :=
  if patch.cleared then []
  else match cache.addresses[patch.address]? with
  | some _ => []
  | none => reachedReadKey ctx parent patch.address cache

/-- A cleared patch contributes no address key. -/
private theorem preparationReadKey_clear (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (cache : ProviderReadCache) (clear : patch.cleared = true) :
    preparationReadKey ctx parent patch cache = [] := by
  simp only [preparationReadKey, clear, ite_true]

/-- An uncleared patch whose address has a recorded root contributes no address key. -/
private theorem preparationReadKey_recorded (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (cache : ProviderReadCache) (clear : patch.cleared = false)
    (root : Hash32) (recorded : cache.addresses[patch.address]? = some root) :
    preparationReadKey ctx parent patch cache = [] := by
  simp only [preparationReadKey, clear, Bool.false_eq_true, ite_false, recorded]

/-- An uncleared patch whose address has no recorded root contributes the key reached by the
original-account read. -/
private theorem preparationReadKey_cold (ctx : ReadContext) (parent : Hash32)
    (patch : OrderedStoragePatch) (cache : ProviderReadCache) (clear : patch.cleared = false)
    (unrecorded : cache.addresses[patch.address]? = none) :
    preparationReadKey ctx parent patch cache = reachedReadKey ctx parent patch.address cache := by
  simp only [preparationReadKey, clear, Bool.false_eq_true, ite_false, unrecorded]

/-- Collect reached W3 keys while replaying the ordered storage patches. -/
private def tracedOrderedStorage (ctx : ReadContext) (parent : Hash32) :
    List OrderedStoragePatch → ComputedStorageRoots → ProviderReadCache →
      List ByteArray × (Except PreparationFailure ComputedStorageRoots × ProviderReadCache)
  | [], roots, cache => ([], (.ok roots, cache))
  | patch :: later, roots, cache =>
    let keys := preparationReadKey ctx parent patch cache
    match (replayStoragePatch ctx parent patch).run cache with
    | (.error problem, reached) => (keys, (.error problem, reached))
    | (.ok root, reached) =>
      let (tailKeys, result) := tracedOrderedStorage ctx parent later
        (roots.insert patch.address root) reached
      (keys ++ tailKeys, result)

/-- Erasing the address keys gives the maintained ordered storage replay. -/
private theorem tracedOrderedStorage_erases (ctx : ReadContext) (parent : Hash32)
    (patches : List OrderedStoragePatch) (roots : ComputedStorageRoots)
    (cache : ProviderReadCache) :
    (tracedOrderedStorage ctx parent patches roots cache).2 =
      (replayOrderedStorage ctx parent patches roots).run cache := by
  induction patches generalizing roots cache with
  | nil => rfl
  | cons patch later ih =>
    simp only [tracedOrderedStorage, replayOrderedStorage, StateT.run]
    cases (replayStoragePatch ctx parent patch) cache with
    | mk observed reached =>
      cases observed with
      | error _ => rfl
      | ok root => exact ih _ reached

/-- After the storage observations, fresh parent acquisition adds no W3 address key. -/
private def tracedReplayPreparation (ctx : ReadContext) (parent : Hash32) (diff : BlockDiff)
    (cache : ProviderReadCache) :
    List ByteArray ×
      (Except PreparationFailure (ComputedStorageRoots × IncrementalMPT) × ProviderReadCache) :=
  let (keys, observed, reached) := tracedOrderedStorage ctx parent
    (materializeStoragePatches diff diff.storageAddressOrder) ∅ cache
  match observed with
  | .error problem => (keys, (.error problem, reached))
  | .ok roots =>
    let acquired := acquireReplayTrie ctx parent
    (keys, ((acquired.map (roots, ·)).mapError (.parentAcquisition parent), reached))

/-- Erasing the address keys gives the maintained replay preparation. -/
private theorem tracedReplayPreparation_erases (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (cache : ProviderReadCache) :
    (tracedReplayPreparation ctx parent diff cache).2 =
      (replayBlockDiffPrefix ctx parent diff).run cache := by
  unfold tracedReplayPreparation
  simp only [replayBlockDiffPrefix, StateT.run]
  have erased := tracedOrderedStorage_erases ctx parent
    (materializeStoragePatches diff diff.storageAddressOrder) ∅ cache
  simp only [StateT.run] at erased
  rw [← erased]
  rcases tracedOrderedStorage ctx parent
      (materializeStoragePatches diff diff.storageAddressOrder) ∅ cache with
    ⟨keys, observed, reached⟩
  cases observed <;> rfl

/-- Collect the W3 address keys reached in preparation and the supplied implicit order.
The explicit writes and final commit make no original-account read. -/
private def tracedSuppliedRoot (ctx : ReadContext) (parent : Hash32) (diff : BlockDiff)
    (schedule : List Address) (cache : ProviderReadCache) :
    List ByteArray × (Except SuppliedRootReplayFailure Hash32 × ProviderReadCache) :=
  let (keys, prepared, reached) := tracedReplayPreparation ctx parent diff cache
  match prepared with
  | .error problem => (keys, (.error (.preparation problem), reached))
  | .ok (roots, accounts) =>
    let (implicitKeys, observed, after) :=
      tracedSuppliedImplicit ctx parent roots schedule accounts reached
    match observed with
    | .error problem => (keys ++ implicitKeys, (.error (.implicitAccount problem), after))
    | .ok changed =>
      let (final, retained) := (finalizeBlockDiff ctx.consts diff roots changed).run after
      (keys ++ implicitKeys, (final.mapError .explicitAccount, retained))

/-- The complete reached observation gives the maintained replay result, first typed
failure or full root, and the same reached cache when its address keys are erased. -/
private theorem tracedSuppliedRoot_erases (ctx : ReadContext) (parent : Hash32) (diff : BlockDiff)
    (schedule : List Address) (cache : ProviderReadCache) :
    (tracedSuppliedRoot ctx parent diff schedule cache).2 =
      (replaySuppliedRoot ctx parent diff schedule).run cache := by
  unfold tracedSuppliedRoot
  simp only [replaySuppliedRoot, StateT.run]
  have preparation := tracedReplayPreparation_erases ctx parent diff cache
  simp only [StateT.run] at preparation
  rw [← preparation]
  rcases tracedReplayPreparation ctx parent diff cache with ⟨keys, prepared, reached⟩
  rcases prepared with problem | ⟨roots, accounts⟩
  · rfl
  · dsimp only
    have implicit := tracedSuppliedImplicit_erases ctx parent roots schedule accounts reached
    simp only [StateT.run] at implicit
    rw [← implicit]
    rcases tracedSuppliedImplicit ctx parent roots schedule accounts reached with
      ⟨implicitKeys, observed, after⟩
    cases observed <;> rfl

/-- Successful complete replay adds the supplied implicit keys to the reached preparation
prefix. -/
private theorem tracedSuppliedRoot_success_keys (ctx : ReadContext) (parent : Hash32)
    (diff : BlockDiff) (schedule : List Address) (cache reached : ProviderReadCache)
    (root : Hash32)
    (success : (replaySuppliedRoot ctx parent diff schedule).run cache = (.ok root, reached)) :
    (tracedSuppliedRoot ctx parent diff schedule cache).1 =
      (tracedReplayPreparation ctx parent diff cache).1 ++
        schedule.map (fun address ↦ address.toBytes.toByteArray) := by
  have tracedSuccess := (tracedSuppliedRoot_erases ctx parent diff schedule cache).trans success
  simp only [tracedSuppliedRoot.eq_def] at tracedSuccess ⊢
  generalize tracedReplayPreparation ctx parent diff cache = preparation at tracedSuccess ⊢
  obtain ⟨preparationKeys, prepared, afterPreparation⟩ := preparation
  rcases prepared with problem | ⟨roots, accounts⟩
  · cases tracedSuccess
  · dsimp only at tracedSuccess ⊢
    generalize trace : tracedSuppliedImplicit ctx parent roots schedule accounts afterPreparation =
      observedTrace at tracedSuccess ⊢
    obtain ⟨keys, outcome, afterImplicit⟩ := observedTrace
    cases outcome with
    | error problem => cases tracedSuccess
    | ok changed =>
      have implicitSuccess :
          (tracedSuppliedImplicit ctx parent roots schedule accounts afterPreparation).2 =
            (.ok changed, afterImplicit) := congrArg Prod.snd trace
      have exactKeys :=
        tracedSuppliedImplicit_success_keys ctx parent roots schedule accounts changed
          afterPreparation afterImplicit implicitSuccess
      rw [trace] at exactKeys
      cases (finalizeBlockDiff ctx.consts diff roots changed).run afterImplicit
      exact congrArg (preparationKeys ++ ·) exactKeys

/-- Control helper: a block diff whose only storage patch writes no slot at `address` and
clears its storage. -/
private def clearsOneAddress (address : Address) : BlockDiff :=
  ⟨∅, [], (∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).insert address ∅,
    [address], ∅, ∅, (∅ : Std.ExtTreeSet Address).insert address⟩

/-- Control helper: the same storage patch without the clear. -/
private def patchesOneAddress (address : Address) : BlockDiff :=
  { clearsOneAddress address with storageClears := ∅ }

#guard
  let consts := HashConsts.query (m := Id)
  let ctx : ReadContext := ⟨consts, ⟨∅⟩⟩
  let address := Address.ofNat 23
  let cache := ProviderReadCache.empty
  let diff := clearsOneAddress address
  let prepared := tracedReplayPreparation ctx consts.emptyTrieRoot diff cache
  let completed := tracedSuppliedRoot ctx consts.emptyTrieRoot diff [address] cache
  match prepared, completed with
  | ([], (.ok _, afterPreparation)), ([key], (.ok root, reached)) =>
    afterPreparation.addresses.isEmpty && key == address.toBytes.toByteArray &&
      root == consts.emptyTrieRoot && reached.addresses[address]? == some consts.emptyTrieRoot
  | _, _ => false

#guard
  let consts := HashConsts.query (m := Id)
  let ctx : ReadContext := ⟨consts, ⟨∅⟩⟩
  let missing := Hash32.ofBytes32 (FixedBytes.ofNat 19)
  let address := Address.ofNat 23
  let cache := ProviderReadCache.empty
  match tracedSuppliedRoot ctx missing (clearsOneAddress address) [address] cache with
  | ([], (.error (.preparation (.parentAcquisition requested (.missing (.node root)))),
      reached)) =>
    requested == missing && root == missing && reached.addresses.isEmpty && reached.tries.isEmpty
  | _ => false

#guard
  let consts := HashConsts.query (m := Id)
  let ctx : ReadContext := ⟨consts, ⟨∅⟩⟩
  let address := Address.ofNat 23
  let recorded : ProviderReadCache :=
    ⟨(∅ : AddressRoots).insert address consts.emptyTrieRoot, ∅⟩
  let cold := tracedReplayPreparation ctx consts.emptyTrieRoot (patchesOneAddress address)
    ProviderReadCache.empty
  let warm := tracedReplayPreparation ctx consts.emptyTrieRoot (patchesOneAddress address) recorded
  match cold, warm with
  | ([key], (.ok _, afterCold)), ([], (.ok _, afterWarm)) =>
    key == address.toBytes.toByteArray &&
      afterCold.addresses[address]? == some consts.emptyTrieRoot &&
      afterWarm.addresses[address]? == some consts.emptyTrieRoot
  | _, _ => false

end STFSpec.StateWitness.WitnessBackend
