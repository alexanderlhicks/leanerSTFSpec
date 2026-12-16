/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Commit.Decoder
import STFSpec.Commit.Lookup
import STFSpec.State.PreState
import STFSpec.StateCommit.AccountDecode
import STFSpec.StateCommit.StorageDecode
import STFSpec.StateWitness.CodeDB

/-!
# Witness trie reads

Library `EthStateWitness`. Account and storage reads share one success-only memo of
secured tries. The address table records the storage roots of successful account reads.
The private provider carries both tables in pure `StateM`.
Spec guidance: `STFSpec/informal/modules/EthStateWitness.md` W2–W4, W10 and §7.
-/

namespace STFSpec.StateWitness.WitnessBackend

open STFSpec.Base STFSpec.Commit STFSpec.Hash STFSpec.State
open STFSpec.StateCommit (decodeAccountLeaf decodeStorageLeaf)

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

/-- Install the witness reads in the existing `PreState` fields and forward the supplied
root action. EELS `src/ethereum/forks/amsterdam/witness_state.py:75–81,96–137` at the pin. -/
private def cachedProvider (ctx : ReadContext) (parent : Hash32) (codes : CodeDB)
    (root : RootProvider) : PreState (StateM ProviderReadCache) :=
  { getAccount? := fun address cache ↦
      let ((observed, addresses), tries) :=
        (readAccount ctx parent address cache.addresses).run cache.tries
      (observed, ⟨addresses, tries⟩)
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

end STFSpec.StateWitness.WitnessBackend
