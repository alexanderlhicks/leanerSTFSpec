/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Commit.Decoder
import STFSpec.Commit.Lookup

/-!
# Witness trie reads

Library `EthStateWitness`. Acquire a secured read trie for a selected root and
look up the key through one private success-only memo. Spec guidance:
`STFSpec/informal/modules/EthStateWitness.md` W2, W10 and §7.
-/

namespace STFSpec.StateWitness.WitnessBackend

open STFSpec.Base STFSpec.Commit STFSpec.Hash

private structure ReadContext where
  consts : HashConsts
  nodes : NodeDB

private abbrev ReadMemo := Std.HashMap Hash32 IncrementalMPT

section

variable (ctx : ReadContext)
local notation "EMPTY_TRIE_ROOT" => ctx.consts.emptyTrieRoot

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

private def ReadMemo.Sound (ctx : ReadContext) (memo : ReadMemo) : Prop :=
  ∀ root trie, memo[root]? = some trie → freshReadTrie ctx root = .ok trie

private theorem acquireReadTrie_run (ctx : ReadContext) (root : Hash32) (memo : ReadMemo) :
    (acquireReadTrie ctx root).run memo =
      match memo[root]? with
      | some trie => (.ok trie, memo)
      | none =>
        match freshReadTrie ctx root with
        | .error problem => (.error problem, memo)
        | .ok trie => (.ok trie, memo.insert root trie) := rfl

private theorem ReadMemo.empty_sound (ctx : ReadContext) : ReadMemo.Sound ctx ∅ := by
  intro root trie stored
  simp at stored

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

private theorem readTriePath_run (ctx : ReadContext) (root : Hash32) (key : ByteArray)
    (memo : ReadMemo) :
    (readTriePath ctx root key).run memo =
      let (reply, reached) := (acquireReadTrie ctx root).run memo
      (reply.map fun trie ↦
        lookup trie.root (bytesToNibbleList (Id.run (KeccakQuery.keccak key)).toBytes.toByteArray), reached) := by
  rw [readTriePath, StateT.run_bind]
  generalize equation : (acquireReadTrie ctx root).run memo = observed
  obtain ⟨reply, reached⟩ := observed
  cases reply <;> rfl

private theorem readTriePath_correct (ctx : ReadContext) (root : Hash32) (key : ByteArray)
    (memo : ReadMemo) (sound : ReadMemo.Sound ctx memo) :
    let result := (readTriePath ctx root key).run memo
    result.1 = (freshReadTrie ctx root).map (fun trie ↦
      lookup trie.root (bytesToNibbleList (Id.run (KeccakQuery.keccak key)).toBytes.toByteArray)) ∧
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

private theorem readTriePath_failed_acquisition (ctx : ReadContext) (root : Hash32)
    (key : ByteArray) (memo : ReadMemo) (problem : TrieError)
    (cold : memo[root]? = none) (failure : freshReadTrie ctx root = .error problem) :
    (readTriePath ctx root key).run memo = (.error problem, memo) := by
  rw [readTriePath_run]
  simp only [acquireReadTrie_run, cold, failure, Except.map]

private theorem readTriePath_keeps_cold_success (ctx : ReadContext) (root : Hash32)
    (key : ByteArray) (memo : ReadMemo) (trie : IncrementalMPT)
    (cold : memo[root]? = none) (fresh : freshReadTrie ctx root = .ok trie) :
    ((readTriePath ctx root key).run memo).2 = memo.insert root trie := by
  rw [readTriePath_run]
  simp only [acquireReadTrie_run, cold, fresh]

end STFSpec.StateWitness.WitnessBackend
