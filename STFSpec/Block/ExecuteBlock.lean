/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockAcc
import STFSpec.Block.BlockAccessListHash
import STFSpec.Block.BlockError
import STFSpec.Block.Header
import STFSpec.Block.LogsBloom
import STFSpec.Block.RequestsHash
import STFSpec.Commit.Root
import STFSpec.State.BlockExtraction

/-!
# Execute an Amsterdam block

Library `EthBlock`. Check the commitments of a reached block body and return
the extracted block diff. EELS `src/ethereum/forks/amsterdam/fork.py:324–358`.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` R-EB and §§3–4, 7.
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Codec STFSpec.Commit STFSpec.Hash STFSpec.State

private abbrev PositionMap := Std.ExtTreeMap Nibbles ByteArray

private def positionKey (position : Nat) : Nibbles :=
  bytesToNibbleList (Rlp.encode (Rlp.ofNat position))

private def positionStep (state : Nat × PositionMap) (wire : ByteArray) : Nat × PositionMap :=
  (state.1 + 1, state.2.insert (positionKey state.1) wire)

private def arrayPositionMap (values : Array ByteArray) : PositionMap :=
  (values.foldl positionStep (0, ∅)).2

private def listPositionMap (values : List ByteArray) : PositionMap :=
  values.zipIdx.foldl (fun trie (wire, position) => trie.insert (positionKey position) wire) ∅

private theorem positionFold_eq (values : List ByteArray) (position : Nat) (trie : PositionMap) :
    (values.foldl positionStep (position, trie)).2 =
      (values.zipIdx position).foldl (fun map (wire, slot) => map.insert (positionKey slot) wire) trie := by
  induction values generalizing position trie with
  | nil => rfl
  | cons wire rest ih =>
    simp only [List.foldl_cons, List.zipIdx_cons, positionStep]
    exact ih _ _

private theorem arrayPositionMap_eq (values : Array ByteArray) :
    arrayPositionMap values = listPositionMap values.toList := by
  unfold arrayPositionMap listPositionMap
  rw [← Array.foldl_toList]
  exact positionFold_eq _ _ _

private structure Commitments where
  stateRoot : Hash32
  transactionsRoot : Hash32
  receiptRoot : Hash32
  bloom : Bloom
  withdrawalsRoot : Hash32
  requestsHash : Hash32
  blockAccessListHash : Hash32

private def collectCommitments {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (out : BlockOutput) (stateRoot : Hash32) : m Commitments := do
  let transactionsRoot ← mathRoot consts.emptyTrieRoot (arrayPositionMap out.transactionValues)
  let receiptRoot ← mathRoot consts.emptyTrieRoot (arrayPositionMap out.receiptValues)
  let bloom ← logsBloom out.blockLogs.toList.toArray
  let withdrawalsRoot ← mathRoot consts.emptyTrieRoot (arrayPositionMap out.withdrawalValues)
  let requestsHash := computeRequestsHash out.requests.toList
  let blockAccessListHash ← hashBlockAccessList out.blockAccessList
  return ⟨stateRoot, transactionsRoot, receiptRoot, bloom, withdrawalsRoot, requestsHash, blockAccessListHash⟩

private def checkCommitments (header : Header) (out : BlockOutput) (c : Commitments) : Except BlockError Unit :=
  if max out.blockGasUsed out.blockStateGasUsed ≠ header.gasUsed then .error .gasUsedMismatch
  else if c.transactionsRoot ≠ header.transactionsRoot then .error .transactionsRootMismatch
  else if c.stateRoot ≠ header.stateRoot then .error .stateRootMismatch
  else if c.receiptRoot ≠ header.receiptRoot then .error .receiptRootMismatch
  else if c.bloom ≠ header.bloom then .error .bloomMismatch
  else if c.withdrawalsRoot ≠ header.withdrawalsRoot then .error .withdrawalsRootMismatch
  else if out.blobGasUsed ≠ header.blobGasUsed then .error .blobGasUsedMismatch
  else if c.requestsHash ≠ header.requestsHash then .error .requestsHashMismatch
  else if c.blockAccessListHash ≠ header.blockAccessListHash then .error .blockAccessListHashMismatch
  else .ok ()

private theorem gasMismatchFirst (header : Header) (out : BlockOutput) (c : Commitments)
    (mismatch : max out.blockGasUsed out.blockStateGasUsed ≠ header.gasUsed) :
    checkCommitments header out c = .error .gasUsedMismatch := by
  rw [checkCommitments, ite_eq_left mismatch]

private theorem guardAccepts (p : Prop) [Decidable p] (error : BlockError) (next : Except BlockError Unit) :
    (if p then .error error else next) = .ok () ↔ ¬ p ∧ next = .ok () := by
  by_cases cond : p <;> simp [cond]

private theorem checkedFields (header : Header) (out : BlockOutput) (c : Commitments) :
    checkCommitments header out c = .ok () ↔
      max out.blockGasUsed out.blockStateGasUsed = header.gasUsed ∧
      c.transactionsRoot = header.transactionsRoot ∧ c.stateRoot = header.stateRoot ∧
      c.receiptRoot = header.receiptRoot ∧ c.bloom = header.bloom ∧ c.withdrawalsRoot = header.withdrawalsRoot ∧
      out.blobGasUsed = header.blobGasUsed ∧ c.requestsHash = header.requestsHash ∧
      c.blockAccessListHash = header.blockAccessListHash := by
  simp only [checkCommitments, guardAccepts, Decidable.not_not, and_true]

private def checkBlockExecutionResult {m : Type → Type} [Monad m] [KeccakQuery m]
    (header : Header) (acc : BlockAcc m) : m (Except BlockError BlockDiff) := do
  let state := acc.2.1
  let diff := extractBlockDiff state
  match ← state.preState.stateRoot diff with
  | .error error => return .error (.witness error)
  | .ok root =>
    let commitments ← collectCommitments state.consts acc.1 root
    return (checkCommitments header acc.1 commitments).map fun _ => diff

private theorem checkBlockExecutionResult_run {m : Type → Type} [Monad m] [KeccakQuery m]
    (header : Header) (acc : BlockAcc m) :
    checkBlockExecutionResult header acc = (do
      let state := acc.2.1
      let diff := extractBlockDiff state
      match ← state.preState.stateRoot diff with
      | .error error => return .error (.witness error)
      | .ok root =>
        let commitments ← collectCommitments state.consts acc.1 root
        return (checkCommitments header acc.1 commitments).map fun _ => diff) := rfl

private theorem checkBlockExecutionResult_rootError {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (header : Header) (acc : BlockAcc m) (error : WitnessError)
    (failure : acc.2.1.preState.stateRoot (extractBlockDiff acc.2.1) = pure (.error error)) :
    checkBlockExecutionResult header acc = pure (.error (.witness error)) := by
  simp only [checkBlockExecutionResult, failure, pure_bind]

private theorem checkBlockExecutionResult_gasMismatch {m : Type → Type} [Monad m] [KeccakQuery m]
    (header : Header) (acc : BlockAcc m)
    (mismatch : max acc.1.blockGasUsed acc.1.blockStateGasUsed ≠ header.gasUsed) :
    checkBlockExecutionResult header acc = (do
      let state := acc.2.1
      match ← state.preState.stateRoot (extractBlockDiff state) with
      | .error error => return .error (.witness error)
      | .ok root =>
        let _ ← collectCommitments state.consts acc.1 root
        return .error .gasUsedMismatch) := by
  simp only [checkBlockExecutionResult, gasMismatchFirst header acc.1 _ mismatch, Except.map]

end STFSpec.Block
