/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Block
import STFSpec.Block.BlockAcc
import STFSpec.Block.BlockAccessListHash
import STFSpec.Block.BlockError
import STFSpec.Block.BlockParams
import STFSpec.Block.HeaderRlp
import STFSpec.Block.LogsBloom
import STFSpec.Block.RequestsHash
import STFSpec.Block.TransactionEnvelope
import STFSpec.Block.WithdrawalRlp
import STFSpec.Commit.Root
import STFSpec.State.BlockExtraction

/-!
# Execute an Amsterdam block

Library `EthBlock`. Check the encoded size before execution. Check the commitments
of a reached block body and return the extracted block diff. EELS
`src/ethereum/forks/amsterdam/fork.py:292–293,324–358`.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` R-EB and §§3–4, 7.
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Codec STFSpec.Commit STFSpec.Hash STFSpec.State

private noncomputable def blockTxItem : BlockTx → RlpItem
  | .legacy tx => .list [
      RlpEncode.toRlp tx.nonce, RlpEncode.toRlp tx.gasPrice, RlpEncode.toRlp tx.gas,
      (match tx.to with | none => .bytes ByteArray.empty | some address => RlpEncode.toRlp address),
      RlpEncode.toRlp tx.value, .bytes tx.data.toByteArray,
      RlpEncode.toRlp tx.v, RlpEncode.toRlp tx.r, RlpEncode.toRlp tx.s]
  | .typed wire => .bytes wire

private noncomputable def blockItem (block : Block) : RlpItem :=
  .list [RlpEncode.toRlp block.header,
    .list (block.transactions.toList.map blockTxItem),
    .list (block.ommers.toList.map RlpEncode.toRlp),
    .list (block.withdrawals.toList.map RlpEncode.toRlp)]

private def blockTxRlpSize : BlockTx → Nat
  | .legacy tx => (BlockTx.trieValue.encode (some (.legacy tx))).size
  | .typed wire => Rlp.encodedSize (.bytes wire)

private theorem blockTxRlpSize_eq (tx : BlockTx) :
    blockTxRlpSize tx = Rlp.encodedSize (blockTxItem tx) := by
  cases tx with
  | legacy fields =>
    rw [blockTxRlpSize, BlockTx.trieValue_encode, Rlp.size_encode]
    rfl
  | typed wire => rfl

private def listRlpWidth (payload : Nat) : Nat :=
  (if payload < 56 then 1 else 1 + (Uint.toBeBytes payload).size) + payload

private theorem payloadWidth_eq (items : List RlpItem) :
    (Rlp.encodePayloadModel items).length = (items.map Rlp.encodedSize).sum := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [Rlp.encodePayloadModel_cons, List.length_append, List.map_cons, List.sum_cons,
      ← Rlp.encodedSize_eq_model_length, ih]

private theorem listRlpWidth_eq (items : List RlpItem) :
    listRlpWidth (items.map Rlp.encodedSize).sum = Rlp.encodedSize (.list items) := by
  rw [← Rlp.size_encode, Rlp.size_encode_list, payloadWidth_eq]
  rfl

private def arrayRlpWidth {α : Type} (width : α → Nat) (items : Array α) : Nat :=
  listRlpWidth (items.foldl (fun size item => size + width item) 0)

private theorem widthFold_eq {α : Type} (width : α → Nat) (items : List α) (initial : Nat) :
    items.foldl (fun size item => size + width item) initial = initial + (items.map width).sum := by
  induction items generalizing initial with
  | nil => simp
  | cons item rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

private theorem arrayRlpWidth_eq {α : Type} (width : α → Nat) (item : α → RlpItem)
    (agrees : ∀ entry, width entry = Rlp.encodedSize (item entry)) (items : Array α) :
    arrayRlpWidth width items = Rlp.encodedSize (.list (items.toList.map item)) := by
  have mapped : items.toList.map width = (items.toList.map item).map Rlp.encodedSize := by
    rw [List.map_map]
    apply List.map_congr_left
    intro entry _
    exact agrees entry
  rw [arrayRlpWidth, ← Array.foldl_toList, widthFold_eq, Nat.zero_add, mapped, listRlpWidth_eq]

/-- Count the full block wire by adding the four field widths and the outer list prefix.
EELS `src/ethereum/forks/amsterdam/fork.py:292–293` at the pin. -/
private def blockRlpSize (block : Block) : Nat :=
  listRlpWidth (Rlp.encodedSize (RlpEncode.toRlp block.header) +
    arrayRlpWidth blockTxRlpSize block.transactions +
    arrayRlpWidth (fun header => Rlp.encodedSize (RlpEncode.toRlp header)) block.ommers +
    arrayRlpWidth (fun withdrawal => Rlp.encodedSize (RlpEncode.toRlp withdrawal)) block.withdrawals)

private theorem blockRlpSize_eq (block : Block) :
    blockRlpSize block = Rlp.encodedSize (blockItem block) := by
  unfold blockRlpSize blockItem
  rw [arrayRlpWidth_eq _ blockTxItem blockTxRlpSize_eq block.transactions,
    arrayRlpWidth_eq _ RlpEncode.toRlp (fun _ => rfl) block.ommers,
    arrayRlpWidth_eq _ RlpEncode.toRlp (fun _ => rfl) block.withdrawals]
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]
    using (listRlpWidth_eq [RlpEncode.toRlp block.header,
      .list (block.transactions.toList.map blockTxItem),
      .list (block.ommers.toList.map RlpEncode.toRlp),
      .list (block.withdrawals.toList.map RlpEncode.toRlp)])

private theorem blockRlpSize_exact (block : Block) :
    blockRlpSize block = (Rlp.encode (blockItem block)).size := by
  rw [blockRlpSize_eq, Rlp.size_encode]

private theorem listSize_boundsPayload (items : List RlpItem) :
    (Rlp.encodePayloadModel items).length ≤ Rlp.encodedSize (.list items) := by
  rw [← Rlp.size_encode, Rlp.size_encode_list]
  omega

private theorem itemSize_pos (item : RlpItem) : 0 < Rlp.encodedSize item := by
  cases item with
  | list fields =>
    rw [← Rlp.size_encode, Rlp.size_encode_list]
    split <;> omega
  | bytes wire =>
    change 0 < Rlp.encodedSize (.bytes wire)
    rw [← Rlp.size_encode]
    change 0 < (Rlp.encodeBytes wire).size
    rw [Rlp.size_encodeBytes]
    split
    · omega
    · split <;> omega

private theorem listPayloadBoundsCount (items : List RlpItem) :
    items.length ≤ (Rlp.encodePayloadModel items).length := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons item rest ih =>
    rw [Rlp.encodePayloadModel_cons, List.length_append, List.length_cons]
    have positive := itemSize_pos item
    rw [Rlp.encodedSize_eq_model_length] at positive
    omega

private theorem listPayloadBoundsItem (before after : List RlpItem) (item : RlpItem) :
    Rlp.encodedSize item ≤ (Rlp.encodePayloadModel (before ++ item :: after)).length := by
  rw [Rlp.encodePayloadModel_append, Rlp.encodePayloadModel_cons, List.length_append,
    List.length_append, Rlp.encodedSize_eq_model_length]
  omega

private theorem blockRlpSize_boundsTransactionCount (block : Block) :
    block.transactions.size ≤ blockRlpSize block := by
  rw [blockRlpSize_eq]
  let items := block.transactions.toList.map blockTxItem
  have size := listPayloadBoundsCount items
  have entry := listSize_boundsPayload items
  have payload := listPayloadBoundsItem [RlpEncode.toRlp block.header]
    [.list (block.ommers.toList.map RlpEncode.toRlp),
      .list (block.withdrawals.toList.map RlpEncode.toRlp)] (.list items)
  have full := listSize_boundsPayload [RlpEncode.toRlp block.header, .list items,
    .list (block.ommers.toList.map RlpEncode.toRlp), .list (block.withdrawals.toList.map RlpEncode.toRlp)]
  have count : items.length = block.transactions.size := by simp [items]
  rw [count] at size
  exact Nat.le_trans size (Nat.le_trans entry (Nat.le_trans payload full))

/-- Reject exactly when the encoded block exceeds the configured byte limit.
EELS `src/ethereum/forks/amsterdam/fork.py:292–293` at the pin. -/
private def checkBlockRlpSize (params : BlockParams) (block : Block) : Except BlockError Unit :=
  if blockRlpSize block > params.maxRlpBlockSize then .error .rlpSizeExceeded else .ok ()

private theorem checkBlockRlpSize_eq (params : BlockParams) (block : Block) :
    checkBlockRlpSize params block =
      if (Rlp.encode (blockItem block)).size > params.maxRlpBlockSize then
        .error .rlpSizeExceeded
      else .ok () := by
  rw [checkBlockRlpSize, blockRlpSize_exact]

private theorem checkBlockRlpSize_fitsFinalIndex (params : BlockParams) (block : Block)
    (accepted : checkBlockRlpSize params block = .ok ())
    (limitFits : params.maxRlpBlockSize + 1 < 2 ^ 32) :
    block.transactions.size + 1 < 2 ^ 32 := by
  have measured : blockRlpSize block ≤ params.maxRlpBlockSize := by
    by_cases exceeds : blockRlpSize block > params.maxRlpBlockSize
    · simp [checkBlockRlpSize, exceeds] at accepted
    · omega
  have count := blockRlpSize_boundsTransactionCount block
  omega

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
