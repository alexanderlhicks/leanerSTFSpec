/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.TaylorExponential
import STFSpec.Block.BaseFee
import STFSpec.Block.Block
import STFSpec.Block.BlockAcc
import STFSpec.Block.BlockAccessListHash
import STFSpec.Block.BlockConfig
import STFSpec.Block.BlockError
import STFSpec.Block.BlockParams
import STFSpec.Block.ChainContext
import STFSpec.Block.GasLimit
import STFSpec.Block.HeaderRlp
import STFSpec.Block.LogsBloom
import STFSpec.Block.ReceiptEnvelope
import STFSpec.Block.RequestsHash
import STFSpec.Block.TransactionEnvelope
import STFSpec.Block.WithdrawalRlp
import STFSpec.Commit.Root
import STFSpec.State.BlockExtraction
import STFSpec.State.BlockInitialization
import STFSpec.Vm.Core.Environments

/-!
# Execute an Amsterdam block

Library `EthBlock`. Check the block entry and create its initial state. Check the
commitments of a reached block body and return the extracted block diff. Compose the entry,
a supplied body and the commitment check. EELS
`src/ethereum/forks/amsterdam/fork.py:292–358,424–478`.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` R-EB and §§3–4, 7.
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Codec STFSpec.Commit STFSpec.Hash STFSpec.State

/-- The RLP item of one block transaction entry. A legacy transaction is the list of its nine
fields in order, with empty bytes for an absent recipient. A typed transaction is the byte
string of its wire bytes. This definition is a proof-only model for the size laws. Only
`blockItem` and theorems in this file refer to it. EELS
`src/ethereum/forks/amsterdam/transactions.py:101–143` and
`src/ethereum/forks/amsterdam/blocks.py:308` at the pin. -/
private noncomputable def blockTxItem : BlockTx → RlpItem
  | .legacy tx => .list [
      RlpEncode.toRlp tx.nonce, RlpEncode.toRlp tx.gasPrice, RlpEncode.toRlp tx.gas,
      (match tx.to with
        | none => .bytes ByteArray.empty
        | some address => RlpEncode.toRlp address),
      RlpEncode.toRlp tx.value, .bytes tx.data.toByteArray,
      RlpEncode.toRlp tx.v, RlpEncode.toRlp tx.r, RlpEncode.toRlp tx.s]
  | .typed wire => .bytes wire

/-- The RLP item of a block. It is the list of the header item, the list of the `blockTxItem`
items of the transactions, the list of the ommer header items and the list of the withdrawal
items. This definition is a proof-only model for the size laws. Only theorems in this file
refer to it. EELS `src/ethereum/forks/amsterdam/blocks.py:276–324` at the pin. -/
private noncomputable def blockItem (block : Block) : RlpItem :=
  .list [RlpEncode.toRlp block.header,
    .list (block.transactions.toList.map blockTxItem),
    .list (block.ommers.toList.map RlpEncode.toRlp),
    .list (block.withdrawals.toList.map RlpEncode.toRlp)]

/-- The encoded size of one block transaction entry. A legacy transaction counts the size of
its `BlockTx.trieValue` encoding. A typed transaction counts `Rlp.encodedSize` of its wire
bytes as a byte string. -/
private def blockTxRlpSize : BlockTx → Nat
  | .legacy tx => (BlockTx.trieValue.encode (some (.legacy tx))).size
  | .typed wire => Rlp.encodedSize (.bytes wire)

/-- `blockTxRlpSize` is the encoded size of the `blockTxItem` of the transaction. -/
private theorem blockTxRlpSize_eq (tx : BlockTx) :
    blockTxRlpSize tx = Rlp.encodedSize (blockTxItem tx) := by
  cases tx with
  | legacy fields =>
    rw [blockTxRlpSize, BlockTx.trieValue_encode, Rlp.size_encode]
    rfl
  | typed wire => rfl

/-- The encoded size of an RLP list whose payload has `payload` bytes. Below 56 payload bytes
the prefix is one byte. Otherwise the prefix is one byte plus the length of
`Uint.toBeBytes payload`. -/
private def listRlpWidth (payload : Nat) : Nat :=
  (if payload < 56 then 1 else 1 + (Uint.toBeBytes payload).size) + payload

/-- The length of `Rlp.encodePayloadModel items` is the sum of the encoded sizes of
`items`. -/
private theorem payloadWidth_eq (items : List RlpItem) :
    (Rlp.encodePayloadModel items).length = (items.map Rlp.encodedSize).sum := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [Rlp.encodePayloadModel_cons, List.length_append, List.map_cons, List.sum_cons,
      ← Rlp.encodedSize_eq_model_length, ih]

/-- `listRlpWidth` of the sum of the encoded sizes of `items` is the encoded size of the list
of `items`. -/
private theorem listRlpWidth_eq (items : List RlpItem) :
    listRlpWidth (items.map Rlp.encodedSize).sum = Rlp.encodedSize (.list items) := by
  rw [← Rlp.size_encode, Rlp.size_encode_list, payloadWidth_eq]
  rfl

/-- The encoded size of an RLP list whose payload size is the sum of `width` over
`items`. -/
private def arrayRlpWidth {α : Type} (width : α → Nat) (items : Array α) : Nat :=
  listRlpWidth (items.foldl (fun size item ↦ size + width item) 0)

/-- The left fold that adds `width` to `initial` gives `initial` plus the sum of `width` over
`items`. -/
private theorem widthFold_eq {α : Type} (width : α → Nat) (items : List α) (initial : Nat) :
    items.foldl (fun size item ↦ size + width item) initial =
      initial + (items.map width).sum := by
  induction items generalizing initial with
  | nil => simp
  | cons item rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

/-- If `width` agrees with the encoded size of `item` on every entry, then `arrayRlpWidth` is
the encoded size of the list of the `item` images of `items`. -/
private theorem arrayRlpWidth_eq {α : Type} (width : α → Nat) (item : α → RlpItem)
    (agrees : ∀ entry, width entry = Rlp.encodedSize (item entry)) (items : Array α) :
    arrayRlpWidth width items = Rlp.encodedSize (.list (items.toList.map item)) := by
  have mapped : items.toList.map width = (items.toList.map item).map Rlp.encodedSize := by
    rw [List.map_map]
    apply List.map_congr_left
    intro entry _
    exact agrees entry
  rw [arrayRlpWidth, ← Array.foldl_toList, widthFold_eq, Nat.zero_add, mapped, listRlpWidth_eq]

/-- Count the encoded size of the full block by adding the encoded sizes of the four fields and
the outer list prefix.
EELS `src/ethereum/forks/amsterdam/fork.py:292–293` at the pin. -/
private def blockRlpSize (block : Block) : Nat :=
  listRlpWidth (Rlp.encodedSize (RlpEncode.toRlp block.header) +
    arrayRlpWidth blockTxRlpSize block.transactions +
    arrayRlpWidth (fun header ↦ Rlp.encodedSize (RlpEncode.toRlp header)) block.ommers +
    arrayRlpWidth (fun withdrawal ↦ Rlp.encodedSize (RlpEncode.toRlp withdrawal))
      block.withdrawals)

/-- `blockRlpSize` is the encoded size of `blockItem`. -/
private theorem blockRlpSize_eq (block : Block) :
    blockRlpSize block = Rlp.encodedSize (blockItem block) := by
  unfold blockRlpSize blockItem
  rw [arrayRlpWidth_eq _ blockTxItem blockTxRlpSize_eq block.transactions,
    arrayRlpWidth_eq _ RlpEncode.toRlp (fun _ ↦ rfl) block.ommers,
    arrayRlpWidth_eq _ RlpEncode.toRlp (fun _ ↦ rfl) block.withdrawals]
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      Nat.add_assoc]
    using (listRlpWidth_eq [RlpEncode.toRlp block.header,
      .list (block.transactions.toList.map blockTxItem),
      .list (block.ommers.toList.map RlpEncode.toRlp),
      .list (block.withdrawals.toList.map RlpEncode.toRlp)])

/-- `blockRlpSize` is the byte length of the RLP encoding of `blockItem`. -/
private theorem blockRlpSize_exact (block : Block) :
    blockRlpSize block = (Rlp.encode (blockItem block)).size := by
  rw [blockRlpSize_eq, Rlp.size_encode]

/-- The model payload of a list of items is no longer than the encoded size of the
list. -/
private theorem listSize_boundsPayload (items : List RlpItem) :
    (Rlp.encodePayloadModel items).length ≤ Rlp.encodedSize (.list items) := by
  rw [← Rlp.size_encode, Rlp.size_encode_list]
  omega

/-- Every RLP item has a positive encoded size. -/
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

/-- The model payload of a list of items is at least as long as the number of items. -/
private theorem listPayloadBoundsCount (items : List RlpItem) :
    items.length ≤ (Rlp.encodePayloadModel items).length := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons item rest ih =>
    rw [Rlp.encodePayloadModel_cons, List.length_append, List.length_cons]
    have positive := itemSize_pos item
    rw [Rlp.encodedSize_eq_model_length] at positive
    omega

/-- The model payload of `before ++ item :: after` is at least as long as the encoded size of
`item`. -/
private theorem listPayloadBoundsItem (before after : List RlpItem) (item : RlpItem) :
    Rlp.encodedSize item ≤ (Rlp.encodePayloadModel (before ++ item :: after)).length := by
  rw [Rlp.encodePayloadModel_append, Rlp.encodePayloadModel_cons, List.length_append,
    List.length_append, Rlp.encodedSize_eq_model_length]
  omega

/-- The number of transactions of a block is at most `blockRlpSize` of the block. -/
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
    .list (block.ommers.toList.map RlpEncode.toRlp),
    .list (block.withdrawals.toList.map RlpEncode.toRlp)]
  have count : items.length = block.transactions.size := by simp [items]
  rw [count] at size
  exact Nat.le_trans size (Nat.le_trans entry (Nat.le_trans payload full))

/-- Reject exactly when the encoded block exceeds the configured byte limit.
EELS `src/ethereum/forks/amsterdam/fork.py:292–293` at the pin. -/
private def checkBlockRlpSize (params : BlockParams) (block : Block) : Except BlockError Unit :=
  if blockRlpSize block > params.maxRlpBlockSize then .error .rlpSizeExceeded else .ok ()

/-- `checkBlockRlpSize` rejects with `rlpSizeExceeded` exactly when the RLP encoding of
`blockItem` is longer than `params.maxRlpBlockSize` bytes, and accepts otherwise. -/
private theorem checkBlockRlpSize_eq (params : BlockParams) (block : Block) :
    checkBlockRlpSize params block =
      if (Rlp.encode (blockItem block)).size > params.maxRlpBlockSize then
        .error .rlpSizeExceeded
      else .ok () := by
  rw [checkBlockRlpSize, blockRlpSize_exact]

/-- If `checkBlockRlpSize` accepts the block and `params.maxRlpBlockSize + 1 < 2 ^ 32`, then
`block.transactions.size + 1 < 2 ^ 32`. -/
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

open STFSpec.Vm.Core (GasCosts)

/-- Multiply `costs.perBlob` by the blob gas price at `excess`. The price is
`taylorExponential costs.blobMinGasPrice excess.toNat costs.blobBaseFeeUpdateFraction`.
EELS `src/ethereum/forks/amsterdam/vm/gas.py:920–921,957–976` at the pin. -/
private def blobTargetPrice (costs : GasCosts) (excess : U64)
    (positive : 0 < costs.blobBaseFeeUpdateFraction) : Nat :=
  costs.perBlob.toNat * taylorExponential costs.blobMinGasPrice excess.toNat
    costs.blobBaseFeeUpdateFraction positive

/-- Saturating the quote at the comparison bound preserves the strict test after scaling. -/
private theorem scaledCappedPrice_lt (scale bound quote : Nat) :
    scale * min bound quote < bound ↔ scale * quote < bound := by
  cases scale with
  | zero => simp
  | succ scale =>
    by_cases small : quote ≤ bound
    · rw [Nat.min_eq_right small]
    · have large : bound ≤ quote := Nat.le_of_not_ge small
      rw [Nat.min_eq_left large]
      have atCap : bound ≤ (scale + 1) * bound := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.le_add_left _ _
      have atQuote := Nat.le_trans atCap (Nat.mul_le_mul_left (scale + 1) large)
      exact iff_of_false (Nat.not_lt.mpr atCap) (Nat.not_lt.mpr atQuote)

/-- Compare the scaled price with `bound` by evaluating the Taylor quote up to that bound. -/
private def decideBlobTargetPriceBelow (costs : GasCosts) (excess : U64) (bound : Nat)
    (positive : 0 < costs.blobBaseFeeUpdateFraction) :
    Decidable (blobTargetPrice costs excess positive < bound) :=
  decidable_of_iff
    (costs.perBlob.toNat * taylorExponentialCapped costs.blobMinGasPrice excess.toNat
      costs.blobBaseFeeUpdateFraction bound positive < bound) (by
    rw [taylorExponentialCapped_eq]
    exact scaledCappedPrice_lt _ _ _)

/-- The divisor premises of `calculateExcessBlobGas` for `parent`. Each field states
that one divisor is positive on the branch of `calculateExcessBlobGas` that divides by
it. -/
private structure ExcessBlobGasDivisors (costs : GasCosts) (parent : ParentHeader) : Prop where
  /-- If the checked sum of `parent.excessBlobGas` and `parent.blobGasUsed` is `total`,
  and `total` is at least `costs.blobTargetGasPerBlock`, then
  `costs.blobBaseFeeUpdateFraction` is positive. -/
  fractionPositive : ∀ total,
    U64.checkedAdd parent.excessBlobGas parent.blobGasUsed = some total →
    costs.blobTargetGasPerBlock.toNat ≤ total.toNat →
    0 < costs.blobBaseFeeUpdateFraction
  /-- Assume that the checked sum of `parent.excessBlobGas` and `parent.blobGasUsed` is
  `total`, and that `total` is at least `costs.blobTargetGasPerBlock`. Assume also that
  `blobTargetPrice` at `parent.excessBlobGas` is less than
  `costs.blobBaseCost * parent.baseFeePerGas`. Assume that the checked difference
  `costs.blobScheduleMax - costs.blobScheduleTarget` is `delta`, and that the checked
  product of `parent.blobGasUsed` and `delta` is `scaled`. Then
  `costs.blobScheduleMax` is positive. -/
  scheduleMaxPositive : ∀ total
    (added : U64.checkedAdd parent.excessBlobGas parent.blobGasUsed = some total)
    (atThreshold : costs.blobTargetGasPerBlock.toNat ≤ total.toNat),
    blobTargetPrice costs parent.excessBlobGas (fractionPositive total added atThreshold) <
      costs.blobBaseCost * parent.baseFeePerGas →
    ∀ delta, U64.checkedSub costs.blobScheduleMax costs.blobScheduleTarget = some delta →
    ∀ scaled, U64.checkedMul parent.blobGasUsed delta = some scaled →
    0 < costs.blobScheduleMax.toNat

/-- Return the word of a checked U64 operation. A `none` result rejects with
`.arith .excessBlobGasOverflow`. -/
private def requireBlobGasWord : Option U64 → Except BlockError U64
  | none => .error (.arith .excessBlobGasOverflow)
  | some word => .ok word

/-- Divide `scaled` by `maximum` with floor division and return the quotient as a U64.
The premise `0 < maximum.toNat` excludes a zero divisor.
EELS `src/ethereum/forks/amsterdam/vm/gas.py:930` at the pin. -/
private def blobScheduleShare (scaled maximum : U64) (_positive : 0 < maximum.toNat) : U64 :=
  U64.ofNat (scaled.toNat / maximum.toNat)

/-- The value of `blobScheduleShare scaled maximum positive` is
`scaled.toNat / maximum.toNat`. The quotient is at most `scaled.toNat`, so it is
less than `2 ^ 64`. -/
private theorem blobScheduleShare_toNat (scaled maximum : U64) (positive : 0 < maximum.toNat) :
    (blobScheduleShare scaled maximum positive).toNat = scaled.toNat / maximum.toNat :=
  U64.toNat_ofNat_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (U64.toNat_lt scaled))

/-- Compute the reached excess with the source's checked U64 operations.
A `none` result of a checked operation rejects with `.arith .excessBlobGasOverflow`. The
source raises an overflow at the same operations. Examples are the sum at `vm/gas.py:916`
and the product and the sum at `vm/gas.py:930`.
EELS `src/ethereum/forks/amsterdam/vm/gas.py:886–933,957–976` at the pin. -/
private def calculateExcessBlobGasWith (costs : GasCosts) (parent : ParentHeader)
    (divisors : ExcessBlobGasDivisors costs parent)
    (decidePrice : ∀ positive : 0 < costs.blobBaseFeeUpdateFraction,
      Decidable (blobTargetPrice costs parent.excessBlobGas positive <
        costs.blobBaseCost * parent.baseFeePerGas)) : Except BlockError U64 :=
  let excess := parent.excessBlobGas
  let used := parent.blobGasUsed
  match added : U64.checkedAdd excess used with
  | none => .error (.arith .excessBlobGasOverflow)
  | some total =>
    if below : total.toNat < costs.blobTargetGasPerBlock.toNat then .ok U64.zero
    else
      have atThreshold := Nat.le_of_not_gt below
      let positive := divisors.fractionPositive total added atThreshold
      let targetPrice := blobTargetPrice costs excess positive
      let basePrice := costs.blobBaseCost * parent.baseFeePerGas
      letI : Decidable (targetPrice < basePrice) := decidePrice positive
      if high : targetPrice < basePrice then
        match difference : U64.checkedSub costs.blobScheduleMax costs.blobScheduleTarget with
        | none => .error (.arith .excessBlobGasOverflow)
        | some delta =>
          match product : U64.checkedMul used delta with
          | none => .error (.arith .excessBlobGasOverflow)
          | some scaled =>
            let positive := divisors.scheduleMaxPositive total added atThreshold high
              delta difference scaled product
            let share := blobScheduleShare scaled costs.blobScheduleMax positive
            requireBlobGasWord (U64.checkedAdd excess share)
      else
        requireBlobGasWord (U64.checkedSub total costs.blobTargetGasPerBlock)

/-- Compute the reached excess using the capped decision for the blob price comparison. -/
private def calculateExcessBlobGas (costs : GasCosts) (parent : ParentHeader)
    (divisors : ExcessBlobGasDivisors costs parent) : Except BlockError U64 :=
  calculateExcessBlobGasWith costs parent divisors
    (decideBlobTargetPriceBelow costs parent.excessBlobGas
      (costs.blobBaseCost * parent.baseFeePerGas))

/-- The capped decision preserves the complete result of the exact-price calculation. -/
private theorem calculateExcessBlobGas_eq_exact (costs : GasCosts) (parent : ParentHeader)
    (divisors : ExcessBlobGasDivisors costs parent) :
    calculateExcessBlobGas costs parent divisors =
      calculateExcessBlobGasWith costs parent divisors (fun _ ↦ inferInstance) := by
  unfold calculateExcessBlobGas
  congr 1
  funext positive
  exact Subsingleton.elim _ _

/-- If `parent.excessBlobGas.toNat + parent.blobGasUsed.toNat` is at least `2 ^ 64`,
then `calculateExcessBlobGas` rejects with `.arith .excessBlobGasOverflow`. The source raises
an overflow at this sum. EELS `src/ethereum/forks/amsterdam/vm/gas.py:916` at the pin. -/
private theorem calculateExcessBlobGas_sum_overflow (costs : GasCosts) (parent : ParentHeader)
    (divisors : ExcessBlobGasDivisors costs parent)
    (over : 2 ^ 64 ≤ parent.excessBlobGas.toNat + parent.blobGasUsed.toNat) :
    calculateExcessBlobGas costs parent divisors = .error (.arith .excessBlobGasOverflow) := by
  have failed := (U64.checkedAdd_eq_none_iff _ _).mpr over
  simp only [calculateExcessBlobGas, calculateExcessBlobGasWith]
  split
  · rfl
  · rename_i total added
    have impossible := added.symm.trans failed
    cases impossible

/-- The divisor premises of `calculateBaseFeePerGas` for `header` and `parent`.
The parent gas target is `parent.gasLimit / params.elasticityMultiplier`. -/
private structure HeaderBaseFeeDivisors (costs : GasCosts) (params : BlockParams)
    (parent : ParentHeader) (header : Header) : Prop where
  /-- `params.elasticityMultiplier` is positive. -/
  elasticityPositive : 0 < params.elasticityMultiplier
  /-- `costs.limitAdjustmentFactor` is positive. -/
  factorPositive : 0 < costs.limitAdjustmentFactor
  /-- If `checkGasLimit` accepts `header.gasLimit` against `parent.gasLimit`, and
  `parent.gasUsed` exceeds the parent gas target, then the target is positive. -/
  aboveTargetPositive :
    checkGasLimit costs header.gasLimit parent.gasLimit factorPositive = true →
    parent.gasLimit / params.elasticityMultiplier < parent.gasUsed →
    0 < parent.gasLimit / params.elasticityMultiplier
  /-- If `checkGasLimit` accepts `header.gasLimit` against `parent.gasLimit`, and
  `parent.gasUsed` differs from the parent gas target, then
  `params.baseFeeMaxChangeDenominator` is positive. -/
  changeDenominatorPositive :
    checkGasLimit costs header.gasLimit parent.gasLimit factorPositive = true →
    parent.gasUsed ≠ parent.gasLimit / params.elasticityMultiplier →
    0 < params.baseFeeMaxChangeDenominator

/-- If `checkGasLimit` accepts `child` against `parent`, then `parent` is at least
`costs.limitAdjustmentFactor`. A smaller `parent` makes the adjustment delta zero.
Then `checkGasLimit` rejects every `child`, because `child` is at least `parent` or at
most `parent`. -/
private theorem acceptedLimit_has_parentFactor (costs : GasCosts) (child parent : Nat)
    (factorPositive : 0 < costs.limitAdjustmentFactor)
    (accepted : checkGasLimit costs child parent factorPositive = true) :
    costs.limitAdjustmentFactor ≤ parent := by
  by_cases enough : costs.limitAdjustmentFactor ≤ parent
  · exact enough
  · have deltaZero := Nat.div_eq_of_lt (Nat.lt_of_not_ge enough)
    by_cases upper : parent ≤ child
    · simp [checkGasLimit, deltaZero, upper] at accepted
    · have lower : child ≤ parent := Nat.le_of_lt (Nat.lt_of_not_ge upper)
      simp [checkGasLimit, deltaZero, upper, lower] at accepted

/-- Build `HeaderBaseFeeDivisors` from a positive elasticity multiplier, a positive
limit adjustment factor, a positive base fee change denominator and
`params.elasticityMultiplier ≤ costs.limitAdjustmentFactor`. With the positive elasticity
multiplier, the last premise and `acceptedLimit_has_parentFactor` make the parent gas target
positive whenever `checkGasLimit` accepts. -/
private theorem headerBaseFeeDivisors_of_positive (costs : GasCosts) (params : BlockParams)
    (parent : ParentHeader) (header : Header) (elasticity : 0 < params.elasticityMultiplier)
    (factor : 0 < costs.limitAdjustmentFactor)
    (elasticity_le_factor : params.elasticityMultiplier ≤ costs.limitAdjustmentFactor)
    (denominator : 0 < params.baseFeeMaxChangeDenominator) :
    HeaderBaseFeeDivisors costs params parent header :=
  ⟨elasticity, factor,
    fun accepted _ ↦ Nat.div_pos
      (Nat.le_trans elasticity_le_factor
        (acceptedLimit_has_parentFactor costs header.gasLimit parent.gasLimit factor accepted))
      elasticity,
    fun _ _ ↦ denominator⟩

/-- Calculate the expected base fee of `header` with `calculateBaseFeePerGas`. The
arguments are `header.gasLimit`, `parent.gasLimit`, `parent.gasUsed` and
`parent.baseFeePerGas`. If `checkGasLimit` rejects `header.gasLimit` against
`parent.gasLimit`, the result is `.error (.header .gasLimit)`.
EELS `src/ethereum/forks/amsterdam/fork.py:455–460` at the pin, which calls
`src/ethereum/forks/amsterdam/fork.py:361–421`. -/
private def headerBaseFee (costs : GasCosts) (params : BlockParams)
    (parent : ParentHeader) (header : Header)
    (divisors : HeaderBaseFeeDivisors costs params parent header) : Except BlockError Nat :=
  calculateBaseFeePerGas costs params header.gasLimit parent.gasLimit parent.gasUsed
    parent.baseFeePerGas divisors.elasticityPositive divisors.factorPositive
    divisors.aboveTargetPositive divisors.changeDenominatorPositive

section

variable (consts : HashConsts)
local notation "EMPTY_OMMER_HASH" => consts.emptyOmmerHash

/-- Run the checks of `validate_header` that come before the parent hash check, in
source order. Each failed check rejects with its `.header` error. A rejection of
`calculateExcessBlobGas` or `headerBaseFee` propagates.
EELS `src/ethereum/forks/amsterdam/fork.py:445–474` at the pin. -/
private def checkHeaderBeforeParentHash (costs : GasCosts) (params : BlockParams)
    (parent : ParentHeader) (header : Header) (blobDivisors : ExcessBlobGasDivisors costs parent)
    (feeDivisors : HeaderBaseFeeDivisors costs params parent header) :
    Except BlockError Unit := do
  if header.number < 1 then throw (.header .numberZero)
  let excess ← calculateExcessBlobGas costs parent blobDivisors
  if header.excessBlobGas ≠ excess then throw (.header .excessBlobGas)
  if header.gasUsed > header.gasLimit then throw (.header .gasUsedExceedsGasLimit)
  let baseFee ← headerBaseFee costs params parent header feeDivisors
  if baseFee ≠ header.baseFeePerGas then throw (.header .baseFee)
  if header.timestamp.toNat ≤ parent.timestamp.toNat then throw (.header .timestamp)
  if header.number ≠ parent.number + 1 then throw (.header .number)
  if header.extraData.size > 32 then throw (.header .extraData)
  if header.difficulty ≠ 0 then throw (.header .difficulty)
  if header.nonce ≠ FixedBytes.ofNat 0 then throw (.header .nonce)
  if header.ommersHash ≠ EMPTY_OMMER_HASH then throw (.header .ommersHash)
  pure ()

/-- Validate an Amsterdam header with supplied constants and local arithmetic proofs.
EELS `src/ethereum/forks/amsterdam/fork.py:424–478` at the pin. -/
private def validateHeader {m : Type → Type} [Monad m] [KeccakQuery m]
    (costs : GasCosts) (params : BlockParams) (parent : ParentHeader) (header : Header)
    (blobDivisors : ExcessBlobGasDivisors costs parent)
    (feeDivisors : HeaderBaseFeeDivisors costs params parent header) :
    m (Except BlockError Unit) :=
  match checkHeaderBeforeParentHash consts costs params parent header blobDivisors feeDivisors with
  | .error problem => pure (.error problem)
  | .ok () => do
    let digest ← KeccakQuery.keccak (Rlp.encodeOf parent)
    return if header.parentHash = digest then .ok () else .error (.header .parentHash)

/-- If `checkHeaderBeforeParentHash` rejects with `problem`, then `validateHeader`
returns `pure (.error problem)` and makes no keccak query. -/
private theorem validateHeader_rejects_before_query {m : Type → Type} [Monad m] [KeccakQuery m]
    (costs : GasCosts) (params : BlockParams) (parent : ParentHeader) (header : Header)
    (blobDivisors : ExcessBlobGasDivisors costs parent)
    (feeDivisors : HeaderBaseFeeDivisors costs params parent header) (problem : BlockError)
    (rejected : checkHeaderBeforeParentHash consts costs params parent header blobDivisors
      feeDivisors = .error problem) :
    validateHeader (m := m) consts costs params parent header blobDivisors feeDivisors =
      pure (.error problem) := by
  simp only [validateHeader, rejected]

/-- If `checkHeaderBeforeParentHash` accepts, then `validateHeader` queries the keccak
of `Rlp.encodeOf parent`. It accepts if `header.parentHash` equals the digest, and it
rejects with `.header .parentHash` otherwise. -/
private theorem validateHeader_queries_parent {m : Type → Type} [Monad m] [KeccakQuery m]
    (costs : GasCosts) (params : BlockParams) (parent : ParentHeader) (header : Header)
    (blobDivisors : ExcessBlobGasDivisors costs parent)
    (feeDivisors : HeaderBaseFeeDivisors costs params parent header)
    (accepted : checkHeaderBeforeParentHash consts costs params parent header blobDivisors
      feeDivisors = .ok ()) :
    validateHeader (m := m) consts costs params parent header blobDivisors feeDivisors = (do
      let digest ← KeccakQuery.keccak (Rlp.encodeOf parent)
      return if header.parentHash = digest then .ok () else .error (.header .parentHash)) := by
  simp only [validateHeader, accepted]

/-- If `header.number = 0`, then `validateHeader` returns
`pure (.error (.header .numberZero))` and makes no keccak query. -/
private theorem validateHeader_numberZero {m : Type → Type} [Monad m] [KeccakQuery m]
    (costs : GasCosts) (params : BlockParams) (parent : ParentHeader) (header : Header)
    (blobDivisors : ExcessBlobGasDivisors costs parent)
    (feeDivisors : HeaderBaseFeeDivisors costs params parent header) (zero : header.number = 0) :
    validateHeader (m := m) consts costs params parent header blobDivisors feeDivisors =
      pure (.error (.header .numberZero)) := by
  apply validateHeader_rejects_before_query
  simp only [checkHeaderBeforeParentHash, zero, Nat.zero_lt_one, ite_true]
  rfl

end

/-- The result of a successful block entry: the fresh block state and the bound that lets the
final BAL index `block.transactions.size + 1` fit in 32 bits. -/
private structure PreparedBlockEntry (m : Type → Type) (block : Block) where
  /-- The fresh block state over the supplied pre-state and hash constants. -/
  state : BlockState m
  /-- The final BAL index `block.transactions.size + 1`, used after the last transaction, is
  below `2 ^ 32`. -/
  finalBalIndexFits : block.transactions.size + 1 < 2 ^ 32

section

variable {m : Type → Type} [Monad m] [KeccakQuery m]
variable (consts : HashConsts) (preState : PreState m) (costs : GasCosts) (params : BlockParams)
variable (parent : ParentHeader) (block : Block)
variable (blobDivisors : ExcessBlobGasDivisors costs parent)
variable (feeDivisors : HeaderBaseFeeDivisors costs params parent block.header)
variable (limitFits : params.maxRlpBlockSize + 1 < 2 ^ 32)

/-- Check the block size, header and ommers before creating the block state.
The successful path carries the bound for the final BAL index. The caller supplies the parent
header (`chain_context.parent_header`, `fork.py:295`), the local header arithmetic proofs and
`limitFits`, which the final BAL index bound uses.
EELS `src/ethereum/forks/amsterdam/fork.py:292–301` at the pin. -/
private def prepareBlockEntry : m (Except BlockError (PreparedBlockEntry m block)) :=
  match admitted : checkBlockRlpSize params block with
  | .error problem => pure (.error problem)
  | .ok () => do
    let headerResult ←
      validateHeader consts costs params parent block.header blobDivisors feeDivisors
    return match headerResult with
      | .error problem => .error problem
      | .ok () =>
        if block.ommers.isEmpty then
          .ok ⟨BlockState.new preState consts,
            checkBlockRlpSize_fitsFinalIndex params block admitted limitFits⟩
        else .error .ommersNotEmpty

/-- If `checkBlockRlpSize` rejects the block with `problem`, the entry returns that error
without queries. -/
private theorem prepareBlockEntry_sizeRejected (problem : BlockError)
    (rejected : checkBlockRlpSize params block = .error problem) :
    prepareBlockEntry consts preState costs params parent block blobDivisors
        feeDivisors limitFits =
      pure (.error problem) := by
  unfold prepareBlockEntry
  split
  · rename_i found
    rw [rejected] at found
    cases found
    rfl
  · rename_i found
    rw [rejected] at found
    contradiction

/-- If `checkBlockRlpSize` accepts the block, the entry validates the header and returns a
header error unchanged. After a valid header, nonempty ommers reject with
`.ommersNotEmpty`, and empty ommers give the fresh block state with the final BAL index
bound. -/
private theorem prepareBlockEntry_sizeAccepted
    (admitted : checkBlockRlpSize params block = .ok ()) :
    prepareBlockEntry consts preState costs params parent block blobDivisors
        feeDivisors limitFits =
      (do
        let headerResult ←
          validateHeader consts costs params parent block.header blobDivisors feeDivisors
        return match headerResult with
          | .error problem => .error problem
          | .ok () =>
            if block.ommers.isEmpty then
              .ok ⟨BlockState.new preState consts,
                checkBlockRlpSize_fitsFinalIndex params block admitted limitFits⟩
            else .error .ommersNotEmpty) := by
  unfold prepareBlockEntry
  split
  · rename_i found
    rw [admitted] at found
    contradiction
  · rfl

end

/-- Every reply from block admission retains `start` if the query on the encoded
parent header retains `start`. -/
private theorem prepareBlockEntry_keeps_state {σ : Type} [KeccakQuery (_root_.StateM σ)]
    (consts : HashConsts) (preState : PreState (_root_.StateM σ))
    (costs : GasCosts) (params : BlockParams) (parent : ParentHeader) (block : Block)
    (blobDivisors : ExcessBlobGasDivisors costs parent)
    (feeDivisors : HeaderBaseFeeDivisors costs params parent block.header)
    (limitFits : params.maxRlpBlockSize + 1 < 2 ^ 32) (start : σ)
    (queryKeepsState :
      ((KeccakQuery.keccak (m := _root_.StateM σ) (Rlp.encodeOf parent)).run start).2 = start) :
    ((prepareBlockEntry consts preState costs params parent block blobDivisors feeDivisors
      limitFits).run start).2 = start := by
  let validate := validateHeader (m := _root_.StateM σ) consts costs params parent block.header
    blobDivisors feeDivisors
  have headerKeepsState : (validate.run start).2 = start := by
    dsimp only [validate]
    unfold validateHeader
    split
    · rfl
    · exact queryKeepsState
  unfold prepareBlockEntry
  split
  · rfl
  · have runBind {α β : Type} (head : _root_.StateM σ α) (next : α → _root_.StateM σ β) :
        (head >>= next).run start =
          let (value, reached) := head.run start
          (next value).run reached := rfl
    change (((validate >>= _) : _root_.StateM σ _).run start).2 = start
    rw [runBind]
    rcases seen : validate.run start with ⟨problem | admitted, reached⟩
    · rw [seen] at headerKeepsState
      exact headerKeepsState
    · rw [seen] at headerKeepsState
      exact headerKeepsState

/-- The map from nibble keys to byte values that `collectCommitments` passes to
`mathRoot`. -/
private abbrev PositionMap := Std.ExtTreeMap Nibbles ByteArray

/-- The trie key of `position`: the nibbles of `Rlp.encode (Rlp.ofNat position)`. -/
private def positionKey (position : Nat) : Nibbles :=
  bytesToNibbleList (Rlp.encode (Rlp.ofNat position))

/-- Insert `wire` under the key of the current position, and advance the position by one. -/
private def positionStep (state : Nat × PositionMap) (wire : ByteArray) : Nat × PositionMap :=
  (state.1 + 1, state.2.insert (positionKey state.1) wire)

/-- Insert each value of `values` under the key of its index, from the empty map. -/
private def arrayPositionMap (values : Array ByteArray) : PositionMap :=
  (values.foldl positionStep (0, ∅)).2

/-- The list form of `arrayPositionMap`. Insert each value of `values` under the key of its
index, from the empty map. -/
private def listPositionMap (values : List ByteArray) : PositionMap :=
  values.zipIdx.foldl (fun trie (wire, position) ↦ trie.insert (positionKey position) wire) ∅

/-- The fold of `positionStep` from `(position, trie)` gives the same map as the fold over
`values.zipIdx position` from `trie` that inserts each value under the key of its index
counted from `position`. -/
private theorem positionFold_eq (values : List ByteArray) (position : Nat) (trie : PositionMap) :
    (values.foldl positionStep (position, trie)).2 =
      (values.zipIdx position).foldl
        (fun map (wire, slot) ↦ map.insert (positionKey slot) wire) trie := by
  induction values generalizing position trie with
  | nil => rfl
  | cons wire rest ih =>
    simp only [List.foldl_cons, List.zipIdx_cons, positionStep]
    exact ih _ _

/-- `arrayPositionMap values` is `listPositionMap values.toList`. -/
private theorem arrayPositionMap_eq (values : Array ByteArray) :
    arrayPositionMap values = listPositionMap values.toList := by
  unfold arrayPositionMap listPositionMap
  rw [← Array.foldl_toList]
  exact positionFold_eq _ _ _

/-- The computed block commitments that `checkCommitments` compares with the header. -/
private structure Commitments where
  stateRoot : Hash32
  transactionsRoot : Hash32
  receiptRoot : Hash32
  bloom : Bloom
  withdrawalsRoot : Hash32
  requestsHash : Hash32
  blockAccessListHash : Hash32

/-- Compute, in this order, the transactions root and the receipt root with `mathRoot`, the
logs bloom, the withdrawals root with `mathRoot`, the requests hash and the BAL hash. Each
root uses `consts.emptyTrieRoot` and the `arrayPositionMap` of its values in `out`. Return
these values with the supplied `stateRoot`. EELS
`src/ethereum/forks/amsterdam/fork.py:326–333` at the pin. -/
private def collectCommitments {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (out : BlockOutput) (stateRoot : Hash32) : m Commitments := do
  let transactionsRoot ← mathRoot consts.emptyTrieRoot (arrayPositionMap out.transactionValues)
  let receiptRoot ← mathRoot consts.emptyTrieRoot (arrayPositionMap out.receiptValues)
  let bloom ← logsBloom out.blockLogs.toList.toArray
  let withdrawalsRoot ← mathRoot consts.emptyTrieRoot (arrayPositionMap out.withdrawalValues)
  let requestsHash := computeRequestsHash out.requests.toList
  let blockAccessListHash ← hashBlockAccessList out.blockAccessList
  return ⟨stateRoot, transactionsRoot, receiptRoot, bloom, withdrawalsRoot, requestsHash,
    blockAccessListHash⟩

/-- Compare the block output and the computed commitments with the header in EELS order:
gas used, transactions root, state root, receipt root, bloom, withdrawals root, blob gas
used, requests hash and BAL hash. The first mismatch returns its error, and otherwise the
check accepts. The gas used is the maximum of `out.blockGasUsed` and
`out.blockStateGasUsed`. EELS `src/ethereum/forks/amsterdam/fork.py:335–356` at the pin. -/
private def checkCommitments (header : Header) (out : BlockOutput) (c : Commitments) :
    Except BlockError Unit :=
  if max out.blockGasUsed out.blockStateGasUsed ≠ header.gasUsed then .error .gasUsedMismatch
  else if c.transactionsRoot ≠ header.transactionsRoot then .error .transactionsRootMismatch
  else if c.stateRoot ≠ header.stateRoot then .error .stateRootMismatch
  else if c.receiptRoot ≠ header.receiptRoot then .error .receiptRootMismatch
  else if c.bloom ≠ header.bloom then .error .bloomMismatch
  else if c.withdrawalsRoot ≠ header.withdrawalsRoot then .error .withdrawalsRootMismatch
  else if out.blobGasUsed ≠ header.blobGasUsed then .error .blobGasUsedMismatch
  else if c.requestsHash ≠ header.requestsHash then .error .requestsHashMismatch
  else if c.blockAccessListHash ≠ header.blockAccessListHash then
    .error .blockAccessListHashMismatch
  else .ok ()

/-- If the maximum of `out.blockGasUsed` and `out.blockStateGasUsed` differs from
`header.gasUsed`, then `checkCommitments` returns `gasUsedMismatch`. -/
private theorem gasMismatchFirst (header : Header) (out : BlockOutput) (c : Commitments)
    (mismatch : max out.blockGasUsed out.blockStateGasUsed ≠ header.gasUsed) :
    checkCommitments header out c = .error .gasUsedMismatch := by
  rw [checkCommitments, ite_eq_left mismatch]

/-- A guard that returns `error` when `p` holds accepts exactly when `p` fails and `next`
accepts. -/
private theorem guardAccepts (p : Prop) [Decidable p] (error : BlockError)
    (next : Except BlockError Unit) :
    (if p then .error error else next) = .ok () ↔ ¬ p ∧ next = .ok () := by
  by_cases cond : p <;> simp [cond]

/-- `checkCommitments` accepts exactly when all nine compared values equal their header
fields. -/
private theorem checkedFields (header : Header) (out : BlockOutput) (c : Commitments) :
    checkCommitments header out c = .ok () ↔
      max out.blockGasUsed out.blockStateGasUsed = header.gasUsed ∧
      c.transactionsRoot = header.transactionsRoot ∧ c.stateRoot = header.stateRoot ∧
      c.receiptRoot = header.receiptRoot ∧ c.bloom = header.bloom ∧
      c.withdrawalsRoot = header.withdrawalsRoot ∧
      out.blobGasUsed = header.blobGasUsed ∧ c.requestsHash = header.requestsHash ∧
      c.blockAccessListHash = header.blockAccessListHash := by
  simp only [checkCommitments, guardAccepts, Decidable.not_not, and_true]

/-- Extract the block diff from the reached accumulator and pass it to the root action.
A witness error becomes `BlockError.witness`. Otherwise compute and check the commitments
against the header. EELS
`src/ethereum/forks/amsterdam/fork.py:324–358` at the pin. -/
private def checkBlockExecutionResultWithRoot {m : Type → Type} [Monad m] [KeccakQuery m]
    (header : Header) (acc : BlockAcc m) (stateRoot : BlockDiff → m (Except WitnessError Hash32)) :
    m (Except BlockError BlockDiff) := do
  let state := acc.2.1
  let diff := extractBlockDiff state
  match ← stateRoot diff with
  | .error error => return .error (.witness error)
  | .ok root =>
    let commitments ← collectCommitments state.consts acc.1 root
    return (checkCommitments header acc.1 commitments).map fun _ ↦ diff

/-- Finish execution with the root action installed on the reached block state. -/
private def checkBlockExecutionResult {m : Type → Type} [Monad m] [KeccakQuery m]
    (header : Header) (acc : BlockAcc m) : m (Except BlockError BlockDiff) :=
  checkBlockExecutionResultWithRoot header acc acc.2.1.preState.stateRoot

/-- The definition of `checkBlockExecutionResult` as an equation, which holds by `rfl`. -/
private theorem checkBlockExecutionResult_run {m : Type → Type} [Monad m] [KeccakQuery m]
    (header : Header) (acc : BlockAcc m) :
    checkBlockExecutionResult header acc = (do
      let state := acc.2.1
      let diff := extractBlockDiff state
      match ← state.preState.stateRoot diff with
      | .error error => return .error (.witness error)
      | .ok root =>
        let commitments ← collectCommitments state.consts acc.1 root
        return (checkCommitments header acc.1 commitments).map fun _ ↦ diff) := rfl

/-- In a lawful monad, if the state root action on the extracted diff is `pure (.error error)`,
then `checkBlockExecutionResult header acc` is `pure (.error (.witness error))`. -/
private theorem checkBlockExecutionResult_rootError {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (header : Header) (acc : BlockAcc m) (error : WitnessError)
    (failure : acc.2.1.preState.stateRoot (extractBlockDiff acc.2.1) = pure (.error error)) :
    checkBlockExecutionResult header acc = pure (.error (.witness error)) := by
  simp only [checkBlockExecutionResult_run, failure, pure_bind]

/-- If the maximum of `acc.1.blockGasUsed` and `acc.1.blockStateGasUsed` differs from
`header.gasUsed`, then `checkBlockExecutionResult` still runs the state root action on the
extracted diff, and a witness error becomes `BlockError.witness`. If that action returns a
root, `collectCommitments` still runs on that root, and then the result is
`gasUsedMismatch`. -/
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
  simp only [checkBlockExecutionResult_run, gasMismatchFirst header acc.1 _ mismatch, Except.map]

open STFSpec.Vm.Core (BlockEnvironment)

/-- Running a `StateM` bind runs the head and then the tail at the reached state. -/
private theorem runBlockStateBind {σ α β : Type} (head : _root_.StateM σ α)
    (tail : α → _root_.StateM σ β) (start : σ) : (head >>= tail).run start =
      let (reply, reached) := head.run start
      (tail reply).run reached := rfl

/-- Factor the final checked action at the exact reached diff and state. -/
private theorem checkBlockExecutionResultWithRoot_at {σ : Type} [KeccakQuery (_root_.StateM σ)]
    (header : Header) (acc : BlockAcc (_root_.StateM σ))
    (stateRoot : BlockDiff → _root_.StateM σ (Except WitnessError Hash32)) (start : σ) :
    (checkBlockExecutionResultWithRoot header acc stateRoot).run start =
      let diff := extractBlockDiff acc.2.1
      match (stateRoot diff).run start with
      | (.error problem, reached) => (.error (.witness problem), reached)
      | (.ok root, reached) =>
        let (values, finish) :=
          (collectCommitments (m := _root_.StateM σ) acc.2.1.consts acc.1 root).run reached
        ((checkCommitments header acc.1 values).map fun _ ↦ diff, finish) := by
  unfold checkBlockExecutionResultWithRoot
  rw [runBlockStateBind]
  dsimp only
  generalize (stateRoot (extractBlockDiff acc.2.1)).run start = reply
  rcases reply with ⟨error | root, reached⟩
  · rfl
  · dsimp only
    rw [runBlockStateBind]
    rfl

/-- The block environment at block entry, without the block state and the BAL builder. It takes
the chain ID and the ordered prior block hashes from `ctx` and the other nine fields from
`header`. This is EELS `src/ethereum/forks/amsterdam/fork.py:303–317` at the pin, which builds
`vm.BlockEnvironment`. -/
private def blockEnvironmentAtEntry (ctx : ChainContext) (header : Header) : BlockEnvironment :=
  { chainId := ctx.chainId
    blockGasLimit := header.gasLimit
    blockHashes := ctx.blockHashes
    coinbase := header.coinbase
    number := header.number
    baseFeePerGas := header.baseFeePerGas
    time := header.timestamp
    prevRandao := header.prevRandao
    excessBlobGas := header.excessBlobGas
    parentBeaconBlockRoot := header.parentBeaconBlockRoot
    slotNumber := header.slotNumber }

/-- `blockEnvironmentAtEntry` lists its eleven fields in `BlockEnvironment` order. -/
private theorem blockEnvironmentAtEntry_eq (ctx : ChainContext) (header : Header) :
    blockEnvironmentAtEntry ctx header =
      ⟨ctx.chainId, header.gasLimit, ctx.blockHashes, header.coinbase, header.number,
        header.baseFeePerGas, header.timestamp, header.prevRandao, header.excessBlobGas,
        header.parentBeaconBlockRoot, header.slotNumber⟩ := rfl

/-- The body accumulator at block entry: an empty `BlockOutput`, the supplied block state and an
empty BAL builder. The output fields follow the `BlockOutput` defaults in EELS
`src/ethereum/forks/amsterdam/vm/__init__.py:98–114` at the pin. Lean stores encoded trie
values in arrays, so the three empty unsecured tries start as empty arrays and the empty
`receipt_keys` tuple has no separate field. -/
private def initialBodyAccumulator {m : Type → Type} (state : BlockState m) : BlockAcc m :=
  (⟨0, 0, 0, #[], #[], #[], .empty, U64.zero, #[], #[]⟩, state, BalBuilder.empty)

/-- The result of preparing the block body: the block environment, the body accumulator and the
final BAL index bound carried from block entry. -/
private structure PreparedBlockBody (m : Type → Type) (block : Block) where
  /-- The block environment at block entry. -/
  environment : BlockEnvironment
  /-- The body accumulator over the block state, empty at block entry. -/
  accumulator : BlockAcc m
  /-- The final BAL index `block.transactions.size + 1` fits in 32 bits. -/
  finalBalIndexFits : block.transactions.size + 1 < 2 ^ 32

/-- Prepare the block body from a successful block entry. The environment comes from `ctx` and
`block.header`. The accumulator holds the entry state, and the final BAL index bound is the
entry's bound. -/
private def prepareBlockBody {m : Type → Type} (ctx : ChainContext) (block : Block)
    (entry : PreparedBlockEntry m block) : PreparedBlockBody m block :=
  let environment := blockEnvironmentAtEntry ctx block.header
  ⟨environment, initialBodyAccumulator entry.state, entry.finalBalIndexFits⟩

/-- `prepareBlockBody` keeps the entry state and the final BAL index bound, and starts from
the entry environment and an empty output and builder. -/
private theorem prepareBlockBody_eq {m : Type → Type} (ctx : ChainContext) (block : Block)
    (entry : PreparedBlockEntry m block) :
    prepareBlockBody ctx block entry =
      ⟨blockEnvironmentAtEntry ctx block.header,
        (⟨0, 0, 0, #[], #[], #[], .empty, U64.zero, #[], #[]⟩, entry.state, BalBuilder.empty),
        entry.finalBalIndexFits⟩ := rfl

open STFSpec.Vm.Runner (CheckedResult)

/-- Execute a block through a supplied body, following EELS `execute_block`
(`fork.py:292–358`). The block entry runs first with the admission premises `blob`, `fees`
and `size`, and an entry rejection returns as a typed block error without calling `body`.
On entry success, `body` receives the admitted entry. Its internal error stays outer and its
typed block error stays inner. Only a reached body accumulator is checked, once, against
`block.header`. The check reads the provider and constants of the reached state, so the
source correspondence needs a body that retains the entry's provider and constants. -/
private def executeBlockThroughWith {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : BlockConfig m) (consts : HashConsts) (block : Block) (preState : PreState m)
    (ctx : ChainContext) (blob : ExcessBlobGasDivisors cfg.gas ctx.parentHeader)
    (fees : HeaderBaseFeeDivisors cfg.gas cfg.block ctx.parentHeader block.header)
    (size : cfg.block.maxRlpBlockSize + 1 < 2 ^ 32)
    (body : PreparedBlockEntry m block → BlockM m (BlockAcc m)) :
    m (CheckedResult BlockError BlockDiff) := do
  match ← prepareBlockEntry consts preState cfg.gas cfg.block ctx.parentHeader block blob fees
      size with
  | .error problem => pure (.ok (.error problem))
  | .ok entry =>
    match ← (body entry).run.run with
    | .error problem => pure (.error problem)
    | .ok (.error problem) => pure (.ok (.error problem))
    | .ok (.ok reached) => do
      let checked ← checkBlockExecutionResult block.header reached
      pure (.ok checked)

/-- Give the complete checked reply and reached state after admission, the body and
the final check. Admission and body failures return their reached states directly. -/
private theorem executeBlockThroughWith_at {σ : Type} [KeccakQuery (_root_.StateM σ)]
    (cfg : BlockConfig (_root_.StateM σ)) (consts : HashConsts) (block : Block)
    (preState : PreState (_root_.StateM σ)) (ctx : ChainContext)
    (blob : ExcessBlobGasDivisors cfg.gas ctx.parentHeader)
    (fees : HeaderBaseFeeDivisors cfg.gas cfg.block ctx.parentHeader block.header)
    (size : cfg.block.maxRlpBlockSize + 1 < 2 ^ 32)
    (body : PreparedBlockEntry (_root_.StateM σ) block →
      BlockM (_root_.StateM σ) (BlockAcc (_root_.StateM σ))) (start : σ) :
    (executeBlockThroughWith cfg consts block preState ctx blob fees size body).run start =
      match (prepareBlockEntry consts preState cfg.gas cfg.block ctx.parentHeader block blob fees
          size).run start with
      | (.error problem, afterEntry) => (.ok (.error problem), afterEntry)
      | (.ok entry, afterEntry) =>
        match ((body entry).run.run).run afterEntry with
        | (.error problem, afterBody) => (.error problem, afterBody)
        | (.ok (.error problem), afterBody) => (.ok (.error problem), afterBody)
        | (.ok (.ok acc), afterBody) =>
          let (reply, finish) := (checkBlockExecutionResult block.header acc).run afterBody
          (.ok reply, finish) := by
  rw [executeBlockThroughWith.eq_def, runBlockStateBind]
  generalize (prepareBlockEntry consts preState cfg.gas cfg.block ctx.parentHeader block blob fees
    size).run start = admission
  rcases admission with ⟨error | entry, afterEntry⟩
  · rfl
  · dsimp only
    rw [runBlockStateBind]
    generalize ((body entry).run.run).run afterEntry = executed
    rcases executed with ⟨error | (rejected | acc), afterBody⟩
    · rfl
    · rfl
    · dsimp only
      rw [runBlockStateBind]
      rfl

/-- Execute a block through `executeBlockThroughWith`, passing the body the prepared body
of the admitted entry (`fork.py:292–358`). -/
private def executeBlockThrough {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : BlockConfig m) (consts : HashConsts) (block : Block) (preState : PreState m)
    (ctx : ChainContext) (blob : ExcessBlobGasDivisors cfg.gas ctx.parentHeader)
    (fees : HeaderBaseFeeDivisors cfg.gas cfg.block ctx.parentHeader block.header)
    (size : cfg.block.maxRlpBlockSize + 1 < 2 ^ 32)
    (body : PreparedBlockBody m block → BlockM m (BlockAcc m)) :
    m (CheckedResult BlockError BlockDiff) :=
  executeBlockThroughWith cfg consts block preState ctx blob fees size fun entry ↦
    body (prepareBlockBody ctx block entry)

/-- A prepared block body with the facts that hold before the first transaction. The
still-empty receipt values satisfy `ProducedReceiptValues`, cumulative gas is zero and the
environment's block gas limit is the header's. -/
private structure ReceiptBodyEntry (m : Type → Type) (block : Block) where
  /-- The prepared body. -/
  prepared : PreparedBlockBody m block
  /-- The prepared receipt values satisfy `ProducedReceiptValues`. -/
  receipts : ProducedReceiptValues prepared.accumulator.1.receiptValues
  /-- Cumulative gas starts at zero. -/
  cumulativeGasZero : prepared.accumulator.1.cumulativeGasUsed = 0
  /-- The environment's block gas limit is the header's. -/
  gasLimit_eq : prepared.environment.blockGasLimit = block.header.gasLimit

/-- Prepare the body of an admitted entry together with its initial receipt and gas facts. -/
private def prepareReceiptBody {m : Type → Type} (ctx : ChainContext) (block : Block)
    (entry : PreparedBlockEntry m block) : ReceiptBodyEntry m block :=
  ⟨prepareBlockBody ctx block entry, ⟨[], rfl, by simp⟩, rfl, rfl⟩

/-- Execute a block as `executeBlockThrough` does, passing the body the prepared body with
its initial receipt and gas facts. -/
private def executeBlockThroughReceiptEntry {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : BlockConfig m) (consts : HashConsts) (block : Block) (preState : PreState m)
    (ctx : ChainContext) (blob : ExcessBlobGasDivisors cfg.gas ctx.parentHeader)
    (fees : HeaderBaseFeeDivisors cfg.gas cfg.block ctx.parentHeader block.header)
    (size : cfg.block.maxRlpBlockSize + 1 < 2 ^ 32)
    (body : ReceiptBodyEntry m block → BlockM m (BlockAcc m)) :
    m (CheckedResult BlockError BlockDiff) :=
  executeBlockThroughWith cfg consts block preState ctx blob fees size fun entry ↦
    body (prepareReceiptBody ctx block entry)

/-- A body that ignores the initial facts gives the action of `executeBlockThrough`. -/
private theorem executeBlockThroughReceiptEntry_erases {m : Type → Type}
    [Monad m] [KeccakQuery m]
    (cfg : BlockConfig m) (consts : HashConsts) (block : Block) (preState : PreState m)
    (ctx : ChainContext) (blob : ExcessBlobGasDivisors cfg.gas ctx.parentHeader)
    (fees : HeaderBaseFeeDivisors cfg.gas cfg.block ctx.parentHeader block.header)
    (size : cfg.block.maxRlpBlockSize + 1 < 2 ^ 32)
    (body : PreparedBlockBody m block → BlockM m (BlockAcc m)) :
    executeBlockThroughReceiptEntry cfg consts block preState ctx blob fees size
      (fun entry ↦ body entry.prepared) =
    executeBlockThrough cfg consts block preState ctx blob fees size body := rfl

/-- If the block entry action is `pure (.error problem)`, `executeBlockThrough` returns
`problem` as a typed block error and does not run `body`. -/
private theorem executeBlockThrough_entryRejected {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (cfg : BlockConfig m) (consts : HashConsts) (block : Block)
    (preState : PreState m) (ctx : ChainContext)
    (blob : ExcessBlobGasDivisors cfg.gas ctx.parentHeader)
    (fees : HeaderBaseFeeDivisors cfg.gas cfg.block ctx.parentHeader block.header)
    (size : cfg.block.maxRlpBlockSize + 1 < 2 ^ 32)
    (body : PreparedBlockBody m block → BlockM m (BlockAcc m)) (problem : BlockError)
    (rejected :
      prepareBlockEntry consts preState cfg.gas cfg.block ctx.parentHeader block blob fees size =
        pure (.error problem)) :
    executeBlockThrough cfg consts block preState ctx blob fees size body =
      pure (.ok (.error problem)) := by
  simp only [executeBlockThrough, executeBlockThroughWith, rejected, pure_bind]

/-- If the block entry action is `pure (.ok entry)`, `executeBlockThrough` runs `body` on the
prepared body of `entry` and checks only a reached accumulator. -/
private theorem executeBlockThrough_entryAccepted {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (cfg : BlockConfig m) (consts : HashConsts) (block : Block)
    (preState : PreState m) (ctx : ChainContext)
    (blob : ExcessBlobGasDivisors cfg.gas ctx.parentHeader)
    (fees : HeaderBaseFeeDivisors cfg.gas cfg.block ctx.parentHeader block.header)
    (size : cfg.block.maxRlpBlockSize + 1 < 2 ^ 32)
    (body : PreparedBlockBody m block → BlockM m (BlockAcc m))
    (entry : PreparedBlockEntry m block)
    (accepted :
      prepareBlockEntry consts preState cfg.gas cfg.block ctx.parentHeader block blob fees size =
        pure (.ok entry)) :
    executeBlockThrough cfg consts block preState ctx blob fees size body = (do
      match ← (body (prepareBlockBody ctx block entry)).run.run with
      | .error problem => pure (.error problem)
      | .ok (.error problem) => pure (.ok (.error problem))
      | .ok (.ok reached) => do
        let checked ← checkBlockExecutionResult block.header reached
        pure (.ok checked)) := by
  simp only [executeBlockThrough, executeBlockThroughWith, accepted, pure_bind]

/-- If the block entry action is `pure (.ok entry)` and the body run is
`pure (.ok (.ok reached))`, `executeBlockThrough` checks `reached` against `block.header`
once and returns the checked result. -/
private theorem executeBlockThrough_bodyAccepted {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (cfg : BlockConfig m) (consts : HashConsts) (block : Block)
    (preState : PreState m) (ctx : ChainContext)
    (blob : ExcessBlobGasDivisors cfg.gas ctx.parentHeader)
    (fees : HeaderBaseFeeDivisors cfg.gas cfg.block ctx.parentHeader block.header)
    (size : cfg.block.maxRlpBlockSize + 1 < 2 ^ 32)
    (body : PreparedBlockBody m block → BlockM m (BlockAcc m))
    (entry : PreparedBlockEntry m block) (reached : BlockAcc m)
    (accepted :
      prepareBlockEntry consts preState cfg.gas cfg.block ctx.parentHeader block blob fees size =
        pure (.ok entry))
    (executed : (body (prepareBlockBody ctx block entry)).run.run = pure (.ok (.ok reached))) :
    executeBlockThrough cfg consts block preState ctx blob fees size body = (do
      let checked ← checkBlockExecutionResult block.header reached
      pure (.ok checked)) := by
  simp only [executeBlockThrough, executeBlockThroughWith, accepted, pure_bind, executed]

end STFSpec.Block
