/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Transaction
import STFSpec.Codec.RlpAddress
import STFSpec.Codec.RlpFixedBytes
import STFSpec.Codec.RlpHash32
import STFSpec.Codec.RlpList
import STFSpec.Codec.RlpNarrowUnsigned
import STFSpec.Codec.RlpU256

/-!
# Transaction envelope encoding

Library `EthBlock`. Legacy transactions retain their typed record.
Each typed envelope contains its tag and the RLP of its complete source record.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.1, 3–5 and 7 (R-TX-ENC).
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Codec

private def recipientItem : Option Address → RlpItem
  | none => .bytes ByteArray.empty
  | some address => RlpEncode.toRlp address

private def accessListItem (entries : Array Access) : RlpItem :=
  .list (entries.toList.map fun entry =>
    .list [RlpEncode.toRlp entry.account, RlpEncode.toRlp entry.slots.toList])

private def authorizationItem (auth : Authorization) : RlpItem :=
  .list [
    RlpEncode.toRlp auth.chainId,
    RlpEncode.toRlp auth.address,
    RlpEncode.toRlp auth.nonce,
    RlpEncode.toRlp auth.yParity,
    RlpEncode.toRlp auth.r,
    RlpEncode.toRlp auth.s]

private def accessListTransactionItem (tx : AccessListTransaction) : RlpItem :=
  .list [
    RlpEncode.toRlp tx.chainId,
    RlpEncode.toRlp tx.nonce,
    RlpEncode.toRlp tx.gasPrice,
    RlpEncode.toRlp tx.gas,
    recipientItem tx.to,
    RlpEncode.toRlp tx.value,
    .bytes tx.data.toByteArray,
    accessListItem tx.accessList,
    RlpEncode.toRlp tx.yParity,
    RlpEncode.toRlp tx.r,
    RlpEncode.toRlp tx.s]

private def feeMarketTransactionItem (tx : FeeMarketTransaction) : RlpItem :=
  .list [
    RlpEncode.toRlp tx.chainId,
    RlpEncode.toRlp tx.nonce,
    RlpEncode.toRlp tx.maxPriorityFeePerGas,
    RlpEncode.toRlp tx.maxFeePerGas,
    RlpEncode.toRlp tx.gas,
    recipientItem tx.to,
    RlpEncode.toRlp tx.value,
    .bytes tx.data.toByteArray,
    accessListItem tx.accessList,
    RlpEncode.toRlp tx.yParity,
    RlpEncode.toRlp tx.r,
    RlpEncode.toRlp tx.s]

private def blobTransactionItem (tx : BlobTransaction) : RlpItem :=
  .list [
    RlpEncode.toRlp tx.chainId,
    RlpEncode.toRlp tx.nonce,
    RlpEncode.toRlp tx.maxPriorityFeePerGas,
    RlpEncode.toRlp tx.maxFeePerGas,
    RlpEncode.toRlp tx.gas,
    RlpEncode.toRlp tx.to,
    RlpEncode.toRlp tx.value,
    .bytes tx.data.toByteArray,
    accessListItem tx.accessList,
    RlpEncode.toRlp tx.maxFeePerBlobGas,
    RlpEncode.toRlp tx.blobVersionedHashes.toList,
    RlpEncode.toRlp tx.yParity,
    RlpEncode.toRlp tx.r,
    RlpEncode.toRlp tx.s]

private def setCodeTransactionItem (tx : SetCodeTransaction) : RlpItem :=
  .list [
    RlpEncode.toRlp tx.chainId,
    RlpEncode.toRlp tx.nonce,
    RlpEncode.toRlp tx.maxPriorityFeePerGas,
    RlpEncode.toRlp tx.maxFeePerGas,
    RlpEncode.toRlp tx.gas,
    RlpEncode.toRlp tx.to,
    RlpEncode.toRlp tx.value,
    .bytes tx.data.toByteArray,
    accessListItem tx.accessList,
    .list (tx.authorizations.toList.map authorizationItem),
    RlpEncode.toRlp tx.yParity,
    RlpEncode.toRlp tx.r,
    RlpEncode.toRlp tx.s]

private def typedEnvelope (tag : UInt8) (item : RlpItem) : BlockTx :=
  .typed (ByteArray.mk #[tag] ++ Rlp.encode item)

/-- Preserve a legacy record or prefix the typed transaction's RLP with its tag.
EELS `src/ethereum/forks/amsterdam/transactions.py:535–554`. -/
def encodeTransaction : Transaction → BlockTx
  | .legacy tx => .legacy tx
  | .accessList tx => typedEnvelope 1 (accessListTransactionItem tx)
  | .feeMarket tx => typedEnvelope 2 (feeMarketTransactionItem tx)
  | .blob tx => typedEnvelope 3 (blobTransactionItem tx)
  | .setCode tx => typedEnvelope 4 (setCodeTransactionItem tx)

private theorem encodeTransaction_eq (transaction : Transaction) :
    encodeTransaction transaction =
      match transaction with
      | .legacy tx => .legacy tx
      | .accessList tx => .typed (ByteArray.mk #[1] ++ Rlp.encode (accessListTransactionItem tx))
      | .feeMarket tx => .typed (ByteArray.mk #[2] ++ Rlp.encode (feeMarketTransactionItem tx))
      | .blob tx => .typed (ByteArray.mk #[3] ++ Rlp.encode (blobTransactionItem tx))
      | .setCode tx => .typed (ByteArray.mk #[4] ++ Rlp.encode (setCodeTransactionItem tx)) := by
  cases transaction <;> rfl

end STFSpec.Block
