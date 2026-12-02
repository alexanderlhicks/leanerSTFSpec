/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockError
import STFSpec.Block.Transaction
import STFSpec.Codec.RlpAddress
import STFSpec.Codec.RlpFixedBytes
import STFSpec.Codec.RlpHash32
import STFSpec.Codec.RlpList
import STFSpec.Codec.RlpNarrowUnsigned
import STFSpec.Codec.RlpU256
import STFSpec.Commit.Trie
import STFSpec.Hash.KeccakQuery

/-!
# Transaction envelope codecs and hashes

Library `EthBlock`. Legacy transactions retain their typed record.
Each typed envelope contains its tag and the RLP of its complete source record.
Decoding selects the record schema from the tag and preserves Codec errors.
Signing and full hashes query Keccak on their complete preimages.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.1, 3–5 and 7 (R-TX-ENC, R-TX-DEC, R-HASH).
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Codec STFSpec.Hash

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

private def legacyFields (tx : LegacyTransaction) (tail : List RlpItem) : List RlpItem :=
  RlpEncode.toRlp tx.nonce ::
  RlpEncode.toRlp tx.gasPrice ::
  RlpEncode.toRlp tx.gas ::
  recipientItem tx.to ::
  RlpEncode.toRlp tx.value ::
  .bytes tx.data.toByteArray :: tail

private def signatureFields (parity r s : U256) : List RlpItem :=
  [RlpEncode.toRlp parity, RlpEncode.toRlp r, RlpEncode.toRlp s]

private def accessListFields (tx : AccessListTransaction) (tail : List RlpItem) : List RlpItem :=
  RlpEncode.toRlp tx.chainId ::
  RlpEncode.toRlp tx.nonce ::
  RlpEncode.toRlp tx.gasPrice ::
  RlpEncode.toRlp tx.gas ::
  recipientItem tx.to ::
  RlpEncode.toRlp tx.value ::
  .bytes tx.data.toByteArray ::
  accessListItem tx.accessList :: tail

private def accessListTransactionItem (tx : AccessListTransaction) : RlpItem :=
  .list (accessListFields tx (signatureFields tx.yParity tx.r tx.s))

private def feeMarketFields (tx : FeeMarketTransaction) (tail : List RlpItem) : List RlpItem :=
  RlpEncode.toRlp tx.chainId ::
  RlpEncode.toRlp tx.nonce ::
  RlpEncode.toRlp tx.maxPriorityFeePerGas ::
  RlpEncode.toRlp tx.maxFeePerGas ::
  RlpEncode.toRlp tx.gas ::
  recipientItem tx.to ::
  RlpEncode.toRlp tx.value ::
  .bytes tx.data.toByteArray ::
  accessListItem tx.accessList :: tail

private def feeMarketTransactionItem (tx : FeeMarketTransaction) : RlpItem :=
  .list (feeMarketFields tx (signatureFields tx.yParity tx.r tx.s))

private def blobFields (tx : BlobTransaction) (tail : List RlpItem) : List RlpItem :=
  RlpEncode.toRlp tx.chainId ::
  RlpEncode.toRlp tx.nonce ::
  RlpEncode.toRlp tx.maxPriorityFeePerGas ::
  RlpEncode.toRlp tx.maxFeePerGas ::
  RlpEncode.toRlp tx.gas ::
  RlpEncode.toRlp tx.to ::
  RlpEncode.toRlp tx.value ::
  .bytes tx.data.toByteArray ::
  accessListItem tx.accessList ::
  RlpEncode.toRlp tx.maxFeePerBlobGas ::
  RlpEncode.toRlp tx.blobVersionedHashes.toList :: tail

private def blobTransactionItem (tx : BlobTransaction) : RlpItem :=
  .list (blobFields tx (signatureFields tx.yParity tx.r tx.s))

private def setCodeFields (tx : SetCodeTransaction) (tail : List RlpItem) : List RlpItem :=
  RlpEncode.toRlp tx.chainId ::
  RlpEncode.toRlp tx.nonce ::
  RlpEncode.toRlp tx.maxPriorityFeePerGas ::
  RlpEncode.toRlp tx.maxFeePerGas ::
  RlpEncode.toRlp tx.gas ::
  RlpEncode.toRlp tx.to ::
  RlpEncode.toRlp tx.value ::
  .bytes tx.data.toByteArray ::
  accessListItem tx.accessList ::
  .list (tx.authorizations.toList.map authorizationItem) :: tail

private def setCodeTransactionItem (tx : SetCodeTransaction) : RlpItem :=
  .list (setCodeFields tx (signatureFields tx.yParity tx.r tx.s))

private def taggedWire (tag : UInt8) (item : RlpItem) : ByteArray :=
  ByteArray.mk #[tag] ++ Rlp.encode item

private def typedEnvelope (tag : UInt8) (item : RlpItem) : BlockTx :=
  .typed (taggedWire tag item)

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

/-- Query the six-field legacy signing preimage.
EELS `src/ethereum/forks/amsterdam/transactions.py:942–963`. -/
def signingHashPre155 {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : LegacyTransaction) : m Hash32 :=
  KeccakQuery.keccak (Rlp.encode (.list (legacyFields tx [])))

/-- Query the legacy signing preimage with the supplied chain ID and two zero fields.
EELS `src/ethereum/forks/amsterdam/transactions.py:966–989`. -/
def signingHash155 {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : LegacyTransaction) (chainId : U64) : m Hash32 :=
  let suffix := [RlpEncode.toRlp chainId, RlpEncode.toRlp (0 : Nat), RlpEncode.toRlp (0 : Nat)]
  KeccakQuery.keccak (Rlp.encode (.list (legacyFields tx suffix)))

/-- Query the tag-1 access-list signing preimage.
EELS `src/ethereum/forks/amsterdam/transactions.py:992–1015`. -/
def signingHash2930 {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : AccessListTransaction) : m Hash32 :=
  KeccakQuery.keccak (taggedWire 1 (.list (accessListFields tx [])))

/-- Query the tag-2 fee-market signing preimage.
EELS `src/ethereum/forks/amsterdam/transactions.py:1018–1042`. -/
def signingHash1559 {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : FeeMarketTransaction) : m Hash32 :=
  KeccakQuery.keccak (taggedWire 2 (.list (feeMarketFields tx [])))

/-- Query the tag-3 signing preimage with the complete blob fields.
EELS `src/ethereum/forks/amsterdam/transactions.py:1045–1071`. -/
def signingHash4844 {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : BlobTransaction) : m Hash32 :=
  KeccakQuery.keccak (taggedWire 3 (.list (blobFields tx [])))

/-- Query the tag-4 signing preimage with the complete embedded authorizations.
EELS `src/ethereum/forks/amsterdam/transactions.py:1074–1099`. -/
def signingHash7702 {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : SetCodeTransaction) : m Hash32 :=
  KeccakQuery.keccak (taggedWire 4 (.list (setCodeFields tx [])))

private def transactionWire : BlockTx → ByteArray
  | .legacy tx => Rlp.encode (.list (legacyFields tx (signatureFields tx.v tx.r tx.s)))
  | .typed wire => wire

/-- Interpret the optional transaction envelope for trie preparation.
EELS `src/ethereum/forks/amsterdam/transactions.py:535–554` and
`src/ethereum/merkle_patricia_trie.py:252–269,429–439`. -/
@[instance_reducible] def BlockTx.trieValue : Commit.TrieValue (Option BlockTx) where
  encode
    | none => ByteArray.empty
    | some tx => transactionWire tx
  Valid
    | none => False
    | some (.legacy _) => True
    | some (.typed bytes) => bytes ≠ ByteArray.empty
  encode_ne_empty
    | none, valid => False.elim valid
    | some (.legacy _), _ => by
      intro empty
      have size := congrArg ByteArray.size empty
      change (Rlp.encode (.list _)).size = 0 at size
      rw [Rlp.size_encode_list] at size
      split at size <;> omega
    | some (.typed _), valid => valid

/-- Encode a legacy transaction once and retain the complete supplied typed bytes. -/
theorem BlockTx.trieValue_encode (value : Option BlockTx) :
    BlockTx.trieValue.encode value =
      (match value with
       | none => ByteArray.empty
       | some (.legacy tx) => Rlp.encode (.list [
           RlpEncode.toRlp tx.nonce, RlpEncode.toRlp tx.gasPrice, RlpEncode.toRlp tx.gas,
           (match tx.to with | none => .bytes ByteArray.empty | some address => RlpEncode.toRlp address),
           RlpEncode.toRlp tx.value, .bytes tx.data.toByteArray,
           RlpEncode.toRlp tx.v, RlpEncode.toRlp tx.r, RlpEncode.toRlp tx.s])
       | some (.typed bytes) => bytes) := by
  cases value with
  | none => rfl
  | some value => cases value <;> rfl

/-- Preparation requires a present legacy record or nonempty typed bytes. -/
theorem BlockTx.trieValue_valid (value : Option BlockTx) :
    BlockTx.trieValue.Valid value ↔
      (match value with
       | none => False
       | some (.legacy _) => True
       | some (.typed bytes) => bytes ≠ ByteArray.empty) := Iff.rfl

/-- Query the signed legacy RLP or the complete supplied typed bytes.
EELS `src/ethereum/forks/amsterdam/transactions.py:1102–1115`. -/
def getTransactionHash {m : Type → Type} [Monad m] [KeccakQuery m] :
    BlockTx → m Hash32 :=
  fun tx => KeccakQuery.keccak (transactionWire tx)

private local instance : RlpDecode Bytes where
  ofRlp item := Bytes.ofByteArray <$> Rlp.toBytes item

private local instance : RlpDecode (Option Address) where
  ofRlp := Rlp.union2 (fun item => (fun _ => none) <$> Rlp.toFixed 0 item)
    (fun item => some <$> RlpDecode.ofRlp (α := Address) item)

private local instance {α : Type} [RlpDecode α] : RlpDecode (Array α) where
  ofRlp item := List.toArray <$> RlpDecode.ofRlp (α := List α) item

private local instance : RlpDecode Access where
  ofRlp item := do
    let fields ← Rlp.toFields 2 item
    let account ← RlpDecode.ofRlp fields[0]
    let slots ← RlpDecode.ofRlp fields[1]
    pure ⟨account, slots⟩

private local instance : RlpDecode Authorization where
  ofRlp item := do
    let fields ← Rlp.toFields 6 item
    let chainId ← RlpDecode.ofRlp fields[0]
    let address ← RlpDecode.ofRlp fields[1]
    let nonce ← RlpDecode.ofRlp fields[2]
    let yParity ← RlpDecode.ofRlp fields[3]
    let r ← RlpDecode.ofRlp fields[4]
    let s ← RlpDecode.ofRlp fields[5]
    pure ⟨chainId, address, nonce, yParity, r, s⟩

private local instance : RlpDecode LegacyTransaction where
  ofRlp item := do
    let fields ← Rlp.toFields 9 item
    let nonce ← RlpDecode.ofRlp fields[0]
    let gasPrice ← RlpDecode.ofRlp fields[1]
    let gas ← RlpDecode.ofRlp fields[2]
    let to ← RlpDecode.ofRlp fields[3]
    let value ← RlpDecode.ofRlp fields[4]
    let data ← RlpDecode.ofRlp fields[5]
    let v ← RlpDecode.ofRlp fields[6]
    let r ← RlpDecode.ofRlp fields[7]
    let s ← RlpDecode.ofRlp fields[8]
    pure ⟨nonce, gasPrice, gas, to, value, data, v, r, s⟩

private local instance : RlpDecode AccessListTransaction where
  ofRlp item := do
    let fields ← Rlp.toFields 11 item
    let chainId ← RlpDecode.ofRlp fields[0]
    let nonce ← RlpDecode.ofRlp fields[1]
    let gasPrice ← RlpDecode.ofRlp fields[2]
    let gas ← RlpDecode.ofRlp fields[3]
    let to ← RlpDecode.ofRlp fields[4]
    let value ← RlpDecode.ofRlp fields[5]
    let data ← RlpDecode.ofRlp fields[6]
    let accessList ← RlpDecode.ofRlp fields[7]
    let yParity ← RlpDecode.ofRlp fields[8]
    let r ← RlpDecode.ofRlp fields[9]
    let s ← RlpDecode.ofRlp fields[10]
    pure ⟨chainId, nonce, gasPrice, gas, to, value, data, accessList, yParity, r, s⟩

private local instance : RlpDecode FeeMarketTransaction where
  ofRlp item := do
    let fields ← Rlp.toFields 12 item
    let chainId ← RlpDecode.ofRlp fields[0]
    let nonce ← RlpDecode.ofRlp fields[1]
    let maxPriorityFeePerGas ← RlpDecode.ofRlp fields[2]
    let maxFeePerGas ← RlpDecode.ofRlp fields[3]
    let gas ← RlpDecode.ofRlp fields[4]
    let to ← RlpDecode.ofRlp fields[5]
    let value ← RlpDecode.ofRlp fields[6]
    let data ← RlpDecode.ofRlp fields[7]
    let accessList ← RlpDecode.ofRlp fields[8]
    let yParity ← RlpDecode.ofRlp fields[9]
    let r ← RlpDecode.ofRlp fields[10]
    let s ← RlpDecode.ofRlp fields[11]
    pure ⟨chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value,
      data, accessList, yParity, r, s⟩

private local instance : RlpDecode BlobTransaction where
  ofRlp item := do
    let fields ← Rlp.toFields 14 item
    let chainId ← RlpDecode.ofRlp fields[0]
    let nonce ← RlpDecode.ofRlp fields[1]
    let maxPriorityFeePerGas ← RlpDecode.ofRlp fields[2]
    let maxFeePerGas ← RlpDecode.ofRlp fields[3]
    let gas ← RlpDecode.ofRlp fields[4]
    let to ← RlpDecode.ofRlp fields[5]
    let value ← RlpDecode.ofRlp fields[6]
    let data ← RlpDecode.ofRlp fields[7]
    let accessList ← RlpDecode.ofRlp fields[8]
    let maxFeePerBlobGas ← RlpDecode.ofRlp fields[9]
    let blobVersionedHashes ← RlpDecode.ofRlp fields[10]
    let yParity ← RlpDecode.ofRlp fields[11]
    let r ← RlpDecode.ofRlp fields[12]
    let s ← RlpDecode.ofRlp fields[13]
    pure ⟨chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value,
      data, accessList, maxFeePerBlobGas, blobVersionedHashes, yParity, r, s⟩

private local instance : RlpDecode SetCodeTransaction where
  ofRlp item := do
    let fields ← Rlp.toFields 13 item
    let chainId ← RlpDecode.ofRlp fields[0]
    let nonce ← RlpDecode.ofRlp fields[1]
    let maxPriorityFeePerGas ← RlpDecode.ofRlp fields[2]
    let maxFeePerGas ← RlpDecode.ofRlp fields[3]
    let gas ← RlpDecode.ofRlp fields[4]
    let to ← RlpDecode.ofRlp fields[5]
    let value ← RlpDecode.ofRlp fields[6]
    let data ← RlpDecode.ofRlp fields[7]
    let accessList ← RlpDecode.ofRlp fields[8]
    let authorizations ← RlpDecode.ofRlp fields[9]
    let yParity ← RlpDecode.ofRlp fields[10]
    let r ← RlpDecode.ofRlp fields[11]
    let s ← RlpDecode.ofRlp fields[12]
    pure ⟨chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value,
      data, accessList, authorizations, yParity, r, s⟩

private def decodeEnvelopeAs {α : Type} [RlpDecode α] (wrap : α → Transaction)
    (wire : ByteArray) : Except TxDecodeError Transaction :=
  match Rlp.decodeTo wire with
  | .error error => .error (.rlp error)
  | .ok tx => .ok (wrap tx)

/-- Preserve a structured legacy record or decode the selected wire format.
EELS `src/ethereum/forks/amsterdam/transactions.py:557–584`. -/
def decodeTransaction : BlockTx → Except TxDecodeError Transaction
  | .legacy tx => .ok (.legacy tx)
  | .typed wire =>
    match wire[0]? with
    | none => .error .empty
    | some tag =>
      match tag.toNat with
      | 1 => decodeEnvelopeAs Transaction.accessList (wire.extract 1 wire.size)
      | 2 => decodeEnvelopeAs Transaction.feeMarket (wire.extract 1 wire.size)
      | 3 => decodeEnvelopeAs Transaction.blob (wire.extract 1 wire.size)
      | 4 => decodeEnvelopeAs Transaction.setCode (wire.extract 1 wire.size)
      | 255 => .error .reservedFF
      | n => if 192 ≤ n then decodeEnvelopeAs Transaction.legacy wire else .error (.unsupported tag)

end STFSpec.Block
