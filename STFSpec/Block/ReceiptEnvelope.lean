/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.ReceiptRlp
import STFSpec.Block.Transaction
import STFSpec.Codec.RlpAddress
import STFSpec.Codec.RlpFixedBytes
import STFSpec.Codec.RlpHash32
import STFSpec.Codec.RlpList
import STFSpec.Commit.Trie

/-!
# Receipt envelope codecs

Library `EthBlock`. The transaction variant selects the receipt envelope.
Decoding retains the legacy record or checks one complete typed RLP payload.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §2.1 and §§3–5, 7.
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Codec

/-- Keep a legacy receipt or prefix the receipt RLP with the typed transaction's byte.
Pinned EELS `src/ethereum/forks/amsterdam/blocks.py:394–414`. -/
def encodeReceipt (transaction : Transaction) (receipt : Receipt) : EncodedReceipt :=
  match transaction with
  | .legacy _ => .legacy receipt
  | .accessList _ => .typed (ByteArray.mk #[1] ++ Rlp.encodeOf receipt)
  | .feeMarket _ => .typed (ByteArray.mk #[2] ++ Rlp.encodeOf receipt)
  | .blob _ => .typed (ByteArray.mk #[3] ++ Rlp.encodeOf receipt)
  | .setCode _ => .typed (ByteArray.mk #[4] ++ Rlp.encodeOf receipt)

private def logOfModel : RlpItem → Except RlpError Vm.Core.Log
  | .list [address, topics, bytes] => do
    let address ← RlpDecode.ofRlp (α := Address) address
    let topics ← RlpDecode.ofRlp (α := List Hash32) topics
    let data ← Rlp.toBytes bytes
    pure ⟨address, topics.toArray, Bytes.ofByteArray data⟩
  | _ => .error (.shape "log")

private local instance : RlpDecode Vm.Core.Log where
  ofRlp := logOfModel

private def receiptOfModel : RlpItem → Except RlpError Receipt
  | .list [status, cumulativeGas, bloomItem, logsItem] => do
    let succeeded ← Rlp.toBool status
    let cumulativeGasUsed ← Rlp.toNat cumulativeGas
    let bloom ← Rlp.toFixed 256 bloomItem
    let logs ← RlpDecode.ofRlp (α := List Vm.Core.Log) logsItem
    pure ⟨succeeded, cumulativeGasUsed, bloom, logs.toArray⟩
  | _ => .error (.shape "receipt")

private def fromReceiptWire (wire : ByteArray) : Except RlpError Receipt :=
  (Rlp.decode wire).bind receiptOfModel

/-- Keep the legacy receipt or decode one complete RLP payload after a supported tag.
EELS `src/ethereum/forks/amsterdam/blocks.py:417–436`. -/
def decodeReceipt : EncodedReceipt → Option Receipt
  | .legacy receipt => some receipt
  | .typed wire =>
    match wire[0]? with
    | none => none
    | some tag =>
      if tag ∈ ([1, 2, 3, 4] : List UInt8) then
        (fromReceiptWire (wire.extract 1 wire.size)).toOption
      else none

private def logModel (log : Vm.Core.Log) : RlpItem :=
  .list [RlpEncode.toRlp log.address, RlpEncode.toRlp log.topics.toList,
    .bytes log.data.toByteArray]

private local instance : RlpEncode Vm.Core.Log where
  toRlp := logModel

private theorem address_model_inverse (address : Address) :
    RlpDecode.ofRlp (RlpEncode.toRlp address) = (.ok address : Except RlpError Address) := by
  simp only [RlpEncode.toRlp, RlpDecode.ofRlp, Rlp.toBytes, Except.bind,
    Bytes.ofByteArray_toByteArray, Address.ofBytes?_toBytes, Option.elim]

private theorem hash_model_inverse (hash : Hash32) :
    RlpDecode.ofRlp (RlpEncode.toRlp hash) = (.ok hash : Except RlpError Hash32) := by
  change (Rlp.toFixed 32 (.bytes hash.toBytes.toByteArray)).map Hash32.ofBytes32 = .ok hash
  have decoded : Rlp.toFixed 32 (.bytes hash.toBytes.toByteArray) = .ok hash.toBytes32 := by
    apply (Rlp.toFixed_eq_ok_item_iff 32 _ hash.toBytes32).mpr
    rw [Hash32.toBytes_toBytes32]
  rw [decoded]
  exact congrArg Except.ok (Hash32.ofBytes32_toBytes32 hash)

private theorem log_model_inverse (log : Vm.Core.Log) : logOfModel (logModel log) = .ok log := by
  have topics := Rlp.ofRlp_toRlp_list log.topics.toList (fun x _ => hash_model_inverse x)
  simp only [logModel, logOfModel]
  rw [address_model_inverse log.address]
  simp only [bind, Except.bind, topics, Rlp.toBytes,
    Bytes.ofByteArray_toByteArray, pure, Except.pure]

private theorem bool_model_inverse (b : Bool) : Rlp.toBool (RlpEncode.toRlp b) = .ok b := by
  apply (Rlp.toBool_eq_ok_iff _ b).mpr
  cases b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem receipt_model_inverse (receipt : Receipt) :
    receiptOfModel (RlpEncode.toRlp receipt) = .ok receipt := by
  have logs := Rlp.ofRlp_toRlp_list receipt.logs.toList (fun x _ => log_model_inverse x)
  have bloom := (Rlp.toFixed_eq_ok_item_iff 256 _ receipt.bloom).mpr rfl
  change receiptOfModel (.list [RlpEncode.toRlp receipt.succeeded,
    Rlp.ofNat receipt.cumulativeGasUsed, .bytes receipt.bloom.toBytes.toByteArray,
    RlpEncode.toRlp receipt.logs.toList]) = .ok receipt
  simp only [receiptOfModel]
  rw [bool_model_inverse, Rlp.toNat_ofNat, bloom]
  simp only [bind, Except.bind, logs, pure, Except.pure]

private theorem receipt_wire_inverse (receipt : Receipt)
    (encodable : Rlp.Encodable (RlpEncode.toRlp receipt)) :
    fromReceiptWire (Rlp.encodeOf receipt) = .ok receipt := by
  unfold fromReceiptWire Rlp.encodeOf
  rw [Rlp.decode_encode _ encodable]
  exact receipt_model_inverse receipt

private theorem read_single_tag_then_exact_payload (tag : UInt8) (payload : ByteArray) :
    let wire := ByteArray.mk #[tag] ++ payload
    wire[0]? = some tag ∧ wire.extract 1 wire.size = payload := by
  dsimp only
  constructor
  · have inWire : 0 < (ByteArray.mk #[tag] ++ payload).size := by
      rw [ByteArray.size_append]
      change 0 < 1 + payload.size
      omega
    rw [getElem?_pos (ByteArray.mk #[tag] ++ payload) (0 : Nat) inWire,
      ByteArray.getElem_append_left (Nat.zero_lt_succ 0)]
    rfl
  · exact ByteArray.extract_append_eq_right rfl ByteArray.size_append

private theorem produced_tag_inverse (tag : UInt8) (allowed : tag ∈ ([1, 2, 3, 4] : List UInt8))
    (receipt : Receipt) (encodable : Rlp.Encodable (RlpEncode.toRlp receipt)) :
    decodeReceipt (.typed (ByteArray.mk #[tag] ++ Rlp.encodeOf receipt)) = some receipt := by
  have split := read_single_tag_then_exact_payload tag (Rlp.encodeOf receipt)
  simp only [decodeReceipt, split.1, ite_eq_left allowed, split.2,
    receipt_wire_inverse receipt encodable, Except.toOption]

private theorem decodeReceipt_encodeReceipt (legacy : LegacyTransaction)
    (access : AccessListTransaction) (fee : FeeMarketTransaction) (blob : BlobTransaction)
    (code : SetCodeTransaction) (receipt : Receipt) :
    decodeReceipt (encodeReceipt (.legacy legacy) receipt) = some receipt ∧
    (Rlp.Encodable (RlpEncode.toRlp receipt) →
      decodeReceipt (encodeReceipt (.accessList access) receipt) = some receipt ∧
      decodeReceipt (encodeReceipt (.feeMarket fee) receipt) = some receipt ∧
      decodeReceipt (encodeReceipt (.blob blob) receipt) = some receipt ∧
      decodeReceipt (encodeReceipt (.setCode code) receipt) = some receipt) := by
  refine ⟨rfl, fun encodable => ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    exact produced_tag_inverse _ (by decide) receipt encodable

/-- Interpret the optional receipt envelope for trie preparation.
EELS `src/ethereum/forks/amsterdam/blocks.py:394–414` and
`src/ethereum/merkle_patricia_trie.py:252–269,429–439`. -/
@[instance_reducible] def EncodedReceipt.trieValue : Commit.TrieValue (Option EncodedReceipt) where
  encode
    | none => ByteArray.empty
    | some (.legacy receipt) => Rlp.encodeOf receipt
    | some (.typed bytes) => bytes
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

/-- Encode a legacy receipt once and retain the complete supplied typed bytes. -/
theorem EncodedReceipt.trieValue_encode (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.encode value =
      (match value with
       | none => ByteArray.empty
       | some (.legacy receipt) => Rlp.encodeOf receipt
       | some (.typed bytes) => bytes) := by
  cases value with
  | none => rfl
  | some value => cases value <;> rfl

/-- Preparation requires a present legacy record or nonempty typed bytes. -/
theorem EncodedReceipt.trieValue_valid (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.Valid value ↔
      (match value with
       | none => False
       | some (.legacy _) => True
       | some (.typed bytes) => bytes ≠ ByteArray.empty) := Iff.rfl

/-- Certify the complete ordered trie values of produced receipts with assembled RLP bounds.
The wires are exactly the trie values of an ordered list of transaction and receipt pairs,
and every receipt in the list satisfies the assembled `Rlp.Encodable` bound (Q47). The
predicate does not state chronology, which the receipt producer must establish. EELS
`src/ethereum/forks/amsterdam/fork.py:1072–1084` sets one receipt per transaction in order.
`src/ethereum/forks/amsterdam/blocks.py:394–414` gives the stored value, and
`src/ethereum/merkle_patricia_trie.py:252–269` gives the bytes of a legacy receipt. -/
def ProducedReceiptValues (wires : Array ByteArray) : Prop :=
  ∃ receipts : List (Transaction × Receipt),
    wires.toList = receipts.map (fun entry ↦
      EncodedReceipt.trieValue.encode (some (encodeReceipt entry.1 entry.2))) ∧
    ∀ entry ∈ receipts, Rlp.Encodable (RlpEncode.toRlp entry.2)

end STFSpec.Block
