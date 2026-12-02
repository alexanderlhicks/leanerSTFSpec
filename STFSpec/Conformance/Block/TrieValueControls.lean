/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Transaction and receipt trie-value checks

Check the complete Block facade laws, producer safety, raw empty cases
and the existing hash action. Spec guidance `STFSpec/informal/modules/EthBlock.md` §§4 and 7.
-/

namespace STFSpec.Conformance.Block.TrieValueControls

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Hash

private theorem no_imported_dictionary : True := by
  fail_if_success
    let _ : TrieValue (Option BlockTx) := inferInstance
  fail_if_success
    let _ : TrieValue (Option EncodedReceipt) := inferInstance
  trivial

private theorem local_dictionaries :
    letI : TrieValue (Option BlockTx) := BlockTx.trieValue
    letI : TrieValue (Option EncodedReceipt) := EncodedReceipt.trieValue
    inferInstanceAs (TrieValue (Option BlockTx)) = BlockTx.trieValue ∧
      inferInstanceAs (TrieValue (Option EncodedReceipt)) = EncodedReceipt.trieValue := ⟨rfl, rfl⟩

private theorem transaction_bytes (value : Option BlockTx) :
    BlockTx.trieValue.encode value =
      (match value with
       | none => ByteArray.empty
       | some (.legacy tx) => Rlp.encode (.list [
           RlpEncode.toRlp tx.nonce, RlpEncode.toRlp tx.gasPrice, RlpEncode.toRlp tx.gas,
           (match tx.to with | none => .bytes ByteArray.empty | some address => RlpEncode.toRlp address),
           RlpEncode.toRlp tx.value, .bytes tx.data.toByteArray,
           RlpEncode.toRlp tx.v, RlpEncode.toRlp tx.r, RlpEncode.toRlp tx.s])
       | some (.typed bytes) => bytes) :=
  BlockTx.trieValue_encode value

private theorem transaction_domain (value : Option BlockTx) :
    BlockTx.trieValue.Valid value ↔
      (match value with
       | none => False
       | some (.legacy _) => True
       | some (.typed bytes) => bytes ≠ ByteArray.empty) :=
  BlockTx.trieValue_valid value

private theorem receipt_bytes (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.encode value =
      (match value with
       | none => ByteArray.empty
       | some (.legacy receipt) => Rlp.encodeOf receipt
       | some (.typed bytes) => bytes) :=
  EncodedReceipt.trieValue_encode value

private theorem receipt_domain (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.Valid value ↔
      (match value with
       | none => False
       | some (.legacy _) => True
       | some (.typed bytes) => bytes ≠ ByteArray.empty) :=
  EncodedReceipt.trieValue_valid value

private theorem full_hash_action {m : Type → Type} [Monad m] [KeccakQuery m] (value : BlockTx) :
    getTransactionHash (m := m) value =
      KeccakQuery.keccak (BlockTx.trieValue.encode (some value)) := rfl

private theorem empty_typed_hash_action {m : Type → Type} [Monad m] [KeccakQuery m] :
    getTransactionHash (m := m) (.typed ByteArray.empty) =
      KeccakQuery.keccak ByteArray.empty := rfl

private theorem invalid_tx_absent : ¬BlockTx.trieValue.Valid none :=
  (BlockTx.trieValue_valid none).mp

private theorem invalid_receipt_absent : ¬EncodedReceipt.trieValue.Valid none :=
  (EncodedReceipt.trieValue_valid none).mp

private theorem invalid_tx_empty : ¬BlockTx.trieValue.Valid (some (.typed ByteArray.empty)) :=
  fun valid => (BlockTx.trieValue_valid (some (.typed ByteArray.empty))).mp valid rfl

private theorem invalid_receipt_empty :
    ¬EncodedReceipt.trieValue.Valid (some (.typed ByteArray.empty)) :=
  fun valid => (EncodedReceipt.trieValue_valid (some (.typed ByteArray.empty))).mp valid rfl

private theorem tag_nonempty (tag : UInt8) (payload : ByteArray) :
    ByteArray.mk #[tag] ++ payload ≠ ByteArray.empty := by
  intro empty
  have size := congrArg ByteArray.size empty
  rw [ByteArray.size_append] at size
  change 1 + payload.size = 0 at size
  omega

private theorem transaction_produced_valid (transaction : Transaction) :
    BlockTx.trieValue.Valid (some (encodeTransaction transaction)) := by
  cases transaction with
  | legacy => trivial
  | accessList => exact tag_nonempty 1 _
  | feeMarket => exact tag_nonempty 2 _
  | blob => exact tag_nonempty 3 _
  | setCode => exact tag_nonempty 4 _

private theorem receipt_produced_valid (transaction : Transaction) (receipt : Receipt) :
    EncodedReceipt.trieValue.Valid (some (encodeReceipt transaction receipt)) := by
  cases transaction with
  | legacy => trivial
  | accessList => exact tag_nonempty 1 _
  | feeMarket => exact tag_nonempty 2 _
  | blob => exact tag_nonempty 3 _
  | setCode => exact tag_nonempty 4 _

private theorem outputs_nonempty (transaction : Transaction) (receipt : Receipt) :
    BlockTx.trieValue.encode (some (encodeTransaction transaction)) ≠ ByteArray.empty ∧
    EncodedReceipt.trieValue.encode (some (encodeReceipt transaction receipt)) ≠ ByteArray.empty :=
  ⟨BlockTx.trieValue.encode_ne_empty _ (transaction_produced_valid transaction),
   EncodedReceipt.trieValue.encode_ne_empty _ (receipt_produced_valid transaction receipt)⟩

private def observeTx (value : Option BlockTx) : List UInt8 :=
  (BlockTx.trieValue.encode value).data.toList

private def observeReceipt (value : Option EncodedReceipt) : List UInt8 :=
  (EncodedReceipt.trieValue.encode value).data.toList

#guard observeTx none == []
#guard observeReceipt none == []
#guard observeTx (some (.typed ByteArray.empty)) == []
#guard observeReceipt (some (.typed ByteArray.empty)) == []
#guard observeTx (some (.typed ⟨#[0, 0x80, 0, 0xff]⟩)) == [0, 0x80, 0, 0xff]
#guard observeReceipt (some (.typed ⟨#[0, 0x80, 0, 0xff]⟩)) == [0, 0x80, 0, 0xff]

private def legacyFixture (recipient : Option Address) : Transaction :=
  .legacy ⟨U256.ofNat 7, 19, 21000, recipient, U256.ofNat 53, Bytes.ofList [0, 128],
    U256.ofNat 27, U256.ofNat 1, U256.ofNat 2⟩

private def producerFixtures : List Transaction :=
  let word := U256.ofNat 0
  let index := U64.ofNat 0
  let bytes := Bytes.empty
  let address := Address.ofNat 0
  [legacyFixture none, legacyFixture (some address),
   .accessList ⟨index, word, 0, 0, none, word, bytes, #[], word, word, word⟩,
   .feeMarket ⟨index, word, 0, 0, 0, none, word, bytes, #[], word, word, word⟩,
   .blob ⟨index, word, 0, 0, 0, address, word, bytes, #[], word, #[], word, word, word⟩,
   .setCode ⟨index, index, 0, 0, 0, address, word, bytes, #[], #[], word, word, word⟩]

private def receiptFixture : Receipt :=
  ⟨false, 128, FixedBytes.ofNat 0, #[]⟩

-- The complete bytes below come from the pinned EELS producers and C10.
private def expectedLegacyReceipt : List UInt8 :=
  [0xf9, 0x01, 0x07, 0x80, 0x81, 0x80, 0xb9, 0x01, 0x00] ++
    List.replicate 256 0 ++ [0xc0]

#guard producerFixtures.map (fun transaction =>
    (observeTx (some (encodeTransaction transaction)),
     observeReceipt (some (encodeReceipt transaction receiptFixture)))) ==
  [
    ([0xcd, 0x07, 0x13, 0x82, 0x52, 0x08, 0x80, 0x35, 0x82, 0x00, 0x80, 0x1b, 0x01, 0x02],
      expectedLegacyReceipt),
    ([0xe1, 0x07, 0x13, 0x82, 0x52, 0x08, 0x94] ++ List.replicate 20 0 ++
      [0x35, 0x82, 0x00, 0x80, 0x1b, 0x01, 0x02],
      expectedLegacyReceipt),
    ([0x01, 0xcb, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0xc0, 0x80, 0x80, 0x80],
      1 :: expectedLegacyReceipt),
    ([0x02, 0xcc, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0xc0, 0x80, 0x80, 0x80],
      2 :: expectedLegacyReceipt),
    ([0x03, 0xe2, 0x80, 0x80, 0x80, 0x80, 0x80, 0x94] ++ List.replicate 20 0 ++
      [0x80, 0x80, 0xc0, 0x80, 0xc0, 0x80, 0x80, 0x80],
      3 :: expectedLegacyReceipt),
    ([0x04, 0xe1, 0x80, 0x80, 0x80, 0x80, 0x80, 0x94] ++ List.replicate 20 0 ++
      [0x80, 0x80, 0xc0, 0xc0, 0x80, 0x80, 0x80],
      4 :: expectedLegacyReceipt)
  ]

end STFSpec.Conformance.Block.TrieValueControls
