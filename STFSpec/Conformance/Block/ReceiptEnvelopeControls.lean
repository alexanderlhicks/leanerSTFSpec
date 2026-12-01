/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Complete receipt envelope controls

Library `EthConformance`. Private clients check each envelope through the Block
facade, including the complete pinned wire for a receipt with duplicate logs.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–5 and 7.
-/

namespace STFSpec.Conformance.Block.ReceiptEnvelopeControls

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Vm.Core

private theorem legacy_eq (transaction : LegacyTransaction) (receipt : Receipt) :
    encodeReceipt (.legacy transaction) receipt = .legacy receipt := rfl

private theorem typed_eq (access : AccessListTransaction) (fee : FeeMarketTransaction)
    (blob : BlobTransaction) (code : SetCodeTransaction) (receipt : Receipt) :
    encodeReceipt (.accessList access) receipt =
      .typed (ByteArray.mk #[1] ++ Rlp.encodeOf receipt) ∧
    encodeReceipt (.feeMarket fee) receipt = .typed (ByteArray.mk #[2] ++ Rlp.encodeOf receipt) ∧
    encodeReceipt (.blob blob) receipt = .typed (ByteArray.mk #[3] ++ Rlp.encodeOf receipt) ∧
    encodeReceipt (.setCode code) receipt = .typed (ByteArray.mk #[4] ++ Rlp.encodeOf receipt) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem transaction_fields_irrelevant (legacy changedLegacy : LegacyTransaction)
    (access changedAccess : AccessListTransaction) (fee changedFee : FeeMarketTransaction)
    (blob changedBlob : BlobTransaction) (code changedCode : SetCodeTransaction)
    (receipt : Receipt) :
    encodeReceipt (.legacy legacy) receipt = encodeReceipt (.legacy changedLegacy) receipt ∧
    encodeReceipt (.accessList access) receipt =
      encodeReceipt (.accessList changedAccess) receipt ∧
    encodeReceipt (.feeMarket fee) receipt = encodeReceipt (.feeMarket changedFee) receipt ∧
    encodeReceipt (.blob blob) receipt = encodeReceipt (.blob changedBlob) receipt ∧
    encodeReceipt (.setCode code) receipt = encodeReceipt (.setCode changedCode) receipt :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def transactionVariants (gas : Nat) (data : Bytes) (value : U256) : Array Transaction :=
  let addr := Address.ofNat (2 ^ 159 + 13)
  let w := U256.ofNat
  let r := w 31
  let s := w 37
  let access := #[⟨Address.ofNat 53, #[]⟩]
  #[.legacy ⟨w 17, 59, gas, some addr, value, data, w 27, r, s⟩,
    .accessList ⟨U64.ofNat 61, w 17, 67, gas, some addr, value, data, #[], w 0, r, s⟩,
    .feeMarket ⟨U64.ofNat 41, w 17, 43, 47, gas, some addr, value, data, access, w 1, r, s⟩,
    .blob ⟨U64.ofNat 41, w 17, 43, 47, gas, addr, value, data, access, w 71,
      #[Hash32.ofBytes32 (FixedBytes.ofNat (2 ^ 248))], w 1, r, s⟩,
    .setCode ⟨U64.ofNat 41, U64.ofNat 73, 43, 47, gas, addr, value, data, access, #[], w 1, r, s⟩]

private def transactions : Array Transaction :=
  transactionVariants 23 (Bytes.ofList [116, 120, 0, 255]) (U256.ofNat 29)

private def changedTransactions : Array Transaction :=
  transactionVariants (2 ^ 257 + 89) (Bytes.ofList [99, 104, 97, 110, 103, 101, 100])
    (U256.ofNat 97)

private def observed (transaction : Transaction) (receipt : Receipt) : Bool × List UInt8 :=
  match encodeReceipt transaction receipt with
  | .legacy bare => (false, (Rlp.encodeOf bare).data.toList)
  | .typed bytes => (true, bytes.data.toList)

private def topic : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat (0xa6 * 2 ^ 248 + 0x74))
private def logOne : Log := ⟨Address.ofNat 17, #[topic, topic], Bytes.ofList [0, 128, 255]⟩
private def bloomBytes : List UInt8 := (List.range 256).map UInt8.ofNat

private def duplicateReceipt : Option Receipt := do
  let bloom ← FixedBytes.ofBytes? (Bytes.ofList bloomBytes)
  return ⟨true, 128, bloom, #[logOne, logOne]⟩

private def expectedDuplicateBody : List UInt8 :=
  let topicWire := [0xa0, 0xa6] ++ List.replicate 30 0 ++ [0x74]
  let logWire := [0xf8, 0x5d, 0x94] ++ List.replicate 19 0 ++ [0x11, 0xf8, 0x42] ++
    topicWire ++ topicWire ++ [0x83, 0, 0x80, 0xff]
  [0xf9, 0x01, 0xc6, 0x01, 0x81, 0x80, 0xb9, 0x01, 0x00] ++ bloomBytes ++
    [0xf8, 0xbe] ++ logWire ++ logWire

private def duplicateWireCheck : Bool :=
  (do
    let receipt ← duplicateReceipt
    let wire := expectedDuplicateBody
    let expected := (false, wire) ::
      ([1, 2, 3, 4] : List UInt8).map (fun tag ↦ (true, tag :: wire))
    return transactions.toList.map (fun tx ↦ observed tx receipt) == expected &&
      changedTransactions.toList.map (fun tx ↦ observed tx receipt) == expected).getD false

#guard duplicateWireCheck

end STFSpec.Conformance.Block.ReceiptEnvelopeControls
