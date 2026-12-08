/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Commit.Root
import STFSpec.Conformance.Fixtures.Hex
import STFSpec.Vm.Core.TransactionGasSettlement

/-!
# Signed receipts at the BPO2-to-Amsterdam transition

Library `EthConformance`. Decode three archived signed envelopes and supply their observed
frame outputs to gas settlement and receipt production. Compare the complete receipts
and the roots committed in the archived payloads. These controls do not execute frames.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4 and
`STFSpec/informal/modules/EthConformance.md` §§2 and 4.
-/

namespace STFSpec.Conformance.Block.TransitionReceiptControls

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Hash STFSpec.Vm.Core

private local instance : TrieValue (Option EncodedReceipt) := EncodedReceipt.trieValue

private def singleton (key : Bytes) (receipt : EncodedReceipt) : Trie Bytes (Option EncodedReceipt) :=
  ⟨false, none, (∅ : Std.ExtTreeMap Bytes (Option EncodedReceipt)).insert key (some receipt)⟩

private theorem singleton_safe (key : Bytes) (receipt : EncodedReceipt)
    (valid : TrieValue.Valid (some receipt)) : (singleton key receipt).PrepareSafe := by
  intro atKey value found
  change ((∅ : Std.ExtTreeMap Bytes (Option EncodedReceipt)).insert key (some receipt))[atKey]? =
    some value at found
  rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty] at found
  split at found
  · cases found
    exact valid
  · contradiction

private def receiptRoot (receipt : EncodedReceipt) (valid : TrieValue.Valid (some receipt)) :
    Hash32 :=
  let key := Bytes.ofByteArray (Rlp.encodeOf (0 : Nat))
  root (m := Id) HashConsts.literals.emptyTrieRoot (singleton key receipt) rfl
    (singleton_safe key receipt valid)

private def nonemptyReceiptRoot (receipt : EncodedReceipt) : Option Hash32 :=
  match receipt with
  | .legacy entry => some (receiptRoot (.legacy entry) trivial)
  | .typed wire =>
    if valid : wire ≠ ByteArray.empty then
      some (receiptRoot (.typed wire) valid)
    else none

private def gasLimit : Transaction → Nat
  | .legacy tx => tx.gas
  | .accessList tx => tx.gas
  | .feeMarket tx => tx.gas
  | .blob tx => tx.gas
  | .setCode tx => tx.gas

private structure FrameObservation where
  executionLeft : Nat
  stateLeft : Nat
  refundCounter : U256
  stateUsed : Int
  error : Option FrameError
  logs : Array Log

private structure Fixture where
  transaction : String
  transactionHash : String
  calldataFloor : Nat
  frame : FrameObservation
  payloadGasUsed : Nat
  payloadReceiptsRoot : String
  receiptPrefix : Array UInt8

private def decodeHex (label bytes : String) : Option ByteArray :=
  (STFSpec.Conformance.Internal.decodeHex label bytes).toOption

-- Each archived receipt uses the same encoded empty bloom and log list.
private def expectedReceipt (header : Array UInt8) : ByteArray :=
  ByteArray.mk (header ++ #[0xb9, 0x01, 0x00] ++ Array.replicate 256 0 ++ #[0xc0])

private def check (fixture : Fixture) : Bool := Id.run do
  let some wire := decodeHex "transaction" fixture.transaction | return false
  let some expectedRoot := decodeHex "receipt root" fixture.payloadReceiptsRoot | return false
  let some expectedHash := decodeHex "transaction hash" fixture.transactionHash | return false
  let digest : Hash32 := KeccakQuery.keccak (m := Id) wire
  if digest.toBytes.toByteArray != expectedHash then
    return false
  let .ok tx := decodeTransaction (.typed wire) | return false
  if BlockTx.trieValue.encode (some (encodeTransaction tx)) != wire then
    return false
  let gas := gasLimit tx
  let frame := fixture.frame
  if returned : frame.executionLeft + frame.stateLeft ≤ gas then
    if state : frame.stateUsed.toNat ≤ gas - frame.executionLeft - frame.stateLeft then
      if floor : fixture.calldataFloor ≤ gas then
        let settlement := settleTransactionGas gas fixture.calldataFloor frame.executionLeft
          frame.stateLeft frame.refundCounter frame.stateUsed returned state floor
        -- These are single-transaction blocks with no returned gas, refund or state usage.
        if (settlement.gasUsed, settlement.gasLeft, settlement.executionGasUsed,
            settlement.stateGasUsed) != (fixture.payloadGasUsed, 0, fixture.payloadGasUsed, 0) then
          return false
        let receipt : EncodedReceipt := makeReceipt (m := Id) tx frame.error settlement.gasUsed frame.logs
        let bytes := EncodedReceipt.trieValue.encode (some receipt)
        let some root := nonemptyReceiptRoot receipt | return false
        return bytes == expectedReceipt fixture.receiptPrefix &&
          root.toBytes.toByteArray == expectedRoot
  return false

private def legacy : Fixture where
  transaction :=
    "0xf8a58085174876e800830186a08080b853604580600e600039806000f350fe7fffffff" ++
    "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffe036016000816020" ++
    "82378035828234f58015156039578182fd5b8082525050506014600cf31ba02222222222" ++
    "222222222222222222222222222222222222222222222222222222a02222222222222222" ++
    "222222222222222222222222222222222222222222222222"
  transactionHash := "0xeddf9e61fb9d8f5111840daef55e5fde0041f5702856532cdbb5a02998033d26"
  calldataFloor := 29312
  frame := ⟨0, 0, U256.zero, 0, (some (.halt .outOfGas)), #[]⟩
  payloadGasUsed := 100000
  payloadReceiptsRoot := "0x777f1c1c378807634128348e4f0eeca6a0e7f516ea411690ca04266323f671a4"
  receiptPrefix := #[0xf9, 0x01, 0x09, 0x80, 0x83, 0x01, 0x86, 0xa0]

private def accessList : Fixture where
  transaction :=
    "0x01f87c0180843b9aca00824aec9495d1be958d22adf294428c13cc71d89ff320bfd380" ++
    "80d7d6940000000000000000000000000000000000000001c080a0504517b94c8546f2c8" ++
    "9e21299c9b101ea04c7dfcc13d3d47884c980988ade60aa03a047c35676a70f7a3f00931" ++
    "b81efebf2670b7031ee73d05539956b7284f9423"
  transactionHash := "0x9178187bd8561112cbcf2d05b25eeb4ede88223669283b199c984dcdb4799bc2"
  calldataFloor := 16280
  frame := ⟨0, 0, U256.zero, 0, none, #[]⟩
  payloadGasUsed := 19180
  payloadReceiptsRoot := "0xd34515058465e4bc7de7c710653c70788c764c6f9e34cf57ad68c6421ee766a8"
  receiptPrefix := #[0x01, 0xf9, 0x01, 0x08, 0x01, 0x82, 0x4a, 0xec]

private def setCode : Fixture where
  transaction :=
    "0x04f8c00180800782592094ccbcccb8575994e288e5bd021cc371dd8a8ff1eb8080c0f8" ++
    "5cf85a8094c4028cd457e62aaa998b95f7edf9655797c543098080a095e8802073ae4528" ++
    "032ca651326c5fbc40bcede5fe7da631c114ccd9d8cdaee2a0779e815ab5b12e96283f86" ++
    "0ffe44da6ec7d27a923542e67eb452ccc2be00b9d180a03209631dd8669af588195d8a66" ++
    "98d1b798468230ef172c6ee88d07e5ea370d76a054957eb437e5600709707ac7ec81cdf6" ++
    "8806987772772f7859c2d3470d5d0a49"
  transactionHash := "0xa689376db2412c5fae8e8d0397c360022348ee94f417240b45c5668b79fd48a4"
  calldataFloor := 15000
  frame := ⟨0, 0, U256.zero, 0, (some (.halt .outOfGas)), #[]⟩
  payloadGasUsed := 22816
  payloadReceiptsRoot := "0x2373e819e8ccd26f5888a8b6e222f0906fdbd3baf357ac434bdaff96684496ad"
  receiptPrefix := #[0x04, 0xf9, 0x01, 0x08, 0x80, 0x82, 0x59, 0x20]

#guard check legacy
#guard check accessList
#guard check setCode

end STFSpec.Conformance.Block.TransitionReceiptControls
