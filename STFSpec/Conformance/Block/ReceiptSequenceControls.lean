/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Commit.Root
import STFSpec.Conformance.Fixtures.Hex
import STFSpec.Vm.Core.TransactionGasSettlement

/-!
# Ordered receipts at the Amsterdam block gas limit

Library `EthConformance`. Settle the two independently observed frame outputs in each
archived block and build the ordered receipts and trie commitments. The controls do not
execute frames. Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4.
-/

namespace STFSpec.Conformance.Block.ReceiptSequenceControls

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Hash STFSpec.Vm.Core

private local instance : TrieValue (Option BlockTx) := BlockTx.trieValue
private local instance : TrieValue (Option EncodedReceipt) := EncodedReceipt.trieValue

private abbrev Present {α : Type} [TrieValue (Option α)] :=
  {value : α // TrieValue.Valid (some value)}

private def pairTrie {α : Type} [TrieValue (Option α)]
    (firstKey secondKey : Bytes) (first second : Present (α := α)) : Trie Bytes (Option α) :=
  ⟨false, none, ((∅ : Std.ExtTreeMap Bytes (Option α)).insert firstKey (some first.val)).insert
    secondKey (some second.val)⟩

private theorem pairTrie_safe {α : Type} [TrieValue (Option α)]
    (firstKey secondKey : Bytes) (first second : Present (α := α)) :
    (pairTrie firstKey secondKey first second).PrepareSafe := by
  intro key value found
  change (((∅ : Std.ExtTreeMap Bytes (Option α)).insert firstKey (some first.val)).insert
    secondKey (some second.val))[key]? = some value at found
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact second.property
  · rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty] at found
    split at found
    · cases found
      exact first.property
    · contradiction

private def pairRoot {α : Type} [TrieValue (Option α)]
    (firstKey secondKey : Bytes) (first second : Present (α := α)) : ByteArray :=
  let digest := root (m := Id) HashConsts.literals.emptyTrieRoot
    (pairTrie firstKey secondKey first second) rfl (pairTrie_safe firstKey secondKey first second)
  digest.toBytes.toByteArray

private def ordinalKey (index : Nat) : Bytes := Bytes.ofByteArray (Rlp.encodeOf index)

private def presentTx : BlockTx → Option (Present (α := BlockTx))
  | .legacy tx => some ⟨.legacy tx, trivial⟩
  | .typed wire =>
    if h : wire ≠ ByteArray.empty then some ⟨.typed wire, h⟩ else none

private def presentReceipt : EncodedReceipt → Option (Present (α := EncodedReceipt))
  | .legacy receipt => some ⟨.legacy receipt, trivial⟩
  | .typed wire =>
    if h : wire ≠ ByteArray.empty then some ⟨.typed wire, h⟩ else none

private abbrev Settlement := Nat × Nat × Nat × Nat

private def settlementView (s : TransactionGasSettlement) : Settlement :=
  (s.gasUsed, s.gasLeft, s.executionGasUsed, s.stateGasUsed)

private structure FrameInput where
  gasLimit : Nat
  calldataFloor : Nat
  executionLeft : Nat
  stateLeft : Nat
  refundCounter : Nat
  stateUsed : Int

private structure Entry where
  signed : String
  digest : String
  frame : FrameInput
  settlement : Settlement
  receiptPrefix : Array UInt8

private structure Fixture where
  first : Entry
  second : Entry
  headerGasUsed : Nat
  receiptsRoot : String
  transactionsRoot : String

private structure Prepared where
  tx : Transaction
  wire : Present (α := BlockTx)
  digest : ByteArray
  settlement : TransactionGasSettlement

private def decodeHex (label bytes : String) : Option ByteArray :=
  (STFSpec.Conformance.Internal.decodeHex label bytes).toOption

private def prepare (entry : Entry) : Option Prepared := do
  let signed ← decodeHex "signed transaction" entry.signed
  let .ok tx := decodeTransaction (.typed signed) | none
  let gas ← match tx with
    | .legacy t => some t.gas
    | .feeMarket t => some t.gas
    | _ => none
  let encoded ← presentTx (encodeTransaction tx)
  if BlockTx.trieValue.encode (some encoded.val) != signed || gas != entry.frame.gasLimit then none else
    let f := entry.frame
    let some refund := U256.ofNat? f.refundCounter | none
    if returned : f.executionLeft + f.stateLeft ≤ gas then
      if state : f.stateUsed.toNat ≤ gas - f.executionLeft - f.stateLeft then
        if floor : f.calldataFloor ≤ gas then
          let settled := settleTransactionGas gas f.calldataFloor f.executionLeft f.stateLeft
            refund f.stateUsed returned state floor
          let digest := getTransactionHash (m := Id) encoded.val
          some ⟨tx, encoded, digest.toBytes.toByteArray, settled⟩
        else none
      else none
    else none

private structure Observation where
  firstDigest : ByteArray
  secondDigest : ByteArray
  firstSettlement : Settlement
  secondSettlement : Settlement
  firstReceipt : ByteArray
  secondReceipt : ByteArray
  headerGasUsed : Nat
  receiptsRoot : ByteArray
  transactionsRoot : ByteArray

-- The source frames in these two cases succeed without logs.
private def produce (tx : Transaction) (cumulative : Nat) : Option (Present (α := EncodedReceipt)) :=
  presentReceipt (makeReceipt (m := Id) tx none cumulative #[])

private def observe (fixture : Fixture) (secondGas : Nat → Nat → Nat)
    (receiptKey : Nat → Bytes) : Option Observation := do
  let first ← prepare fixture.first
  let second ← prepare fixture.second
  let firstReceipt ← produce first.tx first.settlement.gasUsed
  let secondReceipt ← produce second.tx (secondGas first.settlement.gasUsed second.settlement.gasUsed)
  let execution := first.settlement.executionGasUsed + second.settlement.executionGasUsed
  let state := first.settlement.stateGasUsed + second.settlement.stateGasUsed
  return {
    firstDigest := first.digest
    secondDigest := second.digest
    firstSettlement := settlementView first.settlement
    secondSettlement := settlementView second.settlement
    firstReceipt := EncodedReceipt.trieValue.encode (some firstReceipt.val)
    secondReceipt := EncodedReceipt.trieValue.encode (some secondReceipt.val)
    headerGasUsed := max execution state
    receiptsRoot := pairRoot (receiptKey 0) (receiptKey 1) firstReceipt secondReceipt
    transactionsRoot := pairRoot (ordinalKey 0) (ordinalKey 1) first.wire second.wire }

-- The archived bytes after each prefix encode the same empty bloom and log list.
private def expectedReceipt (header : Array UInt8) : ByteArray :=
  ByteArray.mk (header ++ #[0xb9, 0x01, 0x00] ++ Array.replicate 256 0 ++ #[0xc0])

private def agrees (fixture : Fixture) (actual : Observation) : Bool :=
  (do
    let first ← decodeHex "first transaction digest" fixture.first.digest
    let second ← decodeHex "second transaction digest" fixture.second.digest
    let receipts ← decodeHex "receipts root" fixture.receiptsRoot
    let transactions ← decodeHex "transactions root" fixture.transactionsRoot
    return actual.firstDigest == first && actual.secondDigest == second &&
      actual.firstSettlement == fixture.first.settlement && actual.secondSettlement == fixture.second.settlement &&
      actual.firstReceipt == expectedReceipt fixture.first.receiptPrefix &&
      actual.secondReceipt == expectedReceipt fixture.second.receiptPrefix &&
      actual.headerGasUsed == fixture.headerGasUsed && actual.receiptsRoot == receipts &&
      actual.transactionsRoot == transactions).getD false

private def check (fixture : Fixture) (secondGas : Nat → Nat → Nat) (receiptKey : Nat → Bytes) : Bool :=
  (observe fixture secondGas receiptKey |>.map (agrees fixture)).getD false

private def rejectsDamagedOutputs (fixture : Fixture) : Bool :=
  (do
    let actual ← observe fixture (· + ·) ordinalKey
    let changedLastByte := (actual.secondReceipt.extract 0 (actual.secondReceipt.size - 1)).push 0xc1
    return !agrees fixture {actual with secondDigest := actual.firstDigest} &&
      !agrees fixture {actual with secondReceipt := changedLastByte} &&
      !agrees fixture {actual with receiptsRoot := actual.transactionsRoot} &&
      !agrees fixture {actual with transactionsRoot := actual.receiptsRoot}).getD false

private def clearingFrame : FrameInput := ⟨136050, 15000, 0, 0, 116160, 0⟩

private def clearingSettlement : Settlement := (108840, 27210, 136050, 0)

private def stopFrame : FrameInput := ⟨30000, 15000, 15000, 0, 0, 0⟩

private def stopSettlement : Settlement := (15000, 15000, 15000, 0)

private def typedHead : Fixture where
  first := {
    signed :=
      "0x02f86301808007830213729477403851717aebd3066e2f3427317d7498e598448080c001" ++
      "a0988f0574a0d8e02fa812283ed695ba5658f78ad66632ba54c332e7565a7bb051a03d6b03" ++
      "cd3f11585e4345f93a011269ec9c42498d1d9b22f56ef9b48b53459f86"
    digest := "0xb80488fbebc865470098e87eb872fb8f4766e28800b47c2fa9c853873dab101a"
    frame := clearingFrame
    settlement := clearingSettlement
    receiptPrefix := #[0x02, 0xf9, 0x01, 0x09, 0x01, 0x83, 0x01, 0xa9, 0x28] }
  second := {
    signed :=
      "0xf85f800a82753094323c37603cf13053ce9580a18b4ddbdcb5bf248e808026a091792d1c" ++
      "6e183c228ee354458ba0bd553a3a9d99dc04cb5fb7ae7ad012a455aea07c95b1349be8a88e" ++
      "f254f6a85ad95cbf90d3201a4fb54d74dc4ecc0b813e7c0c"
    digest := "0x7ad39dfc8cb7c4d11d39b7b814062735ca9da487f1ff30464575982f14480c01"
    frame := stopFrame
    settlement := stopSettlement
    receiptPrefix := #[0xf9, 0x01, 0x09, 0x01, 0x83, 0x01, 0xe3, 0xc0] }
  headerGasUsed := 151050
  receiptsRoot := "0x3c3c851e10b1444af7cc635e03b8ee81522dec1c8020a836259fa3601757d0be"
  transactionsRoot := "0x82fab5526784fdc9fd0c6e30b4c70edf3b9efe5e0523c8e18fd3c3d89758d746"

private def typedTrailing : Fixture where
  first := {
    signed :=
      "0xf860800a830213729477403851717aebd3066e2f3427317d7498e59844808026a0c9a5a4" ++
      "90d28e3c0f8eed4fd420156f0bd2e529f483ff9f83c2f5138fdd4c2b37a04c2901d91b8a43" ++
      "92dceb4410eb0fa342dd716f8f792d35f3e9a2f170c881ed01"
    digest := "0xe39442c8ab24c9b5d9badfb8af86dc5499ade5a3cd9b25b86b9c5dfe1f2ee54d"
    frame := clearingFrame
    settlement := clearingSettlement
    receiptPrefix := #[0xf9, 0x01, 0x09, 0x01, 0x83, 0x01, 0xa9, 0x28] }
  second := {
    signed :=
      "0x02f8610180800782753094323c37603cf13053ce9580a18b4ddbdcb5bf248e8080c080a0" ++
      "d5cf58cdadc3f9c8759ee04b0d006223bfd0a8878324733545311da820470edf9f6f6cd49f" ++
      "61c1cd775f1e718367dc7119685d9fdc4bc82115dd3dfbc4765715"
    digest := "0xb0e86792d902462b03e8db7cdccd390e6d801521439fc92e549f0e05d85ffe15"
    frame := stopFrame
    settlement := stopSettlement
    receiptPrefix := #[0x02, 0xf9, 0x01, 0x09, 0x01, 0x83, 0x01, 0xe3, 0xc0] }
  headerGasUsed := 151050
  receiptsRoot := "0xf3c78885a9e8e994d4402ebd634fb4557f3ae57e1e03a9d42193c564b707399b"
  transactionsRoot := "0x15e760998591766cd68bf299b8717f97e10a672d9d596c2df4ac4215ffeb07f9"

#guard ordinalKey 0 == Bytes.ofList [0x80] && ordinalKey 1 == Bytes.ofList [0x01]
#guard check typedHead (· + ·) ordinalKey
#guard check typedTrailing (· + ·) ordinalKey

#guard !(check typedHead (fun _ marginal => marginal) ordinalKey)
#guard !(check typedHead (fun _ _ => typedHead.headerGasUsed) ordinalKey)
#guard !(check typedHead (· + ·) (fun index => ordinalKey (1 - index)))
#guard !(check typedHead (· + ·) (fun index => if index = 0 then Bytes.ofList [0] else ordinalKey index))
#guard rejectsDamagedOutputs typedHead

end STFSpec.Conformance.Block.ReceiptSequenceControls
