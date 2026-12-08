/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Commit.Root
import STFSpec.Conformance.Fixtures.Hex
import STFSpec.Fork.Amsterdam
import STFSpec.Hash
import STFSpec.Vm.Core
import STFSpec.Vm.Core.TransactionGasSettlement

/-!
# Logged Amsterdam transfer receipt

Library `EthConformance`. Check the signed transaction, transfer log, receipt and trie roots
of one accepted Amsterdam fixture. The recovered sender and final frame gas and success
are observations from pinned EELS. The Lean control does not execute the transfer or frame.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4 and
`STFSpec/informal/modules/EthConformance.md` §§2 and 4.
-/

namespace STFSpec.Conformance.Block.TransferReceiptControls

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Hash STFSpec.Vm.Core

private local instance : TrieValue (Option BlockTx) := BlockTx.trieValue
private local instance : TrieValue (Option EncodedReceipt) := EncodedReceipt.trieValue

private def ordinalZero : Bytes := Bytes.ofByteArray (Rlp.encodeOf (0 : Nat))

private def singleton {α : Type} (value : α) : Trie Bytes (Option α) :=
  ⟨false, none, (∅ : Std.ExtTreeMap Bytes (Option α)).insert ordinalZero (some value)⟩

private theorem singleton_safe {α : Type} [TrieValue (Option α)] (value : α)
    (valid : TrieValue.Valid (some value)) : (singleton value).PrepareSafe := by
  intro key found lookup
  change ((∅ : Std.ExtTreeMap Bytes (Option α)).insert ordinalZero (some value))[key]? =
    some found at lookup
  rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty] at lookup
  split at lookup
  · cases lookup
    exact valid
  · contradiction

private def singletonRoot {α : Type} [TrieValue (Option α)] (emptyRoot : Hash32)
    (value : α) (valid : TrieValue.Valid (some value)) : ByteArray :=
  (root (m := Id) emptyRoot (singleton value) rfl (singleton_safe value valid)).toBytes.toByteArray

private abbrev BloomRecorder := StateT (Array ByteArray) Id

private local instance : KeccakQuery BloomRecorder where
  keccak input := fun trace => (KeccakQuery.keccak (m := Id) input, trace.push input)

private def emptyFrame : Frame :=
  ⟨0, Stack.empty, Memory.empty, ⟨0, 0, 0, 0, 0, 0⟩, .empty, ∅, Bytes.empty, ∅, ∅⟩

private def logView (entry : Log) : ByteArray × List ByteArray × ByteArray :=
  (entry.address.toBytes.toByteArray, entry.topics.toList.map (·.toBytes.toByteArray),
    entry.data.toByteArray)

private def decodeHex (label bytes : String) : Option ByteArray :=
  (STFSpec.Conformance.Internal.decodeHex label bytes).toOption

private def signedHex : String :=
  "0xf861800a8407270e0094c0f6dc9e5836f54caadbf59cc69346c508e1992b018026a09d92" ++
  "e71a841e5725c102beafc31ea2eb205c0e4f6bd35f70e05ec07b4004be15a00937e96e73b7" ++
  "090bbb8c918267bf878fcce9caf620f851582e809e3f1b97033d"

private def signedHashHex : String :=
  "0xff5c9bc65f16d9fc15608435705a1a452f6477cfa0f51babecf7913bcfe67452"

private def bloomHex : String :=
  "0x000000080000000000000000000000000000000000000000000000000000000000000000" ++
  "00000000000000000000000000000000000000000000000000000000000000000000000000" ++
  "00000800000000000000000000000000000000000000000000000000000000200000080000" ++
  "00000000000001200000000000101000000001000000000000000000000000000000000000" ++
  "00000000000000000000000000000000000000000000000000000000000000000000000000" ++
  "00000000000000000000000200000000000800000000000000000000000000000000000000" ++
  "0000400000000000000000000000000000000000000000000000000000000000000000"

private def receiptHex : String :=
  "0xf901a70183031f38b9010000000008000000000000000000000000000000000000000000" ++
  "00000000000000000000000000000000000000000000000000000000000000000000000000" ++
  "00000000000000000000000000080000000000000000000000000000000000000000000000" ++
  "00000000002000000800000000000000000120000000000010100000000100000000000000" ++
  "00000000000000000000000000000000000000000000000000000000000000000000000000" ++
  "00000000000000000000000000000000000000000000020000000000080000000000000000" ++
  "00000000000000000000000000400000000000000000000000000000000000000000000000" ++
  "000000000000000000f89df89b94fffffffffffffffffffffffffffffffffffffffef863a0" ++
  "ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3efa000000000" ++
  "0000000000000000f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ffa00000000000000000" ++
  "00000000c0f6dc9e5836f54caadbf59cc69346c508e1992ba0000000000000000000000000" ++
  "0000000000000000000000000000000000000001"

private def transactionRootHex : String :=
  "0xadd469c6ce53afe63db08ab0fd12c27b1e6ba13e35b4719efc0ec77cc4ad0b0f"

private def receiptRootHex : String :=
  "0x7812287c8559beb3d6ac8fed708ab0ea847f70e09d02bd93fe3320769a511d1f"

private def logDataHex : String :=
  "0x0000000000000000000000000000000000000000000000000000000000000001"

private def queryHex : List String :=
  ["0xfffffffffffffffffffffffffffffffffffffffe",
   "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef",
   "0x000000000000000000000000f6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff",
   "0x000000000000000000000000c0f6dc9e5836f54caadbf59cc69346c508e1992b"]

private def observedSender : Address := Address.ofNat 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff

private def observedRecipient : Address := Address.ofNat 0xc0f6dc9e5836f54caadbf59cc69346c508e1992b

private def observedGasLimit : Nat := 120_000_000

private def observedCalldataFloor : Nat := 21_000

private def observedExecutionLeft : Nat := 16_756_216

private def observedStateLeft : Nat := 103_039_184

private def observedRefund : U256 := U256.zero

private def observedStateUsed : Int := 183_600

private def expectedSettlement : Nat × Nat × Nat × Nat :=
  (204_600, 119_795_400, 21_000, 183_600)

private def expectedCumulativeGas : Nat := 204_600

private def expectedHeaderGas : Nat := 183_600

private def check : Bool := Id.run do
  let some signed := decodeHex "signed transaction" signedHex | return false
  let some signedDigest := decodeHex "signed digest" signedHashHex | return false
  let some expectedBloom := decodeHex "receipt bloom" bloomHex | return false
  let some expectedWire := decodeHex "receipt wire" receiptHex | return false
  let some expectedTxRoot := decodeHex "transaction root" transactionRootHex | return false
  let some expectedReceiptRoot := decodeHex "receipt root" receiptRootHex | return false
  let some queries := queryHex.mapM (decodeHex "ordered bloom preimage") | return false
  let [emitter, transferTopic, senderTopic, recipientTopic] := queries | return false
  let some logData := decodeHex "log data" logDataHex | return false
  let .ok (.legacy tx) := decodeTransaction (.typed signed) | return false
  let .legacy encodedTx := encodeTransaction (.legacy tx) | return false
  let some recipient := tx.to | return false
  if recipient != observedRecipient || tx.value != U256.ofNat 1 || tx.gas != observedGasLimit then
    return false
  let txEnvelope := BlockTx.legacy encodedTx
  let txDigest := (getTransactionHash (m := Id) txEnvelope).toBytes.toByteArray
  if BlockTx.trieValue.encode (some txEnvelope) != signed || txDigest != signedDigest then
    return false
  let consts := HashConsts.query (m := Id)
  let frame := emitTransferLog emptyFrame Fork.Amsterdam.systemAddrs.systemAddress
    consts.transferTopic observedSender recipient tx.value
  let logs := frame.logs.toList
  let expectedLog := (emitter, [transferTopic, senderTopic, recipientTopic], logData)
  let (bloom, bloomQueries) := (logsBloom (m := BloomRecorder) logs.toArray).run #[]
  if admissible : observedExecutionLeft + observedStateLeft ≤ tx.gas ∧
      observedStateUsed.toNat ≤ tx.gas - observedExecutionLeft - observedStateLeft ∧
      observedCalldataFloor ≤ tx.gas then
    let settled := settleTransactionGas tx.gas observedCalldataFloor observedExecutionLeft
      observedStateLeft observedRefund observedStateUsed admissible.1 admissible.2.1 admissible.2.2
    -- These independent traces exclude F20 acquisition, transaction hashing and trie hashing.
    let (receiptEnvelope, receiptQueries) := (makeReceipt (m := BloomRecorder) (.legacy tx) none
      settled.gasUsed logs.toArray).run #[]
    let .legacy receipt := receiptEnvelope | return false
    let actualReceiptWire := EncodedReceipt.trieValue.encode (some receiptEnvelope)
    let actualTxRoot := singletonRoot consts.emptyTrieRoot txEnvelope trivial
    let actualReceiptRoot := singletonRoot consts.emptyTrieRoot (.legacy receipt : EncodedReceipt)
      trivial
    return logs.map logView == [expectedLog] && bloom.toBytes.toByteArray == expectedBloom &&
      bloomQueries.toList == queries && receiptQueries.toList == queries &&
      (settled.gasUsed, settled.gasLeft, settled.executionGasUsed, settled.stateGasUsed) ==
        expectedSettlement && settled.executionGasUsed < settled.stateGasUsed &&
      max settled.executionGasUsed settled.stateGasUsed == expectedHeaderGas &&
      receipt.succeeded && receipt.cumulativeGasUsed == expectedCumulativeGas &&
      receipt.bloom.toBytes.toByteArray == expectedBloom &&
      receipt.logs.toList.map logView == [expectedLog] && actualReceiptWire == expectedWire &&
      ordinalZero.toByteArray == ByteArray.mk #[0x80] && actualTxRoot == expectedTxRoot &&
      actualReceiptRoot == expectedReceiptRoot
  else
    return false

#guard check

end STFSpec.Conformance.Block.TransferReceiptControls
