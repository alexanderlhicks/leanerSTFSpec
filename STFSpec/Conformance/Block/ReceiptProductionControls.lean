/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Transaction receipt production controls

Library `EthConformance`. Check the complete receipt action and ordered bloom queries
through the Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–5 and 7.
-/

namespace STFSpec.Conformance.Block.ReceiptProductionControls

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Hash STFSpec.Vm.Core

private theorem action_eq {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (tx : Transaction) (error : Option FrameError) (gas : Nat) (logs : Array Log) :
    makeReceipt tx error gas logs = (do
      let bits ← (logs.toList.flatMap (fun entry ↦ entry.address.toBytes.toByteArray ::
        entry.topics.toList.map (fun topic ↦ topic.toBytes.toByteArray))).foldlM
        (fun acc bytes ↦ do
          let hash ← KeccakQuery.keccak bytes
          pure (acc ||| 2 ^ ((hash.toNat / 2 ^ 240) % 2048) |||
            2 ^ ((hash.toNat / 2 ^ 224) % 2048) ||| 2 ^ ((hash.toNat / 2 ^ 208) % 2048))) 0
      pure (encodeReceipt tx ⟨error.isNone, gas, FixedBytes.ofNat bits, logs⟩) :
        m EncodedReceipt) := by
  simp only [makeReceipt, logsBloom_eq, bind_assoc, pure_bind]

private theorem empty_eq {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (tx : Transaction) (error : Option FrameError) (gas : Nat) :
    makeReceipt tx error gas #[] =
      (pure (encodeReceipt tx ⟨error.isNone, gas, FixedBytes.ofNat 0, #[]⟩) :
        m EncodedReceipt) := by
  simp only [makeReceipt, logsBloom_empty, pure_bind]

private theorem error_payload_irrelevant {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : Transaction) (first second : FrameError) (gas : Nat) (logs : Array Log) :
    makeReceipt (m := m) tx (some first) gas logs = makeReceipt tx (some second) gas logs := rfl

private def txs : List Transaction :=
  let address := Address.ofNat 19
  let word := U256.ofNat 0
  let chain := U64.ofNat 0
  let data := Bytes.ofList []
  [.legacy ⟨word, 1, 2, none, word, data, U256.ofNat 27, word, word⟩,
   .accessList ⟨chain, word, 1, 2, none, word, data, #[], word, word, word⟩,
   .feeMarket ⟨chain, word, 1, 1, 2, none, word, data, #[], word, word, word⟩,
   .blob ⟨chain, word, 1, 1, 2, address, word, data, #[], word, #[], word, word, word⟩,
   .setCode ⟨chain, chain, 1, 1, 2, address, word, data, #[], #[], word, word, word⟩]

private abbrev Recorder := StateT (Array ByteArray) Id

private instance : KeccakQuery Recorder where
  keccak input := fun trace ↦ (KeccakQuery.keccak (m := Id) input, trace.push input)

private def observe (envelope : EncodedReceipt) : Bool × ByteArray :=
  match envelope with
  | .legacy receipt => (false, Rlp.encodeOf receipt)
  | .typed bytes => (true, bytes)

private def logOne : Log :=
  let topic := Hash32.ofBytes32 (FixedBytes.ofNat (2 ^ 255 + 3))
  ⟨Address.ofNat 17, #[topic, topic], Bytes.ofList [0, 0x80, 0xff]⟩

private def logTwo : Log :=
  ⟨Address.ofNat (2 ^ 159 + 9), #[], Bytes.ofList []⟩

private def compareCase (tx : Transaction) (error : Option FrameError) (gas : Nat)
    (logs : Array Log) (queries : Array ByteArray) : Bool :=
  let (actual, trace) := (makeReceipt (m := Recorder) tx error gas logs).run #[]
  let bloom := logsBloom (m := Id) logs
  observe actual == observe (encodeReceipt tx ⟨error.isNone, gas, bloom, logs⟩) &&
    trace == queries

private def check (tx : Transaction) : Bool :=
  let addressOne := logOne.address.toBytes.toByteArray
  let addressTwo := logTwo.address.toBytes.toByteArray
  let topic := (Hash32.ofBytes32 (FixedBytes.ofNat (2 ^ 255 + 3))).toBytes.toByteArray
  compareCase tx none (2 ^ 300 + 13) #[logOne, logTwo, logOne]
    #[addressOne, topic, topic, addressTwo, addressOne, topic, topic] &&
  compareCase tx (some .revert) 33 #[logOne] #[addressOne, topic, topic] &&
  compareCase tx (some (.halt .outOfGas)) 0 #[logTwo] #[addressTwo] &&
  compareCase tx none 0 #[] #[]

#guard txs.all check

end STFSpec.Conformance.Block.ReceiptProductionControls
