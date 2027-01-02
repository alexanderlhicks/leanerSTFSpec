/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Instructions
import STFSpec.Fork.Amsterdam

/-!
# Checked context word controls

Library `EthConformance`. The guards observe complete frames, nominal faults and
sampled world values through the public checked context-word handlers. See
`STFSpec/informal/modules/EthVmInstructions.md` §4.
-/

namespace STFSpec.Conformance.Vm.Instructions.FeeWordControls
open STFSpec.Base STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

private def addr (n : Nat) := Address.ofNat n
private def hash (n : Nat) := Hash32.ofBytes32 (FixedBytes.ofNat n)

private def blockEnv : BlockEnvironment :=
  ⟨U64.ofNat 11, 13, #[hash 17, hash 19], addr 23, 29, 31,
    U256.ofNat 37, FixedBytes.ofNat 41, U64.ofNat 43, hash 47, U64.ofNat 53⟩

private def txEnv : TransactionEnvironment :=
  ⟨addr 59, addr 61, true, Bytes.ofList [0, 128, 0], U256.ofNat 67, 71, 73,
    79, 83, 89, ∅, ∅, #[], #[], some 0, some (hash 97)⟩

private inductive Instruction where
  | gasprice
  | baseFee
  | number
  | gasLimit

private def context (op : Instruction) (price value : Nat) : FrameCtx :=
  let otherValue := 2 ^ 279 + 37
  let otherPrice := 313
  let initialCosts := STFSpec.Fork.Amsterdam.gasCosts
  let (block, tx, costs) := match op with
    | .gasprice =>
      ({ blockEnv with baseFeePerGas := otherValue }, { txEnv with effectiveGasPrice := value },
        { initialCosts with opcodeGasPrice := price, opcodeBaseFee := otherPrice })
    | .baseFee =>
      ({ blockEnv with baseFeePerGas := value }, { txEnv with effectiveGasPrice := otherValue },
        { initialCosts with opcodeGasPrice := otherPrice, opcodeBaseFee := price })
    | .number =>
      ({ blockEnv with number := value, blockGasLimit := otherValue, baseFeePerGas := otherValue },
        { txEnv with effectiveGasPrice := otherValue + 1 },
        { initialCosts with
          opcodeNumber := price
          opcodeGasLimit := otherPrice
          opcodeBaseFee := otherPrice + 1
          opcodeGasPrice := otherPrice + 2 })
    | .gasLimit =>
      ({ blockEnv with number := otherValue, blockGasLimit := value, baseFeePerGas := otherValue },
        { txEnv with effectiveGasPrice := otherValue + 1 },
        { initialCosts with
          opcodeGasLimit := price
          opcodeNumber := otherPrice
          opcodeBaseFee := otherPrice + 1
          opcodeGasPrice := otherPrice + 2 })
  ⟨⟨costs, ⟨0, 7, 2 ^ 300 + 11, 13⟩, ⟨7, 0, 2 ^ 301 + 17⟩⟩,
    block, tx, addr 101, addr 103, U256.max, Bytes.ofList [255, 0, 128],
    some (addr 0), Bytes.ofList [96, 91, 255],
    validJumpDestinations (Bytes.ofList [91, 0, 91]),
    1024, by decide, true, true, false, addr 107⟩

private def world : VmWorld Id :=
  let pre : PreState Id := ⟨fun _ ↦ .ok none, fun _ _ ↦ .ok (U256.ofNat 109),
    fun _ ↦ .ok (ByteArray.mk #[0, 255, 128]), fun _ ↦ .ok (hash 113)⟩
  let block : BlockState Id :=
    ⟨pre, ⟨hash 127, hash 131, hash 137, hash 139⟩,
      (∅ : Std.ExtTreeMap Address (Option Account)).insert (addr 149) none,
      ⟨157, ∅, ∅⟩, ∅, ⟨163, ∅, ∅⟩, ∅, ∅, ∅, ∅, ∅, ∅,
      some (2 ^ 290 + 167)⟩
  let rev : TxRevertible :=
    ⟨∅, ⟨173, ∅, ∅⟩, ∅, ⟨179, ∅, ∅⟩, ∅, ∅, ∅,
      (∅ : Std.ExtTreeMap (Address × Bytes32) U256).insert
        (addr 181, FixedBytes.ofNat 191) (U256.ofNat 193)⟩
  let obs : TxObs :=
    ⟨(∅ : Std.HashSet Address).insert (addr 197), ∅, ∅,
      (∅ : Std.HashSet Address).insert (addr 199)⟩
  ⟨⟨block, rev, obs⟩⟩

private def expanded : Memory := Memory.empty.expand 32 (by decide)

private theorem expanded_size : expanded.size = 32 := by
  rw [← Memory.length_toBytes, expanded, Memory.toBytes_expand, Memory.toBytes_empty]
  rfl

private def memory : Memory := expanded.write 2 (Bytes.ofList [0, 128, 255, 1]) (by
  right
  rw [expanded_size]
  decide)

private def frame (pc gas : Nat) (stack : Stack) : Frame :=
  let entry : Log := ⟨addr 256, #[hash 256, hash 1, hash 256], Bytes.ofList [255, 0, 128]⟩
  ⟨pc, stack, memory, ⟨gas, 101, 2, -17, 5, 11⟩,
    .concat (.leaf [entry]) (.concat .empty (.leaf [entry])),
    (∅ : AddrSet).insert (addr 256), Bytes.ofList [0, 255, 128, 0],
    (∅ : AddrSet).insert (addr 1),
    ((∅ : SlotSet).insert (addr 1, FixedBytes.ofNat 256)).insert (addr 256, FixedBytes.ofNat 1)⟩

private def frameModel (f : Frame) :=
  (f.pc, f.stack.toList.map U256.toNat, f.memory.toBytes,
    (f.gasMeter.gasLeft, f.gasMeter.stateGasLeft, f.gasMeter.stateGasBaseline,
      f.gasMeter.refundCounter, f.gasMeter.stateGasSpilled, f.gasMeter.stateGasCommittedSpill),
    f.logs.toList.map (fun l ↦
      (l.address.toNat, l.topics.toList.map Hash32.toNat, l.data.toList)),
    f.accountsToDelete.toList.map Address.toNat, f.returnData.toList,
    f.accessedAddresses.toList.map Address.toNat,
    f.accessedStorageKeys.toList.map (fun (a, k) ↦ (a.toNat, k.toNat)))

private def worldModel (w : VmWorld Id) :=
  let tx := w.tx
  let storage := ((tx.block.preState.getStorage (addr 1) (FixedBytes.ofNat 2)).toOption).map
    U256.toNat
  (tx.block.accountOrder.next, tx.block.storageAddressOrder.next,
    tx.rev.accountOrder.next, tx.rev.storageAddressOrder.next,
    tx.block.oldestAncestorOffset, tx.block.consts.emptyCodeHash.toNat,
    storage, tx.obs.createdAccounts.contains (addr 199), tx.obs.accountReads.contains (addr 197))

private def stackOf (words : List Nat) : Option Stack :=
  words.reverse.foldlM (fun stack word ↦ (stack.push (U256.ofNat word)).toOption) Stack.empty

private inductive Outcome where
  | success
  | denied
  | full
  | conversionFault

private def runCase (op : Instruction) (price gas pc value : Nat) (input : List Nat)
    (expected : Outcome) : Bool := Id.run do
  let some inputStack := stackOf input | return false
  let incoming := frame pc gas inputStack
  let ctx := context op price value
  let handler : Handler Id := match op with
    | .gasprice => gasprice
    | .baseFee => baseFee
    | .number => number
    | .gasLimit => gasLimit
  let result := ((handler ctx incoming).run world).run
  let sameFrameAndWorld (actual desired : Frame) (retained : VmWorld Id) : Bool :=
    frameModel actual == frameModel desired && worldModel retained == worldModel world
  match result, expected with
  | .ok (.halt after .outOfGas, retained), .denied => return sameFrameAndWorld after incoming retained
  | .ok (.halt after .stackOverflow, retained), .full =>
    return sameFrameAndWorld after (frame pc (gas - price) inputStack) retained
  | .ok (.continue after, retained), .success =>
    let some desiredStack := stackOf (value :: input) | return false
    return sameFrameAndWorld after (frame (pc + 1) (gas - price) desiredStack) retained
  | .error (.u256Overflow site), .conversionFault =>
    return match op, site with
      | .gasprice, .gasPrice | .baseFee, .baseFee
      | .number, .blockNumber | .gasLimit, .blockGasLimit => true
      | _, _ => false
  | _, _ => return false

private def both (price gas fee : Nat) (input : List Nat) (expected : Outcome) : Bool :=
  let pc := 2 ^ 272 + 41
  runCase .gasprice price gas pc fee input expected && runCase .baseFee price gas pc fee input expected

private def fullWords := (List.range 1024).map (fun i ↦ 0x520000 + 0x17 * i)
private def heavy := 2 ^ 275 + 29

#guard both 2 2 0 [] .success
#guard both 2 11 (2 ^ 256 - 1) (fullWords.take 1023) .success
#guard both 2 5 (2 ^ 256 - 1) fullWords .full
#guard both 2 2 (2 ^ 256) fullWords .conversionFault
#guard both 2 5 (2 ^ 256) [] .conversionFault
#guard both 2 1 (2 ^ 256 - 1) fullWords .denied
#guard both 2 1 (2 ^ 256 + 79) fullWords .denied
#guard both 0 0 (2 ^ 256) [0, 255] .conversionFault
#guard both 0 0 0x8100 [0, 255] .success
#guard both heavy heavy 0x8100 [1, 3] .success
#guard both heavy (heavy - 1) 0 [5, 7] .denied

private def blockWords (price gas value : Nat) (input : List Nat) (expected : Outcome) : Bool :=
  let pc := 2 ^ 272 + 41
  runCase .number price gas pc value input expected &&
    runCase .gasLimit price gas pc value input expected

#guard blockWords 2 2 0 [] .success
#guard blockWords 13 29 (2 ^ 64 - 1) [0, 123, 255] .success
#guard blockWords 11 19 (2 ^ 256 - 1) (fullWords.take 1023) .success
#guard blockWords 3 19 (2 ^ 256 - 1) fullWords .full
#guard blockWords 17 17 (2 ^ 256) fullWords .conversionFault
#guard blockWords 7 11 (2 ^ 256 + 79) [] .conversionFault
#guard blockWords 15 14 (2 ^ 256 - 1) fullWords .denied
#guard blockWords 23 22 (2 ^ 256 + 79) fullWords .denied
#guard blockWords 0 0 (2 ^ 256) [0, 255] .conversionFault
#guard blockWords 0 0 0x8100 [0, 255] .success
#guard blockWords heavy heavy 0x8100 [1, 3] .success
#guard blockWords heavy (heavy - 1) 0 [5, 7] .denied

private def numberType {m : Type → Type} [Monad m] : Handler m := number
private def gasLimitType {m : Type → Type} [Monad m] : Handler m := gasLimit

private def gaspriceType {m : Type → Type} [Monad m] : Handler m := gasprice
private def baseFeeType {m : Type → Type} [Monad m] : Handler m := baseFee

private def blobContext (price factor excess denominator : Nat) : FrameCtx :=
  let base := context .baseFee 313 (2 ^ 280 + 61)
  { base with
    blockEnv.excessBlobGas := U64.ofNat excess
    config.costs.opcodeBlobBaseFee := price
    config.costs.blobMinGasPrice := factor
    config.costs.blobBaseFeeUpdateFraction := denominator }

private inductive BlobOutcome where
  | success (value : Nat)
  | denied
  | full
  | zeroDenominator
  | conversionFault

private def runBlobCase (price gas factor excess denominator : Nat) (input : List Nat)
    (expected : BlobOutcome) : Bool := Id.run do
  let some inputStack := stackOf input | return false
  let pc := 2 ^ 272 + 41
  let incoming := frame pc gas inputStack
  let ctx := blobContext price factor excess denominator
  let result := ((blobBaseFee ctx incoming).run world).run
  let sameFrameAndWorld (actual desired : Frame) (retained : VmWorld Id) : Bool :=
    frameModel actual == frameModel desired && worldModel retained == worldModel world
  match result, expected with
  | .ok (.halt after .outOfGas, retained), .denied => return sameFrameAndWorld after incoming retained
  | .ok (.halt after .stackOverflow, retained), .full =>
    return sameFrameAndWorld after (frame pc (gas - price) inputStack) retained
  | .ok (.continue after, retained), .success value =>
    let some desiredStack := stackOf (value :: input) | return false
    return sameFrameAndWorld after (frame (pc + 1) (gas - price) desiredStack) retained
  | .error .blobBaseFeeDenominatorZero, .zeroDenominator => return true
  | .error (.u256Overflow .blobBaseFee), .conversionFault => return true
  | _, _ => return false

private def forkFraction := 11684671
private def fittingExcess := 2073394370
private def overflowingExcess := 2073394371
private def fittingPrice :=
  115792085157819435616670057335491363320393331960321608070891430301789171348051

#guard runBlobCase 2 1 1 overflowingExcess 0 fullWords .denied
#guard runBlobCase 2 1 1 (2 ^ 64 - 1) 1 fullWords .denied
#guard runBlobCase 2 2 1 overflowingExcess 0 fullWords .zeroDenominator
#guard runBlobCase 2 2 0 0 0 [19] .zeroDenominator
#guard runBlobCase 0 0 0 0 0 fullWords .zeroDenominator
#guard runBlobCase 2 2 1 0 forkFraction fullWords .full
#guard runBlobCase 2 2 1 fittingExcess forkFraction [19] (.success fittingPrice)
#guard runBlobCase 2 2 1 overflowingExcess forkFraction fullWords .conversionFault
#guard runBlobCase 2 2 1 (2 ^ 64 - 1) 1 fullWords .conversionFault
#guard runBlobCase 0 0 5 0 forkFraction [19] (.success 5)
#guard runBlobCase 17 42 13 0 149 (fullWords.take 1023) (.success 13)
#guard runBlobCase 3 19 1 fittingExcess forkFraction fullWords .full
#guard runBlobCase 11 19 0 (2 ^ 64 - 1) 1 [] (.success 0)

private def blobBaseFeeType {m : Type → Type} [Monad m] : Handler m := blobBaseFee

end STFSpec.Conformance.Vm.Instructions.FeeWordControls
