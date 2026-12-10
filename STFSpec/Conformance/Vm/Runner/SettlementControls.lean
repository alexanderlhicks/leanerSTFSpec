/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Runner.Settlement

/-!
# Non-top settlement controls

Library `EthConformance`. Check complete result, snapshot and effect
projections for all three terminal outcomes.
-/

namespace STFSpec.Conformance.Vm.Runner.SettlementControls
open STFSpec.Base STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

private def observe {σ : Type} (saved : TxRevertible) (raw : FrameResult)
    (zero : raw.frame.gasMeter.stateGasCommittedSpill = 0)
    (world : VmWorld (StateT σ Id)) (effect : σ) :
    Except VmFault (FrameResult × VmWorld (StateT σ Id)) × σ :=
  let (result, retained) := (((Internal.settleNonTop saved raw zero).run world).run).run effect
  (result.map (fun (r, reached) => (r.val, reached)), retained)

private theorem stop_exact {σ : Type} (saved : TxRevertible) (f : Frame) (output : Bytes)
    (zero : f.gasMeter.stateGasCommittedSpill = 0)
    (world : VmWorld (StateT σ Id)) (effect : σ) :
    observe saved ⟨f, output, none⟩ zero world effect =
      (.ok (⟨f, output, none⟩, world), effect) := rfl

private theorem revert_exact {σ : Type} (saved : TxRevertible) (f : Frame) (output : Bytes)
    (zero : f.gasMeter.stateGasCommittedSpill = 0)
    (world : VmWorld (StateT σ Id)) (effect : σ) :
    observe saved ⟨f, output, some .revert⟩ zero world effect =
      (.ok (⟨{f with gasMeter := {
          f.gasMeter with
          gasLeft := f.gasMeter.gasLeft + f.gasMeter.stateGasSpilled
          stateGasLeft := f.gasMeter.stateGasBaseline
          refundCounter := 0
          stateGasSpilled := 0}}, output, some .revert⟩,
        {world with tx := {world.tx with rev := saved}}), effect) := rfl

private theorem halt_exact {σ : Type} (saved : TxRevertible) (f : Frame) (output : Bytes)
    (cause : ExceptionalHalt) (zero : f.gasMeter.stateGasCommittedSpill = 0)
    (world : VmWorld (StateT σ Id)) (effect : σ) :
    observe saved ⟨f, output, some (.halt cause)⟩ zero world effect =
      (.ok (⟨{f with gasMeter := {
          f.gasMeter with
          gasLeft := 0
          stateGasLeft := f.gasMeter.stateGasBaseline
          refundCounter := 0
          stateGasSpilled := 0}}, Bytes.empty, some (.halt cause)⟩,
        {world with tx := {world.tx with rev := saved}}), effect) := rfl

private abbrev Trace := StateT (List Nat) Id

private def constants : HashConsts :=
  let hash := Hash32.ofBytes32 (FixedBytes.ofNat 22)
  ⟨hash,hash,hash,hash⟩

private def provider : PreState Trace where
  getAccount? := fun _ => do
    modify (· ++ [1])
    pure (.ok none)
  getStorage := fun _ _ => do
    modify (· ++ [2])
    pure (.ok U256.zero)
  getCode := fun _ => do
    modify (· ++ [3])
    pure (.ok ByteArray.empty)
  stateRoot := fun _ => do
    modify (· ++ [4])
    pure (.ok constants.emptyTrieRoot)

private def oldAddr := Address.ofNat 71
private def readAddr := Address.ofNat 92
private def blockAddr := Address.ofNat 193
private def account (nonce : Nat) : Account :=
  ⟨nonce,U256.ofNat 17,constants.emptyCodeHash⟩

private def opening : TxState Trace :=
  let tx := TxState.new (BlockState.new provider constants)
  {tx with rev := {tx.rev with
    accountWrites := tx.rev.accountWrites.insert oldAddr (some (account 4))
    accountOrder := tx.rev.accountOrder.record oldAddr}}

private def reached : VmWorld Trace :=
  ⟨{opening with
    block.accountWrites := opening.block.accountWrites.insert blockAddr (some (account 7))
    obs.accountReads := opening.obs.accountReads.insert readAddr
    rev.accountWrites := opening.rev.accountWrites.insert readAddr (some (account 9))
    rev.accountOrder := opening.rev.accountOrder.record readAddr}⟩

private def entryMeter : GasMeter := ⟨19,23,31,-3,5,0⟩

private def exampleFrame : Frame :=
  let log : Log := ⟨oldAddr,#[],Bytes.ofList [102]⟩
  ⟨3, (Stack.empty.push (U256.ofNat 42)).toOption.getD Stack.empty,
    Memory.empty.expand 32 (by decide), entryMeter, .leaf [log],
    (∅ : AddrSet).insert oldAddr, Bytes.ofList [99,88],
    (∅ : AddrSet).insert readAddr, ∅⟩

private def rawOutput := Bytes.ofList [4,5,6]

private def meterView (g : GasMeter) :=
  (g.gasLeft,g.stateGasLeft,g.stateGasBaseline,g.refundCounter,
    g.stateGasSpilled,g.stateGasCommittedSpill)

private def scenario (error : Option FrameError) (holds : Option FrameError → Bool)
    (gas : GasMeter) (output : Bytes) : Bool :=
  match (((Internal.settleNonTop (copyTxState opening)
      ⟨exampleFrame,rawOutput,error⟩ rfl).run reached).run).run [100] with
  | (.ok (done,world),effect) =>
    let returned := done.val.frame
    let model := done.val.toChildOutcome done.property
    let reads := world.tx.obs.accountReads.contains readAddr
    let failed := error.isSome
    effect == [100] && holds model.error &&
    meterView returned.gasMeter == meterView gas && model.output.toList == output.toList &&
    returned.pc == 3 && returned.returnData.toList == [99,88] &&
    returned.stack.toList.map U256.toNat == [42] && returned.memory.toBytes.length == 32 &&
    returned.logs.toList.length == 1 && returned.accountsToDelete.contains oldAddr &&
    returned.accessedAddresses.contains readAddr &&
    (world.tx.block.accountWrites[blockAddr]?).isSome && reads &&
    world.tx.rev.accountOrder.toList == (if failed then [oldAddr] else [oldAddr,readAddr]) &&
    (world.tx.rev.accountWrites[oldAddr]?).isSome &&
    (world.tx.rev.accountWrites[readAddr]?).isSome == !failed
  | _ => false

#guard scenario none Option.isNone entryMeter rawOutput
#guard scenario (some .revert) (fun | some .revert => true | _ => false)
  ⟨24,31,31,0,0,0⟩ rawOutput
#guard scenario (some (.halt .outOfGas)) (fun | some (.halt .outOfGas) => true | _ => false)
  ⟨0,31,31,0,0,0⟩ Bytes.empty
#guard scenario (some (.halt (.invalidOpcode 0xfe)))
  (fun | some (.halt (.invalidOpcode b)) => b == 0xfe | _ => false)
  ⟨0,31,31,0,0,0⟩ Bytes.empty

end STFSpec.Conformance.Vm.Runner.SettlementControls
