/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.State
import STFSpec.Vm.Runner

/-!
# Top-level preparation halt controls

Check Q137 before, during and after the authorization fold's state changes.
Compare the complete output and paid set, reverted writes and retained reads.
A successful preparation retains the added authority. No frame is dispatched.
-/

namespace STFSpec.Conformance.Vm.Runner.TopPreparationControls

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

private abbrev Trace := StateT (List (Nat × Nat)) Id
private def a (v : Nat) : Address := Address.ofNat v
private def authority := a 0x3bc8287f1d872df4217283b7920d363f13cf39d8
private def delegate := a 0x000406080a0c0e10121416181a1c1e2022242628
private def sender := a 0xa011
private def marker := a 0xa113
private def block : BlockEnvironment :=
  ⟨U64.ofNat 19,30_000_000,#[],a 0xc017,201,83,U256.ofNat 250,
    FixedBytes.ofNat 0x1111111111111111111111111111111111111111111111111111111111111111,U64.zero,
    Hash32.ofBytes32
      (FixedBytes.ofNat 0x2222222222222222222222222222222222222222222222222222222222222222),
    U64.ofNat 305⟩
private def entryAuth : Authorization :=
  ⟨U256.ofNat 19,delegate,U64.zero,U8.ofNat 0,
    U256.ofNat 81551246637707783985423184508121278815148179583763798895422497215908858803222,
    U256.ofNat 36095442823987277188049709703481786362300263539912849579498584676368144168360⟩
private def emptyTable : PrecompileTable Trace where
  lookup _ := none
  addresses := ∅
  lookup_iff _ := by simp only [Option.isSome_none,Bool.false_eq_true,Std.ExtTreeSet.not_mem_empty]
  meter_law _ _ _ _ impossible := by contradiction
private def config : RunnerEnv Trace := ⟨emptyTable,STFSpec.Fork.Amsterdam.vmConfig,a 0xca16⟩
private def tx (gas : Nat) (create : Bool) : TransactionEnvironment :=
  ⟨sender,authority,create,Bytes.empty,U256.zero,gas+100000,0,gas,100000,0,∅,∅,#[],
    #[entryAuth],none,none⟩
private def code := Bytes.ofList [0x0c]
private def digest := (KeccakQuery.keccak (m := Id) code.toByteArray).run
private def world : VmWorld Trace :=
  let pro : PreState Trace :=
    { getAccount? := fun who => do
        modify (· ++ [(1,who.toNat)])
        pure (.ok (if who = delegate then some ⟨0,U256.ofNat 100,digest⟩ else none))
      getCode := fun h => do
        modify (· ++ [(2,h.toNat)])
        if h == digest then pure (.ok code.toByteArray) else pure (.error (.missing (.code h)))
      getStorage := fun _ _ => pure (.error (.missing .leaf))
      stateRoot := fun _ => pure (.error (.missing .leaf)) }
  let t := TxState.new (BlockState.new pro HashConsts.literals)
  let rev : TxRevertible := {t.rev with
    accountWrites := t.rev.accountWrites.insert marker
      (some ⟨8,U256.ofNat 37,HashConsts.literals.emptyCodeHash⟩)
    accountOrder := t.rev.accountOrder.record marker }
  let obs : TxObs := {t.obs with accountReads := t.obs.accountReads.insert (a 29)}
  ⟨{t with rev := rev, obs := obs}⟩
private def fields (g : GasMeter) : Nat × Nat × Nat × Int × Nat × Nat :=
  (g.gasLeft,g.stateGasLeft,g.stateGasBaseline,g.refundCounter,g.stateGasSpilled,
    g.stateGasCommittedSpill)

private def aEvent := (1,authority.toNat)
private def dEvent := (1,delegate.toNat)
private def cEvent := (2,digest.toNat)

private def inputPaid : AddrSet := (∅ : AddrSet).insert sender
private def morePaid : AddrSet := inputPaid.insert (a 7)

private def paidIds (paid : AddrSet) : List Nat := paid.toList.map Address.toNat

private def completeOog (output : TransactionOutput) : Bool :=
  output.gasLeft == 0 && output.refundCounter == 0 && output.logs.toList.isEmpty &&
    output.accountsToDelete.toList.isEmpty && (output.error matches some (.halt .outOfGas)) &&
    output.returnData.size == 0 && output.stateGasLeft == 100000 && output.stateGasUsed == 0

private def writesPreserved (after : VmWorld Trace) : Bool :=
  !(after.tx.rev.accountWrites[authority]?.join).isSome &&
    ((after.tx.rev.accountWrites[marker]?.join).map (fun account => account.balance.toNat)) ==
      some 37 &&
    after.tx.rev.accountOrder.next == 1 &&
    after.tx.rev.accountOrder.toList.map Address.toNat == [marker.toNat] &&
    (after.tx.rev.accountOrder.positions[marker]?) == some 0 &&
    after.tx.rev.codeWrites.toList.isEmpty

private def exactHalt (gas : Nat) (paid : AddrSet) (numReads : Nat) : Bool :=
  let action := STFSpec.Vm.Runner.Internal.prepareTopLevel config block (tx gas false) paid
  match (((action.run world).run).run [(0,13)]) with
  | (.ok (.error (output,returned),after),events) =>
    completeOog output && paidIds returned == paidIds paid && writesPreserved after &&
      after.tx.obs.accountReads.toList.map Address.toNat == [29,authority.toNat] &&
      events == [(0,13)] ++ List.replicate numReads aEvent
  | _ => false

private def admitted : Bool :=
  let action := STFSpec.Vm.Runner.Internal.prepareTopLevel config block (tx 130790 false) inputPaid
  match (((action.run world).run).run [(0,13)]) with
  | (.ok (.ok (ctx,frame,paid),reached),events) =>
    paidIds paid == [sender.toNat,authority.toNat] && ctx.code.toList == [0x0c] &&
      fields frame.gasMeter == (0,0,0,0,0,118790) &&
      (reached.tx.rev.accountWrites[authority]?.join).isSome &&
      events == [(0,13)] ++ List.replicate 4 aEvent ++ [dEvent,cEvent]
  | _ => false

private def outerFaultPreserved : Bool :=
  let action := STFSpec.Vm.Runner.Internal.prepareTopLevel config block (tx 130789 true) inputPaid
  match (((action.run world).run).run [(0,13)]) with
  | (.error .authorizationInCreation,events) => events == [(0,13)]
  | _ => false

#guard exactHalt 92599 inputPaid 2
#guard exactHalt 92600 inputPaid 3
#guard exactHalt 130789 inputPaid 4
#guard exactHalt 92600 morePaid 3
#guard admitted
#guard outerFaultPreserved

end STFSpec.Conformance.Vm.Runner.TopPreparationControls
