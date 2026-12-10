/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.AccountEmptiness
import STFSpec.Vm.Instructions.Handler
import STFSpec.State.AccountDefault
import STFSpec.State.EtherUpdates
import STFSpec.Vm.Core.Context
import STFSpec.Vm.Core.StateLift
import STFSpec.Vm.Core.TransferLog
import STFSpec.Vm.Instructions.StepResult

/-!
# SELFDESTRUCT

Library `EthVmInstructions`. Spec guidance: `STFSpec/informal/modules/EthVmInstructions.md` §2.7.
-/

namespace STFSpec.Vm.Instructions

open STFSpec.Base STFSpec.State STFSpec.Vm.Core

private def recordSweep (ctx : FrameCtx) (paid : Frame) (beneficiary : Address)
    (amount : U256) (topic : Hash32) (created : Bool) : Frame :=
  let logged :=
    if beneficiary = ctx.currentTarget then paid
    else emitTransferLog paid ctx.systemAddress topic ctx.currentTarget beneficiary amount
  if created then { logged with accountsToDelete := logged.accountsToDelete.insert ctx.currentTarget }
  else logged

private theorem logKeepsMeterAndPc (ctx : FrameCtx) (paid : Frame) (beneficiary : Address)
    (amount : U256) (topic : Hash32) :
    let logged := if beneficiary = ctx.currentTarget then paid
      else emitTransferLog paid ctx.systemAddress topic ctx.currentTarget beneficiary amount
    logged.gasMeter = paid.gasMeter ∧ logged.pc = paid.pc := by
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · by_cases zero : amount = U256.zero
    · rw [zero, emitTransferLog_zero]
      exact ⟨rfl, rfl⟩
    · rw [emitTransferLog_of_ne_zero _ _ _ _ _ _ zero]
      exact ⟨rfl, rfl⟩

private theorem recordSweepMeterAndPc (ctx : FrameCtx) (paid : Frame) (beneficiary : Address)
    (amount : U256) (topic : Hash32) (created : Bool) :
    (recordSweep ctx paid beneficiary amount topic created).gasMeter = paid.gasMeter ∧
    (recordSweep ctx paid beneficiary amount topic created).pc = paid.pc := by
  have inherited := logKeepsMeterAndPc ctx paid beneficiary amount topic
  cases created <;> exact inherited

private def afterPaid {m : Type → Type} [Monad m] (ctx : FrameCtx) (paid : Frame)
    (beneficiary : Address) : VmM m (StepResult ctx) :=
  fun world => ExceptT.mk do
    let queried ← ((liftState (getAccount ctx.currentTarget)).run world).run
    match queried with
    | .error fault => pure (.error fault)
    | .ok (origin, observed) =>
      let moved ← ((liftState (moveEther ctx.currentTarget beneficiary origin.balance)).run observed).run
      pure (moved.map fun (_, reached) =>
        let final := recordSweep ctx paid beneficiary origin.balance reached.tx.block.consts.transferTopic
          (reached.tx.obs.createdAccounts.contains ctx.currentTarget)
        (.stop final Bytes.empty, reached))

private theorem afterPaid_run {m : Type → Type} [Monad m] (ctx : FrameCtx) (paid : Frame)
    (beneficiary : Address) (world : VmWorld m) :
    ((afterPaid ctx paid beneficiary).run world).run = (do
      let queried ← ((liftState (getAccount ctx.currentTarget)).run world).run
      match queried with
      | .error fault => pure (.error fault)
      | .ok (origin, observed) =>
        let moved ← ((liftState (moveEther ctx.currentTarget beneficiary origin.balance)).run observed).run
        pure (moved.map fun (_, reached) =>
          let final := recordSweep ctx paid beneficiary origin.balance reached.tx.block.consts.transferTopic
            (reached.tx.obs.createdAccounts.contains ctx.currentTarget)
          (.stop final Bytes.empty, reached))) := rfl

private theorem afterPaid_id (ctx : FrameCtx) (paid : Frame) (beneficiary : Address)
    (world : VmWorld Id) :
    ((afterPaid ctx paid beneficiary).run world).run =
      (match ((liftState (getAccount ctx.currentTarget)).run world).run with
      | .error fault => .error fault
      | .ok (origin, observed) =>
        match ((liftState (moveEther ctx.currentTarget beneficiary origin.balance)).run observed).run with
        | .error fault => .error fault
        | .ok (_, reached) =>
          let final := recordSweep ctx paid beneficiary origin.balance reached.tx.block.consts.transferTopic
            (reached.tx.obs.createdAccounts.contains ctx.currentTarget)
          .ok (.stop final Bytes.empty, reached)) := by
  rw [afterPaid_run]
  cases queried : ((liftState (getAccount ctx.currentTarget)).run world).run with
  | error fault => rfl
  | ok pair =>
    rcases pair with ⟨origin, observed⟩
    change (((liftState (moveEther ctx.currentTarget beneficiary origin.balance)).run observed).run).map _ =
      (match ((liftState (moveEther ctx.currentTarget beneficiary origin.balance)).run observed).run with
      | .error fault => .error fault
      | .ok (_, reached) =>
        let final := recordSweep ctx paid beneficiary origin.balance reached.tx.block.consts.transferTopic
          (reached.tx.obs.createdAccounts.contains ctx.currentTarget)
        .ok (StepResult.stop (ctx := ctx) final Bytes.empty, reached))
    cases ((liftState (moveEther ctx.currentTarget beneficiary origin.balance)).run observed).run <;> rfl

private theorem afterPaidStops (ctx : FrameCtx) (paid : Frame) (beneficiary : Address)
    (world reached : VmWorld Id) (result : StepResult ctx)
    (ran : ((afterPaid ctx paid beneficiary).run world).run = .ok (result, reached)) :
    ∃ final, result = .stop final Bytes.empty ∧ final.gasMeter = paid.gasMeter ∧ final.pc = paid.pc := by
  rw [afterPaid_id] at ran
  cases queried : ((liftState (getAccount ctx.currentTarget)).run world).run with
  | error fault => simp only [queried, reduceCtorEq] at ran
  | ok pair =>
    rcases pair with ⟨origin, observed⟩
    simp only [queried] at ran
    cases moved : ((liftState (moveEther ctx.currentTarget beneficiary origin.balance)).run observed).run with
    | error fault => simp only [moved, reduceCtorEq] at ran
    | ok pair =>
      rcases pair with ⟨_, finalWorld⟩
      simp only [moved] at ran
      exact ⟨_, (Prod.mk.inj (Except.ok.inj ran)).1.symm, recordSweepMeterAndPc _ _ _ _ _ _⟩

private def Ran {α : Type} (action : VmM Id α) (before : VmWorld Id)
    (value : α) (after : VmWorld Id) : Prop := ((action.run before).run) = .ok (value, after)

private theorem bindRan {α β : Type} (action : VmM Id α) (next : α → VmM Id β)
    (before after : VmWorld Id) (value : β) :
    Ran (action >>= next) before value after ↔
      ∃ (mid : α) (world : VmWorld Id), Ran action before mid world ∧ Ran (next mid) world value after := by
  have run : (((action >>= next).run before).run) =
      match (action.run before).run with
      | .error fault => .error fault
      | .ok (v, world) => ((next v).run world).run := by
    simp only [StateT.run_bind, ExceptT.run_bind]
    cases (action.run before).run <;> rfl
  unfold Ran
  rw [run]
  cases (action.run before).run with
  | error fault => simp
  | ok pair =>
    rcases pair with ⟨mid, world⟩
    constructor
    · intro h
      exact ⟨mid, world, rfl, h⟩
    · rintro ⟨v, w, h, done⟩
      cases Except.ok.inj h
      exact done

private theorem pureRan {α : Type} (value answer : α) (before after : VmWorld Id)
    (h : Ran (pure value) before answer after) : after = before ∧ answer = value := by
  change Except.ok (value, before) = Except.ok (answer, after) at h
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

private def requiresCreation {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (beneficiary : Address) : VmM m Bool := do
  let alive ← liftState (isAccountAlive beneficiary)
  if alive then pure false else do
    let emitter ← liftState (getAccount ctx.currentTarget)
    pure (decide (emitter.balance ≠ U256.zero))

private def payAndSweep {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (beneficiary : Address) (execution state : Nat) : VmM m (StepResult ctx) :=
  match chargeGas frame.gasMeter execution with
  | .error fault => pure (.halt frame fault)
  | .ok execMeter =>
    match chargeStateGas execMeter state with
    | .error fault => pure (.halt {frame with gasMeter := execMeter} fault)
    | .ok stateMeter => afterPaid ctx {frame with gasMeter := stateMeter} beneficiary

private def completeQuote {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (beneficiary : Address) (base writeSeed newAccount : Nat) : VmM m (StepResult ctx) := do
  let create ← requiresCreation ctx beneficiary
  let write := if create then ctx.config.costs.accountWrite else writeSeed
  let state := if create then newAccount else 0
  payAndSweep ctx frame beneficiary (base + write) state

private def afterPop {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (beneficiary : Address) (writeSeed newAccount : Nat) : VmM m (StepResult ctx) :=
  let cold := !frame.accessedAddresses.contains beneficiary
  let amount := ctx.config.costs.opcodeSelfDestructBase + if cold then ctx.config.costs.coldAccountAccess else 0
  match checkGas frame.gasMeter amount with
  | .error fault => pure (.halt frame fault)
  | .ok () =>
    let warmed := if cold then {frame with accessedAddresses := frame.accessedAddresses.insert beneficiary}
      else frame
    completeQuote ctx warmed beneficiary amount writeSeed newAccount

/-- Check affordability, price the reached sweep, pay execution and state gas,
and transfer the balance. EELS
`src/ethereum/forks/amsterdam/vm/instructions/system.py:706–778` at the pin. -/
def selfdestruct {m : Type → Type} [Monad m] : Handler m :=
  fun ctx frame =>
  if ctx.isStatic then pure (.halt frame .writeInStaticContext)
  else
    match frame.stack.pop with
    | .error fault => pure (.halt frame fault)
    | .ok (operand, stack) =>
      afterPop ctx {frame with stack} (Address.ofU256Masked operand)
        ctx.config.costs.zero ctx.config.stateCosts.newAccount

private def KeepsFunding (before after : GasMeter) : Prop :=
  after.stateGasCommittedSpill = before.stateGasCommittedSpill ∧ after.phi ≤ before.phi

private theorem KeepsFunding.refl (meter : GasMeter) : KeepsFunding meter meter :=
  ⟨rfl, Nat.le_refl _⟩

private theorem KeepsFunding.trans {before middle after : GasMeter}
    (first : KeepsFunding before middle) (second : KeepsFunding middle after) :
    KeepsFunding before after :=
  ⟨second.1.trans first.1, Nat.le_trans second.2 first.2⟩

private theorem execRetainsFunding (before after : GasMeter) (amount : Nat)
    (charged : chargeGas before amount = .ok after) : KeepsFunding before after := by
  have potential := chargeGas_phi before amount after charged
  have bounded : after.phi ≤ before.phi := by omega
  refine ⟨?_, bounded⟩
  by_cases available : amount ≤ before.gasLeft
  · rw [chargeGas_of_le _ _ available] at charged
    cases charged
    rfl
  · have denied := (chargeGas_eq_error_iff before amount .outOfGas).2
      ⟨Nat.lt_of_not_ge available, rfl⟩
    rw [denied] at charged
    contradiction

private theorem stateRetainsFunding (before after : GasMeter) (amount : Nat)
    (charged : chargeStateGas before amount = .ok after) : KeepsFunding before after := by
  refine ⟨?_, Nat.le_of_eq (chargeStateGas_phi before amount after charged)⟩
  by_cases reservoir : amount ≤ before.stateGasLeft
  · rw [chargeStateGas_of_le _ _ reservoir] at charged
    cases charged
    rfl
  · by_cases available : amount ≤ before.stateGasLeft + before.gasLeft
    · rw [chargeStateGas_of_lt _ _ (Nat.lt_of_not_ge reservoir) available] at charged
      cases charged
      rfl
    · have denied := (chargeStateGas_eq_error_iff before amount .outOfGas).2
        ⟨Nat.lt_of_not_ge available, rfl⟩
      rw [denied] at charged
      contradiction

private def SweepTerminal {ctx : FrameCtx} (opening : GasMeter) : StepResult ctx → Prop
  | .halt frame _ | .stop frame _ => KeepsFunding opening frame.gasMeter
  | .continue _ | .revert _ _ | .call _ _ _ _ | .create _ _ _ _ => False

private theorem sweepTerminalTrans {ctx : FrameCtx} (before after : GasMeter) (result : StepResult ctx)
    (charged : KeepsFunding before after) (terminal : SweepTerminal after result) :
    SweepTerminal before result := by
  cases result with
  | halt frame fault => exact charged.trans terminal
  | stop frame output => exact charged.trans terminal
  | «continue» frame => exact terminal
  | revert frame output => exact terminal
  | call frame request depth room => exact terminal
  | create frame request depth room => exact terminal

private theorem payAndSweepTerminates (ctx : FrameCtx) (frame : Frame) (beneficiary : Address)
    (execution state : Nat) (world reached : VmWorld Id) (result : StepResult ctx)
    (run : Ran (payAndSweep ctx frame beneficiary execution state) world result reached) :
    SweepTerminal frame.gasMeter result := by
  unfold payAndSweep at run
  split at run
  · rw [(pureRan _ _ _ _ run).2]
    exact KeepsFunding.refl _
  · next execMeter execPaid =>
    have charged := execRetainsFunding frame.gasMeter execMeter execution execPaid
    split at run
    · rw [(pureRan _ _ _ _ run).2]
      exact charged
    · next stateMeter statePaid =>
      obtain ⟨final, rfl, paid, _⟩ := afterPaidStops ctx {frame with gasMeter := stateMeter}
        beneficiary world reached result run
      change final.gasMeter = stateMeter at paid
      change KeepsFunding frame.gasMeter final.gasMeter
      rw [paid]
      exact charged.trans (stateRetainsFunding execMeter stateMeter state statePaid)

private theorem completeQuoteTerminates (ctx : FrameCtx) (frame : Frame) (beneficiary : Address)
    (base writeSeed newAccount : Nat) (world reached : VmWorld Id) (result : StepResult ctx)
    (run : Ran (completeQuote ctx frame beneficiary base writeSeed newAccount) world result reached) :
    SweepTerminal frame.gasMeter result := by
  unfold completeQuote at run
  rcases (bindRan _ _ _ _ _).1 run with ⟨create, observed, _, sweep⟩
  exact payAndSweepTerminates ctx frame beneficiary _ _ observed reached result sweep

private theorem afterPopTerminates (ctx : FrameCtx) (frame : Frame) (beneficiary : Address)
    (writeSeed newAccount : Nat) (world reached : VmWorld Id) (result : StepResult ctx)
    (run : Ran (afterPop ctx frame beneficiary writeSeed newAccount) world result reached) :
    SweepTerminal frame.gasMeter result := by
  unfold afterPop at run
  dsimp only at run
  split at run
  · rw [(pureRan _ _ _ _ run).2]
    exact KeepsFunding.refl _
  · cases warm : frame.accessedAddresses.contains beneficiary
    · simp only [warm, Bool.not_false, ↓reduceIte] at run
      exact completeQuoteTerminates ctx {frame with accessedAddresses := frame.accessedAddresses.insert beneficiary}
        beneficiary _ _ _ world reached result run
    · simp only [warm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at run
      exact completeQuoteTerminates ctx frame beneficiary _ _ _ world reached result run

private theorem selfdestructTerminates (ctx : FrameCtx) (frame : Frame)
    (world reached : VmWorld Id) (result : StepResult ctx)
    (run : Ran (selfdestruct ctx frame) world result reached) :
    SweepTerminal frame.gasMeter result := by
  unfold selfdestruct at run
  split at run
  · rw [(pureRan _ _ _ _ run).2]
    exact KeepsFunding.refl _
  · cases popped : frame.stack.pop with
    | error fault =>
      simp only [popped] at run
      rw [(pureRan _ _ _ _ run).2]
      exact KeepsFunding.refl _
    | ok pair =>
      rcases pair with ⟨operand, stack⟩
      simp only [popped] at run
      exact afterPopTerminates ctx {frame with stack} (Address.ofU256Masked operand)
        ctx.config.costs.zero ctx.config.stateCosts.newAccount world reached result run

end STFSpec.Vm.Instructions
