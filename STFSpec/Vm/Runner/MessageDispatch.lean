/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Hash.KeccakQuery
import STFSpec.State.AccountScalars
import STFSpec.State.BlockInitialization
import STFSpec.State.DestroyStorage
import STFSpec.State.MarkAccountCreated
import STFSpec.State.SetCode
import STFSpec.State.TransactionInitialization
import STFSpec.State.TransactionSnapshot
import STFSpec.Vm.Core.Jumpdest
import STFSpec.Vm.Instructions.CallChildContext
import STFSpec.Vm.Instructions.CallResume
import STFSpec.Vm.Instructions.ChildFrame
import STFSpec.Vm.Instructions.CreateChildContext
import STFSpec.Vm.Instructions.CreateResume
import STFSpec.Vm.Instructions.Dispatch
import STFSpec.Vm.Runner.Budget
import STFSpec.Vm.Runner.Environment
import STFSpec.Vm.Runner.MessageEntry
import STFSpec.Vm.Runner.RunCertifiedPrecompile
import STFSpec.Vm.Runner.RunChecked
import STFSpec.Vm.Runner.Settlement
import STFSpec.Vm.Runner.TopOutput
import STFSpec.Vm.Runner.TopPreparation

/-!
# Private message dispatch

Library `EthVmRunner`. Select a local precompile handoff after message entry.
Prepare a nested creation child before init execution. Deposit an already
settled init result and resume its held parent. Settle a top message's terminal
result against a supplied snapshot. Continue an ordinary top message through
a supplied executor and project its output. Prepare top-level init, then
settle its supplied result and deposit the code. The private recursive
scheduler composes these routes under a supplied fetch and frame budget.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` R-CALL-3, R-CRE-1/2, R-TOP-3,
R-LOOP, R-TERM and §7.
-/

namespace STFSpec.Vm.Runner.Internal
open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner
open STFSpec.Vm.Instructions
  (ChildOutcome CreateRequest StepResult childCtxOfCreate childFrame resumeAfterCreate step)

/-- Follow fetched continuations until the first frame exit or child suspension, then apply
`finish` to the remaining fuel and the boundary result. Each fetched action consumes one unit of
fuel, including the boundary action. Zero fuel returns `fuelExhausted` at the depth of `ctx`. -/
private def ordinarySegmentWith {m : Type → Type} [Monad m] [KeccakQuery m] {α : Type}
    (ctx : FrameCtx) (finish : Nat → StepResult ctx → α) :
    Nat → Frame → VmM m (Except InternalError α)
  | 0, _ => pure (.error (.fuelExhausted ctx.depth))
  | fuel + 1, frame => do
    match ← step ctx frame with
    | .continue next => ordinarySegmentWith ctx finish fuel next
    | boundary => pure (.ok (finish fuel boundary))

/-- Follow fetched continuations until the first frame exit or child suspension.
Each fetched action consumes one unit of fuel, including the boundary action.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:438–445`. -/
private def ordinarySegment {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (fuel : Nat) (frame : Frame) :
    VmM m (Except InternalError (StepResult ctx)) :=
  ordinarySegmentWith ctx (fun _ boundary ↦ boundary) fuel frame

/-- Unshared segment action used by the compatibility proof. -/
private def ordinarySegmentReference {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) : Nat → Frame → VmM m (Except InternalError (StepResult ctx))
  | 0, _ => pure (.error (.fuelExhausted ctx.depth))
  | fuel + 1, frame => do
    match ← step ctx frame with
    | .continue next => ordinarySegmentReference ctx fuel next
    | boundary => pure (.ok boundary)

/-- For every monad with `KeccakQuery`, `ordinarySegment` equals the unshared reference
action at every fuel and frame. -/
private theorem ordinarySegment_eq_reference {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (fuel : Nat) (frame : Frame) :
    ordinarySegment (m := m) ctx fuel frame = ordinarySegmentReference ctx fuel frame := by
  unfold ordinarySegment
  induction fuel generalizing frame with
  | zero => rfl
  | succ fuel ih =>
    rw [ordinarySegmentWith, ordinarySegmentReference]
    apply congrArg (fun complete ↦ step ctx frame >>= complete)
    funext result
    cases result
    · exact ih _
    all_goals rfl

/-- `ordinarySegment` that also returns the fuel left after the boundary action. -/
private def ordinarySegmentCounted {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (fuel : Nat) (frame : Frame) :
    VmM m (Except InternalError (StepResult ctx × Nat)) :=
  ordinarySegmentWith ctx (fun left result ↦ (result, left)) fuel frame

/-- On `Id`, the checked run of `ordinarySegmentWith` with fuel `fuel + 1` runs `step` once.
A VM fault of the step returns that fault. A continuation runs the segment on the next frame
with `fuel` in the reached world. Any other step result returns `finish fuel` applied to that
result, with the reached world. -/
private theorem ordinarySegmentWith_succ {α : Type} (ctx : FrameCtx)
    (finish : Nat → StepResult ctx → α) (fuel : Nat) (frame : Frame) (world : VmWorld Id) :
    runVmChecked (ordinarySegmentWith ctx finish (fuel + 1) frame) world =
      match ((step ctx frame).run world).run with
      | .error fault => .ok (.error fault)
      | .ok (.continue next, reached) =>
        runVmChecked (ordinarySegmentWith ctx finish fuel next) reached
      | .ok (boundary, reached) => .ok (.ok (finish fuel boundary, reached)) := by
  rw [runVmChecked_eq, ordinarySegmentWith, StateT.run_bind, ExceptT.run_bind]
  cases observed : ((step ctx frame).run world).run with
  | error _ => rfl
  | ok pair =>
    obtain ⟨result, reached⟩ := pair
    cases result <;> rfl

/-- On `Id`, the checked run of `ordinarySegment` with zero fuel returns the internal
failure `fuelExhausted` at the depth of `ctx`. -/
private theorem ordinarySegment_zero (ctx : FrameCtx) (frame : Frame) (world : VmWorld Id) :
    runVmChecked (ordinarySegment ctx 0 frame) world = .error (.fuelExhausted ctx.depth) := rfl

/-- On `Id`, the checked run of `ordinarySegment` with fuel `fuel + 1` runs `step` once.
A VM fault of the step returns that fault. A continuation runs the segment on the next
frame with `fuel` in the reached world. Any other step result returns that result with the
reached world. -/
private theorem ordinarySegment_succ (ctx : FrameCtx) (fuel : Nat)
    (frame : Frame) (world : VmWorld Id) :
    runVmChecked (ordinarySegment ctx (fuel + 1) frame) world =
      match ((step ctx frame).run world).run with
      | .error fault => .ok (.error fault)
      | .ok (.continue next, reached) => runVmChecked (ordinarySegment ctx fuel next) reached
      | .ok (boundary, reached) => .ok (.ok (boundary, reached)) :=
  ordinarySegmentWith_succ ctx (fun _ boundary ↦ boundary) fuel frame world

/-- On `Id`, if the checked run of `ordinarySegment` with `fuel` returns `result` without an
internal failure, then the checked run with any `larger` fuel, where `fuel ≤ larger`,
returns the same `result`. -/
private theorem ordinarySegment_completed_stable (ctx : FrameCtx) (fuel larger : Nat)
    (frame : Frame) (world : VmWorld Id) (enough : fuel ≤ larger)
    (result : Except VmFault (StepResult ctx × VmWorld Id))
    (completed : runVmChecked (ordinarySegment ctx fuel frame) world = .ok result) :
    runVmChecked (ordinarySegment ctx larger frame) world = .ok result := by
  induction fuel generalizing larger frame world with
  | zero =>
    rw [ordinarySegment_zero] at completed
    cases completed
  | succ fuel ih =>
    cases larger with
    | zero => omega
    | succ larger =>
      rw [ordinarySegment_succ] at completed ⊢
      generalize ((step ctx frame).run world).run = outcome at completed ⊢
      cases outcome with
      | error _ => exact completed
      | ok pair =>
        obtain ⟨boundary, reached⟩ := pair
        cases boundary with
        | «continue» next => exact ih larger next reached (Nat.le_of_succ_le_succ enough) completed
        | stop _ _ | revert _ _ | halt _ _ | call _ _ _ _ | create _ _ _ _ => exact completed

/-- On `Id`, if the checked run of `ordinarySegmentCounted` with `fuel` returns `result`
without an internal failure, then the run with `fuel + extra` preserves the exact VM fault or
the same indexed boundary and reached world. A boundary's residual increases by `extra`. -/
private theorem ordinarySegmentCounted_completed_extension (ctx : FrameCtx) (fuel extra : Nat)
    (frame : Frame) (world : VmWorld Id)
    (result : Except VmFault ((StepResult ctx × Nat) × VmWorld Id))
    (completed : runVmChecked (ordinarySegmentCounted ctx fuel frame) world = .ok result) :
    runVmChecked (ordinarySegmentCounted ctx (fuel + extra) frame) world =
      .ok (result.map fun ((boundary, left), reached) ↦ ((boundary, left + extra), reached)) := by
  induction fuel generalizing frame world with
  | zero =>
    change Except.error (InternalError.fuelExhausted ctx.depth) = .ok result at completed
    cases completed
  | succ fuel ih =>
    rw [Nat.succ_add, ordinarySegmentCounted, ordinarySegmentWith_succ]
    rw [ordinarySegmentCounted, ordinarySegmentWith_succ] at completed
    generalize ((step ctx frame).run world).run = outcome at completed ⊢
    cases outcome with
    | error fault =>
      change Except.ok (.error fault) = .ok result at completed
      cases completed
      rfl
    | ok observed =>
      obtain ⟨boundary, reached⟩ := observed
      cases boundary with
      | «continue» next => exact ih next reached completed
      | stop _ _ | revert _ _ | halt _ _ | call _ _ _ _ | create _ _ _ _ =>
        cases completed
        rfl

/-- On `Id`, the checked run of `ordinarySegment` never returns a continuation. A returned
step result is a frame exit or a child suspension. -/
private theorem ordinarySegment_ne_continue (ctx : FrameCtx) (fuel : Nat)
    (frame next : Frame) (world reached : VmWorld Id) :
    runVmChecked (ordinarySegment ctx fuel frame) world ≠ .ok (.ok (.continue next, reached)) := by
  induction fuel generalizing frame world with
  | zero =>
    rw [ordinarySegment_zero]
    intro impossible
    cases impossible
  | succ fuel ih =>
    rw [ordinarySegment_succ]
    cases ((step ctx frame).run world).run with
    | error _ =>
      intro impossible
      cases impossible
    | ok pair =>
      obtain ⟨boundary, after⟩ := pair
      cases boundary with
      | «continue» rest => exact ih rest after
      | stop _ _ | revert _ _ | halt _ _ | call _ _ _ _ | create _ _ _ _ =>
        intro impossible
        cases impossible

/-- The local handoff for a reached message frame. Ordinary execution keeps the
pre-transfer snapshot. A disabled hit has no result payload. -/
private inductive MessageBranch (f : Frame) where
  | loop (snapshot : TxRevertible)
  | disabled
  | ran (result : CertifiedPrecompileResult f)

private def disabledResult (f : Frame) : CertifiedPrecompileResult f :=
  ⟨⟨f, Bytes.empty, none⟩, rfl, rfl, Nat.le_refl _, trivial⟩

private theorem disabled_complete_frame (f : Frame) :
    (disabledResult f).result = ⟨f, Bytes.empty, none⟩ := rfl

private theorem disabled_non_top (f : Frame) (zero : f.gasMeter.stateGasCommittedSpill = 0) :
    ((disabledResult f).toNonTop zero).val = ⟨f, Bytes.empty, none⟩ := rfl

private theorem disabled_within_grant (f : Frame) (grant : Nat)
    (opening : f.gasMeter.phi ≤ grant) :
    (disabledResult f).result.frame.gasMeter.phi ≤ grant :=
  (disabledResult f).returned_le_grant grant opening

/-- Select by the optional code address. A miss bypasses disablement. A disabled
hit does not run code or the provider. EELS
`src/ethereum/forks/amsterdam/vm/interpreter.py:432–448`. -/
private def dispatchPrepared {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (ctx : FrameCtx) (f : Frame) (snapshot : TxRevertible) : VmM m (MessageBranch f) :=
  match ctx.codeAddress with
  | none => pure (.loop snapshot)
  | some address =>
    match hit : env.precompiles.lookup address with
    | none => pure (.loop snapshot)
    | some action =>
      if ctx.disablePrecompiles then
        pure .disabled
      else
        MessageBranch.ran <$>
          runCertifiedPrecompile env.precompiles address action hit f ctx.callData snapshot

private theorem absent_code {m : Type → Type} [Monad m] (env : RunnerEnv m) (ctx : FrameCtx)
    (f : Frame) (snap : TxRevertible) (absent : ctx.codeAddress = none) :
    dispatchPrepared env ctx f snap = pure (.loop snap) := by
  simp [dispatchPrepared, absent]

private theorem miss_keeps_loop {m : Type → Type} [Monad m] (env : RunnerEnv m) (ctx : FrameCtx)
    (f : Frame) (snap : TxRevertible) (a : Address)
    (code : ctx.codeAddress = some a) (miss : env.precompiles.lookup a = none) :
    dispatchPrepared env ctx f snap = pure (.loop snap) := by
  simp only [dispatchPrepared, code]
  split <;> simp_all

private theorem disabled_hit_no_action {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (ctx : FrameCtx) (f : Frame) (snap : TxRevertible) (a : Address) (p : PrecompileFn m)
    (code : ctx.codeAddress = some a) (hit : env.precompiles.lookup a = some p)
    (disabled : ctx.disablePrecompiles = true) :
    dispatchPrepared env ctx f snap = pure .disabled := by
  simp only [dispatchPrepared, code, disabled]
  split <;> simp_all

private theorem enabled_hit_actual {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (ctx : FrameCtx) (f : Frame) (snap : TxRevertible) (a : Address) (p : PrecompileFn m)
    (code : ctx.codeAddress = some a) (hit : env.precompiles.lookup a = some p)
    (enabled : ctx.disablePrecompiles = false) :
    dispatchPrepared env ctx f snap =
      MessageBranch.ran <$>
        runCertifiedPrecompile env.precompiles a p hit f ctx.callData snap := by
  simp only [dispatchPrepared, code, enabled]
  split <;> simp_all
  rename_i action reached
  have same : action = p := Option.some.inj (reached.symm.trans hit)
  cases same
  rfl

/-- Prepare the actual message transfer before selection. Keep the reached frame,
its world and the original snapshot. A preparation fault skips the selector.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:414–448`. -/
private def prepareAndDispatch {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (ctx : FrameCtx) (entry : Frame) : VmM m (Sigma MessageBranch) := do
  let (f, snapshot) ← prepareMessageTransfer ctx entry
  let branch ← dispatchPrepared env ctx f snapshot
  pure ⟨f, branch⟩

private theorem transfer_fault_precedes_dispatch {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : RunnerEnv m) (ctx : FrameCtx) (entry : Frame) (world : VmWorld m) (fault : VmFault)
    (blocked : ((prepareMessageTransfer ctx entry).run world).run = pure (.error fault)) :
    ((prepareAndDispatch env ctx entry).run world).run = pure (.error fault) := by
  unfold prepareAndDispatch
  rw [StateT.run_bind, ExceptT.run_bind, blocked, pure_bind]

private theorem reached_transfer_dispatch {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : RunnerEnv m) (ctx : FrameCtx) (entry f : Frame) (world reached : VmWorld m)
    (snapshot : TxRevertible)
    (prepared : ((prepareMessageTransfer ctx entry).run world).run =
      pure (.ok ((f, snapshot), reached))) :
    ((prepareAndDispatch env ctx entry).run world).run =
      (fun result : Except VmFault (MessageBranch f × VmWorld m) =>
        result.map (fun v => (⟨f, v.1⟩, v.2))) <$>
        ((dispatchPrepared env ctx f snapshot).run reached).run := by
  unfold prepareAndDispatch
  rw [StateT.run_bind, ExceptT.run_bind, prepared, pure_bind]
  simp only [StateT.run_bind, ExceptT.run_bind, StateT.run_pure, ExceptT.run_pure,
    map_eq_pure_bind]
  congr 1
  funext result
  cases result <;> rfl

private inductive RawBranch where
  | loop (snapshot : TxRevertible)
  | disabled (result : FrameResult)
  | ran (result : FrameResult)

private def MessageBranch.erase {f : Frame} : MessageBranch f → RawBranch
  | .loop snapshot => .loop snapshot
  | .disabled => .disabled (disabledResult f).result
  | .ran r => .ran r.result

/-- The raw selected action, followed by the same restore on a returned error. -/
private def rawRun {m : Type → Type} [Monad m] (f : Frame) (input : Bytes)
    (p : PrecompileFn m) (snapshot : TxRevertible) (world : VmWorld m) :
    m (Except VmFault (FrameResult × VmWorld m)) := do
  let answer ← runPrecompile p f input
  if answer.error.isSome then
    let restored ← ((liftState (m := m) (restoreTxState snapshot)).run world).run
    pure (restored.map fun returned => (answer, returned.2))
  else pure (.ok (answer, world))

private def rawDispatch {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (ctx : FrameCtx) (f : Frame) (snapshot : TxRevertible) (world : VmWorld m) :
    m (Except VmFault (RawBranch × VmWorld m)) :=
  match ctx.codeAddress with
  | none => pure (.ok (.loop snapshot, world))
  | some address =>
    match env.precompiles.lookup address with
    | none => pure (.ok (.loop snapshot, world))
    | some p => if ctx.disablePrecompiles then
        pure (.ok (.disabled ⟨f, Bytes.empty, none⟩, world))
      else (fun r : Except VmFault (FrameResult × VmWorld m) =>
        r.map fun v => (RawBranch.ran v.1, v.2)) <$> rawRun f ctx.callData p snapshot world

private theorem dispatch_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : RunnerEnv m) (ctx : FrameCtx) (f : Frame) (snapshot : TxRevertible)
    (world : VmWorld m) :
    (fun r : Except VmFault (MessageBranch f × VmWorld m) => r.map fun v => (v.1.erase, v.2)) <$>
      ((dispatchPrepared env ctx f snapshot).run world).run =
        rawDispatch env ctx f snapshot world := by
  cases code : ctx.codeAddress with
  | none =>
    simp [absent_code env ctx f snapshot code, rawDispatch, code, StateT.run_pure,
      ExceptT.run_pure, Except.map, MessageBranch.erase]
  | some address =>
    cases hit : env.precompiles.lookup address with
    | none =>
      simp [miss_keeps_loop env ctx f snapshot address code hit, rawDispatch, code, hit,
        StateT.run_pure, ExceptT.run_pure, Except.map, MessageBranch.erase]
    | some p =>
      cases off : ctx.disablePrecompiles with
      | true =>
        simp [disabled_hit_no_action env ctx f snapshot address p code hit off, rawDispatch,
          code, hit, off, StateT.run_pure, ExceptT.run_pure, Except.map, MessageBranch.erase,
          disabledResult]
      | false =>
        have localLaw :=
          runCertifiedPrecompile_erases env.precompiles address p hit f ctx.callData snapshot world
        simp only [enabled_hit_actual env ctx f snapshot address p code hit off, rawDispatch,
          code, hit, off, StateT.run_map, ExceptT.run_map, Bool.false_eq_true, ite_false]
        unfold rawRun
        rw [← localLaw]
        simp only [Functor.map_map]
        congr 1
        funext response
        cases response <;> rfl

private def rawPrepareAndDispatch {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (ctx : FrameCtx) (entry : Frame) (world : VmWorld m) :
    m (Except VmFault ((Frame × RawBranch) × VmWorld m)) := do
  let result ← ((prepareMessageTransfer ctx entry).run world).run
  match result with
  | .error fault => pure (.error fault)
  | .ok ((reached, snapshot), next) =>
    (fun r : Except VmFault (RawBranch × VmWorld m) => r.map fun v => ((reached, v.1), v.2)) <$>
      rawDispatch env ctx reached snapshot next

private theorem prepare_and_dispatch_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : RunnerEnv m) (ctx : FrameCtx) (entry : Frame) (world : VmWorld m) :
    (fun r : Except VmFault (Sigma MessageBranch × VmWorld m) =>
      r.map fun v => ((v.1.1, v.1.2.erase), v.2)) <$>
      ((prepareAndDispatch env ctx entry).run world).run =
        rawPrepareAndDispatch env ctx entry world := by
  simp only [prepareAndDispatch, rawPrepareAndDispatch, StateT.run_bind, ExceptT.run_bind,
    map_eq_pure_bind, bind_assoc]
  congr 1
  funext result
  cases result with
  | error fault => simp only [pure_bind,Except.map]
  | ok pair =>
    rcases pair with ⟨⟨reached, snapshot⟩, next⟩
    dsimp only
    rw [← dispatch_erases env ctx reached snapshot next]
    simp only [StateT.run_pure,ExceptT.run_pure,map_eq_pure_bind,bind_assoc]
    congr 1
    funext response
    cases response <;> simp only [Except.map,pure_bind] <;> rfl

private theorem reached_absent_keeps_snapshot {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : RunnerEnv m) (ctx : FrameCtx) (entry f : Frame) (world reached : VmWorld m)
    (saved : TxRevertible)
    (prepared : ((prepareMessageTransfer ctx entry).run world).run =
      pure (.ok ((f, saved), reached)))
    (absent : ctx.codeAddress = none) :
    ((prepareAndDispatch env ctx entry).run world).run =
      pure (.ok ((⟨f, .loop saved⟩ : Sigma MessageBranch), reached)) := by
  rw [reached_transfer_dispatch env ctx entry f world reached saved prepared,
    absent_code env ctx f saved absent]
  simp only [StateT.run_pure, ExceptT.run_pure, map_pure, Except.map]

private theorem reached_miss_keeps_snapshot {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : RunnerEnv m) (ctx : FrameCtx) (entry f : Frame) (world reached : VmWorld m)
    (saved : TxRevertible)
    (prepared : ((prepareMessageTransfer ctx entry).run world).run =
      pure (.ok ((f, saved), reached)))
    (address : Address) (code : ctx.codeAddress = some address)
    (miss : env.precompiles.lookup address = none) :
    ((prepareAndDispatch env ctx entry).run world).run =
      pure (.ok ((⟨f, .loop saved⟩ : Sigma MessageBranch), reached)) := by
  rw [reached_transfer_dispatch env ctx entry f world reached saved prepared,
    miss_keeps_loop env ctx f saved address code miss]
  simp only [StateT.run_pure, ExceptT.run_pure, map_pure, Except.map]

private structure PreparedMessage (opening : Frame) where
  frame : Frame
  snapshot : TxRevertible
  meter_eq : frame.gasMeter = opening.gasMeter

private def PreparedMessage.erase {opening : Frame} (prepared : PreparedMessage opening) :
    Frame × TxRevertible :=
  (prepared.frame, prepared.snapshot)

private def certifyPreparation (opening reached : Frame) (snapshot : TxRevertible) :
    PreparedMessage opening :=
  ⟨{reached with gasMeter := opening.gasMeter}, snapshot, rfl⟩

private theorem certifyPreparation_erases (opening reached : Frame) (snapshot : TxRevertible)
    (meter : reached.gasMeter = opening.gasMeter) :
    (certifyPreparation opening reached snapshot).erase = (reached, snapshot) := by
  cases reached
  simp_all [certifyPreparation, PreparedMessage.erase]

private theorem transferLog_meter (ctx : FrameCtx) (f : Frame) (topic : Hash32) :
    (emitTransferLog f ctx.systemAddress topic ctx.caller ctx.currentTarget ctx.value).gasMeter =
      f.gasMeter := by
  by_cases zero : ctx.value = U256.zero
  · rw [zero, emitTransferLog_zero]
  · rw [emitTransferLog_of_ne_zero _ _ _ _ _ _ zero]

/-- Run the existing preparation once and retain the opening meter as evidence
on its reached frame. The erasure law checks that this field is unchanged. -/
private def prepareCertified {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m (PreparedMessage opening) := fun world ↦ ExceptT.mk do
  let prepared ← ((prepareMessageTransfer ctx opening).run world).run
  pure (prepared.map fun ((reached, snapshot), next) =>
    (certifyPreparation opening reached snapshot, next))

private theorem prepareCertified_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld m) :
    (fun r : Except VmFault (PreparedMessage opening × VmWorld m) =>
      r.map fun v => (v.1.erase, v.2)) <$> ((prepareCertified ctx opening).run world).run =
      ((prepareMessageTransfer ctx opening).run world).run := by
  unfold prepareCertified prepareMessageTransfer
  simp only [StateT.run, ExceptT.run, ExceptT.mk, map_eq_pure_bind]
  split
  · simp only [bind_assoc]
    congr 1
    funext result
    rcases result with fault | ⟨⟨⟩, reached⟩
    · simp only [pure_bind, Except.map]
    · simp only [pure_bind, Except.map]
      split
      · rw [certifyPreparation_erases opening opening _ rfl]
      · rw [certifyPreparation_erases opening _ _ (transferLog_meter ctx opening _)]
  · simp only [pure_bind, Except.map, certifyPreparation_erases opening opening _ rfl]

private structure MeteredDispatch (opening : Frame) where
  reached : Frame
  meter_eq : reached.gasMeter = opening.gasMeter
  branch : MessageBranch reached

private def MeteredDispatch.erase {opening : Frame} (d : MeteredDispatch opening) :
    Sigma MessageBranch :=
  ⟨d.reached, d.branch⟩

private def prepareMeteredDispatch {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (ctx : FrameCtx) (opening : Frame) : VmM m (MeteredDispatch opening) := do
  let prepared ← prepareCertified ctx opening
  let branch ← dispatchPrepared env ctx prepared.frame prepared.snapshot
  pure ⟨prepared.frame, prepared.meter_eq, branch⟩

private theorem prepareMeteredDispatch_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : RunnerEnv m) (ctx : FrameCtx) (opening : Frame) (world : VmWorld m) :
    (fun r : Except VmFault (MeteredDispatch opening × VmWorld m) =>
      r.map fun v => (v.1.erase, v.2)) <$>
        ((prepareMeteredDispatch env ctx opening).run world).run =
      ((prepareAndDispatch env ctx opening).run world).run := by
  simp only [prepareMeteredDispatch, prepareAndDispatch, StateT.run_bind, ExceptT.run_bind,
    map_eq_pure_bind, bind_assoc]
  rw [← prepareCertified_erases ctx opening world]
  simp only [map_eq_pure_bind, bind_assoc]
  congr 1
  funext result
  rcases result with fault | ⟨⟨reached, snapshot, meter⟩, next⟩
  · simp only [pure_bind, Except.map]
  · simp only [StateT.run_pure, ExceptT.run_pure, bind_assoc, pure_bind, Except.map,
      MeteredDispatch.erase, PreparedMessage.erase]
    apply congrArg (fun continuation =>
      ((dispatchPrepared env ctx reached snapshot).run next).run >>= continuation)
    funext selected
    cases selected <;> simp only [pure_bind] <;> rfl

private def MeteredDispatch.selectedResult? {opening : Frame} (d : MeteredDispatch opening) :
    Option (CertifiedPrecompileResult d.reached) :=
  match d.branch with
  | .loop _ => none
  | .disabled => some (disabledResult d.reached)
  | .ran result => some result

/-- Only a selected precompile can finish here. The opening spill and grant
premises establish different properties of its non-top return. -/
private def MeteredDispatch.nonTopReady? {opening : Frame} (d : MeteredDispatch opening)
    (zero : opening.gasMeter.stateGasCommittedSpill = 0) (grant : Nat)
    (openingBound : opening.gasMeter.phi ≤ grant) :
    Option {r : FrameResult //
      ChildSettled r.frame r.error.isSome ∧ r.frame.gasMeter.phi ≤ grant} := do
  let result ← d.selectedResult?
  have zeroReached : d.reached.gasMeter.stateGasCommittedSpill = 0 := d.meter_eq ▸ zero
  have reachedBound : d.reached.gasMeter.phi ≤ grant := d.meter_eq ▸ openingBound
  let nonTop := result.toNonTop zeroReached
  pure ⟨nonTop.val, nonTop.property, result.returned_le_grant grant reachedBound⟩

private theorem ordinary_does_not_finish {opening : Frame} (d : MeteredDispatch opening)
    (snapshot : TxRevertible) (loop : d.branch = .loop snapshot)
    (zero : opening.gasMeter.stateGasCommittedSpill = 0) (grant : Nat)
    (openingBound : opening.gasMeter.phi ≤ grant) :
    d.nonTopReady? zero grant openingBound = none := by
  unfold MeteredDispatch.nonTopReady? MeteredDispatch.selectedResult?
  rw [loop]
  rfl

private theorem disabled_finishes_exactly {opening : Frame} (d : MeteredDispatch opening)
    (disabled : d.branch = .disabled)
    (zero : opening.gasMeter.stateGasCommittedSpill = 0) (grant : Nat)
    (openingBound : opening.gasMeter.phi ≤ grant) :
    (d.nonTopReady? zero grant openingBound).map Subtype.val =
      some ⟨d.reached, Bytes.empty, none⟩ := by
  unfold MeteredDispatch.nonTopReady? MeteredDispatch.selectedResult?
  rw [disabled]
  rfl

private theorem enabled_finishes_exactly {opening : Frame} (d : MeteredDispatch opening)
    (chosen : CertifiedPrecompileResult d.reached) (ran : d.branch = .ran chosen)
    (zero : opening.gasMeter.stateGasCommittedSpill = 0) (grant : Nat)
    (openingBound : opening.gasMeter.phi ≤ grant) :
    (d.nonTopReady? zero grant openingBound).map Subtype.val = some chosen.result := by
  unfold MeteredDispatch.nonTopReady? MeteredDispatch.selectedResult?
  rw [ran]
  rfl

/-- The top-level dispatch after preparation. `halt` holds the settled output of a typed
preparation halt and the entry paid-write set. `create` holds the context, the opening
frame and the reached paid-write set of a creation. `call` holds the same fields and the
metered selection of a message call. -/
private inductive TopDispatch
  | halt (output : TransactionOutput) (paid : AddrSet)
  | create (ctx : FrameCtx) (opening : Frame) (paid : AddrSet)
  | call (ctx : FrameCtx) (opening : Frame) (selection : MeteredDispatch opening) (paid : AddrSet)

/-- Prepare the top frame with `prepareTopLevel`, then form its dispatch. A typed
preparation halt gives `halt`. A creation gives `create` and runs nothing more. A message
call runs `prepareMeteredDispatch` on the opening frame and gives `call` with its
selection. EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:261–293`, with the call
selection of `src/ethereum/forks/amsterdam/vm/interpreter.py:414–448`. -/
private def prepareTopDispatch {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment) (paid : AddrSet) :
    VmM m TopDispatch := do
  match ← prepareTopLevel env be te paid with
  | .error (output, entryPaid) => pure (.halt output entryPaid)
  | .ok (ctx, opening, reachedPaid) =>
    if te.isCreate then
      pure (.create ctx opening reachedPaid)
    else
      let selection ← prepareMeteredDispatch env ctx opening
      pure (.call ctx opening selection reachedPaid)

/-- On `Id`, the run of `prepareTopDispatch` is this case split on the run of
`prepareTopLevel`. A VM fault propagates. A typed halt gives `halt` with its output and
entry paid-write set in the reached world. A prepared creation gives `create` in the reached
world. A prepared call runs `prepareMeteredDispatch` in the reached world. A VM fault of that
run propagates, and its selection gives `call` in the final world. -/
private theorem prepareTopDispatch_run (env : RunnerEnv Id) (be : BlockEnvironment)
    (te : TransactionEnvironment) (paid : AddrSet) (world : VmWorld Id) :
    ((prepareTopDispatch env be te paid).run world).run =
      match ((prepareTopLevel env be te paid).run world).run with
      | .error fault => .error fault
      | .ok (.error (output, entryPaid), reached) => .ok (.halt output entryPaid, reached)
      | .ok (.ok (ctx, opening, reachedPaid), reached) =>
        if te.isCreate then .ok (.create ctx opening reachedPaid, reached)
        else (((prepareMeteredDispatch env ctx opening).run reached).run).map
          (fun (selection, final) ↦ (.call ctx opening selection reachedPaid, final)) := by
  rw [prepareTopDispatch, StateT.run_bind, ExceptT.run_bind]
  generalize ((prepareTopLevel env be te paid).run world).run = prepared
  rcases prepared with fault | ⟨received, reached⟩
  · rfl
  · rcases received with ⟨output, entryPaid⟩ | ⟨ctx, opening, reachedPaid⟩
    · rfl
    · cases create : te.isCreate
      · change (StateT.run (do
            let selection ← prepareMeteredDispatch env ctx opening
            pure (TopDispatch.call ctx opening selection reachedPaid)) reached).run =
          (((prepareMeteredDispatch env ctx opening).run reached).run).map
            (fun (selection, final) ↦ (.call ctx opening selection reachedPaid, final))
        rw [StateT.run_bind, ExceptT.run_bind]
        generalize ((prepareMeteredDispatch env ctx opening).run reached).run = dispatched
        cases dispatched <;> rfl
      · rfl

/-- The opening obligation of a dispatch. A created or called frame's state gas
baseline is at most the transaction reservoir. A halt opens no frame, so its
obligation is `True`. -/
private def TopDispatch.openingBound (te : TransactionEnvironment) : TopDispatch → Prop
  | .halt .. => True
  | .create _ frame _ | .call _ frame _ _ =>
    frame.gasMeter.stateGasBaseline ≤ te.stateGasReservoir

/-- A successful concrete `prepareTopDispatch` meets `TopDispatch.openingBound`.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:261–293` at the pin. -/
private theorem topDispatch_openingBound (env : RunnerEnv Id) (be : BlockEnvironment)
    (te : TransactionEnvironment) (paid : AddrSet) (world reached : VmWorld Id)
    (dispatch : TopDispatch)
    (success : ((prepareTopDispatch env be te paid).run world).run =
      .ok (dispatch, reached)) : TopDispatch.openingBound te dispatch := by
  rw [prepareTopDispatch_run] at success
  cases prepared : ((prepareTopLevel env be te paid).run world).run with
  | error fault =>
    rw [prepared] at success
    cases success
  | ok pair =>
    rcases pair with ⟨result, post⟩
    cases result with
    | error halt =>
      rcases halt with ⟨output, entryPaid⟩
      rw [prepared] at success
      cases success
      trivial
    | ok frameFields =>
      rcases frameFields with ⟨ctx, frame, returned⟩
      have baseline := prepareTopLevel_stateGasBaseline_le_of_success env be te paid returned
        world post ctx frame prepared
      rw [prepared] at success
      dsimp only at success
      by_cases creates : te.isCreate = true
      · rw [ite_eq_left creates] at success
        cases success
        exact baseline
      · rw [ite_eq_right creates] at success
        cases selected : ((prepareMeteredDispatch env ctx frame).run post).run with
        | error fault =>
          rw [selected] at success
          cases success
        | ok pair =>
          rcases pair with ⟨selection, finalWorld⟩
          rw [selected] at success
          cases success
          exact baseline

/-- Project the selected completion, without running any part of the message
again. An ordinary handoff has no output. A selected refund fault is still
a selection. EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:295–321`. -/
private def MeteredDispatch.projectSelectedTop? {opening : Frame} (d : MeteredDispatch opening)
    (reservoir : Nat) (bound : opening.gasMeter.stateGasBaseline ≤ reservoir) :
    Option (Except VmFault TransactionOutput) := do
  let chosen ← d.selectedResult?
  have reachedBound : d.reached.gasMeter.stateGasBaseline ≤ reservoir := d.meter_eq ▸ bound
  pure (projectTopLevelOutput chosen.result reservoir (chosen.baseline ▸ reachedBound))

/-- Project the selected output from a reached concrete call dispatch.
The preparation bound comes from the same observation.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:295–321` at the pin. -/
private def reachedCallProjection (env : RunnerEnv Id) (be : BlockEnvironment)
    (te : TransactionEnvironment) (paid returned : AddrSet) (world reached : VmWorld Id)
    (ctx : FrameCtx) (frame : Frame) (selection : MeteredDispatch frame)
    (success : ((prepareTopDispatch env be te paid).run world).run =
      .ok (TopDispatch.call ctx frame selection returned, reached)) :
    Option (Except VmFault TransactionOutput) :=
  let bound := topDispatch_openingBound env be te paid world reached _ success
  selection.projectSelectedTop? te.stateGasReservoir bound

private theorem ordinary_does_not_project_top {opening : Frame} (d : MeteredDispatch opening)
    (snapshot : TxRevertible) (loop : d.branch = .loop snapshot)
    (reservoir : Nat) (bound : opening.gasMeter.stateGasBaseline ≤ reservoir) :
    d.projectSelectedTop? reservoir bound = none := by
  unfold MeteredDispatch.projectSelectedTop? MeteredDispatch.selectedResult?
  rw [loop]
  rfl

private theorem disabled_projects_exactly_top {opening : Frame} (d : MeteredDispatch opening)
    (disabled : d.branch = .disabled)
    (reservoir : Nat) (bound : opening.gasMeter.stateGasBaseline ≤ reservoir) :
    d.projectSelectedTop? reservoir bound =
      some (projectTopLevelOutput ⟨d.reached, Bytes.empty, none⟩ reservoir
        (d.meter_eq ▸ bound)) := by
  unfold MeteredDispatch.projectSelectedTop? MeteredDispatch.selectedResult?
  rw [disabled]
  rfl

private theorem enabled_projects_exactly_top {opening : Frame} (d : MeteredDispatch opening)
    (chosen : CertifiedPrecompileResult d.reached) (ran : d.branch = .ran chosen)
    (reservoir : Nat) (bound : opening.gasMeter.stateGasBaseline ≤ reservoir) :
    d.projectSelectedTop? reservoir bound =
      some (projectTopLevelOutput chosen.result reservoir
        (chosen.baseline ▸ d.meter_eq ▸ bound)) := by
  unfold MeteredDispatch.projectSelectedTop? MeteredDispatch.selectedResult?
  rw [ran]
  rfl

private structure PreparedCreation (opening : Frame) where
  outer : TxRevertible
  message : PreparedMessage opening

private def resetCreationDestination {m : Type → Type} [Monad m] (target : Address) :
    VmM m Unit := do
  liftState (destroyStorage target)
  liftState (markAccountCreated target)
  liftState (incrementNonce target)

/-- Save the outer creation snapshot, reset the context's current target, then
prepare the supplied creation frame. The transfer helper supplies the inner
snapshot. EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:339–358,414–431`
at the pin. -/
private def prepareCreationFrame {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (opening : Frame) : VmM m (PreparedCreation opening) := fun world ↦
  let outer := copyTxState world.tx
  let action := resetCreationDestination ctx.currentTarget >>= fun _ ↦
    prepareCertified ctx opening >>= fun message ↦ pure (PreparedCreation.mk outer message)
  action.run world

/-- Save the outer creation snapshot, reset the destination, then prepare the
actual child call. The transfer helper supplies the inner snapshot. -/
private def prepareCreationChild {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (parent : Frame) (request : CreateRequest)
    (depth : ctx.depth < STACK_DEPTH_LIMIT) :
    VmM m (PreparedCreation (childFrame parent request.gas request.stateGasReservoir)) :=
  prepareCreationFrame (childCtxOfCreate ctx request depth)
    (childFrame parent request.gas request.stateGasReservoir)

private def runCreationAction {m : Type → Type} {α : Type} (action : VmM m α)
    (world : VmWorld m) :
    m (Except VmFault (α × VmWorld m)) := (action.run world).run

private theorem runCreationBind {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (first : VmM m α) (next : α → VmM m β) (world : VmWorld m) :
    runCreationAction (first >>= next) world =
      (runCreationAction first world >>= fun
        | .error fault => pure (.error fault)
        | .ok (value, reached) => runCreationAction (next value) reached) := by
  simp only [runCreationAction, StateT.run_bind, ExceptT.run_bind]
  congr 1
  funext result
  cases result <;> rfl

private abbrev RawCreation := TxRevertible × (Frame × TxRevertible)

private def eraseCreationResult {m : Type → Type} {opening : Frame}
    (result : Except VmFault (PreparedCreation opening × VmWorld m)) :
    Except VmFault (RawCreation × VmWorld m) :=
  result.map fun (p, reached) => ((p.outer, p.message.erase), reached)

/-- `prepareCreationFrame` without the message certificate. -/
private def rawCreationFrame {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (entry : Frame) : VmM m RawCreation := fun world ↦
  let outer := copyTxState world.tx
  let action := resetCreationDestination ctx.currentTarget >>= fun _ ↦
    prepareMessageTransfer ctx entry >>= fun message ↦ pure (outer, message)
  action.run world

/-- `prepareCreationChild` without the message certificate. -/
private def rawCreationChild {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (parent : Frame) (request : CreateRequest)
    (depth : ctx.depth < STACK_DEPTH_LIMIT) : VmM m RawCreation :=
  rawCreationFrame (childCtxOfCreate ctx request depth)
    (childFrame parent request.gas request.stateGasReservoir)

/-- Erasing the certificate from `prepareCreationFrame` gives `rawCreationFrame`. -/
private theorem prepareCreationFrame_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (entry : Frame) (world : VmWorld m) :
    eraseCreationResult <$> runCreationAction (prepareCreationFrame ctx entry) world =
      runCreationAction (rawCreationFrame ctx entry) world := by
  let outer := copyTxState world.tx
  change eraseCreationResult <$> runCreationAction
      (resetCreationDestination ctx.currentTarget >>= fun _ ↦
        prepareCertified ctx entry >>= fun msg ↦
          pure (PreparedCreation.mk outer msg)) world =
    runCreationAction (resetCreationDestination ctx.currentTarget >>= fun _ ↦
      prepareMessageTransfer ctx entry >>= fun msg ↦ pure (outer, msg)) world
  rw [runCreationBind, runCreationBind]
  simp only [map_eq_pure_bind, bind_assoc]
  congr 1
  funext resetResult
  rcases resetResult with failure | ⟨⟨⟩, reset⟩
  · simp only [pure_bind, eraseCreationResult, Except.map]
  · dsimp only
    rw [runCreationBind, runCreationBind]
    let eraseMessage := fun r : Except VmFault (PreparedMessage entry × VmWorld m) ↦
      r.map fun v ↦ (v.1.erase, v.2)
    have erased : eraseMessage <$> runCreationAction (prepareCertified ctx entry) reset =
        runCreationAction (prepareMessageTransfer ctx entry) reset :=
      prepareCertified_erases ctx entry reset
    rw [← erased]
    simp only [map_eq_pure_bind, bind_assoc]
    congr 1
    funext transferResult
    rcases transferResult with failure | ⟨prepared, reached⟩ <;>
      simp only [eraseMessage, runCreationAction, StateT.run_pure, ExceptT.run_pure,
        pure_bind, eraseCreationResult, Except.map]

/-- Erasing the certificate from `prepareCreationChild` gives `rawCreationChild`. -/
private theorem prepareCreationChild_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (parent : Frame) (request : CreateRequest)
    (depth : ctx.depth < STACK_DEPTH_LIMIT) (world : VmWorld m) :
    eraseCreationResult <$>
        runCreationAction (prepareCreationChild ctx parent request depth) world =
      runCreationAction (rawCreationChild ctx parent request depth) world :=
  prepareCreationFrame_erases (childCtxOfCreate ctx request depth)
    (childFrame parent request.gas request.stateGasReservoir) world

private theorem resetCreationDestination_receipts (target : Address) (before reset : VmWorld Id)
    (ran : runCreationAction (resetCreationDestination target) before = .ok ((), reset)) :
    ∃ cleared marked : VmWorld Id,
      runCreationAction (liftState (destroyStorage target)) before = .ok ((), cleared) ∧
      runCreationAction (liftState (markAccountCreated target)) cleared = .ok ((), marked) ∧
      runCreationAction (liftState (incrementNonce target)) marked = .ok ((), reset) := by
  unfold resetCreationDestination at ran
  rw [runCreationBind] at ran
  cases h₁ : runCreationAction (liftState (destroyStorage target)) before with
  | error fault => rw [h₁] at ran; cases ran
  | ok pair =>
    obtain ⟨⟨⟩, cleared⟩ := pair
    rw [h₁] at ran
    change runCreationAction (liftState (markAccountCreated target) >>= fun _ =>
      liftState (incrementNonce target)) cleared = .ok ((), reset) at ran
    rw [runCreationBind] at ran
    cases h₂ : runCreationAction (liftState (markAccountCreated target)) cleared with
    | error fault => rw [h₂] at ran; cases ran
    | ok pair =>
      obtain ⟨⟨⟩, marked⟩ := pair
      rw [h₂] at ran
      exact ⟨cleared, marked, rfl, h₂, ran⟩

private theorem creationTransfer_snapshot (ctx : FrameCtx) (entry prepared : Frame)
    (before reached : VmWorld Id) (saved : TxRevertible)
    (ran : runCreationAction (prepareMessageTransfer ctx entry) before =
      .ok ((prepared, saved), reached)) : saved = copyTxState before.tx := by
  unfold runCreationAction prepareMessageTransfer at ran
  simp only [StateT.run, ExceptT.run, ExceptT.mk] at ran
  split at ran
  · have idBind {α β : Type} (value : Id α) (next : α → Id β) :
        (value >>= next) = next value := rfl
    simp only [idBind] at ran
    split at ran
    · contradiction
    · exact (Prod.mk.inj (Prod.mk.inj (Except.ok.inj ran)).1).2.symm
  · have h := Prod.mk.inj (Except.ok.inj ran)
    exact (Prod.mk.inj h.1).2.symm

private theorem prepareCreationChild_observed (ctx : FrameCtx) (parent : Frame)
    (request : CreateRequest) (depth : ctx.depth < STACK_DEPTH_LIMIT)
    (before reached : VmWorld Id)
    (p : PreparedCreation (childFrame parent request.gas request.stateGasReservoir))
    (ran : runCreationAction (prepareCreationChild ctx parent request depth) before =
      .ok (p, reached)) :
    ∃ cleared marked reset : VmWorld Id,
      p.outer = copyTxState before.tx ∧ p.message.snapshot = copyTxState reset.tx ∧
      runCreationAction (liftState (destroyStorage request.contractAddress)) before =
        .ok ((), cleared) ∧
      runCreationAction (liftState (markAccountCreated request.contractAddress)) cleared =
        .ok ((), marked) ∧
      runCreationAction (liftState (incrementNonce request.contractAddress)) marked =
        .ok ((), reset) ∧
      runCreationAction (prepareMessageTransfer (childCtxOfCreate ctx request depth)
        (childFrame parent request.gas request.stateGasReservoir)) reset =
        .ok ((p.message.frame, p.message.snapshot), reached) := by
  have erased := prepareCreationChild_erases (m := Id) ctx parent request depth before
  rw [ran] at erased
  change Except.ok ((p.outer, (p.message.frame, p.message.snapshot)), reached) = _ at erased
  let childCtx := childCtxOfCreate ctx request depth
  let entry := childFrame parent request.gas request.stateGasReservoir
  change _ = runCreationAction (resetCreationDestination request.contractAddress >>= fun _ =>
    prepareMessageTransfer childCtx entry >>= fun msg => pure (copyTxState before.tx, msg))
    before at erased
  rw [runCreationBind] at erased
  cases hReset : runCreationAction (resetCreationDestination request.contractAddress) before with
  | error fault => rw [hReset] at erased; cases erased
  | ok pair =>
    obtain ⟨⟨⟩, reset⟩ := pair
    rw [hReset] at erased
    change _ = runCreationAction (prepareMessageTransfer childCtx entry >>= fun msg =>
      pure (copyTxState before.tx, msg)) reset at erased
    rw [runCreationBind] at erased
    cases hTransfer : runCreationAction (prepareMessageTransfer childCtx entry) reset with
    | error fault => rw [hTransfer] at erased; cases erased
    | ok pair =>
      obtain ⟨⟨frame, inner⟩, after⟩ := pair
      rw [hTransfer] at erased
      change Except.ok ((p.outer, (p.message.frame, p.message.snapshot)), reached) =
        Except.ok ((copyTxState before.tx, (frame, inner)), after) at erased
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Except.ok.inj erased)
      obtain ⟨saved, same⟩ := Prod.mk.inj same
      obtain ⟨sameFrame, sameInner⟩ := Prod.mk.inj same
      obtain ⟨cleared, marked, first, second, third⟩ :=
        resetCreationDestination_receipts _ _ _ hReset
      exact ⟨cleared, marked, reset, saved,
        sameInner.trans (creationTransfer_snapshot _ _ _ _ _ _ hTransfer), first, second, third,
        by rw [sameFrame, sameInner]; exact hTransfer⟩

private theorem creationMark_exact (target : Address) (before reached : VmWorld Id)
    (marked : runCreationAction (liftState (markAccountCreated target)) before =
      .ok ((), reached)) :
    reached.tx.obs.createdAccounts = before.tx.obs.createdAccounts.insert target ∧
      copyTxState reached.tx = copyTxState before.tx := by
  cases marked
  exact ⟨rfl, rfl⟩

private theorem prepareCreationChild_fault (ctx : FrameCtx) (parent : Frame)
    (request : CreateRequest) (depth : ctx.depth < STACK_DEPTH_LIMIT) (before : VmWorld Id)
    (fault : VmFault)
    (reported : runCreationAction (prepareCreationChild ctx parent request depth) before =
      .error fault) :
    runCreationAction (resetCreationDestination request.contractAddress) before = .error fault ∨
    ∃ reset : VmWorld Id,
      runCreationAction (resetCreationDestination request.contractAddress) before =
        .ok ((), reset) ∧
      runCreationAction (prepareMessageTransfer (childCtxOfCreate ctx request depth)
        (childFrame parent request.gas request.stateGasReservoir)) reset = .error fault := by
  have erased := prepareCreationChild_erases (m := Id) ctx parent request depth before
  rw [reported] at erased
  let childCtx := childCtxOfCreate ctx request depth
  let entry := childFrame parent request.gas request.stateGasReservoir
  change Except.error fault =
    runCreationAction (resetCreationDestination request.contractAddress >>= fun _ =>
      prepareMessageTransfer childCtx entry >>= fun msg => pure (copyTxState before.tx, msg))
      before at erased
  rw [runCreationBind] at erased
  cases hReset : runCreationAction (resetCreationDestination request.contractAddress) before with
  | error actual =>
    rw [hReset] at erased
    exact .inl (Except.error.inj erased.symm ▸ rfl)
  | ok pair =>
    obtain ⟨⟨⟩, reset⟩ := pair
    rw [hReset] at erased
    change _ = runCreationAction (prepareMessageTransfer childCtx entry >>= fun msg =>
      pure (copyTxState before.tx, msg)) reset at erased
    rw [runCreationBind] at erased
    cases hTransfer : runCreationAction (prepareMessageTransfer childCtx entry) reset with
    | error actual =>
      rw [hTransfer] at erased
      exact .inr ⟨reset, rfl, (Except.error.inj erased.symm) ▸ hTransfer⟩
    | ok pair =>
      obtain ⟨msg, after⟩ := pair
      rw [hTransfer] at erased
      cases erased


private structure CodeDepositPrices where
  maxCodeSize : Nat
  hashPerWord : Nat
  statePerByte : StateGasPerByte

private def CodeDepositPrices.ofConfig (cfg : VmConfig) : CodeDepositPrices :=
  ⟨cfg.limits.maxCodeSize, cfg.costs.opcodeKeccak256PerWord,
    ⟨cfg.stateCosts.costPerStateByte⟩⟩

/-- Check the deployed code and pay its two charges in source order. A failure
retains the meter at its own cut point.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:361–379`. -/
private def chargeCodeDeposit (prices : CodeDepositPrices) (output : Bytes) (meter : GasMeter) :
    Except (ExceptionalHalt × GasMeter) GasMeter :=
  if output[0]? = some 0xef then .error (.invalidContractPrefix, meter)
  else if prices.maxCodeSize < output.size then .error (.outOfGas, meter)
  else
    match chargeGas meter (prices.hashPerWord * ceil32 output.size / 32) with
    | .error error => .error (error, meter)
    | .ok charged =>
      match chargeStateGas charged (prices.statePerByte.charge output.size) with
      | .error error => .error (error, charged)
      | .ok paid => .ok paid

private def depositMeter : Except (ExceptionalHalt × GasMeter) GasMeter → GasMeter
  | .error (_, meter) | .ok meter => meter

private def depositCoordinates (meter : GasMeter) : Nat × Nat :=
  (meter.stateGasBaseline, meter.stateGasCommittedSpill)

private theorem execution_charge_deposit_coordinates (entry paid : GasMeter) (amount : Nat)
    (charged : chargeGas entry amount = .ok paid) :
    depositCoordinates paid = depositCoordinates entry := by
  unfold chargeGas at charged
  split at charged
  · contradiction
  · cases charged
    rfl

private theorem state_charge_deposit_coordinates (entry paid : GasMeter) (amount : Nat)
    (charged : chargeStateGas entry amount = .ok paid) :
    depositCoordinates paid = depositCoordinates entry := by
  unfold chargeStateGas at charged
  split at charged
  · cases charged
    rfl
  · split at charged
    · cases charged
      rfl
    · contradiction

private theorem charge_code_deposit_coordinates (prices : CodeDepositPrices) (output : Bytes)
    (meter : GasMeter) :
    depositCoordinates (depositMeter (chargeCodeDeposit prices output meter)) =
      depositCoordinates meter := by
  unfold chargeCodeDeposit
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rename_i charged paid
        have same := execution_charge_deposit_coordinates _ _ _ paid
        split
        · exact same
        · rename_i complete paidAgain
          exact (state_charge_deposit_coordinates _ _ _ paidAgain).trans same

private theorem charge_code_deposit_phi (prices : CodeDepositPrices) (output : Bytes)
    (meter : GasMeter) :
    (depositMeter (chargeCodeDeposit prices output meter)).phi ≤ meter.phi := by
  unfold chargeCodeDeposit
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · rename_i charged paid
        have first := chargeGas_phi _ _ _ paid
        have le : charged.phi ≤ meter.phi := by omega
        split
        · exact le
        · rename_i complete paidAgain
          exact Nat.le_trans (Nat.le_of_eq (chargeStateGas_phi _ _ _ paidAgain)) le

private structure DepositMeterFacts (entry reached : GasMeter) : Prop where
  baseline : reached.stateGasBaseline = entry.stateGasBaseline
  committed : reached.stateGasCommittedSpill = entry.stateGasCommittedSpill
  phi_le : reached.phi ≤ entry.phi

private theorem charge_code_deposit_facts (prices : CodeDepositPrices) (output : Bytes)
    (meter : GasMeter) :
    DepositMeterFacts meter (depositMeter (chargeCodeDeposit prices output meter)) :=
  let same := charge_code_deposit_coordinates prices output meter
  ⟨congrArg Prod.fst same, congrArg Prod.snd same, charge_code_deposit_phi prices output meter⟩

private def rejectCodeDeposit (child : ChildOutcome) (failure : ExceptionalHalt) (meter : GasMeter)
    (zero : meter.stateGasCommittedSpill = 0) : ChildOutcome :=
  let restored := restoreStateGas meter
  let settled := restoreStateGas_post meter
  let forfeited := forfeitRemainingGas restored settled.1
  ⟨{child.frame with gasMeter := forfeited}, Bytes.empty, some (.halt failure),
    ⟨zero, settled⟩⟩

private theorem reject_code_deposit_phi (child : ChildOutcome) (failure : ExceptionalHalt)
    (meter : GasMeter) (zero : meter.stateGasCommittedSpill = 0) :
    (rejectCodeDeposit child failure meter zero).frame.gasMeter.phi ≤ meter.phi :=
  Nat.le_trans (forfeitRemainingGas_phi (restoreStateGas meter) (restoreStateGas_post meter).1).2
    (Nat.le_of_eq (restoreStateGas_phi meter))

private abbrev DepositedChild (entry : ChildOutcome) :=
  {reached : ChildOutcome // DepositMeterFacts entry.frame.gasMeter reached.frame.gasMeter}

/-- Complete non-top code deposit from a settled init result and the outer
snapshot. A typed installation fault stays in the VM fault layer.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:361–392` and
`src/ethereum/forks/amsterdam/state_tracker.py:715–738`. -/
private def finishCodeDepositPriced {m : Type → Type} [Monad m] [KeccakQuery m]
    (prices : CodeDepositPrices)
    (target : Address) (outer : TxRevertible) (child : ChildOutcome) :
    VmM m (DepositedChild child) := do
  match child.error with
  | some _ =>
    liftState (restoreTxState outer)
    pure ⟨child, ⟨rfl, rfl, Nat.le_refl _⟩⟩
  | none =>
    match reached : chargeCodeDeposit prices child.output child.frame.gasMeter with
    | .error (failure, meter) =>
      let kept := reached ▸ charge_code_deposit_facts prices child.output child.frame.gasMeter
      let zero := kept.committed.trans child.settled.1
      liftState (restoreTxState outer)
      pure ⟨rejectCodeDeposit child failure meter zero,
        ⟨kept.baseline, kept.committed,
          Nat.le_trans (reject_code_deposit_phi child failure meter zero) kept.phi_le⟩⟩
    | .ok paid =>
      let kept := reached ▸ charge_code_deposit_facts prices child.output child.frame.gasMeter
      let code := child.output.toByteArray
      let digest ← KeccakQuery.keccak (m := VmM m) code
      liftState (setCode target code digest)
      let after : ChildOutcome :=
        ⟨{child.frame with gasMeter := paid}, child.output, none,
          ⟨kept.committed.trans child.settled.1, trivial⟩⟩
      pure ⟨after, kept⟩

private def finishCodeDeposit {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (target : Address) (outer : TxRevertible) (child : ChildOutcome) :
    VmM m (DepositedChild child) :=
  finishCodeDepositPriced (.ofConfig cfg) target outer child

private theorem deposit_failure_matches_settlement (cfg : VmConfig) (target : Address)
    (outer : TxRevertible) (child : ChildOutcome) (failure : ExceptionalHalt) (meter : GasMeter)
    (reached : child.error = none)
    (denied : chargeCodeDeposit (.ofConfig cfg) child.output child.frame.gasMeter =
      .error (failure, meter))
    (zero : meter.stateGasCommittedSpill = 0) (world : VmWorld Id) :
    (((finishCodeDeposit cfg target outer child).run world).run).map
      (fun (result, next) => (result.val, next)) =
      (((settleNonTop outer
        ⟨{child.frame with gasMeter := meter}, child.output, some (.halt failure)⟩ zero).run
          world).run).map
        (fun (result, next) => (result.val.toChildOutcome result.property, next)) := by
  have returned : (((finishCodeDeposit cfg target outer child).run world).run).map
      (fun (result, next) => (result.val, next)) =
      .ok (rejectCodeDeposit child failure meter zero, {world with tx.rev := outer}) := by
    rcases child with ⟨frame, output, error, settled⟩
    dsimp only at reached denied
    subst error
    unfold finishCodeDeposit finishCodeDepositPriced
    dsimp only
    split
    · rename_i actualFailure actualMeter quoted
      cases Except.error.inj (quoted.symm.trans denied)
      rfl
    · rename_i paid quoted
      cases quoted.symm.trans denied
  refine returned.trans ?_
  rfl

section Controls

/- The test table records the complete argument and entry meter. Its one fixture
entry has a local price and does not stand for a configured precompile. -/
private abbrev MeterFields := Nat × Nat × Nat × Int × Nat × Nat

private def meterFields (g : GasMeter) : MeterFields :=
  (g.gasLeft, g.stateGasLeft, g.stateGasBaseline, g.refundCounter,
    g.stateGasSpilled, g.stateGasCommittedSpill)

private abbrev Probe := _root_.StateM (List (List UInt8 × MeterFields))

private def testEntry (input : Bytes) (g : GasMeter) : PrecompileResult :=
  match chargeGas g 9 with
  | .error cause => .halt cause
  | .ok paid => .ok paid (Bytes.ofList (3 :: input.toList.reverse))

private theorem testEntry_meter (input : Bytes) (g : GasMeter) :
    MeterOk g (testEntry input g) := by
  by_cases enough : 9 ≤ g.gasLeft
  · rw [testEntry, chargeGas_of_le _ _ enough]
    exact ⟨Nat.sub_le _ _, by cases g <;> rfl⟩
  · rw [testEntry, (chargeGas_eq_error_iff g 9 .outOfGas).mpr ⟨Nat.lt_of_not_ge enough, rfl⟩]
    trivial

private def testAction : PrecompileFn Probe := fun input g trace =>
  (testEntry input g, trace ++ [(input.toList, meterFields g)])

private def testCaller := Address.ofNat 70
private def testTarget := Address.ofNat 71
private def testMissing := Address.ofNat 72
private def testSystem := Address.ofNat 73
private def testInput := Bytes.ofList [0xa0, 0, 0x19]

private def testTable : PrecompileTable Probe where
  lookup a := if a = testTarget then some testAction else none
  addresses := (∅ : AddrSet).insert testTarget
  lookup_iff a := by
    by_cases same : a = testTarget
    · subst a
      simp
    · simp [same, Ne.symm same]
  meter_law a p input g hit := by
    by_cases same : a = testTarget
    · have eq : testAction = p := Option.some.inj (by simpa only [same, ite_true] using hit)
      subst p
      exact ⟨fun trace => (⟨testEntry input g, testEntry_meter input g⟩,
        trace ++ [(input.toList, meterFields g)]), rfl⟩
    · simp [same] at hit

private def testInitial (balance : Nat) : VmWorld Probe :=
  let preState : PreState Probe :=
    ⟨fun _ => pure (.ok none), fun _ _ => pure (.ok U256.zero),
      fun _ => pure (.ok ByteArray.empty), fun _ => pure (.ok HashConsts.literals.emptyCodeHash)⟩
  let tx := TxState.new (BlockState.new preState HashConsts.literals)
  let account (n : Nat) : Account := ⟨0, U256.ofNat n, HashConsts.literals.emptyCodeHash⟩
  let entries := (tx.rev.accountWrites.insert testCaller (some (account balance))).insert
    testTarget (some (account 15))
  let order := (tx.rev.accountOrder.record testCaller).record testTarget
  ⟨{tx with rev := {tx.rev with accountWrites := entries, accountOrder := order}}⟩

private def testContext (cfg : VmConfig) (selected : Option Address) (disabled : Bool) :
    FrameCtx :=
  let block : BlockEnvironment :=
    ⟨U64.ofNat 19, 53, #[], Address.ofNat 47, 59, 61, U256.ofNat 67, FixedBytes.ofNat 71,
      U64.ofNat 73, Hash32.ofBytes32 (FixedBytes.ofNat 79), U64.ofNat 83⟩
  let tx : TransactionEnvironment :=
    ⟨testCaller, testCaller, false, Bytes.empty, U256.zero, 0, 0, 0, 0, 0, ∅, ∅, #[],
      #[], none, none⟩
  let code := Bytes.ofList [0xfe]
  ⟨cfg, block, tx, testCaller, testTarget, U256.ofNat 3, testInput, selected, code,
    validJumpDestinations code, 0, Nat.zero_le _, true, false, disabled, testSystem⟩

private def testFrame (gas : Nat) : Frame :=
  ⟨17, Stack.empty, Memory.empty, ⟨gas, 31, 37, -3, 7, 11⟩, .empty, ∅,
    Bytes.ofList [0x1b, 0x80], ∅, ∅⟩

private def testSelected (cfg : VmConfig) (selected : Option Address) (disabled : Bool)
    (gas : Nat) (saved : TxRevertible) (world : VmWorld Probe) :
    Except VmFault (RawBranch × VmWorld Probe) × List (List UInt8 × MeterFields) :=
  let env : RunnerEnv Probe := ⟨testTable, cfg, testSystem⟩
  let action := dispatchPrepared env (testContext cfg selected disabled) (testFrame gas) saved
  let (result, trace) := ((action.run world).run).run []
  (result.map (fun v => (v.1.erase, v.2)), trace)

-- The transfer target is an installed entry in both controls. Only code address selects it.
private theorem absent_control (cfg : VmConfig) (saved : TxRevertible) (world : VmWorld Probe) :
    testSelected cfg none true 19 saved world = (.ok (.loop saved, world), []) := rfl

private theorem missing_disabled_control (cfg : VmConfig) (saved : TxRevertible)
    (world : VmWorld Probe) :
    testSelected cfg (some testMissing) true 19 saved world = (.ok (.loop saved, world), []) := rfl

private theorem disabled_control (cfg : VmConfig) (saved : TxRevertible) (world : VmWorld Probe) :
    testSelected cfg (some testTarget) true 19 saved world =
      (.ok (.disabled ⟨testFrame 19, Bytes.empty, none⟩, world), []) := rfl

private theorem enabled_control (cfg : VmConfig) (saved : TxRevertible) (world : VmWorld Probe) :
    testSelected cfg (some testTarget) false 9 saved world =
      (.ok (.ran ⟨{testFrame 9 with gasMeter.gasLeft := 0},
        Bytes.ofList [3, 0x19, 0, 0xa0], none⟩, world),
        [([0xa0, 0, 0x19], (9, 31, 37, -3, 7, 11))]) := rfl

private theorem denial_control (cfg : VmConfig) (saved : TxRevertible) (world : VmWorld Probe) :
    testSelected cfg (some testTarget) false 8 saved world =
      (.ok (.ran ⟨{testFrame 8 with gasMeter := ⟨0, 37, 37, 0, 0, 11⟩},
        Bytes.empty, some (.halt .outOfGas)⟩, {world with tx.rev := saved}),
        [([0xa0, 0, 0x19], (8, 31, 37, -3, 7, 11))]) := rfl

private theorem transfer_fault_control (cfg : VmConfig) :
    let env : RunnerEnv Probe := ⟨testTable, cfg, testSystem⟩
    let ctx := testContext cfg (some testTarget) false
    ((((prepareAndDispatch env ctx (testFrame 19)).run (testInitial 2)).run).run []) =
      (.error (.state .balanceUnderflow), []) := rfl

private def openingFrame (gas : Nat) : Frame :=
  {testFrame gas with gasMeter.stateGasCommittedSpill := 0}

private def callerRead : List UInt8 × MeterFields := ([0x43], (0, 0, 0, 0, 0, 0))
private def targetRead : List UInt8 × MeterFields := ([0x54], (0, 0, 0, 0, 0, 0))

private def tracedWorld (balance : Nat) : VmWorld Probe :=
  let account (n : Nat) : Account := ⟨0, U256.ofNat n, HashConsts.literals.emptyCodeHash⟩
  let preState : PreState Probe :=
    ⟨fun a trace =>
      let isCaller := a = testCaller
      (.ok (some (account (if isCaller then balance else 15))),
        trace ++ [if isCaller then callerRead else targetRead]),
      fun _ _ => pure (.ok U256.zero), fun _ => pure (.ok ByteArray.empty),
      fun _ => pure (.ok HashConsts.literals.emptyCodeHash)⟩
  ⟨TxState.new (BlockState.new preState HashConsts.literals)⟩

private def observedWrite (world : VmWorld Probe) (a : Address) : Option Nat :=
  (world.tx.rev.accountWrites[a]?).join.map (fun account => account.balance.toNat)

private def loggedOpening (gas : Nat) : Frame :=
  emitTransferLog (openingFrame gas) testSystem (tracedWorld 30).tx.block.consts.transferTopic
    testCaller testTarget (U256.ofNat 3)

private def testContinuation (cfg : VmConfig) (selected : Option Address) (disabled : Bool)
    (gas balance : Nat) :
    Except VmFault (Frame × RawBranch × Option FrameResult × Option Nat × Option Nat) ×
      List (List UInt8 × MeterFields) :=
  let env : RunnerEnv Probe := ⟨testTable, cfg, testSystem⟩
  let ctx := testContext cfg selected disabled
  let opening := openingFrame gas
  let (result, trace) :=
    (((prepareMeteredDispatch env ctx opening).run (tracedWorld balance)).run).run []
  (result.map fun (d, world) =>
    let ready := d.nonTopReady? rfl opening.gasMeter.phi (Nat.le_refl _)
    (d.reached, d.branch.erase, ready.map Subtype.val, observedWrite world testCaller,
      observedWrite world testTarget), trace)

/-- Control helper: the transferred amount 3 is nonzero. -/
private theorem amountNonzero : U256.ofNat 3 ≠ U256.zero := by
  intro same
  have observed := congrArg U256.toNat same
  rw [U256.toNat_zero, U256.toNat_ofNat_of_lt (by decide : 3 < 2 ^ 256)] at observed
  contradiction

/-- Control helper: checked subtraction of 3 from 2 underflows. -/
private theorem shortSub : (U256.ofNat 2).checkedSub (U256.ofNat 3) = none := by
  rw [U256.checkedSub_eq_none_iff, U256.toNat_ofNat_of_lt (by decide : 2 < 2 ^ 256),
    U256.toNat_ofNat_of_lt (by decide : 3 < 2 ^ 256)]
  decide

/-- Control helper: the debit update of `moveEther`, restated because the State
definition is private. Underflow fails with `balanceUnderflow`. -/
private def traceDebit (amount : U256) (account : Account) : Except StateError Account :=
  match account.balance.checkedSub amount with
  | some balance => .ok { account with balance }
  | none => .error .balanceUnderflow

/-- Control helper: the credit update of `moveEther`, restated because the State
definition is private. Overflow fails with `balanceOverflow`. -/
private def traceCredit (amount : U256) (account : Account) : Except StateError Account :=
  match account.balance.checkedAdd amount with
  | some balance => .ok { account with balance }
  | none => .error .balanceOverflow

/-- Control helper: the write step of `modifyState`, restated because the State
definition is private. It writes the account and destroys it when it is present
and empty. -/
private def traceWriteAction (a : Address) (value : Account) : StateM Probe Unit := do
  setAccount a (some value)
  if ← accountExistsAndIsEmpty a then destroyAccount a

/-- Control helper: the traced account with nonce 0, `balance` and the empty code
hash. -/
private def traceAccount (balance : Nat) : Account :=
  ⟨0, U256.ofNat balance, HashConsts.literals.emptyCodeHash⟩

/-- Control helper: `t` with `a` inserted into the account-read set. -/
private def markAccount (t : TxState Probe) (a : Address) : TxState Probe :=
  {t with obs.accountReads := t.obs.accountReads.insert a}

/-- Control helper: reading the caller from the traced world returns its account,
keeps both read insertions of a transaction miss and appends `callerRead`. -/
private theorem traceReadCaller (balance : Nat) (trace : List (List UInt8 × MeterFields)) :
    (((getAccount testCaller).run (tracedWorld balance).tx).run).run trace =
      (.ok (traceAccount balance,
          markAccount (markAccount (tracedWorld balance).tx testCaller) testCaller),
        trace ++ [callerRead]) := rfl

/-- Control helper: a `StateM Probe` action given by its raw function runs as that
function. -/
private theorem traceStateRunMk {α : Type}
    (action : TxState Probe → Probe (Except StateError (α × TxState Probe))) (t : TxState Probe) :
    ((show StateM Probe α from fun input ↦ ExceptT.mk (action input)).run t).run = action t := rfl

/-- Control helper: the complete run of `modifyState` at `Probe`, with its write
step stated through `traceWriteAction`. -/
private theorem traceModifyRun (a : Address) (update : Account → Except StateError Account)
    (t : TxState Probe) :
    ((modifyState a update).run t).run = (do
      match ← ((getAccount a).run t).run with
      | .error error => pure (.error error)
      | .ok (account, next) =>
        match update account with
        | .error error => pure (.error error)
        | .ok value => ((traceWriteAction a value).run next).run) := by
  unfold modifyState
  rw [traceStateRunMk]
  congr 1
  funext result
  rcases result with error | ⟨account, next⟩
  · rfl
  · cases update account <;> rfl

/-- Control helper: the complete run of `accountExistsAndIsEmpty` at `Probe` through
one `getAccountOptional` read. -/
private theorem traceCheckRun (a : Address) (t : TxState Probe) :
    ((accountExistsAndIsEmpty a).run t).run = (do
      match ← ((getAccountOptional a).run t).run with
      | .error error => pure (.error error)
      | .ok (none, next) => pure (.ok (false, next))
      | .ok (some account, next) =>
        pure (.ok (decide (account = emptyAccount next.block.consts), next))) := by
  change (Bind.bind (((getAccountOptional a).run t).run) _) = _
  congr 1
  funext result
  rcases result with error | ⟨account, next⟩
  · rfl
  · cases account <;> rfl

/-- Control helper: the run of a bind in a state and exception transformer over `Probe`,
such as `StateM Probe` or `VmM Probe`. A head failure keeps the head trace. A head success
runs the continuation from the head state and trace. -/
private theorem bindProbe {σ ε α β : Type} (head : StateT σ (ExceptT ε Probe) α)
    (next : α → StateT σ (ExceptT ε Probe) β) (start : σ)
    (trace : List (List UInt8 × MeterFields)) :
    ((head >>= next).run start).run.run trace =
      match (head.run start).run.run trace with
      | (.error failure, reached) => (.error failure, reached)
      | (.ok (value, after), reached) => ((next value).run after).run.run reached := by
  rw [StateT.run_bind, ExceptT.run_bind, StateT.run_bind]
  generalize equation : (head.run start).run.run trace = visible
  obtain ⟨answer, reached⟩ := visible
  rcases answer with failure | ⟨value, after⟩ <;> rfl

/-- Control helper: `t` after `setAccount a (some value)`, with the write and its
order record. -/
private def traceWrite (t : TxState Probe) (a : Address) (value : Account) : TxState Probe :=
  {t with
    rev.accountWrites := t.rev.accountWrites.insert a (some value)
    rev.accountOrder := t.rev.accountOrder.record a}

/-- Control helper: after `traceWrite`, the emptiness check reads the written value
without a provider call, compares it with the empty account and marks `a`. -/
private theorem checkTraceWrite (t : TxState Probe) (a : Address) (value : Account)
    (trace : List (List UInt8 × MeterFields)) :
    (((accountExistsAndIsEmpty a).run (traceWrite t a value)).run).run trace =
      (.ok (decide (value = emptyAccount t.block.consts),
        markAccount (traceWrite t a value) a), trace) := by
  have found : (traceWrite t a value).rev.accountWrites[a]? = some (some value) := by
    change (t.rev.accountWrites.insert a (some value))[a]? = _
    simp
  rw [traceCheckRun, getAccountOptional_of_tx _ _ _ found]
  rfl

/-- Control helper: `traceWriteAction` with a nonempty value keeps the write, marks
`a` and leaves the trace unchanged. -/
private theorem keepTraceWrite (t : TxState Probe) (a : Address) (value : Account)
    (nonempty : value ≠ emptyAccount t.block.consts) (trace : List (List UInt8 × MeterFields)) :
    (((traceWriteAction a value).run t).run).run trace =
      (.ok ((), markAccount (traceWrite t a value) a), trace) := by
  unfold traceWriteAction
  rw [bindProbe]
  have wrote : (((setAccount a (some value)).run t).run).run trace =
      (.ok ((), traceWrite t a value), trace) := rfl
  rw [wrote]
  change (((do
      if ← accountExistsAndIsEmpty a then destroyAccount a : StateM Probe Unit).run
      (traceWrite t a value)).run).run trace = _
  rw [bindProbe, checkTraceWrite, decide_eq_false_iff_not.mpr nonempty]
  rfl

/-- Control helper: `U256.ofNat n` observes `n` below `2 ^ 256`. -/
private theorem smallWord {n : Nat} (h : n < 2 ^ 256) : (U256.ofNat n).toNat = n :=
  U256.toNat_ofNat_of_lt h

/-- Control helper: a traced account with a positive balance below `2 ^ 256` is not
the empty account. -/
private theorem writtenNonempty {n : Nat} (h : 0 < n) (fits : n < 2 ^ 256) (consts : HashConsts) :
    traceAccount n ≠ emptyAccount consts := by
  intro same
  have observed := congrArg (fun account : Account ↦ account.balance.toNat) same
  change (U256.ofNat n).toNat = U256.zero.toNat at observed
  rw [smallWord fits, U256.toNat_zero] at observed
  omega

/-- Control helper: the transaction state after the caller read from the traced
world. -/
private def traceCallerAfterRead (balance : Nat) : TxState Probe :=
  markAccount (markAccount (tracedWorld balance).tx testCaller) testCaller

/-- Control helper: the transaction state after the debit of 3 from caller balance
30. The caller holds 27 and is marked by the emptiness check. -/
private def traceDebitAfter : TxState Probe :=
  markAccount (traceWrite (traceCallerAfterRead 30) testCaller (traceAccount 27)) testCaller

/-- Control helper: the debit of 3 at caller balance 30 reaches `traceDebitAfter`
after the caller read. -/
private theorem traceDebitPaid : (((modifyState testCaller (traceDebit (U256.ofNat 3))).run
      (tracedWorld 30).tx).run).run [] = (.ok ((), traceDebitAfter), [callerRead]) := by
  have paid : (U256.ofNat 30).checkedSub (U256.ofNat 3) = some (U256.ofNat 27) := by
    apply (U256.checkedSub_eq_some_iff _ _ _).mpr
    rw [smallWord (by decide : 30 < 2 ^ 256), smallWord (by decide : 3 < 2 ^ 256),
      smallWord (by decide : 27 < 2 ^ 256)]
    decide
  have debit : traceDebit (U256.ofNat 3) (traceAccount 30) =
      .ok (traceAccount 27) := by
    unfold traceDebit
    change (match (U256.ofNat 30).checkedSub (U256.ofNat 3) with
      | some balance => Except.ok { traceAccount 30 with balance }
      | none => Except.error StateError.balanceUnderflow) = _
    rw [paid]
    rfl
  rw [traceModifyRun, StateT.run_bind, traceReadCaller]
  change (match traceDebit (U256.ofNat 3) (traceAccount 30) with
    | .error error => (Except.error error, [callerRead])
    | .ok value => (((traceWriteAction testCaller value).run
        (traceCallerAfterRead 30)).run).run [callerRead]) = _
  rw [debit]
  exact keepTraceWrite _ _ _ (writtenNonempty (by decide) (by decide) _) _

/-- Control helper: the debit of 3 at caller balance 2 fails with
`balanceUnderflow` after the caller read. -/
private theorem traceDebitShort : (((modifyState testCaller (traceDebit (U256.ofNat 3))).run
    (tracedWorld 2).tx).run).run [] = (.error .balanceUnderflow, [callerRead]) := by
  have debit : traceDebit (U256.ofNat 3) (traceAccount 2) =
      .error .balanceUnderflow := by
    unfold traceDebit
    change (match (U256.ofNat 2).checkedSub (U256.ofNat 3) with
      | some balance => Except.ok { traceAccount 2 with balance }
      | none => Except.error StateError.balanceUnderflow) = _
    rw [shortSub]
  rw [traceModifyRun, StateT.run_bind, traceReadCaller]
  change (match traceDebit (U256.ofNat 3) (traceAccount 2) with
    | .error error => (Except.error error, [callerRead])
    | .ok value => (((traceWriteAction testCaller value).run
        (traceCallerAfterRead 2)).run).run [callerRead]) = _
  rw [debit]

/-- Control helper: the transaction state after the target read from
`traceDebitAfter`. -/
private def traceRecipientAfterRead : TxState Probe :=
  markAccount (markAccount traceDebitAfter testTarget) testTarget

/-- Control helper: reading the target from `traceDebitAfter` returns balance 15 and
appends `targetRead`. -/
private theorem traceReadTarget :
    (((getAccount testTarget).run traceDebitAfter).run).run [callerRead] =
      (.ok (traceAccount 15, traceRecipientAfterRead), [callerRead, targetRead]) := rfl

/-- Control helper: the transaction state after the credit of 3 to the target. The
target holds 18 and is marked by the emptiness check. -/
private def traceCreditAfter : TxState Probe :=
  markAccount (traceWrite traceRecipientAfterRead testTarget (traceAccount 18)) testTarget

/-- Control helper: the credit of 3 from `traceDebitAfter` reaches `traceCreditAfter`
after the target read. -/
private theorem traceCreditPaid : (((modifyState testTarget (traceCredit (U256.ofNat 3))).run
      traceDebitAfter).run).run [callerRead] =
      (.ok ((), traceCreditAfter), [callerRead, targetRead]) := by
  have paid : (U256.ofNat 15).checkedAdd (U256.ofNat 3) = some (U256.ofNat 18) := by
    apply (U256.checkedAdd_eq_some_iff _ _ _).mpr
    rw [smallWord (by decide : 15 < 2 ^ 256), smallWord (by decide : 3 < 2 ^ 256),
      smallWord (by decide : 18 < 2 ^ 256)]
    decide
  have credit : traceCredit (U256.ofNat 3) (traceAccount 15) =
      .ok (traceAccount 18) := by
    unfold traceCredit
    change (match (U256.ofNat 15).checkedAdd (U256.ofNat 3) with
      | some balance => Except.ok { traceAccount 15 with balance }
      | none => Except.error StateError.balanceOverflow) = _
    rw [paid]
    rfl
  rw [traceModifyRun, StateT.run_bind, traceReadTarget]
  change (match traceCredit (U256.ofNat 3) (traceAccount 15) with
    | .error error => (Except.error error, [callerRead, targetRead])
    | .ok value => (((traceWriteAction testTarget value).run
        traceRecipientAfterRead).run).run [callerRead, targetRead]) = _
  rw [credit]
  exact keepTraceWrite _ _ _ (writtenNonempty (by decide) (by decide) _) _

/-- Control helper: `moveEther` of 3 at caller balance 30 reaches `traceCreditAfter`
and reads the caller, then the target. -/
private theorem moveProbePaid :
    (((moveEther testCaller testTarget (U256.ofNat 3)).run (tracedWorld 30).tx).run).run [] =
      (.ok ((), traceCreditAfter), [callerRead, targetRead]) := by
  change (((modifyState testCaller (traceDebit (U256.ofNat 3)) >>= fun _ ↦
    modifyState testTarget (traceCredit (U256.ofNat 3))).run (tracedWorld 30).tx).run).run [] = _
  rw [bindProbe, traceDebitPaid]
  exact traceCreditPaid

/-- Control helper: `moveEther` of 3 at caller balance 2 fails with
`balanceUnderflow` after the caller read only. -/
private theorem moveProbeShort :
    (((moveEther testCaller testTarget (U256.ofNat 3)).run (tracedWorld 2).tx).run).run [] =
      (.error .balanceUnderflow, [callerRead]) := by
  change (((modifyState testCaller (traceDebit (U256.ofNat 3)) >>= fun _ ↦
    modifyState testTarget (traceCredit (U256.ofNat 3))).run (tracedWorld 2).tx).run).run [] = _
  rw [bindProbe, traceDebitShort]

/-- Control helper: `traceCreditAfter` holds caller balance 27 and target balance
18. -/
private theorem traceWriteObservations : observedWrite ⟨traceCreditAfter⟩ testCaller = some 27 ∧
    observedWrite ⟨traceCreditAfter⟩ testTarget = some 18 := by
  constructor
  · change some (U256.ofNat 27).toNat = _
    rw [smallWord (by decide : 27 < 2 ^ 256)]
  · change some (U256.ofNat 18).toNat = _
    rw [smallWord (by decide : 18 < 2 ^ 256)]

/-- Control helper: a `VmM Probe` action given by its raw function runs as that
function. -/
private theorem traceVmRunMk {α : Type}
    (action : VmWorld Probe → Probe (Except VmFault (α × VmWorld Probe))) (w : VmWorld Probe) :
    ((show VmM Probe α from fun input ↦ ExceptT.mk (action input)).run w).run = action w := rfl

/-- Control helper: the complete run of `prepareMessageTransfer` when the transfer is
selected. The lifted `moveEther` runs once, and only a success between distinct
addresses logs. The result keeps the entry snapshot. -/
private theorem traceTransferRun (ctx : FrameCtx) (f : Frame) (w : VmWorld Probe)
    (selected : (ctx.shouldTransferValue && decide (ctx.value ≠ U256.zero)) = true) :
    ((prepareMessageTransfer ctx f).run w).run = (do
      match ← ((liftState (moveEther ctx.caller ctx.currentTarget ctx.value)).run w).run with
      | .error fault => pure (.error fault)
      | .ok ((), reached) =>
        let next := if ctx.caller = ctx.currentTarget then f else
          emitTransferLog f ctx.systemAddress reached.tx.block.consts.transferTopic
            ctx.caller ctx.currentTarget ctx.value
        pure (.ok ((next, copyTxState w.tx), reached))) := by
  unfold prepareMessageTransfer
  simp only [selected, ↓reduceIte]
  rw [traceVmRunMk]
  congr 1
  funext result
  rcases result with error | ⟨⟨⟩, reached⟩ <;> rfl

/-- Control helper: the test context selects the value transfer. -/
private theorem traceTransferSelected (cfg : VmConfig) (selected : Option Address)
    (disabled : Bool) :
    ((testContext cfg selected disabled).shouldTransferValue &&
      decide ((testContext cfg selected disabled).value ≠ U256.zero)) = true := by
  change (true && decide (U256.ofNat 3 ≠ U256.zero)) = true
  rw [decide_eq_true_eq.mpr amountNonzero]
  rfl

/-- Control helper: `f` with the transfer log of 3 from the caller to the target. -/
private def traceLogged (f : Frame) : Frame :=
  emitTransferLog f testSystem (tracedWorld 30).tx.block.consts.transferTopic
    testCaller testTarget (U256.ofNat 3)

/-- Control helper: the lifted transfer at caller balance 30 reaches
`traceCreditAfter` after both reads. -/
private theorem tracedLiftPaid :
    (((liftState (moveEther testCaller testTarget (U256.ofNat 3))).run
        (tracedWorld 30)).run).run [] =
      (.ok ((), ⟨traceCreditAfter⟩), [callerRead, targetRead]) := by
  rw [liftState_run, StateT.run_bind, moveProbePaid]
  rfl

/-- Control helper: the lifted transfer at caller balance 2 fails with
`.state .balanceUnderflow` after the caller read. -/
private theorem tracedLiftShort :
    (((liftState (moveEther testCaller testTarget (U256.ofNat 3))).run
        (tracedWorld 2)).run).run [] =
      (.error (.state .balanceUnderflow), [callerRead]) := by
  rw [liftState_run, StateT.run_bind, moveProbeShort]
  rfl

/-- Control helper: the message transfer at caller balance 30 returns the logged
frame and the entry snapshot after both reads. -/
private theorem traceTransferPaid (cfg : VmConfig) (selected : Option Address) (disabled : Bool)
    (f : Frame) :
    (((prepareMessageTransfer (testContext cfg selected disabled) f).run
        (tracedWorld 30)).run).run [] =
      (.ok ((traceLogged f, copyTxState (tracedWorld 30).tx), ⟨traceCreditAfter⟩),
        [callerRead, targetRead]) := by
  rw [traceTransferRun _ _ _ (traceTransferSelected cfg selected disabled), StateT.run_bind]
  have reached := tracedLiftPaid
  change (((liftState (moveEther (testContext cfg selected disabled).caller
    (testContext cfg selected disabled).currentTarget
    (testContext cfg selected disabled).value)).run
    (tracedWorld 30)).run).run [] = _ at reached
  rw [reached]
  rfl

/-- Control helper: the message transfer at caller balance 2 fails with
`.state .balanceUnderflow` after the caller read. -/
private theorem traceTransferShort (cfg : VmConfig) (selected : Option Address) (disabled : Bool)
    (f : Frame) :
    (((prepareMessageTransfer (testContext cfg selected disabled) f).run
        (tracedWorld 2)).run).run [] =
      (.error (.state .balanceUnderflow), [callerRead]) := by
  rw [traceTransferRun _ _ _ (traceTransferSelected cfg selected disabled), StateT.run_bind]
  have reached := tracedLiftShort
  change (((liftState (moveEther (testContext cfg selected disabled).caller
    (testContext cfg selected disabled).currentTarget
    (testContext cfg selected disabled).value)).run
    (tracedWorld 2)).run).run [] = _ at reached
  rw [reached]
  rfl

/-- Control helper: the transfer log keeps the meter. -/
private theorem traceLoggedMeter (f : Frame) : (traceLogged f).gasMeter = f.gasMeter := by
  unfold traceLogged
  rw [emitTransferLog_of_ne_zero _ _ _ _ _ _ amountNonzero]

/-- Control helper: the prepared message with the logged frame, the entry snapshot at
caller balance 30 and the meter evidence. -/
private def tracePrepared (f : Frame) : PreparedMessage f :=
  ⟨traceLogged f, copyTxState (tracedWorld 30).tx, traceLoggedMeter f⟩

/-- Control helper: `certifyPreparation` on the logged frame and the entry snapshot
is `tracePrepared`. -/
private theorem traceCertifyPreparation (f : Frame) :
    certifyPreparation f (traceLogged f) (copyTxState (tracedWorld 30).tx) = tracePrepared f := by
  have erased := certifyPreparation_erases f (traceLogged f) (copyTxState (tracedWorld 30).tx)
    (traceLoggedMeter f)
  cases eq : certifyPreparation f (traceLogged f) (copyTxState (tracedWorld 30).tx) with
  | mk reached snapshot meter =>
    rw [eq] at erased
    obtain ⟨sameFrame, sameSnapshot⟩ := Prod.mk.inj erased
    dsimp only at sameFrame sameSnapshot
    subst reached
    subst snapshot
    rfl

/-- Control helper: the certified preparation at caller balance 30 returns
`tracePrepared` after both reads. -/
private theorem traceCertifiedPaid (cfg : VmConfig) (selected : Option Address) (disabled : Bool)
    (f : Frame) :
    (((prepareCertified (testContext cfg selected disabled) f).run (tracedWorld 30)).run).run [] =
      (.ok (tracePrepared f, ⟨traceCreditAfter⟩), [callerRead, targetRead]) := by
  unfold prepareCertified
  rw [traceVmRunMk, StateT.run_bind, traceTransferPaid]
  change (Except.ok (certifyPreparation f (traceLogged f) (copyTxState (tracedWorld 30).tx),
    (⟨traceCreditAfter⟩ : VmWorld Probe)), [callerRead, targetRead]) = _
  rw [traceCertifyPreparation]

/-- Control helper: the certified preparation at caller balance 2 fails with
`.state .balanceUnderflow` after the caller read. -/
private theorem traceCertifiedShort (cfg : VmConfig) (selected : Option Address)
    (disabled : Bool) (f : Frame) :
    (((prepareCertified (testContext cfg selected disabled) f).run (tracedWorld 2)).run).run [] =
      (.error (.state .balanceUnderflow), [callerRead]) := by
  unfold prepareCertified
  rw [traceVmRunMk, StateT.run_bind, traceTransferShort]
  rfl

/-- Control helper: the metered dispatch at caller balance 2 fails with
`.state .balanceUnderflow` after the caller read, before selection. -/
private theorem traceMeteredShort (env : RunnerEnv Probe) (cfg : VmConfig)
    (selected : Option Address) (disabled : Bool) (f : Frame) :
    (((prepareMeteredDispatch env (testContext cfg selected disabled) f).run
        (tracedWorld 2)).run).run [] =
      (.error (.state .balanceUnderflow), [callerRead]) := by
  unfold prepareMeteredDispatch
  rw [bindProbe, traceCertifiedShort]

/-- Control helper: the metered dispatch at caller balance 30 runs `dispatchPrepared`
on the logged frame and the entry snapshot after both reads. The result wraps the branch
with the logged frame and its meter evidence. -/
private theorem traceMeteredPaid (env : RunnerEnv Probe) (cfg : VmConfig)
    (selected : Option Address) (disabled : Bool) (f : Frame) :
    (((prepareMeteredDispatch env (testContext cfg selected disabled) f).run
        (tracedWorld 30)).run).run [] =
      let (reply, trace) := (((dispatchPrepared env (testContext cfg selected disabled)
        (traceLogged f) (copyTxState (tracedWorld 30).tx)).run
        ⟨traceCreditAfter⟩).run).run [callerRead, targetRead]
      (reply.map fun (branch, world) ↦ (⟨traceLogged f, traceLoggedMeter f, branch⟩, world),
        trace) := by
  unfold prepareMeteredDispatch
  rw [bindProbe, traceCertifiedPaid]
  change (((dispatchPrepared env (testContext cfg selected disabled) (traceLogged f)
      (copyTxState (tracedWorld 30).tx) >>= fun branch ↦
        pure (MeteredDispatch.mk (traceLogged f) (traceLoggedMeter f) branch)).run
      ⟨traceCreditAfter⟩).run).run [callerRead, targetRead] = _
  rw [bindProbe]
  generalize made : (((dispatchPrepared env (testContext cfg selected disabled) (traceLogged f)
      (copyTxState (tracedWorld 30).tx)).run
      ⟨traceCreditAfter⟩).run).run [callerRead, targetRead] = result
  rcases result with ⟨failure | ⟨branch, post⟩, trace⟩ <;> rfl

/-- Control helper: `pure` at `Id` returns its value. -/
private theorem traceIdPure {α : Type} (value : α) : (pure value : Id α) = value := rfl

/-- Control helper: the test table has no entry for `testMissing`. -/
private theorem traceMissing : testTable.lookup testMissing = none := rfl

/-- Control helper: the test table maps `testTarget` to `testAction`. -/
private theorem traceHit : testTable.lookup testTarget = some testAction := rfl

private theorem ordinary_continuation_controls (cfg : VmConfig) :
    let expected := (.ok (loggedOpening 9, .loop (copyTxState (tracedWorld 30).tx), none,
      some 27, some 18), [callerRead, targetRead])
    testContinuation cfg none true 9 30 = expected ∧
      testContinuation cfg (some testMissing) true 9 30 = expected := by
  constructor
  · dsimp only [testContinuation]
    rw [traceMeteredPaid, absent_code _ _ _ _ rfl]
    simp only [StateT.run_pure, ExceptT.run_pure, traceIdPure, Except.map,
      traceWriteObservations.1, traceWriteObservations.2]
    rfl
  · dsimp only [testContinuation]
    rw [traceMeteredPaid, miss_keeps_loop _ _ _ _ testMissing rfl (by exact traceMissing)]
    simp only [StateT.run_pure, ExceptT.run_pure, traceIdPure, Except.map,
      traceWriteObservations.1, traceWriteObservations.2]
    rfl

private theorem disabled_continuation_control (cfg : VmConfig) :
    let returned : FrameResult := ⟨loggedOpening 9, Bytes.empty, none⟩
    testContinuation cfg (some testTarget) true 9 30 =
      (.ok (loggedOpening 9, .disabled returned, some returned, some 27, some 18),
        [callerRead, targetRead]) := by
  dsimp only [testContinuation]
  rw [traceMeteredPaid]
  rw [disabled_hit_no_action _ _ _ _ testTarget testAction rfl (by exact traceHit) rfl]
  simp only [StateT.run_pure, ExceptT.run_pure, traceIdPure, Except.map,
    traceWriteObservations.1, traceWriteObservations.2]
  rfl

private theorem enabled_continuation_control (cfg : VmConfig) :
    let returned : FrameResult := ⟨{loggedOpening 9 with gasMeter.gasLeft := 0},
      Bytes.ofList [3, 0x19, 0, 0xa0], none⟩
    testContinuation cfg (some testTarget) false 9 30 =
      (.ok (loggedOpening 9, .ran returned, some returned, some 27, some 18),
        [callerRead, targetRead, ([0xa0, 0, 0x19], (9, 31, 37, -3, 7, 0))]) := by
  dsimp only [testContinuation]
  rw [traceMeteredPaid]
  rfl

private theorem denied_continuation_control (cfg : VmConfig) :
    let returned : FrameResult := ⟨{loggedOpening 8 with gasMeter := ⟨0, 37, 37, 0, 0, 0⟩},
      Bytes.empty, some (.halt .outOfGas)⟩
    testContinuation cfg (some testTarget) false 8 30 =
      (.ok (loggedOpening 8, .ran returned, some returned, none, none),
        [callerRead, targetRead, ([0xa0, 0, 0x19], (8, 31, 37, -3, 7, 0))]) := by
  dsimp only [testContinuation]
  rw [traceMeteredPaid]
  rfl

private theorem faulted_continuation_control (cfg : VmConfig) :
    testContinuation cfg (some testTarget) false 9 2 =
      (.error (.state .balanceUnderflow), [callerRead]) := by
  dsimp only [testContinuation]
  rw [traceMeteredShort]
  rfl

private theorem spill_and_grant_independent :
    let withSpill := (disabledResult (testFrame 19)).result
    let overGrant := (disabledResult (openingFrame 19)).result
    (withSpill.frame.gasMeter.phi ≤ 37 ∧
        ¬ ChildSettled withSpill.frame withSpill.error.isSome) ∧
      (ChildSettled overGrant.frame overGrant.error.isSome ∧
        ¬ overGrant.frame.gasMeter.phi ≤ 25) := by
  decide

private def topOpening (gas : Nat) (refund : Int) : Frame :=
  {testFrame gas with
    gasMeter.refundCounter := refund
    accountsToDelete := (∅ : AddrSet).insert testMissing}

private def loggedTopOpening (gas : Nat) (refund : Int) : Frame :=
  emitTransferLog (topOpening gas refund) testSystem (tracedWorld 30).tx.block.consts.transferTopic
    testCaller testTarget (U256.ofNat 3)

private def testTopProjection (cfg : VmConfig) (selected : Option Address) (disabled : Bool)
    (gas : Nat) (refund : Int) :
    Except VmFault (Frame × RawBranch × Option (Except VmFault TransactionOutput) ×
      Option Nat × Option Nat) × List (List UInt8 × MeterFields) :=
  let env : RunnerEnv Probe := ⟨testTable, cfg, testSystem⟩
  let ctx := testContext cfg selected disabled
  let opening := topOpening gas refund
  let (result, trace) :=
    (((prepareMeteredDispatch env ctx opening).run (tracedWorld 30)).run).run []
  (result.map fun (d, world) =>
    let output := d.projectSelectedTop? 48 (show 37 ≤ 48 from by decide)
    (d.reached, d.branch.erase, output, observedWrite world testCaller,
      observedWrite world testTarget),
    trace)

private theorem ordinary_top_projection_control (cfg : VmConfig) :
    testTopProjection cfg (some testMissing) true 19 (-1) =
      (.ok (loggedTopOpening 19 (-1), .loop (copyTxState (tracedWorld 30).tx), none,
        some 27, some 18), [callerRead, targetRead]) := by
  dsimp only [testTopProjection]
  rw [traceMeteredPaid]
  rw [miss_keeps_loop _ _ _ _ testMissing rfl (by exact traceMissing)]
  simp only [StateT.run_pure, ExceptT.run_pure, traceIdPure, Except.map,
    traceWriteObservations.1, traceWriteObservations.2]
  rfl

private theorem disabled_top_projection_control (cfg : VmConfig) :
    let reached := loggedTopOpening 19 5
    let output : TransactionOutput :=
      ⟨19, 5, reached.logs, (∅ : AddrSet).insert testMissing, none, Bytes.empty, 31, 35⟩
    testTopProjection cfg (some testTarget) true 19 5 =
      (.ok (reached, .disabled ⟨reached, Bytes.empty, none⟩, some (.ok output), some 27,
        some 18), [callerRead, targetRead]) := by
  dsimp only [testTopProjection]
  rw [traceMeteredPaid]
  rfl

private theorem enabled_top_projection_control (cfg : VmConfig) :
    let reached := loggedTopOpening 20 5
    let bytes := Bytes.ofList [3, 0x19, 0, 0xa0]
    let returned : FrameResult := ⟨{reached with gasMeter.gasLeft := 11}, bytes, none⟩
    let output : TransactionOutput :=
      ⟨11, 5, reached.logs, (∅ : AddrSet).insert testMissing, none, bytes, 31, 35⟩
    testTopProjection cfg (some testTarget) false 20 5 =
      (.ok (reached, .ran returned, some (.ok output), some 27, some 18),
        [callerRead, targetRead, ([0xa0, 0, 0x19], (20, 31, 37, 5, 7, 11))]) := by
  dsimp only [testTopProjection]
  rw [traceMeteredPaid]
  let reached := loggedTopOpening 20 5
  let returned : FrameResult := ⟨{reached with gasMeter.gasLeft := 11},
    Bytes.ofList [3, 0x19, 0, 0xa0], none⟩
  have baseline : returned.frame.gasMeter.stateGasBaseline ≤ 48 := by
    change 37 ≤ 48
    decide
  have nonneg : 0 ≤ returned.frame.gasMeter.refundCounter := by
    change 0 ≤ (5 : Int)
    decide
  have fits : returned.frame.gasMeter.refundCounter.toNat < 2 ^ 256 := by
    change 5 < 2 ^ 256
    decide
  change (Except.ok (reached, RawBranch.ran returned,
    some (projectTopLevelOutput returned 48 baseline), some 27, some 18),
    [callerRead, targetRead, ([0xa0, 0, 0x19], 20, 31, 37, 5, 7, 11)]) = _
  rw [projectTopLevelOutput_ok returned 48 baseline nonneg fits]
  rfl

private theorem denied_top_projection_control (cfg : VmConfig) :
    let reached := loggedTopOpening 8 5
    let returned : FrameResult := ⟨{reached with gasMeter := ⟨0, 37, 37, 0, 0, 11⟩},
      Bytes.empty, some (.halt .outOfGas)⟩
    let output : TransactionOutput :=
      ⟨0, 0, .empty, ∅, some (.halt .outOfGas), Bytes.empty, 37, 22⟩
    testTopProjection cfg (some testTarget) false 8 5 =
      (.ok (reached, .ran returned, some (.ok output), none, none),
        [callerRead, targetRead, ([0xa0, 0, 0x19], (8, 31, 37, 5, 7, 11))]) := by
  dsimp only [testTopProjection]
  rw [traceMeteredPaid]
  let reached := loggedTopOpening 8 5
  let returned : FrameResult := ⟨{reached with gasMeter := ⟨0, 37, 37, 0, 0, 11⟩},
    Bytes.empty, some (.halt .outOfGas)⟩
  have baseline : returned.frame.gasMeter.stateGasBaseline ≤ 48 := by
    change 37 ≤ 48
    decide
  have nonneg : 0 ≤ returned.frame.gasMeter.refundCounter := by
    change 0 ≤ (0 : Int)
    decide
  have fits : returned.frame.gasMeter.refundCounter.toNat < 2 ^ 256 := by
    change 0 < 2 ^ 256
    decide
  change (Except.ok (reached, RawBranch.ran returned,
    some (projectTopLevelOutput returned 48 baseline), none, none),
    [callerRead, targetRead, ([0xa0, 0, 0x19], 8, 31, 37, 5, 7, 11)]) = _
  rw [projectTopLevelOutput_ok returned 48 baseline nonneg fits]
  rfl

private theorem negative_top_refund_control (cfg : VmConfig) :
    let reached := loggedTopOpening 19 (-1)
    testTopProjection cfg (some testTarget) true 19 (-1) =
      (.ok (reached, .disabled ⟨reached, Bytes.empty, none⟩,
        some (.error (.u256Overflow .refundCounter)), some 27, some 18),
        [callerRead, targetRead]) := by
  dsimp only [testTopProjection]
  rw [traceMeteredPaid]
  rfl

private theorem wide_top_refund_control (cfg : VmConfig) :
    let refund : Int := 2 ^ 256
    let reached := loggedTopOpening 20 refund
    let returned : FrameResult := ⟨{reached with gasMeter.gasLeft := 11},
      Bytes.ofList [3, 0x19, 0, 0xa0], none⟩
    testTopProjection cfg (some testTarget) false 20 refund =
      (.ok (reached, .ran returned, some (.error (.u256Overflow .refundCounter)), some 27,
        some 18), [callerRead, targetRead, ([0xa0, 0, 0x19], (20, 31, 37, refund, 7, 11))]) := by
  intro refund reached returned
  have bound : returned.frame.gasMeter.stateGasBaseline ≤ 48 := show 37 ≤ 48 from by decide
  have wide : 2 ^ 256 ≤ returned.frame.gasMeter.refundCounter.toNat := by
    change 2 ^ 256 ≤ ((2 : Int) ^ 256).toNat
    rw [Int.toNat_pow_of_nonneg (by decide : 0 ≤ (2 : Int))]
    exact Nat.le_refl _
  have fault := (projectTopLevelOutput_error_iff returned 48 bound).mpr (Or.inr wide)
  calc
    _ = (Except.ok (reached, RawBranch.ran returned,
        some (projectTopLevelOutput returned 48 bound), some 27, some 18),
        [callerRead, targetRead, ([0xa0, 0, 0x19], (20, 31, 37, refund, 7, 11))]) :=
      by dsimp only [testTopProjection]; rw [traceMeteredPaid]; rfl
    _ = _ := by rw [fault]

private theorem negative_top_usage_control :
    let reached := {loggedTopOpening 19 5 with gasMeter.stateGasLeft := 99}
    let d : MeteredDispatch reached := ⟨reached, rfl, .disabled⟩
    let output : TransactionOutput :=
      ⟨19, 5, reached.logs, (∅ : AddrSet).insert testMissing, none, Bytes.empty, 99, -33⟩
    d.projectSelectedTop? 48 (by decide) = some (.ok output) := rfl

end Controls

section DepositControls

private inductive DepositEvent
  | keccak (bytes : List UInt8)
  | account (address : Address)

private local instance : BEq DepositEvent where
  beq
    | .keccak a, .keccak b => a == b
    | .account a, .account b => a == b
    | _, _ => false

private abbrev DepositProbe := _root_.StateM (List DepositEvent)

private def depositHash (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)
private def returnedDigest := depositHash 89
private def reservedDigest := depositHash 83
private def depositTarget := Address.ofNat 17
private def depositOther := Address.ofNat 19

private local instance : KeccakQuery DepositProbe where
  keccak bytes := do
    modify (· ++ [.keccak bytes.toList])
    pure returnedDigest

private def depositTestPrices (maxCodeSize : Nat := 65536) : CodeDepositPrices :=
  ⟨maxCodeSize, 6, ⟨1530⟩⟩

private def missingDepositAccount := WitnessError.missing (.node (depositHash 37))

private def depositWorld (deny : Bool) : VmWorld DepositProbe :=
  let provider : PreState DepositProbe :=
    ⟨fun address => do
        modify (· ++ [.account address])
        if deny then pure (.error missingDepositAccount)
        else pure (.ok (some ⟨5, U256.ofNat 71, reservedDigest⟩)),
      fun _ _ => pure (.error missingDepositAccount),
      fun _ => pure (.error missingDepositAccount),
      fun _ => pure (.error missingDepositAccount)⟩
  let tx := TxState.new (BlockState.new provider ⟨reservedDigest, depositHash 3, depositHash 5,
    depositHash 7⟩)
  ⟨{tx with rev.storageClears := tx.rev.storageClears.insert depositOther}⟩

private def depositFrame (g : GasMeter) : Frame :=
  ⟨3, Stack.empty, Memory.empty, g, .empty, ∅, Bytes.ofList [0x73], ∅, ∅⟩

private def successfulInit (gas : Nat) (code : List UInt8) : ChildOutcome :=
  ⟨depositFrame ⟨gas, 0, 17, -3, 2, 0⟩, Bytes.ofList code, none, ⟨rfl, trivial⟩⟩

private def revertedInit : ChildOutcome :=
  ⟨depositFrame ⟨301, 17, 17, 0, 0, 0⟩, Bytes.ofList [0xef, 0x71], some .revert,
    ⟨rfl, rfl, rfl, rfl⟩⟩

private def runCodeDeposit (deny : Bool) (prices : CodeDepositPrices) (input : ChildOutcome) :=
  let world := depositWorld deny
  let reached := {world with
    tx.obs.createdAccounts := world.tx.obs.createdAccounts.insert depositTarget,
    tx.rev.storageClears := world.tx.rev.storageClears.insert depositTarget}
  let action := finishCodeDepositPriced prices depositTarget (copyTxState world.tx) input
  ((action.run reached).run).run []

private def successfulDepositControl (prices : CodeDepositPrices) : Bool :=
  match runCodeDeposit false prices (successfulInit 2000 [0x2a]) with
  | (.ok (done, world), trace) =>
    let g := done.val.frame.gasMeter
    let account := (world.tx.rev.accountWrites[depositTarget]?).join
    let code := world.tx.rev.codeWrites[returnedDigest]?
    trace == [.keccak [0x2a], .account depositTarget] &&
    done.val.error.isNone && done.val.output.toList == [0x2a] &&
    done.val.frame.returnData.toList == [0x73] &&
    g.gasLeft == 464 && g.stateGasLeft == 0 && g.stateGasBaseline == 17 &&
    g.refundCounter == -3 && g.stateGasSpilled == 1532 && g.stateGasCommittedSpill == 0 &&
    account.any (fun a => a.nonce == 5 && a.balance.toNat == 71 && a.codeHash == returnedDigest) &&
    code.any (fun b => b.toList == [0x2a]) &&
    decide (depositTarget ∈ world.tx.obs.createdAccounts) &&
    decide (depositTarget ∈ world.tx.rev.storageClears) &&
    decide (depositOther ∈ world.tx.rev.storageClears)
  | _ => false

private def typedDepositFaultControl (prices : CodeDepositPrices) : Bool :=
  match runCodeDeposit true prices (successfulInit 2000 [0x2a]) with
  | (.error (.state (.witness (.missing (.node missing)))), trace) =>
    missing == depositHash 37 && trace == [.keccak [0x2a], .account depositTarget]
  | _ => false

private def rejectedDepositControl (prices : CodeDepositPrices) (input : ChildOutcome)
    (expected : FrameError) (output : List UInt8) (left : Nat) : Bool :=
  match runCodeDeposit true prices input with
  | (.ok (done, world), trace) =>
    let g := done.val.frame.gasMeter
    let rightError := match done.val.error, expected with
      | some .revert, .revert => true
      | some (.halt .outOfGas), .halt .outOfGas => true
      | some (.halt .invalidContractPrefix), .halt .invalidContractPrefix => true
      | _, _ => false
    trace.isEmpty && rightError && done.val.output.toList == output &&
    done.val.frame.returnData.toList == [0x73] &&
    g.gasLeft == left && g.stateGasBaseline == 17 && g.stateGasLeft == 17 &&
    g.refundCounter == 0 && g.stateGasSpilled == 0 && g.stateGasCommittedSpill == 0 &&
    decide (depositTarget ∈ world.tx.obs.createdAccounts) &&
    !decide (depositTarget ∈ world.tx.rev.storageClears) &&
    decide (depositOther ∈ world.tx.rev.storageClears) &&
    (world.tx.rev.accountWrites[depositTarget]?).isNone && world.tx.rev.codeWrites.isEmpty
  | _ => false

private def depositHashDebitControl (prices : CodeDepositPrices) : Bool :=
  let input := successfulInit 1535 [0x2a]
  match chargeCodeDeposit prices input.output input.frame.gasMeter with
  | .error (.outOfGas, g) =>
    g.gasLeft == 1529 && g.stateGasLeft == 0 && g.stateGasBaseline == 17 &&
    g.refundCounter == -3 && g.stateGasSpilled == 2 && g.stateGasCommittedSpill == 0
  | _ => false

#guard successfulDepositControl depositTestPrices
#guard typedDepositFaultControl depositTestPrices
#guard rejectedDepositControl depositTestPrices revertedInit .revert [0xef, 0x71] 301
#guard rejectedDepositControl (depositTestPrices 0) (successfulInit 0 [0xef])
  (.halt .invalidContractPrefix) [] 0
#guard rejectedDepositControl (depositTestPrices 0) (successfulInit 2000 [0x2a])
  (.halt .outOfGas) [] 0
#guard rejectedDepositControl depositTestPrices (successfulInit 5 [0x2a]) (.halt .outOfGas) [] 0
#guard rejectedDepositControl depositTestPrices (successfulInit 1535 [0x2a]) (.halt .outOfGas) [] 0
#guard depositHashDebitControl depositTestPrices

end DepositControls

section CreationPreparationControls

private abbrev PreparationProbe := _root_.StateM (List Nat)
private def preparationSender := Address.ofNat 19
private def preparationTarget (salted : Bool) : Address := Address.ofNat
  (if salted then 41
    else 37)
private def preparationKey : Bytes32 := FixedBytes.ofNat 23
private def preparationHash : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat 83)
private def preparationWitness := WitnessError.missing (.node preparationHash)

private def preparationWorld (salted targetFault senderFault : Bool) : VmWorld PreparationProbe :=
  let target := preparationTarget salted
  let preState : PreState PreparationProbe :=
    ⟨fun a trace =>
      (if a = target then
        if targetFault then .error preparationWitness else .ok (some ⟨0, U256.ofNat 5,
          HashConsts.literals.emptyCodeHash⟩)
      else if a = preparationSender then
        if senderFault then .error preparationWitness else .ok (some ⟨6, U256.ofNat 71,
          HashConsts.literals.emptyCodeHash⟩)
      else .ok none,
      trace ++ [a.toNat]),
      fun _ _ trace => (.error preparationWitness, trace ++ [1001]),
      fun _ trace => (.error preparationWitness, trace ++ [1002]),
      fun _ trace => (.error preparationWitness, trace ++ [1003])⟩
  let tx := TxState.new (BlockState.new preState HashConsts.literals)
  let patch := (∅ : Std.ExtTreeMap Bytes32 U256).insert preparationKey (U256.ofNat 91)
  let patch := patch.insert (FixedBytes.ofNat 29 : Bytes32) U256.zero
  let storageWrites := tx.rev.storageWrites.insert target patch
  ⟨{tx with rev := {tx.rev with storageWrites}}⟩

private def preparationCtx (cfg : VmConfig) : FrameCtx :=
  { testContext cfg none false with depth := 7, depth_le := by decide }

private def preparationReq (salted : Bool) (value : Nat) : CreateRequest :=
  ⟨if salted then 97 else 101, 31, U256.ofNat value, preparationSender,
    preparationTarget salted, Bytes.ofList [0x60, 0x2a, 0x5f, 0x53, 0x60, 0x01, 0x5f, 0xf3],
    true⟩

private def preparationParent (salted : Bool) : Frame :=
  { testFrame 101 with accessedAddresses := (∅ : AddrSet).insert (preparationTarget salted) }

private def preparationRun (cfg : VmConfig) (salted targetFault senderFault : Bool)
    (value : Nat) :=
  (runCreationAction (prepareCreationChild (preparationCtx cfg) (preparationParent salted)
    (preparationReq salted value) (by change 7 < STACK_DEPTH_LIMIT; decide))
    (preparationWorld salted targetFault senderFault)).run []

private def preparationAccount (r : TxRevertible) (a : Address) : Option Account :=
  (r.accountWrites[a]?).join

private def preparationFields (cfg : VmConfig) (salted : Bool) : Option (List Nat) :=
  match preparationRun cfg salted false false 2 with
  | (.ok (prepared, reached), trace) => do
    let target := preparationTarget salted
    let inner := prepared.message.snapshot
    let frame := prepared.message.frame
    let innerAccount ← preparationAccount inner target
    let finalAccount ← preparationAccount reached.tx.rev target
    let sender ← preparationAccount reached.tx.rev preparationSender
    let beforeSlot ← (prepared.outer.storageWrites[target]?).bind (·[preparationKey]?)
    let beforeZero ←
      (prepared.outer.storageWrites[target]?).bind (·[(FixedBytes.ofNat 29 : Bytes32)]?)
    let (gas, reserve, baseline, refund, spill, committed) := meterFields frame.gasMeter
    if trace == [target.toNat, 19] && prepared.outer.accountWrites[target]?.isNone &&
      !prepared.outer.storageClears.contains target &&
      inner.storageWrites[target]?.isNone && reached.tx.rev.storageWrites[target]?.isNone &&
      inner.storageClears.contains target && reached.tx.rev.storageClears.contains target &&
      reached.tx.obs.createdAccounts.contains target &&
      reached.tx.obs.storageReads.contains (target, preparationKey) &&
      reached.tx.obs.storageReads.contains (target, (FixedBytes.ofNat 29 : Bytes32)) &&
      beforeZero == U256.zero &&
      frame.pc == 0 && frame.stack.size == 0 && frame.returnData.toList.isEmpty &&
      frame.accessedAddresses.contains target && refund == 0 &&
      frame.logs.toList.length == 1 then
      pure [target.toNat, beforeSlot.toNat, innerAccount.nonce, innerAccount.balance.toNat,
        finalAccount.nonce, finalAccount.balance.toNat, sender.nonce, sender.balance.toNat,
        gas, reserve, baseline, refund.toNat, spill, committed, frame.logs.toList.length]
    else none
  | _ => none

-- Preparation does not inspect the tariff. This raw fixture supplies a closed
-- configuration for executable controls without importing a fork.
private def preparationTestConfig : VmConfig where
  costs := by
    constructor <;> first | exact 0 | exact U64.zero | exact #[] | exact ⟨0, 0, 0, 0, 0⟩
  stateCosts := ⟨0, 0, 0, 0⟩
  limits := ⟨0, 0, 0⟩

#guard preparationFields preparationTestConfig false ==
  some [37, 91, 1, 5, 1, 7, 6, 69, 101, 31, 31, 0, 0, 0, 1]
#guard preparationFields preparationTestConfig true ==
  some [41, 91, 1, 5, 1, 7, 6, 69, 97, 31, 31, 0, 0, 0, 1]

private theorem preparation_reset_fault_control (cfg : VmConfig) :
    (preparationRun cfg false true true 2).1 = .error (.state (.witness preparationWitness)) ∧
      (preparationRun cfg false true true 2).2 = [(preparationTarget false).toNat] :=
  ⟨rfl, rfl⟩

private theorem preparation_transfer_fault_control (cfg : VmConfig) :
    (preparationRun cfg true false true 2).1 = .error (.state (.witness preparationWitness)) ∧
      (preparationRun cfg true false true 2).2 = [(preparationTarget true).toNat, 19] :=
  ⟨rfl, rfl⟩

private theorem preparation_balance_fault_control (cfg : VmConfig) :
    (preparationRun cfg false false false 72).1 = .error (.state .balanceUnderflow) ∧
      (preparationRun cfg false false false 72).2 = [(preparationTarget false).toNat, 19] :=
  ⟨rfl, rfl⟩

#guard match preparationRun preparationTestConfig false false true 0 with
  | (.ok (prepared, reached), [a]) =>
    a == (preparationTarget false).toNat && prepared.message.frame.logs.toList.isEmpty &&
    reached.tx.obs.createdAccounts.contains (preparationTarget false) &&
    (preparationAccount prepared.message.snapshot (preparationTarget false)).any
      (fun account => account.nonce == 1 && account.balance.toNat == 5)
  | _ => false

end CreationPreparationControls

private theorem resumeDeposited_anchors (cfg : VmConfig) (held : Frame) (request : CreateRequest)
    (child : ChildOutcome) (room : held.stack.size < STACK_DEPTH_LIMIT) :
    let next := resumeAfterCreate cfg held request child room
    next.gasMeter.stateGasBaseline = held.gasMeter.stateGasBaseline ∧
      next.gasMeter.stateGasCommittedSpill = held.gasMeter.stateGasCommittedSpill := by
  unfold resumeAfterCreate incorporateChild
  dsimp only
  cases failed : child.error.isSome <;> simp only [Bool.false_eq_true, Bool.true_and,
    Bool.false_and, ite_false, ite_true]
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

private theorem resumeDeposited_phi (cfg : VmConfig) (held : Frame) (request : CreateRequest)
    (child : ChildOutcome) (room : held.stack.size < STACK_DEPTH_LIMIT) :
    (resumeAfterCreate cfg held request child room).gasMeter.phi =
      held.gasMeter.phi + child.frame.gasMeter.phi := by
  unfold resumeAfterCreate
  dsimp only
  split
  · rw [creditStateGasRefund_phi]
    exact incorporateChild_phi held child.frame child.error.isSome child.settled
  · exact incorporateChild_phi held child.frame child.error.isSome child.settled

private abbrev ResumedCreation (held : Frame) (init : ChildOutcome) :=
  {next : Frame // next.gasMeter.stateGasBaseline = held.gasMeter.stateGasBaseline ∧
    next.gasMeter.stateGasCommittedSpill = held.gasMeter.stateGasCommittedSpill ∧
    next.gasMeter.phi ≤ held.gasMeter.phi + init.frame.gasMeter.phi}

private def certifyCreateResume (cfg : VmConfig) (held : Frame) (request : CreateRequest)
    (room : held.stack.size < STACK_DEPTH_LIMIT) (init : ChildOutcome)
    (deposited : DepositedChild init) : ResumedCreation held init :=
  let after := resumeAfterCreate cfg held request deposited.val room
  have anchors := resumeDeposited_anchors cfg held request deposited.val room
  have returned := deposited.property.phi_le
  ⟨after, anchors.1, anchors.2, by
    change (resumeAfterCreate cfg held request deposited.val room).gasMeter.phi ≤ _
    rw [resumeDeposited_phi]
    exact Nat.add_le_add_left returned _⟩

/-- Deposit an already settled init result against the reached outer snapshot,
then resume the held parent. A typed installation fault propagates unchanged.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:361–392` and
`src/ethereum/forks/amsterdam/vm/instructions/system.py:171–185,238–239,303–304`. -/
private def finishPreparedCreation {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : VmConfig) (held : Frame) (request : CreateRequest)
    (room : held.stack.size < STACK_DEPTH_LIMIT)
    (prepared : PreparedCreation (childFrame held request.gas request.stateGasReservoir))
    (init : ChildOutcome) : VmM m (ResumedCreation held init) := fun world => ExceptT.mk do
  let result ←
    runCreationAction (finishCodeDeposit cfg request.contractAddress prepared.outer init) world
  pure (result.map fun (deposited, next) =>
    (certifyCreateResume cfg held request room init deposited, next))

private theorem finishPreparedCreation_run {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : VmConfig) (held : Frame) (request : CreateRequest)
    (room : held.stack.size < STACK_DEPTH_LIMIT)
    (prepared : PreparedCreation (childFrame held request.gas request.stateGasReservoir))
    (init : ChildOutcome) (world : VmWorld m) :
    runCreationAction (finishPreparedCreation cfg held request room prepared init) world =
      (runCreationAction (finishCodeDeposit cfg request.contractAddress prepared.outer init)
          world >>= fun r =>
        pure (r.map fun (deposited, next) =>
          (certifyCreateResume cfg held request room init deposited, next))) := rfl

private theorem finishPreparedCreation_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (cfg : VmConfig) (held : Frame) (request : CreateRequest)
    (room : held.stack.size < STACK_DEPTH_LIMIT)
    (prepared : PreparedCreation (childFrame held request.gas request.stateGasReservoir))
    (init : ChildOutcome) (world : VmWorld m) :
    (fun r : Except VmFault (ResumedCreation held init × VmWorld m) =>
      r.map fun (f, w) => (f.val, w)) <$>
        runCreationAction (finishPreparedCreation cfg held request room prepared init) world =
      runCreationAction (finishCodeDeposit cfg request.contractAddress prepared.outer init >>=
        fun deposited => pure (resumeAfterCreate cfg held request deposited.val room)) world := by
  rw [finishPreparedCreation_run, runCreationBind, map_eq_pure_bind, bind_assoc]
  congr 1
  funext result
  rcases result with fault | ⟨deposited, next⟩
  · rw [pure_bind] <;> rfl
  · change (pure (Except.ok
      (certifyCreateResume cfg held request room init deposited, next)) >>= _) = _
    rw [pure_bind] <;> rfl

private theorem finishPreparedCreation_fault {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (cfg : VmConfig) (held : Frame) (request : CreateRequest)
    (room : held.stack.size < STACK_DEPTH_LIMIT)
    (prepared : PreparedCreation (childFrame held request.gas request.stateGasReservoir))
    (init : ChildOutcome) (world : VmWorld m) (fault : VmFault)
    (failed :
      runCreationAction (finishCodeDeposit cfg request.contractAddress prepared.outer init) world =
        pure (.error fault)) :
    runCreationAction (finishPreparedCreation cfg held request room prepared init) world =
      pure (.error fault) := by
  rw [finishPreparedCreation_run, failed, pure_bind]
  rfl

private theorem finishPreparedCreation_outer {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : VmConfig) (held : Frame) (request : CreateRequest)
    (room : held.stack.size < STACK_DEPTH_LIMIT)
    (left right : PreparedCreation (childFrame held request.gas request.stateGasReservoir))
    (outer : left.outer = right.outer) (init : ChildOutcome) :
    finishPreparedCreation (m := m) cfg held request room left init =
      finishPreparedCreation (m := m) cfg held request room right init := by
  unfold finishPreparedCreation
  rw [outer]

private theorem depositedChild_withinGrant (init : ChildOutcome) (request : CreateRequest)
    (returned : init.frame.gasMeter.phi ≤ request.gas) (deposited : DepositedChild init) :
    deposited.val.frame.gasMeter.phi ≤ request.gas :=
  Nat.le_trans deposited.property.phi_le returned

private theorem resumedCreation_parent (cfg : VmConfig) (opening held : Frame)
    (request : CreateRequest) (init : ChildOutcome) (result : ResumedCreation held init)
    (returned : init.frame.gasMeter.phi ≤ request.gas)
    (paid : held.gasMeter.phi + request.gas + cfg.costs.createAccess ≤ opening.gasMeter.phi)
    (baseline : held.gasMeter.stateGasBaseline = opening.gasMeter.stateGasBaseline)
    (committed : held.gasMeter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill) :
    result.val.gasMeter.phi + cfg.costs.createAccess ≤ opening.gasMeter.phi ∧
      result.val.gasMeter.stateGasBaseline = opening.gasMeter.stateGasBaseline ∧
      result.val.gasMeter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill := by
  have bound := result.property.2.2
  exact ⟨by omega, result.property.1.trans baseline, result.property.2.1.trans committed⟩

private theorem resumedCreation_strict (cfg : VmConfig) (opening held : Frame)
    (request : CreateRequest) (init : ChildOutcome) (result : ResumedCreation held init)
    (returned : init.frame.gasMeter.phi ≤ request.gas)
    (paid : held.gasMeter.phi + request.gas + cfg.costs.createAccess ≤ opening.gasMeter.phi)
    (positive : 0 < cfg.costs.createAccess) :
    result.val.gasMeter.phi + 1 ≤ opening.gasMeter.phi := by
  have bound := result.property.2.2
  omega

section ResumeCompositionControls

private local instance : KeccakQuery DepositProbe where
  keccak bytes := do
    modify (· ++ [.keccak bytes.toList])
    pure returnedDigest

private local instance : BEq DepositEvent where
  beq
    | .keccak a, .keccak b => a == b
    | .account a, .account b => a == b
    | _, _ => false

private def ctlCfg : VmConfig :=
  { preparationTestConfig with
    costs.opcodeKeccak256PerWord := 6
    stateCosts := ⟨1530, 120, 0, 0⟩
    limits.maxCodeSize := 65536 }
private def ctlLog (f : Frame) (datum : Nat) : Frame :=
  emitTransferLog f (Address.ofNat 31) (depositHash 41) (Address.ofNat 43) (Address.ofNat 47)
    (U256.ofNat datum)

private def ctlHeld : Frame :=
  let opening := ctlLog (depositFrame ⟨29, 7, 31, 5, 11, 13⟩) 71
  let memory := Memory.expand Memory.empty 32 (by decide)
  let memory := Memory.write memory 0 (Bytes.ofList [0x99, 0x33]) (by decide)
  { opening with
    pc := 7
    memory := memory
    stack := (Stack.empty.push (U256.ofNat 99)).toOption.getD Stack.empty
    accessedAddresses := (∅ : AddrSet).insert depositOther,
    accountsToDelete := (∅ : AddrSet).insert depositOther }

private def ctlReq : CreateRequest :=
  ⟨2000, 17, U256.ofNat 7, depositOther, depositTarget, Bytes.ofList [0xfd], true⟩

private def ctlChild (entry : ChildOutcome) : ChildOutcome :=
  let f := ctlLog entry.frame 73
  let marked := { f with
    accessedAddresses := (∅ : AddrSet).insert depositTarget
    accountsToDelete := (∅ : AddrSet).insert depositTarget }
  ⟨marked, entry.output, entry.error, entry.settled⟩

private def ctlEntered (start : VmWorld DepositProbe) : VmWorld DepositProbe :=
  { start with
    tx.obs.createdAccounts := start.tx.obs.createdAccounts.insert depositTarget,
    tx.rev.storageClears := start.tx.rev.storageClears.insert depositTarget,
    tx.rev.transient :=
      start.tx.rev.transient.insert (depositTarget, FixedBytes.ofNat 23) (U256.ofNat 41) }

private def ctlPrepared (deny : Bool) :
    PreparedCreation (childFrame ctlHeld ctlReq.gas ctlReq.stateGasReservoir) :=
  let start := depositWorld deny
  let reached := ctlEntered start
  let child := childFrame ctlHeld ctlReq.gas ctlReq.stateGasReservoir
  ⟨copyTxState start.tx, ⟨child, copyTxState reached.tx, rfl⟩⟩

private def ctlDrive (deny : Bool) (init : ChildOutcome) :=
  let act := finishPreparedCreation ctlCfg ctlHeld ctlReq (by decide) (ctlPrepared deny) init
  (runCreationAction act (ctlEntered (depositWorld deny))).run [.account depositOther]

private def ctlWord (success : Bool) : U256 := if success then depositTarget.toU256 else U256.zero
private def ctlEffects (parent : Frame) (success : Bool) : Bool :=
  let logData := parent.logs.toList.map (fun entry => (entry.data.toList.getLast?).getD 0)
  parent.pc == 8 && parent.memory.toBytes == ctlHeld.memory.toBytes &&
    parent.stack.toList == [ctlWord success, U256.ofNat 99] &&
    parent.accessedAddresses.contains depositOther &&
    parent.accountsToDelete.contains depositOther &&
    parent.accessedAddresses.contains depositTarget == success &&
    parent.accountsToDelete.contains depositTarget == success &&
    parent.accessedStorageKeys.toList.isEmpty && logData == (if success then [71, 73] else [71])

private def ctlWorld (w : VmWorld DepositProbe) (success : Bool) : Bool :=
  let expectedCode := w.tx.rev.codeWrites[returnedDigest]?
  let expectedAccount := (w.tx.rev.accountWrites[depositTarget]?).join
  w.tx.obs.createdAccounts.contains depositTarget &&
    w.tx.rev.storageClears.contains depositOther &&
    w.tx.rev.storageClears.contains depositTarget == success &&
    (w.tx.rev.transient[(depositTarget, (FixedBytes.ofNat 23 : Bytes32))]?).isSome == success &&
    w.tx.rev.storageWrites.isEmpty && w.tx.obs.storageReads.toList.isEmpty &&
    (if success then
      w.tx.rev.accountWrites.size == 1 && w.tx.rev.codeWrites.size == 1 &&
        expectedCode.any (·.toList == [0x2a]) &&
        expectedAccount.any (fun a =>
          a.nonce == 5 && a.balance == U256.ofNat 71 && a.codeHash == returnedDigest)
    else w.tx.rev.accountWrites.isEmpty && w.tx.rev.codeWrites.isEmpty)

private def ctlSuccess : Bool :=
  match ctlDrive false (ctlChild (successfulInit 2000 [0x2a])) with
  | (.ok (done, reached), trace) =>
    trace == [.account depositOther, .keccak [0x2a], .account depositTarget] &&
      meterFields done.val.gasMeter == (500, 0, 31, 2, 1536, 13) &&
      ctlEffects done.val true && ctlWorld reached true && done.val.returnData.toList.isEmpty
  | _ => false

private def ctlOrdinary (init : ChildOutcome) (expected : MeterFields) (buffer : List UInt8) :
    Bool :=
  match ctlDrive true (ctlChild init) with
  | (.ok (done, reached), trace) =>
    trace == [.account depositOther] && meterFields done.val.gasMeter == expected &&
      ctlEffects done.val false && ctlWorld reached false && done.val.returnData.toList == buffer
  | _ => false

private def ctlFault : Bool :=
  match ctlDrive true (ctlChild (successfulInit 2000 [0x2a])) with
  | (.error (.state (.witness (.missing (.node missing)))), trace) =>
    missing == depositHash 37 &&
      trace == [.account depositOther, .keccak [0x2a], .account depositTarget]
  | _ => false

#guard ctlSuccess
#guard ctlOrdinary revertedInit (341, 183613, 31, 5, 0, 13) [0xef, 0x71]
#guard ctlOrdinary (successfulInit 1535 [0x2a]) (40, 183613, 31, 5, 0, 13) []
#guard ctlOrdinary (successfulInit 2000 [0xef]) (40, 183613, 31, 5, 0, 13) []
#guard ctlFault
#guard match chargeCodeDeposit (.ofConfig ctlCfg) (Bytes.ofList [0x2a])
    (successfulInit 1535 [0x2a]).frame.gasMeter with
  | .error (.outOfGas, atCut) => meterFields atCut == (1529, 0, 17, -3, 2, 0)
  | _ => false

end ResumeCompositionControls

section FetchedCreationControl
open STFSpec.Vm.Instructions (step)

private def fetchedRequest : CreateRequest :=
  { ctlReq with
    caller := preparationSender
    contractAddress := Address.ofNat 1426081652064123429646479080186789620780447627904
    endowment := U256.ofNat 2
    initCode := Bytes.ofList [0x60, 0x01, 0x5f, 0x5d, 0x60, 0x01, 0x5f, 0xf3]
    newAccountCharged := false }

private def fetchedHeld : Frame :=
  let memory := Memory.expand Memory.empty 32 (by decide)
  { ctlHeld with
    pc := 0
    memory := Memory.write memory 0 fetchedRequest.initCode (by decide)
    gasMeter := ⟨31, 0, 31, 5, 11, 13⟩
    logs := .empty
    returnData := Bytes.empty
    accountsToDelete := ∅
    accessedAddresses := ctlHeld.accessedAddresses.insert fetchedRequest.contractAddress }

private def fetchedWorld : VmWorld Id :=
  let provider : PreState Id :=
    ⟨fun _ ↦ .error missingDepositAccount, fun _ _ ↦ .error missingDepositAccount,
      fun _ ↦ .error missingDepositAccount, fun _ ↦ .error missingDepositAccount⟩
  let tx := TxState.new (BlockState.new provider HashConsts.literals)
  let sender := fetchedRequest.caller
  let target := fetchedRequest.contractAddress
  let account (n b : Nat) : Account := ⟨n, U256.ofNat b, HashConsts.literals.emptyCodeHash⟩
  let writes := tx.rev.accountWrites.insert sender (some (account 5 20))
  ⟨{ tx with
    rev.accountWrites := writes.insert target (some (account 0 1))
    rev.accountOrder := (tx.rev.accountOrder.record sender).record target
    obs.accountReads := (tx.obs.accountReads.insert sender).insert target }⟩

/-- Original fetched stop loop and CREATE control used by the payload proof. -/
private def runFetchedChildReference (child : FrameCtx) :
    Nat → Frame → VmWorld Id → Option (Frame × Bytes × VmWorld Id)
  | 0, _, _ => none
  | fuel + 1, frame, world =>
    match (runCreationAction (m := Id) (step child frame) world).toOption with
    | some (.continue next, after) => runFetchedChildReference child fuel next after
    | some (.stop terminal bytes, after) => some (terminal, bytes, after)
    | _ => none

/-- The fetched CREATE control through the reference stop loop with fuel six. Prepare the
child, run it to its stop, settle the child and finish the creation in the parent. The result
is `none` when a phase fails, the child does not stop, or its committed state-gas spill is
nonzero. -/
private def driveFetchedCreationReference :
    Option (FrameResult × VmWorld Id × Frame × VmWorld Id) := do
  let cfg := { ctlCfg with
    costs.opcodePush := 3, costs.opcodePush0 := 2,
    costs.memoryPerWord := 3, costs.opcodeTstore := 100 }
  let ctx := { testContext cfg none false with
    systemAddress := Address.ofNat 0xfffffffffffffffffffffffffffffffffffffffe }
  let child := childCtxOfCreate ctx fetchedRequest (by decide)
  let (prepared, opened) ← (runCreationAction (m := Id)
    (prepareCreationChild ctx fetchedHeld fetchedRequest (by decide)) fetchedWorld).toOption
  let (terminal, bytes, reached) ← runFetchedChildReference child 6 prepared.message.frame opened
  let output : FrameResult := ⟨terminal, bytes, none⟩
  if spill : terminal.gasMeter.stateGasCommittedSpill = 0 then
    let (settled, world) ← (runCreationAction (m := Id)
      (settleNonTop prepared.message.snapshot output spill) reached).toOption
    let (done, final) ← (runCreationAction (m := Id)
      (finishPreparedCreation cfg fetchedHeld fetchedRequest (by decide) prepared
        (settled.val.toChildOutcome settled.property)) world).toOption
    return (output, reached, done.val, final)
  else
    none

/-- Run the counted ordinary segment and keep only a `stop` boundary. Return its terminal frame,
output and reached world with the fuel left after the boundary action. -/
private def countedFetchedStop (ctx : FrameCtx) (fuel : Nat) (frame : Frame)
    (world : VmWorld Id) : Option ((Frame × Bytes × VmWorld Id) × Nat) :=
  match runVmChecked (ordinarySegmentCounted ctx fuel frame) world with
  | .ok (.ok ((.stop terminal output, left), reached)) => some ((terminal, output, reached), left)
  | _ => none

/-- Dropping the residual fuel from `countedFetchedStop` gives the reference stop loop at every
fuel, frame and world. -/
private theorem countedFetchedStop_erases (ctx : FrameCtx) (fuel : Nat) (frame : Frame)
    (world : VmWorld Id) :
    (countedFetchedStop ctx fuel frame world).map Prod.fst =
      runFetchedChildReference ctx fuel frame world := by
  induction fuel generalizing frame world with
  | zero => rfl
  | succ fuel ih =>
    rw [countedFetchedStop, ordinarySegmentCounted, ordinarySegmentWith_succ,
      runFetchedChildReference]
    unfold runCreationAction
    cases fetched : ((step ctx frame).run world).run with
    | error _ => rfl
    | ok pair =>
      obtain ⟨result, reached⟩ := pair
      cases result with
      | «continue» next => exact ih next reached
      | stop _ _ | revert _ _ | halt _ _ | call _ _ _ _ | create _ _ _ _ => rfl

/-- Increasing fuel preserves the reached `stop` frame, output and world, and adds the
increase to its recorded residual. -/
private theorem countedFetchedStop_completed_extension (ctx : FrameCtx) (fuel extra : Nat)
    (frame : Frame) (world : VmWorld Id) (terminal : Frame) (output : Bytes) (reached : VmWorld Id)
    (left : Nat)
    (completed :
      countedFetchedStop ctx fuel frame world = some ((terminal, output, reached), left)) :
    countedFetchedStop ctx (fuel + extra) frame world =
      some ((terminal, output, reached), left + extra) := by
  unfold countedFetchedStop at completed
  split at completed
  · rename_i stopped
    cases completed
    unfold countedFetchedStop
    rw [ordinarySegmentCounted_completed_extension ctx fuel extra frame world _ stopped]
    rfl
  · cases completed

/-- The fetched CREATE control through the counted segment with the given fuel. It returns the
complete observation and the fuel left after the child's stop. The result is `none` when a
phase fails, the child does not stop, or its committed state-gas spill is nonzero. -/
private def driveCountedCreation (fuel : Nat) :
    Option ((FrameResult × VmWorld Id × Frame × VmWorld Id) × Nat) := do
  let cfg := { ctlCfg with
    costs.opcodePush := 3, costs.opcodePush0 := 2,
    costs.memoryPerWord := 3, costs.opcodeTstore := 100 }
  let ctx := { testContext cfg none false with
    systemAddress := Address.ofNat 0xfffffffffffffffffffffffffffffffffffffffe }
  let child := childCtxOfCreate ctx fetchedRequest (by decide)
  let (prepared, opened) ← (runCreationAction (m := Id)
    (prepareCreationChild ctx fetchedHeld fetchedRequest (by decide)) fetchedWorld).toOption
  let ((terminal, bytes, reached), left) ←
    countedFetchedStop child fuel prepared.message.frame opened
  let output : FrameResult := ⟨terminal, bytes, none⟩
  if spill : terminal.gasMeter.stateGasCommittedSpill = 0 then
    let (settled, world) ← (runCreationAction (m := Id)
      (settleNonTop prepared.message.snapshot output spill) reached).toOption
    let (done, final) ← (runCreationAction (m := Id)
      (finishPreparedCreation cfg fetchedHeld fetchedRequest (by decide) prepared
        (settled.val.toChildOutcome settled.property)) world).toOption
    return ((output, reached, done.val, final), left)
  else
    none

/-- The fetched CREATE control at fuel six without its residual fuel. -/
private def driveFetchedCreation :
    Option (FrameResult × VmWorld Id × Frame × VmWorld Id) :=
  (driveCountedCreation 6).map Prod.fst

/-- The counted fetched CREATE control at fuel six equals the reference control, including
the reached and final worlds. -/
private theorem driveFetchedCreation_eq_reference :
    driveFetchedCreation = driveFetchedCreationReference := by
  unfold driveFetchedCreation driveCountedCreation driveFetchedCreationReference
  dsimp only
  change (Prod.fst <$> (_ : Option ((FrameResult × VmWorld Id × Frame × VmWorld Id) × Nat))) = _
  rw [map_bind]
  apply congrArg (fun continuation ↦ Option.bind _ continuation)
  funext preparedWorld
  obtain ⟨prepared, opened⟩ := preparedWorld
  let cfg := { ctlCfg with
    costs.opcodePush := 3, costs.opcodePush0 := 2,
    costs.memoryPerWord := 3, costs.opcodeTstore := 100 }
  let ctx := { testContext cfg none false with
    systemAddress := Address.ofNat 0xfffffffffffffffffffffffffffffffffffffffe }
  let child := childCtxOfCreate ctx fetchedRequest (by decide)
  have erase := countedFetchedStop_erases child 6 prepared.message.frame opened
  change _ = (runFetchedChildReference child 6 prepared.message.frame opened >>= _)
  rw [← erase]
  have some_bind {α β : Type} (value : α) (next : α → Option β) :
      (some value >>= next) = next value := rfl
  cases countedFetchedStop child 6 prepared.message.frame opened with
  | none => rfl
  | some stop =>
    obtain ⟨⟨terminal, output, reached⟩, left⟩ := stop
    simp only [Option.map_some, some_bind]
    by_cases zero : terminal.gasMeter.stateGasCommittedSpill = 0
    · simp only [dite_eq_left zero, map_bind, map_pure]
    · simp only [dite_eq_right zero]
      rfl

/-- Check the child stop, the resumed parent and the final world of the fetched CREATE control. -/
private def checkFetchedCreation
    (result : Option (FrameResult × VmWorld Id × Frame × VmWorld Id)) : Bool :=
  match result with
  | some (terminal, reached, parent, final) =>
    let target := fetchedRequest.contractAddress
    let slot : Bytes32 := FixedBytes.ofNat 0
    let digest := Hash32.ofBytes32
      (FixedBytes.ofNat 0xbc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a)
    terminal.frame.pc == 7 && terminal.output.toList == [0] &&
      terminal.frame.memory.toBytes == List.replicate 32 0 && reached.tx.rev.codeWrites.isEmpty &&
      meterFields terminal.frame.gasMeter == (1887, 17, 17, 0, 0, 0) &&
      reached.tx.rev.transient[(target, slot)]? == some (U256.ofNat 1) &&
      parent.pc == 1 && meterFields parent.gasMeter == (399, 0, 31, 5, 1524, 13) &&
      parent.memory.toBytes == fetchedHeld.memory.toBytes &&
      parent.stack.toList == [target.toU256, U256.ofNat 99] &&
      parent.returnData.toList.isEmpty &&
      final.tx.rev.transient[(target, slot)]? == some (U256.ofNat 1) &&
      (final.tx.rev.codeWrites[digest]?).any (·.toList == [0]) &&
      (final.tx.rev.accountWrites[target]?).join.any (fun account ↦
        account.nonce == 1 && account.balance == U256.ofNat 3 && account.codeHash == digest) &&
      (final.tx.rev.accountWrites[fetchedRequest.caller]?).join.any (fun account ↦
        account.nonce == 5 && account.balance == U256.ofNat 18)
  | none => false

#guard checkFetchedCreation driveFetchedCreation

#guard (driveCountedCreation 6).map Prod.snd == some 0

#guard match driveCountedCreation 9 with
  | some (result, left) => left == 3 && checkFetchedCreation (some result)
  | none => false

end FetchedCreationControl

/-- Apply the top message's reached terminal rule. Revert credits pending spill,
resets the reservoir to the baseline and clears the refund counter. Halt also
forfeits the remaining execution gas and clears the output. Committed spill is kept.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:450–469` and
`src/ethereum/forks/amsterdam/vm/gas.py:493–517,650–663` at the pin. -/
private def settleTopMessageResult : FrameResult → FrameResult
  | success@⟨_, _, none⟩ => success
  | ⟨frame, output, some .revert⟩ =>
    ⟨{ frame with gasMeter := restoreStateGas frame.gasMeter }, output, some .revert⟩
  | ⟨frame, _, some (.halt error)⟩ =>
    let restored := restoreStateGas frame.gasMeter
    let forfeited := forfeitRemainingGas restored (restoreStateGas_post frame.gasMeter).1
    ⟨{ frame with gasMeter := forfeited }, Bytes.empty, some (.halt error)⟩

/-- Top settlement keeps the incoming committed spill on every result. -/
private theorem settleTopMessage_keeps_committed (raw : FrameResult) :
    (settleTopMessageResult raw).frame.gasMeter.stateGasCommittedSpill =
      raw.frame.gasMeter.stateGasCommittedSpill := by
  obtain ⟨frame, output, error⟩ := raw
  cases error with
  | none => rfl
  | some error => cases error <;> rfl

/-- Top settlement keeps the incoming state gas baseline on every result. -/
private theorem settleTopMessage_keeps_baseline (raw : FrameResult) :
    (settleTopMessageResult raw).frame.gasMeter.stateGasBaseline =
      raw.frame.gasMeter.stateGasBaseline := by
  obtain ⟨frame, output, error⟩ := raw
  cases error with
  | none => rfl
  | some error => cases error <;> rfl

/-- Settle the top message as `settleTopMessage` does and pass `finish` the
settled result with the proof that settlement kept the state gas baseline.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:450–469` at the pin. -/
private def settleTopMessageWith {m : Type → Type} [Monad m] {α : Type}
    (saved : TxRevertible) (raw : FrameResult)
    (finish : (settled : FrameResult) →
      settled.frame.gasMeter.stateGasBaseline = raw.frame.gasMeter.stateGasBaseline → α) :
    VmM m α :=
  match raw.error with
  | none => pure (finish raw rfl)
  | some _ => do
    liftState (restoreTxState saved)
    pure (finish (settleTopMessageResult raw) (settleTopMessage_keeps_baseline raw))

/-- Settle the top message. Success returns the result unchanged. An error first
restores the saved transaction state and then applies `settleTopMessageResult`.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:450–469` at the pin. -/
private def settleTopMessage {m : Type → Type} [Monad m] (saved : TxRevertible)
    (raw : FrameResult) : VmM m FrameResult :=
  settleTopMessageWith saved raw fun settled _ ↦ settled

/-- At `Id`, settlement leaves a successful result and world unchanged. An error
installs the saved revertible state and returns the settled result. -/
private theorem settleTopMessage_run (saved : TxRevertible) (raw : FrameResult)
    (world : VmWorld Id) :
    ((settleTopMessage saved raw).run world).run =
      if raw.error.isSome then .ok (settleTopMessageResult raw, ⟨{ world.tx with rev := saved }⟩)
      else .ok (raw, world) := by
  obtain ⟨frame, output, error⟩ := raw
  cases error <;> rfl

/-- With no committed spill, top settlement agrees with the non-top settlement
on the result and the world. -/
private theorem settleTopMessage_agrees_nonTop (saved : TxRevertible) (raw : FrameResult)
    (zero : raw.frame.gasMeter.stateGasCommittedSpill = 0) (world : VmWorld Id) :
    ((settleTopMessage saved raw).run world).run =
      (((settleNonTop saved raw zero).run world).run).map
        (fun (reached, after) ↦ (reached.val, after)) := by
  obtain ⟨frame, output, error⟩ := raw
  cases error with
  | none => rfl
  | some error => cases error <;> rfl

private theorem settleTopMessage_controls :
    let saved := copyTxState (testInitial 60).tx
    let start := (testInitial 20).tx
    let reached : VmWorld Probe := ⟨{start with
      block.accountWrites := start.block.accountWrites.insert testMissing none
      obs.accountReads := start.obs.accountReads.insert testMissing}⟩
    let restored : VmWorld Probe := ⟨{reached.tx with rev := saved}⟩
    let frame := testFrame 19
    let reverted : Frame := {frame with gasMeter := ⟨26, 37, 37, 0, 0, 11⟩}
    let halted : Frame := {frame with gasMeter := ⟨0, 37, 37, 0, 0, 11⟩}
    let trace := [callerRead]
    ((((settleTopMessage saved ⟨frame, testInput, none⟩).run reached).run).run trace =
      (.ok (⟨frame, testInput, none⟩, reached), trace)) ∧
    ((((settleTopMessage saved ⟨frame, testInput, some .revert⟩).run reached).run).run trace =
      (.ok (⟨reverted, testInput, some .revert⟩, restored), trace)) ∧
    ((((settleTopMessage saved ⟨frame, testInput, some (.halt (.invalidOpcode 0xfe))⟩).run
      reached).run).run trace =
      (.ok (⟨halted, Bytes.empty, some (.halt (.invalidOpcode 0xfe))⟩, restored), trace)) :=
  ⟨rfl, rfl, rfl⟩

/-- A raw terminal frame result whose state gas baseline fits the reservoir. -/
private abbrev TopMessageTerminal (reservoir : Nat) :=
  { raw : FrameResult // raw.frame.gasMeter.stateGasBaseline ≤ reservoir }

/-- Checked executor for an ordinary top message. From the reached context,
frame and world it returns the raw terminal result, with its baseline bound,
and the reached world. -/
private abbrev TopOrdinaryContinuation (m : Type → Type) :=
  (ctx : FrameCtx) → Frame → VmWorld m →
    CheckedT VmFault m (TopMessageTerminal ctx.txEnv.stateGasReservoir × VmWorld m)

/-- Continue one ordinary top message from its reached entry world, settle its
returned frame against the entry snapshot, and project the settled output.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:414–469,295–321`. -/
private def continueTopOrdinary {m : Type → Type} [Monad m]
    (execute : TopOrdinaryContinuation m) (ctx : FrameCtx) (opened : Frame)
    (saved : TxRevertible) (paid : AddrSet) (world : VmWorld m) :
    CheckedT VmFault m ((TransactionOutput × AddrSet) × VmWorld m) :=
  ExceptT.mk <| ExceptT.mk do
    match ← (execute ctx opened world).run.run with
    | .error problem => pure (.error problem)
    | .ok (.error fault) => pure (.ok (.error fault))
    | .ok (.ok (raw, reached)) =>
      let settle := settleTopMessageWith saved raw.val fun result baseline ↦
        (⟨result, by simpa only [baseline] using raw.property⟩ :
          TopMessageTerminal ctx.txEnv.stateGasReservoir)
      match ← (settle.run reached).run with
      | .error fault => pure (.ok (.error fault))
      | .ok (settled, after) =>
        let output :=
          projectTopLevelOutput settled.val ctx.txEnv.stateGasReservoir settled.property
        pure (.ok (output.map fun done ↦ ((done, paid), after)))

/-- Select the ordinary continuation using the reached frame and snapshot
returned by `prepareTopDispatch`. The other selections remain with the caller. -/
private def continueTopMessage? {m : Type → Type} [Monad m]
    (execute : TopOrdinaryContinuation m) (dispatch : TopDispatch) (world : VmWorld m) :
    Option (CheckedT VmFault m ((TransactionOutput × AddrSet) × VmWorld m)) :=
  match dispatch with
  | .call ctx _ selection paid =>
    match selection.branch with
    | .loop saved => some (continueTopOrdinary execute ctx selection.reached saved paid world)
    | .disabled | .ran _ => none
  | .halt .. | .create .. => none

/-- The complete `Id` equation of the ordinary continuation: errors skip
settlement, and a returned frame is settled and then projected. -/
private theorem continueTopOrdinary_run (execute : TopOrdinaryContinuation Id)
    (ctx : FrameCtx) (opened : Frame) (saved : TxRevertible) (paid : AddrSet)
    (world : VmWorld Id) :
    (continueTopOrdinary execute ctx opened saved paid world).run.run =
      match (execute ctx opened world).run.run with
      | .error problem => .error problem
      | .ok (.error fault) => .ok (.error fault)
      | .ok (.ok (raw, reached)) =>
        let settled := settleTopMessageResult raw.val
        let after := if raw.val.error.isSome then ⟨{ reached.tx with rev := saved }⟩ else reached
        let bounded : settled.frame.gasMeter.stateGasBaseline ≤ ctx.txEnv.stateGasReservoir :=
          by simpa only [settled, settleTopMessage_keeps_baseline] using raw.property
        .ok ((projectTopLevelOutput settled ctx.txEnv.stateGasReservoir bounded).map
          (fun done ↦ ((done, paid), after))) := by
  unfold continueTopOrdinary
  generalize (execute ctx opened world).run.run = returned
  rcases returned with problem | returned
  · rfl
  · rcases returned with fault | ⟨⟨⟨frame, output, error⟩, bounded⟩, reached⟩
    · rfl
    · cases error <;> rfl

/-- The selector continues a `.loop` selection with its saved snapshot. -/
private theorem continueTopMessage_selects_loop {m : Type → Type} [Monad m]
    (execute : TopOrdinaryContinuation m) (ctx : FrameCtx) (opening : Frame)
    (selection : MeteredDispatch opening) (paid : AddrSet) (world : VmWorld m)
    (saved : TxRevertible) (ordinary : selection.branch = .loop saved) :
    continueTopMessage? execute (.call ctx opening selection paid) world =
      some (continueTopOrdinary execute ctx selection.reached saved paid world) := by
  simp only [continueTopMessage?, ordinary]

/-- The selector leaves the other selections to the caller. -/
private theorem continueTopMessage_other_selections {m : Type → Type} [Monad m]
    (execute : TopOrdinaryContinuation m) (ctx : FrameCtx) (opening : Frame)
    (chosen : CertifiedPrecompileResult opening) (output : TransactionOutput)
    (paid : AddrSet) (world : VmWorld m) :
    continueTopMessage? execute (.halt output paid) world = none ∧
    continueTopMessage? execute (.create ctx opening paid) world = none ∧
    continueTopMessage? execute (.call ctx opening ⟨opening, rfl, .disabled⟩ paid) world = none ∧
    continueTopMessage? execute (.call ctx opening ⟨opening, rfl, .ran chosen⟩ paid) world =
      none :=
  ⟨rfl, rfl, rfl, rfl⟩

section TopOrdinaryControls

private def topOrdinaryContext : FrameCtx :=
  let ctx := testContext preparationTestConfig (some testMissing) false
  { ctx with txEnv.stateGasReservoir := 48 }

private def topOrdinaryOpening : Frame := testFrame 19

private def topOrdinaryReached : Frame :=
  let logged := emitTransferLog topOrdinaryOpening testSystem HashConsts.literals.transferTopic
    testCaller testTarget (U256.ofNat 3)
  { logged with
    pc := 41
    returnData := Bytes.ofList [0x91, 0x37]
    accountsToDelete := (∅ : AddrSet).insert testTarget }

private def topOrdinaryAfter (world : VmWorld Probe) : VmWorld Probe :=
  let tx := world.tx
  ⟨{ tx with
    rev.transient := tx.rev.transient.insert (testTarget, FixedBytes.ofNat 29) (U256.ofNat 41)
    block.accountWrites := tx.block.accountWrites.insert testMissing none
    obs.accountReads := tx.obs.accountReads.insert testMissing }⟩

private def topOrdinaryMarker (ctx : FrameCtx) (frame : Frame) : List UInt8 × MeterFields :=
  (ctx.callData.toList ++ frame.returnData.toList, meterFields frame.gasMeter)

private def topOrdinaryFixtureExecute
    (reply : CheckedResult VmFault (Int × Option FrameError)) : TopOrdinaryContinuation Probe :=
  fun ctx opened world ↦ ExceptT.mk <| ExceptT.mk do
    modify (· ++ [topOrdinaryMarker ctx opened])
    match reply with
    | .error problem => pure (.error problem)
    | .ok (.error fault) => pure (.ok (.error fault))
    | .ok (.ok (refund, error)) =>
      if bounded : opened.gasMeter.stateGasBaseline ≤ ctx.txEnv.stateGasReservoir then
        let terminal := { opened with gasMeter.refundCounter := refund }
        pure (.ok (.ok (⟨⟨terminal, testInput, error⟩, bounded⟩, topOrdinaryAfter world)))
      else pure (.error (.fuelExhausted ctx.depth))

private def topOrdinarySaved : TxRevertible := copyTxState (testInitial 60).tx
private def topOrdinaryWorld : VmWorld Probe := testInitial 20
private def topOrdinaryPaid : AddrSet := (∅ : AddrSet).insert testMissing
private def topOrdinaryTrace :=
  [callerRead, topOrdinaryMarker topOrdinaryContext topOrdinaryReached]

private def topOrdinaryFixtureRun (reply : CheckedResult VmFault (Int × Option FrameError)) :=
  let selected : MeteredDispatch topOrdinaryOpening :=
    ⟨topOrdinaryReached, rfl, .loop topOrdinarySaved⟩
  let dispatch := TopDispatch.call topOrdinaryContext topOrdinaryOpening selected topOrdinaryPaid
  (continueTopMessage? (topOrdinaryFixtureExecute reply) dispatch topOrdinaryWorld).map
    fun action ↦ action.run.run.run [callerRead]

private theorem topOrdinary_success_control :
    let output : TransactionOutput := ⟨19, 5, topOrdinaryReached.logs,
      topOrdinaryReached.accountsToDelete, none, testInput, 31, 35⟩
    topOrdinaryFixtureRun (.ok (.ok (5, none))) =
      some (.ok (.ok ((output, topOrdinaryPaid), topOrdinaryAfter topOrdinaryWorld)),
        topOrdinaryTrace) := rfl

private theorem topOrdinary_revert_control :
    let output : TransactionOutput := ⟨26, 0, .empty, ∅, some .revert, testInput, 37, 22⟩
    let after := topOrdinaryAfter topOrdinaryWorld
    let restored : VmWorld Probe := ⟨{ after.tx with rev := topOrdinarySaved }⟩
    topOrdinaryFixtureRun (.ok (.ok (-3, some .revert))) =
      some (.ok (.ok ((output, topOrdinaryPaid), restored)), topOrdinaryTrace) := rfl

private theorem topOrdinary_halt_control :
    let error := some (.halt (.invalidOpcode 0xfe))
    let output : TransactionOutput := ⟨0, 0, .empty, ∅, error, Bytes.empty, 37, 22⟩
    let after := topOrdinaryAfter topOrdinaryWorld
    let restored : VmWorld Probe := ⟨{ after.tx with rev := topOrdinarySaved }⟩
    topOrdinaryFixtureRun (.ok (.ok (-3, error))) =
      some (.ok (.ok ((output, topOrdinaryPaid), restored)), topOrdinaryTrace) := rfl

private theorem topOrdinary_fuel_control :
    topOrdinaryFixtureRun (.error (.fuelExhausted 17)) =
      some (.error (.fuelExhausted 17), topOrdinaryTrace) := rfl

private theorem topOrdinary_vm_fault_control :
    let fault : VmFault := .state (.witness (.missing .leaf))
    topOrdinaryFixtureRun (.ok (.error fault)) =
      some (.ok (.error fault), topOrdinaryTrace) := rfl

private theorem topOrdinary_projection_fault_control :
    topOrdinaryFixtureRun (.ok (.ok (-3, none))) =
      some (.ok (.error (.u256Overflow .refundCounter)), topOrdinaryTrace) := rfl

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

-- A bounded client of the maintained ordinary fetch segment. This control uses
-- a stop-only fixture and checks the resulting meter when it supplies the premise.
private def topOrdinaryFetchedStop : TopOrdinaryContinuation Probe :=
  fun ctx opening world ↦ ExceptT.mk <| ExceptT.mk do
    match ← runVmChecked (ordinarySegment ctx 1 opening) world with
    | .error problem => pure (.error problem)
    | .ok (.error fault) => pure (.ok (.error fault))
    | .ok (.ok (.stop frame bytes, reached)) =>
      if bounded : frame.gasMeter.stateGasBaseline ≤ ctx.txEnv.stateGasReservoir then
        pure (.ok (.ok (⟨⟨frame, bytes, none⟩, bounded⟩, reached)))
      else pure (.error (.fuelExhausted ctx.depth))
    | .ok (.ok _) => pure (.error (.fuelExhausted ctx.depth))

private def topOrdinaryPreparedRun : Probe
    (Option (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld Probe))) := do
  let context := topOrdinaryContext
  let tx := { context.txEnv with
    recipient := testMissing
    value := U256.ofNat 3
    executionGasGrant := 19 }
  let env : RunnerEnv Probe := ⟨testTable, preparationTestConfig, testSystem⟩
  match ←
      ((prepareTopDispatch env context.blockEnv tx topOrdinaryPaid).run (tracedWorld 30)).run with
  | .error fault => pure (some (.ok (.error fault)))
  | .ok (selection, reached) =>
    match continueTopMessage? topOrdinaryFetchedStop selection reached with
    | none => pure none
    | some action => some <$> action.run.run

private def topOrdinaryPreparedFields : Option (List Nat × List (List UInt8 × MeterFields)) :=
  match topOrdinaryPreparedRun.run [] with
  | (some (.ok (.ok ((output, paid), after))), trace) => do
    let caller ← observedWrite after testCaller
    let target ← observedWrite after testMissing
    if output.error.isNone && output.returnData.toList.isEmpty &&
      output.accountsToDelete.toList.isEmpty && paid.toList == [testMissing] then
      pure ([output.gasLeft, output.refundCounter, output.stateGasLeft,
        output.stateGasUsed.toNat, output.logs.toList.length, caller, target], trace)
    else none
  | _ => none

#guard topOrdinaryPreparedFields ==
  some ([19, 0, 48, 0, 1, 27, 18], [targetRead, targetRead, targetRead, callerRead, targetRead])

end TopOrdinaryControls

/-- Save the outer creation snapshot before the destination reset and capture
the inner snapshot during the subsequent message preparation.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:339–358,414–431` at the pin. -/
private def prepareTopInit {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m (PreparedCreation opening) :=
  prepareCreationFrame ctx opening

/-- Erasing the certificate from `prepareTopInit` gives `rawCreationFrame`. -/
private theorem prepareTopInit_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld m) :
    eraseCreationResult <$> runCreationAction (prepareTopInit ctx opening) world =
      runCreationAction (rawCreationFrame ctx opening) world :=
  prepareCreationFrame_erases ctx opening world

/-- Apply the top-level deposit at the reached meter. The continuation may
carry its baseline equality forward to the output projection.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:361–392` at the pin. -/
private def finishTopCodeDepositWith {m : Type → Type} [Monad m] [KeccakQuery m] {α : Type}
    (cfg : VmConfig) (target : Address) (outer : TxRevertible) (raw : FrameResult)
    (finish : (result : FrameResult) →
      result.frame.gasMeter.stateGasBaseline = raw.frame.gasMeter.stateGasBaseline → α) :
    VmM m α := do
  match raw.error with
  | some _ =>
    liftState (restoreTxState outer)
    pure (finish raw rfl)
  | none =>
    match charged : chargeCodeDeposit (.ofConfig cfg) raw.output raw.frame.gasMeter with
    | .error (failure, reached) =>
      let facts :=
        charged ▸ charge_code_deposit_facts (.ofConfig cfg) raw.output raw.frame.gasMeter
      let failed : FrameResult :=
        ⟨{raw.frame with gasMeter := reached}, raw.output, some (.halt failure)⟩
      settleTopMessageWith outer failed fun settled baseline ↦
        finish settled (baseline.trans facts.baseline)
    | .ok paid =>
      let facts :=
        charged ▸ charge_code_deposit_facts (.ofConfig cfg) raw.output raw.frame.gasMeter
      let code := raw.output.toByteArray
      let digest ← KeccakQuery.keccak (m := VmM m) code
      liftState (setCode target code digest)
      pure (finish ⟨{raw.frame with gasMeter := paid}, raw.output, none⟩ facts.baseline)

/-- `finishTopCodeDepositWith` without the baseline equation. -/
private def finishTopCodeDeposit {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : VmConfig) (target : Address) (outer : TxRevertible) (raw : FrameResult) :
    VmM m FrameResult :=
  finishTopCodeDepositWith cfg target outer raw fun result _ ↦ result

/-- Settle the top-level init result against the inner snapshot, then apply the
deposit against the outer snapshot. The result keeps the reservoir bound of
the supplied terminal. EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:361–392,450–469`
at the pin. -/
private def finishTopCreation {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : VmConfig) (target : Address) (inner outer : TxRevertible) {reservoir : Nat}
    (raw : TopMessageTerminal reservoir) : VmM m (TopMessageTerminal reservoir) := do
  let settled ← settleTopMessageWith inner raw.val
    fun result baseline ↦ (⟨result, baseline⟩ : {r : FrameResult //
      r.frame.gasMeter.stateGasBaseline = raw.val.frame.gasMeter.stateGasBaseline})
  finishTopCodeDepositWith cfg target outer settled.val fun result baseline ↦
    ⟨result, by rw [baseline, settled.property]; exact raw.property⟩

/-- Mapping over `settleTopMessageWith` composes the map into its continuation. -/
private theorem settleTopMessageWith_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (saved : TxRevertible) (raw : FrameResult)
    (finish : (settled : FrameResult) → settled.frame.gasMeter.stateGasBaseline =
      raw.frame.gasMeter.stateGasBaseline → α) (erase : α → β) :
    erase <$> settleTopMessageWith (m := m) saved raw finish =
      settleTopMessageWith saved raw (fun settled baseline ↦ erase (finish settled baseline)) := by
  unfold settleTopMessageWith
  split <;> simp only [map_bind, map_pure]

/-- Mapping over `finishTopCodeDepositWith` composes the map into its
continuation. -/
private theorem finishTopCodeDepositWith_map {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] {α β : Type} (cfg : VmConfig) (target : Address) (outer : TxRevertible)
    (raw : FrameResult) (finish : (result : FrameResult) →
      result.frame.gasMeter.stateGasBaseline = raw.frame.gasMeter.stateGasBaseline → α)
    (erase : α → β) :
    erase <$> finishTopCodeDepositWith (m := m) cfg target outer raw finish =
      finishTopCodeDepositWith cfg target outer raw
        (fun result baseline ↦ erase (finish result baseline)) := by
  unfold finishTopCodeDepositWith
  split
  · simp only [map_bind, map_pure]
  · split
    · simp only [settleTopMessageWith_map]
    · simp only [map_bind, map_pure]

/-- Erasing the reservoir bound from `finishTopCreation` gives settlement
followed by the plain deposit. -/
private theorem finishTopCreation_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m]
    (cfg : VmConfig) (target : Address) (inner outer : TxRevertible) {reservoir : Nat}
    (raw : TopMessageTerminal reservoir) :
    Subtype.val <$> finishTopCreation (m := m) cfg target inner outer raw =
      (settleTopMessage inner raw.val >>= finishTopCodeDeposit cfg target outer) := by
  unfold finishTopCreation
  simp only [map_bind, finishTopCodeDepositWith_map]
  have noCertificate := settleTopMessageWith_map (m := m) inner raw.val
    (fun result baseline ↦ (⟨result, baseline⟩ : {r : FrameResult //
      r.frame.gasMeter.stateGasBaseline = raw.val.frame.gasMeter.stateGasBaseline})) Subtype.val
  change _ = settleTopMessage inner raw.val at noCertificate
  rw [← noCertificate, bind_map_left]
  rfl

/-- The run form of `finishTopCreation_erases`. -/
private theorem finishTopCreation_run {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (cfg : VmConfig) (target : Address) (inner outer : TxRevertible) {reservoir : Nat}
    (raw : TopMessageTerminal reservoir) (world : VmWorld m) :
    (fun outcome : Except VmFault (TopMessageTerminal reservoir × VmWorld m) ↦
      outcome.map fun (result, reached) ↦ (result.val, reached)) <$>
        ((finishTopCreation cfg target inner outer raw).run world).run =
      (((settleTopMessage inner raw.val >>= finishTopCodeDeposit cfg target outer).run
        world).run) := by
  rw [← finishTopCreation_erases cfg target inner outer raw]
  rw [StateT.run_map, ExceptT.run_map]

section TopCreationControls

private local instance : KeccakQuery DepositProbe where
  keccak bytes := do
    modify (· ++ [.keccak bytes.toList])
    pure returnedDigest

private local instance : BEq DepositEvent where
  beq
    | .keccak a, .keccak b => a == b
    | .account a, .account b => a == b
    | _, _ => false

private def topInitControl (targetFault senderFault : Bool) :=
  let target := preparationTarget false
  let code := (preparationReq false 2).initCode
  let ctx := {testContext ctlCfg none false with
    caller := preparationSender, currentTarget := target, value := U256.ofNat 2,
    callData := Bytes.empty, code, jumpdests := validJumpDestinations code}
  let opening := depositFrame ⟨103, 37, 41, 5, 6, 0⟩
  let world := preparationWorld false targetFault senderFault
  (runCreationAction (prepareTopInit ctx opening) world).run []

private def topInitSuccess : Bool :=
  match topInitControl false false with
  | (.ok (prepared, reached), trace) =>
    let target := preparationTarget false
    let snapshot := prepared.message.snapshot
    let opening := prepared.message.frame
    let codeWrites := reached.tx.rev.codeWrites
    trace == [37, 19] &&
    (prepared.outer.storageWrites[target]?).any (fun slots ↦
      slots[preparationKey]? == some (U256.ofNat 91)) &&
    (prepared.outer.accountWrites[target]?).isNone &&
    !prepared.outer.storageClears.contains target &&
    snapshot.storageClears.contains target &&
    (snapshot.storageWrites[target]?).isNone &&
    (preparationAccount snapshot target).any (fun a ↦ a.nonce == 1 && a.balance.toNat == 5) &&
    (preparationAccount reached.tx.rev target).any
      (fun a ↦ a.nonce == 1 && a.balance.toNat == 7) &&
    (preparationAccount reached.tx.rev preparationSender).any
      (fun a ↦ a.nonce == 6 && a.balance.toNat == 69) &&
    reached.tx.obs.createdAccounts.contains target &&
    reached.tx.obs.storageReads.contains (target, preparationKey) &&
    opening.pc == 3 && opening.logs.toList.length == 1 && opening.returnData.toList == [0x73] &&
    meterFields opening.gasMeter == (103, 37, 41, 5, 6, 0) && codeWrites.isEmpty
  | _ => false

private theorem topInit_firstFault :
    (topInitControl true true).1 = .error (.state (.witness preparationWitness)) ∧
      (topInitControl true true).2 = [37] :=
  ⟨rfl, rfl⟩

private theorem topInit_transferFault :
    (topInitControl false true).1 = .error (.state (.witness preparationWitness)) ∧
      (topInitControl false true).2 = [37, 19] :=
  ⟨rfl, rfl⟩

#guard topInitSuccess

private def runTopDepositControl (deny : Bool) (gas : Nat) (code : List UInt8)
    (error : Option FrameError) :=
  let outer := depositWorld deny
  let inner := {outer with tx.rev.storageClears := outer.tx.rev.storageClears.insert depositTarget}
  let reached :=
    {inner with tx.obs.createdAccounts := inner.tx.obs.createdAccounts.insert depositTarget}
  let terminal : TopMessageTerminal 17 := ⟨⟨depositFrame ⟨gas, 0, 17, -3, 2, 11⟩,
    Bytes.ofList code, error⟩, Nat.le_refl _⟩
  let action :=
    finishTopCreation ctlCfg depositTarget (copyTxState inner.tx) (copyTxState outer.tx) terminal
  ((action.run reached).run).run []

private def topDepositSuccess : Bool :=
  match runTopDepositControl false 2000 [0x2a] none with
  | (.ok (done, world), trace) =>
    let g := done.val.frame.gasMeter
    let account := (world.tx.rev.accountWrites[depositTarget]?).join
    let code := world.tx.rev.codeWrites[returnedDigest]?
    trace == [.keccak [0x2a], .account depositTarget] &&
    done.val.error.isNone && done.val.output.toList == [0x2a] &&
    done.val.frame.returnData.toList == [0x73] &&
    g.gasLeft == 464 && g.stateGasLeft == 0 && g.stateGasBaseline == 17 &&
    g.refundCounter == -3 && g.stateGasSpilled == 1532 && g.stateGasCommittedSpill == 11 &&
    account.any (fun a ↦ a.nonce == 5 && a.balance.toNat == 71 && a.codeHash == returnedDigest) &&
    code.any (fun b ↦ b.toList == [0x2a]) &&
    decide (depositTarget ∈ world.tx.obs.createdAccounts) &&
    decide (depositTarget ∈ world.tx.rev.storageClears) &&
    decide (depositOther ∈ world.tx.rev.storageClears)
  | _ => false

private def topDepositRollback (gas : Nat) (code : List UInt8) (error : Option FrameError)
    (expected : FrameError) (output : List UInt8) (left : Nat) : Bool :=
  match runTopDepositControl true gas code error with
  | (.ok (done, world), trace) =>
    let g := done.val.frame.gasMeter
    let rightError := match done.val.error, expected with
      | some .revert, .revert => true
      | some (.halt .outOfGas), .halt .outOfGas => true
      | some (.halt .invalidContractPrefix), .halt .invalidContractPrefix => true
      | _, _ => false
    trace.isEmpty && rightError && done.val.output.toList == output &&
    done.val.frame.returnData.toList == [0x73] &&
    g.gasLeft == left && g.stateGasBaseline == 17 && g.stateGasLeft == 17 &&
    g.refundCounter == 0 && g.stateGasSpilled == 0 && g.stateGasCommittedSpill == 11 &&
    decide (depositTarget ∈ world.tx.obs.createdAccounts) &&
    !decide (depositTarget ∈ world.tx.rev.storageClears) &&
    decide (depositOther ∈ world.tx.rev.storageClears) &&
    (world.tx.rev.accountWrites[depositTarget]?).isNone && world.tx.rev.codeWrites.isEmpty
  | _ => false

private def topDepositWitnessFault : Bool :=
  match runTopDepositControl true 2000 [0x2a] none with
  | (.error (.state (.witness (.missing (.node missing)))), trace) =>
    missing == depositHash 37 && trace == [.keccak [0x2a], .account depositTarget]
  | _ => false

#guard topDepositSuccess
#guard topDepositRollback 301 [0xef, 0x71] (some .revert) .revert [0xef, 0x71] 303
#guard topDepositRollback 0 [0xef] none (.halt .invalidContractPrefix) [] 0
#guard topDepositRollback 5 [0x2a] none (.halt .outOfGas) [] 0
#guard topDepositRollback 1535 [0x2a] none (.halt .outOfGas) [] 0
#guard topDepositWitnessFault

end TopCreationControls

/-- A dispatch that opens a frame keeps the supplied configuration, a baseline
at most the transaction reservoir and a potential at most the execution gas
grant. A halt carries no bound. -/
private def DispatchOpeningFits (cfg : VmConfig) : TopDispatch → Prop
  | .halt .. => True
  | .create ctx frame _ => ctx.config = cfg ∧
      frame.gasMeter.stateGasBaseline ≤ ctx.txEnv.stateGasReservoir ∧
      frame.gasMeter.phi ≤ ctx.txEnv.executionGasGrant
  | .call ctx _ selection _ => ctx.config = cfg ∧
      selection.reached.gasMeter.stateGasBaseline ≤ ctx.txEnv.stateGasReservoir ∧
      selection.reached.gasMeter.phi ≤ ctx.txEnv.executionGasGrant

private abbrev BoundedTopDispatch (cfg : VmConfig) :=
  {result : TopDispatch // DispatchOpeningFits cfg result}

/-- `prepareTopDispatch` with `DispatchOpeningFits` for the reached opening. The
call selection keeps the opening meter. -/
private def prepareTopDispatchBounded {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment) (paid : AddrSet) :
    VmM m (BoundedTopDispatch env.vm) := do
  match ← prepareTopLevelBounded env be te paid with
  | .error (output, entryPaid) => pure ⟨.halt output entryPaid, trivial⟩
  | .ok prepared =>
    let ctx := prepared.val.1
    let opening := prepared.val.2.1
    let reachedPaid := prepared.val.2.2
    have bound : opening.gasMeter.stateGasBaseline ≤ ctx.txEnv.stateGasReservoir := by
      simpa only [ctx, opening, prepared.property.2.1] using prepared.property.2.2.1
    have potential : opening.gasMeter.phi ≤ ctx.txEnv.executionGasGrant := by
      simpa only [ctx, opening, prepared.property.2.1] using prepared.property.2.2.2
    if te.isCreate then
      pure ⟨.create ctx opening reachedPaid, prepared.property.1, bound, potential⟩
    else
      let selected ← prepareMeteredDispatch env ctx opening
      let selectedBound := congrArg GasMeter.stateGasBaseline selected.meter_eq
      let selectedPotential := congrArg GasMeter.phi selected.meter_eq
      pure ⟨.call ctx opening selected reachedPaid, prepared.property.1,
        selectedBound.symm ▸ bound, selectedPotential.symm ▸ potential⟩

/-- Erasing the bound from `prepareTopDispatchBounded` gives `prepareTopDispatch`. -/
private theorem prepareTopDispatchBounded_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paid : AddrSet) :
    Subtype.val <$> prepareTopDispatchBounded env be te paid =
      prepareTopDispatch env be te paid := by
  unfold prepareTopDispatchBounded prepareTopDispatch
  apply mapBindErase (Except.map Subtype.val) Subtype.val
  · exact prepareTopLevelBounded_erases env be te paid
  · intro result
    cases result with
    | error halt =>
      cases halt
      simp only [Except.map, map_pure]
    | ok prepared =>
      rcases prepared with ⟨⟨ctx, opening, reachedPaid⟩, _, agreement, bounded, potential⟩
      simp only [Except.map]
      split <;> simp only [map_bind, map_pure]

section OpeningPotentialControls

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def openingPotentialCodeHash : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat 97)
private def openingPotentialCodeRead : List UInt8 × MeterFields := ([0x62], (0, 0, 0, 0, 0, 0))

private def openingPotentialWorld (denied : Bool) : VmWorld Probe :=
  let hashes := HashConsts.literals
  let preState : PreState Probe :=
    ⟨fun address trace ↦
      let isCaller := address = testCaller
      let answer : Except WitnessError (Option Account) :=
        if denied && !isCaller then .error (.missing .leaf)
        else if isCaller then .ok (some ⟨0, U256.ofNat 30, hashes.emptyCodeHash⟩)
        else if address = testTarget then .ok (some ⟨0, U256.zero, openingPotentialCodeHash⟩)
        else .ok none
      (answer, trace ++ [if isCaller then callerRead else targetRead]),
    fun _ _ ↦ pure (.ok U256.zero),
    fun _ trace ↦ (.ok ((Bytes.ofList [0xef, 0x01, 0x00] ++ testMissing.toBytes).toByteArray),
      trace ++ [openingPotentialCodeRead]),
    fun _ ↦ pure (.ok hashes.emptyCodeHash)⟩
  ⟨TxState.new (BlockState.new preState hashes)⟩

private def openingPotentialConfig : VmConfig :=
  { preparationTestConfig with
    costs.coldAccountAccess := 9
    stateCosts := ⟨1, 35, 0, 0⟩ }

private def openingPotentialCase (creating delegated : Bool) (grant : Nat) :
    TransactionEnvironment :=
  let tx := (testContext openingPotentialConfig none false).txEnv
  { tx with
    isCreate := creating
    recipient := if delegated then testTarget else testMissing
    executionGasGrant := grant
    stateGasReservoir := 20
    value := if !creating && !delegated then U256.ofNat 3 else U256.zero
    authorizations := if delegated then
      #[⟨U256.ofNat 999, testMissing, U64.zero, U8.zero, U256.zero, U256.zero⟩] else #[] }

private def openingPotentialSummary : TopDispatch → List Nat
  | .halt result _ => [0, result.gasLeft, result.stateGasLeft, result.refundCounter]
  | .create _ frame _ =>
    [1, frame.gasMeter.phi, frame.gasMeter.gasLeft, frame.gasMeter.stateGasSpilled]
  | .call _ _ selected _ =>
    [2, selected.reached.gasMeter.phi, selected.reached.gasMeter.gasLeft,
      selected.reached.gasMeter.stateGasSpilled]

private def observeOpeningPotential (creating delegated : Bool) (grant : Nat)
    (denied : Bool := false) :
    List Nat × Bool × List (List UInt8 × MeterFields) :=
  let env : RunnerEnv Probe := ⟨testTable, openingPotentialConfig, testSystem⟩
  let be := (testContext openingPotentialConfig none false).blockEnv
  let te := openingPotentialCase creating delegated grant
  let before := openingPotentialWorld denied
  let (observed, trace) := (((prepareTopDispatchBounded env be te ∅).run before).run).run []
  match observed with
  | .ok (selected, _) => (openingPotentialSummary selected.val, false, trace)
  | .error (.state (.witness (.missing .leaf))) => ([], true, trace)
  | .error _ => ([], false, trace)

#guard (observeOpeningPotential false true 40).1 == [2, 31, 31, 0]
#guard (observeOpeningPotential false true 40).2.2.contains openingPotentialCodeRead
#guard (observeOpeningPotential false false 40).1 == [2, 40, 25, 15]
#guard (observeOpeningPotential true false 40).1 == [1, 40, 25, 15]
#guard (observeOpeningPotential false false 9).1 == [0, 0, 20, 0]
#guard (observeOpeningPotential false true 40 true).2.1

end OpeningPotentialControls

/-- Supplied executor for a reached top-level frame. It takes the runner environment,
the caller's budget, the context and the opening frame. A returned frame result has the
state gas baseline of the opening frame. -/
private abbrev TopFrameExecution (m : Type → Type) [Monad m] :=
  RunnerEnv m → BudgetPolicy → (ctx : FrameCtx) → (opening : Frame) →
    RunM m {r : FrameResult //
      r.frame.gasMeter.stateGasBaseline = opening.gasMeter.stateGasBaseline}

/-- Project a bounded terminal result with `projectTopLevelOutput` and pair the output
with `paid`. A projection fault is raised as a VM fault. -/
private def returnTopOutput {m : Type → Type} [Monad m] (reservoir : Nat)
    (result : TopMessageTerminal reservoir) (paid : AddrSet) :
    RunM m (TransactionOutput × AddrSet) :=
  match projectTopLevelOutput result.val reservoir result.property with
  | .error fault => ExceptT.lift (throw fault : VmM m (TransactionOutput × AddrSet))
  | .ok output => pure (output, paid)

/-- Run the supplied executor once on the opening frame with the caller's budget. The
returned baseline equality carries `bound` to the terminal result. Apply `finish` to that
result and project the output with `paid`. -/
private def executeTopFrameThrough {m : Type → Type} [Monad m]
    (execute : TopFrameExecution m) (env : RunnerEnv m) (budget : BudgetPolicy)
    (ctx : FrameCtx) (opening : Frame) (paid : AddrSet)
    (bound : opening.gasMeter.stateGasBaseline ≤ ctx.txEnv.stateGasReservoir)
    (finish : TopMessageTerminal ctx.txEnv.stateGasReservoir →
      VmM m (TopMessageTerminal ctx.txEnv.stateGasReservoir)) :
    RunM m (TransactionOutput × AddrSet) := do
  let terminal ← execute env budget ctx opening
  let raw : TopMessageTerminal ctx.txEnv.stateGasReservoir :=
    ⟨terminal.val, by rw [terminal.property]; exact bound⟩
  let settled ← ExceptT.lift (finish raw)
  returnTopOutput ctx.txEnv.stateGasReservoir settled paid

/-- Continue a bounded top dispatch. A typed preparation halt returns its output and
paid set. A creation prepares the init frame, runs the executor on the reached frame and
finishes against the inner and outer snapshots. An ordinary call runs the executor on the
reached frame and settles against the saved snapshot. A disabled precompile hit projects
empty output on the reached frame. A precompile that ran projects its certified result. -/
private def continueBoundedTop {m : Type → Type} [Monad m] [KeccakQuery m]
    (execute : TopFrameExecution m) (env : RunnerEnv m) (budget : BudgetPolicy)
    (dispatch : BoundedTopDispatch env.vm) : RunM m (TransactionOutput × AddrSet) :=
  match selected : dispatch.val with
  | .halt output paid => pure (output, paid)
  | .create ctx opening paid => do
    have bound := (selected ▸ dispatch.property :
      DispatchOpeningFits env.vm (.create ctx opening paid)).2.1
    let entry ← ExceptT.lift (prepareTopInit ctx opening)
    let reached := entry.message.frame
    have reachedBound : reached.gasMeter.stateGasBaseline ≤ ctx.txEnv.stateGasReservoir :=
      congrArg GasMeter.stateGasBaseline entry.message.meter_eq |>.symm ▸ bound
    executeTopFrameThrough execute env budget ctx reached paid reachedBound
      (finishTopCreation ctx.config ctx.currentTarget entry.message.snapshot entry.outer)
  | .call ctx opening selection paid =>
    have bound := (selected ▸ dispatch.property :
      DispatchOpeningFits env.vm (.call ctx opening selection paid)).2.1
    match selection.branch with
    | .loop saved =>
      executeTopFrameThrough execute env budget ctx selection.reached paid bound
        fun raw ↦ settleTopMessageWith saved raw.val fun settled baseline ↦
          ⟨settled, baseline.symm ▸ raw.property⟩
    | .disabled =>
      returnTopOutput ctx.txEnv.stateGasReservoir
        ⟨⟨selection.reached, Bytes.empty, none⟩, bound⟩ paid
    | .ran result =>
      returnTopOutput ctx.txEnv.stateGasReservoir
        ⟨result.result, result.baseline.symm ▸ bound⟩ paid

/-- Run checked preparation and continue its reached selection with the supplied frame executor
and budget. The terminal baseline equality supplies the output projection after settlement.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:261–321,339–392,414–469` at the pin. -/
private def processTopLevelThrough {m : Type → Type} [Monad m] [KeccakQuery m]
    (execute : TopFrameExecution m) (env : RunnerEnv m) (budget : BudgetPolicy)
    (be : BlockEnvironment) (te : TransactionEnvironment) (paid : AddrSet) :
    VmM m (Except InternalError (TransactionOutput × AddrSet)) :=
  ((do
    let dispatch ← ExceptT.lift (prepareTopDispatchBounded env be te paid)
    continueBoundedTop execute env budget dispatch) : RunM m (TransactionOutput × AddrSet)).run

/-- At `Id`, `processTopLevelThrough` runs bounded preparation on the supplied world. A
VM fault from preparation returns in the typed checked channel. Otherwise the reached
dispatch and world pass to `continueBoundedTop`. -/
private theorem processTopLevelThrough_run (execute : TopFrameExecution Id)
    (env : RunnerEnv Id) (budget : BudgetPolicy) (be : BlockEnvironment)
    (te : TransactionEnvironment) (paid : AddrSet) (world : VmWorld Id) :
    runVmChecked (processTopLevelThrough execute env budget be te paid) world =
      match ((prepareTopDispatchBounded env be te paid).run world).run with
      | .error fault => .ok (.error fault)
      | .ok (dispatch, reached) =>
        runVmChecked (continueBoundedTop execute env budget dispatch).run reached := by
  rw [runVmChecked_eq, processTopLevelThrough, ExceptT.run_bind, ExceptT.run_lift,
    StateT.run_bind, ExceptT.run_bind, StateT.run_map, ExceptT.run_map]
  generalize ((prepareTopDispatchBounded env be te paid).run world).run = prepared
  cases prepared with
  | error fault => rfl
  | ok pair =>
    rcases pair with ⟨dispatch, reached⟩
    rfl

section ExplicitBudgetScheduler

open STFSpec.Vm.Instructions (CallRequest childCtxOfCall resumeAfterCall)
open STFSpec.Vm.Instructions (Ops opImplementation)

/-- The reached frame keeps the state gas baseline and committed spill of the opening
frame. -/
private structure SettlementCoordinates (opening reached : Frame) : Prop where
  baseline : reached.gasMeter.stateGasBaseline = opening.gasMeter.stateGasBaseline
  committed : reached.gasMeter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill

/-- Settlement coordinates compose along a sequence of reached frames. -/
private theorem SettlementCoordinates.trans {opening middle reached : Frame}
    (first : SettlementCoordinates opening middle)
    (second : SettlementCoordinates middle reached) :
    SettlementCoordinates opening reached :=
  ⟨second.baseline.trans first.baseline, second.committed.trans first.committed⟩

/-- A terminal frame result whose frame keeps the settlement coordinates of `opening`. -/
private abbrev SettlementTerminal (opening : Frame) :=
  {result : FrameResult // SettlementCoordinates opening result.frame}

/-- The prefix of `output` that a CALL copies back is empty or fits in the memory of the
held parent. This is the window premise of `resumeAfterCall`. -/
private abbrev CopiedWindow (held : Frame) (request : CallRequest) (output : Bytes) :=
  let copied := min request.outSize.toNat output.size
  copied = 0 ∨ request.outOffset.toNat + copied ≤ held.memory.size

/-- The result of one certified fetch from `opening`. It is a terminal result, a
continuing frame, or a held parent with a CALL or CREATE request. Each reached frame
keeps the settlement coordinates of `opening`. A suspension carries the strict depth
bound and the stack room of the held parent. A CALL also carries the copied window for
every child output. -/
private inductive CertifiedOpcode (ctx : FrameCtx) (opening : Frame) where
  | terminal (result : SettlementTerminal opening)
  | next (frame : Frame) (kept : SettlementCoordinates opening frame)
  | call (held : Frame) (request : CallRequest) (depth : ctx.depth < STACK_DEPTH_LIMIT)
      (room : held.stack.size < STACK_DEPTH_LIMIT)
      (window : ∀ output, CopiedWindow held request output)
      (kept : SettlementCoordinates opening held)
  | create (held : Frame) (request : CreateRequest) (depth : ctx.depth < STACK_DEPTH_LIMIT)
      (room : held.stack.size < STACK_DEPTH_LIMIT) (kept : SettlementCoordinates opening held)

/-- Supplied fetch. From a context and a frame, one `VmM` action returns a
`CertifiedOpcode`. -/
private abbrev CertifiedOpcodeFetch (m : Type → Type) [Monad m] :=
  (ctx : FrameCtx) → (opening : Frame) → VmM m (CertifiedOpcode ctx opening)

/-- The certificate a step result carries. The reached or held frame keeps the settlement
coordinates of `opening`. A CALL suspension also carries the copied window for every child
output. -/
private def OpcodeCoordinates {ctx : FrameCtx} (opening : Frame) : StepResult ctx → Prop
  | .continue reached | .stop reached _ | .revert reached _ | .halt reached _
  | .create reached _ _ _ => SettlementCoordinates opening reached
  | .call held request _ _ =>
    SettlementCoordinates opening held ∧ ∀ output, CopiedWindow held request output

/-- Supplied instruction producer. For an opcode, a context and a frame, one `VmM` action
returns a step result with its `OpcodeCoordinates` certificate. -/
private abbrev CertifiedInstruction (m : Type → Type) [Monad m] :=
  Ops → (ctx : FrameCtx) → (opening : Frame) →
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result}

/-- Repackage a certified step result as a `CertifiedOpcode`. A continuing step becomes
`next`. STOP and REVERT become terminal results with their output, and REVERT also carries
the revert error. A halt becomes a terminal result with empty output and the halt error.
CALL and CREATE become suspensions. -/
private def certifyOpcode {ctx : FrameCtx} {opening : Frame}
    (packed : {result : StepResult ctx // OpcodeCoordinates opening result}) :
    CertifiedOpcode ctx opening := by
  rcases packed with ⟨result, kept⟩
  cases result with
  | «continue» reached => exact .next reached kept
  | stop reached bytes => exact .terminal ⟨⟨reached, bytes, none⟩, kept⟩
  | revert reached bytes => exact .terminal ⟨⟨reached, bytes, some .revert⟩, kept⟩
  | halt reached fault => exact .terminal ⟨⟨reached, Bytes.empty, some (.halt fault)⟩, kept⟩
  | call held request depth room => exact .call held request depth room kept.2 kept.1
  | create held request depth room => exact .create held request depth room kept

/-- Forget the certificates of a `CertifiedOpcode` and return the plain step result. -/
private def eraseOpcode {ctx : FrameCtx} {opening : Frame} :
    CertifiedOpcode ctx opening → StepResult ctx
  | .next frame _ => .continue frame
  | .terminal result =>
    match result.val.error with
    | none => .stop result.val.frame result.val.output
    | some .revert => .revert result.val.frame result.val.output
    | some (.halt fault) => .halt result.val.frame fault
  | .call held request depth room _ _ => .call held request depth room
  | .create held request depth room _ => .create held request depth room

/-- Erasing a repackaged step result returns the original step result. -/
private theorem certifyOpcode_erases {ctx : FrameCtx} {opening : Frame}
    (packed : {result : StepResult ctx // OpcodeCoordinates opening result}) :
    eraseOpcode (certifyOpcode packed) = packed.val := by
  rcases packed with ⟨result, kept⟩
  cases result <;> rfl

/-- Fetch the byte and call the supplied producer exactly when the byte selects an instruction. -/
private def fetchCertifiedOpcode {m : Type → Type} [Monad m]
    (instruction : CertifiedInstruction m) : CertifiedOpcodeFetch m := fun ctx opening ↦
  if available : opening.pc < ctx.code.size then
    let byte := ctx.code[opening.pc]'available
    match Ops.ofByte? byte with
    | none =>
      pure (.terminal ⟨⟨opening, Bytes.empty, some (.halt (.invalidOpcode byte))⟩, ⟨rfl, rfl⟩⟩)
    | some op => certifyOpcode <$> instruction op ctx opening
  else pure (.terminal ⟨⟨opening, Bytes.empty, none⟩, ⟨rfl, rfl⟩⟩)

/-- Erasing a checked fetch gives the same transformer action as `step`. -/
private theorem fetchCertifiedOpcode_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (instruction : CertifiedInstruction m)
    (erases : ∀ op ctx opening,
      Subtype.val <$> instruction op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode instruction ctx opening = step ctx opening := by
  by_cases available : opening.pc < ctx.code.size
  · cases decoded : Ops.ofByte? (ctx.code[opening.pc]'available) with
    | none =>
      simp only [fetchCertifiedOpcode, step, dite_eq_left available, decoded, map_pure,
        eraseOpcode]
    | some op =>
      simp only [fetchCertifiedOpcode, step, dite_eq_left available, decoded, Functor.map_map]
      rw [← erases op ctx opening]
      congr 1
      funext packed
      exact certifyOpcode_erases packed
  · simp only [fetchCertifiedOpcode, step, dite_eq_right available, map_pure, eraseOpcode]

/-- Resuming a held parent after a CALL keeps the parent's settlement coordinates. -/
private theorem call_keeps_coordinates (cfg : VmConfig) (held : Frame) (request : CallRequest)
    (child : ChildOutcome) (room : held.stack.size < STACK_DEPTH_LIMIT)
    (window : CopiedWindow held request child.output) :
    SettlementCoordinates held (resumeAfterCall cfg held request child room window) := by
  unfold resumeAfterCall
  dsimp only
  split <;> unfold incorporateChild <;> dsimp only <;> split <;> exact ⟨rfl, rfl⟩

/-- Extend the coordinates of a terminal reached from `middle` back to `opening`. -/
private def wrapTerminal {opening middle : Frame} (kept : SettlementCoordinates opening middle)
    (terminal : SettlementTerminal middle) : SettlementTerminal opening :=
  ⟨terminal.val, kept.trans terminal.property⟩

/-- Convert a certified precompile result at a child entry with zero committed spill to
a child outcome through the F11 return of `toNonTop`. -/
private def childOutcomeFromSelected {entry : Frame} (selected : CertifiedPrecompileResult entry)
    (zero : entry.gasMeter.stateGasCommittedSpill = 0) : ChildOutcome :=
  let returned := selected.toNonTop zero
  returned.val.toChildOutcome returned.property

/-- Settle a child terminal against the saved snapshot with `settleNonTop`. The zero
committed spill of the opening frame reaches the terminal through its coordinates. The
settled result becomes the child outcome. -/
private def settleReachedChild {m : Type → Type} [Monad m] (saved : TxRevertible)
    {opening : Frame} (zero : opening.gasMeter.stateGasCommittedSpill = 0)
    (terminal : SettlementTerminal opening) : VmM m ChildOutcome := do
  let settled ← settleNonTop saved terminal.val (terminal.property.committed.trans zero)
  pure (settled.val.toChildOutcome settled.property)

mutual

/-- Run the supplied fetch from `opening` on `fuel`. Zero fuel raises `fuelExhausted` at
the depth of `ctx` before any fetch. Each fetch consumes one unit. A continuing frame and
a resumed parent use the remaining fuel. A CALL runs its child with `runExplicitBudgetCall`
and resumes the parent with the child outcome. A CREATE runs its child and resumes the
parent with `runExplicitBudgetCreation`. The result keeps the coordinates of `opening`.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:438–446` and
`src/ethereum/forks/amsterdam/vm/instructions/system.py:133–185,402–462` at the pin. -/
private def runExplicitBudgetFrame {m : Type → Type} [Monad m] [KeccakQuery m]
    (fetch : CertifiedOpcodeFetch m) (env : RunnerEnv m) (budget : BudgetPolicy)
    (ctx : FrameCtx) (opening : Frame) (fuel : Nat) : RunM m (SettlementTerminal opening) :=
  match fuel with
  | 0 => throw (.fuelExhausted ctx.depth)
  | left + 1 => do
    match ← ExceptT.lift (fetch ctx opening) with
    | .terminal result => pure result
    | .next frame kept =>
      wrapTerminal kept <$> runExplicitBudgetFrame fetch env budget ctx frame left
    | .call held request depth room window kept => do
      let child ← runExplicitBudgetCall fetch env budget (childCtxOfCall ctx request depth)
        (childFrame held request.gas request.stateGasReservoir) rfl
      let reached := resumeAfterCall ctx.config held request child room (window child.output)
      let same := call_keeps_coordinates ctx.config held request child room (window child.output)
      wrapTerminal (kept.trans same) <$> runExplicitBudgetFrame fetch env budget ctx reached left
    | .create held request depth room kept => do
      let reached ← runExplicitBudgetCreation fetch env budget ctx held request depth room
      wrapTerminal (kept.trans reached.property) <$>
        runExplicitBudgetFrame fetch env budget ctx reached.val left
termination_by (STACK_DEPTH_LIMIT - ctx.depth, 0, fuel)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; change STACK_DEPTH_LIMIT - (ctx.depth + 1) <
        STACK_DEPTH_LIMIT - ctx.depth; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; exact Nat.lt_succ_self _)

/-- Run a CALL child from an opening frame with zero committed spill. Message preparation
selects the branch. A disabled hit returns empty output on the reached frame, and a
precompile that ran returns its certified result. Ordinary code runs with the budget of
the reached entry meter and settles against the saved pre-transfer snapshot.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:414–469` at the pin. -/
private def runExplicitBudgetCall {m : Type → Type} [Monad m] [KeccakQuery m]
    (fetch : CertifiedOpcodeFetch m) (env : RunnerEnv m) (budget : BudgetPolicy)
    (ctx : FrameCtx) (opening : Frame) (zero : opening.gasMeter.stateGasCommittedSpill = 0) :
    RunM m ChildOutcome := do
  let selected ← ExceptT.lift (prepareMeteredDispatch env ctx opening)
  let reachedZero : selected.reached.gasMeter.stateGasCommittedSpill = 0 :=
    selected.meter_eq ▸ zero
  match selected.branch with
  | .disabled => pure (childOutcomeFromSelected (disabledResult selected.reached) reachedZero)
  | .ran result => pure (childOutcomeFromSelected result reachedZero)
  | .loop saved => do
    let returned ← runExplicitBudgetFrame fetch env budget ctx selected.reached
      (budget selected.reached.gasMeter)
    ExceptT.lift (settleReachedChild saved reachedZero returned)
termination_by (STACK_DEPTH_LIMIT - ctx.depth, 1, 0)
decreasing_by simp_wf; apply Prod.Lex.right; apply Prod.Lex.left; decide

/-- Run a CREATE child for the held parent. Preparation saves the outer snapshot, resets
the destination and saves the inner snapshot. The init frame runs with the budget of its
entry meter and settles against the inner snapshot. The deposit uses the outer snapshot
and resumes the parent, which keeps the held frame's coordinates.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:339–392,414–469` at the pin. -/
private def runExplicitBudgetCreation {m : Type → Type} [Monad m] [KeccakQuery m]
    (fetch : CertifiedOpcodeFetch m) (env : RunnerEnv m) (budget : BudgetPolicy)
    (ctx : FrameCtx) (held : Frame) (request : CreateRequest)
    (depth : ctx.depth < STACK_DEPTH_LIMIT) (room : held.stack.size < STACK_DEPTH_LIMIT) :
    RunM m {reached : Frame // SettlementCoordinates held reached} := do
  let prepared ← ExceptT.lift (prepareCreationChild ctx held request depth)
  let opened := prepared.message.frame
  let zero : opened.gasMeter.stateGasCommittedSpill = 0 := by
    change prepared.message.frame.gasMeter.stateGasCommittedSpill = 0
    rw [prepared.message.meter_eq]
    rfl
  let child := childCtxOfCreate ctx request depth
  let returned ← runExplicitBudgetFrame fetch env budget child opened (budget opened.gasMeter)
  let settled ← ExceptT.lift (settleReachedChild prepared.message.snapshot zero returned)
  let reached ← ExceptT.lift (finishPreparedCreation ctx.config held request room prepared settled)
  pure ⟨reached.val, ⟨reached.property.1, reached.property.2.1⟩⟩
termination_by (STACK_DEPTH_LIMIT - (childCtxOfCreate ctx request depth).depth, 2, 0)
decreasing_by simp_wf; apply Prod.Lex.right; apply Prod.Lex.left; decide

end

/-- The top frame executor for a supplied fetch. It runs `runExplicitBudgetFrame` with the
budget of the opening meter and keeps the terminal baseline equality. -/
private def explicitBudgetTopExecution {m : Type → Type} [Monad m] [KeccakQuery m]
    (fetch : CertifiedOpcodeFetch m) : TopFrameExecution m :=
  fun env budget ctx opening ↦
    (fun terminal ↦ ⟨terminal.val, terminal.property.baseline⟩) <$>
      runExplicitBudgetFrame fetch env budget ctx opening (budget opening.gasMeter)

/-- `processTopLevelThrough` with the frame executor of the supplied fetch. -/
private def explicitBudgetTop {m : Type → Type} [Monad m] [KeccakQuery m]
    (fetch : CertifiedOpcodeFetch m) (env : RunnerEnv m) (budget : BudgetPolicy)
    (be : BlockEnvironment) (te : TransactionEnvironment) (paid : AddrSet) :
    VmM m (Except InternalError (TransactionOutput × AddrSet)) :=
  processTopLevelThrough (explicitBudgetTopExecution fetch) env budget be te paid

end ExplicitBudgetScheduler

section ExplicitBudgetSchedulerControls

open STFSpec.Vm.Instructions (CallRequest)

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

/-- Control helper: the depth-0 test context with the preparation config. -/
private def schedulerContext : FrameCtx := testContext preparationTestConfig none false

/-- Control helper: the test precompile table with the preparation config. -/
private def schedulerEnv : RunnerEnv Probe := ⟨testTable, preparationTestConfig, testSystem⟩

/-- Control helper: record the depth, PC and meter fields of a fetched frame. -/
private def schedulerTrace (ctx : FrameCtx) (frame : Frame) : VmM Probe Unit :=
  liftM (show Probe Unit from fun trace ↦
    ((), trace ++ [([(UInt8.ofNat ctx.depth), (UInt8.ofNat frame.pc)],
      meterFields frame.gasMeter)]))

/-- Control helper: record the fetch and stop with the opcode byte as the output. -/
private def fetchProbe : CertifiedInstruction Probe := fun op ctx opening ↦ do
  schedulerTrace ctx opening
  pure ⟨.stop opening (Bytes.ofList [STFSpec.Vm.Instructions.Ops.toByte op]), ⟨rfl, rfl⟩⟩

/-- Control helper: run `fetchCertifiedOpcode fetchProbe` at PC 0 of `testFrame 19` on `code`.
Return the invalid opcode byte, the output and the meter fields of an erased STOP or
invalid-opcode halt, with the recorded trace. Any other result returns no observation. -/
private def observeFetch (code : Bytes) :
    Option (Option UInt8 × List UInt8 × MeterFields) × List (List UInt8 × MeterFields) :=
  let ctx := { schedulerContext with code := code }
  let opening := { testFrame 19 with pc := 0 }
  let (result, trace) :=
    (((fetchCertifiedOpcode fetchProbe ctx opening).run (testInitial 20)).run).run []
  let observed := match result with
    | .error _ => none
    | .ok (result, _) =>
      match eraseOpcode result with
      | .stop frame output => some (none, output.toList, meterFields frame.gasMeter)
      | .halt frame (.invalidOpcode byte) => some (some byte, [], meterFields frame.gasMeter)
      | _ => none
  (observed, trace)

#guard observeFetch Bytes.empty == (some (none, [], (19, 31, 37, -3, 7, 11)), [])
#guard observeFetch (Bytes.ofList [0x0c]) == (some (some 0x0c, [], (19, 31, 37, -3, 7, 11)), [])
#guard observeFetch (Bytes.ofList [0x01]) ==
  (some (none, [0x01], (19, 31, 37, -3, 7, 11)), [([0, 0], (19, 31, 37, -3, 7, 11))])

/-- Control helper: a successful terminal on `frame` with output `0x2a`. -/
private def schedulerTerminal {ctx : FrameCtx} (frame : Frame) : CertifiedOpcode ctx frame :=
  .terminal ⟨⟨frame, Bytes.ofList [0x2a], none⟩, ⟨rfl, rfl⟩⟩

/-- Control helper: record the fetch. With `keepsRunning`, PC 17 continues at PC 18.
Every other fetch is terminal. -/
private def schedulerFetch (keepsRunning : Bool) : CertifiedOpcodeFetch Probe := fun ctx frame ↦ do
  schedulerTrace ctx frame
  if keepsRunning && frame.pc == 17 then
    pure (.next { frame with pc := 18 } ⟨rfl, rfl⟩)
  else
    pure (schedulerTerminal frame)

/-- Control helper: a CALL request to `testMissing` with gas 9, reservoir 23, the test
input, code `0x00` and an empty output window. -/
private def schedulerRequest : CallRequest :=
  ⟨9, 23, U256.zero, testCaller, testMissing, testMissing, false, false, false, false,
    testInput, Bytes.ofList [0x00], U256.zero, U256.zero⟩

/-- Control helper: record the fetch. At depth 0 and PC 17 the parent suspends on
`request` when the depth bound and stack room hold and its output size is zero. Every
other fetch is terminal. -/
private def schedulerCallFetch (request : CallRequest) :
    CertifiedOpcodeFetch Probe := fun ctx frame ↦ do
  schedulerTrace ctx frame
  if ctx.depth == 0 && frame.pc == 17 then
    if depth : ctx.depth < STACK_DEPTH_LIMIT then
      if room : frame.stack.size < STACK_DEPTH_LIMIT then
        if empty : request.outSize.toNat = 0 then
          pure (.call frame request depth room (fun output ↦ Or.inl (by
            change min request.outSize.toNat output.size = 0
            rw [empty, Nat.zero_min])) ⟨rfl, rfl⟩)
        else pure (schedulerTerminal frame)
      else pure (schedulerTerminal frame)
    else pure (schedulerTerminal frame)
  else pure (schedulerTerminal frame)

/-- Control helper: run `runExplicitBudgetFrame` on `testFrame 19` in the depth-0 context
from `testInitial 20`. Return the depth of fuel exhaustion, or the terminal PC, stack,
meter, return data and output, with the recorded trace. A VM fault returns neither. -/
private def schedulerObserve (fetch : CertifiedOpcodeFetch Probe) (budget : BudgetPolicy)
    (fuel : Nat) : Option Nat × Option (Nat × List U256 × MeterFields × List UInt8 × List UInt8) ×
      List (List UInt8 × MeterFields) :=
  let opening := testFrame 19
  let (result, trace) := (runVmChecked
    (runExplicitBudgetFrame fetch schedulerEnv budget schedulerContext opening fuel).run
    (testInitial 20)).run []
  match result with
  | .error (.fuelExhausted depth) => (some depth, none, trace)
  | .ok (.error _) => (none, none, trace)
  | .ok (.ok (terminal, _)) =>
    let r := terminal.val
    (none, some (r.frame.pc, r.frame.stack.toList, meterFields r.frame.gasMeter,
      r.frame.returnData.toList, r.output.toList), trace)

/-- Control helper: the trace entry of the parent fetch at depth 0 and PC 17. -/
private def schedulerParentTrace : List UInt8 × MeterFields :=
  ([0, 17], (19, 31, 37, -3, 7, 11))

#guard schedulerObserve (schedulerFetch true) (constBudget 99) 0 == (some 0, none, [])

#guard schedulerObserve (schedulerFetch false) (constBudget 0) 1 ==
  (none, some (17, [], (19, 31, 37, -3, 7, 11), [0x1b, 0x80], [0x2a]),
    [schedulerParentTrace])

#guard schedulerObserve (schedulerFetch true) (constBudget 99) 1 ==
  (some 0, none, [schedulerParentTrace])

#guard schedulerObserve (schedulerFetch true) (constBudget 0) 2 ==
  (none, some (18, [], (19, 31, 37, -3, 7, 11), [0x1b, 0x80], [0x2a]),
    [schedulerParentTrace, ([0, 18], (19, 31, 37, -3, 7, 11))])

#guard schedulerObserve (schedulerCallFetch schedulerRequest) (constBudget 0) 2 ==
  (some 1, none, [schedulerParentTrace])

#guard schedulerObserve (schedulerCallFetch schedulerRequest) (constBudget 1) 2 ==
  (none, some (18, [U256.ofNat 1], (35, 47, 37, -3, 0, 11), [0x2a], [0x2a]),
    [schedulerParentTrace, ([1, 0], (9, 23, 23, 0, 0, 0)),
     ([0, 18], (35, 47, 37, -3, 0, 11))])

#guard schedulerObserve (schedulerCallFetch schedulerRequest) (constBudget 1) 1 ==
  (some 0, none, [schedulerParentTrace, ([1, 0], (9, 23, 23, 0, 0, 0))])

#guard schedulerObserve (schedulerCallFetch { schedulerRequest with codeAddress := testTarget })
    (constBudget 0) 2 ==
  (none, some (18, [U256.ofNat 1], (26, 47, 37, -3, 0, 11), [3, 0x19, 0, 0xa0], [0x2a]),
    [schedulerParentTrace, (testInput.toList, (9, 23, 23, 0, 0, 0)),
     ([0, 18], (26, 47, 37, -3, 0, 11))])

end ExplicitBudgetSchedulerControls

section CertifiedOpcodeOverrides

open STFSpec.Vm.Instructions (Ops opImplementation jumpdest_run_oog jumpdest_run_success)

private abbrev PartialCertifiedInstruction (m : Type → Type) [Monad m] :=
  Ops → (ctx : FrameCtx) → (opening : Frame) →
    Option (VmM m {result : StepResult ctx // OpcodeCoordinates opening result})

private def overrideCertifiedInstruction {m : Type → Type} [Monad m]
    (override : PartialCertifiedInstruction m) (fallback : CertifiedInstruction m) :
    CertifiedInstruction m := fun op ctx opening ↦
  match override op ctx opening with
  | some action => action
  | none => fallback op ctx opening

private theorem overrideCertifiedInstruction_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (override : PartialCertifiedInstruction m) (fallback : CertifiedInstruction m)
    (selected : ∀ op ctx opening action, override op ctx opening = some action →
      Subtype.val <$> action = opImplementation op ctx opening)
    (otherwise : ∀ op ctx opening, override op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> overrideCertifiedInstruction override fallback op ctx opening =
      opImplementation op ctx opening := by
  cases found : override op ctx opening with
  | none => simpa only [overrideCertifiedInstruction, found] using (otherwise op ctx opening found)
  | some action =>
    simpa only [overrideCertifiedInstruction, found] using (selected op ctx opening action found)

private def firstOpcodeOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .stop, _, opening => some (pure ⟨.stop { opening with pc := opening.pc + 1 } Bytes.empty, ⟨rfl, rfl⟩⟩)
  | .jumpdest, ctx, opening => some (
      if ctx.config.costs.opcodeJumpDest ≤ opening.gasMeter.gasLeft then
        let meter := { opening.gasMeter with gasLeft := opening.gasMeter.gasLeft - ctx.config.costs.opcodeJumpDest }
        pure ⟨.continue { opening with pc := opening.pc + 1, gasMeter := meter }, ⟨rfl, rfl⟩⟩
      else pure ⟨.halt opening .outOfGas, ⟨rfl, rfl⟩⟩)
  | _, _, _ => none

private theorem firstOpcodeOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (firstOpcodeOverrides (m := m) op ctx opening).isSome = (op.toByte == 0x00 || op.toByte == 0x5b) := by
  cases op <;> rfl

private theorem firstOpcodeOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : firstOpcodeOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> simp only [firstOpcodeOverrides, Option.some.injEq, reduceCtorEq] at found
  case stop =>
    rw [← found, map_pure]
    rfl
  case jumpdest =>
    rw [← found]
    by_cases enough : ctx.config.costs.opcodeJumpDest ≤ opening.gasMeter.gasLeft
    · rw [ite_eq_left enough, map_pure]
      funext world
      exact (jumpdest_run_success ctx opening world enough).symm
    · rw [ite_eq_right enough, map_pure]
      funext world
      exact (jumpdest_run_oog ctx opening world (Nat.lt_of_not_ge enough)).symm

private theorem firstOpcodeFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, firstOpcodeOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction firstOpcodeOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases firstOpcodeOverrides fallback firstOpcodeOverrides_erases otherwise) ctx opening

private theorem firstOpcodeFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, firstOpcodeOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((fetchCertifiedOpcode (overrideCertifiedInstruction firstOpcodeOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (firstOpcodeFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private theorem jumpdestStateMProgress {σ : Type}
    (ctx : FrameCtx) (opening reached : Frame) (world after : VmWorld (StateM σ)) (cache outside : σ)
    (positive : 0 < ctx.config.costs.opcodeJumpDest)
    (observed : (((STFSpec.Vm.Instructions.jumpdest ctx opening).run world).run).run cache =
      (.ok (.continue reached, after), outside)) :
    reached.gasMeter.phi < opening.gasMeter.phi := by
  by_cases enough : ctx.config.costs.opcodeJumpDest ≤ opening.gasMeter.gasLeft
  · rw [jumpdest_run_success ctx opening world enough] at observed
    let paid := { opening.gasMeter with gasLeft := opening.gasMeter.gasLeft - ctx.config.costs.opcodeJumpDest }
    let next : Frame := { opening with pc := opening.pc + 1, gasMeter := paid }
    change (Except.ok (StepResult.continue (ctx := ctx) next, world), cache) = _ at observed
    have same := (Prod.mk.inj (Except.ok.inj (Prod.mk.inj observed).1)).1
    have frameEq := StepResult.continue.inj same
    rw [← frameEq]
    change paid.phi < opening.gasMeter.phi
    have charged := chargeGas_phi opening.gasMeter ctx.config.costs.opcodeJumpDest paid
      (chargeGas_of_le _ _ enough)
    omega
  · rw [jumpdest_run_oog ctx opening world (Nat.lt_of_not_ge enough)] at observed
    change (Except.ok (StepResult.halt (ctx := ctx) opening .outOfGas, world), cache) = _ at observed
    cases observed

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def overrideProbe (fault : Bool) : CertifiedInstruction Probe := fun op ctx opening ↦ do
  if fault then
    schedulerTrace ctx opening
    throw (.u256Overflow .refundCounter)
  else fetchProbe op ctx opening

private def observeOverrides (code : Bytes) (gas : Nat) (fault : Bool) :
    Option (Nat × Nat × Nat × List UInt8) × List (List UInt8 × MeterFields) :=
  let cfg := { schedulerContext.config with costs.opcodeJumpDest := 2 }
  let ctx := { schedulerContext with config := cfg, code }
  let opening := { testFrame gas with pc := 0 }
  let fetch := fetchCertifiedOpcode (overrideCertifiedInstruction firstOpcodeOverrides (overrideProbe fault))
  let (reply, trace) := (((fetch ctx opening).run (testInitial 20)).run).run []
  let observed := match reply with
    | .error (.u256Overflow .refundCounter) => some (4, 0, 0, [])
    | .error _ => none
    | .ok (result, _) =>
      match eraseOpcode result with
      | .stop frame output => some (0, frame.pc, frame.gasMeter.gasLeft, output.toList)
      | .continue frame => some (1, frame.pc, frame.gasMeter.gasLeft, [])
      | .halt frame (.invalidOpcode byte) => some (2, frame.pc, frame.gasMeter.gasLeft, [byte])
      | .halt frame .outOfGas => some (3, frame.pc, frame.gasMeter.gasLeft, [])
      | _ => none
  (observed, trace)

#guard observeOverrides Bytes.empty 2 false == (some (0, 0, 2, []), [])
#guard observeOverrides (Bytes.ofList [0x00]) 2 false == (some (0, 1, 2, []), [])
#guard observeOverrides (Bytes.ofList [0x5b]) 2 false == (some (1, 1, 0, []), [])
#guard observeOverrides (Bytes.ofList [0x5b]) 1 false == (some (3, 0, 1, []), [])
#guard observeOverrides (Bytes.ofList [0x0c]) 2 false == (some (2, 0, 2, [0x0c]), [])
#guard observeOverrides (Bytes.ofList [0x3b]) 2 false ==
  (some (0, 0, 2, [0x3b]), [([0, 0], (2, 31, 37, -3, 7, 11))])
#guard observeOverrides (Bytes.ofList [0x3b]) 2 true ==
  (some (4, 0, 0, []), [([0, 0], (2, 31, 37, -3, 7, 11))])

private def observeOverrideScheduler (code : Bytes) (budget : BudgetPolicy) (fuel : Nat) (fault : Bool) :
    Option (Nat × Nat × Nat) × List (List UInt8 × MeterFields) :=
  let cfg := { schedulerContext.config with costs.opcodeJumpDest := 2 }
  let ctx := { schedulerContext with config := cfg, code }
  let opening := { testFrame 19 with pc := 0 }
  let fetch := fetchCertifiedOpcode (overrideCertifiedInstruction firstOpcodeOverrides (overrideProbe fault))
  let (reply, trace) := (runVmChecked (runExplicitBudgetFrame fetch schedulerEnv budget ctx opening fuel).run
    (testInitial 20)).run []
  let observed := match reply with
    | .error (.fuelExhausted depth) => some (0, depth, 0)
    | .ok (.error (.u256Overflow .refundCounter)) => some (1, 0, 0)
    | .ok (.ok (terminal, _)) => some (2, terminal.val.frame.pc, terminal.val.frame.gasMeter.gasLeft)
    | _ => none
  (observed, trace)

#guard observeOverrideScheduler (Bytes.ofList [0x5b, 0x00]) (constBudget 0) 2 false == (some (2, 2, 17), [])
#guard observeOverrideScheduler (Bytes.ofList [0x5b, 0x00]) (constBudget 99) 1 false == (some (0, 0, 0), [])
#guard observeOverrideScheduler (Bytes.ofList [0x3b]) (constBudget 0) 1 true ==
  (some (1, 0, 0), [([0, 0], (19, 31, 37, -3, 7, 11))])
#guard observeOverrideScheduler (Bytes.ofList [0x3b]) (constBudget 99) 0 true == (some (0, 0, 0), [])

end CertifiedOpcodeOverrides

section CertifiedJumpOverrides

open STFSpec.Vm.Instructions (Ops opImplementation jump jumpi jump_run_empty jump_run_oog jump_run_paid
  jumpi_run_empty jumpi_run_missing_condition jumpi_run_oog jumpi_run_paid_zero jumpi_run_paid_nonzero)

/-- Settle the execution charge after the operand pops and select the reached PC. -/
private def certifiedJumpDestination (ctx : FrameCtx) (opening : Frame) (stack : Stack)
    (cost : Nat) (destination : U256) (condition : Option U256) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match charged : chargeGas opening.gasMeter cost with
  | .error fault => ⟨.halt { opening with stack } fault, ⟨rfl, rfl⟩⟩
  | .ok meter =>
    have same : meter = { opening.gasMeter with gasLeft := opening.gasMeter.gasLeft - cost } := by
      by_cases enough : cost ≤ opening.gasMeter.gasLeft
      · exact Except.ok.inj (charged.symm.trans (chargeGas_of_le _ _ enough))
      · have denied := (chargeGas_eq_error_iff opening.gasMeter cost .outOfGas).mpr
          ⟨Nat.lt_of_not_ge enough, rfl⟩
        rw [denied] at charged
        cases charged
    have baseline := congrArg GasMeter.stateGasBaseline same
    have committed := congrArg GasMeter.stateGasCommittedSpill same
    let paid := { opening with stack, gasMeter := meter }
    if condition.map U256.toNat = some 0 then
      ⟨.continue { paid with pc := opening.pc + 1 }, ⟨baseline, committed⟩⟩
    else if ctx.jumpdests.contains destination.toNat then
      ⟨.continue { paid with pc := destination.toNat }, ⟨baseline, committed⟩⟩
    else
      ⟨.halt paid .invalidJumpDest, ⟨baseline, committed⟩⟩

/-- A paid jump exposes the shared charge's exact execution-meter update. -/
private theorem certifiedJumpDestination_paid (ctx : FrameCtx) (opening : Frame) (stack : Stack)
    (cost : Nat) (destination : U256) (condition : Option U256) (enough : cost ≤ opening.gasMeter.gasLeft) :
    let paid : Frame := { opening with
      stack
      gasMeter := { opening.gasMeter with gasLeft := opening.gasMeter.gasLeft - cost } }
    (certifiedJumpDestination ctx opening stack cost destination condition).val =
      (if condition.map U256.toNat = some 0 then .continue { paid with pc := opening.pc + 1 }
        else if ctx.jumpdests.contains destination.toNat then .continue { paid with pc := destination.toNat }
        else .halt paid .invalidJumpDest) := by
  unfold certifiedJumpDestination
  split
  · rename_i fault charged
    rw [chargeGas_of_le _ _ enough] at charged
    cases charged
  · rename_i meter charged
    have same := Except.ok.inj (charged.symm.trans (chargeGas_of_le _ _ enough))
    subst meter
    by_cases falls : condition.map U256.toNat = some 0
    · simp only [ite_eq_left falls]
    · by_cases valid : ctx.jumpdests.contains destination.toNat = true
      · simp only [ite_eq_right falls, ite_eq_left valid]
      · simp only [ite_eq_right falls, ite_eq_right valid]

private theorem certifiedJumpDestination_short (ctx : FrameCtx) (opening : Frame) (stack : Stack)
    (cost : Nat) (destination : U256) (condition : Option U256) (short : opening.gasMeter.gasLeft < cost) :
    (certifiedJumpDestination ctx opening stack cost destination condition).val =
      .halt { opening with stack } .outOfGas := by
  unfold certifiedJumpDestination
  split
  · rename_i fault charged
    have same := ((chargeGas_eq_error_iff _ _ _).mp charged).2
    subst fault
    rfl
  · rename_i meter charged
    have denied := (chargeGas_eq_error_iff opening.gasMeter cost .outOfGas).mpr ⟨short, rfl⟩
    rw [denied] at charged
    cases charged

private def certifiedJump (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match opening.stack.pop with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok (destination, stack) =>
    certifiedJumpDestination ctx opening stack ctx.config.costs.opcodeJump destination none

private def certifiedJumpi (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match opening.stack.pop with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok (destination, first) =>
    match first.pop with
    | .error fault => ⟨.halt { opening with stack := first } fault, ⟨rfl, rfl⟩⟩
    | .ok (condition, stack) =>
      certifiedJumpDestination ctx opening stack ctx.config.costs.opcodeJumpi destination (some condition)

private theorem certifiedJump_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> (pure (certifiedJump ctx opening) : VmM m _) = jump ctx opening := by
  rw [map_pure]
  funext world
  change pure (Except.ok ((certifiedJump ctx opening).val, world)) = ((jump ctx opening).run world).run
  cases popped : opening.stack.pop with
  | error fault =>
    obtain ⟨empty, rfl⟩ := (Stack.pop_eq_error_iff _ _).mp popped
    rw [jump_run_empty ctx opening world empty]
    simp only [certifiedJump, popped]
  | ok pair =>
    obtain ⟨destination, stack⟩ := pair
    by_cases enough : ctx.config.costs.opcodeJump ≤ opening.gasMeter.gasLeft
    · rw [jump_run_paid ctx opening world destination stack popped enough]
      simp only [certifiedJump, popped, certifiedJumpDestination_paid _ _ _ _ _ _ enough,
        Option.map_none, reduceCtorEq, ↓reduceIte]
    · rw [jump_run_oog ctx opening world destination stack popped (Nat.lt_of_not_ge enough)]
      simp only [certifiedJump, popped, certifiedJumpDestination_short _ _ _ _ _ _ (Nat.lt_of_not_ge enough)]

private theorem certifiedJumpi_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> (pure (certifiedJumpi ctx opening) : VmM m _) = jumpi ctx opening := by
  rw [map_pure]
  funext world
  change pure (Except.ok ((certifiedJumpi ctx opening).val, world)) = ((jumpi ctx opening).run world).run
  cases popped : opening.stack.pop with
  | error fault =>
    obtain ⟨empty, rfl⟩ := (Stack.pop_eq_error_iff _ _).mp popped
    rw [jumpi_run_empty ctx opening world empty]
    simp only [certifiedJumpi, popped]
  | ok pair =>
    obtain ⟨destination, first⟩ := pair
    cases tested : first.pop with
    | error fault =>
      obtain ⟨empty, rfl⟩ := (Stack.pop_eq_error_iff _ _).mp tested
      rw [jumpi_run_missing_condition ctx opening world destination first popped empty]
      simp only [certifiedJumpi, popped, tested]
    | ok pair =>
      obtain ⟨condition, stack⟩ := pair
      by_cases enough : ctx.config.costs.opcodeJumpi ≤ opening.gasMeter.gasLeft
      · by_cases zero : condition.toNat = 0
        · rw [jumpi_run_paid_zero ctx opening world destination condition first stack popped tested enough zero]
          simp only [certifiedJumpi, popped, tested, certifiedJumpDestination_paid _ _ _ _ _ _ enough,
            Option.map_some, zero, ↓reduceIte]
        · rw [jumpi_run_paid_nonzero ctx opening world destination condition first stack popped tested enough zero]
          simp only [certifiedJumpi, popped, tested, certifiedJumpDestination_paid _ _ _ _ _ _ enough,
            Option.map_some, Option.some.injEq, ite_eq_right zero]
      · rw [jumpi_run_oog ctx opening world destination condition first stack popped tested (Nat.lt_of_not_ge enough)]
        simp only [certifiedJumpi, popped, tested,
          certifiedJumpDestination_short _ _ _ _ _ _ (Nat.lt_of_not_ge enough)]

/-- Add JUMP and JUMPI to the existing owner-local overrides. -/
private def jumpOpcodeOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .jump, ctx, opening => some (pure (certifiedJump ctx opening))
  | .jumpi, ctx, opening => some (pure (certifiedJumpi ctx opening))
  | op, ctx, opening => firstOpcodeOverrides op ctx opening

private theorem jumpOpcodeOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (jumpOpcodeOverrides (m := m) op ctx opening).isSome =
      (op.toByte == 0x00 || op.toByte == 0x5b || op.toByte == 0x56 || op.toByte == 0x57) := by
  cases op <;> rfl

private theorem jumpOpcodeOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : jumpOpcodeOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;>
    first
    | exact firstOpcodeOverrides_erases _ _ _ _ found
    | simp only [jumpOpcodeOverrides, Option.some.injEq] at found
      rw [← found]
      first | exact certifiedJump_erases ctx opening | exact certifiedJumpi_erases ctx opening

private theorem jumpOpcodeFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, jumpOpcodeOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction jumpOpcodeOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases jumpOpcodeOverrides fallback jumpOpcodeOverrides_erases otherwise) ctx opening

/-- The selected runner action preserves the complete reached result and outer state. -/
private theorem jumpOpcodeFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, jumpOpcodeOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((fetchCertifiedOpcode (overrideCertifiedInstruction jumpOpcodeOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (jumpOpcodeFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def jumpTestStack (words : List Nat) : Option Stack :=
  words.reverse.foldlM (fun stack word ↦ (stack.push (U256.ofNat word)).toOption) Stack.empty

private def jumpTestFrame (gas : Nat) (stack : Stack) : Frame :=
  let opening := testFrame gas
  let topic := Hash32.ofBytes32 (FixedBytes.ofNat 23)
  { opening with
    pc := 0
    stack
    memory := opening.memory.expand 32 (by decide)
    logs := .concat .empty (.leaf [⟨testCaller, #[topic], Bytes.ofList [0xaa]⟩])
    accountsToDelete := opening.accountsToDelete.insert testCaller
    accessedAddresses := opening.accessedAddresses.insert testTarget
    accessedStorageKeys := opening.accessedStorageKeys.insert (testCaller, FixedBytes.ofNat 3) }

private def jumpTestFrameModel (frame : Frame) :=
  (frame.pc, frame.stack.toList.map U256.toNat, frame.memory.toBytes, meterFields frame.gasMeter,
    frame.logs.toList.map (fun entry ↦ (entry.address.toNat, entry.topics.toList.map Hash32.toNat, entry.data.toList)),
    frame.accountsToDelete.toList.map Address.toNat, frame.returnData.toList,
    frame.accessedAddresses.toList.map Address.toNat,
    frame.accessedStorageKeys.toList.map (fun (address, key) ↦ (address.toNat, key.toNat)))

private def jumpTestWorldModel (world : VmWorld Probe) :=
  let tx := world.tx
  let balance address := (tx.rev.accountWrites[address]?.join).map (fun account ↦ account.balance.toNat)
  (tx.rev.accountOrder.next, balance testCaller, balance testTarget,
    tx.obs.accountReads.contains testCaller, tx.obs.createdAccounts.contains testTarget)

private def jumpTestStepModel {ctx : FrameCtx} (result : StepResult ctx) :=
  match result with
  | .continue frame => some (0, jumpTestFrameModel frame, [])
  | .halt frame .stackUnderflow => some (1, jumpTestFrameModel frame, [])
  | .halt frame .outOfGas => some (2, jumpTestFrameModel frame, [])
  | .halt frame .invalidJumpDest => some (3, jumpTestFrameModel frame, [])
  | .stop frame output => some (4, jumpTestFrameModel frame, output.toList)
  | _ => none

private def jumpTestContext (byte : UInt8) : FrameCtx :=
  let code := Bytes.ofList [byte, 0x60, 0x5b, 0x00, 0x5b, 0x00]
  let config := { schedulerContext.config with costs.opcodeJump := 7, costs.opcodeJumpi := 11 }
  { schedulerContext with code, jumpdests := validJumpDestinations code, config }

private def checkJumpOpcode (byte : UInt8) (gas : Nat) (words : List Nat)
    (tag pc left : Nat) (residualWords : List Nat) : Bool := Id.run do
  let some stack := jumpTestStack words | return false
  let some residual := jumpTestStack residualWords | return false
  let ctx := jumpTestContext byte
  let opening := jumpTestFrame gas stack
  let target := { jumpTestFrame left residual with pc }
  let initial := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode (overrideCertifiedInstruction jumpOpcodeOverrides (overrideProbe true))
  let (checked, checkedCache) := (((certified ctx opening).run initial).run).run cache
  let (raw, rawCache) := (((step ctx opening).run initial).run).run cache
  match checked, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let want := some (tag, jumpTestFrameModel target, [])
    jumpTestStepModel (eraseOpcode selected) == want && jumpTestStepModel result == want &&
      jumpTestWorldModel after == jumpTestWorldModel initial && jumpTestWorldModel rawWorld == jumpTestWorldModel initial &&
      checkedCache == cache && rawCache == cache
  | _, _ => false

#guard checkJumpOpcode 0x56 0 [] 1 0 0 []
#guard checkJumpOpcode 0x56 6 [4, 31] 2 0 6 [31]
#guard checkJumpOpcode 0x56 7 [2, 31] 3 0 0 [31]
#guard checkJumpOpcode 0x56 8 [4, 31] 0 4 1 [31]
#guard checkJumpOpcode 0x57 0 [4] 1 0 0 []
#guard checkJumpOpcode 0x57 10 [2, 0, 31] 2 0 10 [31]
#guard checkJumpOpcode 0x57 11 [2, 0, 31] 0 1 0 [31]
#guard checkJumpOpcode 0x57 12 [2, 1, 31] 3 0 1 [31]
#guard checkJumpOpcode 0x57 13 [4, 2 ^ 256 - 1, 31] 0 4 2 [31]

private def checkJumpDelegation : Bool := Id.run do
  let ctx := jumpTestContext 0x3b
  let opening := jumpTestFrame 19 Stack.empty
  let initial := testInitial 20
  let run (fault : Bool) := fetchCertifiedOpcode (overrideCertifiedInstruction jumpOpcodeOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    jumpTestStepModel (eraseOpcode selected) == some (4, jumpTestFrameModel opening, [0x3b]) &&
       jumpTestWorldModel after == jumpTestWorldModel initial && successCache == reached && failureCache == reached
  | _, _ => false

#guard checkJumpDelegation

end CertifiedJumpOverrides

section CertifiedPushOverrides

open STFSpec.Vm.Instructions (Ops opImplementation pushN pushN_run_oog pushN_run_overflow pushN_run_success)

/-- The selected immediate width for PUSH0 through PUSH32. -/
private def opcodePushWidth (op : Ops) : Option (Fin 33) :=
  let byte := op.toByte.toNat
  if inRange : 0x5f ≤ byte ∧ byte ≤ 0x7f then
    some ⟨byte - 0x5f, by omega⟩
  else none

private theorem opcodePushWidth_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (width : Fin 33) (ctx : FrameCtx) (opening : Frame)
    (selected : opcodePushWidth op = some width) : opImplementation (m := m) op ctx opening = pushN width ctx opening := by
  cases op <;>
    first
    | contradiction
    | change some _ = some width at selected
      have same := Option.some.inj selected
      subst width
      rfl

private def certifiedPushPrice (ctx : FrameCtx) (width : Fin 33) : Nat :=
  if width.val = 0 then ctx.config.costs.opcodePush0 else ctx.config.costs.opcodePush

private def certifiedPushWord (ctx : FrameCtx) (opening : Frame) (width : Fin 33) : U256 :=
  U256.ofNat (Uint.ofBeBytes (ctx.code.extractPadded (opening.pc + 1) width.val))

private theorem certifiedPushCharge (meter paid : GasMeter) (price : Nat)
    (charged : chargeGas meter price = .ok paid) :
    price ≤ meter.gasLeft ∧ paid = { meter with gasLeft := meter.gasLeft - price } := by
  by_cases enough : price ≤ meter.gasLeft
  · exact ⟨enough, Except.ok.inj (charged.symm.trans (chargeGas_of_le _ _ enough))⟩
  · have denied := (chargeGas_eq_error_iff meter price .outOfGas).mpr ⟨Nat.lt_of_not_ge enough, rfl⟩
    rw [denied] at charged
    cases charged

/-- Pay before checking stack capacity and reading the padded immediate at the next Nat PC. -/
private def certifiedPush (ctx : FrameCtx) (opening : Frame) (width : Fin 33) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match charged : chargeGas opening.gasMeter (certifiedPushPrice ctx width) with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok meter =>
    have same := (certifiedPushCharge _ _ _ charged).2
    have baseline := congrArg GasMeter.stateGasBaseline same
    have committed := congrArg GasMeter.stateGasCommittedSpill same
    let paid := { opening with gasMeter := meter }
    if opening.stack.size = 1024 then
      ⟨.halt paid .stackOverflow, ⟨baseline, committed⟩⟩
    else
      match opening.stack.push (certifiedPushWord ctx opening width) with
      | .error fault => ⟨.halt paid fault, ⟨baseline, committed⟩⟩
      | .ok stack => ⟨.continue { paid with pc := opening.pc + 1 + width.val, stack }, ⟨baseline, committed⟩⟩

private theorem certifiedPush_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (width : Fin 33) :
    Subtype.val <$> (pure (certifiedPush ctx opening width) : VmM m _) = pushN width ctx opening := by
  rw [map_pure]
  funext world
  change pure (Except.ok ((certifiedPush ctx opening width).val, world)) = ((pushN width ctx opening).run world).run
  unfold certifiedPush
  split
  · rename_i fault charged
    obtain ⟨short, rfl⟩ := (chargeGas_eq_error_iff _ _ _).mp charged
    exact (pushN_run_oog width ctx opening world short).symm
  · rename_i meter charged
    obtain ⟨enough, same⟩ := certifiedPushCharge _ _ _ charged
    subst meter
    by_cases full : opening.stack.size = 1024
    · rw [pushN_run_overflow width ctx opening world full enough]
      simp only [ite_eq_left full, certifiedPushPrice]
    · have bounded := Stack.size_le opening.stack
      have space : opening.stack.size < 1024 := by omega
      obtain ⟨stack, pushed, _, reached⟩ := pushN_run_success width ctx opening world space enough
      have push : opening.stack.push (certifiedPushWord ctx opening width) = .ok stack := pushed
      rw [reached]
      simp only [ite_eq_right full, push, certifiedPushPrice]

/-- Extend the four control-flow overrides with one width-indexed PUSH producer. -/
private def pushOpcodeOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match opcodePushWidth op with
    | some width => some (pure (certifiedPush ctx opening width))
    | none => jumpOpcodeOverrides op ctx opening

private theorem pushOpcodeOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (pushOpcodeOverrides (m := m) op ctx opening).isSome =
      ((jumpOpcodeOverrides (m := m) op ctx opening).isSome ||
        (decide (0x5f ≤ op.toByte.toNat) && decide (op.toByte.toNat ≤ 0x7f))) := by
  cases op <;> rfl

private theorem pushOpcodeOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : pushOpcodeOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases selected : opcodePushWidth op with
  | none =>
    exact jumpOpcodeOverrides_erases op ctx opening action (by simpa only [pushOpcodeOverrides, selected] using found)
  | some width =>
    simp only [pushOpcodeOverrides, selected, Option.some.injEq] at found
    rw [← found, certifiedPush_erases, opcodePushWidth_action op width ctx opening selected]

private theorem pushOpcodeFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, pushOpcodeOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction pushOpcodeOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases pushOpcodeOverrides fallback pushOpcodeOverrides_erases otherwise) ctx opening

private theorem pushOpcodeFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, pushOpcodeOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((fetchCertifiedOpcode (overrideCertifiedInstruction pushOpcodeOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (pushOpcodeFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def pushTestContext (wire : List UInt8) : FrameCtx :=
  let code := Bytes.ofList wire
  let config := { schedulerContext.config with costs.opcodePush0 := 5, costs.opcodePush := 9, costs.opcodeJump := 7 }
  { schedulerContext with code, jumpdests := validJumpDestinations code, config }

private def pushTestModel {ctx : FrameCtx} (result : StepResult ctx) :=
  match result with
  | .continue frame => some (0, jumpTestFrameModel frame, [])
  | .halt frame .outOfGas => some (1, jumpTestFrameModel frame, [])
  | .halt frame .stackOverflow => some (2, jumpTestFrameModel frame, [])
  | .stop frame output => some (3, jumpTestFrameModel frame, output.toList)
  | _ => none

private def pushTestStack (words : List Nat) : Stack :=
  (jumpTestStack words).getD Stack.empty

private def pushTestFullStack : Stack :=
  pushTestStack (List.replicate 1024 19)

private def checkPushFetch (wire : List UInt8) (pc gas : Nat) (stack : Stack)
    (tag reachedPc left : Nat) (expectedStack : Stack) : Bool := Id.run do
  let ctx := pushTestContext wire
  let opening := { jumpTestFrame gas stack with pc }
  let target := { jumpTestFrame left expectedStack with pc := reachedPc }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode (overrideCertifiedInstruction pushOpcodeOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let want := some (tag, jumpTestFrameModel target, [])
    pushTestModel (eraseOpcode selected) == want && pushTestModel result == want &&
      jumpTestWorldModel after == jumpTestWorldModel world && jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

#guard checkPushFetch [0x5f, 0xff] 0 5 Stack.empty 0 1 0 (pushTestStack [0])
#guard (List.range 32).all fun offset ↦
  checkPushFetch [UInt8.ofNat (0x60 + offset), 0x80] 0 10 Stack.empty 0 (offset + 2) 1
    (pushTestStack [128 * 256 ^ offset])
#guard checkPushFetch [0x00, 0x61, 0xab] 1 10 (pushTestStack [11]) 0 4 1 (pushTestStack [0xab00, 11])
#guard checkPushFetch [0x5f] 0 4 pushTestFullStack 1 0 4 pushTestFullStack
#guard checkPushFetch [0x5f] 0 5 pushTestFullStack 2 0 0 pushTestFullStack
#guard checkPushFetch [0x7f, 0x80] 0 8 pushTestFullStack 1 0 8 pushTestFullStack
#guard checkPushFetch [0x7f, 0x80] 0 9 pushTestFullStack 2 0 0 pushTestFullStack
#guard checkPushFetch [0x56, 0x5b] 0 8 (pushTestStack [1]) 0 1 1 Stack.empty

private def checkPushLargePc : Bool :=
  let pc := 2 ^ 300
  let ctx := pushTestContext [0x7f, 0x80]
  let opening := { jumpTestFrame 10 Stack.empty with pc }
  let reached := { jumpTestFrame 1 (pushTestStack [0]) with pc := pc + 33 }
  let result := (certifiedPush ctx opening 32).val
  pushTestModel result == some (0, jumpTestFrameModel reached, [])

#guard checkPushLargePc

private def checkPushFallback : Bool := Id.run do
  let ctx := pushTestContext [0x80]
  let opening := jumpTestFrame 19 Stack.empty
  let initial := testInitial 20
  let run (fault : Bool) := fetchCertifiedOpcode (overrideCertifiedInstruction pushOpcodeOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    pushTestModel (eraseOpcode selected) == some (3, jumpTestFrameModel opening, [0x80]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial && successCache == reached && failureCache == reached
  | _, _ => false

#guard checkPushFallback

end CertifiedPushOverrides


section CertifiedFixedStackOverrides

open STFSpec.Vm.Instructions (Handler Ops opImplementation dupN dupN_run_oog dupN_run_underflow
  dupN_run_overflow dupN_run_success swapN swapN_run_oog swapN_run_underflow swapN_run_success)

private inductive FixedStackOp where
  | dup (ordinal : Fin 16)
  | swap (ordinal : Fin 16)

/-- Select the fixed DUP or SWAP depth from its opcode byte. -/
private def fixedStackOp (op : Ops) : Option FixedStackOp :=
  let byte := op.toByte.toNat
  if inDup : 0x80 ≤ byte ∧ byte < 0x90 then
    some (.dup ⟨byte - 0x80, by omega⟩)
  else if inSwap : 0x90 ≤ byte ∧ byte < 0xa0 then
    some (.swap ⟨byte - 0x90, by omega⟩)
  else none

private def fixedStackPrice (ctx : FrameCtx) : FixedStackOp → Nat
  | .dup _ => ctx.config.costs.opcodeDup
  | .swap _ => ctx.config.costs.opcodeSwap

private def fixedStackHandler {m : Type → Type} [Monad m] : FixedStackOp → Handler m
  | .dup ordinal => dupN ordinal
  | .swap ordinal => swapN ordinal

private theorem fixedStackOp_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (selected : FixedStackOp) (ctx : FrameCtx) (opening : Frame)
    (found : fixedStackOp op = some selected) :
    opImplementation (m := m) op ctx opening = fixedStackHandler selected ctx opening := by
  cases op <;>
    first
    | contradiction
    | change some _ = some selected at found
      have same := Option.some.inj found
      subst selected
      rfl

private def fixedStackEdit (stack : Stack) : FixedStackOp → Except ExceptionalHalt Stack
  | .dup ordinal =>
    match stack.peek? ordinal.val with
    | none => .error .stackUnderflow
    | some word => stack.push word
  | .swap ordinal =>
    match stack.swap? 0 (ordinal.val + 1) with
    | none => .error .stackUnderflow
    | some swapped => .ok swapped

/-- Fixed DUP and SWAP pay before inspecting the required stack depth. -/
private def certifiedFixedStack (ctx : FrameCtx) (opening : Frame) (selected : FixedStackOp) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match charged : chargeGas opening.gasMeter (fixedStackPrice ctx selected) with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok meter =>
    have same := (certifiedPushCharge _ _ _ charged).2
    have baseline := congrArg GasMeter.stateGasBaseline same
    have committed := congrArg GasMeter.stateGasCommittedSpill same
    let paid := { opening with gasMeter := meter }
    match fixedStackEdit opening.stack selected with
    | .error fault => ⟨.halt paid fault, ⟨baseline, committed⟩⟩
    | .ok stack => ⟨.continue { paid with pc := opening.pc + 1, stack }, ⟨baseline, committed⟩⟩

private theorem fixedDupUnderflow (s : Stack) (ordinal : Fin 16) (short : s.size ≤ ordinal.val) :
    fixedStackEdit s (.dup ordinal) = .error .stackUnderflow := by
  have missing : s.peek? ordinal.val = none := by
    rw [Stack.peek?_eq_getElem?, List.getElem?_eq_none_iff, ← Stack.size_eq_length_toList]
    exact short
  simp only [fixedStackEdit, missing]

private theorem certifiedFixedStack_paid (ctx : FrameCtx) (opening : Frame) (selected : FixedStackOp)
    (enough : fixedStackPrice ctx selected ≤ opening.gasMeter.gasLeft) :
    (certifiedFixedStack ctx opening selected).val =
      let paid := { opening with gasMeter := { opening.gasMeter with
        gasLeft := opening.gasMeter.gasLeft - fixedStackPrice ctx selected } }
      match fixedStackEdit opening.stack selected with
      | .error fault => .halt paid fault
      | .ok stack => .continue { paid with pc := opening.pc + 1, stack } := by
  unfold certifiedFixedStack
  split
  · rename_i fault charged
    have denied := ((chargeGas_eq_error_iff _ _ _).mp charged).1
    omega
  · rename_i meter charged
    have same := (certifiedPushCharge _ _ _ charged).2
    subst meter
    cases fixedStackEdit opening.stack selected <;> rfl

private theorem certifiedFixedStack_denied (ctx : FrameCtx) (opening : Frame) (selected : FixedStackOp)
    (short : opening.gasMeter.gasLeft < fixedStackPrice ctx selected) :
    (certifiedFixedStack ctx opening selected).val = .halt opening .outOfGas := by
  unfold certifiedFixedStack
  split
  · rename_i fault charged
    have same := ((chargeGas_eq_error_iff _ _ _).mp charged).2
    subst fault
    rfl
  · rename_i meter charged
    have enough := (certifiedPushCharge _ _ _ charged).1
    omega

private theorem certifiedFixedStack_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (selected : FixedStackOp) :
    Subtype.val <$> (pure (certifiedFixedStack ctx opening selected) : VmM m _) =
      fixedStackHandler selected ctx opening := by
  rw [map_pure]
  funext world
  change pure (Except.ok ((certifiedFixedStack ctx opening selected).val, world)) =
    ((fixedStackHandler selected ctx opening).run world).run
  by_cases enough : fixedStackPrice ctx selected ≤ opening.gasMeter.gasLeft
  · rw [certifiedFixedStack_paid ctx opening selected enough]
    cases selected with
    | dup ordinal =>
      simp only [fixedStackHandler, fixedStackPrice]
      by_cases short : opening.stack.size ≤ ordinal.val
      · rw [dupN_run_underflow ordinal ctx opening world enough short, fixedDupUnderflow _ _ short]
      · by_cases full : opening.stack.size = 1024
        · rw [dupN_run_overflow ordinal ctx opening world enough full]
          simp only [fixedStackEdit]
          cases peeked : opening.stack.peek? ordinal.val with
          | none =>
            have missing := peeked
            rw [Stack.peek?_eq_getElem?, List.getElem?_eq_none_iff, ← Stack.size_eq_length_toList] at missing
            exact False.elim (short missing)
          | some word =>
            have rejected := (Stack.push_eq_error_iff opening.stack word .stackOverflow).mpr ⟨full, rfl⟩
            simp only [rejected]
        · have valid := Stack.size_le opening.stack
          have space : opening.stack.size < 1024 := by omega
          obtain ⟨word, stack, peeked, pushed, _, reached⟩ :=
            dupN_run_success ordinal ctx opening world enough (Nat.lt_of_not_ge short) space
          rw [reached]
          simp only [fixedStackEdit, peeked, pushed]
    | swap ordinal =>
      simp only [fixedStackHandler, fixedStackPrice]
      by_cases short : opening.stack.size ≤ ordinal.val + 1
      · have missing := (Stack.swap?_eq_none_iff opening.stack 0 (ordinal.val + 1)).mpr (Or.inr short)
        rw [swapN_run_underflow ordinal ctx opening world enough short]
        simp only [fixedStackEdit, missing]
      · obtain ⟨stack, _, _, swapped, _, _, _, _, reached⟩ :=
          swapN_run_success ordinal ctx opening world enough (Nat.lt_of_not_ge short)
        rw [reached]
        simp only [fixedStackEdit, swapped]
  · have short := Nat.lt_of_not_ge enough
    rw [certifiedFixedStack_denied ctx opening selected short]
    cases selected with
    | dup ordinal => exact (dupN_run_oog ordinal ctx opening world short).symm
    | swap ordinal => exact (swapN_run_oog ordinal ctx opening world short).symm

/-- Add fixed DUP and SWAP to the existing owner-local overrides. -/
private def fixedStackOpcodeOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match fixedStackOp op with
    | some selected => some (pure (certifiedFixedStack ctx opening selected))
    | none => pushOpcodeOverrides op ctx opening

private theorem fixedStackOpcodeOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (fixedStackOpcodeOverrides (m := m) op ctx opening).isSome =
      ((pushOpcodeOverrides (m := m) op ctx opening).isSome ||
        (decide (0x80 ≤ op.toByte.toNat) && decide (op.toByte.toNat < 0xa0))) := by
  cases op <;> rfl

private theorem fixedStackOpcodeOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : fixedStackOpcodeOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases selected : fixedStackOp op with
  | none =>
    exact pushOpcodeOverrides_erases op ctx opening action
      (by simpa only [fixedStackOpcodeOverrides, selected] using found)
  | some chosen =>
    simp only [fixedStackOpcodeOverrides, selected, Option.some.injEq] at found
    rw [← found, certifiedFixedStack_erases, fixedStackOp_action op chosen ctx opening selected]

private theorem fixedStackOpcodeFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, fixedStackOpcodeOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction fixedStackOpcodeOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases fixedStackOpcodeOverrides fallback fixedStackOpcodeOverrides_erases otherwise)
    ctx opening

private theorem fixedStackOpcodeFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, fixedStackOpcodeOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction fixedStackOpcodeOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (fixedStackOpcodeFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def fixedStackTestModel {ctx : FrameCtx} (result : StepResult ctx) :=
  match result with
  | .continue frame => some (0, jumpTestFrameModel frame)
  | .halt frame .outOfGas => some (1, jumpTestFrameModel frame)
  | .halt frame .stackUnderflow => some (2, jumpTestFrameModel frame)
  | .halt frame .stackOverflow => some (3, jumpTestFrameModel frame)
  | _ => none

private def checkFixedStackFetch (byte : UInt8) (gas : Nat) (words : List Nat)
    (tag reachedPc remaining : Nat) (wanted : List Nat) : Bool := Id.run do
  let base := pushTestContext [0x00, byte]
  let ctx := { base with config.costs.opcodeDup := 3, config.costs.opcodeSwap := 7 }
  let opening := { jumpTestFrame gas (pushTestStack words) with pc := 1 }
  let target := { jumpTestFrame remaining (pushTestStack wanted) with pc := reachedPc }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode (overrideCertifiedInstruction fixedStackOpcodeOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let expected := some (tag, jumpTestFrameModel target)
    fixedStackTestModel (eraseOpcode selected) == expected &&
      fixedStackTestModel result == expected &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

#guard (List.range 16).all fun index ↦
  let words := (List.range 17).map (· + 1)
  checkFixedStackFetch (UInt8.ofNat (0x80 + index)) 5 words 0 2 2 ((index + 1) :: words)
#guard (List.range 16).all fun index ↦
  let words := (List.range 17).map (· + 1)
  let swapped := (words.set 0 (index + 2)).set (index + 1) 1
  checkFixedStackFetch (UInt8.ofNat (0x90 + index)) 9 words 0 2 2 swapped
#guard checkFixedStackFetch 0x8f 2 [] 1 1 2 []
#guard checkFixedStackFetch 0x8f 3 [1, 2] 2 1 0 [1, 2]
#guard checkFixedStackFetch 0x9f 6 [] 1 1 6 []
#guard checkFixedStackFetch 0x9f 7 [1, 2] 2 1 0 [1, 2]
#guard checkFixedStackFetch 0x80 4 (List.replicate 1024 19) 3 1 1 (List.replicate 1024 19)
#guard checkFixedStackFetch 0x90 8 (1 :: 2 :: List.replicate 1022 19) 0 2 1
  (2 :: 1 :: List.replicate 1022 19)
#guard checkFixedStackFetch 0x5f 6 [1] 0 2 1 [0, 1]

private def checkFixedStackDelegation : Bool := Id.run do
  let ctx := jumpTestContext 0x3b
  let opening := jumpTestFrame 19 Stack.empty
  let initial := testInitial 20
  let run (fault : Bool) :=
    fetchCertifiedOpcode (overrideCertifiedInstruction fixedStackOpcodeOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    jumpTestStepModel (eraseOpcode selected) == some (4, jumpTestFrameModel opening, [0x3b]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial &&
      successCache == reached && failureCache == reached
  | _, _ => false

#guard checkFixedStackDelegation

end CertifiedFixedStackOverrides


section CertifiedBasicArithmetic

open STFSpec.Vm.Instructions (Ops Handler opImplementation add sub mul div sdiv mod smod)

private inductive BasicArithmeticOp where
  | add | mul | sub | div | sdiv | mod | smod

private def basicArithmeticOp : Ops → Option BasicArithmeticOp
  | .add => some .add
  | .mul => some .mul
  | .sub => some .sub
  | .div => some .div
  | .sdiv => some .sdiv
  | .mod => some .mod
  | .smod => some .smod
  | _ => none

private def basicArithmeticPrice (ctx : FrameCtx) : BasicArithmeticOp → Nat
  | .add => ctx.config.costs.opcodeAdd
  | .mul => ctx.config.costs.opcodeMul
  | .sub => ctx.config.costs.opcodeSub
  | .div => ctx.config.costs.opcodeDiv
  | .sdiv => ctx.config.costs.opcodeSdiv
  | .mod => ctx.config.costs.opcodeMod
  | .smod => ctx.config.costs.opcodeSmod

private def basicArithmeticWord : BasicArithmeticOp → U256 → U256 → U256
  | .add => U256.add
  | .mul => U256.mul
  | .sub => U256.sub
  | .div => U256.div
  | .sdiv => U256.sdiv
  | .mod => U256.mod
  | .smod => U256.smod

private def basicArithmeticHandler {m : Type → Type} [Monad m] : BasicArithmeticOp → Handler m
  | .add => add
  | .mul => mul
  | .sub => sub
  | .div => div
  | .sdiv => sdiv
  | .mod => mod
  | .smod => smod

private theorem basicArithmeticOp_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (selected : BasicArithmeticOp) (ctx : FrameCtx) (opening : Frame)
    (found : basicArithmeticOp op = some selected) :
    opImplementation (m := m) op ctx opening = basicArithmeticHandler selected ctx opening := by
  cases op <;>
    first
    | contradiction
    | change some _ = some selected at found
      have same := Option.some.inj found
      subst selected
      rfl

private def certifiedBasicArithmetic (ctx : FrameCtx) (opening : Frame) (price : Nat)
    (word : U256 → U256 → U256) : {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match opening.stack.pop with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok (left, first) =>
    match first.pop with
    | .error fault => ⟨.halt { opening with stack := first } fault, ⟨rfl, rfl⟩⟩
    | .ok (right, second) =>
      match charged : chargeGas opening.gasMeter price with
      | .error fault => ⟨.halt { opening with stack := second } fault, ⟨rfl, rfl⟩⟩
      | .ok meter =>
        have same := (certifiedPushCharge _ _ _ charged).2
        have baseline := congrArg GasMeter.stateGasBaseline same
        have committed := congrArg GasMeter.stateGasCommittedSpill same
        match second.push (word left right) with
        | .error fault => ⟨.halt { opening with stack := second, gasMeter := meter } fault, ⟨baseline, committed⟩⟩
        | .ok stack =>
          ⟨.continue { opening with pc := opening.pc + 1, stack, gasMeter := meter }, ⟨baseline, committed⟩⟩

private def basicArithmeticReference (ctx : FrameCtx) (opening : Frame) (price : Nat)
    (word : U256 → U256 → U256) : StepResult ctx :=
  match opening.stack.pop with
  | .error fault => .halt opening fault
  | .ok (left, first) =>
    match first.pop with
    | .error fault => .halt { opening with stack := first } fault
    | .ok (right, second) =>
      match chargeGas opening.gasMeter price with
      | .error fault => .halt { opening with stack := second } fault
      | .ok meter =>
        match second.push (word left right) with
        | .error fault => .halt { opening with stack := second, gasMeter := meter } fault
        | .ok stack => .continue { opening with pc := opening.pc + 1, stack, gasMeter := meter }

private theorem certifiedBasicArithmetic_val (ctx : FrameCtx) (opening : Frame) (price : Nat)
    (word : U256 → U256 → U256) :
    (certifiedBasicArithmetic ctx opening price word).val = basicArithmeticReference ctx opening price word := by
  unfold certifiedBasicArithmetic basicArithmeticReference
  split
  · rfl
  · split
    · rfl
    · split
      · rename_i fault charged
        rw [charged]
      · rename_i meter charged
        conv => rhs; rw [charged]
        split <;> rfl

private theorem certifiedBasicArithmetic_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (selected : BasicArithmeticOp) :
    Subtype.val <$> (pure (certifiedBasicArithmetic ctx opening (basicArithmeticPrice ctx selected)
      (basicArithmeticWord selected)) : VmM m _) = basicArithmeticHandler selected ctx opening := by
  rw [map_pure, certifiedBasicArithmetic_val]
  cases selected <;> rfl

private def basicArithmeticOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match basicArithmeticOp op with
    | some selected => some (pure (certifiedBasicArithmetic ctx opening (basicArithmeticPrice ctx selected)
        (basicArithmeticWord selected)))
    | none => fixedStackOpcodeOverrides op ctx opening

private theorem basicArithmeticOverrideDomain {m : Type → Type} [Monad m] (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (basicArithmeticOverrides (m := m) op ctx opening).isSome =
      ((fixedStackOpcodeOverrides (m := m) op ctx opening).isSome ||
        (decide (0x01 ≤ op.toByte.toNat) && decide (op.toByte.toNat ≤ 0x07))) := by
  cases op <;> rfl

private theorem basicArithmeticOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : basicArithmeticOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases selected : basicArithmeticOp op with
  | none => exact fixedStackOpcodeOverrides_erases op ctx opening action (by simpa only [basicArithmeticOverrides, selected] using found)
  | some chosen =>
    simp only [basicArithmeticOverrides, selected, Option.some.injEq] at found
    rw [← found, certifiedBasicArithmetic_erases, basicArithmeticOp_action op chosen ctx opening selected]

private theorem basicArithmeticFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, basicArithmeticOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction basicArithmeticOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases basicArithmeticOverrides fallback basicArithmeticOverrides_erases otherwise) ctx opening

private theorem basicArithmeticFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, basicArithmeticOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((fetchCertifiedOpcode (overrideCertifiedInstruction basicArithmeticOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (basicArithmeticFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def checkBasicArithmeticFetch (byte : UInt8) (gas : Nat) (words : List Nat)
    (tag reachedPc remaining : Nat) (wanted : List Nat) : Bool := Id.run do
  let base := pushTestContext [0x00, byte]
  let costs := { base.config.costs with
    opcodeAdd := 3
    opcodeMul := 5
    opcodeSub := 3
    opcodeDiv := 5
    opcodeSdiv := 5
    opcodeMod := 5
    opcodeSmod := 5
    opcodeDup := 3 }
  let ctx := { base with config.costs := costs }
  let opening := { jumpTestFrame gas (pushTestStack words) with pc := 1 }
  let target := { jumpTestFrame remaining (pushTestStack wanted) with pc := reachedPc }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode (overrideCertifiedInstruction basicArithmeticOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let expected := some (tag, jumpTestFrameModel target)
    fixedStackTestModel (eraseOpcode selected) == expected &&
      fixedStackTestModel result == expected &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

#guard checkBasicArithmeticFetch 0x80 6 [12, 9] 0 2 3 [12, 12, 9]

#guard checkBasicArithmeticFetch 0x01 0 [] 2 1 0 []
#guard checkBasicArithmeticFetch 0x03 0 [7] 2 1 0 []
#guard checkBasicArithmeticFetch 0x02 4 [3, 5, 11] 1 1 4 [11]
#guard checkBasicArithmeticFetch 0x01 3 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 1, 7] 0 2 0 [0, 7]
#guard checkBasicArithmeticFetch 0x03 3 [2, 7, 9] 0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639931, 9]
#guard checkBasicArithmeticFetch 0x03 3 [7, 2, 9] 0 2 0 [5, 9]
#guard checkBasicArithmeticFetch 0x02 5 [57896044618658097711785492504343953926634992332820282019728792003956564819968, 2, 8] 0 2 0 [0, 8]
#guard checkBasicArithmeticFetch 0x02 8 [3, 4, 19] 0 2 3 [12, 19]
#guard checkBasicArithmeticFetch 0x01 5 (1 :: 2 :: List.replicate 1022 7) 0 2 2 (3 :: 7 :: List.replicate 1021 7)
#guard checkBasicArithmeticFetch 0x01 3 [0, 0] 0 2 0 [0]
#guard checkBasicArithmeticFetch 0x02 0 [] 2 1 0 []
#guard checkBasicArithmeticFetch 0x01 2 [8, 3, 7] 1 1 2 [7]
#guard checkBasicArithmeticFetch 0x03 2 [8, 3, 7] 1 1 2 [7]

#guard checkBasicArithmeticFetch 0x04 0 []
  2 1 0 []

#guard checkBasicArithmeticFetch 0x05 0 [115792089237316195423570985008687907853269984665640564039457584007913129639935]
  2 1 0 []

#guard checkBasicArithmeticFetch 0x06 4 [17, 5, 9]
  1 1 4 [9]

#guard checkBasicArithmeticFetch 0x07 4 [115792089237316195423570985008687907853269984665640564039457584007913129639919, 5, 9]
  1 1 4 [9]

#guard checkBasicArithmeticFetch 0x04 5 [17, 5, 9]
  0 2 0 [3, 9]

#guard checkBasicArithmeticFetch 0x04 5 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 9]
  0 2 0 [0, 9]

#guard checkBasicArithmeticFetch 0x04 6 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 57896044618658097711785492504343953926634992332820282019728792003956564819968, 9]
  0 2 1 [1, 9]

#guard checkBasicArithmeticFetch 0x05 5 [57896044618658097711785492504343953926634992332820282019728792003956564819968, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 9]
  0 2 0 [57896044618658097711785492504343953926634992332820282019728792003956564819968, 9]

#guard checkBasicArithmeticFetch 0x05 5 [115792089237316195423570985008687907853269984665640564039457584007913129639919, 5, 9]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639933, 9]

#guard checkBasicArithmeticFetch 0x05 5 [17, 115792089237316195423570985008687907853269984665640564039457584007913129639931, 9]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639933, 9]

#guard checkBasicArithmeticFetch 0x05 5 [115792089237316195423570985008687907853269984665640564039457584007913129639919, 115792089237316195423570985008687907853269984665640564039457584007913129639931, 9]
  0 2 0 [3, 9]

#guard checkBasicArithmeticFetch 0x05 5 [57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 9]
  0 2 0 [0, 9]

#guard checkBasicArithmeticFetch 0x06 5 [17, 5, 9]
  0 2 0 [2, 9]

#guard checkBasicArithmeticFetch 0x06 5 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 9]
  0 2 0 [0, 9]

#guard checkBasicArithmeticFetch 0x07 5 [115792089237316195423570985008687907853269984665640564039457584007913129639919, 5, 9]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639934, 9]

#guard checkBasicArithmeticFetch 0x07 5 [17, 115792089237316195423570985008687907853269984665640564039457584007913129639931, 9]
  0 2 0 [2, 9]

#guard checkBasicArithmeticFetch 0x07 5 [115792089237316195423570985008687907853269984665640564039457584007913129639919, 115792089237316195423570985008687907853269984665640564039457584007913129639931, 9]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639934, 9]

#guard checkBasicArithmeticFetch 0x07 5 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 9]
  0 2 0 [0, 9]

#guard checkBasicArithmeticFetch 0x04 8 (17 :: 5 :: List.replicate 1022 9)
  0 2 3 (3 :: List.replicate 1022 9)

private def checkBasicArithmeticDelegation : Bool := Id.run do
  let ctx := jumpTestContext 0x3b
  let opening := jumpTestFrame 19 Stack.empty
  let start := testInitial 20
  let run (fault : Bool) :=
    fetchCertifiedOpcode (overrideCertifiedInstruction basicArithmeticOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run start).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run start).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    jumpTestStepModel (eraseOpcode selected) == some (4, jumpTestFrameModel opening, [0x3b]) &&
      jumpTestWorldModel after == jumpTestWorldModel start &&
      successCache == reached && failureCache == reached
  | _, _ => false

#guard checkBasicArithmeticDelegation

end CertifiedBasicArithmetic


section CertifiedModularArithmetic

open STFSpec.Vm.Instructions (Ops Handler opImplementation addmod mulmod)

private inductive ModularArithmeticOp where
  | addmod | mulmod

private def modularArithmeticOp : Ops → Option ModularArithmeticOp
  | .addmod => some .addmod
  | .mulmod => some .mulmod
  | _ => none

private def modularArithmeticPrice (ctx : FrameCtx) : ModularArithmeticOp → Nat
  | .addmod => ctx.config.costs.opcodeAddmod
  | .mulmod => ctx.config.costs.opcodeMulmod

private def modularArithmeticWord : ModularArithmeticOp → U256 → U256 → U256 → U256
  | .addmod => U256.addmod
  | .mulmod => U256.mulmod

private def modularArithmeticHandler {m : Type → Type} [Monad m] : ModularArithmeticOp → Handler m
  | .addmod => addmod
  | .mulmod => mulmod

private theorem modularArithmeticOp_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (selected : ModularArithmeticOp) (ctx : FrameCtx) (opening : Frame)
    (found : modularArithmeticOp op = some selected) :
    opImplementation (m := m) op ctx opening = modularArithmeticHandler selected ctx opening := by
  cases op <;>
    first
    | contradiction
    | change some _ = some selected at found
      have same := Option.some.inj found
      subst selected
      rfl

private def certifiedModularArithmetic (ctx : FrameCtx) (opening : Frame) (price : Nat)
    (word : U256 → U256 → U256 → U256) : {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match opening.stack.pop with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok (first, rest) =>
    let chosen := certifiedBasicArithmetic ctx { opening with stack := rest } price (word first)
    ⟨chosen.val, by
      have kept := chosen.property
      generalize chosen.val = result at kept ⊢
      cases result <;> simp only [OpcodeCoordinates] at kept ⊢
      all_goals
        first
        | exact ⟨kept.baseline, kept.committed⟩
        | exact ⟨⟨kept.1.baseline, kept.1.committed⟩, kept.2⟩⟩

private theorem certifiedModularArithmetic_val (ctx : FrameCtx) (opening : Frame) (price : Nat)
    (word : U256 → U256 → U256 → U256) :
    (certifiedModularArithmetic ctx opening price word).val =
      match opening.stack.pop with
      | .error fault => .halt opening fault
      | .ok (first, rest) => basicArithmeticReference ctx { opening with stack := rest } price (word first) := by
  cases popped : opening.stack.pop with
  | error fault => simp only [certifiedModularArithmetic, popped]
  | ok pair =>
    obtain ⟨first, rest⟩ := pair
    simp only [certifiedModularArithmetic, popped, certifiedBasicArithmetic_val]

private theorem certifiedModularArithmetic_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (selected : ModularArithmeticOp) :
    Subtype.val <$> (pure (certifiedModularArithmetic ctx opening (modularArithmeticPrice ctx selected)
      (modularArithmeticWord selected)) : VmM m _) = modularArithmeticHandler selected ctx opening := by
  rw [map_pure, certifiedModularArithmetic_val]
  cases selected <;> rfl

private def modularArithmeticOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match modularArithmeticOp op with
    | some selected => some (pure (certifiedModularArithmetic ctx opening (modularArithmeticPrice ctx selected)
        (modularArithmeticWord selected)))
    | none => basicArithmeticOverrides op ctx opening

private theorem modularArithmeticOverrideDomain {m : Type → Type} [Monad m] (op : Ops) (ctx : FrameCtx)
    (opening : Frame) : (modularArithmeticOverrides (m := m) op ctx opening).isSome =
      ((basicArithmeticOverrides (m := m) op ctx opening).isSome ||
        (decide (op.toByte = 0x08) || decide (op.toByte = 0x09))) := by
  cases op <;> rfl

private theorem modularArithmeticOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : modularArithmeticOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases selected : modularArithmeticOp op with
  | none =>
    exact basicArithmeticOverrides_erases op ctx opening action
      (by simpa only [modularArithmeticOverrides, selected] using found)
  | some chosen =>
    simp only [modularArithmeticOverrides, selected, Option.some.injEq] at found
    rw [← found, certifiedModularArithmetic_erases, modularArithmeticOp_action op chosen ctx opening selected]

private theorem modularArithmeticFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, modularArithmeticOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction modularArithmeticOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases modularArithmeticOverrides fallback modularArithmeticOverrides_erases otherwise) ctx opening

private theorem modularArithmeticFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, modularArithmeticOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((fetchCertifiedOpcode (overrideCertifiedInstruction modularArithmeticOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (modularArithmeticFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def checkModularFetch (byte : UInt8) (gas : Nat) (words : List Nat)
    (tag reachedPc remaining : Nat) (wanted : List Nat) : Bool := Id.run do
  let base := pushTestContext [0x00, byte]
  let costs := { base.config.costs with opcodeAddmod := 8, opcodeMulmod := 8, opcodeSdiv := 5 }
  let ctx := { base with config.costs := costs }
  let opening := { jumpTestFrame gas (pushTestStack words) with
    pc := 1
    gasMeter := ⟨gas, 31, 37, -3, 7, 11⟩ }
  let target := { jumpTestFrame remaining (pushTestStack wanted) with
    pc := reachedPc
    gasMeter := ⟨remaining, 31, 37, -3, 7, 11⟩ }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode (overrideCertifiedInstruction modularArithmeticOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let expected := some (tag, jumpTestFrameModel target)
    fixedStackTestModel (eraseOpcode selected) == expected &&
      fixedStackTestModel result == expected &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

#guard checkModularFetch 0x05 5 [9, 2, 1] 0 2 0 [4, 1]
#guard checkModularFetch 0x08 0 [] 2 1 0 []
#guard checkModularFetch 0x09 0 [1] 2 1 0 []
#guard checkModularFetch 0x08 0 [1, 2] 2 1 0 []
#guard checkModularFetch 0x09 7 [1, 2, 3, 9] 1 1 7 [9]
#guard checkModularFetch 0x08 8 [14, 17, 7, 9] 0 2 0 [3, 9]
#guard checkModularFetch 0x09 8 [14, 17, 9, 8] 0 2 0 [4, 8]
#guard checkModularFetch 0x08 8 [2, 7, 0, 9] 0 2 0 [0, 9]
#guard checkModularFetch 0x09 8 [2, 7, 0, 9] 0 2 0 [0, 9]
#guard checkModularFetch 0x08 10 [(2^256)-1, 1, 3, 9] 0 2 2 [1, 9]
#guard checkModularFetch 0x09 10 [2^255, 2, 3, 9] 0 2 2 [1, 9]
#guard checkModularFetch 0x09 8 (3 :: 4 :: 7 :: List.replicate 1021 9) 0 2 0
  (5 :: List.replicate 1021 9)

end CertifiedModularArithmetic


section CertifiedExpSignextend

open STFSpec.Vm.Instructions (Ops opImplementation exp signextend)

private def expOpcodePrice (ctx : FrameCtx) (exponent : U256) : Nat :=
  ctx.config.costs.opcodeExpBase + ctx.config.costs.opcodeExpPerByte *
    ((U256.bitLength exponent + 7) / 8)

private def certifiedExp (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match opening.stack.pop with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok (base, first) =>
    match first.pop with
    | .error fault => ⟨.halt { opening with stack := first } fault, ⟨rfl, rfl⟩⟩
    | .ok (exponent, second) =>
      match charged : chargeGas opening.gasMeter (expOpcodePrice ctx exponent) with
      | .error fault => ⟨.halt { opening with stack := second } fault, ⟨rfl, rfl⟩⟩
      | .ok meter =>
        have same := (certifiedPushCharge _ _ _ charged).2
        have baseline := congrArg GasMeter.stateGasBaseline same
        have committed := congrArg GasMeter.stateGasCommittedSpill same
        match second.push (U256.exp base exponent) with
        | .error fault => ⟨.halt { opening with stack := second, gasMeter := meter } fault, ⟨baseline, committed⟩⟩
        | .ok stack =>
          ⟨.continue { opening with pc := opening.pc + 1, stack, gasMeter := meter }, ⟨baseline, committed⟩⟩

private def expOpcodeReference (ctx : FrameCtx) (opening : Frame) : StepResult ctx :=
  match opening.stack.pop with
  | .error fault => .halt opening fault
  | .ok (base, first) =>
    match first.pop with
    | .error fault => .halt { opening with stack := first } fault
    | .ok (exponent, second) =>
      match chargeGas opening.gasMeter (expOpcodePrice ctx exponent) with
      | .error fault => .halt { opening with stack := second } fault
      | .ok meter =>
        match second.push (U256.exp base exponent) with
        | .error fault => .halt { opening with stack := second, gasMeter := meter } fault
        | .ok stack => .continue { opening with pc := opening.pc + 1, stack, gasMeter := meter }

private theorem certifiedExp_val (ctx : FrameCtx) (opening : Frame) :
    (certifiedExp ctx opening).val = expOpcodeReference ctx opening := by
  unfold certifiedExp expOpcodeReference
  split
  · rfl
  · split
    · rfl
    · split
      · rename_i fault charged
        rw [charged]
      · rename_i meter charged
        conv => rhs; rw [charged]
        split <;> rfl

private theorem certifiedExp_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> (pure (certifiedExp ctx opening) : VmM m _) = exp ctx opening := by
  rw [map_pure, certifiedExp_val]
  rfl

private theorem certifiedSignextend_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> (pure (certifiedBasicArithmetic ctx opening ctx.config.costs.opcodeSignextend
      U256.signextend) : VmM m _) = signextend ctx opening := by
  rw [map_pure, certifiedBasicArithmetic_val]
  rfl

private def expSignextendOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match op with
    | .exp => some (pure (certifiedExp ctx opening))
    | .signextend => some (pure (certifiedBasicArithmetic ctx opening ctx.config.costs.opcodeSignextend U256.signextend))
    | _ => modularArithmeticOverrides op ctx opening

private theorem expSignextendOverrideDomain {m : Type → Type} [Monad m] (op : Ops) (ctx : FrameCtx)
    (opening : Frame) : (expSignextendOverrides (m := m) op ctx opening).isSome =
      ((modularArithmeticOverrides (m := m) op ctx opening).isSome ||
        (decide (op.toByte = 0x0a) || decide (op.toByte = 0x0b))) := by
  cases op <;> rfl

private theorem expSignextendOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : expSignextendOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;>
    first
    | exact modularArithmeticOverrides_erases _ ctx opening action found
    | simp only [expSignextendOverrides, Option.some.injEq] at found
      rw [← found, certifiedExp_erases]
      rfl
    | simp only [expSignextendOverrides, Option.some.injEq] at found
      rw [← found, certifiedSignextend_erases]
      rfl

private theorem expSignextendFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, expSignextendOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction expSignextendOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases expSignextendOverrides fallback expSignextendOverrides_erases otherwise)
    ctx opening

private theorem expSignextendFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, expSignextendOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((fetchCertifiedOpcode (overrideCertifiedInstruction expSignextendOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (expSignextendFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

end CertifiedExpSignextend

section ExpSignextendControls

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def checkExpSignextendFetch (byte : UInt8) (gas : Nat) (words : List Nat)
    (tag reachedPc remaining : Nat) (wanted : List Nat)
    (expBase : Nat := 10) (expPerByte : Nat := 50) (signPrice : Nat := 5) : Bool := Id.run do
  let base := pushTestContext [0x00, byte]
  let costs := { base.config.costs with
    opcodeExpBase := expBase
    opcodeExpPerByte := expPerByte
    opcodeSignextend := signPrice
    opcodeAddmod := 8 }
  let ctx := { base with config.costs := costs }
  let opening := { jumpTestFrame gas (pushTestStack words) with
    pc := 1
    gasMeter := ⟨gas, 31, 37, -3, 7, 11⟩ }
  let target := { jumpTestFrame remaining (pushTestStack wanted) with
    pc := reachedPc
    gasMeter := ⟨remaining, 31, 37, -3, 7, 11⟩ }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode (overrideCertifiedInstruction expSignextendOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let expected := some (tag, jumpTestFrameModel target)
    fixedStackTestModel (eraseOpcode selected) == expected &&
      fixedStackTestModel result == expected &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

#guard checkExpSignextendFetch 0x0a 0 []
  2 1 0 []
#guard checkExpSignextendFetch 0x0a 0 [115792089237316195423570985008687907853269984665640564039457584007913129639935]
  2 1 0 []
#guard checkExpSignextendFetch 0x0a 10 [0, 0, 19]
  0 2 0 [1, 19]
#guard checkExpSignextendFetch 0x0a 9 [3, 0, 29]
  1 1 9 [29]
#guard checkExpSignextendFetch 0x0a 60 [2, 3, 37]
  0 2 0 [8, 37]
#guard checkExpSignextendFetch 0x0a 60 [3, 2, 41]
  0 2 0 [9, 41]
#guard checkExpSignextendFetch 0x0a 60 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 1, 43]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 43]
#guard checkExpSignextendFetch 0x0a 60 [3, 255, 47]
  0 2 0 [30105856329313121259034165984855370080505235931950749611910678530185834636971, 47]
#guard checkExpSignextendFetch 0x0a 109 [3, 256, 53]
  1 1 109 [53]
#guard checkExpSignextendFetch 0x0a 110 [3, 256, 59]
  0 2 0 [90317568987939363777102497954566110241515707795852248835732035590557503910913, 59]
#guard checkExpSignextendFetch 0x0a 110 [5, 65535, 61]
  0 2 0 [101448396624284501697466181121101502924929079613850203749377643055836590296269, 61]
#guard checkExpSignextendFetch 0x0a 160 [5, 65536, 67]
  0 2 0 [44073626172157726793046965570755883211565459406688762589057879247530432921601, 67]
#guard checkExpSignextendFetch 0x0a 1560 [3, 452312848583266388373324160190187140051835877600158453279131187530910662655, 71]
  0 2 0 [75385474763877731395554026698364523341972646266693075546521864588485110442667, 71]
#guard checkExpSignextendFetch 0x0a 1610 [3, 452312848583266388373324160190187140051835877600158453279131187530910662656, 73]
  0 2 0 [110364335054316998763091095086405662172647954134438662600108009757542201688065, 73]
#guard checkExpSignextendFetch 0x0a 1609 [3, 57896044618658097711785492504343953926634992332820282019728792003956564819968, 79]
  1 1 1609 [79]
#guard checkExpSignextendFetch 0x0a 1610 [3, 57896044618658097711785492504343953926634992332820282019728792003956564819968, 83]
  0 2 0 [1, 83]
#guard checkExpSignextendFetch 0x0a 1612 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 89]
  0 2 2 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 89]
#guard checkExpSignextendFetch 0x0a 60 ([5, 1] ++ List.replicate 1022 13)
  0 2 0 ([5] ++ List.replicate 1022 13)
#guard checkExpSignextendFetch 0x0b 0 []
  2 1 0 []
#guard checkExpSignextendFetch 0x0b 0 [115792089237316195423570985008687907853269984665640564039457584007913129639935]
  2 1 0 []
#guard checkExpSignextendFetch 0x0b 5 [0, 57896044618658097711785492504343953926634992332820282019728792003956564820095, 5]
  0 2 0 [127, 5]
#guard checkExpSignextendFetch 0x0b 5 [0, 128, 7]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639808, 7]
#guard checkExpSignextendFetch 0x0b 5 [0, 255, 11]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 11]
#guard checkExpSignextendFetch 0x0b 5 [1, 16809983, 13]
  0 2 0 [32767, 13]
#guard checkExpSignextendFetch 0x0b 5 [1, 32768, 17]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129607168, 17]
#guard checkExpSignextendFetch 0x0b 5 [30, 226156424291633194186662080095093570025917938800079226639565593765455331327, 19]
  0 2 0 [226156424291633194186662080095093570025917938800079226639565593765455331327, 19]
#guard checkExpSignextendFetch 0x0b 5 [30, 226156424291633194186662080095093570025917938800079226639565593765455331328, 23]
  0 2 0 [115565932813024562229384322928592814283244066726840484812818018414147674308608, 23]
#guard checkExpSignextendFetch 0x0b 5 [31, 57896044618658097711785492504343953926634992332820282019728792003956564820039, 29]
  0 2 0 [57896044618658097711785492504343953926634992332820282019728792003956564820039, 29]
#guard checkExpSignextendFetch 0x0b 5 [32, 57896044618658097711785492504343953926634992332820282019728792003956564820041, 31]
  0 2 0 [57896044618658097711785492504343953926634992332820282019728792003956564820041, 31]
#guard checkExpSignextendFetch 0x0b 5 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 57896044618658097711785492504343953926634992332820282019728792003956564820047, 37]
  0 2 0 [57896044618658097711785492504343953926634992332820282019728792003956564820047, 37]
#guard checkExpSignextendFetch 0x0b 4 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 128, 41]
  1 1 4 [41]
#guard checkExpSignextendFetch 0x0b 5 [0, 0, 43]
  0 2 0 [0, 43]
#guard checkExpSignextendFetch 0x0b 7 ([0, 128] ++ List.replicate 1022 17)
  0 2 2 ([115792089237316195423570985008687907853269984665640564039457584007913129639808] ++ List.replicate 1022 17)

#guard checkExpSignextendFetch 0x0a 13 [2, 256, 9] 0 2 0 [0, 9] (expBase := 7) (expPerByte := 3)
#guard checkExpSignextendFetch 0x0a 12 [2, 256, 9] 1 1 12 [9] (expBase := 7) (expPerByte := 3)
#guard checkExpSignextendFetch 0x0a 0 [2, 8, 9] 0 2 0 [256, 9] (expBase := 0) (expPerByte := 0)
#guard checkExpSignextendFetch 0x0b 6 [32, 3, 9] 1 1 6 [9] (signPrice := 7)
#guard checkExpSignextendFetch 0x08 8 [14, 17, 7, 9] 0 2 0 [3, 9]

private def checkExpSignextendDelegation : Bool := Id.run do
  let ctx := jumpTestContext 0x3b
  let opening := { jumpTestFrame 19 Stack.empty with gasMeter := ⟨19, 31, 37, -3, 7, 11⟩ }
  let initial := testInitial 20
  let run (fault : Bool) :=
    fetchCertifiedOpcode (overrideCertifiedInstruction expSignextendOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    jumpTestStepModel (eraseOpcode selected) == some (4, jumpTestFrameModel opening, [0x3b]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial &&
      successCache == reached && failureCache == reached
  | _, _ => false

#guard checkExpSignextendDelegation

end ExpSignextendControls



section CertifiedWordComparisons

open STFSpec.Vm.Instructions (Ops Handler opImplementation)

/-- Erase the binary certificate using only the raw handler's ordered run laws. -/
private theorem certifiedWordBinary_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (price : Nat) (word : U256 → U256 → U256)
    (action : VmM m (StepResult ctx))
    (empty : ∀ world : VmWorld m, opening.stack.toList = [] →
      (action.run world).run = pure (.ok (.halt opening .stackUnderflow, world)))
    (singleton : ∀ (world : VmWorld m) x, opening.stack.toList = [x] →
      ∃ rest : Stack, opening.stack.pop = .ok (x, rest) ∧ rest.toList = [] ∧
        (action.run world).run = pure (.ok (.halt { opening with stack := rest } .stackUnderflow, world)))
    (shortage : ∀ (world : VmWorld m) x y tail, opening.stack.toList = x :: y :: tail →
      opening.gasMeter.gasLeft < price →
      ∃ first second : Stack, opening.stack.pop = .ok (x, first) ∧ first.pop = .ok (y, second) ∧
        second.toList = tail ∧
        (action.run world).run = pure (.ok (.halt { opening with stack := second } .outOfGas, world)))
    (success : ∀ (world : VmWorld m) x y tail, opening.stack.toList = x :: y :: tail →
      price ≤ opening.gasMeter.gasLeft →
      ∃ first second out : Stack, opening.stack.pop = .ok (x, first) ∧ first.pop = .ok (y, second) ∧
        second.toList = tail ∧ second.push (word x y) = .ok out ∧ out.toList = word x y :: tail ∧
        (action.run world).run = pure (.ok (.continue { opening with
          pc := opening.pc + 1
          stack := out
          gasMeter := { opening.gasMeter with gasLeft := opening.gasMeter.gasLeft - price } }, world))) :
    Subtype.val <$> (pure (certifiedBasicArithmetic ctx opening price word) : VmM m _) = action := by
  rw [map_pure, certifiedBasicArithmetic_val]
  funext world
  change pure (.ok (basicArithmeticReference ctx opening price word, world)) = (action.run world).run
  cases shape : opening.stack.toList with
  | nil =>
    rw [empty world shape]
    have pop := (Stack.pop_eq_error_iff opening.stack .stackUnderflow).2 ⟨shape, rfl⟩
    simp only [basicArithmeticReference, pop]
  | cons x tail =>
    cases tail with
    | nil =>
      obtain ⟨rest, popped, emptyRest, result⟩ := singleton world x shape
      have pop := (Stack.pop_eq_error_iff rest .stackUnderflow).2 ⟨emptyRest, rfl⟩
      simp only [basicArithmeticReference, popped, pop, result]
    | cons y tail =>
      by_cases affordable : price ≤ opening.gasMeter.gasLeft
      · obtain ⟨first, second, out, pop₁, pop₂, _, push, _, result⟩ :=
          success world x y tail shape affordable
        simp only [basicArithmeticReference, pop₁, pop₂, chargeGas_of_le _ _ affordable, push, result]
      · have tooHigh := Nat.lt_of_not_ge affordable
        obtain ⟨first, second, pop₁, pop₂, _, result⟩ := shortage world x y tail shape tooHigh
        have denied := (chargeGas_eq_error_iff opening.gasMeter price .outOfGas).2 ⟨tooHigh, rfl⟩
        simp only [basicArithmeticReference, pop₁, pop₂, denied, result]

private def certifiedWordUnary (ctx : FrameCtx) (opening : Frame) (price : Nat)
    (word : U256 → U256) : {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match opening.stack.pop with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok (input, rest) =>
    match payment : chargeGas opening.gasMeter price with
    | .error fault => ⟨.halt { opening with stack := rest } fault, ⟨rfl, rfl⟩⟩
    | .ok paid =>
      have same := (certifiedPushCharge _ _ _ payment).2
      have baseline := congrArg GasMeter.stateGasBaseline same
      have committed := congrArg GasMeter.stateGasCommittedSpill same
      match rest.push (word input) with
      | .error fault => ⟨.halt { opening with stack := rest, gasMeter := paid } fault, ⟨baseline, committed⟩⟩
      | .ok stack =>
        ⟨.continue { opening with pc := opening.pc + 1, stack, gasMeter := paid }, ⟨baseline, committed⟩⟩

private def wordUnaryReference (ctx : FrameCtx) (opening : Frame) (price : Nat) (word : U256 → U256) :
    StepResult ctx :=
  match opening.stack.pop with
  | .error fault => .halt opening fault
  | .ok (input, rest) =>
    match chargeGas opening.gasMeter price with
    | .error fault => .halt { opening with stack := rest } fault
    | .ok paid =>
      match rest.push (word input) with
      | .error fault => .halt { opening with stack := rest, gasMeter := paid } fault
      | .ok stack => .continue { opening with pc := opening.pc + 1, stack, gasMeter := paid }

private theorem certifiedWordUnary_val (ctx : FrameCtx) (opening : Frame) (price : Nat) (word : U256 → U256) :
    (certifiedWordUnary ctx opening price word).val = wordUnaryReference ctx opening price word := by
  unfold certifiedWordUnary wordUnaryReference
  split
  · rfl
  · split
    · rename_i fault charged
      rw [charged]
    · rename_i meter charged
      conv => rhs; rw [charged]
      split <;> rfl

/-- Erase the unary certificate using only the raw handler's ordered run laws. -/
private theorem certifiedWordUnary_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (price : Nat) (word : U256 → U256)
    (action : VmM m (StepResult ctx))
    (empty : ∀ world : VmWorld m, opening.stack.toList = [] →
      (action.run world).run = pure (.ok (.halt opening .stackUnderflow, world)))
    (shortage : ∀ (world : VmWorld m) x tail, opening.stack.toList = x :: tail →
      opening.gasMeter.gasLeft < price →
      ∃ rest : Stack, opening.stack.pop = .ok (x, rest) ∧ rest.toList = tail ∧
        (action.run world).run = pure (.ok (.halt { opening with stack := rest } .outOfGas, world)))
    (success : ∀ (world : VmWorld m) x tail, opening.stack.toList = x :: tail →
      price ≤ opening.gasMeter.gasLeft →
      ∃ rest out : Stack, opening.stack.pop = .ok (x, rest) ∧ rest.toList = tail ∧
        rest.push (word x) = .ok out ∧ out.toList = word x :: tail ∧
        (action.run world).run = pure (.ok (.continue { opening with
          pc := opening.pc + 1
          stack := out
          gasMeter := { opening.gasMeter with gasLeft := opening.gasMeter.gasLeft - price } }, world))) :
    Subtype.val <$> (pure (certifiedWordUnary ctx opening price word) : VmM m _) = action := by
  rw [map_pure, certifiedWordUnary_val]
  funext world
  change pure (.ok (wordUnaryReference ctx opening price word, world)) = (action.run world).run
  cases shape : opening.stack.toList with
  | nil =>
    rw [empty world shape]
    have pop := (Stack.pop_eq_error_iff opening.stack .stackUnderflow).2 ⟨shape, rfl⟩
    simp only [wordUnaryReference, pop]
  | cons x tail =>
    by_cases affordable : price ≤ opening.gasMeter.gasLeft
    · obtain ⟨rest, out, popped, _, push, _, result⟩ := success world x tail shape affordable
      simp only [wordUnaryReference, popped, chargeGas_of_le _ _ affordable, push, result]
    · have tooHigh := Nat.lt_of_not_ge affordable
      obtain ⟨rest, popped, _, result⟩ := shortage world x tail shape tooHigh
      have denied := (chargeGas_eq_error_iff opening.gasMeter price .outOfGas).2 ⟨tooHigh, rfl⟩
      simp only [wordUnaryReference, popped, denied, result]


open STFSpec.Vm.Instructions (lessThan greaterThan signedLessThan signedGreaterThan equal isZero
  bitwiseAnd bitwiseOr bitwiseXor bitwiseNot getByte bitwiseShl bitwiseShr bitwiseSar countLeadingZeros)

private inductive BinaryWordOp where
  | lt | gt | slt | sgt | eq | and | or | xor | byte | shl | shr | sar

private inductive UnaryWordOp where
  | iszero | not | clz

private def wordComparisonOp : Ops → Option (BinaryWordOp ⊕ UnaryWordOp)
  | .lt => some (.inl .lt)
  | .gt => some (.inl .gt)
  | .slt => some (.inl .slt)
  | .sgt => some (.inl .sgt)
  | .eq => some (.inl .eq)
  | .and => some (.inl .and)
  | .or => some (.inl .or)
  | .xor => some (.inl .xor)
  | .byte => some (.inl .byte)
  | .shl => some (.inl .shl)
  | .shr => some (.inl .shr)
  | .sar => some (.inl .sar)
  | .iszero => some (.inr .iszero)
  | .not => some (.inr .not)
  | .clz => some (.inr .clz)
  | _ => none

private def binaryWordParameters (ctx : FrameCtx) : BinaryWordOp → Nat × (U256 → U256 → U256)
  | .lt => (ctx.config.costs.opcodeLt, U256.lt)
  | .gt => (ctx.config.costs.opcodeGt, U256.gt)
  | .slt => (ctx.config.costs.opcodeSlt, U256.slt)
  | .sgt => (ctx.config.costs.opcodeSgt, U256.sgt)
  | .eq => (ctx.config.costs.opcodeEq, U256.eq)
  | .and => (ctx.config.costs.opcodeAnd, U256.and)
  | .or => (ctx.config.costs.opcodeOr, U256.or)
  | .xor => (ctx.config.costs.opcodeXor, U256.xor)
  | .byte => (ctx.config.costs.opcodeByte, U256.byte)
  | .shl => (ctx.config.costs.opcodeShl, U256.shl)
  | .shr => (ctx.config.costs.opcodeShr, U256.shr)
  | .sar => (ctx.config.costs.opcodeSar, U256.sar)

private def unaryWordParameters (ctx : FrameCtx) : UnaryWordOp → Nat × (U256 → U256)
  | .iszero => (ctx.config.costs.opcodeIsZero, U256.iszero)
  | .not => (ctx.config.costs.opcodeNot, U256.not)
  | .clz => (ctx.config.costs.opcodeClz, U256.clz)

private def wordComparisonHandler {m : Type → Type} [Monad m] : BinaryWordOp ⊕ UnaryWordOp → Handler m
  | .inl .lt => lessThan
  | .inl .gt => greaterThan
  | .inl .slt => signedLessThan
  | .inl .sgt => signedGreaterThan
  | .inl .eq => equal
  | .inl .and => bitwiseAnd
  | .inl .or => bitwiseOr
  | .inl .xor => bitwiseXor
  | .inl .byte => getByte
  | .inl .shl => bitwiseShl
  | .inl .shr => bitwiseShr
  | .inl .sar => bitwiseSar
  | .inr .iszero => isZero
  | .inr .not => bitwiseNot
  | .inr .clz => countLeadingZeros


private theorem wordComparisonOp_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (selected : BinaryWordOp ⊕ UnaryWordOp) (ctx : FrameCtx) (opening : Frame)
    (found : wordComparisonOp op = some selected) :
    opImplementation (m := m) op ctx opening = wordComparisonHandler selected ctx opening := by
  cases op <;>
    first
    | contradiction
    | change some _ = some selected at found
      have same := Option.some.inj found
      subst selected
      rfl

private theorem wordStackEmpty (stack : Stack) (empty : stack.size = 0) :
    stack.pop = .error .stackUnderflow := by
  rw [Stack.size_eq_length_toList] at empty
  exact (Stack.pop_eq_error_iff stack .stackUnderflow).2 ⟨List.length_eq_zero_iff.mp empty, rfl⟩

private theorem wordPopNotError (stack : Stack) (fault : ExceptionalHalt) (nonempty : stack.size ≠ 0)
    (popped : stack.pop = .error fault) : False := by
  have empty := ((Stack.pop_eq_error_iff stack fault).1 popped).1
  apply nonempty
  simp only [Stack.size_eq_length_toList, empty, List.length_nil]

private theorem wordPushNotError (stack tail : Stack) (top value : U256) (fault : ExceptionalHalt)
    (popped : stack.pop = .ok (top, tail)) (pushed : tail.push value = .error fault) : False := by
  have bound := stack.size_le
  have model := (Stack.pop_eq_ok_iff stack tail top).1 popped
  have full := ((Stack.push_eq_error_iff tail value fault).1 pushed).1
  rw [Stack.size_eq_length_toList, model, List.length_cons] at bound
  rw [Stack.size_eq_length_toList] at full
  omega

/-- Take the entry stack after checking emptiness. A completed pop leaves room for its replacement. -/
private def certifyLinearUnaryWord (ctx : FrameCtx) (opening : Frame) (price : Nat)
    (word : U256 → U256) : {result : StepResult ctx // OpcodeCoordinates opening result} :=
  if empty : opening.stack.size = 0 then
    ⟨.halt opening .stackUnderflow, ⟨rfl, rfl⟩⟩
  else
    match popped : opening.stack.pop with
    | .error fault => False.elim (wordPopNotError opening.stack fault empty popped)
    | .ok (input, rest) =>
      match payment : chargeGas opening.gasMeter price with
      | .error fault => ⟨.halt { opening with stack := rest } fault, ⟨rfl, rfl⟩⟩
      | .ok paid =>
        have same := (certifiedPushCharge _ _ _ payment).2
        have baseline := congrArg GasMeter.stateGasBaseline same
        have committed := congrArg GasMeter.stateGasCommittedSpill same
        match pushed : rest.push (word input) with
        | .error fault => False.elim (wordPushNotError opening.stack rest input (word input) fault popped pushed)
        | .ok stack =>
          ⟨.continue { opening with pc := opening.pc + 1, stack, gasMeter := paid }, ⟨baseline, committed⟩⟩

/-- Take each residual stack after checking emptiness. The second pop leaves room for the result. -/
private def certifyLinearBinaryWord (ctx : FrameCtx) (opening : Frame) (price : Nat)
    (word : U256 → U256 → U256) : {result : StepResult ctx // OpcodeCoordinates opening result} :=
  if empty₁ : opening.stack.size = 0 then
    ⟨.halt opening .stackUnderflow, ⟨rfl, rfl⟩⟩
  else
    match popped₁ : opening.stack.pop with
    | .error fault => False.elim (wordPopNotError opening.stack fault empty₁ popped₁)
    | .ok (left, first) =>
      if empty₂ : first.size = 0 then
        ⟨.halt { opening with stack := first } .stackUnderflow, ⟨rfl, rfl⟩⟩
      else
        match popped₂ : first.pop with
        | .error fault => False.elim (wordPopNotError first fault empty₂ popped₂)
        | .ok (right, second) =>
          match payment : chargeGas opening.gasMeter price with
          | .error fault => ⟨.halt { opening with stack := second } fault, ⟨rfl, rfl⟩⟩
          | .ok paid =>
            have same := (certifiedPushCharge _ _ _ payment).2
            have baseline := congrArg GasMeter.stateGasBaseline same
            have committed := congrArg GasMeter.stateGasCommittedSpill same
            match pushed : second.push (word left right) with
            | .error fault => False.elim (wordPushNotError first second right (word left right) fault popped₂ pushed)
            | .ok stack =>
              ⟨.continue { opening with pc := opening.pc + 1, stack, gasMeter := paid }, ⟨baseline, committed⟩⟩

private theorem certifyLinearUnaryWord_eq (ctx : FrameCtx) (opening : Frame) (price : Nat) (word : U256 → U256) :
    certifyLinearUnaryWord ctx opening price word = certifiedWordUnary ctx opening price word := by
  apply Subtype.ext
  rw [certifiedWordUnary_val]
  unfold certifyLinearUnaryWord wordUnaryReference
  split
  · rename_i empty
    rw [wordStackEmpty opening.stack empty]
  · rename_i nonempty
    split
    · rename_i fault popped
      exact False.elim (wordPopNotError opening.stack fault nonempty popped)
    · rename_i input rest popped
      simp only [popped]
      split
      · rename_i fault paid
        rw [paid]
      · rename_i meter paid
        conv => rhs; rw [paid]
        split
        · rename_i fault pushed
          exact False.elim (wordPushNotError opening.stack rest input _ fault popped pushed)
        · rename_i stack pushed
          rw [pushed]

private theorem certifyLinearBinaryWord_eq (ctx : FrameCtx) (opening : Frame) (price : Nat)
    (word : U256 → U256 → U256) :
    certifyLinearBinaryWord ctx opening price word = certifiedBasicArithmetic ctx opening price word := by
  apply Subtype.ext
  rw [certifiedBasicArithmetic_val]
  unfold certifyLinearBinaryWord basicArithmeticReference
  split
  · rename_i empty
    rw [wordStackEmpty opening.stack empty]
  · rename_i nonempty₁
    split
    · rename_i fault popped
      exact False.elim (wordPopNotError opening.stack fault nonempty₁ popped)
    · rename_i left first popped₁
      simp only [popped₁]
      split
      · rename_i empty
        rw [wordStackEmpty first empty]
      · rename_i nonempty₂
        split
        · rename_i fault popped
          exact False.elim (wordPopNotError first fault nonempty₂ popped)
        · rename_i right second popped₂
          simp only [popped₂]
          split
          · rename_i fault paid
            rw [paid]
          · rename_i meter paid
            conv => rhs; rw [paid]
            split
            · rename_i fault pushed
              exact False.elim (wordPushNotError first second right _ fault popped₂ pushed)
            · rename_i stack pushed
              rw [pushed]

private def certifyWordComparison (ctx : FrameCtx) (opening : Frame) :
    BinaryWordOp ⊕ UnaryWordOp → {result : StepResult ctx // OpcodeCoordinates opening result}
  | .inl selected =>
    let (price, word) := binaryWordParameters ctx selected
    certifyLinearBinaryWord ctx opening price word
  | .inr selected =>
    let (price, word) := unaryWordParameters ctx selected
    certifyLinearUnaryWord ctx opening price word

private theorem certifyWordComparison_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (selected : BinaryWordOp ⊕ UnaryWordOp) :
    Subtype.val <$> (pure (certifyWordComparison ctx opening selected) : VmM m _) =
      wordComparisonHandler selected ctx opening := by
  cases selected with
  | inl selected =>
    simp only [certifyWordComparison, certifyLinearBinaryWord_eq]
    cases selected
    case lt =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.lessThan_run_empty ctx opening)
        (STFSpec.Vm.Instructions.lessThan_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.lessThan_run_oog ctx opening)
        (STFSpec.Vm.Instructions.lessThan_run_success ctx opening)
    case gt =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.greaterThan_run_empty ctx opening)
        (STFSpec.Vm.Instructions.greaterThan_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.greaterThan_run_oog ctx opening)
        (STFSpec.Vm.Instructions.greaterThan_run_success ctx opening)
    case slt =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.signedLessThan_run_empty ctx opening)
        (STFSpec.Vm.Instructions.signedLessThan_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.signedLessThan_run_oog ctx opening)
        (STFSpec.Vm.Instructions.signedLessThan_run_success ctx opening)
    case sgt =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.signedGreaterThan_run_empty ctx opening)
        (STFSpec.Vm.Instructions.signedGreaterThan_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.signedGreaterThan_run_oog ctx opening)
        (STFSpec.Vm.Instructions.signedGreaterThan_run_success ctx opening)
    case eq =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.equal_run_empty ctx opening)
        (STFSpec.Vm.Instructions.equal_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.equal_run_oog ctx opening)
        (STFSpec.Vm.Instructions.equal_run_success ctx opening)
    case and =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.bitwiseAnd_run_empty ctx opening)
        (STFSpec.Vm.Instructions.bitwiseAnd_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.bitwiseAnd_run_oog ctx opening)
        (STFSpec.Vm.Instructions.bitwiseAnd_run_success ctx opening)
    case or =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.bitwiseOr_run_empty ctx opening)
        (STFSpec.Vm.Instructions.bitwiseOr_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.bitwiseOr_run_oog ctx opening)
        (STFSpec.Vm.Instructions.bitwiseOr_run_success ctx opening)
    case xor =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.bitwiseXor_run_empty ctx opening)
        (STFSpec.Vm.Instructions.bitwiseXor_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.bitwiseXor_run_oog ctx opening)
        (STFSpec.Vm.Instructions.bitwiseXor_run_success ctx opening)
    case byte =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.getByte_run_empty ctx opening)
        (STFSpec.Vm.Instructions.getByte_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.getByte_run_oog ctx opening)
        (STFSpec.Vm.Instructions.getByte_run_success ctx opening)
    case shl =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.bitwiseShl_run_empty ctx opening)
        (STFSpec.Vm.Instructions.bitwiseShl_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.bitwiseShl_run_oog ctx opening)
        (STFSpec.Vm.Instructions.bitwiseShl_run_success ctx opening)
    case shr =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.bitwiseShr_run_empty ctx opening)
        (STFSpec.Vm.Instructions.bitwiseShr_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.bitwiseShr_run_oog ctx opening)
        (STFSpec.Vm.Instructions.bitwiseShr_run_success ctx opening)
    case sar =>
      exact certifiedWordBinary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.bitwiseSar_run_empty ctx opening)
        (STFSpec.Vm.Instructions.bitwiseSar_run_singleton ctx opening)
        (STFSpec.Vm.Instructions.bitwiseSar_run_oog ctx opening)
        (STFSpec.Vm.Instructions.bitwiseSar_run_success ctx opening)
  | inr selected =>
    simp only [certifyWordComparison, certifyLinearUnaryWord_eq]
    cases selected
    case iszero =>
      exact certifiedWordUnary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.isZero_run_empty ctx opening)
        (STFSpec.Vm.Instructions.isZero_run_oog ctx opening)
        (STFSpec.Vm.Instructions.isZero_run_success ctx opening)
    case not =>
      exact certifiedWordUnary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.bitwiseNot_run_empty ctx opening)
        (STFSpec.Vm.Instructions.bitwiseNot_run_oog ctx opening)
        (STFSpec.Vm.Instructions.bitwiseNot_run_success ctx opening)
    case clz =>
      exact certifiedWordUnary_erases ctx opening _ _ _
        (STFSpec.Vm.Instructions.countLeadingZeros_run_empty ctx opening)
        (STFSpec.Vm.Instructions.countLeadingZeros_run_oog ctx opening)
        (STFSpec.Vm.Instructions.countLeadingZeros_run_success ctx opening)


private def wordComparisonOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match wordComparisonOp op with
    | some selected => some (pure (certifyWordComparison ctx opening selected))
    | none => expSignextendOverrides op ctx opening

private theorem wordComparisonOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (wordComparisonOverrides (m := m) op ctx opening).isSome =
      ((expSignextendOverrides (m := m) op ctx opening).isSome ||
        (decide (0x10 ≤ op.toByte.toNat) && decide (op.toByte.toNat ≤ 0x1e))) := by
  cases op <;> rfl

private theorem wordComparisonOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : wordComparisonOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases selected : wordComparisonOp op with
  | none =>
    exact expSignextendOverrides_erases op ctx opening action
      (by simpa only [wordComparisonOverrides, selected] using found)
  | some chosen =>
    simp only [wordComparisonOverrides, selected, Option.some.injEq] at found
    rw [← found, certifyWordComparison_erases, wordComparisonOp_action op chosen ctx opening selected]

private theorem wordComparisonFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, wordComparisonOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction wordComparisonOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases wordComparisonOverrides fallback wordComparisonOverrides_erases otherwise)
    ctx opening

private theorem wordComparisonFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, wordComparisonOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((fetchCertifiedOpcode (overrideCertifiedInstruction wordComparisonOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (wordComparisonFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm


private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def checkWordComparisonFetch (byte : UInt8) (gas : Nat) (words : List Nat)
    (tag reachedPc remaining : Nat) (wanted : List Nat)
    : Bool := Id.run do
  let base := pushTestContext [0x00, byte]
  let costs := { base.config.costs with
    opcodeLt := 2
    opcodeGt := 3
    opcodeSlt := 4
    opcodeSgt := 5
    opcodeEq := 6
    opcodeIsZero := 7
    opcodeAnd := 8
    opcodeOr := 9
    opcodeXor := 10
    opcodeNot := 11
    opcodeByte := 12
    opcodeShl := 13
    opcodeShr := 14
    opcodeSar := 15
    opcodeClz := 16
    opcodeAddmod := 21 }
  let ctx := { base with config.costs := costs }
  let opening := { jumpTestFrame gas (pushTestStack words) with
    pc := 1
    gasMeter := ⟨gas, 31, 37, -3, 7, 11⟩ }
  let target := { jumpTestFrame remaining (pushTestStack wanted) with
    pc := reachedPc
    gasMeter := ⟨remaining, 31, 37, -3, 7, 11⟩ }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode (overrideCertifiedInstruction wordComparisonOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let expected := some (tag, jumpTestFrameModel target)
    fixedStackTestModel (eraseOpcode selected) == expected &&
      fixedStackTestModel result == expected &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

#guard checkWordComparisonFetch 0x10 2 [2, 3, 71]
  0 2 0 [1, 71]
#guard checkWordComparisonFetch 0x11 3 [2, 3, 71]
  0 2 0 [0, 71]
#guard checkWordComparisonFetch 0x12 4 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 71]
  0 2 0 [1, 71]
#guard checkWordComparisonFetch 0x13 5 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 71]
  0 2 0 [0, 71]
#guard checkWordComparisonFetch 0x14 6 [81, 81, 71]
  0 2 0 [1, 71]
#guard checkWordComparisonFetch 0x15 7 [0, 71]
  0 2 0 [1, 71]
#guard checkWordComparisonFetch 0x16 8 [13, 7, 71]
  0 2 0 [5, 71]
#guard checkWordComparisonFetch 0x17 9 [13, 7, 71]
  0 2 0 [15, 71]
#guard checkWordComparisonFetch 0x18 10 [13, 7, 71]
  0 2 0 [10, 71]
#guard checkWordComparisonFetch 0x19 11 [7, 71]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639928, 71]
#guard checkWordComparisonFetch 0x1a 12 [1, 425810142611590623429574697679043362314423619147024168907307094511521366016, 71]
  0 2 0 [241, 71]
#guard checkWordComparisonFetch 0x1b 13 [8, 3, 71]
  0 2 0 [768, 71]
#guard checkWordComparisonFetch 0x1c 14 [9, 26214, 71]
  0 2 0 [51, 71]
#guard checkWordComparisonFetch 0x1d 15 [1, 115792089237316195423570985008687907853269984665640564039457584007913129639933, 71]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639934, 71]
#guard checkWordComparisonFetch 0x1e 16 [1, 71]
  0 2 0 [255, 71]
#guard checkWordComparisonFetch 0x1a 12 [32, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 71]
  0 2 0 [0, 71]
#guard checkWordComparisonFetch 0x1b 13 [256, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 71]
  0 2 0 [0, 71]
#guard checkWordComparisonFetch 0x1c 14 [256, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 71]
  0 2 0 [0, 71]
#guard checkWordComparisonFetch 0x1d 15 [256, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 71]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 71]
#guard checkWordComparisonFetch 0x1d 15 [256, 1, 71]
  0 2 0 [0, 71]
#guard checkWordComparisonFetch 0x1e 16 [0, 71]
  0 2 0 [256, 71]
#guard checkWordComparisonFetch 0x13 5 [57896044618658097711785492504343953926634992332820282019728792003956564819968, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 71]
  0 2 0 [0, 71]
#guard checkWordComparisonFetch 0x17 9 [0, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 71]
  0 2 0 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 71]
#guard checkWordComparisonFetch 0x15 0 []
  2 1 0 []
#guard checkWordComparisonFetch 0x13 0 [115792089237316195423570985008687907853269984665640564039457584007913129639935]
  2 1 0 []
#guard checkWordComparisonFetch 0x10 0 []
  2 1 0 []
#guard checkWordComparisonFetch 0x1e 15 [1, 31]
  1 1 15 [31]
#guard checkWordComparisonFetch 0x1c 13 [1, 2, 43]
  1 1 13 [43]
#guard checkWordComparisonFetch 0x08 22 [4, 5, 7, 9]
  0 2 1 [2, 9]

#guard checkWordComparisonFetch 0x19 11 (0 :: List.replicate 1023 41)
  0 2 0 (115792089237316195423570985008687907853269984665640564039457584007913129639935 :: List.replicate 1023 41)

end CertifiedWordComparisons

section CertifiedStackTail

open STFSpec.Vm.Instructions (Ops Handler opImplementation pop dupn swapn exchange
  pop_run_empty pop_run_oog pop_run_success
  dupn_run_oog dupn_run_invalid dupn_run_underflow dupn_run_overflow dupn_run_success
  swapn_run_oog swapn_run_invalid swapn_run_underflow swapn_run_success
  exchange_run_oog exchange_run_invalid exchange_run_underflow exchange_run_success)

/-- Check the entry stack before taking the top word. Charge only after the pop. -/
private def certifyPop (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  if empty : opening.stack.size = 0 then
    ⟨.halt opening .stackUnderflow, ⟨rfl, rfl⟩⟩
  else
    match popped : opening.stack.pop with
    | .error fault => False.elim (wordPopNotError opening.stack fault empty popped)
    | .ok (_, stack) =>
      match charged : chargeGas opening.gasMeter ctx.config.costs.opcodePop with
      | .error fault => ⟨.halt { opening with stack } fault, ⟨rfl, rfl⟩⟩
      | .ok paid =>
        have same := (certifiedPushCharge _ _ _ charged).2
        have baseline := congrArg GasMeter.stateGasBaseline same
        have committed := congrArg GasMeter.stateGasCommittedSpill same
        ⟨.continue { opening with pc := opening.pc + 1, stack, gasMeter := paid }, ⟨baseline, committed⟩⟩

private theorem certifyPop_val (ctx : FrameCtx) (opening : Frame) :
    (certifyPop ctx opening).val =
      match opening.stack.pop with
      | .error fault => .halt opening fault
      | .ok (_, stack) =>
        match chargeGas opening.gasMeter ctx.config.costs.opcodePop with
        | .error fault => .halt { opening with stack } fault
        | .ok meter => .continue { opening with pc := opening.pc + 1, stack, gasMeter := meter } := by
  unfold certifyPop
  split
  · rename_i empty
    rw [wordStackEmpty opening.stack empty]
  · rename_i nonempty
    split
    · rename_i fault popped
      exact False.elim (wordPopNotError opening.stack fault nonempty popped)
    · rename_i word stack popped
      simp only [popped]
      split
      · rename_i fault charged
        rw [charged]
      · rename_i meter charged
        conv => rhs; rw [charged]

private theorem certifyPop_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> (pure (certifyPop ctx opening) : VmM m _) = pop ctx opening := by
  rw [map_pure]
  funext world
  change pure (.ok ((certifyPop ctx opening).val, world)) = ((pop ctx opening).run world).run
  rw [certifyPop_val]
  cases shape : opening.stack.toList with
  | nil =>
    rw [pop_run_empty ctx opening world shape]
    rw [(Stack.pop_eq_error_iff opening.stack .stackUnderflow).2 ⟨shape, rfl⟩]
  | cons word tail =>
    by_cases enough : ctx.config.costs.opcodePop ≤ opening.gasMeter.gasLeft
    · obtain ⟨stack, popped, _, result⟩ := pop_run_success ctx opening world word tail shape enough
      rw [result]
      simp only [popped, chargeGas_of_le _ _ enough]
    · have short := Nat.lt_of_not_ge enough
      obtain ⟨stack, popped, _, result⟩ := pop_run_oog ctx opening world word tail shape short
      rw [result]
      simp only [popped, (chargeGas_eq_error_iff _ _ _).mpr ⟨short, rfl⟩]

private inductive ImmediateStackOp where
  | dupn | swapn | exchange

private def immediateStackOp : Ops → Option ImmediateStackOp
  | .dupn => some .dupn
  | .swapn => some .swapn
  | .exchange => some .exchange
  | _ => none

private def immediateStackPrice (ctx : FrameCtx) : ImmediateStackOp → Nat
  | .dupn => ctx.config.costs.opcodeDupn
  | .swapn => ctx.config.costs.opcodeSwapn
  | .exchange => ctx.config.costs.opcodeExchange

private def immediateStackHandler {m : Type → Type} [Monad m] : ImmediateStackOp → Handler m
  | .dupn => dupn
  | .swapn => swapn
  | .exchange => exchange

private theorem immediatePeekNotNone (stack : Stack) (index : Nat) (fits : index < stack.size)
    (missing : stack.peek? index = none) : False := by
  rw [Stack.peek?_eq_getElem?, List.getElem?_eq_none_iff, ← Stack.size_eq_length_toList] at missing
  omega

private theorem immediateSwapNotNone (stack : Stack) (i j : Nat) (fits : max i j < stack.size)
    (missing : stack.swap? i j = none) : False := by
  rw [Stack.swap?_eq_none_iff] at missing
  rw [Nat.max_lt] at fits
  omega

private def certifyImmediateDup (ctx : FrameCtx) (opening paid : Frame)
    (kept : SettlementCoordinates opening paid) (index : Nat) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  if fits : index < paid.stack.size then
    if full : paid.stack.size = 1024 then
      ⟨.halt paid .stackOverflow, kept⟩
    else
      match read : paid.stack.peek? index with
      | none => False.elim (immediatePeekNotNone paid.stack index fits read)
      | some word =>
        match pushed : paid.stack.push word with
        | .error fault => False.elim (full ((Stack.push_eq_error_iff paid.stack word fault).mp pushed).1)
        | .ok stack => ⟨.continue { paid with pc := paid.pc + 2, stack }, ⟨kept.baseline, kept.committed⟩⟩
  else
    ⟨.halt paid .stackUnderflow, kept⟩

private def certifyImmediateSwap (ctx : FrameCtx) (opening paid : Frame)
    (kept : SettlementCoordinates opening paid) (i j : Nat) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  if fits : max i j < paid.stack.size then
    match swapped : paid.stack.swap? i j with
    | none => False.elim (immediateSwapNotNone paid.stack i j fits swapped)
    | some stack => ⟨.continue { paid with pc := paid.pc + 2, stack }, ⟨kept.baseline, kept.committed⟩⟩
  else
    ⟨.halt paid .stackUnderflow, kept⟩

/-- An optional byte lookup followed by zero padding implements the exact Q91 Nat window of width one. -/
private def certifyPaidImmediate (ctx : FrameCtx) (opening paid : Frame)
    (kept : SettlementCoordinates opening paid) :
    ImmediateStackOp → {result : StepResult ctx // OpcodeCoordinates opening result}
  | .dupn =>
    match decodeSingle ((ctx.code[paid.pc + 1]?).getD 0) with
    | .error fault => ⟨.halt paid fault, kept⟩
    | .ok depth => certifyImmediateDup ctx opening paid kept (depth - 1)
  | .swapn =>
    match decodeSingle ((ctx.code[paid.pc + 1]?).getD 0) with
    | .error fault => ⟨.halt paid fault, kept⟩
    | .ok depth => certifyImmediateSwap ctx opening paid kept 0 depth
  | .exchange =>
    match decodePair ((ctx.code[paid.pc + 1]?).getD 0) with
    | .error fault => ⟨.halt paid fault, kept⟩
    | .ok (i, j) => certifyImmediateSwap ctx opening paid kept i j

private def certifyImmediateStack (ctx : FrameCtx) (opening : Frame) (selected : ImmediateStackOp) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match charged : chargeGas opening.gasMeter (immediateStackPrice ctx selected) with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok meter =>
    have same := (certifiedPushCharge _ _ _ charged).2
    have baseline := congrArg GasMeter.stateGasBaseline same
    have committed := congrArg GasMeter.stateGasCommittedSpill same
    certifyPaidImmediate ctx opening { opening with gasMeter := meter }
      ⟨baseline, committed⟩ selected

private theorem certifyImmediateStack_paid (ctx : FrameCtx) (opening : Frame) (selected : ImmediateStackOp)
    (enough : immediateStackPrice ctx selected ≤ opening.gasMeter.gasLeft) :
    (certifyImmediateStack ctx opening selected).val =
      (certifyPaidImmediate ctx opening { opening with gasMeter := { opening.gasMeter with
        gasLeft := opening.gasMeter.gasLeft - immediateStackPrice ctx selected } } ⟨rfl, rfl⟩ selected).val := by
  unfold certifyImmediateStack
  split
  · rename_i fault charged
    have short := ((chargeGas_eq_error_iff _ _ _).mp charged).1
    omega
  · rename_i meter charged
    have same := (certifiedPushCharge _ _ _ charged).2
    subst meter
    rfl

private theorem decodeSingleImmediateFault (byte : UInt8) (fault : ExceptionalHalt)
    (bad : decodeSingle byte = .error fault) : fault = .invalidParameter := by
  rw [decodeSingle_eq] at bad
  split at bad
  · cases bad
    rfl
  · contradiction

private theorem decodePairImmediateFault (byte : UInt8) (fault : ExceptionalHalt)
    (bad : decodePair byte = .error fault) : fault = .invalidParameter := by
  rw [decodePair_eq] at bad
  split at bad
  · cases bad
    rfl
  · contradiction

private theorem certifyImmediateStack_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (selected : ImmediateStackOp) :
    Subtype.val <$> (pure (certifyImmediateStack ctx opening selected) : VmM m _) =
      immediateStackHandler selected ctx opening := by
  rw [map_pure]
  funext world
  change pure (.ok ((certifyImmediateStack ctx opening selected).val, world)) =
    (((immediateStackHandler selected ctx opening).run world).run)
  by_cases enough : immediateStackPrice ctx selected ≤ opening.gasMeter.gasLeft
  · rw [certifyImmediateStack_paid ctx opening selected enough]
    cases selected with
    | dupn =>
      simp only [immediateStackPrice, immediateStackHandler] at enough ⊢
      cases decoded : decodeSingle ((ctx.code[opening.pc + 1]?).getD 0) with
      | error fault =>
        have same := decodeSingleImmediateFault _ _ decoded
        subst fault
        rw [dupn_run_invalid ctx opening world enough decoded]
        simp only [certifyPaidImmediate, decoded]
      | ok depth =>
        have positive := (decodeSingle_bounds _ _ decoded).1
        by_cases short : opening.stack.size < depth
        · have missing : ¬ depth - 1 < opening.stack.size := by omega
          rw [dupn_run_underflow ctx opening world depth enough decoded short]
          simp only [certifyPaidImmediate, decoded, certifyImmediateDup, dite_eq_right missing]
        · have fits : depth - 1 < opening.stack.size := by omega
          by_cases full : opening.stack.size = 1024
          · rw [dupn_run_overflow ctx opening world depth enough decoded full]
            simp only [certifyPaidImmediate, decoded, certifyImmediateDup, dite_eq_left fits, dite_eq_left full]
          · have bytesBound := opening.stack.size_le
            have space : opening.stack.size < 1024 := by omega
            obtain ⟨word, stack, peeked, pushed, _, reached⟩ :=
              dupn_run_success ctx opening world depth enough decoded (Nat.le_of_not_gt short) space
            rw [reached]
            simp only [certifyPaidImmediate, decoded, certifyImmediateDup, dite_eq_left fits, dite_eq_right full]
            split
            · rename_i missing
              rw [peeked] at missing
              contradiction
            · rename_i actual read
              have same := Option.some.inj (read.symm.trans peeked)
              subst actual
              split
              · rename_i fault failed
                rw [pushed] at failed
                contradiction
              · rename_i actual updated
                have same := Except.ok.inj (updated.symm.trans pushed)
                subst actual
                rfl
    | swapn =>
      simp only [immediateStackPrice, immediateStackHandler] at enough ⊢
      cases decoded : decodeSingle ((ctx.code[opening.pc + 1]?).getD 0) with
      | error fault =>
        have same := decodeSingleImmediateFault _ _ decoded
        subst fault
        rw [swapn_run_invalid ctx opening world enough decoded]
        simp only [certifyPaidImmediate, decoded]
      | ok depth =>
        by_cases fits : depth < opening.stack.size
        · obtain ⟨stack, _, _, swapped, _, _, _, reached⟩ :=
            swapn_run_success ctx opening world depth enough decoded fits
          rw [reached]
          simp only [certifyPaidImmediate, decoded, certifyImmediateSwap, Nat.zero_max, dite_eq_left fits]
          split
          · rename_i failed
            rw [swapped] at failed
            contradiction
          · rename_i actual updated
            have same := Option.some.inj (updated.symm.trans swapped)
            subst actual
            rfl
        · rw [swapn_run_underflow ctx opening world depth enough decoded (Nat.le_of_not_gt fits)]
          simp only [certifyPaidImmediate, decoded, certifyImmediateSwap, Nat.zero_max, dite_eq_right fits]
    | exchange =>
      simp only [immediateStackPrice, immediateStackHandler] at enough ⊢
      cases decoded : decodePair ((ctx.code[opening.pc + 1]?).getD 0) with
      | error fault =>
        have same := decodePairImmediateFault _ _ decoded
        subst fault
        rw [exchange_run_invalid ctx opening world enough decoded]
        simp only [certifyPaidImmediate, decoded]
      | ok pair =>
        obtain ⟨i, j⟩ := pair
        have ordered := (decodePair_bounds _ _ _ decoded).2.2.1
        have rightmost : max i j = j := Nat.max_eq_right (Nat.le_of_lt ordered)
        by_cases fits : j < opening.stack.size
        · obtain ⟨stack, _, _, swapped, _, _, _, reached⟩ :=
            exchange_run_success ctx opening world i j enough decoded fits
          rw [reached]
          simp only [certifyPaidImmediate, decoded, certifyImmediateSwap, rightmost, dite_eq_left fits]
          split
          · rename_i failed
            rw [swapped] at failed
            contradiction
          · rename_i actual updated
            have same := Option.some.inj (updated.symm.trans swapped)
            subst actual
            rfl
        · rw [exchange_run_underflow ctx opening world i j enough decoded (Nat.le_of_not_gt fits)]
          simp only [certifyPaidImmediate, decoded, certifyImmediateSwap, rightmost, dite_eq_right fits]
  · have short := Nat.lt_of_not_ge enough
    have denied : (certifyImmediateStack ctx opening selected).val = .halt opening .outOfGas := by
      unfold certifyImmediateStack
      split
      · rename_i fault charged
        have same := ((chargeGas_eq_error_iff _ _ _).mp charged).2
        subst fault
        rfl
      · rename_i meter charged
        have affordable := (certifiedPushCharge _ _ _ charged).1
        omega
    rw [denied]
    cases selected with
    | dupn => exact (dupn_run_oog ctx opening world short).symm
    | swapn => exact (swapn_run_oog ctx opening world short).symm
    | exchange => exact (exchange_run_oog ctx opening world short).symm

private def stackTailOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .pop, ctx, opening => some (pure (certifyPop ctx opening))
  | op, ctx, opening =>
    match immediateStackOp op with
    | some selected => some (pure (certifyImmediateStack ctx opening selected))
    | none => wordComparisonOverrides op ctx opening

private theorem stackTailOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (stackTailOverrides (m := m) op ctx opening).isSome =
      ((wordComparisonOverrides (m := m) op ctx opening).isSome ||
        (decide (op.toByte = 0x50) ||
          (decide (0xe6 ≤ op.toByte.toNat) && decide (op.toByte.toNat ≤ 0xe8)))) := by
  cases op <;> rfl

private theorem stackTailOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : stackTailOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;>
    first
    | exact wordComparisonOverrides_erases _ ctx opening action found
    | simp only [stackTailOverrides, Option.some.injEq] at found
      rw [← found, certifyPop_erases]
      rfl
    | simp only [stackTailOverrides, immediateStackOp, Option.some.injEq] at found
      rw [← found, certifyImmediateStack_erases]
      rfl

private theorem stackTailFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, stackTailOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction stackTailOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases stackTailOverrides fallback stackTailOverrides_erases otherwise)
    ctx opening

private theorem stackTailFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, stackTailOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((fetchCertifiedOpcode (overrideCertifiedInstruction stackTailOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (stackTailFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def stackTailTestModel {ctx : FrameCtx} (result : StepResult ctx) :=
  match result with
  | .halt frame .invalidParameter => some (4, jumpTestFrameModel frame)
  | other => fixedStackTestModel other

private def checkStackTail (wire : List UInt8) (pc gas : Nat) (words : List Nat)
    (tag reachedPc remaining : Nat) (wanted : List Nat)
    (popPrice : Nat := 2) (dupnPrice : Nat := 3) (swapnPrice : Nat := 3) (exchangePrice : Nat := 3) : Bool := Id.run do
  let base := pushTestContext wire
  let costs := { base.config.costs with
    opcodePop := popPrice, opcodeDupn := dupnPrice, opcodeSwapn := swapnPrice,
    opcodeExchange := exchangePrice, opcodeNot := 3 }
  let ctx := { base with config.costs := costs }
  let opening := { jumpTestFrame gas (pushTestStack words) with
    pc, gasMeter := ⟨gas, 31, 37, -3, 7, 11⟩ }
  let target := { jumpTestFrame remaining (pushTestStack wanted) with
    pc := reachedPc, gasMeter := ⟨remaining, 31, 37, -3, 7, 11⟩ }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode (overrideCertifiedInstruction stackTailOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let expected := some (tag, jumpTestFrameModel target)
    stackTailTestModel (eraseOpcode selected) == expected &&
      stackTailTestModel result == expected &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

#guard checkStackTail [0, 91, 127, 80] 3 0 []
  2 3 0 []
#guard checkStackTail [0, 91, 127, 80] 3 1 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 8, 9]
  1 3 1 [8, 9]
#guard checkStackTail [0, 91, 127, 80] 3 2 [115792089237316195423570985008687907853269984665640564039457584007913129639935, 9]
  0 4 0 [9]
#guard checkStackTail [0, 91, 127, 80] 3 4 (List.range 1024)
  0 4 2 ((List.range 1024).drop 1)
#guard checkStackTail [0, 91, 127, 80] 3 2 [115792089237316195423570985008687907853269984665640564039457584007913129639935]
  0 4 0 []
#guard checkStackTail [0, 91, 127, 230, 90, 255] 3 3 (List.range 235)
  0 5 0 (234 :: List.range 235)
#guard checkStackTail [0, 91, 127, 230, 90, 255] 3 3 (List.range 234)
  2 3 0 (List.range 234)
#guard checkStackTail [0, 91, 127, 230, 91, 255] 3 3 []
  4 3 0 []
#guard checkStackTail [0, 91, 127, 230, 127, 255] 3 3 []
  4 3 0 []
#guard checkStackTail [0, 91, 127, 230, 128, 255] 3 3 (List.range 17)
  0 5 0 (16 :: List.range 17)
#guard checkStackTail [0, 91, 127, 230, 128, 255] 3 3 (List.range 16)
  2 3 0 (List.range 16)
#guard checkStackTail [0, 91, 127, 230, 255, 255] 3 3 (List.range 144)
  0 5 0 (143 :: List.range 144)
#guard checkStackTail [0, 91, 127, 230] 3 3 (List.range 145)
  0 5 0 (144 :: List.range 145)
#guard checkStackTail [0, 91, 127, 230] 3 3 (List.range 144)
  2 3 0 (List.range 144)
#guard checkStackTail [0, 91, 127, 230] 3 2 []
  1 3 2 []
#guard checkStackTail [0, 91, 127, 230, 127, 255] 3 2 []
  1 3 2 []
#guard checkStackTail [0, 91, 127, 230, 127, 255] 3 3 (List.range 1024)
  4 3 0 (List.range 1024)
#guard checkStackTail [0, 91, 127, 230, 128, 255] 3 3 (List.range 1024)
  3 3 0 (List.range 1024)
#guard checkStackTail [0, 91, 127, 230, 128, 255] 3 4 (List.range 1023)
  0 5 1 (16 :: List.range 1023)
#guard checkStackTail [0, 91, 127, 231, 90, 255] 3 3 (List.range 236)
  0 5 0 (((List.range 236).set 0 235).set 235 0)
#guard checkStackTail [0, 91, 127, 231, 90, 255] 3 3 (List.range 235)
  2 3 0 (List.range 235)
#guard checkStackTail [0, 91, 127, 231, 91, 255] 3 3 []
  4 3 0 []
#guard checkStackTail [0, 91, 127, 231, 127, 255] 3 3 []
  4 3 0 []
#guard checkStackTail [0, 91, 127, 231, 128, 255] 3 3 (List.range 18)
  0 5 0 (((List.range 18).set 0 17).set 17 0)
#guard checkStackTail [0, 91, 127, 231, 128, 255] 3 3 (List.range 17)
  2 3 0 (List.range 17)
#guard checkStackTail [0, 91, 127, 231, 255, 255] 3 3 (List.range 145)
  0 5 0 (((List.range 145).set 0 144).set 144 0)
#guard checkStackTail [0, 91, 127, 231] 3 3 (List.range 146)
  0 5 0 (((List.range 146).set 0 145).set 145 0)
#guard checkStackTail [0, 91, 127, 231] 3 3 (List.range 145)
  2 3 0 (List.range 145)
#guard checkStackTail [0, 91, 127, 231] 3 2 []
  1 3 2 []
#guard checkStackTail [0, 91, 127, 231, 127, 255] 3 2 []
  1 3 2 []
#guard checkStackTail [0, 91, 127, 231, 127, 255] 3 3 (List.range 1024)
  4 3 0 (List.range 1024)
#guard checkStackTail [0, 91, 127, 231, 128, 255] 3 3 (List.range 1024)
  0 5 0 (((List.range 1024).set 0 17).set 17 0)
#guard checkStackTail [0, 91, 127, 231, 128, 255] 3 4 (List.range 1023)
  0 5 1 (((List.range 1023).set 0 17).set 17 0)
#guard checkStackTail [0, 91, 127, 232, 81, 255] 3 3 (List.range 16)
  0 5 0 (((List.range 16).set 14 15).set 15 14)
#guard checkStackTail [0, 91, 127, 232, 81, 255] 3 3 (List.range 15)
  2 3 0 (List.range 15)
#guard checkStackTail [0, 91, 127, 232, 82, 255] 3 3 []
  4 3 0 []
#guard checkStackTail [0, 91, 127, 232, 127, 255] 3 3 []
  4 3 0 []
#guard checkStackTail [0, 91, 127, 232, 128, 255] 3 3 (List.range 17)
  0 5 0 (((List.range 17).set 1 16).set 16 1)
#guard checkStackTail [0, 91, 127, 232, 128, 255] 3 3 (List.range 16)
  2 3 0 (List.range 16)
#guard checkStackTail [0, 91, 127, 232, 255, 255] 3 3 (List.range 23)
  0 5 0 (((List.range 23).set 1 22).set 22 1)
#guard checkStackTail [0, 91, 127, 232] 3 3 (List.range 17)
  0 5 0 (((List.range 17).set 9 16).set 16 9)
#guard checkStackTail [0, 91, 127, 232] 3 3 (List.range 16)
  2 3 0 (List.range 16)
#guard checkStackTail [0, 91, 127, 232] 3 2 []
  1 3 2 []
#guard checkStackTail [0, 91, 127, 232, 127, 255] 3 2 []
  1 3 2 []
#guard checkStackTail [0, 91, 127, 232, 127, 255] 3 3 (List.range 1024)
  4 3 0 (List.range 1024)
#guard checkStackTail [0, 91, 127, 232, 128, 255] 3 3 (List.range 1024)
  0 5 0 (((List.range 1024).set 1 16).set 16 1)
#guard checkStackTail [0, 91, 127, 232, 128, 255] 3 4 (List.range 1023)
  0 5 1 (((List.range 1023).set 1 16).set 16 1)

#guard checkStackTail [0x00, 0x50] 1 0 [9, 8] 0 2 0 [8] (popPrice := 0)
#guard checkStackTail [0x00, 0xe6, 0x5b] 1 6 [] 1 1 6 [] (dupnPrice := 7)
#guard checkStackTail [0x00, 0xe7, 0x80] 1 9 (List.range 18) 0 3 0
  (((List.range 18).set 0 17).set 17 0) (swapnPrice := 9)
#guard checkStackTail [0x00, 0xe8, 0x52] 1 5 [] 4 1 0 [] (exchangePrice := 5)
#guard checkStackTail [0x00, 0x19] 1 3 [0, 8] 0 2 0 [(2^256)-1, 8]

private def checkLargeStackImmediate (op : ImmediateStackOp) (words wanted : List Nat) : Bool := Id.run do
  let base := pushTestContext [0x7f]
  let costs := { base.config.costs with opcodeDupn := 3, opcodeSwapn := 3, opcodeExchange := 3 }
  let ctx := { base with config.costs := costs }
  let opening := { jumpTestFrame 3 (pushTestStack words) with
    pc := (2^256)-1, gasMeter := ⟨3, 31, 37, -3, 7, 11⟩ }
  let target := { jumpTestFrame 0 (pushTestStack wanted) with
    pc := 2^256+1, gasMeter := ⟨0, 31, 37, -3, 7, 11⟩ }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let chosen := (certifyImmediateStack ctx opening op).val
  let (raw, reachedCache) := (((immediateStackHandler op ctx opening).run world).run).run cache
  match raw with
  | .ok (result, after) =>
    let expected := some (0, jumpTestFrameModel target)
    stackTailTestModel chosen == expected &&
      stackTailTestModel result == expected &&
      jumpTestWorldModel after == jumpTestWorldModel world && reachedCache == cache
  | .error _ => false

#guard checkLargeStackImmediate .dupn (List.range 145) (144 :: List.range 145)
#guard checkLargeStackImmediate .swapn (List.range 146) (((List.range 146).set 0 145).set 145 0)
#guard checkLargeStackImmediate .exchange (List.range 17) (((List.range 17).set 9 16).set 16 9)

private def checkStackTailDelegation : Bool := Id.run do
  let ctx := jumpTestContext 0x3b
  let opening := { jumpTestFrame 19 Stack.empty with gasMeter := ⟨19, 31, 37, -3, 7, 11⟩ }
  let initial := testInitial 20
  let run (fault : Bool) :=
    fetchCertifiedOpcode (overrideCertifiedInstruction stackTailOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    jumpTestStepModel (eraseOpcode selected) == some (4, jumpTestFrameModel opening, [0x3b]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial &&
      successCache == reached && failureCache == reached
  | _, _ => false

#guard checkStackTailDelegation

end CertifiedStackTail

section CertifiedContextWords

open STFSpec.Vm.Instructions (Ops Handler opImplementation address origin caller callvalue coinbase timestamp
  prevRandao chainId slotNumber
  address_run_oog address_run_overflow address_run_success
  origin_run_oog origin_run_overflow origin_run_success
  caller_run_oog caller_run_overflow caller_run_success
  callvalue_run_oog callvalue_run_overflow callvalue_run_success
  coinbase_run_oog coinbase_run_overflow coinbase_run_success
  timestamp_run_oog timestamp_run_overflow timestamp_run_success
  prevRandao_run_oog prevRandao_run_overflow prevRandao_run_success
  chainId_run_oog chainId_run_overflow chainId_run_success
  slotNumber_run_oog slotNumber_run_overflow slotNumber_run_success)

private inductive ContextWordOp where
  | address | origin | caller | callvalue | coinbase | timestamp | prevRandao | chainId | slotNumber

private def contextWordOp : Ops → Option ContextWordOp
  | .address => some .address
  | .origin => some .origin
  | .caller => some .caller
  | .callvalue => some .callvalue
  | .coinbase => some .coinbase
  | .timestamp => some .timestamp
  | .prevrandao => some .prevRandao
  | .chainid => some .chainId
  | .slotnum => some .slotNumber
  | _ => none

private def contextWordPrice (ctx : FrameCtx) : ContextWordOp → Nat
  | .address => ctx.config.costs.opcodeAddress
  | .origin => ctx.config.costs.opcodeOrigin
  | .caller => ctx.config.costs.opcodeCaller
  | .callvalue => ctx.config.costs.opcodeCallValue
  | .coinbase => ctx.config.costs.opcodeCoinbase
  | .timestamp => ctx.config.costs.opcodeTimestamp
  | .prevRandao => ctx.config.costs.opcodePrevRandao
  | .chainId => ctx.config.costs.opcodeChainId
  | .slotNumber => ctx.config.costs.opcodeSlotNum

private def contextWordValue (ctx : FrameCtx) : ContextWordOp → U256
  | .address => ctx.currentTarget.toU256
  | .origin => ctx.txEnv.origin.toU256
  | .caller => ctx.caller.toU256
  | .callvalue => ctx.value
  | .coinbase => ctx.blockEnv.coinbase.toU256
  | .timestamp => ctx.blockEnv.time
  | .prevRandao => U256.ofBeBytes32 ctx.blockEnv.prevRandao
  | .chainId => U256.ofNat ctx.blockEnv.chainId.toNat
  | .slotNumber => U256.ofNat ctx.blockEnv.slotNumber.toNat

private def contextWordHandler {m : Type → Type} [Monad m] : ContextWordOp → Handler m
  | .address => address
  | .origin => origin
  | .caller => caller
  | .callvalue => callvalue
  | .coinbase => coinbase
  | .timestamp => timestamp
  | .prevRandao => prevRandao
  | .chainId => chainId
  | .slotNumber => slotNumber

/-- Charge the selected execution price, then check capacity and push one context word. -/
private def certifyContextWord (ctx : FrameCtx) (opening : Frame) (selected : ContextWordOp) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match charged : chargeGas opening.gasMeter (contextWordPrice ctx selected) with
  | .error fault => ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok meter =>
    have same := (certifiedPushCharge _ _ _ charged).2
    have baseline := congrArg GasMeter.stateGasBaseline same
    have committed := congrArg GasMeter.stateGasCommittedSpill same
    let paid := { opening with gasMeter := meter }
    if full : opening.stack.size = 1024 then
      ⟨.halt paid .stackOverflow, ⟨baseline, committed⟩⟩
    else
      let word := contextWordValue ctx selected
      match pushed : opening.stack.push word with
      | .error fault => False.elim (full ((Stack.push_eq_error_iff opening.stack word fault).mp pushed).1)
      | .ok stack => ⟨.continue { paid with pc := opening.pc + 1, stack }, ⟨baseline, committed⟩⟩

private theorem certifyContextWord_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) (selected : ContextWordOp) :
    Subtype.val <$> (pure (certifyContextWord ctx opening selected) : VmM m _) =
      contextWordHandler selected ctx opening := by
  rw [map_pure]
  funext world
  change pure (.ok ((certifyContextWord ctx opening selected).val, world)) =
    ((contextWordHandler selected ctx opening).run world).run
  unfold certifyContextWord
  split
  · rename_i fault charged
    obtain ⟨short, rfl⟩ := (chargeGas_eq_error_iff _ _ _).mp charged
    cases selected with
    | address => exact (address_run_oog ctx opening world short).symm
    | origin => exact (origin_run_oog ctx opening world short).symm
    | caller => exact (caller_run_oog ctx opening world short).symm
    | callvalue => exact (callvalue_run_oog ctx opening world short).symm
    | coinbase => exact (coinbase_run_oog ctx opening world short).symm
    | timestamp => exact (timestamp_run_oog ctx opening world short).symm
    | prevRandao => exact (prevRandao_run_oog ctx opening world short).symm
    | chainId => exact (chainId_run_oog ctx opening world short).symm
    | slotNumber => exact (slotNumber_run_oog ctx opening world short).symm
  · rename_i meter charged
    obtain ⟨enough, same⟩ := certifiedPushCharge _ _ _ charged
    subst meter
    by_cases full : opening.stack.size = 1024
    · simp only [dite_eq_left full]
      cases selected with
      | address => exact (address_run_overflow ctx opening world enough full).symm
      | origin => exact (origin_run_overflow ctx opening world enough full).symm
      | caller => exact (caller_run_overflow ctx opening world enough full).symm
      | callvalue => exact (callvalue_run_overflow ctx opening world enough full).symm
      | coinbase => exact (coinbase_run_overflow ctx opening world enough full).symm
      | timestamp => exact (timestamp_run_overflow ctx opening world enough full).symm
      | prevRandao => exact (prevRandao_run_overflow ctx opening world enough full).symm
      | chainId => exact (chainId_run_overflow ctx opening world enough full).symm
      | slotNumber => exact (slotNumber_run_overflow ctx opening world enough full).symm
    · have bounded := Stack.size_le opening.stack
      have space : opening.stack.size < 1024 := by omega
      let paid := { opening.gasMeter with gasLeft := opening.gasMeter.gasLeft - contextWordPrice ctx selected }
      have success : ∃ stack : Stack,
          opening.stack.push (contextWordValue ctx selected) = .ok stack ∧
          stack.toList = contextWordValue ctx selected :: opening.stack.toList ∧
          ((contextWordHandler selected ctx opening).run world).run =
            pure (.ok (StepResult.continue { opening with stack, pc := opening.pc + 1, gasMeter := paid },
              world)) := by
        cases selected with
        | address => exact address_run_success ctx opening world enough space
        | origin => exact origin_run_success ctx opening world enough space
        | caller => exact caller_run_success ctx opening world enough space
        | callvalue => exact callvalue_run_success ctx opening world enough space
        | coinbase => exact coinbase_run_success ctx opening world enough space
        | timestamp => exact timestamp_run_success ctx opening world enough space
        | prevRandao => exact prevRandao_run_success ctx opening world enough space
        | chainId => exact chainId_run_success ctx opening world enough space
        | slotNumber => exact slotNumber_run_success ctx opening world enough space
      obtain ⟨_, pushed, _, reached⟩ := success
      rw [reached]
      simp only [dite_eq_right full]
      split
      · rename_i fault rejected
        rw [pushed] at rejected
        contradiction
      · rename_i stack written
        have same := Except.ok.inj (written.symm.trans pushed)
        subst stack
        rfl

private theorem contextWordOp_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (selected : ContextWordOp) (ctx : FrameCtx) (opening : Frame)
    (found : contextWordOp op = some selected) :
    opImplementation (m := m) op ctx opening = contextWordHandler selected ctx opening := by
  cases op <;> simp only [contextWordOp] at found <;> cases found <;> rfl

/-- Add the nine context word handlers to the existing owner-local overrides. -/
private def contextWordOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match contextWordOp op with
    | some selected => some (pure (certifyContextWord ctx opening selected))
    | none => stackTailOverrides op ctx opening

private theorem contextWordOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (contextWordOverrides (m := m) op ctx opening).isSome =
      ((stackTailOverrides (m := m) op ctx opening).isSome ||
        [0x30, 0x32, 0x33, 0x34, 0x41, 0x42, 0x44, 0x46, 0x4b].contains op.toByte) := by
  cases op <;> rfl

private theorem contextWordOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : contextWordOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases selected : contextWordOp op with
  | none =>
    exact stackTailOverrides_erases op ctx opening action
      (by simpa only [contextWordOverrides, selected] using found)
  | some chosen =>
    simp only [contextWordOverrides, selected, Option.some.injEq] at found
    rw [← found, certifyContextWord_erases, contextWordOp_action op chosen ctx opening selected]

private theorem contextWordFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, contextWordOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction contextWordOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases contextWordOverrides fallback contextWordOverrides_erases otherwise)
    ctx opening

private theorem contextWordFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, contextWordOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction contextWordOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (contextWordFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm


private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def contextWordTestContext (byte : UInt8) (blank custom : Bool) : FrameCtx :=
  let base := pushTestContext [0x00, 0x5b, 0x7f, byte]
  let choose (n : Nat) := if blank then 0 else n
  let costs := { base.config.costs with
    opcodeAddress := if custom then 3 else 2
    opcodeOrigin := if custom then 5 else 2
    opcodeCaller := if custom then 7 else 2
    opcodeCallValue := if custom then 11 else 2
    opcodeCoinbase := if custom then 13 else 2
    opcodeTimestamp := if custom then 17 else 2
    opcodePrevRandao := if custom then 19 else 2
    opcodeChainId := if custom then 23 else 2
    opcodeSlotNum := if custom then 29 else 2
    opcodePop := 4 }
  { base with
    config.costs := costs
    currentTarget := Address.ofNat (choose (2^159 + 0x1af))
    caller := Address.ofNat (choose (2^160 - 0x42))
    value := U256.ofNat (choose (2^256 - 3))
    txEnv.origin := Address.ofNat (choose 0x0203040b)
    txEnv.value := U256.ofNat 97
    blockEnv.coinbase := Address.ofNat (choose (2^152 + 0xb3))
    blockEnv.time := U256.ofNat (choose (2^255 + 0x812))
    blockEnv.prevRandao := FixedBytes.ofNat (choose (2^248 + 2^97 + 0x10))
    blockEnv.chainId := U64.ofNat (choose (2^63 + 5))
    blockEnv.slotNumber := U64.ofNat (choose (2^64 - 1))
    blockEnv.number := 117
    blockEnv.blockGasLimit := 900 }

private def contextTestWords (depth : Nat) : List Nat :=
  (List.range depth).map (· + 19)

private def checkContextWordFetch (byte : UInt8) (gas depth : Nat) (blank custom : Bool)
    (tag reachedPc remaining : Nat) (wanted : List Nat) : Bool := Id.run do
  let ctx := contextWordTestContext byte blank custom
  let opening := { jumpTestFrame gas (pushTestStack (contextTestWords depth)) with
    pc := 3, gasMeter := ⟨gas, 31, 37, -3, 7, 11⟩ }
  let target := { jumpTestFrame remaining (pushTestStack wanted) with
    pc := reachedPc, gasMeter := ⟨remaining, 31, 37, -3, 7, 11⟩ }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode
    (overrideCertifiedInstruction contextWordOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let expected := some (tag, jumpTestFrameModel target)
    fixedStackTestModel (eraseOpcode selected) == expected &&
      fixedStackTestModel result == expected &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

#guard checkContextWordFetch 0x30 2 0 false false 0 4 0
  (0x80000000000000000000000000000000000001af :: contextTestWords 0)
#guard checkContextWordFetch 0x30 11 3 false false 0 4 9
  (0x80000000000000000000000000000000000001af :: contextTestWords 3)
#guard checkContextWordFetch 0x30 2 1023 false false 0 4 0
  (0x80000000000000000000000000000000000001af :: contextTestWords 1023)
#guard checkContextWordFetch 0x30 8 1024 false false 3 3 6 (contextTestWords 1024)
#guard checkContextWordFetch 0x30 1 1024 false false 1 3 1 (contextTestWords 1024)
#guard checkContextWordFetch 0x30 2 1 true false 0 4 0 (0x0 :: contextTestWords 1)
#guard checkContextWordFetch 0x32 2 0 false false 0 4 0 (0x203040b :: contextTestWords 0)
#guard checkContextWordFetch 0x32 11 3 false false 0 4 9 (0x203040b :: contextTestWords 3)
#guard checkContextWordFetch 0x32 2 1023 false false 0 4 0 (0x203040b :: contextTestWords 1023)
#guard checkContextWordFetch 0x32 8 1024 false false 3 3 6 (contextTestWords 1024)
#guard checkContextWordFetch 0x32 1 1024 false false 1 3 1 (contextTestWords 1024)
#guard checkContextWordFetch 0x32 2 1 true false 0 4 0 (0x0 :: contextTestWords 1)
#guard checkContextWordFetch 0x33 2 0 false false 0 4 0
  (0xffffffffffffffffffffffffffffffffffffffbe :: contextTestWords 0)
#guard checkContextWordFetch 0x33 11 3 false false 0 4 9
  (0xffffffffffffffffffffffffffffffffffffffbe :: contextTestWords 3)
#guard checkContextWordFetch 0x33 2 1023 false false 0 4 0
  (0xffffffffffffffffffffffffffffffffffffffbe :: contextTestWords 1023)
#guard checkContextWordFetch 0x33 8 1024 false false 3 3 6 (contextTestWords 1024)
#guard checkContextWordFetch 0x33 1 1024 false false 1 3 1 (contextTestWords 1024)
#guard checkContextWordFetch 0x33 2 1 true false 0 4 0 (0x0 :: contextTestWords 1)
#guard checkContextWordFetch 0x34 2 0 false false 0 4 0
  (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd :: contextTestWords 0)
#guard checkContextWordFetch 0x34 11 3 false false 0 4 9
  (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd :: contextTestWords 3)
#guard checkContextWordFetch 0x34 2 1023 false false 0 4 0
  (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd :: contextTestWords 1023)
#guard checkContextWordFetch 0x34 8 1024 false false 3 3 6 (contextTestWords 1024)
#guard checkContextWordFetch 0x34 1 1024 false false 1 3 1 (contextTestWords 1024)
#guard checkContextWordFetch 0x34 2 1 true false 0 4 0 (0x0 :: contextTestWords 1)
#guard checkContextWordFetch 0x41 2 0 false false 0 4 0
  (0x1000000000000000000000000000000000000b3 :: contextTestWords 0)
#guard checkContextWordFetch 0x41 11 3 false false 0 4 9
  (0x1000000000000000000000000000000000000b3 :: contextTestWords 3)
#guard checkContextWordFetch 0x41 2 1023 false false 0 4 0
  (0x1000000000000000000000000000000000000b3 :: contextTestWords 1023)
#guard checkContextWordFetch 0x41 8 1024 false false 3 3 6 (contextTestWords 1024)
#guard checkContextWordFetch 0x41 1 1024 false false 1 3 1 (contextTestWords 1024)
#guard checkContextWordFetch 0x41 2 1 true false 0 4 0 (0x0 :: contextTestWords 1)
#guard checkContextWordFetch 0x42 2 0 false false 0 4 0
  (0x8000000000000000000000000000000000000000000000000000000000000812 :: contextTestWords 0)
#guard checkContextWordFetch 0x42 11 3 false false 0 4 9
  (0x8000000000000000000000000000000000000000000000000000000000000812 :: contextTestWords 3)
#guard checkContextWordFetch 0x42 2 1023 false false 0 4 0
  (0x8000000000000000000000000000000000000000000000000000000000000812 :: contextTestWords 1023)
#guard checkContextWordFetch 0x42 8 1024 false false 3 3 6 (contextTestWords 1024)
#guard checkContextWordFetch 0x42 1 1024 false false 1 3 1 (contextTestWords 1024)
#guard checkContextWordFetch 0x42 2 1 true false 0 4 0 (0x0 :: contextTestWords 1)
#guard checkContextWordFetch 0x44 2 0 false false 0 4 0
  (0x100000000000000000000000000000000000002000000000000000000000010 :: contextTestWords 0)
#guard checkContextWordFetch 0x44 11 3 false false 0 4 9
  (0x100000000000000000000000000000000000002000000000000000000000010 :: contextTestWords 3)
#guard checkContextWordFetch 0x44 2 1023 false false 0 4 0
  (0x100000000000000000000000000000000000002000000000000000000000010 :: contextTestWords 1023)
#guard checkContextWordFetch 0x44 8 1024 false false 3 3 6 (contextTestWords 1024)
#guard checkContextWordFetch 0x44 1 1024 false false 1 3 1 (contextTestWords 1024)
#guard checkContextWordFetch 0x44 2 1 true false 0 4 0 (0x0 :: contextTestWords 1)
#guard checkContextWordFetch 0x46 2 0 false false 0 4 0 (0x8000000000000005 :: contextTestWords 0)
#guard checkContextWordFetch 0x46 11 3 false false 0 4 9 (0x8000000000000005 :: contextTestWords 3)
#guard checkContextWordFetch 0x46 2 1023 false false 0 4 0 (0x8000000000000005 :: contextTestWords 1023)
#guard checkContextWordFetch 0x46 8 1024 false false 3 3 6 (contextTestWords 1024)
#guard checkContextWordFetch 0x46 1 1024 false false 1 3 1 (contextTestWords 1024)
#guard checkContextWordFetch 0x46 2 1 true false 0 4 0 (0x0 :: contextTestWords 1)
#guard checkContextWordFetch 0x4b 2 0 false false 0 4 0 (0xffffffffffffffff :: contextTestWords 0)
#guard checkContextWordFetch 0x4b 11 3 false false 0 4 9 (0xffffffffffffffff :: contextTestWords 3)
#guard checkContextWordFetch 0x4b 2 1023 false false 0 4 0 (0xffffffffffffffff :: contextTestWords 1023)
#guard checkContextWordFetch 0x4b 8 1024 false false 3 3 6 (contextTestWords 1024)
#guard checkContextWordFetch 0x4b 1 1024 false false 1 3 1 (contextTestWords 1024)
#guard checkContextWordFetch 0x4b 2 1 true false 0 4 0 (0x0 :: contextTestWords 1)

#guard checkContextWordFetch 0x30 3 2 false true 0 4 0 ((2^159 + 0x1af) :: contextTestWords 2)
#guard checkContextWordFetch 0x32 5 2 false true 0 4 0 (0x0203040b :: contextTestWords 2)
#guard checkContextWordFetch 0x33 7 2 false true 0 4 0 ((2^160 - 0x42) :: contextTestWords 2)
#guard checkContextWordFetch 0x34 11 2 false true 0 4 0 ((2^256 - 3) :: contextTestWords 2)
#guard checkContextWordFetch 0x41 13 2 false true 0 4 0 ((2^152 + 0xb3) :: contextTestWords 2)
#guard checkContextWordFetch 0x42 17 2 false true 0 4 0 ((2^255 + 0x812) :: contextTestWords 2)
#guard checkContextWordFetch 0x44 19 2 false true 0 4 0 ((2^248 + 2^97 + 0x10) :: contextTestWords 2)
#guard checkContextWordFetch 0x46 23 2 false true 0 4 0 ((2^63 + 5) :: contextTestWords 2)
#guard checkContextWordFetch 0x4b 29 2 false true 0 4 0 ((2^64 - 1) :: contextTestWords 2)
#guard checkContextWordFetch 0x46 23 1024 false true 3 3 0 (contextTestWords 1024)
#guard checkContextWordFetch 0x4b 28 1024 false true 1 3 28 (contextTestWords 1024)
#guard checkContextWordFetch 0x50 4 2 false true 0 4 0 [20]

private def checkContextWordDelegation (byte : UInt8) : Bool := Id.run do
  let ctx := contextWordTestContext byte false true
  let opening := { jumpTestFrame 19 Stack.empty with pc := 3, gasMeter := ⟨19, 31, 37, -3, 7, 11⟩ }
  let initial := testInitial 20
  let run (fault : Bool) :=
    fetchCertifiedOpcode (overrideCertifiedInstruction contextWordOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 3], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    jumpTestStepModel (eraseOpcode selected) == some (4, jumpTestFrameModel opening, [byte]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial &&
      successCache == reached && failureCache == reached
  | _, _ => false

#guard checkContextWordDelegation 0x43
#guard checkContextWordDelegation 0x45

end CertifiedContextWords

section CertifiedBalance

open STFSpec.Vm.Instructions (Ops opImplementation balance balance_run_underflow balance_run_warm_oog
  balance_run_cold_oog balance_run_paid)

private theorem balancePushRoom (stack tail : Stack) (word : U256)
    (popped : stack.pop = .ok (word, tail)) : tail.size < 1024 := by
  have bounded := stack.size_le
  rw [Stack.size_eq_length_toList, (Stack.pop_eq_ok_iff stack tail word).mp popped, List.length_cons] at bounded
  rw [Stack.size_eq_length_toList]
  omega

private def balancePush (tail : Stack) (room : tail.size < 1024) (word : U256) : Stack :=
  match pushed : tail.push word with
  | .error fault => False.elim ((Nat.ne_of_lt room) ((Stack.push_eq_error_iff tail word fault).mp pushed).1)
  | .ok stack => stack

private theorem balancePushActual (tail : Stack) (room : tail.size < 1024) (word : U256) :
    tail.push word = .ok (balancePush tail room word) := by
  unfold balancePush
  split
  · rename_i fault pushed
    exact False.elim ((Nat.ne_of_lt room) ((Stack.push_eq_error_iff tail word fault).mp pushed).1)
  · assumption

/-- Pop the address, record its warmth, then pay before reading the account. -/
private def certifyBalance {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  if empty : opening.stack.size = 0 then
    pure ⟨.halt opening .stackUnderflow, ⟨rfl, rfl⟩⟩
  else
    match popped : opening.stack.pop with
    | .error fault => False.elim (wordPopNotError opening.stack fault empty popped)
    | .ok (word, tail) =>
      let address := Address.ofU256Masked word
      let warm := address ∈ opening.accessedAddresses
      let addresses := if warm then opening.accessedAddresses else opening.accessedAddresses.insert address
      let price := if warm then ctx.config.costs.warmAccess else ctx.config.costs.coldAccountAccess
      match charged : chargeGas opening.gasMeter price with
      | .error fault => pure ⟨.halt { opening with stack := tail, accessedAddresses := addresses } fault, ⟨rfl, rfl⟩⟩
      | .ok meter => do
        let account ← liftState (getAccount address)
        let stack := balancePush tail (balancePushRoom _ _ _ popped) account.balance
        have same := (certifiedPushCharge _ _ _ charged).2
        have baseline := congrArg GasMeter.stateGasBaseline same
        have committed := congrArg GasMeter.stateGasCommittedSpill same
        pure ⟨.continue { opening with pc := opening.pc + 1, stack, accessedAddresses := addresses, gasMeter := meter },
          ⟨baseline, committed⟩⟩

private theorem certifyBalance_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyBalance (m := m) ctx opening = balance ctx opening := by
  unfold certifyBalance
  split
  · rename_i empty
    rw [map_pure]
    funext world
    exact (balance_run_underflow ctx opening world (wordStackEmpty opening.stack empty)).symm
  · rename_i nonempty
    split
    · rename_i fault popped
      exact False.elim (wordPopNotError opening.stack fault nonempty popped)
    · rename_i word tail popped
      dsimp only
      split
      · rename_i fault charged
        obtain ⟨short, rfl⟩ := (chargeGas_eq_error_iff _ _ _).mp charged
        rw [map_pure]
        funext world
        by_cases warm : Address.ofU256Masked word ∈ opening.accessedAddresses
        · simp only [warm, ite_true] at short ⊢
          exact (balance_run_warm_oog ctx opening world word tail popped warm short).symm
        · simp only [warm, ite_false] at short ⊢
          exact (balance_run_cold_oog ctx opening world word tail popped warm short).symm
      · rename_i meter charged
        obtain ⟨enough, same⟩ := certifiedPushCharge _ _ _ charged
        subst meter
        simp only [map_bind, map_pure]
        funext world
        obtain ⟨push, pushed, ran⟩ := balance_run_paid ctx opening world word tail popped enough
        have samePush : push = balancePush tail (balancePushRoom _ _ _ popped) := by
          funext value
          exact Except.ok.inj ((pushed value).symm.trans (balancePushActual tail _ value))
        subst push
        exact ran.symm

private def balanceOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening => match op with
    | .balance => some (certifyBalance ctx opening)
    | other => contextWordOverrides other ctx opening

private theorem balanceOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (balanceOverrides (m := m) op ctx opening).isSome =
      ((contextWordOverrides (m := m) op ctx opening).isSome || op.toByte == 0x31) := by
  cases op <;> rfl

private theorem balanceOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : balanceOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact contextWordOverrides_erases _ _ _ _ found
  simp only [balanceOverrides, Option.some.injEq] at found
  subst action
  exact certifyBalance_erases ctx opening

private theorem balanceFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, balanceOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> fetchCertifiedOpcode
      (overrideCertifiedInstruction balanceOverrides fallback) ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases balanceOverrides fallback balanceOverrides_erases otherwise) ctx opening

private theorem balanceFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, balanceOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction balanceOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (balanceFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm


private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private structure BalanceControlFrame where
  pc : Nat
  stack : List Nat
  meter : GasMeter
  warm : List Nat
  warmSlots : List (Nat × Nat)
  memory : List UInt8
  logs : List (Nat × List Nat × List UInt8)
  deleted : List Nat
  returnData : List UInt8
  txReads : List Nat
  blockReads : List Nat
  txWrites : List (Nat × Option Nat)
  blockWrites : List (Nat × Option Nat)

private def balanceControlFrame (data : BalanceControlFrame) : Frame :=
  let memory := Memory.empty.expand 32 (by decide)
  let bytes := Bytes.ofList data.memory
  let written := if fits : 0 + bytes.size ≤ memory.size then memory.write 0 bytes (.inr fits) else memory
  { pc := data.pc
    stack := pushTestStack data.stack
    gasMeter := data.meter
    memory := written
    logs := .leaf (data.logs.map fun (a, topics, bytes) =>
      ⟨Address.ofNat a, (topics.map (fun n => Hash32.ofBytes32 (FixedBytes.ofNat n))).toArray, Bytes.ofList bytes⟩)
    accessedAddresses := data.warm.foldl (fun set a => set.insert (Address.ofNat a)) ∅
    accessedStorageKeys := data.warmSlots.foldl (fun set (a, k) => set.insert (Address.ofNat a, FixedBytes.ofNat k)) ∅
    accountsToDelete := data.deleted.foldl (fun set a => set.insert (Address.ofNat a)) ∅
    returnData := Bytes.ofList data.returnData }

private def balanceControlAccount (amount : Nat) : Account :=
  ⟨7, U256.ofNat amount, HashConsts.literals.emptyCodeHash⟩

private def balanceControlWrites (entries : List (Nat × Option Nat)) : Std.ExtTreeMap Address (Option Account) :=
  entries.foldl (fun map (a, value) => map.insert (Address.ofNat a) (value.map balanceControlAccount)) ∅

private def balanceControlWorld (data : BalanceControlFrame) (value : Option Nat) (missing : Option Hash32) :
    VmWorld Probe :=
  let provider : PreState Probe :=
    ⟨fun address trace =>
      let reply := match missing with
        | some root => .error (.missing (.node root))
        | none => .ok (value.map balanceControlAccount)
      (reply, trace ++ [(address.toBytes.toList, (0, 0, 0, 0, 0, 0))]),
      fun _ _ => pure (.ok U256.zero), fun _ => pure (.ok ByteArray.empty),
      fun _ => pure (.ok HashConsts.literals.emptyCodeHash)⟩
  let block := BlockState.new provider HashConsts.literals
  let block := { block with
    accountReads := data.blockReads.foldl (fun keys key => keys.insert (Address.ofNat key)) block.accountReads
    accountWrites := balanceControlWrites data.blockWrites }
  let tx := TxState.new block
  let obs := { tx.obs with
    accountReads := data.txReads.foldl (fun keys key => keys.insert (Address.ofNat key)) tx.obs.accountReads }
  let rev := { tx.rev with accountWrites := balanceControlWrites data.txWrites }
  ⟨{ tx with obs, rev }⟩

private def balanceControlWritesModel (entries : Std.ExtTreeMap Address (Option Account)) : List (Nat × Option Nat) :=
  entries.toList.map (fun (a, data) => (a.toNat, data.map (fun account => account.balance.toNat)))

private def balanceControlWorldMatches (world : VmWorld Probe) (data : BalanceControlFrame) : Bool :=
  ((world.tx.obs.accountReads.toList.map Address.toNat).mergeSort (· ≤ ·)) == data.txReads &&
    ((world.tx.block.accountReads.toList.map Address.toNat).mergeSort (· ≤ ·)) == data.blockReads &&
    balanceControlWritesModel world.tx.rev.accountWrites == data.txWrites &&
    balanceControlWritesModel world.tx.block.accountWrites == data.blockWrites

private def balanceControlResult {ctx : FrameCtx} (result : StepResult ctx) : Option (Nat × Frame) :=
  match result with
  | .continue frame => some (0, frame)
  | .halt frame .stackUnderflow => some (1, frame)
  | .halt frame .outOfGas => some (2, frame)
  | _ => none

private def checkCertifiedBalance (wire : List UInt8) (warm cold : Nat) (static : Bool)
    (value : Option Nat) (missing : Option Nat) (opening reached : BalanceControlFrame)
    (tag : Nat) (providerCalls : List Nat) : Bool := Id.run do
  let base := pushTestContext wire
  let ctx := { base with config.costs.warmAccess := warm, config.costs.coldAccountAccess := cold, isStatic := static }
  let frame := balanceControlFrame opening
  let wanted := balanceControlFrame reached
  let missingHash := missing.map (fun n => Hash32.ofBytes32 (FixedBytes.ofNat n))
  let world := balanceControlWorld opening value missingHash
  let start := [([0xff], meterFields frame.gasMeter)]
  let callbacks := start ++ providerCalls.map (fun a => ((Address.ofNat a).toBytes.toList, (0, 0, 0, 0, 0, 0)))
  let action := fetchCertifiedOpcode (overrideCertifiedInstruction balanceOverrides (overrideProbe true)) ctx frame
  let (certified, certState) := ((action.run world).run).run start
  let (raw, rawState) := (((step ctx frame).run world).run).run start
  unless frame.stack.toList.map U256.toNat == opening.stack && frame.memory.toBytes == opening.memory &&
      balanceControlWorldMatches world opening && certState == callbacks && rawState == callbacks do
    return false
  match certified, raw with
  | .ok (packed, after), .ok (result, observed) =>
    let expected := some (tag, jumpTestFrameModel wanted)
    let model := fun value => (balanceControlResult value).map (fun (kind, frame) => (kind, jumpTestFrameModel frame))
    return model (eraseOpcode packed) == expected && model result == expected &&
      balanceControlWorldMatches after reached && balanceControlWorldMatches observed reached
  | .error (.state (.witness (.missing (.node a)))), .error (.state (.witness (.missing (.node b)))) =>
    return tag == 3 && some a == missingHash && some b == missingHash
  | _, _ => return false


-- underflow
#guard checkCertifiedBalance [49,254] 100 3000 true none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨0, [], ⟨3000,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨0, [], ⟨3000,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩ 1 []

-- warmDenied
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,23], ⟨99,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨3, [23], ⟨99,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩ 2 []

-- coldDenied
#guard checkCertifiedBalance [91,49,254] 100 3000 true none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨1, [57896044618658097713354767938921374936259391147724041040112522374900539723065,29,31], ⟨2999,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨1, [29,31], ⟨2999,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩ 2 []

-- coldExactProvided
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true (some 115792089237316195423570985008687907853269984665640564039457584007913129639895) none
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065], ⟨3000,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨4, [115792089237316195423570985008687907853269984665640564039457584007913129639895], ⟨0,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]

-- warmExactProvided
#guard checkCertifiedBalance [49,254] 100 3000 true (some 115792089237316195423570985008687907853269984665640564039457584007913129639895) none
  ⟨0, [57896044618658097713354767938921374936259391147724041040112522374900539723065,41], ⟨100,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨1, [115792089237316195423570985008687907853269984665640564039457584007913129639895,41], ⟨0,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]

-- fullStack
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 false (some 115792089237316195423570985008687907853269984665640564039457584007913129639895) none
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,115792089237316195423570985008687907853269984665640564039457584007913129639935,258,115792089237316195423570985008687907853269984665640564039457584007913129639933,260,115792089237316195423570985008687907853269984665640564039457584007913129639931,262,115792089237316195423570985008687907853269984665640564039457584007913129639929,264,115792089237316195423570985008687907853269984665640564039457584007913129639927,266,115792089237316195423570985008687907853269984665640564039457584007913129639925,268,115792089237316195423570985008687907853269984665640564039457584007913129639923,270,115792089237316195423570985008687907853269984665640564039457584007913129639921,272,115792089237316195423570985008687907853269984665640564039457584007913129639919,274,115792089237316195423570985008687907853269984665640564039457584007913129639917,276,115792089237316195423570985008687907853269984665640564039457584007913129639915,278,115792089237316195423570985008687907853269984665640564039457584007913129639913,280,115792089237316195423570985008687907853269984665640564039457584007913129639911,282,115792089237316195423570985008687907853269984665640564039457584007913129639909,284,115792089237316195423570985008687907853269984665640564039457584007913129639907,286,115792089237316195423570985008687907853269984665640564039457584007913129639905,288,115792089237316195423570985008687907853269984665640564039457584007913129639903,290,115792089237316195423570985008687907853269984665640564039457584007913129639901,292,115792089237316195423570985008687907853269984665640564039457584007913129639899,294,115792089237316195423570985008687907853269984665640564039457584007913129639897,296,115792089237316195423570985008687907853269984665640564039457584007913129639895,298,115792089237316195423570985008687907853269984665640564039457584007913129639893,300,115792089237316195423570985008687907853269984665640564039457584007913129639891,302,115792089237316195423570985008687907853269984665640564039457584007913129639889,304,115792089237316195423570985008687907853269984665640564039457584007913129639887,306,115792089237316195423570985008687907853269984665640564039457584007913129639885,308,115792089237316195423570985008687907853269984665640564039457584007913129639883,310,115792089237316195423570985008687907853269984665640564039457584007913129639881,312,115792089237316195423570985008687907853269984665640564039457584007913129639879,314,115792089237316195423570985008687907853269984665640564039457584007913129639877,316,115792089237316195423570985008687907853269984665640564039457584007913129639875,318,115792089237316195423570985008687907853269984665640564039457584007913129639873,320,115792089237316195423570985008687907853269984665640564039457584007913129639871,322,115792089237316195423570985008687907853269984665640564039457584007913129639869,324,115792089237316195423570985008687907853269984665640564039457584007913129639867,326,115792089237316195423570985008687907853269984665640564039457584007913129639865,328,115792089237316195423570985008687907853269984665640564039457584007913129639863,330,115792089237316195423570985008687907853269984665640564039457584007913129639861,332,115792089237316195423570985008687907853269984665640564039457584007913129639859,334,115792089237316195423570985008687907853269984665640564039457584007913129639857,336,115792089237316195423570985008687907853269984665640564039457584007913129639855,338,115792089237316195423570985008687907853269984665640564039457584007913129639853,340,115792089237316195423570985008687907853269984665640564039457584007913129639851,342,115792089237316195423570985008687907853269984665640564039457584007913129639849,344,115792089237316195423570985008687907853269984665640564039457584007913129639847,346,115792089237316195423570985008687907853269984665640564039457584007913129639845,348,115792089237316195423570985008687907853269984665640564039457584007913129639843,350,115792089237316195423570985008687907853269984665640564039457584007913129639841,352,115792089237316195423570985008687907853269984665640564039457584007913129639839,354,115792089237316195423570985008687907853269984665640564039457584007913129639837,356,115792089237316195423570985008687907853269984665640564039457584007913129639835,358,115792089237316195423570985008687907853269984665640564039457584007913129639833,360,115792089237316195423570985008687907853269984665640564039457584007913129639831,362,115792089237316195423570985008687907853269984665640564039457584007913129639829,364,115792089237316195423570985008687907853269984665640564039457584007913129639827,366,115792089237316195423570985008687907853269984665640564039457584007913129639825,368,115792089237316195423570985008687907853269984665640564039457584007913129639823,370,115792089237316195423570985008687907853269984665640564039457584007913129639821,372,115792089237316195423570985008687907853269984665640564039457584007913129639819,374,115792089237316195423570985008687907853269984665640564039457584007913129639817,376,115792089237316195423570985008687907853269984665640564039457584007913129639815,378,115792089237316195423570985008687907853269984665640564039457584007913129639813,380,115792089237316195423570985008687907853269984665640564039457584007913129639811,382,115792089237316195423570985008687907853269984665640564039457584007913129639809,384,115792089237316195423570985008687907853269984665640564039457584007913129639807,386,115792089237316195423570985008687907853269984665640564039457584007913129639805,388,115792089237316195423570985008687907853269984665640564039457584007913129639803,390,115792089237316195423570985008687907853269984665640564039457584007913129639801,392,115792089237316195423570985008687907853269984665640564039457584007913129639799,394,115792089237316195423570985008687907853269984665640564039457584007913129639797,396,115792089237316195423570985008687907853269984665640564039457584007913129639795,398,115792089237316195423570985008687907853269984665640564039457584007913129639793,400,115792089237316195423570985008687907853269984665640564039457584007913129639791,402,115792089237316195423570985008687907853269984665640564039457584007913129639789,404,115792089237316195423570985008687907853269984665640564039457584007913129639787,406,115792089237316195423570985008687907853269984665640564039457584007913129639785,408,115792089237316195423570985008687907853269984665640564039457584007913129639783,410,115792089237316195423570985008687907853269984665640564039457584007913129639781,412,115792089237316195423570985008687907853269984665640564039457584007913129639779,414,115792089237316195423570985008687907853269984665640564039457584007913129639777,416,115792089237316195423570985008687907853269984665640564039457584007913129639775,418,115792089237316195423570985008687907853269984665640564039457584007913129639773,420,115792089237316195423570985008687907853269984665640564039457584007913129639771,422,115792089237316195423570985008687907853269984665640564039457584007913129639769,424,115792089237316195423570985008687907853269984665640564039457584007913129639767,426,115792089237316195423570985008687907853269984665640564039457584007913129639765,428,115792089237316195423570985008687907853269984665640564039457584007913129639763,430,115792089237316195423570985008687907853269984665640564039457584007913129639761,432,115792089237316195423570985008687907853269984665640564039457584007913129639759,434,115792089237316195423570985008687907853269984665640564039457584007913129639757,436,115792089237316195423570985008687907853269984665640564039457584007913129639755,438,115792089237316195423570985008687907853269984665640564039457584007913129639753,440,115792089237316195423570985008687907853269984665640564039457584007913129639751,442,115792089237316195423570985008687907853269984665640564039457584007913129639749,444,115792089237316195423570985008687907853269984665640564039457584007913129639747,446,115792089237316195423570985008687907853269984665640564039457584007913129639745,448,115792089237316195423570985008687907853269984665640564039457584007913129639743,450,115792089237316195423570985008687907853269984665640564039457584007913129639741,452,115792089237316195423570985008687907853269984665640564039457584007913129639739,454,115792089237316195423570985008687907853269984665640564039457584007913129639737,456,115792089237316195423570985008687907853269984665640564039457584007913129639735,458,115792089237316195423570985008687907853269984665640564039457584007913129639733,460,115792089237316195423570985008687907853269984665640564039457584007913129639731,462,115792089237316195423570985008687907853269984665640564039457584007913129639729,464,115792089237316195423570985008687907853269984665640564039457584007913129639727,466,115792089237316195423570985008687907853269984665640564039457584007913129639725,468,115792089237316195423570985008687907853269984665640564039457584007913129639723,470,115792089237316195423570985008687907853269984665640564039457584007913129639721,472,115792089237316195423570985008687907853269984665640564039457584007913129639719,474,115792089237316195423570985008687907853269984665640564039457584007913129639717,476,115792089237316195423570985008687907853269984665640564039457584007913129639715,478,115792089237316195423570985008687907853269984665640564039457584007913129639713,480,115792089237316195423570985008687907853269984665640564039457584007913129639711,482,115792089237316195423570985008687907853269984665640564039457584007913129639709,484,115792089237316195423570985008687907853269984665640564039457584007913129639707,486,115792089237316195423570985008687907853269984665640564039457584007913129639705,488,115792089237316195423570985008687907853269984665640564039457584007913129639703,490,115792089237316195423570985008687907853269984665640564039457584007913129639701,492,115792089237316195423570985008687907853269984665640564039457584007913129639699,494,115792089237316195423570985008687907853269984665640564039457584007913129639697,496,115792089237316195423570985008687907853269984665640564039457584007913129639695,498,115792089237316195423570985008687907853269984665640564039457584007913129639693,500,115792089237316195423570985008687907853269984665640564039457584007913129639691,502,115792089237316195423570985008687907853269984665640564039457584007913129639689,504,115792089237316195423570985008687907853269984665640564039457584007913129639687,506,115792089237316195423570985008687907853269984665640564039457584007913129639685,508,115792089237316195423570985008687907853269984665640564039457584007913129639683,510,115792089237316195423570985008687907853269984665640564039457584007913129639681,512,115792089237316195423570985008687907853269984665640564039457584007913129639679,514,115792089237316195423570985008687907853269984665640564039457584007913129639677,516,115792089237316195423570985008687907853269984665640564039457584007913129639675,518,115792089237316195423570985008687907853269984665640564039457584007913129639673,520,115792089237316195423570985008687907853269984665640564039457584007913129639671,522,115792089237316195423570985008687907853269984665640564039457584007913129639669,524,115792089237316195423570985008687907853269984665640564039457584007913129639667,526,115792089237316195423570985008687907853269984665640564039457584007913129639665,528,115792089237316195423570985008687907853269984665640564039457584007913129639663,530,115792089237316195423570985008687907853269984665640564039457584007913129639661,532,115792089237316195423570985008687907853269984665640564039457584007913129639659,534,115792089237316195423570985008687907853269984665640564039457584007913129639657,536,115792089237316195423570985008687907853269984665640564039457584007913129639655,538,115792089237316195423570985008687907853269984665640564039457584007913129639653,540,115792089237316195423570985008687907853269984665640564039457584007913129639651,542,115792089237316195423570985008687907853269984665640564039457584007913129639649,544,115792089237316195423570985008687907853269984665640564039457584007913129639647,546,115792089237316195423570985008687907853269984665640564039457584007913129639645,548,115792089237316195423570985008687907853269984665640564039457584007913129639643,550,115792089237316195423570985008687907853269984665640564039457584007913129639641,552,115792089237316195423570985008687907853269984665640564039457584007913129639639,554,115792089237316195423570985008687907853269984665640564039457584007913129639637,556,115792089237316195423570985008687907853269984665640564039457584007913129639635,558,115792089237316195423570985008687907853269984665640564039457584007913129639633,560,115792089237316195423570985008687907853269984665640564039457584007913129639631,562,115792089237316195423570985008687907853269984665640564039457584007913129639629,564,115792089237316195423570985008687907853269984665640564039457584007913129639627,566,115792089237316195423570985008687907853269984665640564039457584007913129639625,568,115792089237316195423570985008687907853269984665640564039457584007913129639623,570,115792089237316195423570985008687907853269984665640564039457584007913129639621,572,115792089237316195423570985008687907853269984665640564039457584007913129639619,574,115792089237316195423570985008687907853269984665640564039457584007913129639617,576,115792089237316195423570985008687907853269984665640564039457584007913129639615,578,115792089237316195423570985008687907853269984665640564039457584007913129639613,580,115792089237316195423570985008687907853269984665640564039457584007913129639611,582,115792089237316195423570985008687907853269984665640564039457584007913129639609,584,115792089237316195423570985008687907853269984665640564039457584007913129639607,586,115792089237316195423570985008687907853269984665640564039457584007913129639605,588,115792089237316195423570985008687907853269984665640564039457584007913129639603,590,115792089237316195423570985008687907853269984665640564039457584007913129639601,592,115792089237316195423570985008687907853269984665640564039457584007913129639599,594,115792089237316195423570985008687907853269984665640564039457584007913129639597,596,115792089237316195423570985008687907853269984665640564039457584007913129639595,598,115792089237316195423570985008687907853269984665640564039457584007913129639593,600,115792089237316195423570985008687907853269984665640564039457584007913129639591,602,115792089237316195423570985008687907853269984665640564039457584007913129639589,604,115792089237316195423570985008687907853269984665640564039457584007913129639587,606,115792089237316195423570985008687907853269984665640564039457584007913129639585,608,115792089237316195423570985008687907853269984665640564039457584007913129639583,610,115792089237316195423570985008687907853269984665640564039457584007913129639581,612,115792089237316195423570985008687907853269984665640564039457584007913129639579,614,115792089237316195423570985008687907853269984665640564039457584007913129639577,616,115792089237316195423570985008687907853269984665640564039457584007913129639575,618,115792089237316195423570985008687907853269984665640564039457584007913129639573,620,115792089237316195423570985008687907853269984665640564039457584007913129639571,622,115792089237316195423570985008687907853269984665640564039457584007913129639569,624,115792089237316195423570985008687907853269984665640564039457584007913129639567,626,115792089237316195423570985008687907853269984665640564039457584007913129639565,628,115792089237316195423570985008687907853269984665640564039457584007913129639563,630,115792089237316195423570985008687907853269984665640564039457584007913129639561,632,115792089237316195423570985008687907853269984665640564039457584007913129639559,634,115792089237316195423570985008687907853269984665640564039457584007913129639557,636,115792089237316195423570985008687907853269984665640564039457584007913129639555,638,115792089237316195423570985008687907853269984665640564039457584007913129639553,640,115792089237316195423570985008687907853269984665640564039457584007913129639551,642,115792089237316195423570985008687907853269984665640564039457584007913129639549,644,115792089237316195423570985008687907853269984665640564039457584007913129639547,646,115792089237316195423570985008687907853269984665640564039457584007913129639545,648,115792089237316195423570985008687907853269984665640564039457584007913129639543,650,115792089237316195423570985008687907853269984665640564039457584007913129639541,652,115792089237316195423570985008687907853269984665640564039457584007913129639539,654,115792089237316195423570985008687907853269984665640564039457584007913129639537,656,115792089237316195423570985008687907853269984665640564039457584007913129639535,658,115792089237316195423570985008687907853269984665640564039457584007913129639533,660,115792089237316195423570985008687907853269984665640564039457584007913129639531,662,115792089237316195423570985008687907853269984665640564039457584007913129639529,664,115792089237316195423570985008687907853269984665640564039457584007913129639527,666,115792089237316195423570985008687907853269984665640564039457584007913129639525,668,115792089237316195423570985008687907853269984665640564039457584007913129639523,670,115792089237316195423570985008687907853269984665640564039457584007913129639521,672,115792089237316195423570985008687907853269984665640564039457584007913129639519,674,115792089237316195423570985008687907853269984665640564039457584007913129639517,676,115792089237316195423570985008687907853269984665640564039457584007913129639515,678,115792089237316195423570985008687907853269984665640564039457584007913129639513,680,115792089237316195423570985008687907853269984665640564039457584007913129639511,682,115792089237316195423570985008687907853269984665640564039457584007913129639509,684,115792089237316195423570985008687907853269984665640564039457584007913129639507,686,115792089237316195423570985008687907853269984665640564039457584007913129639505,688,115792089237316195423570985008687907853269984665640564039457584007913129639503,690,115792089237316195423570985008687907853269984665640564039457584007913129639501,692,115792089237316195423570985008687907853269984665640564039457584007913129639499,694,115792089237316195423570985008687907853269984665640564039457584007913129639497,696,115792089237316195423570985008687907853269984665640564039457584007913129639495,698,115792089237316195423570985008687907853269984665640564039457584007913129639493,700,115792089237316195423570985008687907853269984665640564039457584007913129639491,702,115792089237316195423570985008687907853269984665640564039457584007913129639489,704,115792089237316195423570985008687907853269984665640564039457584007913129639487,706,115792089237316195423570985008687907853269984665640564039457584007913129639485,708,115792089237316195423570985008687907853269984665640564039457584007913129639483,710,115792089237316195423570985008687907853269984665640564039457584007913129639481,712,115792089237316195423570985008687907853269984665640564039457584007913129639479,714,115792089237316195423570985008687907853269984665640564039457584007913129639477,716,115792089237316195423570985008687907853269984665640564039457584007913129639475,718,115792089237316195423570985008687907853269984665640564039457584007913129639473,720,115792089237316195423570985008687907853269984665640564039457584007913129639471,722,115792089237316195423570985008687907853269984665640564039457584007913129639469,724,115792089237316195423570985008687907853269984665640564039457584007913129639467,726,115792089237316195423570985008687907853269984665640564039457584007913129639465,728,115792089237316195423570985008687907853269984665640564039457584007913129639463,730,115792089237316195423570985008687907853269984665640564039457584007913129639461,732,115792089237316195423570985008687907853269984665640564039457584007913129639459,734,115792089237316195423570985008687907853269984665640564039457584007913129639457,736,115792089237316195423570985008687907853269984665640564039457584007913129639455,738,115792089237316195423570985008687907853269984665640564039457584007913129639453,740,115792089237316195423570985008687907853269984665640564039457584007913129639451,742,115792089237316195423570985008687907853269984665640564039457584007913129639449,744,115792089237316195423570985008687907853269984665640564039457584007913129639447,746,115792089237316195423570985008687907853269984665640564039457584007913129639445,748,115792089237316195423570985008687907853269984665640564039457584007913129639443,750,115792089237316195423570985008687907853269984665640564039457584007913129639441,752,115792089237316195423570985008687907853269984665640564039457584007913129639439,754,115792089237316195423570985008687907853269984665640564039457584007913129639437,756,115792089237316195423570985008687907853269984665640564039457584007913129639435,758,115792089237316195423570985008687907853269984665640564039457584007913129639433,760,115792089237316195423570985008687907853269984665640564039457584007913129639431,762,115792089237316195423570985008687907853269984665640564039457584007913129639429,764,115792089237316195423570985008687907853269984665640564039457584007913129639427,766,115792089237316195423570985008687907853269984665640564039457584007913129639425,768,115792089237316195423570985008687907853269984665640564039457584007913129639423,770,115792089237316195423570985008687907853269984665640564039457584007913129639421,772,115792089237316195423570985008687907853269984665640564039457584007913129639419,774,115792089237316195423570985008687907853269984665640564039457584007913129639417,776,115792089237316195423570985008687907853269984665640564039457584007913129639415,778,115792089237316195423570985008687907853269984665640564039457584007913129639413,780,115792089237316195423570985008687907853269984665640564039457584007913129639411,782,115792089237316195423570985008687907853269984665640564039457584007913129639409,784,115792089237316195423570985008687907853269984665640564039457584007913129639407,786,115792089237316195423570985008687907853269984665640564039457584007913129639405,788,115792089237316195423570985008687907853269984665640564039457584007913129639403,790,115792089237316195423570985008687907853269984665640564039457584007913129639401,792,115792089237316195423570985008687907853269984665640564039457584007913129639399,794,115792089237316195423570985008687907853269984665640564039457584007913129639397,796,115792089237316195423570985008687907853269984665640564039457584007913129639395,798,115792089237316195423570985008687907853269984665640564039457584007913129639393,800,115792089237316195423570985008687907853269984665640564039457584007913129639391,802,115792089237316195423570985008687907853269984665640564039457584007913129639389,804,115792089237316195423570985008687907853269984665640564039457584007913129639387,806,115792089237316195423570985008687907853269984665640564039457584007913129639385,808,115792089237316195423570985008687907853269984665640564039457584007913129639383,810,115792089237316195423570985008687907853269984665640564039457584007913129639381,812,115792089237316195423570985008687907853269984665640564039457584007913129639379,814,115792089237316195423570985008687907853269984665640564039457584007913129639377,816,115792089237316195423570985008687907853269984665640564039457584007913129639375,818,115792089237316195423570985008687907853269984665640564039457584007913129639373,820,115792089237316195423570985008687907853269984665640564039457584007913129639371,822,115792089237316195423570985008687907853269984665640564039457584007913129639369,824,115792089237316195423570985008687907853269984665640564039457584007913129639367,826,115792089237316195423570985008687907853269984665640564039457584007913129639365,828,115792089237316195423570985008687907853269984665640564039457584007913129639363,830,115792089237316195423570985008687907853269984665640564039457584007913129639361,832,115792089237316195423570985008687907853269984665640564039457584007913129639359,834,115792089237316195423570985008687907853269984665640564039457584007913129639357,836,115792089237316195423570985008687907853269984665640564039457584007913129639355,838,115792089237316195423570985008687907853269984665640564039457584007913129639353,840,115792089237316195423570985008687907853269984665640564039457584007913129639351,842,115792089237316195423570985008687907853269984665640564039457584007913129639349,844,115792089237316195423570985008687907853269984665640564039457584007913129639347,846,115792089237316195423570985008687907853269984665640564039457584007913129639345,848,115792089237316195423570985008687907853269984665640564039457584007913129639343,850,115792089237316195423570985008687907853269984665640564039457584007913129639341,852,115792089237316195423570985008687907853269984665640564039457584007913129639339,854,115792089237316195423570985008687907853269984665640564039457584007913129639337,856,115792089237316195423570985008687907853269984665640564039457584007913129639335,858,115792089237316195423570985008687907853269984665640564039457584007913129639333,860,115792089237316195423570985008687907853269984665640564039457584007913129639331,862,115792089237316195423570985008687907853269984665640564039457584007913129639329,864,115792089237316195423570985008687907853269984665640564039457584007913129639327,866,115792089237316195423570985008687907853269984665640564039457584007913129639325,868,115792089237316195423570985008687907853269984665640564039457584007913129639323,870,115792089237316195423570985008687907853269984665640564039457584007913129639321,872,115792089237316195423570985008687907853269984665640564039457584007913129639319,874,115792089237316195423570985008687907853269984665640564039457584007913129639317,876,115792089237316195423570985008687907853269984665640564039457584007913129639315,878,115792089237316195423570985008687907853269984665640564039457584007913129639313,880,115792089237316195423570985008687907853269984665640564039457584007913129639311,882,115792089237316195423570985008687907853269984665640564039457584007913129639309,884,115792089237316195423570985008687907853269984665640564039457584007913129639307,886,115792089237316195423570985008687907853269984665640564039457584007913129639305,888,115792089237316195423570985008687907853269984665640564039457584007913129639303,890,115792089237316195423570985008687907853269984665640564039457584007913129639301,892,115792089237316195423570985008687907853269984665640564039457584007913129639299,894,115792089237316195423570985008687907853269984665640564039457584007913129639297,896,115792089237316195423570985008687907853269984665640564039457584007913129639295,898,115792089237316195423570985008687907853269984665640564039457584007913129639293,900,115792089237316195423570985008687907853269984665640564039457584007913129639291,902,115792089237316195423570985008687907853269984665640564039457584007913129639289,904,115792089237316195423570985008687907853269984665640564039457584007913129639287,906,115792089237316195423570985008687907853269984665640564039457584007913129639285,908,115792089237316195423570985008687907853269984665640564039457584007913129639283,910,115792089237316195423570985008687907853269984665640564039457584007913129639281,912,115792089237316195423570985008687907853269984665640564039457584007913129639279,914,115792089237316195423570985008687907853269984665640564039457584007913129639277,916,115792089237316195423570985008687907853269984665640564039457584007913129639275,918,115792089237316195423570985008687907853269984665640564039457584007913129639273,920,115792089237316195423570985008687907853269984665640564039457584007913129639271,922,115792089237316195423570985008687907853269984665640564039457584007913129639269,924,115792089237316195423570985008687907853269984665640564039457584007913129639267,926,115792089237316195423570985008687907853269984665640564039457584007913129639265,928,115792089237316195423570985008687907853269984665640564039457584007913129639263,930,115792089237316195423570985008687907853269984665640564039457584007913129639261,932,115792089237316195423570985008687907853269984665640564039457584007913129639259,934,115792089237316195423570985008687907853269984665640564039457584007913129639257,936,115792089237316195423570985008687907853269984665640564039457584007913129639255,938,115792089237316195423570985008687907853269984665640564039457584007913129639253,940,115792089237316195423570985008687907853269984665640564039457584007913129639251,942,115792089237316195423570985008687907853269984665640564039457584007913129639249,944,115792089237316195423570985008687907853269984665640564039457584007913129639247,946,115792089237316195423570985008687907853269984665640564039457584007913129639245,948,115792089237316195423570985008687907853269984665640564039457584007913129639243,950,115792089237316195423570985008687907853269984665640564039457584007913129639241,952,115792089237316195423570985008687907853269984665640564039457584007913129639239,954,115792089237316195423570985008687907853269984665640564039457584007913129639237,956,115792089237316195423570985008687907853269984665640564039457584007913129639235,958,115792089237316195423570985008687907853269984665640564039457584007913129639233,960,115792089237316195423570985008687907853269984665640564039457584007913129639231,962,115792089237316195423570985008687907853269984665640564039457584007913129639229,964,115792089237316195423570985008687907853269984665640564039457584007913129639227,966,115792089237316195423570985008687907853269984665640564039457584007913129639225,968,115792089237316195423570985008687907853269984665640564039457584007913129639223,970,115792089237316195423570985008687907853269984665640564039457584007913129639221,972,115792089237316195423570985008687907853269984665640564039457584007913129639219,974,115792089237316195423570985008687907853269984665640564039457584007913129639217,976,115792089237316195423570985008687907853269984665640564039457584007913129639215,978,115792089237316195423570985008687907853269984665640564039457584007913129639213,980,115792089237316195423570985008687907853269984665640564039457584007913129639211,982,115792089237316195423570985008687907853269984665640564039457584007913129639209,984,115792089237316195423570985008687907853269984665640564039457584007913129639207,986,115792089237316195423570985008687907853269984665640564039457584007913129639205,988,115792089237316195423570985008687907853269984665640564039457584007913129639203,990,115792089237316195423570985008687907853269984665640564039457584007913129639201,992,115792089237316195423570985008687907853269984665640564039457584007913129639199,994,115792089237316195423570985008687907853269984665640564039457584007913129639197,996,115792089237316195423570985008687907853269984665640564039457584007913129639195,998,115792089237316195423570985008687907853269984665640564039457584007913129639193,1000,115792089237316195423570985008687907853269984665640564039457584007913129639191,1002,115792089237316195423570985008687907853269984665640564039457584007913129639189,1004,115792089237316195423570985008687907853269984665640564039457584007913129639187,1006,115792089237316195423570985008687907853269984665640564039457584007913129639185,1008,115792089237316195423570985008687907853269984665640564039457584007913129639183,1010,115792089237316195423570985008687907853269984665640564039457584007913129639181,1012,115792089237316195423570985008687907853269984665640564039457584007913129639179,1014,115792089237316195423570985008687907853269984665640564039457584007913129639177,1016,115792089237316195423570985008687907853269984665640564039457584007913129639175,1018,115792089237316195423570985008687907853269984665640564039457584007913129639173,1020,115792089237316195423570985008687907853269984665640564039457584007913129639171,1022,115792089237316195423570985008687907853269984665640564039457584007913129639169,1024,115792089237316195423570985008687907853269984665640564039457584007913129639167,1026,115792089237316195423570985008687907853269984665640564039457584007913129639165,1028,115792089237316195423570985008687907853269984665640564039457584007913129639163,1030,115792089237316195423570985008687907853269984665640564039457584007913129639161,1032,115792089237316195423570985008687907853269984665640564039457584007913129639159,1034,115792089237316195423570985008687907853269984665640564039457584007913129639157,1036,115792089237316195423570985008687907853269984665640564039457584007913129639155,1038,115792089237316195423570985008687907853269984665640564039457584007913129639153,1040,115792089237316195423570985008687907853269984665640564039457584007913129639151,1042,115792089237316195423570985008687907853269984665640564039457584007913129639149,1044,115792089237316195423570985008687907853269984665640564039457584007913129639147,1046,115792089237316195423570985008687907853269984665640564039457584007913129639145,1048,115792089237316195423570985008687907853269984665640564039457584007913129639143,1050,115792089237316195423570985008687907853269984665640564039457584007913129639141,1052,115792089237316195423570985008687907853269984665640564039457584007913129639139,1054,115792089237316195423570985008687907853269984665640564039457584007913129639137,1056,115792089237316195423570985008687907853269984665640564039457584007913129639135,1058,115792089237316195423570985008687907853269984665640564039457584007913129639133,1060,115792089237316195423570985008687907853269984665640564039457584007913129639131,1062,115792089237316195423570985008687907853269984665640564039457584007913129639129,1064,115792089237316195423570985008687907853269984665640564039457584007913129639127,1066,115792089237316195423570985008687907853269984665640564039457584007913129639125,1068,115792089237316195423570985008687907853269984665640564039457584007913129639123,1070,115792089237316195423570985008687907853269984665640564039457584007913129639121,1072,115792089237316195423570985008687907853269984665640564039457584007913129639119,1074,115792089237316195423570985008687907853269984665640564039457584007913129639117,1076,115792089237316195423570985008687907853269984665640564039457584007913129639115,1078,115792089237316195423570985008687907853269984665640564039457584007913129639113,1080,115792089237316195423570985008687907853269984665640564039457584007913129639111,1082,115792089237316195423570985008687907853269984665640564039457584007913129639109,1084,115792089237316195423570985008687907853269984665640564039457584007913129639107,1086,115792089237316195423570985008687907853269984665640564039457584007913129639105,1088,115792089237316195423570985008687907853269984665640564039457584007913129639103,1090,115792089237316195423570985008687907853269984665640564039457584007913129639101,1092,115792089237316195423570985008687907853269984665640564039457584007913129639099,1094,115792089237316195423570985008687907853269984665640564039457584007913129639097,1096,115792089237316195423570985008687907853269984665640564039457584007913129639095,1098,115792089237316195423570985008687907853269984665640564039457584007913129639093,1100,115792089237316195423570985008687907853269984665640564039457584007913129639091,1102,115792089237316195423570985008687907853269984665640564039457584007913129639089,1104,115792089237316195423570985008687907853269984665640564039457584007913129639087,1106,115792089237316195423570985008687907853269984665640564039457584007913129639085,1108,115792089237316195423570985008687907853269984665640564039457584007913129639083,1110,115792089237316195423570985008687907853269984665640564039457584007913129639081,1112,115792089237316195423570985008687907853269984665640564039457584007913129639079,1114,115792089237316195423570985008687907853269984665640564039457584007913129639077,1116,115792089237316195423570985008687907853269984665640564039457584007913129639075,1118,115792089237316195423570985008687907853269984665640564039457584007913129639073,1120,115792089237316195423570985008687907853269984665640564039457584007913129639071,1122,115792089237316195423570985008687907853269984665640564039457584007913129639069,1124,115792089237316195423570985008687907853269984665640564039457584007913129639067,1126,115792089237316195423570985008687907853269984665640564039457584007913129639065,1128,115792089237316195423570985008687907853269984665640564039457584007913129639063,1130,115792089237316195423570985008687907853269984665640564039457584007913129639061,1132,115792089237316195423570985008687907853269984665640564039457584007913129639059,1134,115792089237316195423570985008687907853269984665640564039457584007913129639057,1136,115792089237316195423570985008687907853269984665640564039457584007913129639055,1138,115792089237316195423570985008687907853269984665640564039457584007913129639053,1140,115792089237316195423570985008687907853269984665640564039457584007913129639051,1142,115792089237316195423570985008687907853269984665640564039457584007913129639049,1144,115792089237316195423570985008687907853269984665640564039457584007913129639047,1146,115792089237316195423570985008687907853269984665640564039457584007913129639045,1148,115792089237316195423570985008687907853269984665640564039457584007913129639043,1150,115792089237316195423570985008687907853269984665640564039457584007913129639041,1152,115792089237316195423570985008687907853269984665640564039457584007913129639039,1154,115792089237316195423570985008687907853269984665640564039457584007913129639037,1156,115792089237316195423570985008687907853269984665640564039457584007913129639035,1158,115792089237316195423570985008687907853269984665640564039457584007913129639033,1160,115792089237316195423570985008687907853269984665640564039457584007913129639031,1162,115792089237316195423570985008687907853269984665640564039457584007913129639029,1164,115792089237316195423570985008687907853269984665640564039457584007913129639027,1166,115792089237316195423570985008687907853269984665640564039457584007913129639025,1168,115792089237316195423570985008687907853269984665640564039457584007913129639023,1170,115792089237316195423570985008687907853269984665640564039457584007913129639021,1172,115792089237316195423570985008687907853269984665640564039457584007913129639019,1174,115792089237316195423570985008687907853269984665640564039457584007913129639017,1176,115792089237316195423570985008687907853269984665640564039457584007913129639015,1178,115792089237316195423570985008687907853269984665640564039457584007913129639013,1180,115792089237316195423570985008687907853269984665640564039457584007913129639011,1182,115792089237316195423570985008687907853269984665640564039457584007913129639009,1184,115792089237316195423570985008687907853269984665640564039457584007913129639007,1186,115792089237316195423570985008687907853269984665640564039457584007913129639005,1188,115792089237316195423570985008687907853269984665640564039457584007913129639003,1190,115792089237316195423570985008687907853269984665640564039457584007913129639001,1192,115792089237316195423570985008687907853269984665640564039457584007913129638999,1194,115792089237316195423570985008687907853269984665640564039457584007913129638997,1196,115792089237316195423570985008687907853269984665640564039457584007913129638995,1198,115792089237316195423570985008687907853269984665640564039457584007913129638993,1200,115792089237316195423570985008687907853269984665640564039457584007913129638991,1202,115792089237316195423570985008687907853269984665640564039457584007913129638989,1204,115792089237316195423570985008687907853269984665640564039457584007913129638987,1206,115792089237316195423570985008687907853269984665640564039457584007913129638985,1208,115792089237316195423570985008687907853269984665640564039457584007913129638983,1210,115792089237316195423570985008687907853269984665640564039457584007913129638981,1212,115792089237316195423570985008687907853269984665640564039457584007913129638979,1214,115792089237316195423570985008687907853269984665640564039457584007913129638977,1216,115792089237316195423570985008687907853269984665640564039457584007913129638975,1218,115792089237316195423570985008687907853269984665640564039457584007913129638973,1220,115792089237316195423570985008687907853269984665640564039457584007913129638971,1222,115792089237316195423570985008687907853269984665640564039457584007913129638969,1224,115792089237316195423570985008687907853269984665640564039457584007913129638967,1226,115792089237316195423570985008687907853269984665640564039457584007913129638965,1228,115792089237316195423570985008687907853269984665640564039457584007913129638963,1230,115792089237316195423570985008687907853269984665640564039457584007913129638961,1232,115792089237316195423570985008687907853269984665640564039457584007913129638959,1234,115792089237316195423570985008687907853269984665640564039457584007913129638957,1236,115792089237316195423570985008687907853269984665640564039457584007913129638955,1238,115792089237316195423570985008687907853269984665640564039457584007913129638953,1240,115792089237316195423570985008687907853269984665640564039457584007913129638951,1242,115792089237316195423570985008687907853269984665640564039457584007913129638949,1244,115792089237316195423570985008687907853269984665640564039457584007913129638947,1246,115792089237316195423570985008687907853269984665640564039457584007913129638945,1248,115792089237316195423570985008687907853269984665640564039457584007913129638943,1250,115792089237316195423570985008687907853269984665640564039457584007913129638941,1252,115792089237316195423570985008687907853269984665640564039457584007913129638939,1254,115792089237316195423570985008687907853269984665640564039457584007913129638937,1256,115792089237316195423570985008687907853269984665640564039457584007913129638935,1258,115792089237316195423570985008687907853269984665640564039457584007913129638933,1260,115792089237316195423570985008687907853269984665640564039457584007913129638931,1262,115792089237316195423570985008687907853269984665640564039457584007913129638929,1264,115792089237316195423570985008687907853269984665640564039457584007913129638927,1266,115792089237316195423570985008687907853269984665640564039457584007913129638925,1268,115792089237316195423570985008687907853269984665640564039457584007913129638923,1270,115792089237316195423570985008687907853269984665640564039457584007913129638921,1272,115792089237316195423570985008687907853269984665640564039457584007913129638919,1274,115792089237316195423570985008687907853269984665640564039457584007913129638917,1276,115792089237316195423570985008687907853269984665640564039457584007913129638915,1278,115792089237316195423570985008687907853269984665640564039457584007913129638913], ⟨101,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨4, [115792089237316195423570985008687907853269984665640564039457584007913129639895,115792089237316195423570985008687907853269984665640564039457584007913129639935,258,115792089237316195423570985008687907853269984665640564039457584007913129639933,260,115792089237316195423570985008687907853269984665640564039457584007913129639931,262,115792089237316195423570985008687907853269984665640564039457584007913129639929,264,115792089237316195423570985008687907853269984665640564039457584007913129639927,266,115792089237316195423570985008687907853269984665640564039457584007913129639925,268,115792089237316195423570985008687907853269984665640564039457584007913129639923,270,115792089237316195423570985008687907853269984665640564039457584007913129639921,272,115792089237316195423570985008687907853269984665640564039457584007913129639919,274,115792089237316195423570985008687907853269984665640564039457584007913129639917,276,115792089237316195423570985008687907853269984665640564039457584007913129639915,278,115792089237316195423570985008687907853269984665640564039457584007913129639913,280,115792089237316195423570985008687907853269984665640564039457584007913129639911,282,115792089237316195423570985008687907853269984665640564039457584007913129639909,284,115792089237316195423570985008687907853269984665640564039457584007913129639907,286,115792089237316195423570985008687907853269984665640564039457584007913129639905,288,115792089237316195423570985008687907853269984665640564039457584007913129639903,290,115792089237316195423570985008687907853269984665640564039457584007913129639901,292,115792089237316195423570985008687907853269984665640564039457584007913129639899,294,115792089237316195423570985008687907853269984665640564039457584007913129639897,296,115792089237316195423570985008687907853269984665640564039457584007913129639895,298,115792089237316195423570985008687907853269984665640564039457584007913129639893,300,115792089237316195423570985008687907853269984665640564039457584007913129639891,302,115792089237316195423570985008687907853269984665640564039457584007913129639889,304,115792089237316195423570985008687907853269984665640564039457584007913129639887,306,115792089237316195423570985008687907853269984665640564039457584007913129639885,308,115792089237316195423570985008687907853269984665640564039457584007913129639883,310,115792089237316195423570985008687907853269984665640564039457584007913129639881,312,115792089237316195423570985008687907853269984665640564039457584007913129639879,314,115792089237316195423570985008687907853269984665640564039457584007913129639877,316,115792089237316195423570985008687907853269984665640564039457584007913129639875,318,115792089237316195423570985008687907853269984665640564039457584007913129639873,320,115792089237316195423570985008687907853269984665640564039457584007913129639871,322,115792089237316195423570985008687907853269984665640564039457584007913129639869,324,115792089237316195423570985008687907853269984665640564039457584007913129639867,326,115792089237316195423570985008687907853269984665640564039457584007913129639865,328,115792089237316195423570985008687907853269984665640564039457584007913129639863,330,115792089237316195423570985008687907853269984665640564039457584007913129639861,332,115792089237316195423570985008687907853269984665640564039457584007913129639859,334,115792089237316195423570985008687907853269984665640564039457584007913129639857,336,115792089237316195423570985008687907853269984665640564039457584007913129639855,338,115792089237316195423570985008687907853269984665640564039457584007913129639853,340,115792089237316195423570985008687907853269984665640564039457584007913129639851,342,115792089237316195423570985008687907853269984665640564039457584007913129639849,344,115792089237316195423570985008687907853269984665640564039457584007913129639847,346,115792089237316195423570985008687907853269984665640564039457584007913129639845,348,115792089237316195423570985008687907853269984665640564039457584007913129639843,350,115792089237316195423570985008687907853269984665640564039457584007913129639841,352,115792089237316195423570985008687907853269984665640564039457584007913129639839,354,115792089237316195423570985008687907853269984665640564039457584007913129639837,356,115792089237316195423570985008687907853269984665640564039457584007913129639835,358,115792089237316195423570985008687907853269984665640564039457584007913129639833,360,115792089237316195423570985008687907853269984665640564039457584007913129639831,362,115792089237316195423570985008687907853269984665640564039457584007913129639829,364,115792089237316195423570985008687907853269984665640564039457584007913129639827,366,115792089237316195423570985008687907853269984665640564039457584007913129639825,368,115792089237316195423570985008687907853269984665640564039457584007913129639823,370,115792089237316195423570985008687907853269984665640564039457584007913129639821,372,115792089237316195423570985008687907853269984665640564039457584007913129639819,374,115792089237316195423570985008687907853269984665640564039457584007913129639817,376,115792089237316195423570985008687907853269984665640564039457584007913129639815,378,115792089237316195423570985008687907853269984665640564039457584007913129639813,380,115792089237316195423570985008687907853269984665640564039457584007913129639811,382,115792089237316195423570985008687907853269984665640564039457584007913129639809,384,115792089237316195423570985008687907853269984665640564039457584007913129639807,386,115792089237316195423570985008687907853269984665640564039457584007913129639805,388,115792089237316195423570985008687907853269984665640564039457584007913129639803,390,115792089237316195423570985008687907853269984665640564039457584007913129639801,392,115792089237316195423570985008687907853269984665640564039457584007913129639799,394,115792089237316195423570985008687907853269984665640564039457584007913129639797,396,115792089237316195423570985008687907853269984665640564039457584007913129639795,398,115792089237316195423570985008687907853269984665640564039457584007913129639793,400,115792089237316195423570985008687907853269984665640564039457584007913129639791,402,115792089237316195423570985008687907853269984665640564039457584007913129639789,404,115792089237316195423570985008687907853269984665640564039457584007913129639787,406,115792089237316195423570985008687907853269984665640564039457584007913129639785,408,115792089237316195423570985008687907853269984665640564039457584007913129639783,410,115792089237316195423570985008687907853269984665640564039457584007913129639781,412,115792089237316195423570985008687907853269984665640564039457584007913129639779,414,115792089237316195423570985008687907853269984665640564039457584007913129639777,416,115792089237316195423570985008687907853269984665640564039457584007913129639775,418,115792089237316195423570985008687907853269984665640564039457584007913129639773,420,115792089237316195423570985008687907853269984665640564039457584007913129639771,422,115792089237316195423570985008687907853269984665640564039457584007913129639769,424,115792089237316195423570985008687907853269984665640564039457584007913129639767,426,115792089237316195423570985008687907853269984665640564039457584007913129639765,428,115792089237316195423570985008687907853269984665640564039457584007913129639763,430,115792089237316195423570985008687907853269984665640564039457584007913129639761,432,115792089237316195423570985008687907853269984665640564039457584007913129639759,434,115792089237316195423570985008687907853269984665640564039457584007913129639757,436,115792089237316195423570985008687907853269984665640564039457584007913129639755,438,115792089237316195423570985008687907853269984665640564039457584007913129639753,440,115792089237316195423570985008687907853269984665640564039457584007913129639751,442,115792089237316195423570985008687907853269984665640564039457584007913129639749,444,115792089237316195423570985008687907853269984665640564039457584007913129639747,446,115792089237316195423570985008687907853269984665640564039457584007913129639745,448,115792089237316195423570985008687907853269984665640564039457584007913129639743,450,115792089237316195423570985008687907853269984665640564039457584007913129639741,452,115792089237316195423570985008687907853269984665640564039457584007913129639739,454,115792089237316195423570985008687907853269984665640564039457584007913129639737,456,115792089237316195423570985008687907853269984665640564039457584007913129639735,458,115792089237316195423570985008687907853269984665640564039457584007913129639733,460,115792089237316195423570985008687907853269984665640564039457584007913129639731,462,115792089237316195423570985008687907853269984665640564039457584007913129639729,464,115792089237316195423570985008687907853269984665640564039457584007913129639727,466,115792089237316195423570985008687907853269984665640564039457584007913129639725,468,115792089237316195423570985008687907853269984665640564039457584007913129639723,470,115792089237316195423570985008687907853269984665640564039457584007913129639721,472,115792089237316195423570985008687907853269984665640564039457584007913129639719,474,115792089237316195423570985008687907853269984665640564039457584007913129639717,476,115792089237316195423570985008687907853269984665640564039457584007913129639715,478,115792089237316195423570985008687907853269984665640564039457584007913129639713,480,115792089237316195423570985008687907853269984665640564039457584007913129639711,482,115792089237316195423570985008687907853269984665640564039457584007913129639709,484,115792089237316195423570985008687907853269984665640564039457584007913129639707,486,115792089237316195423570985008687907853269984665640564039457584007913129639705,488,115792089237316195423570985008687907853269984665640564039457584007913129639703,490,115792089237316195423570985008687907853269984665640564039457584007913129639701,492,115792089237316195423570985008687907853269984665640564039457584007913129639699,494,115792089237316195423570985008687907853269984665640564039457584007913129639697,496,115792089237316195423570985008687907853269984665640564039457584007913129639695,498,115792089237316195423570985008687907853269984665640564039457584007913129639693,500,115792089237316195423570985008687907853269984665640564039457584007913129639691,502,115792089237316195423570985008687907853269984665640564039457584007913129639689,504,115792089237316195423570985008687907853269984665640564039457584007913129639687,506,115792089237316195423570985008687907853269984665640564039457584007913129639685,508,115792089237316195423570985008687907853269984665640564039457584007913129639683,510,115792089237316195423570985008687907853269984665640564039457584007913129639681,512,115792089237316195423570985008687907853269984665640564039457584007913129639679,514,115792089237316195423570985008687907853269984665640564039457584007913129639677,516,115792089237316195423570985008687907853269984665640564039457584007913129639675,518,115792089237316195423570985008687907853269984665640564039457584007913129639673,520,115792089237316195423570985008687907853269984665640564039457584007913129639671,522,115792089237316195423570985008687907853269984665640564039457584007913129639669,524,115792089237316195423570985008687907853269984665640564039457584007913129639667,526,115792089237316195423570985008687907853269984665640564039457584007913129639665,528,115792089237316195423570985008687907853269984665640564039457584007913129639663,530,115792089237316195423570985008687907853269984665640564039457584007913129639661,532,115792089237316195423570985008687907853269984665640564039457584007913129639659,534,115792089237316195423570985008687907853269984665640564039457584007913129639657,536,115792089237316195423570985008687907853269984665640564039457584007913129639655,538,115792089237316195423570985008687907853269984665640564039457584007913129639653,540,115792089237316195423570985008687907853269984665640564039457584007913129639651,542,115792089237316195423570985008687907853269984665640564039457584007913129639649,544,115792089237316195423570985008687907853269984665640564039457584007913129639647,546,115792089237316195423570985008687907853269984665640564039457584007913129639645,548,115792089237316195423570985008687907853269984665640564039457584007913129639643,550,115792089237316195423570985008687907853269984665640564039457584007913129639641,552,115792089237316195423570985008687907853269984665640564039457584007913129639639,554,115792089237316195423570985008687907853269984665640564039457584007913129639637,556,115792089237316195423570985008687907853269984665640564039457584007913129639635,558,115792089237316195423570985008687907853269984665640564039457584007913129639633,560,115792089237316195423570985008687907853269984665640564039457584007913129639631,562,115792089237316195423570985008687907853269984665640564039457584007913129639629,564,115792089237316195423570985008687907853269984665640564039457584007913129639627,566,115792089237316195423570985008687907853269984665640564039457584007913129639625,568,115792089237316195423570985008687907853269984665640564039457584007913129639623,570,115792089237316195423570985008687907853269984665640564039457584007913129639621,572,115792089237316195423570985008687907853269984665640564039457584007913129639619,574,115792089237316195423570985008687907853269984665640564039457584007913129639617,576,115792089237316195423570985008687907853269984665640564039457584007913129639615,578,115792089237316195423570985008687907853269984665640564039457584007913129639613,580,115792089237316195423570985008687907853269984665640564039457584007913129639611,582,115792089237316195423570985008687907853269984665640564039457584007913129639609,584,115792089237316195423570985008687907853269984665640564039457584007913129639607,586,115792089237316195423570985008687907853269984665640564039457584007913129639605,588,115792089237316195423570985008687907853269984665640564039457584007913129639603,590,115792089237316195423570985008687907853269984665640564039457584007913129639601,592,115792089237316195423570985008687907853269984665640564039457584007913129639599,594,115792089237316195423570985008687907853269984665640564039457584007913129639597,596,115792089237316195423570985008687907853269984665640564039457584007913129639595,598,115792089237316195423570985008687907853269984665640564039457584007913129639593,600,115792089237316195423570985008687907853269984665640564039457584007913129639591,602,115792089237316195423570985008687907853269984665640564039457584007913129639589,604,115792089237316195423570985008687907853269984665640564039457584007913129639587,606,115792089237316195423570985008687907853269984665640564039457584007913129639585,608,115792089237316195423570985008687907853269984665640564039457584007913129639583,610,115792089237316195423570985008687907853269984665640564039457584007913129639581,612,115792089237316195423570985008687907853269984665640564039457584007913129639579,614,115792089237316195423570985008687907853269984665640564039457584007913129639577,616,115792089237316195423570985008687907853269984665640564039457584007913129639575,618,115792089237316195423570985008687907853269984665640564039457584007913129639573,620,115792089237316195423570985008687907853269984665640564039457584007913129639571,622,115792089237316195423570985008687907853269984665640564039457584007913129639569,624,115792089237316195423570985008687907853269984665640564039457584007913129639567,626,115792089237316195423570985008687907853269984665640564039457584007913129639565,628,115792089237316195423570985008687907853269984665640564039457584007913129639563,630,115792089237316195423570985008687907853269984665640564039457584007913129639561,632,115792089237316195423570985008687907853269984665640564039457584007913129639559,634,115792089237316195423570985008687907853269984665640564039457584007913129639557,636,115792089237316195423570985008687907853269984665640564039457584007913129639555,638,115792089237316195423570985008687907853269984665640564039457584007913129639553,640,115792089237316195423570985008687907853269984665640564039457584007913129639551,642,115792089237316195423570985008687907853269984665640564039457584007913129639549,644,115792089237316195423570985008687907853269984665640564039457584007913129639547,646,115792089237316195423570985008687907853269984665640564039457584007913129639545,648,115792089237316195423570985008687907853269984665640564039457584007913129639543,650,115792089237316195423570985008687907853269984665640564039457584007913129639541,652,115792089237316195423570985008687907853269984665640564039457584007913129639539,654,115792089237316195423570985008687907853269984665640564039457584007913129639537,656,115792089237316195423570985008687907853269984665640564039457584007913129639535,658,115792089237316195423570985008687907853269984665640564039457584007913129639533,660,115792089237316195423570985008687907853269984665640564039457584007913129639531,662,115792089237316195423570985008687907853269984665640564039457584007913129639529,664,115792089237316195423570985008687907853269984665640564039457584007913129639527,666,115792089237316195423570985008687907853269984665640564039457584007913129639525,668,115792089237316195423570985008687907853269984665640564039457584007913129639523,670,115792089237316195423570985008687907853269984665640564039457584007913129639521,672,115792089237316195423570985008687907853269984665640564039457584007913129639519,674,115792089237316195423570985008687907853269984665640564039457584007913129639517,676,115792089237316195423570985008687907853269984665640564039457584007913129639515,678,115792089237316195423570985008687907853269984665640564039457584007913129639513,680,115792089237316195423570985008687907853269984665640564039457584007913129639511,682,115792089237316195423570985008687907853269984665640564039457584007913129639509,684,115792089237316195423570985008687907853269984665640564039457584007913129639507,686,115792089237316195423570985008687907853269984665640564039457584007913129639505,688,115792089237316195423570985008687907853269984665640564039457584007913129639503,690,115792089237316195423570985008687907853269984665640564039457584007913129639501,692,115792089237316195423570985008687907853269984665640564039457584007913129639499,694,115792089237316195423570985008687907853269984665640564039457584007913129639497,696,115792089237316195423570985008687907853269984665640564039457584007913129639495,698,115792089237316195423570985008687907853269984665640564039457584007913129639493,700,115792089237316195423570985008687907853269984665640564039457584007913129639491,702,115792089237316195423570985008687907853269984665640564039457584007913129639489,704,115792089237316195423570985008687907853269984665640564039457584007913129639487,706,115792089237316195423570985008687907853269984665640564039457584007913129639485,708,115792089237316195423570985008687907853269984665640564039457584007913129639483,710,115792089237316195423570985008687907853269984665640564039457584007913129639481,712,115792089237316195423570985008687907853269984665640564039457584007913129639479,714,115792089237316195423570985008687907853269984665640564039457584007913129639477,716,115792089237316195423570985008687907853269984665640564039457584007913129639475,718,115792089237316195423570985008687907853269984665640564039457584007913129639473,720,115792089237316195423570985008687907853269984665640564039457584007913129639471,722,115792089237316195423570985008687907853269984665640564039457584007913129639469,724,115792089237316195423570985008687907853269984665640564039457584007913129639467,726,115792089237316195423570985008687907853269984665640564039457584007913129639465,728,115792089237316195423570985008687907853269984665640564039457584007913129639463,730,115792089237316195423570985008687907853269984665640564039457584007913129639461,732,115792089237316195423570985008687907853269984665640564039457584007913129639459,734,115792089237316195423570985008687907853269984665640564039457584007913129639457,736,115792089237316195423570985008687907853269984665640564039457584007913129639455,738,115792089237316195423570985008687907853269984665640564039457584007913129639453,740,115792089237316195423570985008687907853269984665640564039457584007913129639451,742,115792089237316195423570985008687907853269984665640564039457584007913129639449,744,115792089237316195423570985008687907853269984665640564039457584007913129639447,746,115792089237316195423570985008687907853269984665640564039457584007913129639445,748,115792089237316195423570985008687907853269984665640564039457584007913129639443,750,115792089237316195423570985008687907853269984665640564039457584007913129639441,752,115792089237316195423570985008687907853269984665640564039457584007913129639439,754,115792089237316195423570985008687907853269984665640564039457584007913129639437,756,115792089237316195423570985008687907853269984665640564039457584007913129639435,758,115792089237316195423570985008687907853269984665640564039457584007913129639433,760,115792089237316195423570985008687907853269984665640564039457584007913129639431,762,115792089237316195423570985008687907853269984665640564039457584007913129639429,764,115792089237316195423570985008687907853269984665640564039457584007913129639427,766,115792089237316195423570985008687907853269984665640564039457584007913129639425,768,115792089237316195423570985008687907853269984665640564039457584007913129639423,770,115792089237316195423570985008687907853269984665640564039457584007913129639421,772,115792089237316195423570985008687907853269984665640564039457584007913129639419,774,115792089237316195423570985008687907853269984665640564039457584007913129639417,776,115792089237316195423570985008687907853269984665640564039457584007913129639415,778,115792089237316195423570985008687907853269984665640564039457584007913129639413,780,115792089237316195423570985008687907853269984665640564039457584007913129639411,782,115792089237316195423570985008687907853269984665640564039457584007913129639409,784,115792089237316195423570985008687907853269984665640564039457584007913129639407,786,115792089237316195423570985008687907853269984665640564039457584007913129639405,788,115792089237316195423570985008687907853269984665640564039457584007913129639403,790,115792089237316195423570985008687907853269984665640564039457584007913129639401,792,115792089237316195423570985008687907853269984665640564039457584007913129639399,794,115792089237316195423570985008687907853269984665640564039457584007913129639397,796,115792089237316195423570985008687907853269984665640564039457584007913129639395,798,115792089237316195423570985008687907853269984665640564039457584007913129639393,800,115792089237316195423570985008687907853269984665640564039457584007913129639391,802,115792089237316195423570985008687907853269984665640564039457584007913129639389,804,115792089237316195423570985008687907853269984665640564039457584007913129639387,806,115792089237316195423570985008687907853269984665640564039457584007913129639385,808,115792089237316195423570985008687907853269984665640564039457584007913129639383,810,115792089237316195423570985008687907853269984665640564039457584007913129639381,812,115792089237316195423570985008687907853269984665640564039457584007913129639379,814,115792089237316195423570985008687907853269984665640564039457584007913129639377,816,115792089237316195423570985008687907853269984665640564039457584007913129639375,818,115792089237316195423570985008687907853269984665640564039457584007913129639373,820,115792089237316195423570985008687907853269984665640564039457584007913129639371,822,115792089237316195423570985008687907853269984665640564039457584007913129639369,824,115792089237316195423570985008687907853269984665640564039457584007913129639367,826,115792089237316195423570985008687907853269984665640564039457584007913129639365,828,115792089237316195423570985008687907853269984665640564039457584007913129639363,830,115792089237316195423570985008687907853269984665640564039457584007913129639361,832,115792089237316195423570985008687907853269984665640564039457584007913129639359,834,115792089237316195423570985008687907853269984665640564039457584007913129639357,836,115792089237316195423570985008687907853269984665640564039457584007913129639355,838,115792089237316195423570985008687907853269984665640564039457584007913129639353,840,115792089237316195423570985008687907853269984665640564039457584007913129639351,842,115792089237316195423570985008687907853269984665640564039457584007913129639349,844,115792089237316195423570985008687907853269984665640564039457584007913129639347,846,115792089237316195423570985008687907853269984665640564039457584007913129639345,848,115792089237316195423570985008687907853269984665640564039457584007913129639343,850,115792089237316195423570985008687907853269984665640564039457584007913129639341,852,115792089237316195423570985008687907853269984665640564039457584007913129639339,854,115792089237316195423570985008687907853269984665640564039457584007913129639337,856,115792089237316195423570985008687907853269984665640564039457584007913129639335,858,115792089237316195423570985008687907853269984665640564039457584007913129639333,860,115792089237316195423570985008687907853269984665640564039457584007913129639331,862,115792089237316195423570985008687907853269984665640564039457584007913129639329,864,115792089237316195423570985008687907853269984665640564039457584007913129639327,866,115792089237316195423570985008687907853269984665640564039457584007913129639325,868,115792089237316195423570985008687907853269984665640564039457584007913129639323,870,115792089237316195423570985008687907853269984665640564039457584007913129639321,872,115792089237316195423570985008687907853269984665640564039457584007913129639319,874,115792089237316195423570985008687907853269984665640564039457584007913129639317,876,115792089237316195423570985008687907853269984665640564039457584007913129639315,878,115792089237316195423570985008687907853269984665640564039457584007913129639313,880,115792089237316195423570985008687907853269984665640564039457584007913129639311,882,115792089237316195423570985008687907853269984665640564039457584007913129639309,884,115792089237316195423570985008687907853269984665640564039457584007913129639307,886,115792089237316195423570985008687907853269984665640564039457584007913129639305,888,115792089237316195423570985008687907853269984665640564039457584007913129639303,890,115792089237316195423570985008687907853269984665640564039457584007913129639301,892,115792089237316195423570985008687907853269984665640564039457584007913129639299,894,115792089237316195423570985008687907853269984665640564039457584007913129639297,896,115792089237316195423570985008687907853269984665640564039457584007913129639295,898,115792089237316195423570985008687907853269984665640564039457584007913129639293,900,115792089237316195423570985008687907853269984665640564039457584007913129639291,902,115792089237316195423570985008687907853269984665640564039457584007913129639289,904,115792089237316195423570985008687907853269984665640564039457584007913129639287,906,115792089237316195423570985008687907853269984665640564039457584007913129639285,908,115792089237316195423570985008687907853269984665640564039457584007913129639283,910,115792089237316195423570985008687907853269984665640564039457584007913129639281,912,115792089237316195423570985008687907853269984665640564039457584007913129639279,914,115792089237316195423570985008687907853269984665640564039457584007913129639277,916,115792089237316195423570985008687907853269984665640564039457584007913129639275,918,115792089237316195423570985008687907853269984665640564039457584007913129639273,920,115792089237316195423570985008687907853269984665640564039457584007913129639271,922,115792089237316195423570985008687907853269984665640564039457584007913129639269,924,115792089237316195423570985008687907853269984665640564039457584007913129639267,926,115792089237316195423570985008687907853269984665640564039457584007913129639265,928,115792089237316195423570985008687907853269984665640564039457584007913129639263,930,115792089237316195423570985008687907853269984665640564039457584007913129639261,932,115792089237316195423570985008687907853269984665640564039457584007913129639259,934,115792089237316195423570985008687907853269984665640564039457584007913129639257,936,115792089237316195423570985008687907853269984665640564039457584007913129639255,938,115792089237316195423570985008687907853269984665640564039457584007913129639253,940,115792089237316195423570985008687907853269984665640564039457584007913129639251,942,115792089237316195423570985008687907853269984665640564039457584007913129639249,944,115792089237316195423570985008687907853269984665640564039457584007913129639247,946,115792089237316195423570985008687907853269984665640564039457584007913129639245,948,115792089237316195423570985008687907853269984665640564039457584007913129639243,950,115792089237316195423570985008687907853269984665640564039457584007913129639241,952,115792089237316195423570985008687907853269984665640564039457584007913129639239,954,115792089237316195423570985008687907853269984665640564039457584007913129639237,956,115792089237316195423570985008687907853269984665640564039457584007913129639235,958,115792089237316195423570985008687907853269984665640564039457584007913129639233,960,115792089237316195423570985008687907853269984665640564039457584007913129639231,962,115792089237316195423570985008687907853269984665640564039457584007913129639229,964,115792089237316195423570985008687907853269984665640564039457584007913129639227,966,115792089237316195423570985008687907853269984665640564039457584007913129639225,968,115792089237316195423570985008687907853269984665640564039457584007913129639223,970,115792089237316195423570985008687907853269984665640564039457584007913129639221,972,115792089237316195423570985008687907853269984665640564039457584007913129639219,974,115792089237316195423570985008687907853269984665640564039457584007913129639217,976,115792089237316195423570985008687907853269984665640564039457584007913129639215,978,115792089237316195423570985008687907853269984665640564039457584007913129639213,980,115792089237316195423570985008687907853269984665640564039457584007913129639211,982,115792089237316195423570985008687907853269984665640564039457584007913129639209,984,115792089237316195423570985008687907853269984665640564039457584007913129639207,986,115792089237316195423570985008687907853269984665640564039457584007913129639205,988,115792089237316195423570985008687907853269984665640564039457584007913129639203,990,115792089237316195423570985008687907853269984665640564039457584007913129639201,992,115792089237316195423570985008687907853269984665640564039457584007913129639199,994,115792089237316195423570985008687907853269984665640564039457584007913129639197,996,115792089237316195423570985008687907853269984665640564039457584007913129639195,998,115792089237316195423570985008687907853269984665640564039457584007913129639193,1000,115792089237316195423570985008687907853269984665640564039457584007913129639191,1002,115792089237316195423570985008687907853269984665640564039457584007913129639189,1004,115792089237316195423570985008687907853269984665640564039457584007913129639187,1006,115792089237316195423570985008687907853269984665640564039457584007913129639185,1008,115792089237316195423570985008687907853269984665640564039457584007913129639183,1010,115792089237316195423570985008687907853269984665640564039457584007913129639181,1012,115792089237316195423570985008687907853269984665640564039457584007913129639179,1014,115792089237316195423570985008687907853269984665640564039457584007913129639177,1016,115792089237316195423570985008687907853269984665640564039457584007913129639175,1018,115792089237316195423570985008687907853269984665640564039457584007913129639173,1020,115792089237316195423570985008687907853269984665640564039457584007913129639171,1022,115792089237316195423570985008687907853269984665640564039457584007913129639169,1024,115792089237316195423570985008687907853269984665640564039457584007913129639167,1026,115792089237316195423570985008687907853269984665640564039457584007913129639165,1028,115792089237316195423570985008687907853269984665640564039457584007913129639163,1030,115792089237316195423570985008687907853269984665640564039457584007913129639161,1032,115792089237316195423570985008687907853269984665640564039457584007913129639159,1034,115792089237316195423570985008687907853269984665640564039457584007913129639157,1036,115792089237316195423570985008687907853269984665640564039457584007913129639155,1038,115792089237316195423570985008687907853269984665640564039457584007913129639153,1040,115792089237316195423570985008687907853269984665640564039457584007913129639151,1042,115792089237316195423570985008687907853269984665640564039457584007913129639149,1044,115792089237316195423570985008687907853269984665640564039457584007913129639147,1046,115792089237316195423570985008687907853269984665640564039457584007913129639145,1048,115792089237316195423570985008687907853269984665640564039457584007913129639143,1050,115792089237316195423570985008687907853269984665640564039457584007913129639141,1052,115792089237316195423570985008687907853269984665640564039457584007913129639139,1054,115792089237316195423570985008687907853269984665640564039457584007913129639137,1056,115792089237316195423570985008687907853269984665640564039457584007913129639135,1058,115792089237316195423570985008687907853269984665640564039457584007913129639133,1060,115792089237316195423570985008687907853269984665640564039457584007913129639131,1062,115792089237316195423570985008687907853269984665640564039457584007913129639129,1064,115792089237316195423570985008687907853269984665640564039457584007913129639127,1066,115792089237316195423570985008687907853269984665640564039457584007913129639125,1068,115792089237316195423570985008687907853269984665640564039457584007913129639123,1070,115792089237316195423570985008687907853269984665640564039457584007913129639121,1072,115792089237316195423570985008687907853269984665640564039457584007913129639119,1074,115792089237316195423570985008687907853269984665640564039457584007913129639117,1076,115792089237316195423570985008687907853269984665640564039457584007913129639115,1078,115792089237316195423570985008687907853269984665640564039457584007913129639113,1080,115792089237316195423570985008687907853269984665640564039457584007913129639111,1082,115792089237316195423570985008687907853269984665640564039457584007913129639109,1084,115792089237316195423570985008687907853269984665640564039457584007913129639107,1086,115792089237316195423570985008687907853269984665640564039457584007913129639105,1088,115792089237316195423570985008687907853269984665640564039457584007913129639103,1090,115792089237316195423570985008687907853269984665640564039457584007913129639101,1092,115792089237316195423570985008687907853269984665640564039457584007913129639099,1094,115792089237316195423570985008687907853269984665640564039457584007913129639097,1096,115792089237316195423570985008687907853269984665640564039457584007913129639095,1098,115792089237316195423570985008687907853269984665640564039457584007913129639093,1100,115792089237316195423570985008687907853269984665640564039457584007913129639091,1102,115792089237316195423570985008687907853269984665640564039457584007913129639089,1104,115792089237316195423570985008687907853269984665640564039457584007913129639087,1106,115792089237316195423570985008687907853269984665640564039457584007913129639085,1108,115792089237316195423570985008687907853269984665640564039457584007913129639083,1110,115792089237316195423570985008687907853269984665640564039457584007913129639081,1112,115792089237316195423570985008687907853269984665640564039457584007913129639079,1114,115792089237316195423570985008687907853269984665640564039457584007913129639077,1116,115792089237316195423570985008687907853269984665640564039457584007913129639075,1118,115792089237316195423570985008687907853269984665640564039457584007913129639073,1120,115792089237316195423570985008687907853269984665640564039457584007913129639071,1122,115792089237316195423570985008687907853269984665640564039457584007913129639069,1124,115792089237316195423570985008687907853269984665640564039457584007913129639067,1126,115792089237316195423570985008687907853269984665640564039457584007913129639065,1128,115792089237316195423570985008687907853269984665640564039457584007913129639063,1130,115792089237316195423570985008687907853269984665640564039457584007913129639061,1132,115792089237316195423570985008687907853269984665640564039457584007913129639059,1134,115792089237316195423570985008687907853269984665640564039457584007913129639057,1136,115792089237316195423570985008687907853269984665640564039457584007913129639055,1138,115792089237316195423570985008687907853269984665640564039457584007913129639053,1140,115792089237316195423570985008687907853269984665640564039457584007913129639051,1142,115792089237316195423570985008687907853269984665640564039457584007913129639049,1144,115792089237316195423570985008687907853269984665640564039457584007913129639047,1146,115792089237316195423570985008687907853269984665640564039457584007913129639045,1148,115792089237316195423570985008687907853269984665640564039457584007913129639043,1150,115792089237316195423570985008687907853269984665640564039457584007913129639041,1152,115792089237316195423570985008687907853269984665640564039457584007913129639039,1154,115792089237316195423570985008687907853269984665640564039457584007913129639037,1156,115792089237316195423570985008687907853269984665640564039457584007913129639035,1158,115792089237316195423570985008687907853269984665640564039457584007913129639033,1160,115792089237316195423570985008687907853269984665640564039457584007913129639031,1162,115792089237316195423570985008687907853269984665640564039457584007913129639029,1164,115792089237316195423570985008687907853269984665640564039457584007913129639027,1166,115792089237316195423570985008687907853269984665640564039457584007913129639025,1168,115792089237316195423570985008687907853269984665640564039457584007913129639023,1170,115792089237316195423570985008687907853269984665640564039457584007913129639021,1172,115792089237316195423570985008687907853269984665640564039457584007913129639019,1174,115792089237316195423570985008687907853269984665640564039457584007913129639017,1176,115792089237316195423570985008687907853269984665640564039457584007913129639015,1178,115792089237316195423570985008687907853269984665640564039457584007913129639013,1180,115792089237316195423570985008687907853269984665640564039457584007913129639011,1182,115792089237316195423570985008687907853269984665640564039457584007913129639009,1184,115792089237316195423570985008687907853269984665640564039457584007913129639007,1186,115792089237316195423570985008687907853269984665640564039457584007913129639005,1188,115792089237316195423570985008687907853269984665640564039457584007913129639003,1190,115792089237316195423570985008687907853269984665640564039457584007913129639001,1192,115792089237316195423570985008687907853269984665640564039457584007913129638999,1194,115792089237316195423570985008687907853269984665640564039457584007913129638997,1196,115792089237316195423570985008687907853269984665640564039457584007913129638995,1198,115792089237316195423570985008687907853269984665640564039457584007913129638993,1200,115792089237316195423570985008687907853269984665640564039457584007913129638991,1202,115792089237316195423570985008687907853269984665640564039457584007913129638989,1204,115792089237316195423570985008687907853269984665640564039457584007913129638987,1206,115792089237316195423570985008687907853269984665640564039457584007913129638985,1208,115792089237316195423570985008687907853269984665640564039457584007913129638983,1210,115792089237316195423570985008687907853269984665640564039457584007913129638981,1212,115792089237316195423570985008687907853269984665640564039457584007913129638979,1214,115792089237316195423570985008687907853269984665640564039457584007913129638977,1216,115792089237316195423570985008687907853269984665640564039457584007913129638975,1218,115792089237316195423570985008687907853269984665640564039457584007913129638973,1220,115792089237316195423570985008687907853269984665640564039457584007913129638971,1222,115792089237316195423570985008687907853269984665640564039457584007913129638969,1224,115792089237316195423570985008687907853269984665640564039457584007913129638967,1226,115792089237316195423570985008687907853269984665640564039457584007913129638965,1228,115792089237316195423570985008687907853269984665640564039457584007913129638963,1230,115792089237316195423570985008687907853269984665640564039457584007913129638961,1232,115792089237316195423570985008687907853269984665640564039457584007913129638959,1234,115792089237316195423570985008687907853269984665640564039457584007913129638957,1236,115792089237316195423570985008687907853269984665640564039457584007913129638955,1238,115792089237316195423570985008687907853269984665640564039457584007913129638953,1240,115792089237316195423570985008687907853269984665640564039457584007913129638951,1242,115792089237316195423570985008687907853269984665640564039457584007913129638949,1244,115792089237316195423570985008687907853269984665640564039457584007913129638947,1246,115792089237316195423570985008687907853269984665640564039457584007913129638945,1248,115792089237316195423570985008687907853269984665640564039457584007913129638943,1250,115792089237316195423570985008687907853269984665640564039457584007913129638941,1252,115792089237316195423570985008687907853269984665640564039457584007913129638939,1254,115792089237316195423570985008687907853269984665640564039457584007913129638937,1256,115792089237316195423570985008687907853269984665640564039457584007913129638935,1258,115792089237316195423570985008687907853269984665640564039457584007913129638933,1260,115792089237316195423570985008687907853269984665640564039457584007913129638931,1262,115792089237316195423570985008687907853269984665640564039457584007913129638929,1264,115792089237316195423570985008687907853269984665640564039457584007913129638927,1266,115792089237316195423570985008687907853269984665640564039457584007913129638925,1268,115792089237316195423570985008687907853269984665640564039457584007913129638923,1270,115792089237316195423570985008687907853269984665640564039457584007913129638921,1272,115792089237316195423570985008687907853269984665640564039457584007913129638919,1274,115792089237316195423570985008687907853269984665640564039457584007913129638917,1276,115792089237316195423570985008687907853269984665640564039457584007913129638915,1278,115792089237316195423570985008687907853269984665640564039457584007913129638913], ⟨1,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]

-- fullColdDenied
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,115792089237316195423570985008687907853269984665640564039457584007913129639935,258,115792089237316195423570985008687907853269984665640564039457584007913129639933,260,115792089237316195423570985008687907853269984665640564039457584007913129639931,262,115792089237316195423570985008687907853269984665640564039457584007913129639929,264,115792089237316195423570985008687907853269984665640564039457584007913129639927,266,115792089237316195423570985008687907853269984665640564039457584007913129639925,268,115792089237316195423570985008687907853269984665640564039457584007913129639923,270,115792089237316195423570985008687907853269984665640564039457584007913129639921,272,115792089237316195423570985008687907853269984665640564039457584007913129639919,274,115792089237316195423570985008687907853269984665640564039457584007913129639917,276,115792089237316195423570985008687907853269984665640564039457584007913129639915,278,115792089237316195423570985008687907853269984665640564039457584007913129639913,280,115792089237316195423570985008687907853269984665640564039457584007913129639911,282,115792089237316195423570985008687907853269984665640564039457584007913129639909,284,115792089237316195423570985008687907853269984665640564039457584007913129639907,286,115792089237316195423570985008687907853269984665640564039457584007913129639905,288,115792089237316195423570985008687907853269984665640564039457584007913129639903,290,115792089237316195423570985008687907853269984665640564039457584007913129639901,292,115792089237316195423570985008687907853269984665640564039457584007913129639899,294,115792089237316195423570985008687907853269984665640564039457584007913129639897,296,115792089237316195423570985008687907853269984665640564039457584007913129639895,298,115792089237316195423570985008687907853269984665640564039457584007913129639893,300,115792089237316195423570985008687907853269984665640564039457584007913129639891,302,115792089237316195423570985008687907853269984665640564039457584007913129639889,304,115792089237316195423570985008687907853269984665640564039457584007913129639887,306,115792089237316195423570985008687907853269984665640564039457584007913129639885,308,115792089237316195423570985008687907853269984665640564039457584007913129639883,310,115792089237316195423570985008687907853269984665640564039457584007913129639881,312,115792089237316195423570985008687907853269984665640564039457584007913129639879,314,115792089237316195423570985008687907853269984665640564039457584007913129639877,316,115792089237316195423570985008687907853269984665640564039457584007913129639875,318,115792089237316195423570985008687907853269984665640564039457584007913129639873,320,115792089237316195423570985008687907853269984665640564039457584007913129639871,322,115792089237316195423570985008687907853269984665640564039457584007913129639869,324,115792089237316195423570985008687907853269984665640564039457584007913129639867,326,115792089237316195423570985008687907853269984665640564039457584007913129639865,328,115792089237316195423570985008687907853269984665640564039457584007913129639863,330,115792089237316195423570985008687907853269984665640564039457584007913129639861,332,115792089237316195423570985008687907853269984665640564039457584007913129639859,334,115792089237316195423570985008687907853269984665640564039457584007913129639857,336,115792089237316195423570985008687907853269984665640564039457584007913129639855,338,115792089237316195423570985008687907853269984665640564039457584007913129639853,340,115792089237316195423570985008687907853269984665640564039457584007913129639851,342,115792089237316195423570985008687907853269984665640564039457584007913129639849,344,115792089237316195423570985008687907853269984665640564039457584007913129639847,346,115792089237316195423570985008687907853269984665640564039457584007913129639845,348,115792089237316195423570985008687907853269984665640564039457584007913129639843,350,115792089237316195423570985008687907853269984665640564039457584007913129639841,352,115792089237316195423570985008687907853269984665640564039457584007913129639839,354,115792089237316195423570985008687907853269984665640564039457584007913129639837,356,115792089237316195423570985008687907853269984665640564039457584007913129639835,358,115792089237316195423570985008687907853269984665640564039457584007913129639833,360,115792089237316195423570985008687907853269984665640564039457584007913129639831,362,115792089237316195423570985008687907853269984665640564039457584007913129639829,364,115792089237316195423570985008687907853269984665640564039457584007913129639827,366,115792089237316195423570985008687907853269984665640564039457584007913129639825,368,115792089237316195423570985008687907853269984665640564039457584007913129639823,370,115792089237316195423570985008687907853269984665640564039457584007913129639821,372,115792089237316195423570985008687907853269984665640564039457584007913129639819,374,115792089237316195423570985008687907853269984665640564039457584007913129639817,376,115792089237316195423570985008687907853269984665640564039457584007913129639815,378,115792089237316195423570985008687907853269984665640564039457584007913129639813,380,115792089237316195423570985008687907853269984665640564039457584007913129639811,382,115792089237316195423570985008687907853269984665640564039457584007913129639809,384,115792089237316195423570985008687907853269984665640564039457584007913129639807,386,115792089237316195423570985008687907853269984665640564039457584007913129639805,388,115792089237316195423570985008687907853269984665640564039457584007913129639803,390,115792089237316195423570985008687907853269984665640564039457584007913129639801,392,115792089237316195423570985008687907853269984665640564039457584007913129639799,394,115792089237316195423570985008687907853269984665640564039457584007913129639797,396,115792089237316195423570985008687907853269984665640564039457584007913129639795,398,115792089237316195423570985008687907853269984665640564039457584007913129639793,400,115792089237316195423570985008687907853269984665640564039457584007913129639791,402,115792089237316195423570985008687907853269984665640564039457584007913129639789,404,115792089237316195423570985008687907853269984665640564039457584007913129639787,406,115792089237316195423570985008687907853269984665640564039457584007913129639785,408,115792089237316195423570985008687907853269984665640564039457584007913129639783,410,115792089237316195423570985008687907853269984665640564039457584007913129639781,412,115792089237316195423570985008687907853269984665640564039457584007913129639779,414,115792089237316195423570985008687907853269984665640564039457584007913129639777,416,115792089237316195423570985008687907853269984665640564039457584007913129639775,418,115792089237316195423570985008687907853269984665640564039457584007913129639773,420,115792089237316195423570985008687907853269984665640564039457584007913129639771,422,115792089237316195423570985008687907853269984665640564039457584007913129639769,424,115792089237316195423570985008687907853269984665640564039457584007913129639767,426,115792089237316195423570985008687907853269984665640564039457584007913129639765,428,115792089237316195423570985008687907853269984665640564039457584007913129639763,430,115792089237316195423570985008687907853269984665640564039457584007913129639761,432,115792089237316195423570985008687907853269984665640564039457584007913129639759,434,115792089237316195423570985008687907853269984665640564039457584007913129639757,436,115792089237316195423570985008687907853269984665640564039457584007913129639755,438,115792089237316195423570985008687907853269984665640564039457584007913129639753,440,115792089237316195423570985008687907853269984665640564039457584007913129639751,442,115792089237316195423570985008687907853269984665640564039457584007913129639749,444,115792089237316195423570985008687907853269984665640564039457584007913129639747,446,115792089237316195423570985008687907853269984665640564039457584007913129639745,448,115792089237316195423570985008687907853269984665640564039457584007913129639743,450,115792089237316195423570985008687907853269984665640564039457584007913129639741,452,115792089237316195423570985008687907853269984665640564039457584007913129639739,454,115792089237316195423570985008687907853269984665640564039457584007913129639737,456,115792089237316195423570985008687907853269984665640564039457584007913129639735,458,115792089237316195423570985008687907853269984665640564039457584007913129639733,460,115792089237316195423570985008687907853269984665640564039457584007913129639731,462,115792089237316195423570985008687907853269984665640564039457584007913129639729,464,115792089237316195423570985008687907853269984665640564039457584007913129639727,466,115792089237316195423570985008687907853269984665640564039457584007913129639725,468,115792089237316195423570985008687907853269984665640564039457584007913129639723,470,115792089237316195423570985008687907853269984665640564039457584007913129639721,472,115792089237316195423570985008687907853269984665640564039457584007913129639719,474,115792089237316195423570985008687907853269984665640564039457584007913129639717,476,115792089237316195423570985008687907853269984665640564039457584007913129639715,478,115792089237316195423570985008687907853269984665640564039457584007913129639713,480,115792089237316195423570985008687907853269984665640564039457584007913129639711,482,115792089237316195423570985008687907853269984665640564039457584007913129639709,484,115792089237316195423570985008687907853269984665640564039457584007913129639707,486,115792089237316195423570985008687907853269984665640564039457584007913129639705,488,115792089237316195423570985008687907853269984665640564039457584007913129639703,490,115792089237316195423570985008687907853269984665640564039457584007913129639701,492,115792089237316195423570985008687907853269984665640564039457584007913129639699,494,115792089237316195423570985008687907853269984665640564039457584007913129639697,496,115792089237316195423570985008687907853269984665640564039457584007913129639695,498,115792089237316195423570985008687907853269984665640564039457584007913129639693,500,115792089237316195423570985008687907853269984665640564039457584007913129639691,502,115792089237316195423570985008687907853269984665640564039457584007913129639689,504,115792089237316195423570985008687907853269984665640564039457584007913129639687,506,115792089237316195423570985008687907853269984665640564039457584007913129639685,508,115792089237316195423570985008687907853269984665640564039457584007913129639683,510,115792089237316195423570985008687907853269984665640564039457584007913129639681,512,115792089237316195423570985008687907853269984665640564039457584007913129639679,514,115792089237316195423570985008687907853269984665640564039457584007913129639677,516,115792089237316195423570985008687907853269984665640564039457584007913129639675,518,115792089237316195423570985008687907853269984665640564039457584007913129639673,520,115792089237316195423570985008687907853269984665640564039457584007913129639671,522,115792089237316195423570985008687907853269984665640564039457584007913129639669,524,115792089237316195423570985008687907853269984665640564039457584007913129639667,526,115792089237316195423570985008687907853269984665640564039457584007913129639665,528,115792089237316195423570985008687907853269984665640564039457584007913129639663,530,115792089237316195423570985008687907853269984665640564039457584007913129639661,532,115792089237316195423570985008687907853269984665640564039457584007913129639659,534,115792089237316195423570985008687907853269984665640564039457584007913129639657,536,115792089237316195423570985008687907853269984665640564039457584007913129639655,538,115792089237316195423570985008687907853269984665640564039457584007913129639653,540,115792089237316195423570985008687907853269984665640564039457584007913129639651,542,115792089237316195423570985008687907853269984665640564039457584007913129639649,544,115792089237316195423570985008687907853269984665640564039457584007913129639647,546,115792089237316195423570985008687907853269984665640564039457584007913129639645,548,115792089237316195423570985008687907853269984665640564039457584007913129639643,550,115792089237316195423570985008687907853269984665640564039457584007913129639641,552,115792089237316195423570985008687907853269984665640564039457584007913129639639,554,115792089237316195423570985008687907853269984665640564039457584007913129639637,556,115792089237316195423570985008687907853269984665640564039457584007913129639635,558,115792089237316195423570985008687907853269984665640564039457584007913129639633,560,115792089237316195423570985008687907853269984665640564039457584007913129639631,562,115792089237316195423570985008687907853269984665640564039457584007913129639629,564,115792089237316195423570985008687907853269984665640564039457584007913129639627,566,115792089237316195423570985008687907853269984665640564039457584007913129639625,568,115792089237316195423570985008687907853269984665640564039457584007913129639623,570,115792089237316195423570985008687907853269984665640564039457584007913129639621,572,115792089237316195423570985008687907853269984665640564039457584007913129639619,574,115792089237316195423570985008687907853269984665640564039457584007913129639617,576,115792089237316195423570985008687907853269984665640564039457584007913129639615,578,115792089237316195423570985008687907853269984665640564039457584007913129639613,580,115792089237316195423570985008687907853269984665640564039457584007913129639611,582,115792089237316195423570985008687907853269984665640564039457584007913129639609,584,115792089237316195423570985008687907853269984665640564039457584007913129639607,586,115792089237316195423570985008687907853269984665640564039457584007913129639605,588,115792089237316195423570985008687907853269984665640564039457584007913129639603,590,115792089237316195423570985008687907853269984665640564039457584007913129639601,592,115792089237316195423570985008687907853269984665640564039457584007913129639599,594,115792089237316195423570985008687907853269984665640564039457584007913129639597,596,115792089237316195423570985008687907853269984665640564039457584007913129639595,598,115792089237316195423570985008687907853269984665640564039457584007913129639593,600,115792089237316195423570985008687907853269984665640564039457584007913129639591,602,115792089237316195423570985008687907853269984665640564039457584007913129639589,604,115792089237316195423570985008687907853269984665640564039457584007913129639587,606,115792089237316195423570985008687907853269984665640564039457584007913129639585,608,115792089237316195423570985008687907853269984665640564039457584007913129639583,610,115792089237316195423570985008687907853269984665640564039457584007913129639581,612,115792089237316195423570985008687907853269984665640564039457584007913129639579,614,115792089237316195423570985008687907853269984665640564039457584007913129639577,616,115792089237316195423570985008687907853269984665640564039457584007913129639575,618,115792089237316195423570985008687907853269984665640564039457584007913129639573,620,115792089237316195423570985008687907853269984665640564039457584007913129639571,622,115792089237316195423570985008687907853269984665640564039457584007913129639569,624,115792089237316195423570985008687907853269984665640564039457584007913129639567,626,115792089237316195423570985008687907853269984665640564039457584007913129639565,628,115792089237316195423570985008687907853269984665640564039457584007913129639563,630,115792089237316195423570985008687907853269984665640564039457584007913129639561,632,115792089237316195423570985008687907853269984665640564039457584007913129639559,634,115792089237316195423570985008687907853269984665640564039457584007913129639557,636,115792089237316195423570985008687907853269984665640564039457584007913129639555,638,115792089237316195423570985008687907853269984665640564039457584007913129639553,640,115792089237316195423570985008687907853269984665640564039457584007913129639551,642,115792089237316195423570985008687907853269984665640564039457584007913129639549,644,115792089237316195423570985008687907853269984665640564039457584007913129639547,646,115792089237316195423570985008687907853269984665640564039457584007913129639545,648,115792089237316195423570985008687907853269984665640564039457584007913129639543,650,115792089237316195423570985008687907853269984665640564039457584007913129639541,652,115792089237316195423570985008687907853269984665640564039457584007913129639539,654,115792089237316195423570985008687907853269984665640564039457584007913129639537,656,115792089237316195423570985008687907853269984665640564039457584007913129639535,658,115792089237316195423570985008687907853269984665640564039457584007913129639533,660,115792089237316195423570985008687907853269984665640564039457584007913129639531,662,115792089237316195423570985008687907853269984665640564039457584007913129639529,664,115792089237316195423570985008687907853269984665640564039457584007913129639527,666,115792089237316195423570985008687907853269984665640564039457584007913129639525,668,115792089237316195423570985008687907853269984665640564039457584007913129639523,670,115792089237316195423570985008687907853269984665640564039457584007913129639521,672,115792089237316195423570985008687907853269984665640564039457584007913129639519,674,115792089237316195423570985008687907853269984665640564039457584007913129639517,676,115792089237316195423570985008687907853269984665640564039457584007913129639515,678,115792089237316195423570985008687907853269984665640564039457584007913129639513,680,115792089237316195423570985008687907853269984665640564039457584007913129639511,682,115792089237316195423570985008687907853269984665640564039457584007913129639509,684,115792089237316195423570985008687907853269984665640564039457584007913129639507,686,115792089237316195423570985008687907853269984665640564039457584007913129639505,688,115792089237316195423570985008687907853269984665640564039457584007913129639503,690,115792089237316195423570985008687907853269984665640564039457584007913129639501,692,115792089237316195423570985008687907853269984665640564039457584007913129639499,694,115792089237316195423570985008687907853269984665640564039457584007913129639497,696,115792089237316195423570985008687907853269984665640564039457584007913129639495,698,115792089237316195423570985008687907853269984665640564039457584007913129639493,700,115792089237316195423570985008687907853269984665640564039457584007913129639491,702,115792089237316195423570985008687907853269984665640564039457584007913129639489,704,115792089237316195423570985008687907853269984665640564039457584007913129639487,706,115792089237316195423570985008687907853269984665640564039457584007913129639485,708,115792089237316195423570985008687907853269984665640564039457584007913129639483,710,115792089237316195423570985008687907853269984665640564039457584007913129639481,712,115792089237316195423570985008687907853269984665640564039457584007913129639479,714,115792089237316195423570985008687907853269984665640564039457584007913129639477,716,115792089237316195423570985008687907853269984665640564039457584007913129639475,718,115792089237316195423570985008687907853269984665640564039457584007913129639473,720,115792089237316195423570985008687907853269984665640564039457584007913129639471,722,115792089237316195423570985008687907853269984665640564039457584007913129639469,724,115792089237316195423570985008687907853269984665640564039457584007913129639467,726,115792089237316195423570985008687907853269984665640564039457584007913129639465,728,115792089237316195423570985008687907853269984665640564039457584007913129639463,730,115792089237316195423570985008687907853269984665640564039457584007913129639461,732,115792089237316195423570985008687907853269984665640564039457584007913129639459,734,115792089237316195423570985008687907853269984665640564039457584007913129639457,736,115792089237316195423570985008687907853269984665640564039457584007913129639455,738,115792089237316195423570985008687907853269984665640564039457584007913129639453,740,115792089237316195423570985008687907853269984665640564039457584007913129639451,742,115792089237316195423570985008687907853269984665640564039457584007913129639449,744,115792089237316195423570985008687907853269984665640564039457584007913129639447,746,115792089237316195423570985008687907853269984665640564039457584007913129639445,748,115792089237316195423570985008687907853269984665640564039457584007913129639443,750,115792089237316195423570985008687907853269984665640564039457584007913129639441,752,115792089237316195423570985008687907853269984665640564039457584007913129639439,754,115792089237316195423570985008687907853269984665640564039457584007913129639437,756,115792089237316195423570985008687907853269984665640564039457584007913129639435,758,115792089237316195423570985008687907853269984665640564039457584007913129639433,760,115792089237316195423570985008687907853269984665640564039457584007913129639431,762,115792089237316195423570985008687907853269984665640564039457584007913129639429,764,115792089237316195423570985008687907853269984665640564039457584007913129639427,766,115792089237316195423570985008687907853269984665640564039457584007913129639425,768,115792089237316195423570985008687907853269984665640564039457584007913129639423,770,115792089237316195423570985008687907853269984665640564039457584007913129639421,772,115792089237316195423570985008687907853269984665640564039457584007913129639419,774,115792089237316195423570985008687907853269984665640564039457584007913129639417,776,115792089237316195423570985008687907853269984665640564039457584007913129639415,778,115792089237316195423570985008687907853269984665640564039457584007913129639413,780,115792089237316195423570985008687907853269984665640564039457584007913129639411,782,115792089237316195423570985008687907853269984665640564039457584007913129639409,784,115792089237316195423570985008687907853269984665640564039457584007913129639407,786,115792089237316195423570985008687907853269984665640564039457584007913129639405,788,115792089237316195423570985008687907853269984665640564039457584007913129639403,790,115792089237316195423570985008687907853269984665640564039457584007913129639401,792,115792089237316195423570985008687907853269984665640564039457584007913129639399,794,115792089237316195423570985008687907853269984665640564039457584007913129639397,796,115792089237316195423570985008687907853269984665640564039457584007913129639395,798,115792089237316195423570985008687907853269984665640564039457584007913129639393,800,115792089237316195423570985008687907853269984665640564039457584007913129639391,802,115792089237316195423570985008687907853269984665640564039457584007913129639389,804,115792089237316195423570985008687907853269984665640564039457584007913129639387,806,115792089237316195423570985008687907853269984665640564039457584007913129639385,808,115792089237316195423570985008687907853269984665640564039457584007913129639383,810,115792089237316195423570985008687907853269984665640564039457584007913129639381,812,115792089237316195423570985008687907853269984665640564039457584007913129639379,814,115792089237316195423570985008687907853269984665640564039457584007913129639377,816,115792089237316195423570985008687907853269984665640564039457584007913129639375,818,115792089237316195423570985008687907853269984665640564039457584007913129639373,820,115792089237316195423570985008687907853269984665640564039457584007913129639371,822,115792089237316195423570985008687907853269984665640564039457584007913129639369,824,115792089237316195423570985008687907853269984665640564039457584007913129639367,826,115792089237316195423570985008687907853269984665640564039457584007913129639365,828,115792089237316195423570985008687907853269984665640564039457584007913129639363,830,115792089237316195423570985008687907853269984665640564039457584007913129639361,832,115792089237316195423570985008687907853269984665640564039457584007913129639359,834,115792089237316195423570985008687907853269984665640564039457584007913129639357,836,115792089237316195423570985008687907853269984665640564039457584007913129639355,838,115792089237316195423570985008687907853269984665640564039457584007913129639353,840,115792089237316195423570985008687907853269984665640564039457584007913129639351,842,115792089237316195423570985008687907853269984665640564039457584007913129639349,844,115792089237316195423570985008687907853269984665640564039457584007913129639347,846,115792089237316195423570985008687907853269984665640564039457584007913129639345,848,115792089237316195423570985008687907853269984665640564039457584007913129639343,850,115792089237316195423570985008687907853269984665640564039457584007913129639341,852,115792089237316195423570985008687907853269984665640564039457584007913129639339,854,115792089237316195423570985008687907853269984665640564039457584007913129639337,856,115792089237316195423570985008687907853269984665640564039457584007913129639335,858,115792089237316195423570985008687907853269984665640564039457584007913129639333,860,115792089237316195423570985008687907853269984665640564039457584007913129639331,862,115792089237316195423570985008687907853269984665640564039457584007913129639329,864,115792089237316195423570985008687907853269984665640564039457584007913129639327,866,115792089237316195423570985008687907853269984665640564039457584007913129639325,868,115792089237316195423570985008687907853269984665640564039457584007913129639323,870,115792089237316195423570985008687907853269984665640564039457584007913129639321,872,115792089237316195423570985008687907853269984665640564039457584007913129639319,874,115792089237316195423570985008687907853269984665640564039457584007913129639317,876,115792089237316195423570985008687907853269984665640564039457584007913129639315,878,115792089237316195423570985008687907853269984665640564039457584007913129639313,880,115792089237316195423570985008687907853269984665640564039457584007913129639311,882,115792089237316195423570985008687907853269984665640564039457584007913129639309,884,115792089237316195423570985008687907853269984665640564039457584007913129639307,886,115792089237316195423570985008687907853269984665640564039457584007913129639305,888,115792089237316195423570985008687907853269984665640564039457584007913129639303,890,115792089237316195423570985008687907853269984665640564039457584007913129639301,892,115792089237316195423570985008687907853269984665640564039457584007913129639299,894,115792089237316195423570985008687907853269984665640564039457584007913129639297,896,115792089237316195423570985008687907853269984665640564039457584007913129639295,898,115792089237316195423570985008687907853269984665640564039457584007913129639293,900,115792089237316195423570985008687907853269984665640564039457584007913129639291,902,115792089237316195423570985008687907853269984665640564039457584007913129639289,904,115792089237316195423570985008687907853269984665640564039457584007913129639287,906,115792089237316195423570985008687907853269984665640564039457584007913129639285,908,115792089237316195423570985008687907853269984665640564039457584007913129639283,910,115792089237316195423570985008687907853269984665640564039457584007913129639281,912,115792089237316195423570985008687907853269984665640564039457584007913129639279,914,115792089237316195423570985008687907853269984665640564039457584007913129639277,916,115792089237316195423570985008687907853269984665640564039457584007913129639275,918,115792089237316195423570985008687907853269984665640564039457584007913129639273,920,115792089237316195423570985008687907853269984665640564039457584007913129639271,922,115792089237316195423570985008687907853269984665640564039457584007913129639269,924,115792089237316195423570985008687907853269984665640564039457584007913129639267,926,115792089237316195423570985008687907853269984665640564039457584007913129639265,928,115792089237316195423570985008687907853269984665640564039457584007913129639263,930,115792089237316195423570985008687907853269984665640564039457584007913129639261,932,115792089237316195423570985008687907853269984665640564039457584007913129639259,934,115792089237316195423570985008687907853269984665640564039457584007913129639257,936,115792089237316195423570985008687907853269984665640564039457584007913129639255,938,115792089237316195423570985008687907853269984665640564039457584007913129639253,940,115792089237316195423570985008687907853269984665640564039457584007913129639251,942,115792089237316195423570985008687907853269984665640564039457584007913129639249,944,115792089237316195423570985008687907853269984665640564039457584007913129639247,946,115792089237316195423570985008687907853269984665640564039457584007913129639245,948,115792089237316195423570985008687907853269984665640564039457584007913129639243,950,115792089237316195423570985008687907853269984665640564039457584007913129639241,952,115792089237316195423570985008687907853269984665640564039457584007913129639239,954,115792089237316195423570985008687907853269984665640564039457584007913129639237,956,115792089237316195423570985008687907853269984665640564039457584007913129639235,958,115792089237316195423570985008687907853269984665640564039457584007913129639233,960,115792089237316195423570985008687907853269984665640564039457584007913129639231,962,115792089237316195423570985008687907853269984665640564039457584007913129639229,964,115792089237316195423570985008687907853269984665640564039457584007913129639227,966,115792089237316195423570985008687907853269984665640564039457584007913129639225,968,115792089237316195423570985008687907853269984665640564039457584007913129639223,970,115792089237316195423570985008687907853269984665640564039457584007913129639221,972,115792089237316195423570985008687907853269984665640564039457584007913129639219,974,115792089237316195423570985008687907853269984665640564039457584007913129639217,976,115792089237316195423570985008687907853269984665640564039457584007913129639215,978,115792089237316195423570985008687907853269984665640564039457584007913129639213,980,115792089237316195423570985008687907853269984665640564039457584007913129639211,982,115792089237316195423570985008687907853269984665640564039457584007913129639209,984,115792089237316195423570985008687907853269984665640564039457584007913129639207,986,115792089237316195423570985008687907853269984665640564039457584007913129639205,988,115792089237316195423570985008687907853269984665640564039457584007913129639203,990,115792089237316195423570985008687907853269984665640564039457584007913129639201,992,115792089237316195423570985008687907853269984665640564039457584007913129639199,994,115792089237316195423570985008687907853269984665640564039457584007913129639197,996,115792089237316195423570985008687907853269984665640564039457584007913129639195,998,115792089237316195423570985008687907853269984665640564039457584007913129639193,1000,115792089237316195423570985008687907853269984665640564039457584007913129639191,1002,115792089237316195423570985008687907853269984665640564039457584007913129639189,1004,115792089237316195423570985008687907853269984665640564039457584007913129639187,1006,115792089237316195423570985008687907853269984665640564039457584007913129639185,1008,115792089237316195423570985008687907853269984665640564039457584007913129639183,1010,115792089237316195423570985008687907853269984665640564039457584007913129639181,1012,115792089237316195423570985008687907853269984665640564039457584007913129639179,1014,115792089237316195423570985008687907853269984665640564039457584007913129639177,1016,115792089237316195423570985008687907853269984665640564039457584007913129639175,1018,115792089237316195423570985008687907853269984665640564039457584007913129639173,1020,115792089237316195423570985008687907853269984665640564039457584007913129639171,1022,115792089237316195423570985008687907853269984665640564039457584007913129639169,1024,115792089237316195423570985008687907853269984665640564039457584007913129639167,1026,115792089237316195423570985008687907853269984665640564039457584007913129639165,1028,115792089237316195423570985008687907853269984665640564039457584007913129639163,1030,115792089237316195423570985008687907853269984665640564039457584007913129639161,1032,115792089237316195423570985008687907853269984665640564039457584007913129639159,1034,115792089237316195423570985008687907853269984665640564039457584007913129639157,1036,115792089237316195423570985008687907853269984665640564039457584007913129639155,1038,115792089237316195423570985008687907853269984665640564039457584007913129639153,1040,115792089237316195423570985008687907853269984665640564039457584007913129639151,1042,115792089237316195423570985008687907853269984665640564039457584007913129639149,1044,115792089237316195423570985008687907853269984665640564039457584007913129639147,1046,115792089237316195423570985008687907853269984665640564039457584007913129639145,1048,115792089237316195423570985008687907853269984665640564039457584007913129639143,1050,115792089237316195423570985008687907853269984665640564039457584007913129639141,1052,115792089237316195423570985008687907853269984665640564039457584007913129639139,1054,115792089237316195423570985008687907853269984665640564039457584007913129639137,1056,115792089237316195423570985008687907853269984665640564039457584007913129639135,1058,115792089237316195423570985008687907853269984665640564039457584007913129639133,1060,115792089237316195423570985008687907853269984665640564039457584007913129639131,1062,115792089237316195423570985008687907853269984665640564039457584007913129639129,1064,115792089237316195423570985008687907853269984665640564039457584007913129639127,1066,115792089237316195423570985008687907853269984665640564039457584007913129639125,1068,115792089237316195423570985008687907853269984665640564039457584007913129639123,1070,115792089237316195423570985008687907853269984665640564039457584007913129639121,1072,115792089237316195423570985008687907853269984665640564039457584007913129639119,1074,115792089237316195423570985008687907853269984665640564039457584007913129639117,1076,115792089237316195423570985008687907853269984665640564039457584007913129639115,1078,115792089237316195423570985008687907853269984665640564039457584007913129639113,1080,115792089237316195423570985008687907853269984665640564039457584007913129639111,1082,115792089237316195423570985008687907853269984665640564039457584007913129639109,1084,115792089237316195423570985008687907853269984665640564039457584007913129639107,1086,115792089237316195423570985008687907853269984665640564039457584007913129639105,1088,115792089237316195423570985008687907853269984665640564039457584007913129639103,1090,115792089237316195423570985008687907853269984665640564039457584007913129639101,1092,115792089237316195423570985008687907853269984665640564039457584007913129639099,1094,115792089237316195423570985008687907853269984665640564039457584007913129639097,1096,115792089237316195423570985008687907853269984665640564039457584007913129639095,1098,115792089237316195423570985008687907853269984665640564039457584007913129639093,1100,115792089237316195423570985008687907853269984665640564039457584007913129639091,1102,115792089237316195423570985008687907853269984665640564039457584007913129639089,1104,115792089237316195423570985008687907853269984665640564039457584007913129639087,1106,115792089237316195423570985008687907853269984665640564039457584007913129639085,1108,115792089237316195423570985008687907853269984665640564039457584007913129639083,1110,115792089237316195423570985008687907853269984665640564039457584007913129639081,1112,115792089237316195423570985008687907853269984665640564039457584007913129639079,1114,115792089237316195423570985008687907853269984665640564039457584007913129639077,1116,115792089237316195423570985008687907853269984665640564039457584007913129639075,1118,115792089237316195423570985008687907853269984665640564039457584007913129639073,1120,115792089237316195423570985008687907853269984665640564039457584007913129639071,1122,115792089237316195423570985008687907853269984665640564039457584007913129639069,1124,115792089237316195423570985008687907853269984665640564039457584007913129639067,1126,115792089237316195423570985008687907853269984665640564039457584007913129639065,1128,115792089237316195423570985008687907853269984665640564039457584007913129639063,1130,115792089237316195423570985008687907853269984665640564039457584007913129639061,1132,115792089237316195423570985008687907853269984665640564039457584007913129639059,1134,115792089237316195423570985008687907853269984665640564039457584007913129639057,1136,115792089237316195423570985008687907853269984665640564039457584007913129639055,1138,115792089237316195423570985008687907853269984665640564039457584007913129639053,1140,115792089237316195423570985008687907853269984665640564039457584007913129639051,1142,115792089237316195423570985008687907853269984665640564039457584007913129639049,1144,115792089237316195423570985008687907853269984665640564039457584007913129639047,1146,115792089237316195423570985008687907853269984665640564039457584007913129639045,1148,115792089237316195423570985008687907853269984665640564039457584007913129639043,1150,115792089237316195423570985008687907853269984665640564039457584007913129639041,1152,115792089237316195423570985008687907853269984665640564039457584007913129639039,1154,115792089237316195423570985008687907853269984665640564039457584007913129639037,1156,115792089237316195423570985008687907853269984665640564039457584007913129639035,1158,115792089237316195423570985008687907853269984665640564039457584007913129639033,1160,115792089237316195423570985008687907853269984665640564039457584007913129639031,1162,115792089237316195423570985008687907853269984665640564039457584007913129639029,1164,115792089237316195423570985008687907853269984665640564039457584007913129639027,1166,115792089237316195423570985008687907853269984665640564039457584007913129639025,1168,115792089237316195423570985008687907853269984665640564039457584007913129639023,1170,115792089237316195423570985008687907853269984665640564039457584007913129639021,1172,115792089237316195423570985008687907853269984665640564039457584007913129639019,1174,115792089237316195423570985008687907853269984665640564039457584007913129639017,1176,115792089237316195423570985008687907853269984665640564039457584007913129639015,1178,115792089237316195423570985008687907853269984665640564039457584007913129639013,1180,115792089237316195423570985008687907853269984665640564039457584007913129639011,1182,115792089237316195423570985008687907853269984665640564039457584007913129639009,1184,115792089237316195423570985008687907853269984665640564039457584007913129639007,1186,115792089237316195423570985008687907853269984665640564039457584007913129639005,1188,115792089237316195423570985008687907853269984665640564039457584007913129639003,1190,115792089237316195423570985008687907853269984665640564039457584007913129639001,1192,115792089237316195423570985008687907853269984665640564039457584007913129638999,1194,115792089237316195423570985008687907853269984665640564039457584007913129638997,1196,115792089237316195423570985008687907853269984665640564039457584007913129638995,1198,115792089237316195423570985008687907853269984665640564039457584007913129638993,1200,115792089237316195423570985008687907853269984665640564039457584007913129638991,1202,115792089237316195423570985008687907853269984665640564039457584007913129638989,1204,115792089237316195423570985008687907853269984665640564039457584007913129638987,1206,115792089237316195423570985008687907853269984665640564039457584007913129638985,1208,115792089237316195423570985008687907853269984665640564039457584007913129638983,1210,115792089237316195423570985008687907853269984665640564039457584007913129638981,1212,115792089237316195423570985008687907853269984665640564039457584007913129638979,1214,115792089237316195423570985008687907853269984665640564039457584007913129638977,1216,115792089237316195423570985008687907853269984665640564039457584007913129638975,1218,115792089237316195423570985008687907853269984665640564039457584007913129638973,1220,115792089237316195423570985008687907853269984665640564039457584007913129638971,1222,115792089237316195423570985008687907853269984665640564039457584007913129638969,1224,115792089237316195423570985008687907853269984665640564039457584007913129638967,1226,115792089237316195423570985008687907853269984665640564039457584007913129638965,1228,115792089237316195423570985008687907853269984665640564039457584007913129638963,1230,115792089237316195423570985008687907853269984665640564039457584007913129638961,1232,115792089237316195423570985008687907853269984665640564039457584007913129638959,1234,115792089237316195423570985008687907853269984665640564039457584007913129638957,1236,115792089237316195423570985008687907853269984665640564039457584007913129638955,1238,115792089237316195423570985008687907853269984665640564039457584007913129638953,1240,115792089237316195423570985008687907853269984665640564039457584007913129638951,1242,115792089237316195423570985008687907853269984665640564039457584007913129638949,1244,115792089237316195423570985008687907853269984665640564039457584007913129638947,1246,115792089237316195423570985008687907853269984665640564039457584007913129638945,1248,115792089237316195423570985008687907853269984665640564039457584007913129638943,1250,115792089237316195423570985008687907853269984665640564039457584007913129638941,1252,115792089237316195423570985008687907853269984665640564039457584007913129638939,1254,115792089237316195423570985008687907853269984665640564039457584007913129638937,1256,115792089237316195423570985008687907853269984665640564039457584007913129638935,1258,115792089237316195423570985008687907853269984665640564039457584007913129638933,1260,115792089237316195423570985008687907853269984665640564039457584007913129638931,1262,115792089237316195423570985008687907853269984665640564039457584007913129638929,1264,115792089237316195423570985008687907853269984665640564039457584007913129638927,1266,115792089237316195423570985008687907853269984665640564039457584007913129638925,1268,115792089237316195423570985008687907853269984665640564039457584007913129638923,1270,115792089237316195423570985008687907853269984665640564039457584007913129638921,1272,115792089237316195423570985008687907853269984665640564039457584007913129638919,1274,115792089237316195423570985008687907853269984665640564039457584007913129638917,1276,115792089237316195423570985008687907853269984665640564039457584007913129638915,1278,115792089237316195423570985008687907853269984665640564039457584007913129638913], ⟨2999,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨3, [115792089237316195423570985008687907853269984665640564039457584007913129639935,258,115792089237316195423570985008687907853269984665640564039457584007913129639933,260,115792089237316195423570985008687907853269984665640564039457584007913129639931,262,115792089237316195423570985008687907853269984665640564039457584007913129639929,264,115792089237316195423570985008687907853269984665640564039457584007913129639927,266,115792089237316195423570985008687907853269984665640564039457584007913129639925,268,115792089237316195423570985008687907853269984665640564039457584007913129639923,270,115792089237316195423570985008687907853269984665640564039457584007913129639921,272,115792089237316195423570985008687907853269984665640564039457584007913129639919,274,115792089237316195423570985008687907853269984665640564039457584007913129639917,276,115792089237316195423570985008687907853269984665640564039457584007913129639915,278,115792089237316195423570985008687907853269984665640564039457584007913129639913,280,115792089237316195423570985008687907853269984665640564039457584007913129639911,282,115792089237316195423570985008687907853269984665640564039457584007913129639909,284,115792089237316195423570985008687907853269984665640564039457584007913129639907,286,115792089237316195423570985008687907853269984665640564039457584007913129639905,288,115792089237316195423570985008687907853269984665640564039457584007913129639903,290,115792089237316195423570985008687907853269984665640564039457584007913129639901,292,115792089237316195423570985008687907853269984665640564039457584007913129639899,294,115792089237316195423570985008687907853269984665640564039457584007913129639897,296,115792089237316195423570985008687907853269984665640564039457584007913129639895,298,115792089237316195423570985008687907853269984665640564039457584007913129639893,300,115792089237316195423570985008687907853269984665640564039457584007913129639891,302,115792089237316195423570985008687907853269984665640564039457584007913129639889,304,115792089237316195423570985008687907853269984665640564039457584007913129639887,306,115792089237316195423570985008687907853269984665640564039457584007913129639885,308,115792089237316195423570985008687907853269984665640564039457584007913129639883,310,115792089237316195423570985008687907853269984665640564039457584007913129639881,312,115792089237316195423570985008687907853269984665640564039457584007913129639879,314,115792089237316195423570985008687907853269984665640564039457584007913129639877,316,115792089237316195423570985008687907853269984665640564039457584007913129639875,318,115792089237316195423570985008687907853269984665640564039457584007913129639873,320,115792089237316195423570985008687907853269984665640564039457584007913129639871,322,115792089237316195423570985008687907853269984665640564039457584007913129639869,324,115792089237316195423570985008687907853269984665640564039457584007913129639867,326,115792089237316195423570985008687907853269984665640564039457584007913129639865,328,115792089237316195423570985008687907853269984665640564039457584007913129639863,330,115792089237316195423570985008687907853269984665640564039457584007913129639861,332,115792089237316195423570985008687907853269984665640564039457584007913129639859,334,115792089237316195423570985008687907853269984665640564039457584007913129639857,336,115792089237316195423570985008687907853269984665640564039457584007913129639855,338,115792089237316195423570985008687907853269984665640564039457584007913129639853,340,115792089237316195423570985008687907853269984665640564039457584007913129639851,342,115792089237316195423570985008687907853269984665640564039457584007913129639849,344,115792089237316195423570985008687907853269984665640564039457584007913129639847,346,115792089237316195423570985008687907853269984665640564039457584007913129639845,348,115792089237316195423570985008687907853269984665640564039457584007913129639843,350,115792089237316195423570985008687907853269984665640564039457584007913129639841,352,115792089237316195423570985008687907853269984665640564039457584007913129639839,354,115792089237316195423570985008687907853269984665640564039457584007913129639837,356,115792089237316195423570985008687907853269984665640564039457584007913129639835,358,115792089237316195423570985008687907853269984665640564039457584007913129639833,360,115792089237316195423570985008687907853269984665640564039457584007913129639831,362,115792089237316195423570985008687907853269984665640564039457584007913129639829,364,115792089237316195423570985008687907853269984665640564039457584007913129639827,366,115792089237316195423570985008687907853269984665640564039457584007913129639825,368,115792089237316195423570985008687907853269984665640564039457584007913129639823,370,115792089237316195423570985008687907853269984665640564039457584007913129639821,372,115792089237316195423570985008687907853269984665640564039457584007913129639819,374,115792089237316195423570985008687907853269984665640564039457584007913129639817,376,115792089237316195423570985008687907853269984665640564039457584007913129639815,378,115792089237316195423570985008687907853269984665640564039457584007913129639813,380,115792089237316195423570985008687907853269984665640564039457584007913129639811,382,115792089237316195423570985008687907853269984665640564039457584007913129639809,384,115792089237316195423570985008687907853269984665640564039457584007913129639807,386,115792089237316195423570985008687907853269984665640564039457584007913129639805,388,115792089237316195423570985008687907853269984665640564039457584007913129639803,390,115792089237316195423570985008687907853269984665640564039457584007913129639801,392,115792089237316195423570985008687907853269984665640564039457584007913129639799,394,115792089237316195423570985008687907853269984665640564039457584007913129639797,396,115792089237316195423570985008687907853269984665640564039457584007913129639795,398,115792089237316195423570985008687907853269984665640564039457584007913129639793,400,115792089237316195423570985008687907853269984665640564039457584007913129639791,402,115792089237316195423570985008687907853269984665640564039457584007913129639789,404,115792089237316195423570985008687907853269984665640564039457584007913129639787,406,115792089237316195423570985008687907853269984665640564039457584007913129639785,408,115792089237316195423570985008687907853269984665640564039457584007913129639783,410,115792089237316195423570985008687907853269984665640564039457584007913129639781,412,115792089237316195423570985008687907853269984665640564039457584007913129639779,414,115792089237316195423570985008687907853269984665640564039457584007913129639777,416,115792089237316195423570985008687907853269984665640564039457584007913129639775,418,115792089237316195423570985008687907853269984665640564039457584007913129639773,420,115792089237316195423570985008687907853269984665640564039457584007913129639771,422,115792089237316195423570985008687907853269984665640564039457584007913129639769,424,115792089237316195423570985008687907853269984665640564039457584007913129639767,426,115792089237316195423570985008687907853269984665640564039457584007913129639765,428,115792089237316195423570985008687907853269984665640564039457584007913129639763,430,115792089237316195423570985008687907853269984665640564039457584007913129639761,432,115792089237316195423570985008687907853269984665640564039457584007913129639759,434,115792089237316195423570985008687907853269984665640564039457584007913129639757,436,115792089237316195423570985008687907853269984665640564039457584007913129639755,438,115792089237316195423570985008687907853269984665640564039457584007913129639753,440,115792089237316195423570985008687907853269984665640564039457584007913129639751,442,115792089237316195423570985008687907853269984665640564039457584007913129639749,444,115792089237316195423570985008687907853269984665640564039457584007913129639747,446,115792089237316195423570985008687907853269984665640564039457584007913129639745,448,115792089237316195423570985008687907853269984665640564039457584007913129639743,450,115792089237316195423570985008687907853269984665640564039457584007913129639741,452,115792089237316195423570985008687907853269984665640564039457584007913129639739,454,115792089237316195423570985008687907853269984665640564039457584007913129639737,456,115792089237316195423570985008687907853269984665640564039457584007913129639735,458,115792089237316195423570985008687907853269984665640564039457584007913129639733,460,115792089237316195423570985008687907853269984665640564039457584007913129639731,462,115792089237316195423570985008687907853269984665640564039457584007913129639729,464,115792089237316195423570985008687907853269984665640564039457584007913129639727,466,115792089237316195423570985008687907853269984665640564039457584007913129639725,468,115792089237316195423570985008687907853269984665640564039457584007913129639723,470,115792089237316195423570985008687907853269984665640564039457584007913129639721,472,115792089237316195423570985008687907853269984665640564039457584007913129639719,474,115792089237316195423570985008687907853269984665640564039457584007913129639717,476,115792089237316195423570985008687907853269984665640564039457584007913129639715,478,115792089237316195423570985008687907853269984665640564039457584007913129639713,480,115792089237316195423570985008687907853269984665640564039457584007913129639711,482,115792089237316195423570985008687907853269984665640564039457584007913129639709,484,115792089237316195423570985008687907853269984665640564039457584007913129639707,486,115792089237316195423570985008687907853269984665640564039457584007913129639705,488,115792089237316195423570985008687907853269984665640564039457584007913129639703,490,115792089237316195423570985008687907853269984665640564039457584007913129639701,492,115792089237316195423570985008687907853269984665640564039457584007913129639699,494,115792089237316195423570985008687907853269984665640564039457584007913129639697,496,115792089237316195423570985008687907853269984665640564039457584007913129639695,498,115792089237316195423570985008687907853269984665640564039457584007913129639693,500,115792089237316195423570985008687907853269984665640564039457584007913129639691,502,115792089237316195423570985008687907853269984665640564039457584007913129639689,504,115792089237316195423570985008687907853269984665640564039457584007913129639687,506,115792089237316195423570985008687907853269984665640564039457584007913129639685,508,115792089237316195423570985008687907853269984665640564039457584007913129639683,510,115792089237316195423570985008687907853269984665640564039457584007913129639681,512,115792089237316195423570985008687907853269984665640564039457584007913129639679,514,115792089237316195423570985008687907853269984665640564039457584007913129639677,516,115792089237316195423570985008687907853269984665640564039457584007913129639675,518,115792089237316195423570985008687907853269984665640564039457584007913129639673,520,115792089237316195423570985008687907853269984665640564039457584007913129639671,522,115792089237316195423570985008687907853269984665640564039457584007913129639669,524,115792089237316195423570985008687907853269984665640564039457584007913129639667,526,115792089237316195423570985008687907853269984665640564039457584007913129639665,528,115792089237316195423570985008687907853269984665640564039457584007913129639663,530,115792089237316195423570985008687907853269984665640564039457584007913129639661,532,115792089237316195423570985008687907853269984665640564039457584007913129639659,534,115792089237316195423570985008687907853269984665640564039457584007913129639657,536,115792089237316195423570985008687907853269984665640564039457584007913129639655,538,115792089237316195423570985008687907853269984665640564039457584007913129639653,540,115792089237316195423570985008687907853269984665640564039457584007913129639651,542,115792089237316195423570985008687907853269984665640564039457584007913129639649,544,115792089237316195423570985008687907853269984665640564039457584007913129639647,546,115792089237316195423570985008687907853269984665640564039457584007913129639645,548,115792089237316195423570985008687907853269984665640564039457584007913129639643,550,115792089237316195423570985008687907853269984665640564039457584007913129639641,552,115792089237316195423570985008687907853269984665640564039457584007913129639639,554,115792089237316195423570985008687907853269984665640564039457584007913129639637,556,115792089237316195423570985008687907853269984665640564039457584007913129639635,558,115792089237316195423570985008687907853269984665640564039457584007913129639633,560,115792089237316195423570985008687907853269984665640564039457584007913129639631,562,115792089237316195423570985008687907853269984665640564039457584007913129639629,564,115792089237316195423570985008687907853269984665640564039457584007913129639627,566,115792089237316195423570985008687907853269984665640564039457584007913129639625,568,115792089237316195423570985008687907853269984665640564039457584007913129639623,570,115792089237316195423570985008687907853269984665640564039457584007913129639621,572,115792089237316195423570985008687907853269984665640564039457584007913129639619,574,115792089237316195423570985008687907853269984665640564039457584007913129639617,576,115792089237316195423570985008687907853269984665640564039457584007913129639615,578,115792089237316195423570985008687907853269984665640564039457584007913129639613,580,115792089237316195423570985008687907853269984665640564039457584007913129639611,582,115792089237316195423570985008687907853269984665640564039457584007913129639609,584,115792089237316195423570985008687907853269984665640564039457584007913129639607,586,115792089237316195423570985008687907853269984665640564039457584007913129639605,588,115792089237316195423570985008687907853269984665640564039457584007913129639603,590,115792089237316195423570985008687907853269984665640564039457584007913129639601,592,115792089237316195423570985008687907853269984665640564039457584007913129639599,594,115792089237316195423570985008687907853269984665640564039457584007913129639597,596,115792089237316195423570985008687907853269984665640564039457584007913129639595,598,115792089237316195423570985008687907853269984665640564039457584007913129639593,600,115792089237316195423570985008687907853269984665640564039457584007913129639591,602,115792089237316195423570985008687907853269984665640564039457584007913129639589,604,115792089237316195423570985008687907853269984665640564039457584007913129639587,606,115792089237316195423570985008687907853269984665640564039457584007913129639585,608,115792089237316195423570985008687907853269984665640564039457584007913129639583,610,115792089237316195423570985008687907853269984665640564039457584007913129639581,612,115792089237316195423570985008687907853269984665640564039457584007913129639579,614,115792089237316195423570985008687907853269984665640564039457584007913129639577,616,115792089237316195423570985008687907853269984665640564039457584007913129639575,618,115792089237316195423570985008687907853269984665640564039457584007913129639573,620,115792089237316195423570985008687907853269984665640564039457584007913129639571,622,115792089237316195423570985008687907853269984665640564039457584007913129639569,624,115792089237316195423570985008687907853269984665640564039457584007913129639567,626,115792089237316195423570985008687907853269984665640564039457584007913129639565,628,115792089237316195423570985008687907853269984665640564039457584007913129639563,630,115792089237316195423570985008687907853269984665640564039457584007913129639561,632,115792089237316195423570985008687907853269984665640564039457584007913129639559,634,115792089237316195423570985008687907853269984665640564039457584007913129639557,636,115792089237316195423570985008687907853269984665640564039457584007913129639555,638,115792089237316195423570985008687907853269984665640564039457584007913129639553,640,115792089237316195423570985008687907853269984665640564039457584007913129639551,642,115792089237316195423570985008687907853269984665640564039457584007913129639549,644,115792089237316195423570985008687907853269984665640564039457584007913129639547,646,115792089237316195423570985008687907853269984665640564039457584007913129639545,648,115792089237316195423570985008687907853269984665640564039457584007913129639543,650,115792089237316195423570985008687907853269984665640564039457584007913129639541,652,115792089237316195423570985008687907853269984665640564039457584007913129639539,654,115792089237316195423570985008687907853269984665640564039457584007913129639537,656,115792089237316195423570985008687907853269984665640564039457584007913129639535,658,115792089237316195423570985008687907853269984665640564039457584007913129639533,660,115792089237316195423570985008687907853269984665640564039457584007913129639531,662,115792089237316195423570985008687907853269984665640564039457584007913129639529,664,115792089237316195423570985008687907853269984665640564039457584007913129639527,666,115792089237316195423570985008687907853269984665640564039457584007913129639525,668,115792089237316195423570985008687907853269984665640564039457584007913129639523,670,115792089237316195423570985008687907853269984665640564039457584007913129639521,672,115792089237316195423570985008687907853269984665640564039457584007913129639519,674,115792089237316195423570985008687907853269984665640564039457584007913129639517,676,115792089237316195423570985008687907853269984665640564039457584007913129639515,678,115792089237316195423570985008687907853269984665640564039457584007913129639513,680,115792089237316195423570985008687907853269984665640564039457584007913129639511,682,115792089237316195423570985008687907853269984665640564039457584007913129639509,684,115792089237316195423570985008687907853269984665640564039457584007913129639507,686,115792089237316195423570985008687907853269984665640564039457584007913129639505,688,115792089237316195423570985008687907853269984665640564039457584007913129639503,690,115792089237316195423570985008687907853269984665640564039457584007913129639501,692,115792089237316195423570985008687907853269984665640564039457584007913129639499,694,115792089237316195423570985008687907853269984665640564039457584007913129639497,696,115792089237316195423570985008687907853269984665640564039457584007913129639495,698,115792089237316195423570985008687907853269984665640564039457584007913129639493,700,115792089237316195423570985008687907853269984665640564039457584007913129639491,702,115792089237316195423570985008687907853269984665640564039457584007913129639489,704,115792089237316195423570985008687907853269984665640564039457584007913129639487,706,115792089237316195423570985008687907853269984665640564039457584007913129639485,708,115792089237316195423570985008687907853269984665640564039457584007913129639483,710,115792089237316195423570985008687907853269984665640564039457584007913129639481,712,115792089237316195423570985008687907853269984665640564039457584007913129639479,714,115792089237316195423570985008687907853269984665640564039457584007913129639477,716,115792089237316195423570985008687907853269984665640564039457584007913129639475,718,115792089237316195423570985008687907853269984665640564039457584007913129639473,720,115792089237316195423570985008687907853269984665640564039457584007913129639471,722,115792089237316195423570985008687907853269984665640564039457584007913129639469,724,115792089237316195423570985008687907853269984665640564039457584007913129639467,726,115792089237316195423570985008687907853269984665640564039457584007913129639465,728,115792089237316195423570985008687907853269984665640564039457584007913129639463,730,115792089237316195423570985008687907853269984665640564039457584007913129639461,732,115792089237316195423570985008687907853269984665640564039457584007913129639459,734,115792089237316195423570985008687907853269984665640564039457584007913129639457,736,115792089237316195423570985008687907853269984665640564039457584007913129639455,738,115792089237316195423570985008687907853269984665640564039457584007913129639453,740,115792089237316195423570985008687907853269984665640564039457584007913129639451,742,115792089237316195423570985008687907853269984665640564039457584007913129639449,744,115792089237316195423570985008687907853269984665640564039457584007913129639447,746,115792089237316195423570985008687907853269984665640564039457584007913129639445,748,115792089237316195423570985008687907853269984665640564039457584007913129639443,750,115792089237316195423570985008687907853269984665640564039457584007913129639441,752,115792089237316195423570985008687907853269984665640564039457584007913129639439,754,115792089237316195423570985008687907853269984665640564039457584007913129639437,756,115792089237316195423570985008687907853269984665640564039457584007913129639435,758,115792089237316195423570985008687907853269984665640564039457584007913129639433,760,115792089237316195423570985008687907853269984665640564039457584007913129639431,762,115792089237316195423570985008687907853269984665640564039457584007913129639429,764,115792089237316195423570985008687907853269984665640564039457584007913129639427,766,115792089237316195423570985008687907853269984665640564039457584007913129639425,768,115792089237316195423570985008687907853269984665640564039457584007913129639423,770,115792089237316195423570985008687907853269984665640564039457584007913129639421,772,115792089237316195423570985008687907853269984665640564039457584007913129639419,774,115792089237316195423570985008687907853269984665640564039457584007913129639417,776,115792089237316195423570985008687907853269984665640564039457584007913129639415,778,115792089237316195423570985008687907853269984665640564039457584007913129639413,780,115792089237316195423570985008687907853269984665640564039457584007913129639411,782,115792089237316195423570985008687907853269984665640564039457584007913129639409,784,115792089237316195423570985008687907853269984665640564039457584007913129639407,786,115792089237316195423570985008687907853269984665640564039457584007913129639405,788,115792089237316195423570985008687907853269984665640564039457584007913129639403,790,115792089237316195423570985008687907853269984665640564039457584007913129639401,792,115792089237316195423570985008687907853269984665640564039457584007913129639399,794,115792089237316195423570985008687907853269984665640564039457584007913129639397,796,115792089237316195423570985008687907853269984665640564039457584007913129639395,798,115792089237316195423570985008687907853269984665640564039457584007913129639393,800,115792089237316195423570985008687907853269984665640564039457584007913129639391,802,115792089237316195423570985008687907853269984665640564039457584007913129639389,804,115792089237316195423570985008687907853269984665640564039457584007913129639387,806,115792089237316195423570985008687907853269984665640564039457584007913129639385,808,115792089237316195423570985008687907853269984665640564039457584007913129639383,810,115792089237316195423570985008687907853269984665640564039457584007913129639381,812,115792089237316195423570985008687907853269984665640564039457584007913129639379,814,115792089237316195423570985008687907853269984665640564039457584007913129639377,816,115792089237316195423570985008687907853269984665640564039457584007913129639375,818,115792089237316195423570985008687907853269984665640564039457584007913129639373,820,115792089237316195423570985008687907853269984665640564039457584007913129639371,822,115792089237316195423570985008687907853269984665640564039457584007913129639369,824,115792089237316195423570985008687907853269984665640564039457584007913129639367,826,115792089237316195423570985008687907853269984665640564039457584007913129639365,828,115792089237316195423570985008687907853269984665640564039457584007913129639363,830,115792089237316195423570985008687907853269984665640564039457584007913129639361,832,115792089237316195423570985008687907853269984665640564039457584007913129639359,834,115792089237316195423570985008687907853269984665640564039457584007913129639357,836,115792089237316195423570985008687907853269984665640564039457584007913129639355,838,115792089237316195423570985008687907853269984665640564039457584007913129639353,840,115792089237316195423570985008687907853269984665640564039457584007913129639351,842,115792089237316195423570985008687907853269984665640564039457584007913129639349,844,115792089237316195423570985008687907853269984665640564039457584007913129639347,846,115792089237316195423570985008687907853269984665640564039457584007913129639345,848,115792089237316195423570985008687907853269984665640564039457584007913129639343,850,115792089237316195423570985008687907853269984665640564039457584007913129639341,852,115792089237316195423570985008687907853269984665640564039457584007913129639339,854,115792089237316195423570985008687907853269984665640564039457584007913129639337,856,115792089237316195423570985008687907853269984665640564039457584007913129639335,858,115792089237316195423570985008687907853269984665640564039457584007913129639333,860,115792089237316195423570985008687907853269984665640564039457584007913129639331,862,115792089237316195423570985008687907853269984665640564039457584007913129639329,864,115792089237316195423570985008687907853269984665640564039457584007913129639327,866,115792089237316195423570985008687907853269984665640564039457584007913129639325,868,115792089237316195423570985008687907853269984665640564039457584007913129639323,870,115792089237316195423570985008687907853269984665640564039457584007913129639321,872,115792089237316195423570985008687907853269984665640564039457584007913129639319,874,115792089237316195423570985008687907853269984665640564039457584007913129639317,876,115792089237316195423570985008687907853269984665640564039457584007913129639315,878,115792089237316195423570985008687907853269984665640564039457584007913129639313,880,115792089237316195423570985008687907853269984665640564039457584007913129639311,882,115792089237316195423570985008687907853269984665640564039457584007913129639309,884,115792089237316195423570985008687907853269984665640564039457584007913129639307,886,115792089237316195423570985008687907853269984665640564039457584007913129639305,888,115792089237316195423570985008687907853269984665640564039457584007913129639303,890,115792089237316195423570985008687907853269984665640564039457584007913129639301,892,115792089237316195423570985008687907853269984665640564039457584007913129639299,894,115792089237316195423570985008687907853269984665640564039457584007913129639297,896,115792089237316195423570985008687907853269984665640564039457584007913129639295,898,115792089237316195423570985008687907853269984665640564039457584007913129639293,900,115792089237316195423570985008687907853269984665640564039457584007913129639291,902,115792089237316195423570985008687907853269984665640564039457584007913129639289,904,115792089237316195423570985008687907853269984665640564039457584007913129639287,906,115792089237316195423570985008687907853269984665640564039457584007913129639285,908,115792089237316195423570985008687907853269984665640564039457584007913129639283,910,115792089237316195423570985008687907853269984665640564039457584007913129639281,912,115792089237316195423570985008687907853269984665640564039457584007913129639279,914,115792089237316195423570985008687907853269984665640564039457584007913129639277,916,115792089237316195423570985008687907853269984665640564039457584007913129639275,918,115792089237316195423570985008687907853269984665640564039457584007913129639273,920,115792089237316195423570985008687907853269984665640564039457584007913129639271,922,115792089237316195423570985008687907853269984665640564039457584007913129639269,924,115792089237316195423570985008687907853269984665640564039457584007913129639267,926,115792089237316195423570985008687907853269984665640564039457584007913129639265,928,115792089237316195423570985008687907853269984665640564039457584007913129639263,930,115792089237316195423570985008687907853269984665640564039457584007913129639261,932,115792089237316195423570985008687907853269984665640564039457584007913129639259,934,115792089237316195423570985008687907853269984665640564039457584007913129639257,936,115792089237316195423570985008687907853269984665640564039457584007913129639255,938,115792089237316195423570985008687907853269984665640564039457584007913129639253,940,115792089237316195423570985008687907853269984665640564039457584007913129639251,942,115792089237316195423570985008687907853269984665640564039457584007913129639249,944,115792089237316195423570985008687907853269984665640564039457584007913129639247,946,115792089237316195423570985008687907853269984665640564039457584007913129639245,948,115792089237316195423570985008687907853269984665640564039457584007913129639243,950,115792089237316195423570985008687907853269984665640564039457584007913129639241,952,115792089237316195423570985008687907853269984665640564039457584007913129639239,954,115792089237316195423570985008687907853269984665640564039457584007913129639237,956,115792089237316195423570985008687907853269984665640564039457584007913129639235,958,115792089237316195423570985008687907853269984665640564039457584007913129639233,960,115792089237316195423570985008687907853269984665640564039457584007913129639231,962,115792089237316195423570985008687907853269984665640564039457584007913129639229,964,115792089237316195423570985008687907853269984665640564039457584007913129639227,966,115792089237316195423570985008687907853269984665640564039457584007913129639225,968,115792089237316195423570985008687907853269984665640564039457584007913129639223,970,115792089237316195423570985008687907853269984665640564039457584007913129639221,972,115792089237316195423570985008687907853269984665640564039457584007913129639219,974,115792089237316195423570985008687907853269984665640564039457584007913129639217,976,115792089237316195423570985008687907853269984665640564039457584007913129639215,978,115792089237316195423570985008687907853269984665640564039457584007913129639213,980,115792089237316195423570985008687907853269984665640564039457584007913129639211,982,115792089237316195423570985008687907853269984665640564039457584007913129639209,984,115792089237316195423570985008687907853269984665640564039457584007913129639207,986,115792089237316195423570985008687907853269984665640564039457584007913129639205,988,115792089237316195423570985008687907853269984665640564039457584007913129639203,990,115792089237316195423570985008687907853269984665640564039457584007913129639201,992,115792089237316195423570985008687907853269984665640564039457584007913129639199,994,115792089237316195423570985008687907853269984665640564039457584007913129639197,996,115792089237316195423570985008687907853269984665640564039457584007913129639195,998,115792089237316195423570985008687907853269984665640564039457584007913129639193,1000,115792089237316195423570985008687907853269984665640564039457584007913129639191,1002,115792089237316195423570985008687907853269984665640564039457584007913129639189,1004,115792089237316195423570985008687907853269984665640564039457584007913129639187,1006,115792089237316195423570985008687907853269984665640564039457584007913129639185,1008,115792089237316195423570985008687907853269984665640564039457584007913129639183,1010,115792089237316195423570985008687907853269984665640564039457584007913129639181,1012,115792089237316195423570985008687907853269984665640564039457584007913129639179,1014,115792089237316195423570985008687907853269984665640564039457584007913129639177,1016,115792089237316195423570985008687907853269984665640564039457584007913129639175,1018,115792089237316195423570985008687907853269984665640564039457584007913129639173,1020,115792089237316195423570985008687907853269984665640564039457584007913129639171,1022,115792089237316195423570985008687907853269984665640564039457584007913129639169,1024,115792089237316195423570985008687907853269984665640564039457584007913129639167,1026,115792089237316195423570985008687907853269984665640564039457584007913129639165,1028,115792089237316195423570985008687907853269984665640564039457584007913129639163,1030,115792089237316195423570985008687907853269984665640564039457584007913129639161,1032,115792089237316195423570985008687907853269984665640564039457584007913129639159,1034,115792089237316195423570985008687907853269984665640564039457584007913129639157,1036,115792089237316195423570985008687907853269984665640564039457584007913129639155,1038,115792089237316195423570985008687907853269984665640564039457584007913129639153,1040,115792089237316195423570985008687907853269984665640564039457584007913129639151,1042,115792089237316195423570985008687907853269984665640564039457584007913129639149,1044,115792089237316195423570985008687907853269984665640564039457584007913129639147,1046,115792089237316195423570985008687907853269984665640564039457584007913129639145,1048,115792089237316195423570985008687907853269984665640564039457584007913129639143,1050,115792089237316195423570985008687907853269984665640564039457584007913129639141,1052,115792089237316195423570985008687907853269984665640564039457584007913129639139,1054,115792089237316195423570985008687907853269984665640564039457584007913129639137,1056,115792089237316195423570985008687907853269984665640564039457584007913129639135,1058,115792089237316195423570985008687907853269984665640564039457584007913129639133,1060,115792089237316195423570985008687907853269984665640564039457584007913129639131,1062,115792089237316195423570985008687907853269984665640564039457584007913129639129,1064,115792089237316195423570985008687907853269984665640564039457584007913129639127,1066,115792089237316195423570985008687907853269984665640564039457584007913129639125,1068,115792089237316195423570985008687907853269984665640564039457584007913129639123,1070,115792089237316195423570985008687907853269984665640564039457584007913129639121,1072,115792089237316195423570985008687907853269984665640564039457584007913129639119,1074,115792089237316195423570985008687907853269984665640564039457584007913129639117,1076,115792089237316195423570985008687907853269984665640564039457584007913129639115,1078,115792089237316195423570985008687907853269984665640564039457584007913129639113,1080,115792089237316195423570985008687907853269984665640564039457584007913129639111,1082,115792089237316195423570985008687907853269984665640564039457584007913129639109,1084,115792089237316195423570985008687907853269984665640564039457584007913129639107,1086,115792089237316195423570985008687907853269984665640564039457584007913129639105,1088,115792089237316195423570985008687907853269984665640564039457584007913129639103,1090,115792089237316195423570985008687907853269984665640564039457584007913129639101,1092,115792089237316195423570985008687907853269984665640564039457584007913129639099,1094,115792089237316195423570985008687907853269984665640564039457584007913129639097,1096,115792089237316195423570985008687907853269984665640564039457584007913129639095,1098,115792089237316195423570985008687907853269984665640564039457584007913129639093,1100,115792089237316195423570985008687907853269984665640564039457584007913129639091,1102,115792089237316195423570985008687907853269984665640564039457584007913129639089,1104,115792089237316195423570985008687907853269984665640564039457584007913129639087,1106,115792089237316195423570985008687907853269984665640564039457584007913129639085,1108,115792089237316195423570985008687907853269984665640564039457584007913129639083,1110,115792089237316195423570985008687907853269984665640564039457584007913129639081,1112,115792089237316195423570985008687907853269984665640564039457584007913129639079,1114,115792089237316195423570985008687907853269984665640564039457584007913129639077,1116,115792089237316195423570985008687907853269984665640564039457584007913129639075,1118,115792089237316195423570985008687907853269984665640564039457584007913129639073,1120,115792089237316195423570985008687907853269984665640564039457584007913129639071,1122,115792089237316195423570985008687907853269984665640564039457584007913129639069,1124,115792089237316195423570985008687907853269984665640564039457584007913129639067,1126,115792089237316195423570985008687907853269984665640564039457584007913129639065,1128,115792089237316195423570985008687907853269984665640564039457584007913129639063,1130,115792089237316195423570985008687907853269984665640564039457584007913129639061,1132,115792089237316195423570985008687907853269984665640564039457584007913129639059,1134,115792089237316195423570985008687907853269984665640564039457584007913129639057,1136,115792089237316195423570985008687907853269984665640564039457584007913129639055,1138,115792089237316195423570985008687907853269984665640564039457584007913129639053,1140,115792089237316195423570985008687907853269984665640564039457584007913129639051,1142,115792089237316195423570985008687907853269984665640564039457584007913129639049,1144,115792089237316195423570985008687907853269984665640564039457584007913129639047,1146,115792089237316195423570985008687907853269984665640564039457584007913129639045,1148,115792089237316195423570985008687907853269984665640564039457584007913129639043,1150,115792089237316195423570985008687907853269984665640564039457584007913129639041,1152,115792089237316195423570985008687907853269984665640564039457584007913129639039,1154,115792089237316195423570985008687907853269984665640564039457584007913129639037,1156,115792089237316195423570985008687907853269984665640564039457584007913129639035,1158,115792089237316195423570985008687907853269984665640564039457584007913129639033,1160,115792089237316195423570985008687907853269984665640564039457584007913129639031,1162,115792089237316195423570985008687907853269984665640564039457584007913129639029,1164,115792089237316195423570985008687907853269984665640564039457584007913129639027,1166,115792089237316195423570985008687907853269984665640564039457584007913129639025,1168,115792089237316195423570985008687907853269984665640564039457584007913129639023,1170,115792089237316195423570985008687907853269984665640564039457584007913129639021,1172,115792089237316195423570985008687907853269984665640564039457584007913129639019,1174,115792089237316195423570985008687907853269984665640564039457584007913129639017,1176,115792089237316195423570985008687907853269984665640564039457584007913129639015,1178,115792089237316195423570985008687907853269984665640564039457584007913129639013,1180,115792089237316195423570985008687907853269984665640564039457584007913129639011,1182,115792089237316195423570985008687907853269984665640564039457584007913129639009,1184,115792089237316195423570985008687907853269984665640564039457584007913129639007,1186,115792089237316195423570985008687907853269984665640564039457584007913129639005,1188,115792089237316195423570985008687907853269984665640564039457584007913129639003,1190,115792089237316195423570985008687907853269984665640564039457584007913129639001,1192,115792089237316195423570985008687907853269984665640564039457584007913129638999,1194,115792089237316195423570985008687907853269984665640564039457584007913129638997,1196,115792089237316195423570985008687907853269984665640564039457584007913129638995,1198,115792089237316195423570985008687907853269984665640564039457584007913129638993,1200,115792089237316195423570985008687907853269984665640564039457584007913129638991,1202,115792089237316195423570985008687907853269984665640564039457584007913129638989,1204,115792089237316195423570985008687907853269984665640564039457584007913129638987,1206,115792089237316195423570985008687907853269984665640564039457584007913129638985,1208,115792089237316195423570985008687907853269984665640564039457584007913129638983,1210,115792089237316195423570985008687907853269984665640564039457584007913129638981,1212,115792089237316195423570985008687907853269984665640564039457584007913129638979,1214,115792089237316195423570985008687907853269984665640564039457584007913129638977,1216,115792089237316195423570985008687907853269984665640564039457584007913129638975,1218,115792089237316195423570985008687907853269984665640564039457584007913129638973,1220,115792089237316195423570985008687907853269984665640564039457584007913129638971,1222,115792089237316195423570985008687907853269984665640564039457584007913129638969,1224,115792089237316195423570985008687907853269984665640564039457584007913129638967,1226,115792089237316195423570985008687907853269984665640564039457584007913129638965,1228,115792089237316195423570985008687907853269984665640564039457584007913129638963,1230,115792089237316195423570985008687907853269984665640564039457584007913129638961,1232,115792089237316195423570985008687907853269984665640564039457584007913129638959,1234,115792089237316195423570985008687907853269984665640564039457584007913129638957,1236,115792089237316195423570985008687907853269984665640564039457584007913129638955,1238,115792089237316195423570985008687907853269984665640564039457584007913129638953,1240,115792089237316195423570985008687907853269984665640564039457584007913129638951,1242,115792089237316195423570985008687907853269984665640564039457584007913129638949,1244,115792089237316195423570985008687907853269984665640564039457584007913129638947,1246,115792089237316195423570985008687907853269984665640564039457584007913129638945,1248,115792089237316195423570985008687907853269984665640564039457584007913129638943,1250,115792089237316195423570985008687907853269984665640564039457584007913129638941,1252,115792089237316195423570985008687907853269984665640564039457584007913129638939,1254,115792089237316195423570985008687907853269984665640564039457584007913129638937,1256,115792089237316195423570985008687907853269984665640564039457584007913129638935,1258,115792089237316195423570985008687907853269984665640564039457584007913129638933,1260,115792089237316195423570985008687907853269984665640564039457584007913129638931,1262,115792089237316195423570985008687907853269984665640564039457584007913129638929,1264,115792089237316195423570985008687907853269984665640564039457584007913129638927,1266,115792089237316195423570985008687907853269984665640564039457584007913129638925,1268,115792089237316195423570985008687907853269984665640564039457584007913129638923,1270,115792089237316195423570985008687907853269984665640564039457584007913129638921,1272,115792089237316195423570985008687907853269984665640564039457584007913129638919,1274,115792089237316195423570985008687907853269984665640564039457584007913129638917,1276,115792089237316195423570985008687907853269984665640564039457584007913129638915,1278,115792089237316195423570985008687907853269984665640564039457584007913129638913], ⟨2999,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩ 2 []

-- txBeatsBlock
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true (some 115792089237316195423570985008687907853269984665640564039457584007913129639895) none
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,43], ⟨3059,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [(131,(some 7)),(730750818665451459101842416358141509827966274873,(some 701))], [(137,(some 11)),(730750818665451459101842416358141509827966274873,(some 709))]⟩
  ⟨4, [701,43], ⟨59,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [(131,(some 7)),(730750818665451459101842416358141509827966274873,(some 701))], [(137,(some 11)),(730750818665451459101842416358141509827966274873,(some 709))]⟩ 0 []

-- blockBeatsWitness
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true (some 115792089237316195423570985008687907853269984665640564039457584007913129639895) none
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,47], ⟨101,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [(131,(some 7))], [(137,(some 11)),(730750818665451459101842416358141509827966274873,(some 709))]⟩
  ⟨4, [709,47], ⟨1,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [(131,(some 7))], [(137,(some 11)),(730750818665451459101842416358141509827966274873,(some 709))]⟩ 0 []

-- txTombstone
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true (some 115792089237316195423570985008687907853269984665640564039457584007913129639895) none
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,53], ⟨3000,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [(131,(some 7)),(730750818665451459101842416358141509827966274873,none)], [(730750818665451459101842416358141509827966274873,(some 709))]⟩
  ⟨4, [0,53], ⟨0,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [(131,(some 7)),(730750818665451459101842416358141509827966274873,none)], [(730750818665451459101842416358141509827966274873,(some 709))]⟩ 0 []

-- blockTombstone
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,59], ⟨100,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], [(137,(some 11)),(730750818665451459101842416358141509827966274873,none)]⟩
  ⟨4, [0,59], ⟨0,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], [(137,(some 11)),(730750818665451459101842416358141509827966274873,none)]⟩ 0 []

-- absentWitness
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true none none
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,61], ⟨3021,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨4, [0,61], ⟨21,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]

-- presentZero
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true (some 0) none
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,67,71], ⟨100,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨4, [0,67,71], ⟨0,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]

-- coldMissingRoot
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,73], ⟨3021,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨3, [73], ⟨21,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], []⟩ 3 [730750818665451459101842416358141509827966274873]

-- warmMissingRoot
#guard checkCertifiedBalance [0,91,254,49,254] 100 3000 true none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,79], ⟨101,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨3, [79], ⟨1,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], []⟩ 3 [730750818665451459101842416358141509827966274873]

-- zeroWarmTariff
#guard checkCertifiedBalance [0,91,254,49,254] 0 19 true none none
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,83], ⟨0,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨4, [0,83], ⟨0,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]

-- wideColdTariff
#guard checkCertifiedBalance [0,91,254,49,254] 17 115792089237316195423570985008687907853269984665640564039457584007913129640047 true (some 115792089237316195423570985008687907853269984665640564039457584007913129639895) none
  ⟨3, [57896044618658097713354767938921374936259391147724041040112522374900539723065,89], ⟨115792089237316195423570985008687907853269984665640564039457584007913129640070,31,37,-3,7,11⟩, [197], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151], [149], [], []⟩
  ⟨4, [115792089237316195423570985008687907853269984665640564039457584007913129639895,89], ⟨23,31,37,-3,7,11⟩, [197,730750818665451459101842416358141509827966274873], [(131,115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,195], [(105,[107],[190,0,239])], [113], [169,0,189,255], [151,730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
end CertifiedBalance

section CertifiedTerminalMemory

open STFSpec.Vm.Instructions (Handler Ops opImplementation
  return_run_first_underflow return_run_second_underflow return_run_oog return_run_success
  revert_run_first_underflow revert_run_second_underflow revert_run_oog revert_run_success)

private inductive TerminalMemoryOp where
  | return_
  | revert

private def TerminalMemoryOp.raw {m : Type → Type} [Monad m] : TerminalMemoryOp → Handler m
  | .return_ => STFSpec.Vm.Instructions.return_
  | .revert => STFSpec.Vm.Instructions.revert

private abbrev TerminalMemoryOp.price (op : TerminalMemoryOp) (ctx : FrameCtx) (cost : Nat) : Nat :=
  match op with
  | .return_ => ctx.config.costs.zero + cost
  | .revert => cost

private theorem terminalMemoryWindow (ctx : FrameCtx) (memory : Memory) (offset width : U256) :
    let quote := calculateGasExtendMemory ctx.config memory [(offset, width)]
    let expanded := memory.expand quote.expandBy
      (calculateGasExtendMemory_aligned ctx.config memory [(offset, width)])
    width.toNat = 0 ∨ offset.toNat + width.toNat ≤ expanded.size := by
  dsimp only
  rw [← Memory.length_toBytes, Memory.toBytes_expand, List.length_append,
    Memory.length_toBytes, List.length_replicate]
  exact calculateGasExtendMemory_covers ctx.config memory [(offset, width)] offset width (by simp)

private def terminalMemoryPopFrameReference (frame : Frame) :
    Except (Frame × ExceptionalHalt) (U256 × Frame) :=
  match frame.stack.pop with
  | .error fault => .error (frame, fault)
  | .ok (value, stack) => .ok (value, { frame with stack })

/-- An empty frame retains its original stack. The nonempty arm transfers the stack. -/
private def terminalMemoryPopFrame (frame : Frame) : Except (Frame × ExceptionalHalt) (U256 × Frame) :=
  if nonempty : 0 < frame.stack.size then
    match popped : frame.stack.pop with
    | .error fault => False.elim (wordPopNotError frame.stack fault (Nat.ne_of_gt nonempty) popped)
    | .ok (value, stack) => .ok (value, { frame with stack })
  else
    terminalMemoryPopFrameReference frame

private theorem terminalMemoryPopFrame_eq_reference (frame : Frame) :
    terminalMemoryPopFrame frame = terminalMemoryPopFrameReference frame := by
  unfold terminalMemoryPopFrame
  split
  · rename_i nonempty
    unfold terminalMemoryPopFrameReference
    split
    · rename_i fault rejected
      exact False.elim (wordPopNotError frame.stack fault (Nat.ne_of_gt nonempty) rejected)
    · rename_i value stack popped
      rw [popped]
  · rfl

private theorem terminalMemoryPopFrame_meter (opening : Frame) :
    (match terminalMemoryPopFrame opening with
    | .error (reached, _) | .ok (_, reached) => reached.gasMeter) = opening.gasMeter := by
  rw [terminalMemoryPopFrame_eq_reference]
  unfold terminalMemoryPopFrameReference
  cases opening.stack.pop with
  | error fault => rfl
  | ok pair =>
    cases pair
    rfl

/-- Pop offset and width, pay the selected price, and produce the exact terminal window. -/
private def terminalMemoryResult (op : TerminalMemoryOp) (ctx : FrameCtx) (opening : Frame) :
    StepResult ctx :=
  match terminalMemoryPopFrame opening with
  | .error (reached, fault) => .halt reached fault
  | .ok (offset, first) =>
    match terminalMemoryPopFrame first with
    | .error (reached, fault) => .halt reached fault
    | .ok (width, residual) =>
      let quote := calculateGasExtendMemory ctx.config residual.memory [(offset, width)]
      match chargeGas residual.gasMeter (op.price ctx quote.cost) with
      | .error fault => .halt residual fault
      | .ok gasMeter =>
        let memory := residual.memory.expand quote.expandBy
          (calculateGasExtendMemory_aligned ctx.config residual.memory [(offset, width)])
        let output := memory.readBytes offset.toNat width.toNat
          (terminalMemoryWindow ctx residual.memory offset width)
        let terminal := { residual with gasMeter, memory }
        match op with
        | .return_ => .stop terminal output
        | .revert => .revert terminal output

private def terminalMemoryPotential {ctx : FrameCtx} (opening : Frame) : StepResult ctx → Prop
  | .stop reached _ | .revert reached _ | .halt reached _ =>
    reached.gasMeter.phi ≤ opening.gasMeter.phi
  | _ => False

private theorem terminalMemoryResult_certifies (op : TerminalMemoryOp) (ctx : FrameCtx) (opening : Frame) :
    OpcodeCoordinates opening (terminalMemoryResult op ctx opening) ∧
      terminalMemoryPotential opening (terminalMemoryResult op ctx opening) := by
  unfold terminalMemoryResult
  split
  · rename_i reached fault firstPop
    have meter := terminalMemoryPopFrame_meter opening
    rw [firstPop] at meter
    change reached.gasMeter = opening.gasMeter at meter
    have baseline := congrArg GasMeter.stateGasBaseline meter
    have committed := congrArg GasMeter.stateGasCommittedSpill meter
    exact And.intro (SettlementCoordinates.mk baseline committed) (Nat.le_of_eq (congrArg GasMeter.phi meter))
  · rename_i offset first firstPop
    have firstMeter := terminalMemoryPopFrame_meter opening
    rw [firstPop] at firstMeter
    change first.gasMeter = opening.gasMeter at firstMeter
    split
    · rename_i reached fault secondPop
      have meter := terminalMemoryPopFrame_meter first
      rw [secondPop] at meter
      change reached.gasMeter = first.gasMeter at meter
      have same := meter.trans firstMeter
      have baseline := congrArg GasMeter.stateGasBaseline same
      have committed := congrArg GasMeter.stateGasCommittedSpill same
      exact And.intro (SettlementCoordinates.mk baseline committed) (Nat.le_of_eq (congrArg GasMeter.phi same))
    · rename_i width residual secondPop
      have meter := terminalMemoryPopFrame_meter first
      rw [secondPop] at meter
      change residual.gasMeter = first.gasMeter at meter
      have same := meter.trans firstMeter
      dsimp only
      split
      · have baseline := congrArg GasMeter.stateGasBaseline same
        have committed := congrArg GasMeter.stateGasCommittedSpill same
        exact And.intro (SettlementCoordinates.mk baseline committed) (Nat.le_of_eq (congrArg GasMeter.phi same))
      · rename_i paid charged
        have result := (certifiedPushCharge _ _ _ charged).2
        have baseline := congrArg GasMeter.stateGasBaseline result
        have committed := congrArg GasMeter.stateGasCommittedSpill result
        change paid.stateGasBaseline = residual.gasMeter.stateGasBaseline at baseline
        change paid.stateGasCommittedSpill = residual.gasMeter.stateGasCommittedSpill at committed
        have baseline := baseline.trans (congrArg GasMeter.stateGasBaseline same)
        have committed := committed.trans (congrArg GasMeter.stateGasCommittedSpill same)
        have spent := chargeGas_phi _ _ _ charged
        have bounded : paid.phi ≤ opening.gasMeter.phi := by rw [← same, ← spent]; omega
        cases op <;> exact And.intro (SettlementCoordinates.mk baseline committed) bounded

private def certifyTerminalMemory (op : TerminalMemoryOp) (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  ⟨terminalMemoryResult op ctx opening, (terminalMemoryResult_certifies op ctx opening).1⟩

private def terminalMemoryInstruction {m : Type → Type} [Monad m]
    (op : TerminalMemoryOp) (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  pure (certifyTerminalMemory op ctx opening)

private theorem terminalMemoryInstruction_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (op : TerminalMemoryOp) (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> terminalMemoryInstruction (m := m) op ctx opening = op.raw ctx opening := by
  rw [terminalMemoryInstruction, map_pure]
  have rawReturn : TerminalMemoryOp.raw (m := m) .return_ = Instructions.return_ := rfl
  have rawRevert : TerminalMemoryOp.raw (m := m) .revert = Instructions.revert := rfl
  funext world
  change pure (Except.ok (terminalMemoryResult op ctx opening, world)) =
    ((TerminalMemoryOp.raw op ctx opening).run world).run
  simp only [terminalMemoryResult, terminalMemoryPopFrame_eq_reference, terminalMemoryPopFrameReference]
  cases first : opening.stack.pop with
  | error fault =>
    have underflow := ((Stack.pop_eq_error_iff opening.stack fault).mp first).2
    subst fault
    cases op
    · simpa only [first, rawReturn] using
        (return_run_first_underflow ctx opening world first).symm
    · simpa only [first, rawRevert] using
        (revert_run_first_underflow ctx opening world first).symm
  | ok pair =>
    rcases pair with ⟨offset, tail⟩
    cases second : tail.pop with
    | error fault =>
      have underflow := ((Stack.pop_eq_error_iff tail fault).mp second).2
      subst fault
      cases op
      · simpa only [first, second, rawReturn] using
          (return_run_second_underflow ctx opening world offset tail first second).symm
      · simpa only [first, second, rawRevert] using
          (revert_run_second_underflow ctx opening world offset tail first second).symm
    | ok pair =>
      rcases pair with ⟨width, residual⟩
      let quote := calculateGasExtendMemory ctx.config opening.memory [(offset, width)]
      cases op
      case return_ =>
        by_cases enough : ctx.config.costs.zero + quote.cost ≤ opening.gasMeter.gasLeft
        · have paid := chargeGas_of_le opening.gasMeter (ctx.config.costs.zero + quote.cost) enough
          dsimp only [quote] at paid
          simpa only [first, second, TerminalMemoryOp.price,
            rawReturn, paid] using
            (return_run_success ctx opening world offset width tail residual first second enough).symm
        · have short := Nat.lt_of_not_ge enough
          have denied := (chargeGas_eq_error_iff opening.gasMeter (ctx.config.costs.zero + quote.cost) .outOfGas).2
            ⟨short, rfl⟩
          dsimp only [quote] at denied
          simpa only [first, second, TerminalMemoryOp.price,
            rawReturn, denied] using
            (return_run_oog ctx opening world offset width tail residual first second short).symm
      case revert =>
        by_cases enough : quote.cost ≤ opening.gasMeter.gasLeft
        · have paid := chargeGas_of_le opening.gasMeter quote.cost enough
          dsimp only [quote] at paid
          simpa only [first, second, TerminalMemoryOp.price,
            rawRevert, paid] using
            (revert_run_success ctx opening world offset width tail residual first second enough).symm
        · have short := Nat.lt_of_not_ge enough
          have denied := (chargeGas_eq_error_iff opening.gasMeter quote.cost .outOfGas).2 ⟨short, rfl⟩
          dsimp only [quote] at denied
          simpa only [first, second, TerminalMemoryOp.price,
            rawRevert, denied] using
            (revert_run_oog ctx opening world offset width tail residual first second short).symm

/-- Select RETURN and REVERT over the existing local producers. -/
private def terminalMemoryOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .return_, ctx, opening => some (terminalMemoryInstruction .return_ ctx opening)
  | .revert, ctx, opening => some (terminalMemoryInstruction .revert ctx opening)
  | other, ctx, opening => balanceOverrides other ctx opening

private theorem terminalMemoryOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (terminalMemoryOverrides (m := m) op ctx opening).isSome =
      ((balanceOverrides (m := m) op ctx opening).isSome || op.toByte == 0xf3 || op.toByte == 0xfd) := by
  cases op <;> rfl

private theorem terminalMemoryOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : terminalMemoryOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact balanceOverrides_erases _ _ _ _ found
  · simp only [terminalMemoryOverrides, Option.some.injEq] at found
    subst action
    exact terminalMemoryInstruction_erases .return_ ctx opening
  · simp only [terminalMemoryOverrides, Option.some.injEq] at found
    subst action
    exact terminalMemoryInstruction_erases .revert ctx opening

private theorem terminalMemoryFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, terminalMemoryOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction terminalMemoryOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases terminalMemoryOverrides fallback terminalMemoryOverrides_erases otherwise)
    ctx opening

private theorem terminalMemoryFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, terminalMemoryOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction terminalMemoryOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (terminalMemoryFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private theorem terminalMemory_nonincreasing (op : TerminalMemoryOp) (ctx : FrameCtx) (opening : Frame) :
    terminalMemoryPotential opening (certifyTerminalMemory op ctx opening).val :=
  (terminalMemoryResult_certifies op ctx opening).2

private def terminalMemoryTestBytes : List UInt8 :=
  (List.range 32).map (fun n ↦ UInt8.ofNat (n + 193))

private def terminalMemoryTestMemory : Memory :=
  let expanded := Memory.empty.expand 32 (by decide)
  have size : expanded.size = 32 := by
    rw [← Memory.length_toBytes expanded]
    unfold expanded
    rw [Memory.toBytes_expand, Memory.toBytes_empty]
    rfl
  expanded.write 0 (Bytes.ofList terminalMemoryTestBytes) (Or.inr (by
    rw [size]
    decide))

private def terminalMemoryTestStack (words : List Nat) : Option Stack :=
  words.reverse.foldlM (fun stack word ↦ (stack.push (U256.ofNat word)).toOption) Stack.empty

private def terminalMemoryTestFrameModel (f : Frame) :=
  (f.pc, f.stack.toList.map U256.toNat, meterFields f.gasMeter, f.memory.toBytes,
    f.returnData.toList, f.accountsToDelete.toList.map Address.toNat,
    f.logs.toList.map (fun entry ↦ (entry.address.toNat, entry.topics.toList.map Hash32.toNat, entry.data.toList)),
    f.accessedAddresses.toList.map Address.toNat,
    f.accessedStorageKeys.toList.map (fun (a, k) ↦ (a.toNat, k.toNat)))

private def terminalMemoryTestResult {ctx : FrameCtx} (result : StepResult ctx) :
    Option (Nat × Frame × List UInt8) :=
  match result with
  | .stop reached output => some (0, reached, output.toList)
  | .revert reached output => some (1, reached, output.toList)
  | .halt reached .stackUnderflow => some (2, reached, [])
  | .halt reached .outOfGas => some (3, reached, [])
  | _ => none

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def terminalMemoryTest (op : Ops) (zeroPrice gas : Nat) (words : List Nat)
    (tag gasAfter : Nat) (wordsAfter : List Nat) (grew : Bool) (out : List UInt8) : Bool := Id.run do
  let some stack := terminalMemoryTestStack words | return false
  let some desired := terminalMemoryTestStack wordsAfter | return false
  let cfg := { preparationTestConfig with costs.zero := zeroPrice, costs.memoryPerWord := 3 }
  let ctx := { testContext cfg none true with isStatic := true }
  let key := (Address.ofNat 131, (FixedBytes.ofNat 137 : Bytes32))
  let entry : Log := ⟨Address.ofNat 139, #[Hash32.ofBytes32 (FixedBytes.ofNat 149)],
    Bytes.ofList [0x00, 0x80, 0xff]⟩
  let opening := { testFrame gas with
    pc := 59
    stack
    memory := terminalMemoryTestMemory
    accountsToDelete := (∅ : AddrSet).insert (Address.ofNat 151)
    accessedAddresses := (∅ : AddrSet).insert (Address.ofNat 157)
    accessedStorageKeys := (∅ : SlotSet).insert key
    logs := .leaf [entry] }
  let expected := { opening with
    stack := desired
    gasMeter.gasLeft := gasAfter
    memory := if grew then terminalMemoryTestMemory.expand 32 (by decide) else terminalMemoryTestMemory }
  let some selected := terminalMemoryOverrides (m := Probe) op ctx opening | return false
  let world := testInitial 173
  let initialCache : List (List UInt8 × MeterFields) := [([179, 0, 181], meterFields opening.gasMeter)]
  let compare (observed : Except VmFault (StepResult ctx × VmWorld Probe) ×
      List (List UInt8 × MeterFields)) : Bool :=
    match observed with
    | (.ok (result, retained), cache) =>
      match terminalMemoryTestResult result with
      | some (kind, reached, output) =>
        kind == tag && terminalMemoryTestFrameModel reached == terminalMemoryTestFrameModel expected &&
        output == out && jumpTestWorldModel retained == jumpTestWorldModel world && cache == initialCache
      | _ => false
    | _ => false
  let render (packed : {result : StepResult ctx // OpcodeCoordinates opening result}) :=
    eraseOpcode (certifyOpcode packed)
  let certified := ((((render <$> selected).run world).run).run initialCache)
  let raw := (((opImplementation op ctx opening).run world).run).run initialCache
  return compare certified && compare raw

private def terminalMemoryMaxWord : Nat := 2 ^ 256 - 1

#guard terminalMemoryTest .return_ 0 0 [] 2 0 [] false []
#guard terminalMemoryTest .revert 0 0 [] 2 0 [] false []
#guard terminalMemoryTest .return_ 0 0 [terminalMemoryMaxWord] 2 0 [] false []
#guard terminalMemoryTest .revert 0 0 [terminalMemoryMaxWord] 2 0 [] false []
#guard terminalMemoryTest .return_ 0 3 [31, 2, 61] 0 0 [61] true [224, 0]
#guard terminalMemoryTest .revert 0 3 [31, 2, 61] 1 0 [61] true [224, 0]
#guard terminalMemoryTest .return_ 7 14 [terminalMemoryMaxWord, 0, 61] 0 0 [61] false []
#guard terminalMemoryTest .revert 7 7 [terminalMemoryMaxWord, 0, 61] 1 0 [61] false []
#guard terminalMemoryTest .return_ 7 13 [terminalMemoryMaxWord, 0, 61] 3 13 [61] false []
#guard terminalMemoryTest .revert 7 6 [terminalMemoryMaxWord, 0, 61] 3 6 [61] false []
#guard terminalMemoryTest .return_ 0 123 [terminalMemoryMaxWord, 1, 61] 3 123 [61] false []
#guard terminalMemoryTest .revert 0 123 [terminalMemoryMaxWord, 1, 61] 3 123 [61] false []

end CertifiedTerminalMemory

private def deferCertifiedOpcode {m : Type → Type} [Monad m] {ctx : FrameCtx}
    (opening : Frame) (produce : (frame : Frame) → {result : StepResult ctx // OpcodeCoordinates frame result}) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  fun world ↦ pure (produce opening, world)

private theorem deferCertifiedOpcode_eq {m : Type → Type} [Monad m] {ctx : FrameCtx}
    (opening : Frame) (produce : (frame : Frame) → {result : StepResult ctx // OpcodeCoordinates frame result}) :
    deferCertifiedOpcode (m := m) opening produce = pure (produce opening) := rfl

section CertifiedSizeWords

open STFSpec.Vm.Instructions (Ops Handler opImplementation calldatasize codesize returndatasize msize)

private inductive SizeWordOp where
  | calldatasize | codesize | returndatasize | msize

private def sizeWordOp : Ops → Option SizeWordOp
  | .calldatasize => some .calldatasize
  | .codesize => some .codesize
  | .returndatasize => some .returndatasize
  | .msize => some .msize
  | _ => none

private def sizeWordPrice (ctx : FrameCtx) : SizeWordOp → Nat
  | .calldatasize => ctx.config.costs.opcodeCallDataSize
  | .codesize => ctx.config.costs.opcodeCodeSize
  | .returndatasize => ctx.config.costs.opcodeReturnDataSize
  | .msize => ctx.config.costs.opcodeMsize

private def sizeWordCount (ctx : FrameCtx) (opening : Frame) : SizeWordOp → Nat
  | .calldatasize => ctx.callData.size
  | .codesize => ctx.code.size
  | .returndatasize => opening.returnData.size
  | .msize => opening.memory.size

private def sizeWordHandler {m : Type → Type} [Monad m] : SizeWordOp → Handler m
  | .calldatasize => calldatasize
  | .codesize => codesize
  | .returndatasize => returndatasize
  | .msize => msize

/-- Charge the selected execution price, then push the modular byte count. -/
private def sizeWordResult (selected : SizeWordOp) (ctx : FrameCtx) (opening : Frame) : StepResult ctx :=
  match chargeGas opening.gasMeter (sizeWordPrice ctx selected) with
  | .error fault => .halt opening fault
  | .ok meter =>
    let paid := { opening with gasMeter := meter }
    let word := U256.ofNat (sizeWordCount ctx opening selected)
    if full : paid.stack.size = 1024 then
      .halt paid .stackOverflow
    else
      match pushed : paid.stack.push word with
      | .error fault => False.elim (full ((Stack.push_eq_error_iff paid.stack word fault).mp pushed).1)
      | .ok stack => .continue { paid with stack, pc := paid.pc + 1 }

private theorem sizeWordResult_coordinates (selected : SizeWordOp) (ctx : FrameCtx) (opening : Frame) :
    OpcodeCoordinates opening (sizeWordResult selected ctx opening) := by
  unfold sizeWordResult
  split
  · exact ⟨rfl, rfl⟩
  · rename_i meter charged
    have same := (certifiedPushCharge _ _ _ charged).2
    have baseline := congrArg GasMeter.stateGasBaseline same
    have committed := congrArg GasMeter.stateGasCommittedSpill same
    dsimp only
    split
    · exact ⟨baseline, committed⟩
    · rename_i full
      split
      · rename_i fault pushed
        exact False.elim (full ((Stack.push_eq_error_iff _ _ fault).mp pushed).1)
      · exact ⟨baseline, committed⟩

private def certifySizeWord (selected : SizeWordOp) (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  ⟨sizeWordResult selected ctx opening, sizeWordResult_coordinates selected ctx opening⟩

private theorem certifySizeWord_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (selected : SizeWordOp) (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> (pure (certifySizeWord selected ctx opening) : VmM m _) =
      sizeWordHandler selected ctx opening := by
  rw [map_pure]
  cases selected <;> rfl

private theorem sizeWordOp_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (selected : SizeWordOp) (ctx : FrameCtx) (opening : Frame)
    (found : sizeWordOp op = some selected) :
    opImplementation (m := m) op ctx opening = sizeWordHandler selected ctx opening := by
  cases op <;> simp only [sizeWordOp] at found <;> cases found <;> rfl

/-- Add the four byte-size words to the owner-local overrides. -/
private def sizeWordOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match sizeWordOp op with
    | some selected => some (deferCertifiedOpcode opening (certifySizeWord selected ctx))
    | none => terminalMemoryOverrides op ctx opening

private theorem sizeWordOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (sizeWordOverrides (m := m) op ctx opening).isSome =
      ((terminalMemoryOverrides (m := m) op ctx opening).isSome ||
        [0x36, 0x38, 0x3d, 0x59].contains op.toByte) := by
  cases op <;> rfl

private theorem sizeWordOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : sizeWordOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases selected : sizeWordOp op with
  | none =>
    exact terminalMemoryOverrides_erases op ctx opening action
      (by simpa only [sizeWordOverrides, selected] using found)
  | some chosen =>
    simp only [sizeWordOverrides, selected, Option.some.injEq] at found
    rw [← found, deferCertifiedOpcode_eq, certifySizeWord_erases,
      sizeWordOp_action op chosen ctx opening selected]

private theorem sizeWordFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, sizeWordOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction sizeWordOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases sizeWordOverrides fallback sizeWordOverrides_erases otherwise)
    ctx opening

private theorem sizeWordFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, sizeWordOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction sizeWordOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (sizeWordFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private def sizeWordPayment {ctx : FrameCtx} (opening : Frame) (price : Nat) : StepResult ctx → Prop
  | .continue reached => reached.gasMeter.phi + price = opening.gasMeter.phi
  | .halt reached _ => reached.gasMeter.phi ≤ opening.gasMeter.phi
  | _ => False

private theorem sizeWordResult_pays (selected : SizeWordOp) (ctx : FrameCtx) (opening : Frame) :
    sizeWordPayment opening (sizeWordPrice ctx selected) (sizeWordResult selected ctx opening) := by
  unfold sizeWordResult
  split
  · exact Nat.le_refl _
  · rename_i meter charged
    have paid := chargeGas_phi _ _ _ charged
    dsimp only
    split
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq paid)
    · rename_i full
      split
      · rename_i fault pushed
        exact False.elim (full ((Stack.push_eq_error_iff _ _ fault).mp pushed).1)
      · exact paid

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def checkSizeWordFetch (code callData : List UInt8) (prices : Nat × Nat × Nat × Nat)
    (blank : Bool) (depth pc gas tag reachedPc remaining : Nat) (pushed : Option Nat) : Bool := Id.run do
  let base := pushTestContext code
  let (callPrice, codePrice, returnPrice, memoryPrice) := prices
  let ctx := { base with
    callData := Bytes.ofList callData
    config.costs.opcodeCallDataSize := callPrice
    config.costs.opcodeCodeSize := codePrice
    config.costs.opcodeReturnDataSize := returnPrice
    config.costs.opcodeMsize := memoryPrice }
  let words := contextTestWords depth
  let opening := { jumpTestFrame gas (pushTestStack words) with
    pc
    memory := if blank then Memory.empty else terminalMemoryTestMemory
    returnData := if blank then Bytes.empty else Bytes.ofList [0, 0x80, 0xff]
    gasMeter := ⟨gas, 89, 2^256 + 31, -59, 97, 2^256 + 103⟩ }
  let expectedStack := pushTestStack (pushed.elim words (· :: words))
  let target := { opening with pc := reachedPc, gasMeter.gasLeft := remaining, stack := expectedStack }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode
    (overrideCertifiedInstruction sizeWordOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    let expected := some (tag, jumpTestFrameModel target)
    fixedStackTestModel (eraseOpcode selected) == expected &&
      fixedStackTestModel result == expected &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

private def checkSizeWordFallback : Bool := Id.run do
  let ctx := pushTestContext [0x43]
  let opening := jumpTestFrame 19 Stack.empty
  let initial := testInitial 20
  let run (fault : Bool) := fetchCertifiedOpcode (overrideCertifiedInstruction sizeWordOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    pushTestModel (eraseOpcode selected) == some (3, jumpTestFrameModel opening, [0x43]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial && successCache == reached && failureCache == reached
  | _, _ => false

private def sizeWordOverrideCount : Nat :=
  let ctx := pushTestContext []
  let opening := jumpTestFrame 0 Stack.empty
  ((List.range 256).filter fun byte =>
    ((Ops.ofByte? (UInt8.ofNat byte)).bind fun op => sizeWordOverrides (m := Probe) op ctx opening).isSome).length

#guard sizeWordOverrideCount == 115
#guard checkSizeWordFallback
#guard (U256.ofNat (2^256 + 5)).toNat == 5

#guard checkSizeWordFetch [0, 91, 54, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  0 2 2 0 3 0 (some 7)
#guard checkSizeWordFetch [0, 91, 54, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  2 2 1 1 2 1 none
#guard checkSizeWordFetch [0, 91, 54, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1023 2 9 0 3 7 (some 7)
#guard checkSizeWordFetch [0, 91, 54, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1024 2 5 3 2 3 none
#guard checkSizeWordFetch [0, 91, 54, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1024 2 0 1 2 0 none
#guard checkSizeWordFetch [54] [] (2, 2, 2, 2) true
  3 0 2 0 1 0 (some 0)
#guard checkSizeWordFetch [0, 91, 54, 254, 80] [0, 128, 255, 17, 34, 51, 68] (3, 5, 7, 115792089237316195423570985008687907853269984665640564039457584007913129639947) false
  2 2 3 0 3 0 (some 7)
#guard checkSizeWordFetch [0, 91, 54, 254, 80] [0, 128, 255, 17, 34, 51, 68] (0, 5, 7, 115792089237316195423570985008687907853269984665640564039457584007913129639947) false
  3 2 0 0 3 0 (some 7)
#guard checkSizeWordFetch [0, 91, 56, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  0 2 2 0 3 0 (some 5)
#guard checkSizeWordFetch [0, 91, 56, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  2 2 1 1 2 1 none
#guard checkSizeWordFetch [0, 91, 56, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1023 2 9 0 3 7 (some 5)
#guard checkSizeWordFetch [0, 91, 56, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1024 2 5 3 2 3 none
#guard checkSizeWordFetch [0, 91, 56, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1024 2 0 1 2 0 none
#guard checkSizeWordFetch [56] [] (2, 2, 2, 2) true
  3 0 2 0 1 0 (some 1)
#guard checkSizeWordFetch [0, 91, 56, 254, 80] [0, 128, 255, 17, 34, 51, 68] (3, 5, 7, 115792089237316195423570985008687907853269984665640564039457584007913129639947) false
  2 2 5 0 3 0 (some 5)
#guard checkSizeWordFetch [0, 91, 56, 254, 80] [0, 128, 255, 17, 34, 51, 68] (3, 0, 7, 115792089237316195423570985008687907853269984665640564039457584007913129639947) false
  3 2 0 0 3 0 (some 5)
#guard checkSizeWordFetch [0, 91, 61, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  0 2 2 0 3 0 (some 3)
#guard checkSizeWordFetch [0, 91, 61, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  2 2 1 1 2 1 none
#guard checkSizeWordFetch [0, 91, 61, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1023 2 9 0 3 7 (some 3)
#guard checkSizeWordFetch [0, 91, 61, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1024 2 5 3 2 3 none
#guard checkSizeWordFetch [0, 91, 61, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1024 2 0 1 2 0 none
#guard checkSizeWordFetch [61] [] (2, 2, 2, 2) true
  3 0 2 0 1 0 (some 0)
#guard checkSizeWordFetch [0, 91, 61, 254, 80] [0, 128, 255, 17, 34, 51, 68] (3, 5, 7, 115792089237316195423570985008687907853269984665640564039457584007913129639947) false
  2 2 7 0 3 0 (some 3)
#guard checkSizeWordFetch [0, 91, 61, 254, 80] [0, 128, 255, 17, 34, 51, 68] (3, 5, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639947) false
  3 2 0 0 3 0 (some 3)
#guard checkSizeWordFetch [0, 91, 89, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  0 2 2 0 3 0 (some 32)
#guard checkSizeWordFetch [0, 91, 89, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  2 2 1 1 2 1 none
#guard checkSizeWordFetch [0, 91, 89, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1023 2 9 0 3 7 (some 32)
#guard checkSizeWordFetch [0, 91, 89, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1024 2 5 3 2 3 none
#guard checkSizeWordFetch [0, 91, 89, 254, 80] [0, 128, 255, 17, 34, 51, 68] (2, 2, 2, 2) false
  1024 2 0 1 2 0 none
#guard checkSizeWordFetch [89] [] (2, 2, 2, 2) true
  3 0 2 0 1 0 (some 0)
#guard checkSizeWordFetch [0, 91, 89, 254, 80] [0, 128, 255, 17, 34, 51, 68] (3, 5, 7, 115792089237316195423570985008687907853269984665640564039457584007913129639947) false
  2 2 115792089237316195423570985008687907853269984665640564039457584007913129639947 0 3 0 (some 32)
#guard checkSizeWordFetch [0, 91, 89, 254, 80] [0, 128, 255, 17, 34, 51, 68] (3, 5, 7, 0) false
  3 2 0 0 3 0 (some 32)

end CertifiedSizeWords


section CertifiedTransientStorage

open STFSpec.Vm.Instructions (Ops Handler opImplementation tload tstore)

private theorem transientPopEmpty (stack : Stack) (empty : stack.size = 0) :
    stack.pop = .error .stackUnderflow := by
  rw [Stack.size_eq_length_toList] at empty
  exact (Stack.pop_eq_error_iff stack .stackUnderflow).mpr ⟨List.length_eq_zero_iff.mp empty, rfl⟩

private theorem transientPopNonempty (stack : Stack) (fault : ExceptionalHalt)
    (nonempty : stack.size ≠ 0) (popped : stack.pop = .error fault) : False := by
  have empty := ((Stack.pop_eq_error_iff stack fault).mp popped).1
  apply nonempty
  simp [Stack.size_eq_length_toList, empty]

/-- Read the current account's transient slot after charging for the reached pop. -/
private def certifyTransientLoad {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  if empty : opening.stack.size = 0 then
    pure ⟨.halt opening .stackUnderflow, ⟨rfl, rfl⟩⟩
  else
    match popped : opening.stack.pop with
    | .error fault => False.elim (transientPopNonempty opening.stack fault empty popped)
    | .ok (key, stack) =>
      let entered := { opening with stack }
      match charged : chargeGas opening.gasMeter ctx.config.costs.opcodeTload with
      | .error fault => pure ⟨.halt entered fault, ⟨rfl, rfl⟩⟩
      | .ok meter => do
        let value ← liftState (getTransientStorage ctx.currentTarget key.toBeBytes32)
        let stack := balancePush stack (balancePushRoom _ _ _ popped) value
        have same := (certifiedPushCharge _ _ _ charged).2
        have baseline := congrArg GasMeter.stateGasBaseline same
        have committed := congrArg GasMeter.stateGasCommittedSpill same
        pure ⟨.continue { entered with stack, pc := opening.pc + 1, gasMeter := meter },
          ⟨baseline, committed⟩⟩

/-- Reject static execution, then pop the key and value before payment and the write. -/
private def certifyTransientStore {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  if ctx.isStatic then
    pure ⟨.halt opening .writeInStaticContext, ⟨rfl, rfl⟩⟩
  else if empty : opening.stack.size = 0 then
    pure ⟨.halt opening .stackUnderflow, ⟨rfl, rfl⟩⟩
  else
    match keyPop : opening.stack.pop with
    | .error fault => False.elim (transientPopNonempty opening.stack fault empty keyPop)
    | .ok (key, rest) =>
      if noValue : rest.size = 0 then
        pure ⟨.halt { opening with stack := rest } .stackUnderflow, ⟨rfl, rfl⟩⟩
      else
        match valuePop : rest.pop with
        | .error fault => False.elim (transientPopNonempty rest fault noValue valuePop)
        | .ok (value, stack) =>
          let entered := { opening with stack }
          match charged : chargeGas opening.gasMeter ctx.config.costs.opcodeTstore with
          | .error fault => pure ⟨.halt entered fault, ⟨rfl, rfl⟩⟩
          | .ok meter => do
            liftState (setTransientStorage ctx.currentTarget key.toBeBytes32 value)
            have same := (certifiedPushCharge _ _ _ charged).2
            have baseline := congrArg GasMeter.stateGasBaseline same
            have committed := congrArg GasMeter.stateGasCommittedSpill same
            pure ⟨.continue { entered with pc := opening.pc + 1, gasMeter := meter },
              ⟨baseline, committed⟩⟩

private theorem transientPushNonempty (before popped : Stack) (key value : U256)
    (pop : before.pop = .ok (key, popped)) (fault : ExceptionalHalt)
    (push : popped.push value = .error fault) : False :=
  (Nat.ne_of_lt (balancePushRoom before popped key pop))
    (((Stack.push_eq_error_iff popped value fault).mp push).1)

private def transientLoadReference {m : Type → Type} [Monad m] : Handler m := fun ctx frame ↦
  match frame.stack.pop with
  | .error error => pure (.halt frame error)
  | .ok (key, popped) =>
    let slot := key.toBeBytes32
    let entered := { frame with stack := popped }
    match chargeGas frame.gasMeter ctx.config.costs.opcodeTload with
    | .error error => pure (.halt entered error)
    | .ok meter => do
      let value ← liftState (getTransientStorage ctx.currentTarget slot)
      match popped.push value with
      | .error error => pure (.halt { entered with gasMeter := meter } error)
      | .ok stack =>
        pure (.continue { entered with pc := frame.pc + 1, stack := stack, gasMeter := meter })

private theorem tloadLocal_eq_reference {m : Type → Type} [Monad m] :
    (tload : Handler m) = transientLoadReference := by
  funext ctx frame
  unfold tload transientLoadReference
  split
  · rename_i empty
    have emptyList : frame.stack.toList = [] := by
      rw [Stack.size_eq_length_toList] at empty
      exact List.length_eq_zero_iff.mp empty
    rw [(Stack.pop_eq_error_iff frame.stack .stackUnderflow).mpr ⟨emptyList, rfl⟩]
  · rename_i nonempty
    split
    · rename_i error pop
      exact False.elim (transientPopNonempty frame.stack error nonempty pop)
    · rename_i key popped pop
      conv =>
        rhs
        rw [pop]
        dsimp only
      split
      · rename_i fault charged
        conv => rhs; rw [charged]
      · rename_i meter charged
        conv => rhs; rw [charged]; dsimp only
        refine congrArg
          (fun continueWith : U256 → VmM m (StepResult ctx) =>
            liftState (getTransientStorage ctx.currentTarget key.toBeBytes32) >>= continueWith) ?_
        funext value
        split
        · rename_i error push
          exact False.elim (transientPushNonempty frame.stack popped key value pop error push)
        · rename_i stack push
          conv =>
            rhs
            rw [push]
            dsimp only

private def transientStoreReference {m : Type → Type} [Monad m] : Handler m := fun ctx frame ↦
  if ctx.isStatic then
    pure (.halt frame .writeInStaticContext)
  else
    match frame.stack.pop with
    | .error error => pure (.halt frame error)
    | .ok (key, rest) =>
      let slot := key.toBeBytes32
      match rest.pop with
      | .error error => pure (.halt { frame with stack := rest } error)
      | .ok (value, stack) =>
        let entered := { frame with stack := stack }
        match chargeGas entered.gasMeter ctx.config.costs.opcodeTstore with
        | .error error => pure (.halt entered error)
        | .ok meter => do
          liftState (setTransientStorage ctx.currentTarget slot value)
          pure (.continue { entered with pc := frame.pc + 1, gasMeter := meter })

private theorem tstoreLocal_eq_reference {m : Type → Type} [Monad m] :
    (tstore : Handler m) = transientStoreReference := by
  funext ctx frame
  unfold tstore transientStoreReference
  split
  · rfl
  · split
    · rename_i empty
      rw [transientPopEmpty frame.stack empty]
    · rename_i nonempty
      split
      · rename_i error pop
        exact False.elim (transientPopNonempty frame.stack error nonempty pop)
      · rename_i key rest pop
        conv => rhs; rw [pop]; dsimp only
        split
        · rename_i empty
          rw [transientPopEmpty rest empty]
        · rename_i nonemptyRest
          split
          · rename_i error valuePop
            exact False.elim (transientPopNonempty rest error nonemptyRest valuePop)
          · rename_i value stack valuePop
            conv => rhs; rw [valuePop]; dsimp only
            rfl

private theorem certifyTransientLoad_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyTransientLoad (m := m) ctx opening = tload ctx opening := by
  rw [tloadLocal_eq_reference]
  unfold certifyTransientLoad transientLoadReference
  split
  · rename_i empty
    rw [transientPopEmpty _ empty, map_pure]
  · rename_i nonempty
    split
    · rename_i fault popped
      exact False.elim (transientPopNonempty _ _ nonempty popped)
    · rename_i key tail popped
      conv => rhs; rw [popped]; dsimp only
      split
      · rename_i fault charged
        conv => rhs; rw [charged]
        simp only [map_pure]
      · rename_i meter charged
        conv => rhs; rw [charged]
        simp only [map_bind, map_pure]
        refine congrArg (fun continueWith : U256 → VmM m (StepResult ctx) =>
          liftState (getTransientStorage ctx.currentTarget key.toBeBytes32) >>= continueWith) ?_
        funext value
        conv => rhs; rw [balancePushActual tail (balancePushRoom _ _ _ popped) value]; dsimp only

private theorem certifyTransientStore_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyTransientStore (m := m) ctx opening = tstore ctx opening := by
  rw [tstoreLocal_eq_reference]
  unfold certifyTransientStore transientStoreReference
  split
  · simp only [map_pure]
  · rename_i nonstatic
    split
    · rename_i empty
      rw [transientPopEmpty _ empty, map_pure]
    · rename_i nonempty
      split
      · rename_i fault keyPop
        exact False.elim (transientPopNonempty _ _ nonempty keyPop)
      · rename_i key rest keyPop
        conv => rhs; rw [keyPop]; dsimp only
        split
        · rename_i emptyRest
          rw [transientPopEmpty _ emptyRest, map_pure]
        · rename_i nonemptyRest
          split
          · rename_i fault valuePop
            exact False.elim (transientPopNonempty _ _ nonemptyRest valuePop)
          · rename_i value stack valuePop
            conv => rhs; rw [valuePop]; dsimp only
            split
            · rename_i fault charged
              conv => rhs; rw [charged]
              simp only [map_pure]
            · rename_i meter charged
              conv => rhs; rw [charged]
              simp only [map_bind, map_pure]

private def transientStorageOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .tload, ctx, opening => some (certifyTransientLoad ctx opening)
  | .tstore, ctx, opening => some (certifyTransientStore ctx opening)
  | other, ctx, opening => sizeWordOverrides other ctx opening

private theorem transientStorageOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (transientStorageOverrides (m := m) op ctx opening).isSome =
      ((sizeWordOverrides (m := m) op ctx opening).isSome || op.toByte == 0x5c || op.toByte == 0x5d) := by
  cases op <;> rfl

private theorem transientStorageOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : transientStorageOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact sizeWordOverrides_erases _ _ _ _ found
  · simp only [transientStorageOverrides, Option.some.injEq] at found
    subst action
    exact certifyTransientLoad_erases ctx opening
  · simp only [transientStorageOverrides, Option.some.injEq] at found
    subst action
    exact certifyTransientStore_erases ctx opening

private theorem transientStorageFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, transientStorageOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction transientStorageOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases transientStorageOverrides fallback transientStorageOverrides_erases otherwise)
    ctx opening

private theorem transientStorageFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, transientStorageOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction transientStorageOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (transientStorageFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def transientStorageTestResult {ctx : FrameCtx} (result : StepResult ctx) :=
  match result with
  | .continue frame => some (0, jumpTestFrameModel frame)
  | .halt frame .stackUnderflow => some (1, jumpTestFrameModel frame)
  | .halt frame .outOfGas => some (2, jumpTestFrameModel frame)
  | .halt frame .writeInStaticContext => some (3, jumpTestFrameModel frame)
  | _ => none

private def checkTransientStorage (byte : UInt8) (static : Bool) (gas : Nat) (words : List Nat)
    (slot : Nat) (initial : Option Nat) (tag pc remaining : Nat) (wanted : List Nat)
    (stored : Option Nat) : Bool := Id.run do
  let rawCtx := pushTestContext [byte]
  let ctx := { rawCtx with isStatic := static, config.costs.opcodeTload := 7, config.costs.opcodeTstore := 11 }
  let other := ctx.caller
  let probe := testInitial 20
  let key : Bytes32 := FixedBytes.ofNat slot
  let unrelated : Bytes32 := FixedBytes.ofNat (slot + 1)
  let observations := (∅ : Std.ExtTreeMap (Address × Bytes32) U256).insert
    (other, unrelated) (U256.ofNat 97)
  let original := match initial with
    | none => observations
    | some value => observations.insert (ctx.currentTarget, key) (U256.ofNat value)
  let world := { probe with tx.rev.transient := original }
  let opening := jumpTestFrame gas (pushTestStack words)
  let cache := [([0xff], meterFields opening.gasMeter)]
  let result := { jumpTestFrame remaining (pushTestStack wanted) with pc }
  let chosen := fetchCertifiedOpcode
    (overrideCertifiedInstruction transientStorageOverrides (overrideProbe true)) ctx opening
  let (certified, certCache) := (((chosen.run world).run).run cache)
  let (raw, rawCache) := ((((step ctx opening).run world).run).run cache)
  match certified, raw with
  | .ok (selected, after), .ok (reference, rawWorld) =>
    let modelMatches (state : VmWorld Probe) :=
      (state.tx.rev.transient[(ctx.currentTarget, key)]?).map U256.toNat == stored &&
      (state.tx.rev.transient[(other, unrelated)]?).map U256.toNat == some 97 &&
      state.tx.rev.transient.size == (if stored.isSome then 2 else 1) &&
      jumpTestWorldModel state == jumpTestWorldModel world
    transientStorageTestResult (eraseOpcode selected) == some (tag, jumpTestFrameModel result) &&
      transientStorageTestResult reference == some (tag, jumpTestFrameModel result) &&
      modelMatches after && modelMatches rawWorld && certCache == cache && rawCache == cache
  | _, _ => false

#guard checkTransientStorage 0x5c false 7 [] 17 (some 55) 1 0 7 [] (some 55)
#guard checkTransientStorage 0x5c true 7 [17, 91] 17 (some 55) 0 1 0 [55, 91] (some 55)
#guard checkTransientStorage 0x5c false 7 [17, 91] 17 none 0 1 0 [0, 91] none
#guard checkTransientStorage 0x5c false 6 [17, 91] 17 (some 55) 2 0 6 [91] (some 55)
#guard checkTransientStorage 0x5d true 0 [] 17 (some 55) 3 0 0 [] (some 55)
#guard checkTransientStorage 0x5d false 11 [17] 17 (some 55) 1 0 11 [] (some 55)
#guard checkTransientStorage 0x5d false 10 [17, 56, 91] 17 (some 55) 2 0 10 [91] (some 55)
#guard checkTransientStorage 0x5d false 11 [17, 56, 91] 17 (some 55) 0 1 0 [91] (some 56)
#guard checkTransientStorage 0x5d false 11 [17, 0, 91] 17 (some 55) 0 1 0 [91] none
#guard checkTransientStorage 0x5c false 7 [2^256 - 1, 21] (2^256 - 1) (some 47) 0 1 0 [47, 21] (some 47)

end CertifiedTransientStorage


section CertifiedCallData

open STFSpec.Vm.Instructions (Ops Handler opImplementation calldataload calldatacopy)

private def callDataPopReference (frame : Frame) : Except (Frame × ExceptionalHalt) (U256 × Frame) :=
  match frame.stack.pop with
  | .error fault => .error (frame, fault)
  | .ok (word, stack) => .ok (word, { frame with stack })

private theorem callDataPop_nonempty (frame : Frame) (fault : ExceptionalHalt)
    (nonempty : 0 < frame.stack.size) (rejected : frame.stack.pop = .error fault) : False := by
  have empty := ((Stack.pop_eq_error_iff frame.stack fault).mp rejected).1
  simp [Stack.size_eq_length_toList, empty] at nonempty

private def callDataPop (frame : Frame) : Except (Frame × ExceptionalHalt) (U256 × Frame) :=
  if nonempty : 0 < frame.stack.size then
    match popped : frame.stack.pop with
    | .error fault => False.elim (callDataPop_nonempty frame fault nonempty popped)
    | .ok (word, stack) => .ok (word, { frame with stack })
  else
    callDataPopReference frame

private theorem callDataPop_eq_reference (frame : Frame) :
    callDataPop frame = callDataPopReference frame := by
  unfold callDataPop
  split
  · rename_i nonempty
    unfold callDataPopReference
    split
    · rename_i fault rejected
      exact False.elim (callDataPop_nonempty frame fault nonempty rejected)
    · rename_i word stack popped
      rw [popped]
  · rfl

private theorem callDataPop_halt_meter (opening residual : Frame) (fault : ExceptionalHalt)
    (popped : callDataPop opening = .error (residual, fault)) :
    residual.gasMeter = opening.gasMeter := by
  rw [callDataPop_eq_reference] at popped
  unfold callDataPopReference at popped
  split at popped <;> cases popped <;> rfl

private theorem callDataPop_next_meter (opening residual : Frame) (word : U256)
    (popped : callDataPop opening = .ok (word, residual)) :
    residual.gasMeter = opening.gasMeter := by
  rw [callDataPop_eq_reference] at popped
  unfold callDataPopReference at popped
  split at popped <;> cases popped <;> rfl

private theorem callDataPop_room (opening residual : Frame) (word : U256)
    (popped : callDataPop opening = .ok (word, residual)) : residual.stack.size < 1024 := by
  rw [callDataPop_eq_reference] at popped
  unfold callDataPopReference at popped
  split at popped
  · contradiction
  · rename_i value stack observed
    cases popped
    exact balancePushRoom _ _ _ observed

private def callDataLoadPush (stack : Stack) (word : U256) (room : stack.size < 1024) : Stack :=
  match pushed : stack.push word with
  | .ok reached => reached
  | .error fault =>
    False.elim (Nat.ne_of_lt room ((Stack.push_eq_error_iff stack word fault).mp pushed).1)

private def callDataLoadPaid (ctx : FrameCtx) (frame : Frame) (room : frame.stack.size < 1024)
    (meter : GasMeter) (offset : U256) : StepResult ctx :=
  let word := U256.ofNat (Uint.ofBeBytes (bufferRead ctx.callData offset (U256.ofNat 32)))
  match frame with
  | ⟨pc, stack, memory, _, logs, deleted, returnData, addresses, slots⟩ =>
    .continue ⟨pc + 1, callDataLoadPush stack word room, memory, meter, logs, deleted, returnData, addresses, slots⟩

private def callDataLoadAfterPop (ctx : FrameCtx) (frame : Frame) (offset : U256)
    (room : frame.stack.size < 1024) : StepResult ctx :=
  match chargeGas frame.gasMeter ctx.config.costs.opcodeCallDataLoad with
  | .error fault => .halt frame fault
  | .ok meter => callDataLoadPaid ctx frame room meter offset

private def callDataLoadResult (ctx : FrameCtx) (opening : Frame) : StepResult ctx :=
  match popped : callDataPop opening with
  | .error (residual, fault) => .halt residual fault
  | .ok (offset, residual) => callDataLoadAfterPop ctx residual offset
      (callDataPop_room opening residual offset popped)

private def callDataLoadAction {m : Type → Type} [Monad m] : Handler m := fun ctx opening ↦
  match popped : callDataPop opening with
  | .error (residual, fault) => pure (.halt residual fault)
  | .ok (offset, residual) =>
    match chargeGas residual.gasMeter ctx.config.costs.opcodeCallDataLoad with
    | .error fault => pure (.halt residual fault)
    | .ok meter => pure (callDataLoadPaid ctx residual (callDataPop_room opening residual offset popped) meter offset)

private theorem callDataLoadResult_erases {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    pure (callDataLoadResult ctx opening) = (calldataload (m := m) ctx opening) := by
  calc
    _ = callDataLoadAction ctx opening := by
      unfold callDataLoadResult callDataLoadAction
      split
      · rfl
      · unfold callDataLoadAfterPop
        split <;> rfl
    _ = _ := by rfl

private theorem callDataExpandedSize (memory : Memory) (extent : Nat) (aligned : extent % 32 = 0) :
    (memory.expand extent aligned).size = memory.size + extent := by
  rw [← Memory.length_toBytes, Memory.toBytes_expand, List.length_append,
    Memory.length_toBytes, List.length_replicate]

private def callDataCopyWindow (source : Bytes) (destination offset length : U256)
    (memory : Memory) (extent : Nat) (aligned : extent % 32 = 0)
    (covered : length.toNat = 0 ∨ destination.toNat + length.toNat ≤ memory.size + extent) : Memory :=
  let expanded := memory.expand extent aligned
  let value := bufferRead source offset length
  expanded.write destination.toNat value (by
    rw [bufferRead_size, callDataExpandedSize]
    exact covered)

private def callDataCopyAdvance (ctx : FrameCtx) (frame : Frame) (meter : GasMeter)
    (update : (memory : Memory) → memory = frame.memory → Memory) : StepResult ctx :=
  match frame with
  | ⟨pc, stack, memory, _, logs, deleted, returnData, addresses, slots⟩ =>
    .continue ⟨pc + 1, stack, update memory rfl, meter, logs, deleted, returnData, addresses, slots⟩

private def callDataCopyAfterPops (ctx : FrameCtx) (frame : Frame)
    (destination offset length : U256) : StepResult ctx :=
  let quote := calculateGasExtendMemory ctx.config frame.memory [(destination, length)]
  let price := ctx.config.costs.opcodeCallDataCopyBase +
    ctx.config.costs.opcodeCopyPerWord * (ceil32 length.toNat / 32) + quote.cost
  match chargeGas frame.gasMeter price with
  | .error fault => .halt frame fault
  | .ok meter =>
    have covered := calculateGasExtendMemory_covers ctx.config frame.memory
      [(destination, length)] destination length (by simp)
    callDataCopyAdvance ctx frame meter fun memory same ↦
      callDataCopyWindow ctx.callData destination offset length memory quote.expandBy
        (calculateGasExtendMemory_aligned ctx.config frame.memory [(destination, length)])
        (same.symm ▸ covered)

private def callDataCopyResult (ctx : FrameCtx) (opening : Frame) : StepResult ctx :=
  match callDataPop opening with
  | .error (residual, fault) => .halt residual fault
  | .ok (destination, rest) =>
    match callDataPop rest with
    | .error (residual, fault) => .halt residual fault
    | .ok (offset, rest) =>
      match callDataPop rest with
      | .error (residual, fault) => .halt residual fault
      | .ok (length, residual) => callDataCopyAfterPops ctx residual destination offset length

private theorem callDataCopyResult_erases {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    pure (callDataCopyResult ctx opening) = (calldatacopy (m := m) ctx opening) := by
  rfl

private theorem callDataReachedCoordinates (opening reached : Frame)
    (same : reached.gasMeter = opening.gasMeter) : SettlementCoordinates opening reached :=
  ⟨congrArg GasMeter.stateGasBaseline same, congrArg GasMeter.stateGasCommittedSpill same⟩

private theorem callDataPaidMeter (opening frame : Frame) (meter : GasMeter) (price : Nat)
    (same : frame.gasMeter = opening.gasMeter) (charged : chargeGas frame.gasMeter price = .ok meter) :
    meter.stateGasBaseline = opening.gasMeter.stateGasBaseline ∧
      meter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill := by
  rw [(certifiedPushCharge _ _ _ charged).2]
  change frame.gasMeter.stateGasBaseline = opening.gasMeter.stateGasBaseline ∧
    frame.gasMeter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill
  rw [same]
  exact And.intro rfl rfl

private theorem callDataLoadAfterPop_coordinates (ctx : FrameCtx) (opening residual : Frame)
    (offset : U256) (room : residual.stack.size < 1024) (same : residual.gasMeter = opening.gasMeter) :
    OpcodeCoordinates opening (callDataLoadAfterPop ctx residual offset room) := by
  unfold callDataLoadAfterPop
  split
  · exact callDataReachedCoordinates opening residual same
  · rename_i meter charged
    obtain ⟨baseline, committed⟩ := callDataPaidMeter opening residual meter _ same charged
    cases residual
    exact ⟨baseline, committed⟩

private theorem callDataLoadResult_coordinates (ctx : FrameCtx) (opening : Frame) :
    OpcodeCoordinates opening (callDataLoadResult ctx opening) := by
  unfold callDataLoadResult
  split
  · rename_i residual fault popped
    exact callDataReachedCoordinates opening residual (callDataPop_halt_meter _ _ _ popped)
  · rename_i offset residual popped
    exact callDataLoadAfterPop_coordinates ctx opening residual offset _
      (callDataPop_next_meter _ _ _ popped)

private theorem callDataCopyAfterPops_coordinates (ctx : FrameCtx) (opening residual : Frame)
    (destination offset length : U256) (same : residual.gasMeter = opening.gasMeter) :
    OpcodeCoordinates opening (callDataCopyAfterPops ctx residual destination offset length) := by
  unfold callDataCopyAfterPops
  dsimp only
  split
  · exact callDataReachedCoordinates opening residual same
  · rename_i meter charged
    obtain ⟨baseline, committed⟩ := callDataPaidMeter opening residual meter _ same charged
    cases residual
    exact ⟨baseline, committed⟩

private theorem callDataCopyResult_coordinates (ctx : FrameCtx) (opening : Frame) :
    OpcodeCoordinates opening (callDataCopyResult ctx opening) := by
  unfold callDataCopyResult
  split
  · rename_i residual fault first
    exact callDataReachedCoordinates opening residual (callDataPop_halt_meter _ _ _ first)
  · rename_i destination firstRest first
    have firstMeter := callDataPop_next_meter _ _ _ first
    split
    · rename_i residual fault second
      exact callDataReachedCoordinates opening residual ((callDataPop_halt_meter _ _ _ second).trans firstMeter)
    · rename_i offset secondRest second
      have secondMeter := (callDataPop_next_meter _ _ _ second).trans firstMeter
      split
      · rename_i residual fault third
        exact callDataReachedCoordinates opening residual ((callDataPop_halt_meter _ _ _ third).trans secondMeter)
      · rename_i length residual third
        exact callDataCopyAfterPops_coordinates ctx opening residual destination offset length
          ((callDataPop_next_meter _ _ _ third).trans secondMeter)

private def certifyCallDataLoad (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  ⟨callDataLoadResult ctx opening, callDataLoadResult_coordinates ctx opening⟩

private def certifyCallDataCopy (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  ⟨callDataCopyResult ctx opening, callDataCopyResult_coordinates ctx opening⟩

/-- Select the two paid call-data readers over the existing local producers. -/
private def callDataOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .calldataload, ctx, opening => some (deferCertifiedOpcode opening (certifyCallDataLoad ctx))
  | .calldatacopy, ctx, opening => some (deferCertifiedOpcode opening (certifyCallDataCopy ctx))
  | op, ctx, opening => transientStorageOverrides op ctx opening

private theorem callDataOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (callDataOverrides (m := m) op ctx opening).isSome =
      ((transientStorageOverrides (m := m) op ctx opening).isSome ||
        [0x35, 0x37].contains op.toByte) := by
  cases op <;> rfl

private theorem callDataOverrides_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : callDataOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact transientStorageOverrides_erases _ _ _ _ found
  · simp only [callDataOverrides, Option.some.injEq] at found
    subst action
    rw [deferCertifiedOpcode_eq, map_pure]
    exact callDataLoadResult_erases ctx opening
  · simp only [callDataOverrides, Option.some.injEq] at found
    subst action
    rw [deferCertifiedOpcode_eq, map_pure]
    exact callDataCopyResult_erases ctx opening

private theorem callDataFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, callDataOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction callDataOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases callDataOverrides fallback callDataOverrides_erases otherwise)
    ctx opening

private theorem callDataFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, callDataOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction callDataOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (callDataFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def callDataTestMemory : Memory :=
  let expanded := Memory.empty.expand 32 (by decide)
  have size : expanded.size = 32 := by
    rw [← Memory.length_toBytes expanded]
    unfold expanded
    rw [Memory.toBytes_expand, Memory.toBytes_empty]
    rfl
  expanded.write 0 (Bytes.ofList ([165] ++ List.replicate 30 0 ++ [195])) (Or.inr (by
    rw [size]
    decide))

private def callDataTestBytes : List UInt8 :=
  (List.range 40).map fun i ↦ UInt8.ofNat (0x80 + i * 13)

private def callDataTest (byte : UInt8) (blank : Bool)
    (prices : Nat × Nat × Nat × Nat × Nat) (words : List Nat)
    (gas tag reachedPc remaining : Nat) (head : Option Nat) (memory : List UInt8) : Bool := Id.run do
  let base := pushTestContext [0x00, 0x5b, byte, 0xfe]
  let (loadPrice, copyBase, perCopy, memoryWord, seed) := prices
  let ctx := { base with
    callData := if blank then Bytes.empty else Bytes.ofList callDataTestBytes
    config.costs.opcodeCallDataLoad := loadPrice
    config.costs.opcodeCallDataCopyBase := copyBase
    config.costs.opcodeCopyPerWord := perCopy
    config.costs.memoryPerWord := memoryWord
    config.costs.zero := seed }
  let opening := { jumpTestFrame gas (pushTestStack words) with
    pc := 2
    memory := callDataTestMemory
    gasMeter := ⟨gas, 89, 2^256 + 31, -59, 97, 2^256 + 103⟩ }
  let amount := if byte == 0x35 then 1 else 3
  let stack := pushTestStack (head.elim (words.drop amount) (· :: words.drop amount))
  let target := { opening with pc := reachedPc, gasMeter.gasLeft := remaining, stack }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode
    (overrideCertifiedInstruction callDataOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  let compare (stepResult : StepResult ctx) : Bool :=
    match stepResult with
    | .continue frame => tag == 0 && jumpTestFrameModel { frame with memory := target.memory } ==
        jumpTestFrameModel target && frame.memory.toBytes == memory
    | .halt frame .stackUnderflow => tag == 1 && jumpTestFrameModel frame == jumpTestFrameModel target &&
        frame.memory.toBytes == memory
    | .halt frame .outOfGas => tag == 2 && jumpTestFrameModel frame == jumpTestFrameModel target &&
        frame.memory.toBytes == memory
    | _ => false
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    compare (eraseOpcode selected) && compare result &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world && reachedCache == cache && rawCache == cache
  | _, _ => false

private def checkCallDataFallback : Bool := Id.run do
  let ctx := pushTestContext [0x43]
  let opening := jumpTestFrame 19 Stack.empty
  let initial := testInitial 20
  let run (fault : Bool) := fetchCertifiedOpcode (overrideCertifiedInstruction callDataOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    pushTestModel (eraseOpcode selected) == some (3, jumpTestFrameModel opening, [0x43]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial && successCache == reached && failureCache == reached
  | _, _ => false

private def callDataOverrideCount : Nat :=
  let ctx := pushTestContext []
  let opening := jumpTestFrame 0 Stack.empty
  ((List.range 256).filter fun byte =>
    ((Ops.ofByte? (UInt8.ofNat byte)).bind fun op => callDataOverrides (m := Probe) op ctx opening).isSome).length

#guard callDataOverrideCount == 119
#guard checkCallDataFallback
#guard callDataTest 0x35 false (3, 3, 3, 3, 0) []
  0 1 2 0 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x35 false (3, 3, 3, 3, 0) [0, 19]
  3 0 3 0 (some 58146237445076289568102377868617908839773667162342030977607678987385911707155)
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x35 false (3, 3, 3, 3, 0) [8, 21]
  3 0 3 0 (some 105369472613046097637369176443802246423388413448230080378047826768234228575867)
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x35 false (3, 3, 3, 3, 0) [39, 23]
  3 0 3 0 (some 55634480375741765769918871703393018226375812944819489753333136066302011506688)
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x35 false (3, 3, 3, 3, 0) [40, 25]
  3 0 3 0 (some 0)
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x35 false (3, 3, 3, 3, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 27]
  3 0 3 0 (some 0)
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x35 false (3, 3, 3, 3, 0) (39 :: (List.range 1023).map (· + 1))
  2 2 2 2 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x35 false (3, 3, 3, 3, 0) (39 :: (List.range 1023).map (· + 1))
  3 0 3 0 (some 55634480375741765769918871703393018226375812944819489753333136066302011506688)
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x35 true (0, 0, 0, 0, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 31]
  0 0 3 0 (some 0)
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x35 false (7, 11, 7, 5, 2) [7]
  7 0 3 0 (some 99468113342130050372653964427134586196443418184466850019606479392582850077038)
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) []
  0 1 2 0 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) [31]
  0 1 2 0 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) [31, 38]
  0 1 2 0 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) [1, 2, 5, 17]
  6 0 3 0 none
  [165, 154, 167, 180, 193, 206, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) [31, 38, 4, 19]
  9 0 3 0 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) [5, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 4, 21]
  6 0 3 0 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 23]
  3 0 3 0 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) [31, 38, 4, 25]
  8 2 2 8 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 1, 27]
  3 2 2 3 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (3, 3, 3, 3, 0) [1, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 29]
  3 2 2 3 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard callDataTest 0x37 false (7, 11, 7, 5, 2) [31, 38, 4, 31]
  25 0 3 0 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard callDataTest 0x37 false (0, 0, 0, 0, 0) [31, 38, 4, 33]
  0 0 3 0 none
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

end CertifiedCallData


section CertifiedCodeAndReturnCopy

open STFSpec.Vm.Instructions (Ops Handler opImplementation codecopy returndatacopy)

@[inline] private def copyAfterOperands (ctx : FrameCtx) (opening : Frame)
    (afterPops : Frame → U256 → U256 → U256 → StepResult ctx) : StepResult ctx :=
  match callDataPop opening with
  | .error (residual, fault) => .halt residual fault
  | .ok (destination, rest) =>
    match callDataPop rest with
    | .error (residual, fault) => .halt residual fault
    | .ok (offset, rest) =>
      match callDataPop rest with
      | .error (residual, fault) => .halt residual fault
      | .ok (length, residual) => afterPops residual destination offset length

private theorem copyAfterOperands_coordinates (ctx : FrameCtx)
    (afterPops : Frame → U256 → U256 → U256 → StepResult ctx)
    (paidCoordinates : ∀ opening residual destination offset length, residual.gasMeter = opening.gasMeter →
      OpcodeCoordinates opening (afterPops residual destination offset length))
    (opening : Frame) : OpcodeCoordinates opening (copyAfterOperands ctx opening afterPops) := by
  unfold copyAfterOperands
  split
  · rename_i residual fault first
    exact callDataReachedCoordinates opening residual (callDataPop_halt_meter _ _ _ first)
  · rename_i destination firstRest first
    have firstMeter := callDataPop_next_meter _ _ _ first
    split
    · rename_i residual fault second
      exact callDataReachedCoordinates opening residual ((callDataPop_halt_meter _ _ _ second).trans firstMeter)
    · rename_i offset secondRest second
      have secondMeter := (callDataPop_next_meter _ _ _ second).trans firstMeter
      split
      · rename_i residual fault third
        exact callDataReachedCoordinates opening residual ((callDataPop_halt_meter _ _ _ third).trans secondMeter)
      · rename_i length residual third
        exact paidCoordinates opening residual destination offset length
          ((callDataPop_next_meter _ _ _ third).trans secondMeter)

private def codeCopyAfterPops (ctx : FrameCtx) (frame : Frame)
    (destination offset length : U256) : StepResult ctx :=
  let quote := calculateGasExtendMemory ctx.config frame.memory [(destination, length)]
  let price := ctx.config.costs.opcodeCodeCopyBase +
    ctx.config.costs.opcodeCopyPerWord * (ceil32 length.toNat / 32) + quote.cost
  match chargeGas frame.gasMeter price with
  | .error fault => .halt frame fault
  | .ok meter =>
    have covered := calculateGasExtendMemory_covers ctx.config frame.memory
      [(destination, length)] destination length (by simp)
    callDataCopyAdvance ctx frame meter fun memory same ↦
      callDataCopyWindow ctx.code destination offset length memory quote.expandBy
        (calculateGasExtendMemory_aligned ctx.config frame.memory [(destination, length)])
        (same.symm ▸ covered)

private theorem codeCopyAfterPops_coordinates (ctx : FrameCtx) (opening residual : Frame)
    (destination offset length : U256) (same : residual.gasMeter = opening.gasMeter) :
    OpcodeCoordinates opening (codeCopyAfterPops ctx residual destination offset length) := by
  unfold codeCopyAfterPops
  dsimp only
  split
  · exact callDataReachedCoordinates opening residual same
  · rename_i meter charged
    obtain ⟨baseline, committed⟩ := callDataPaidMeter opening residual meter _ same charged
    cases residual
    exact ⟨baseline, committed⟩

private def certifiedReturnCopyWindow (source : Bytes) (destination offset length : U256)
    (memory : Memory) (extent : Nat) (aligned : extent % 32 = 0)
    (covered : length.toNat = 0 ∨ destination.toNat + length.toNat ≤ memory.size + extent)
    (within : offset.toNat + length.toNat ≤ source.size) : Memory :=
  let expanded := memory.expand extent aligned
  let value := source.extract offset.toNat (offset.toNat + length.toNat)
  have size : value.size = length.toNat := by
    dsimp only [value]
    rw [Bytes.size_extract, Nat.min_eq_left within, Nat.add_sub_cancel_left]
  expanded.write destination.toNat value (by
    rw [size, callDataExpandedSize]
    exact covered)

private def certifiedReturnCopyAfterPops (ctx : FrameCtx) (frame : Frame)
    (destination offset length : U256) : StepResult ctx :=
  let quote := calculateGasExtendMemory ctx.config frame.memory [(destination, length)]
  let price := ctx.config.costs.opcodeReturnDataCopyBase +
    ctx.config.costs.opcodeReturnDataCopyPerWord * (ceil32 length.toNat / 32) + quote.cost
  match chargeGas frame.gasMeter price with
  | .error fault => .halt frame fault
  | .ok meter =>
    if within : offset.toNat + length.toNat ≤ frame.returnData.size then
      have covered := calculateGasExtendMemory_covers ctx.config frame.memory
        [(destination, length)] destination length (by simp)
      callDataCopyAdvance ctx frame meter fun memory same ↦
        certifiedReturnCopyWindow frame.returnData destination offset length memory quote.expandBy
          (calculateGasExtendMemory_aligned ctx.config frame.memory [(destination, length)])
          (same.symm ▸ covered) within
    else
      .halt { frame with gasMeter := meter } .outOfBoundsRead

private theorem certifiedReturnCopyAfterPops_coordinates (ctx : FrameCtx) (opening residual : Frame)
    (destination offset length : U256) (same : residual.gasMeter = opening.gasMeter) :
    OpcodeCoordinates opening (certifiedReturnCopyAfterPops ctx residual destination offset length) := by
  unfold certifiedReturnCopyAfterPops
  dsimp only
  split
  · exact callDataReachedCoordinates opening residual same
  · rename_i meter charged
    obtain ⟨baseline, committed⟩ := callDataPaidMeter opening residual meter _ same charged
    split
    · cases residual
      exact ⟨baseline, committed⟩
    · exact ⟨baseline, committed⟩

private def certifyCodeCopy (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  ⟨copyAfterOperands ctx opening (codeCopyAfterPops ctx),
    copyAfterOperands_coordinates ctx _ (codeCopyAfterPops_coordinates ctx) opening⟩

private def certifyReturnDataCopy (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  ⟨copyAfterOperands ctx opening (certifiedReturnCopyAfterPops ctx),
    copyAfterOperands_coordinates ctx _ (certifiedReturnCopyAfterPops_coordinates ctx) opening⟩

private theorem certifyCodeCopy_erases {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    pure (certifyCodeCopy ctx opening).val = (codecopy (m := m) ctx opening) := by
  rfl

private theorem certifyReturnDataCopy_erases {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (opening : Frame) :
    pure (certifyReturnDataCopy ctx opening).val = (returndatacopy (m := m) ctx opening) := by
  rfl

/-- Select the executing-code and return-data copies over the earlier local producers. -/
private def codeAndReturnCopyOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .codecopy, ctx, opening => some (deferCertifiedOpcode opening (certifyCodeCopy ctx))
  | .returndatacopy, ctx, opening => some (deferCertifiedOpcode opening (certifyReturnDataCopy ctx))
  | op, ctx, opening => callDataOverrides op ctx opening

private theorem codeAndReturnCopyOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (codeAndReturnCopyOverrides (m := m) op ctx opening).isSome =
      ((callDataOverrides (m := m) op ctx opening).isSome || [0x39, 0x3e].contains op.toByte) := by
  cases op <;> rfl

private theorem codeAndReturnCopyOverrides_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : codeAndReturnCopyOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact callDataOverrides_erases _ _ _ _ found
  · simp only [codeAndReturnCopyOverrides, Option.some.injEq] at found
    subst action
    rw [deferCertifiedOpcode_eq, map_pure]
    exact certifyCodeCopy_erases ctx opening
  · simp only [codeAndReturnCopyOverrides, Option.some.injEq] at found
    subst action
    rw [deferCertifiedOpcode_eq, map_pure]
    exact certifyReturnDataCopy_erases ctx opening

private theorem codeAndReturnCopyFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, codeAndReturnCopyOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction codeAndReturnCopyOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases codeAndReturnCopyOverrides fallback codeAndReturnCopyOverrides_erases otherwise)
    ctx opening

private theorem codeAndReturnCopyFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, codeAndReturnCopyOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction codeAndReturnCopyOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (codeAndReturnCopyFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def codeAndReturnCopyTest (byte : UInt8) (blank : Bool)
    (prices : Nat × Nat × Nat × Nat × Nat × Nat) (words : List Nat)
    (gas tag reachedPc remaining : Nat) (memory : List UInt8) : Bool := Id.run do
  let base := pushTestContext ([0x00, 0x5b, byte] ++ callDataTestBytes)
  let (codeBase, codeWord, returnBase, returnWord, memoryWord, seed) := prices
  let ctx := { base with
    callData := Bytes.ofList [0x33]
    config.costs.opcodeCodeCopyBase := codeBase
    config.costs.opcodeCopyPerWord := codeWord
    config.costs.opcodeReturnDataCopyBase := returnBase
    config.costs.opcodeReturnDataCopyPerWord := returnWord
    config.costs.memoryPerWord := memoryWord
    config.costs.zero := seed }
  let opening := { jumpTestFrame gas (pushTestStack words) with
    pc := 2
    memory := callDataTestMemory
    returnData := if blank then Bytes.empty else Bytes.ofList callDataTestBytes
    gasMeter := ⟨gas, 89, 2^256 + 31, -59, 97, 2^256 + 103⟩ }
  let target := { opening with
    pc := reachedPc
    gasMeter.gasLeft := remaining
    stack := pushTestStack (words.drop 3) }
  let world := testInitial 20
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode
    (overrideCertifiedInstruction codeAndReturnCopyOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  let sameFrame (frame : Frame) :=
    jumpTestFrameModel { frame with memory := target.memory } == jumpTestFrameModel target &&
      frame.memory.toBytes == memory
  let compare (stepResult : StepResult ctx) : Bool :=
    match stepResult with
    | .continue frame => tag == 0 && sameFrame frame
    | .halt frame .stackUnderflow => tag == 1 && sameFrame frame
    | .halt frame .outOfGas => tag == 2 && sameFrame frame
    | .halt frame .outOfBoundsRead => tag == 3 && sameFrame frame
    | _ => false
  match reply, raw with
  | .ok (selected, after), .ok (result, rawWorld) =>
    compare (eraseOpcode selected) && compare result &&
      jumpTestWorldModel after == jumpTestWorldModel world &&
      jumpTestWorldModel rawWorld == jumpTestWorldModel world &&
      reachedCache == cache && rawCache == cache
  | _, _ => false

private def checkCodeAndReturnCopyFallback : Bool := Id.run do
  let ctx := pushTestContext [0x43]
  let opening := jumpTestFrame 19 Stack.empty
  let initial := testInitial 20
  let run (fault : Bool) :=
    fetchCertifiedOpcode (overrideCertifiedInstruction codeAndReturnCopyOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    pushTestModel (eraseOpcode selected) == some (3, jumpTestFrameModel opening, [0x43]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial && successCache == reached && failureCache == reached
  | _, _ => false

private def codeAndReturnCopyOverrideCount : Nat :=
  let ctx := pushTestContext []
  let opening := jumpTestFrame 0 Stack.empty
  ((List.range 256).filter fun byte =>
    ((Ops.ofByte? (UInt8.ofNat byte)).bind fun op =>
      codeAndReturnCopyOverrides (m := Probe) op ctx opening).isSome).length

#guard codeAndReturnCopyOverrideCount == 121
#guard checkCodeAndReturnCopyFallback
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) []
  0 1 2 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) [31]
  0 1 2 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) [31, 41]
  0 1 2 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) [1, 0, 5, 17]
  6 0 3 0
  [165, 0, 91, 57, 128, 141, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) [31, 41, 4, 19]
  9 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) [5, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 4, 21]
  6 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 23]
  3 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) [31, 41, 4, 25]
  8 2 2 8
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 1, 27]
  3 2 2 3
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) [1, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 29]
  3 2 2 3
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x39 false (11, 13, 7, 9, 5, 2) [31, 41, 4, 31]
  31 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard codeAndReturnCopyTest 0x39 false (0, 0, 0, 0, 0, 0) [31, 41, 4, 33]
  0 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard codeAndReturnCopyTest 0x39 false (3, 3, 3, 3, 3, 0) ([1, 8, 7] ++ (List.range 1021).map (· + 3))
  6 0 3 0
  [165, 193, 206, 219, 232, 245, 2, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) []
  0 1 2 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) [31]
  0 1 2 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) [31, 36]
  0 1 2 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) [1, 2, 5, 17]
  6 0 3 0
  [165, 154, 167, 180, 193, 206, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) [31, 36, 4, 19]
  9 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 97, 110, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 40, 0, 21]
  3 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e true (3, 3, 3, 3, 3, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 0, 0, 23]
  3 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e true (3, 3, 3, 3, 3, 0) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 1, 0, 25]
  3 3 2 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) [31, 37, 4, 27]
  8 2 2 8
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) [31, 37, 4, 29]
  13 3 2 4
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) [1, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 1, 31]
  6 3 2 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) [1, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 115792089237316195423570985008687907853269984665640564039457584007913129639935, 33]
  3 2 2 3
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]
#guard codeAndReturnCopyTest 0x3e false (11, 13, 7, 9, 5, 2) [31, 36, 4, 35]
  23 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 97, 110, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard codeAndReturnCopyTest 0x3e false (0, 0, 0, 0, 0, 0) [31, 36, 4, 37]
  0 0 3 0
  [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 97, 110, 123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
#guard codeAndReturnCopyTest 0x3e false (3, 3, 3, 3, 3, 0) ([1, 8, 7] ++ (List.range 1021).map (· + 3))
  6 0 3 0
  [165, 232, 245, 2, 15, 28, 41, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195]

end CertifiedCodeAndReturnCopy


section CertifiedAncestorAndBlobWords

open STFSpec.Vm.Instructions (Ops Handler opImplementation blockHash blobHash)

private def paidHashWord (ctx : FrameCtx) (frame : Frame) (room : frame.stack.size < 1024)
    (meter : GasMeter) (word : U256) : StepResult ctx :=
  match frame with
  | ⟨pc, stack, memory, _, logs, deleted, returnData, addresses, slots⟩ =>
    .continue ⟨pc + 1, callDataLoadPush stack word room, memory, meter, logs, deleted, returnData, addresses, slots⟩

private def certifiedHashWord (ctx : FrameCtx) (opening residual : Frame)
    (room : residual.stack.size < 1024) (same : residual.gasMeter = opening.gasMeter)
    (price : Nat) (meter : GasMeter) (charged : chargeGas residual.gasMeter price = .ok meter)
    (word : U256) : {result : StepResult ctx // OpcodeCoordinates opening result} :=
  ⟨paidHashWord ctx residual room meter word, by
    obtain ⟨baseline, committed⟩ := callDataPaidMeter opening residual meter price same charged
    cases residual
    exact ⟨baseline, committed⟩⟩

private def blobHashWord (hashes : Array VersionedHash) (index : U256) : U256 :=
  match hashes[index.toNat]? with
  | none => U256.zero
  | some hash => U256.ofBeBytes32 hash.toBytes32

private def certifiedBlobHashAfterPop (ctx : FrameCtx) (opening residual : Frame)
    (same : residual.gasMeter = opening.gasMeter) (room : residual.stack.size < 1024) (index : U256) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match charged : chargeGas residual.gasMeter ctx.config.costs.opcodeBlobHash with
  | .error fault => ⟨.halt residual fault, callDataReachedCoordinates opening residual same⟩
  | .ok meter => certifiedHashWord ctx opening residual room same _ meter charged
      (blobHashWord ctx.txEnv.blobVersionedHashes index)

private def certifyBlobHash (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match popped : callDataPop opening with
  | .error (residual, fault) =>
    ⟨.halt residual fault, callDataReachedCoordinates opening residual (callDataPop_halt_meter _ _ _ popped)⟩
  | .ok (index, residual) => certifiedBlobHashAfterPop ctx opening residual
      (callDataPop_next_meter _ _ _ popped) (callDataPop_room _ _ _ popped) index

private def blobHashLocalAfterPop (ctx : FrameCtx) (residual : Frame)
    (room : residual.stack.size < 1024) (index : U256) : StepResult ctx :=
  match chargeGas residual.gasMeter ctx.config.costs.opcodeBlobHash with
  | .error fault => .halt residual fault
  | .ok meter => paidHashWord ctx residual room meter (blobHashWord ctx.txEnv.blobVersionedHashes index)

private theorem certifiedBlobHashAfterPop_erases (ctx : FrameCtx) (opening residual : Frame)
    (same : residual.gasMeter = opening.gasMeter) (room : residual.stack.size < 1024) (index : U256) :
    (certifiedBlobHashAfterPop ctx opening residual same room index).val =
      blobHashLocalAfterPop ctx residual room index := by
  unfold certifiedBlobHashAfterPop blobHashLocalAfterPop
  split <;> rename_i result charged <;> (conv => rhs; rw [charged]) <;> rfl

private def blobHashLocalAction {m : Type → Type} [Monad m] : Handler m :=
  fun ctx opening ↦
    match popped : callDataPop opening with
    | .error (residual, fault) => pure (.halt residual fault)
    | .ok (index, residual) => pure (blobHashLocalAfterPop ctx residual (callDataPop_room _ _ _ popped) index)

private theorem certifyBlobHash_erases {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    pure (certifyBlobHash ctx opening).val = (blobHash (m := m) ctx opening) := by
  calc
    _ = blobHashLocalAction ctx opening := by
      unfold certifyBlobHash blobHashLocalAction
      split
      · rfl
      · rw [certifiedBlobHashAfterPop_erases]
    _ = _ := by
      rfl

private def ancestorHashWord (hashes : Array Hash32) (current requested : Nat) :
    Except Nat (Option (Nat × Hash32)) :=
  if admitted : requested < current ∧ current ≤ requested + 256 then
    let offset := current - requested
    if present : offset ≤ hashes.size then
      .ok (some (offset, hashes[hashes.size - offset]'(by
        have _positive := admitted.1
        omega)))
    else .error offset
  else .ok none

private def certifyBlockHashAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (opening residual : Frame) (same : residual.gasMeter = opening.gasMeter)
    (room : residual.stack.size < 1024) (word : U256) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match charged : chargeGas residual.gasMeter ctx.config.costs.opcodeBlockHash with
  | .error fault => pure ⟨.halt residual fault, callDataReachedCoordinates opening residual same⟩
  | .ok meter =>
    match ancestorHashWord ctx.blockEnv.blockHashes ctx.blockEnv.number word.toNat with
    | .error offset => fun _ ↦ ExceptT.mk (pure (.error (.ancestorHashUnavailable offset)))
    | .ok none => pure (certifiedHashWord ctx opening residual room same _ meter charged U256.zero)
    | .ok (some (offset, hash)) => do
      liftState (trackAncestorAccess offset)
      pure (certifiedHashWord ctx opening residual room same _ meter charged (U256.ofBeBytes32 hash.toBytes32))

private def blockHashLocalAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx) (residual : Frame)
    (room : residual.stack.size < 1024) (word : U256) : VmM m (StepResult ctx) :=
  match chargeGas residual.gasMeter ctx.config.costs.opcodeBlockHash with
  | .error fault => pure (.halt residual fault)
  | .ok meter =>
    match ancestorHashWord ctx.blockEnv.blockHashes ctx.blockEnv.number word.toNat with
    | .error offset => fun _ ↦ ExceptT.mk (pure (.error (.ancestorHashUnavailable offset)))
    | .ok none => pure (paidHashWord ctx residual room meter U256.zero)
    | .ok (some (offset, hash)) => do
      liftState (trackAncestorAccess offset)
      pure (paidHashWord ctx residual room meter (U256.ofBeBytes32 hash.toBytes32))

private theorem certifyBlockHashAfterPop_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening residual : Frame) (same : residual.gasMeter = opening.gasMeter)
    (room : residual.stack.size < 1024) (word : U256) :
    Subtype.val <$> certifyBlockHashAfterPop (m := m) ctx opening residual same room word =
      blockHashLocalAfterPop ctx residual room word := by
  unfold certifyBlockHashAfterPop blockHashLocalAfterPop
  split
  · rename_i fault charged
    simp only [charged, map_pure]
  · rename_i meter charged
    conv =>
      rhs
      rw [charged]
    split
    · change StateT.map Subtype.val _ = _
      unfold StateT.map
      funext world
      change ExceptT.bind _ _ = _
      unfold ExceptT.bind
      simp only [ExceptT.mk, pure_bind, ExceptT.bindCont]
    · simp only [map_pure, certifiedHashWord]
    · simp only [map_bind, map_pure, certifiedHashWord]

private def certifyBlockHash {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match popped : callDataPop opening with
  | .error (residual, fault) =>
    pure ⟨.halt residual fault, callDataReachedCoordinates opening residual (callDataPop_halt_meter _ _ _ popped)⟩
  | .ok (word, residual) => certifyBlockHashAfterPop ctx opening residual
      (callDataPop_next_meter _ _ _ popped) (callDataPop_room _ _ _ popped) word

private def blockHashLocalAction {m : Type → Type} [Monad m] : Handler m :=
  fun ctx opening ↦
    match popped : callDataPop opening with
    | .error (residual, fault) => pure (.halt residual fault)
    | .ok (word, residual) => blockHashLocalAfterPop ctx residual (callDataPop_room _ _ _ popped) word

private theorem certifyBlockHash_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyBlockHash (m := m) ctx opening = blockHash ctx opening := by
  calc
    _ = blockHashLocalAction ctx opening := by
      unfold certifyBlockHash blockHashLocalAction
      split
      · simp only [map_pure]
      · exact certifyBlockHashAfterPop_erases _ _ _ _ _ _
    _ = _ := by
      rfl

/-- Select the ancestor and blob words over the earlier local producers. -/
private def ancestorAndBlobOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .blockhash, ctx, opening => some (certifyBlockHash ctx opening)
  | .blobhash, ctx, opening => some (deferCertifiedOpcode opening (certifyBlobHash ctx))
  | op, ctx, opening => codeAndReturnCopyOverrides op ctx opening

private theorem ancestorAndBlobOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (ancestorAndBlobOverrides (m := m) op ctx opening).isSome =
      ((codeAndReturnCopyOverrides (m := m) op ctx opening).isSome || [0x40, 0x49].contains op.toByte) := by
  cases op <;> rfl

private theorem ancestorAndBlobOverrides_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : ancestorAndBlobOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact codeAndReturnCopyOverrides_erases _ _ _ _ found
  · simp only [ancestorAndBlobOverrides, Option.some.injEq] at found
    subst action
    exact certifyBlockHash_erases ctx opening
  · simp only [ancestorAndBlobOverrides, Option.some.injEq] at found
    subst action
    rw [deferCertifiedOpcode_eq, map_pure]
    exact certifyBlobHash_erases ctx opening

private theorem ancestorAndBlobFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, ancestorAndBlobOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction ancestorAndBlobOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases ancestorAndBlobOverrides fallback ancestorAndBlobOverrides_erases otherwise)
    ctx opening

private theorem ancestorAndBlobFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, ancestorAndBlobOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction ancestorAndBlobOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (ancestorAndBlobFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def testAncestorBlobHashes (count : Nat) : Array Hash32 :=
  (Array.range count).map fun index ↦ Hash32.ofBytes32 (FixedBytes.ofNat
    (if index == 1 then 0 else if index == 2 then 2^255 + 147 else 256 + index * 257))

private def ancestorAndBlobTest (byte : UInt8) (number count : Nat) (oldest : Option Nat)
    (words : List Nat) (gas price tag reachedPc remaining : Nat)
    (result : Option Nat) (reachedOldest : Option Nat) : Bool := Id.run do
  let base := pushTestContext [0x00, 0x5b, byte, 0xfe]
  let hashes := testAncestorBlobHashes count
  let ctx := { base with
    blockEnv.number := number
    blockEnv.blockHashes := hashes
    txEnv.blobVersionedHashes := hashes
    config.costs.opcodeBlockHash := price
    config.costs.opcodeBlobHash := price }
  let opening := { jumpTestFrame gas (pushTestStack words) with
    pc := 2
    gasMeter := ⟨gas, 89, 2^256 + 31, -59, 97, 2^256 + 103⟩ }
  let target := { opening with
    pc := reachedPc
    gasMeter.gasLeft := remaining
    stack := pushTestStack (result.elim (words.drop 1) (· :: words.drop 1)) }
  let world := { testInitial 20 with tx.block.oldestAncestorOffset := oldest }
  let cache := [([0xff], meterFields opening.gasMeter)]
  let certified := fetchCertifiedOpcode
    (overrideCertifiedInstruction ancestorAndBlobOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx opening).run world).run).run cache
  let (raw, rawCache) := (((step ctx opening).run world).run).run cache
  let compare (stepResult : StepResult ctx) : Bool :=
    match stepResult with
    | .continue frame => tag == 0 && jumpTestFrameModel frame == jumpTestFrameModel target
    | .halt frame .stackUnderflow => tag == 1 && jumpTestFrameModel frame == jumpTestFrameModel target
    | .halt frame .outOfGas => tag == 2 && jumpTestFrameModel frame == jumpTestFrameModel target
    | _ => false
  let compareWorld (reached : VmWorld Probe) :=
    reached.tx.block.oldestAncestorOffset == reachedOldest &&
      jumpTestWorldModel reached == jumpTestWorldModel world
  reachedCache == cache && rawCache == cache &&
    match reply, raw with
    | .ok (selected, after), .ok (rawResult, rawWorld) =>
      compare (eraseOpcode selected) && compare rawResult &&
        compareWorld after && compareWorld rawWorld
    | .error (.ancestorHashUnavailable offset), .error (.ancestorHashUnavailable rawOffset) =>
      tag == 3 && result == some offset && offset == rawOffset
    | _, _ => false

private def ancestorAndBlobFallback : Bool := Id.run do
  let ctx := pushTestContext [0x43]
  let opening := jumpTestFrame 19 Stack.empty
  let initial := testInitial 20
  let run (fault : Bool) :=
    fetchCertifiedOpcode (overrideCertifiedInstruction ancestorAndBlobOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    pushTestModel (eraseOpcode selected) == some (3, jumpTestFrameModel opening, [0x43]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial && successCache == reached && failureCache == reached
  | _, _ => false

private def ancestorAndBlobOverrideCount : Nat :=
  let ctx := pushTestContext []
  let opening := jumpTestFrame 0 Stack.empty
  ((List.range 256).filter fun byte =>
    ((Ops.ofByte? (UInt8.ofNat byte)).bind fun op =>
      ancestorAndBlobOverrides (m := Probe) op ctx opening).isSome).length

#guard ancestorAndBlobOverrideCount == 123
#guard ancestorAndBlobFallback
#guard ancestorAndBlobTest 0x40 300 3 (some 7) []
  0 20 1 2 0 none (some 7)
#guard ancestorAndBlobTest 0x40 300 3 (some 7) [296, 11]
  19 20 2 2 19 none (some 7)
#guard ancestorAndBlobTest 0x40 300 3 (some 7) [296, 13]
  21 20 3 2 1 (some 4) (some 7)
#guard ancestorAndBlobTest 0x40 300 0 none [299, 17]
  20 20 3 2 0 (some 1) none
#guard ancestorAndBlobTest 0x40 300 3 none [299, 19]
  20 20 0 3 0 (some 57896044618658097711785492504343953926634992332820282019728792003956564820115) (some 1)
#guard ancestorAndBlobTest 0x40 300 3 (some 1) [298, 23]
  20 20 0 3 0 (some 0) (some 2)
#guard ancestorAndBlobTest 0x40 300 3 (some 7) [297, 29]
  20 20 0 3 0 (some 256) (some 7)
#guard ancestorAndBlobTest 0x40 300 0 (some 7) [300, 31]
  20 20 0 3 0 (some 0) (some 7)
#guard ancestorAndBlobTest 0x40 300 3 (some 7) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 37]
  20 20 0 3 0 (some 0) (some 7)
#guard ancestorAndBlobTest 0x40 300 256 (some 7) [44, 41]
  20 20 0 3 0 (some 256) (some 256)
#guard ancestorAndBlobTest 0x40 300 257 (some 7) [43, 43]
  20 20 0 3 0 (some 0) (some 7)
#guard ancestorAndBlobTest 0x40 115792089237316195423570985008687907853269984665640564039457584007913129640191 256 (some 1) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 47]
  20 20 0 3 0 (some 256) (some 256)
#guard ancestorAndBlobTest 0x40 115792089237316195423570985008687907853269984665640564039457584007913129640192 257 (some 1) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 53]
  20 20 0 3 0 (some 0) (some 1)
#guard ancestorAndBlobTest 0x40 300 3 none [298, 59]
  0 0 0 3 0 (some 0) (some 2)
#guard ancestorAndBlobTest 0x40 300 3 none (299 :: (List.range 1023).map (· + 1))
  23 23 0 3 0 (some 57896044618658097711785492504343953926634992332820282019728792003956564820115) (some 1)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) []
  0 3 1 2 0 none (some 7)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) [0, 61]
  2 3 2 2 2 none (some 7)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) [0, 67]
  3 3 0 3 0 (some 256) (some 7)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) [1, 71]
  3 3 0 3 0 (some 0) (some 7)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) [2, 73]
  3 3 0 3 0 (some 57896044618658097711785492504343953926634992332820282019728792003956564820115) (some 7)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) [3, 79]
  3 3 0 3 0 (some 0) (some 7)
#guard ancestorAndBlobTest 0x49 300 0 (some 7) [0, 83]
  3 3 0 3 0 (some 0) (some 7)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) [18446744073709551616, 89]
  3 3 0 3 0 (some 0) (some 7)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) [115792089237316195423570985008687907853269984665640564039457584007913129639935, 97]
  3 3 0 3 0 (some 0) (some 7)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) [2, 101]
  0 0 0 3 0 (some 57896044618658097711785492504343953926634992332820282019728792003956564820115) (some 7)
#guard ancestorAndBlobTest 0x49 300 3 (some 7) (2 :: (List.range 1023).map (· + 1))
  11 11 0 3 0 (some 57896044618658097711785492504343953926634992332820282019728792003956564820115) (some 7)

end CertifiedAncestorAndBlobWords


section CertifiedSelfBalanceAndExtHash

open STFSpec.Vm.Instructions (Ops Handler opImplementation selfBalance extcodehash)

private def selfBalancePaidWord (ctx : FrameCtx) (frame : Frame) (meter : GasMeter)
    (word : U256) : StepResult ctx :=
  if full : frame.stack.size = 1024 then
    .halt { frame with gasMeter := meter } .stackOverflow
  else
    match frame with
    | ⟨pc, stack, memory, _, logs, deleted, returnData, addresses, slots⟩ =>
      .continue ⟨pc + 1, balancePush stack (Nat.lt_of_le_of_ne stack.size_le full) word,
        memory, meter, logs, deleted, returnData, addresses, slots⟩

private def selfBalancePaidReference (ctx : FrameCtx) (frame : Frame) (meter : GasMeter)
    (word : U256) : StepResult ctx :=
  if full : frame.stack.size = 1024 then
    .halt { frame with gasMeter := meter } .stackOverflow
  else
    match pushed : frame.stack.push word with
    | .error fault => False.elim (full ((Stack.push_eq_error_iff frame.stack word fault).mp pushed).1)
    | .ok stack => .continue { frame with pc := frame.pc + 1, stack, gasMeter := meter }

private theorem selfBalancePaidWord_eq (ctx : FrameCtx) (frame : Frame) (meter : GasMeter)
    (word : U256) : selfBalancePaidWord ctx frame meter word = selfBalancePaidReference ctx frame meter word := by
  by_cases full : frame.stack.size = 1024
  · unfold selfBalancePaidWord selfBalancePaidReference
    rw [dite_eq_left full, dite_eq_left full]
  · have actual := balancePushActual frame.stack (Nat.lt_of_le_of_ne frame.stack.size_le full) word
    have reference : selfBalancePaidReference ctx frame meter word =
        .continue { frame with
          pc := frame.pc + 1
          stack := balancePush frame.stack (Nat.lt_of_le_of_ne frame.stack.size_le full) word
          gasMeter := meter } := by
      unfold selfBalancePaidReference
      rw [dite_eq_right full]
      split
      · rename_i fault pushed
        exact False.elim (full ((Stack.push_eq_error_iff frame.stack word fault).mp pushed).1)
      · rename_i stack pushed
        have eq := Except.ok.inj (actual.symm.trans pushed)
        rw [eq]
    unfold selfBalancePaidWord
    rw [dite_eq_right full, reference]

private def certifySelfBalance {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match charged : chargeGas opening.gasMeter ctx.config.costs.opcodeSelfBalance with
  | .error fault => pure ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok meter => do
    let account ← liftState (getAccount ctx.currentTarget)
    pure ⟨selfBalancePaidWord ctx opening meter account.balance, by
      obtain ⟨baseline, committed⟩ := callDataPaidMeter opening opening meter _ rfl charged
      unfold selfBalancePaidWord
      split
      · exact ⟨baseline, committed⟩
      · cases opening
        exact ⟨baseline, committed⟩⟩

private def selfBalanceLocalAction {m : Type → Type} [Monad m] : Handler m :=
  fun ctx opening ↦
    match chargeGas opening.gasMeter ctx.config.costs.opcodeSelfBalance with
    | .error fault => pure (.halt opening fault)
    | .ok meter => do
      let account ← liftState (getAccount ctx.currentTarget)
      pure (selfBalancePaidReference ctx opening meter account.balance)

private theorem certifySelfBalance_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifySelfBalance (m := m) ctx opening = selfBalance ctx opening := by
  calc
    _ = selfBalanceLocalAction ctx opening := by
      unfold certifySelfBalance selfBalanceLocalAction
      split
      · rename_i fault charged
        simp only [charged, map_pure]
      · rename_i meter charged
        simp only [charged, map_bind, map_pure, selfBalancePaidWord_eq]
    _ = _ := by
      rfl

private def extHashWarmth (cfg : VmConfig) (warm : AddrSet) (address : Address) : AddrSet × Nat :=
  if address ∈ warm then (warm, cfg.costs.warmAccess)
  else (warm.insert address, cfg.costs.coldAccountAccess)

private def extHashWord (consts : HashConsts) (account : Account) : U256 :=
  if account = emptyAccount consts then U256.zero
  else U256.ofBeBytes32 account.codeHash.toBytes32

private def extHashPaidWord (ctx : FrameCtx) (frame : Frame) (room : frame.stack.size < 1024)
    (addresses : AddrSet) (meter : GasMeter) (word : U256) : StepResult ctx :=
  match frame with
  | ⟨pc, stack, memory, _, logs, deleted, returnData, _, slots⟩ =>
    .continue ⟨pc + 1, callDataLoadPush stack word room, memory, meter, logs, deleted, returnData, addresses, slots⟩

private def extHashPaidAction {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening residual : Frame)
    (same : residual.gasMeter = opening.gasMeter) (room : residual.stack.size < 1024)
    (addresses : AddrSet) (price : Nat) (meter : GasMeter)
    (charged : chargeGas residual.gasMeter price = .ok meter)
    (address : Address) (consts : HashConsts) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} := do
  let account ← liftState (getAccount address)
  pure ⟨extHashPaidWord ctx residual room addresses meter (extHashWord consts account), by
    obtain ⟨baseline, committed⟩ := callDataPaidMeter opening residual meter _ same charged
    cases residual
    exact ⟨baseline, committed⟩⟩

private def extHashPaidReference {m : Type → Type} [Monad m] (ctx : FrameCtx) (residual : Frame)
    (room : residual.stack.size < 1024) (addresses : AddrSet) (meter : GasMeter)
    (address : Address) (consts : HashConsts) : VmM m (StepResult ctx) := do
  let account ← liftState (getAccount address)
  pure (extHashPaidWord ctx residual room addresses meter (extHashWord consts account))

private theorem extHashPaidAction_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening residual : Frame) (same : residual.gasMeter = opening.gasMeter)
    (room : residual.stack.size < 1024) (addresses : AddrSet) (price : Nat) (meter : GasMeter)
    (charged : chargeGas residual.gasMeter price = .ok meter) (address : Address) (consts : HashConsts) :
    Subtype.val <$> extHashPaidAction (m := m) ctx opening residual same room addresses price meter charged address consts =
      extHashPaidReference ctx residual room addresses meter address consts := by
  simp only [extHashPaidAction, extHashPaidReference, map_bind, map_pure]

@[inline] private def certifyExtHashAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening residual : Frame)
    (same : residual.gasMeter = opening.gasMeter) (room : residual.stack.size < 1024) (word : U256) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  let address := Address.ofU256Masked word
  let (addresses, price) := extHashWarmth ctx.config residual.accessedAddresses address
  match charged : chargeGas residual.gasMeter price with
  | .error fault =>
    pure ⟨.halt { residual with accessedAddresses := addresses } fault,
      callDataReachedCoordinates opening { residual with accessedAddresses := addresses } same⟩
  | .ok meter => fun world ↦
    (extHashPaidAction ctx opening residual same room addresses price meter charged address world.tx.block.consts).run world

private def extHashLocalAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx) (residual : Frame)
    (room : residual.stack.size < 1024) (word : U256) : VmM m (StepResult ctx) :=
  let address := Address.ofU256Masked word
  let (addresses, price) := extHashWarmth ctx.config residual.accessedAddresses address
  match chargeGas residual.gasMeter price with
  | .error fault => pure (.halt { residual with accessedAddresses := addresses } fault)
  | .ok meter => fun world ↦
    (extHashPaidReference ctx residual room addresses meter address world.tx.block.consts).run world

private theorem certifyExtHashAfterPop_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening residual : Frame) (same : residual.gasMeter = opening.gasMeter)
    (room : residual.stack.size < 1024) (word : U256) :
    Subtype.val <$> certifyExtHashAfterPop (m := m) ctx opening residual same room word =
      extHashLocalAfterPop ctx residual room word := by
  unfold certifyExtHashAfterPop extHashLocalAfterPop
  dsimp only
  generalize selected : extHashWarmth ctx.config residual.accessedAddresses (Address.ofU256Masked word) = pair
  rcases pair with ⟨addresses, price⟩
  dsimp only
  split
  · rename_i fault charged
    simp only [charged, map_pure]
  · rename_i meter charged
    conv =>
      rhs
      rw [charged]
    funext world
    exact congrArg (·.run world) (extHashPaidAction_erases ctx opening residual same room addresses price
      meter charged (Address.ofU256Masked word) world.tx.block.consts)

private def certifyExtHash {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match popped : callDataPop opening with
  | .error (residual, fault) =>
    pure ⟨.halt residual fault, callDataReachedCoordinates opening residual (callDataPop_halt_meter _ _ _ popped)⟩
  | .ok (word, residual) => certifyExtHashAfterPop ctx opening residual
      (callDataPop_next_meter _ _ _ popped) (callDataPop_room _ _ _ popped) word

private def extHashLocalAction {m : Type → Type} [Monad m] : Handler m :=
  fun ctx opening ↦
    match popped : callDataPop opening with
    | .error (residual, fault) => pure (.halt residual fault)
    | .ok (word, residual) => extHashLocalAfterPop ctx residual (callDataPop_room _ _ _ popped) word

private theorem certifyExtHash_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyExtHash (m := m) ctx opening = extcodehash ctx opening := by
  calc
    _ = extHashLocalAction ctx opening := by
      unfold certifyExtHash extHashLocalAction
      split
      · simp only [map_pure]
      · exact certifyExtHashAfterPop_erases _ _ _ _ _ _
    _ = _ := by
      rfl

/-- Select the current balance and external code hash over the earlier local producers. -/
private def accountWordsOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .extcodehash, ctx, opening => some (certifyExtHash ctx opening)
  | .selfbalance, ctx, opening => some (certifySelfBalance ctx opening)
  | op, ctx, opening => ancestorAndBlobOverrides op ctx opening

private theorem accountWordsOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (accountWordsOverrides (m := m) op ctx opening).isSome =
      ((ancestorAndBlobOverrides (m := m) op ctx opening).isSome || [0x3f, 0x47].contains op.toByte) := by
  cases op <;> rfl

private theorem accountWordsOverrides_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : accountWordsOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact ancestorAndBlobOverrides_erases _ _ _ _ found
  · simp only [accountWordsOverrides, Option.some.injEq] at found
    subst action
    exact certifyExtHash_erases ctx opening
  · simp only [accountWordsOverrides, Option.some.injEq] at found
    subst action
    exact certifySelfBalance_erases ctx opening

private theorem accountWordsFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, accountWordsOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction accountWordsOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases accountWordsOverrides fallback accountWordsOverrides_erases otherwise)
    ctx opening

private theorem accountWordsFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, accountWordsOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction accountWordsOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (accountWordsFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def accountWordWorld (opening : BalanceControlFrame) (value : Option (Nat × Nat × Nat))
    (missing : Option Nat) : VmWorld Probe :=
  let base := balanceControlWorld opening none none
  let provider : PreState Probe := {
    base.tx.block.preState with
    getAccount? := fun address trace =>
      let reply := match missing with
        | some root => .error (.missing (.node (Hash32.ofBytes32 (FixedBytes.ofNat root))))
        | none => .ok (value.map fun (nonce, balance, hash) =>
            ⟨nonce, U256.ofNat balance, Hash32.ofBytes32 (FixedBytes.ofNat hash)⟩)
      (reply, trace ++ [(address.toBytes.toList, (0, 0, 0, 0, 0, 0))])
    getCode := fun _ trace =>
      (.ok ByteArray.empty, trace ++ [([0xff, 0xff], (0, 0, 0, 0, 0, 0))])
  }
  { base with tx.block.preState := provider }

private def accountWordContext (byte : UInt8) (target : Nat) (prices : Nat × Nat × Nat) : FrameCtx :=
  let base := pushTestContext [0x00, 0x5b, byte, 0xfe]
  let (warm, cold, selfPrice) := prices
  { base with
    currentTarget := Address.ofNat target
    isStatic := true
    config.costs.warmAccess := warm
    config.costs.coldAccountAccess := cold
    config.costs.opcodeSelfBalance := selfPrice }

private def accountWordResult {ctx : FrameCtx} (result : StepResult ctx) : Option (Nat × Frame) :=
  match result with
  | .halt frame .stackOverflow => some (3, frame)
  | other => balanceControlResult other

private def accountWordTest (byte : UInt8) (target : Nat) (prices : Nat × Nat × Nat)
    (value : Option (Nat × Nat × Nat)) (missing : Option Nat)
    (opening reached : BalanceControlFrame) (tag : Nat) (callback : List Nat) : Bool := Id.run do
  let ctx := accountWordContext byte target prices
  let frame := balanceControlFrame opening
  let wanted := balanceControlFrame reached
  let world := accountWordWorld opening value missing
  let cache := [([0xff], meterFields frame.gasMeter)]
  let expected := cache ++ callback.map fun address =>
    ((Address.ofNat address).toBytes.toList, (0, 0, 0, 0, 0, 0))
  let certified := fetchCertifiedOpcode
    (overrideCertifiedInstruction accountWordsOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx frame).run world).run).run cache
  let (raw, rawCache) := (((step ctx frame).run world).run).run cache
  reachedCache == expected && rawCache == expected &&
    match reply, raw with
    | .ok (selected, after), .ok (result, rawWorld) =>
      let goal := some (tag, jumpTestFrameModel wanted)
      ((accountWordResult (eraseOpcode selected)).map fun (t, reachedFrame) => (t, jumpTestFrameModel reachedFrame)) == goal &&
        ((accountWordResult result).map fun (t, reachedFrame) => (t, jumpTestFrameModel reachedFrame)) == goal &&
        balanceControlWorldMatches after reached && balanceControlWorldMatches rawWorld reached
    | .error (.state (.witness (.missing (.node root)))), .error (.state (.witness (.missing (.node rawRoot)))) =>
      tag == 4 && missing == some root.toNat && root == rawRoot
    | _, _ => false

private def accountWordsFallback : Bool := Id.run do
  let ctx := pushTestContext [0x43]
  let opening := jumpTestFrame 19 Stack.empty
  let initial := testInitial 20
  let run (fault : Bool) :=
    fetchCertifiedOpcode (overrideCertifiedInstruction accountWordsOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    pushTestModel (eraseOpcode selected) == some (3, jumpTestFrameModel opening, [0x43]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial && successCache == reached && failureCache == reached
  | _, _ => false

private def accountWordsOverrideCount : Nat :=
  let ctx := pushTestContext []
  let opening := jumpTestFrame 0 Stack.empty
  ((List.range 256).filter fun byte =>
    ((Ops.ofByte? (UInt8.ofNat byte)).bind fun op =>
      accountWordsOverrides (m := Probe) op ctx opening).isSome).length

#guard accountWordsOverrideCount == 125
#guard accountWordsFallback
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (100, 3000, 5) none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨2, ((List.range 1024).map (· + 1)), ⟨4, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, ((List.range 1024).map (· + 1)), ⟨4, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩ 2 []
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (100, 3000, 5) (some (7, 115792089237316195423570985008687907853269984665640564039457584007913129639895, 89477152217924674838424037953991966239322087453347756267410168184682657981552)) none
  ⟨2, ((List.range 1024).map (· + 1)), ⟨5, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, ((List.range 1024).map (· + 1)), ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 3 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (100, 3000, 5) none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨2, ((List.range 1024).map (· + 1)), ⟨5, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, ((List.range 1024).map (· + 1)), ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 4 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (100, 3000, 5) (some (7, 115792089237316195423570985008687907853269984665640564039457584007913129639895, 89477152217924674838424037953991966239322087453347756267410168184682657981552)) none
  ⟨2, [], ⟨5, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [115792089237316195423570985008687907853269984665640564039457584007913129639895], ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (100, 3000, 5) none none
  ⟨2, [11, 17], ⟨5, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [0, 11, 17], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (100, 3000, 5) none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨2, [19, 23], ⟨5, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [(730750818665451459101842416358141509827966274873, (some 57))], [(730750818665451459101842416358141509827966274873, (some 61))]⟩
  ⟨3, [57, 19, 23], ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [(730750818665451459101842416358141509827966274873, (some 57))], [(730750818665451459101842416358141509827966274873, (some 61))]⟩ 0 []
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (100, 3000, 5) none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨2, [29], ⟨5, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], [(730750818665451459101842416358141509827966274873, (some 61))]⟩
  ⟨3, [61, 29], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], [(730750818665451459101842416358141509827966274873, (some 61))]⟩ 0 []
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (100, 3000, 5) (some (7, 115792089237316195423570985008687907853269984665640564039457584007913129639895, 89477152217924674838424037953991966239322087453347756267410168184682657981552)) none
  ⟨2, [31], ⟨5, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [(730750818665451459101842416358141509827966274873, none)], [(730750818665451459101842416358141509827966274873, (some 61))]⟩
  ⟨3, [0, 31], ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [(730750818665451459101842416358141509827966274873, none)], [(730750818665451459101842416358141509827966274873, (some 61))]⟩ 0 []
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (7, 11, 0) (some (7, 115792089237316195423570985008687907853269984665640564039457584007913129639895, 89477152217924674838424037953991966239322087453347756267410168184682657981552)) none
  ⟨2, [37], ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [115792089237316195423570985008687907853269984665640564039457584007913129639895, 37], ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x47 730750818665451459101842416358141509827966274873 (0, 11, 9) (some (7, 115792089237316195423570985008687907853269984665640564039457584007913129639895, 89477152217924674838424037953991966239322087453347756267410168184682657981552)) none
  ⟨2, [41], ⟨9, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [115792089237316195423570985008687907853269984665640564039457584007913129639895, 41], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨2, [], ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, [], ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩ 1 []
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 43], ⟨2999, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, [43], ⟨2999, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩ 2 []
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 47], ⟨99, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, [47], ⟨99, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩ 2 []
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) none none
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 53], ⟨3000, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [0, 53], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) (some (0, 0, 89477152217924674838424037953991966239322087453347756267410168184682657981552)) none
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 59], ⟨100, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [0, 59], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) (some (7, 115792089237316195423570985008687907853269984665640564039457584007913129639895, 89477152217924674838424037953991966239322087453347756267410168184682657981552)) none
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 61], ⟨3000, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [89477152217924674838424037953991966239322087453347756267410168184682657981552, 61], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) (some (0, 0, 57896044618658097711785492504343953926634992332820282019728792003956564819987)) none
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 67], ⟨100, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [57896044618658097711785492504343953926634992332820282019728792003956564819987, 67], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) (some (1, 0, 89477152217924674838424037953991966239322087453347756267410168184682657981552)) none
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 71], ⟨3000, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [89477152217924674838424037953991966239322087453347756267410168184682657981552, 71], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) none (some 108072616621495115728666252674775380663051985687931193103493745074052254330606)
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 73], ⟨3000, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, [73], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 4 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) (some (0, 0, 57896044618658097711785492504343953926634992332820282019728792003956564819987)) none
  ⟨2, (57896044618658097713354767938921374936259391147724041040112522374900539723065 :: (List.range 1023).map (· + 1)), ⟨100, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, (57896044618658097711785492504343953926634992332820282019728792003956564819987 :: (List.range 1023).map (· + 1)), ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (100, 3000, 5) (some (7, 115792089237316195423570985008687907853269984665640564039457584007913129639895, 89477152217924674838424037953991966239322087453347756267410168184682657981552)) none
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 79], ⟨3000, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [(730750818665451459101842416358141509827966274873, none)], [(730750818665451459101842416358141509827966274873, (some 61))]⟩
  ⟨3, [0, 79], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [(730750818665451459101842416358141509827966274873, none)], [(730750818665451459101842416358141509827966274873, (some 61))]⟩ 0 []
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (0, 11, 9) (some (0, 0, 57896044618658097711785492504343953926634992332820282019728792003956564819987)) none
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 83], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [57896044618658097711785492504343953926634992332820282019728792003956564819987, 83], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]
#guard accountWordTest 0x3f 730750818665451459101842416358141509827966274873 (0, 11, 9) (some (0, 0, 57896044618658097711785492504343953926634992332820282019728792003956564819987)) none
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 89], ⟨11, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [57896044618658097711785492504343953926634992332820282019728792003956564819987, 89], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873]

end CertifiedSelfBalanceAndExtHash


section CertifiedExternalCode

open STFSpec.Vm.Instructions (Ops Handler opImplementation extcodesize extcodecopy)

private def externalCodePop (stack : Stack) : Except Stack (U256 × Stack) :=
  if empty : stack.size = 0 then .error stack
  else
    match popped : stack.pop with
    | .error fault => False.elim (wordPopNotError stack fault empty popped)
    | .ok result => .ok result

private theorem externalCodePop_room (stack tail : Stack) (word : U256)
    (popped : externalCodePop stack = .ok (word, tail)) : tail.size < 1024 := by
  unfold externalCodePop at popped
  split at popped
  · contradiction
  · rename_i nonempty
    split at popped
    · rename_i fault failed
      exact False.elim (wordPopNotError stack fault nonempty failed)
    · rename_i result reached
      have identified := Except.ok.inj popped
      cases identified
      exact balancePushRoom stack tail word reached

private def readExternalCode {m : Type → Type} [Monad m] (address : Address) : VmM m ByteArray := do
  let account ← liftState (getAccount address)
  liftState (getCode account.codeHash)

private def externalSizeWord (ctx : FrameCtx) (frame : Frame)
    (room : frame.stack.size < 1024) (length : Nat) : StepResult ctx :=
  match frame with
  | ⟨pc, stack, memory, meter, logs, deleted, returnData, warm, slots⟩ =>
    .continue ⟨pc + 1, callDataLoadPush stack (U256.ofNat length) room, memory, meter, logs,
      deleted, returnData, warm, slots⟩

@[inline] private def certifiedExternalSizeAfterPop {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (opening residual : Frame) (same : residual.gasMeter = opening.gasMeter)
    (address : Address) (room : residual.stack.size < 1024) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  let (warm, accessPrice) := extHashWarmth ctx.config residual.accessedAddresses address
  let warmed := { residual with accessedAddresses := warm }
  match charged : chargeGas warmed.gasMeter (accessPrice + ctx.config.costs.warmAccess) with
  | .error fault => pure ⟨.halt warmed fault, callDataReachedCoordinates opening warmed same⟩
  | .ok meter => do
    let code ← readExternalCode address
    pure ⟨externalSizeWord ctx { warmed with gasMeter := meter } room code.size, by
      obtain ⟨baseline, committed⟩ := callDataPaidMeter opening warmed meter _ same charged
      cases residual
      exact ⟨baseline, committed⟩⟩

private def externalSizeLocalAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (residual : Frame) (address : Address) (room : residual.stack.size < 1024) : VmM m (StepResult ctx) :=
  let (warm, accessPrice) := extHashWarmth ctx.config residual.accessedAddresses address
  let warmed := { residual with accessedAddresses := warm }
  match chargeGas warmed.gasMeter (accessPrice + ctx.config.costs.warmAccess) with
  | .error fault => pure (.halt warmed fault)
  | .ok meter => do
    let code ← readExternalCode address
    pure (externalSizeWord ctx { warmed with gasMeter := meter } room code.size)

private theorem certifiedExternalSizeAfterPop_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening residual : Frame) (same : residual.gasMeter = opening.gasMeter)
    (address : Address) (room : residual.stack.size < 1024) :
    Subtype.val <$> certifiedExternalSizeAfterPop (m := m) ctx opening residual same address room =
      externalSizeLocalAfterPop ctx residual address room := by
  unfold certifiedExternalSizeAfterPop externalSizeLocalAfterPop
  generalize selected : extHashWarmth ctx.config residual.accessedAddresses address = pair
  rcases pair with ⟨warm, price⟩
  dsimp only
  split
  · rename_i fault charged
    simp only [charged, map_pure]
  · rename_i meter charged
    simp only [charged, map_bind, map_pure]

private def certifyExternalSize {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match opening with
  | ⟨pc, stack, memory, meter, logs, deleted, returnData, warm, slots⟩ =>
    match popped : externalCodePop stack with
    | .error original =>
      pure ⟨.halt ⟨pc, original, memory, meter, logs, deleted, returnData, warm, slots⟩ .stackUnderflow,
        ⟨rfl, rfl⟩⟩
    | .ok (word, residual) =>
      certifiedExternalSizeAfterPop ctx ⟨pc, stack, memory, meter, logs, deleted, returnData, warm, slots⟩
        ⟨pc, residual, memory, meter, logs, deleted, returnData, warm, slots⟩ rfl (Address.ofU256Masked word)
        (externalCodePop_room _ _ _ popped)

private def externalSizeLocal {m : Type → Type} [Monad m] : Handler m :=
  fun ctx opening ↦
    match opening with
    | ⟨pc, stack, memory, meter, logs, deleted, returnData, warm, slots⟩ =>
      match popped : externalCodePop stack with
      | .error original =>
        pure (.halt ⟨pc, original, memory, meter, logs, deleted, returnData, warm, slots⟩ .stackUnderflow)
      | .ok (word, residual) =>
        externalSizeLocalAfterPop ctx ⟨pc, residual, memory, meter, logs, deleted, returnData, warm, slots⟩
          (Address.ofU256Masked word) (externalCodePop_room _ _ _ popped)

private theorem certifyExternalSize_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyExternalSize (m := m) ctx opening = extcodesize ctx opening := by
  calc
    _ = externalSizeLocal ctx opening := by
      cases opening
      unfold certifyExternalSize externalSizeLocal
      dsimp only
      split
      · simp only [map_pure]
      · exact certifiedExternalSizeAfterPop_erases _ _ _ _ _ _
    _ = _ := by
      rfl

/-- Select external code size over the earlier local producers. -/
private def externalCodeOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .extcodesize, ctx, opening => some (certifyExternalSize ctx opening)
  | op, ctx, opening => accountWordsOverrides op ctx opening

private theorem externalCodeOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (externalCodeOverrides (m := m) op ctx opening).isSome =
      ((accountWordsOverrides (m := m) op ctx opening).isSome || op.toByte == 0x3b) := by
  cases op <;> rfl

private theorem externalCodeOverrides_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : externalCodeOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact accountWordsOverrides_erases _ _ _ _ found
  · simp only [externalCodeOverrides, Option.some.injEq] at found
    subst action
    exact certifyExternalSize_erases ctx opening

private theorem externalCodeFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, externalCodeOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction externalCodeOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases externalCodeOverrides fallback externalCodeOverrides_erases otherwise)
    ctx opening

private theorem externalCodeFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, externalCodeOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction externalCodeOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have run := congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (externalCodeFetchErases fallback otherwise ctx opening)
  simp only [StateT.run_map, ExceptT.run_map] at run
  exact run.symm

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

private def externalCodeTestWorld (opening : BalanceControlFrame) (mode codeHash missingRoot : Nat)
    (bytes : List UInt8) : VmWorld Probe :=
  let base := balanceControlWorld opening none none
  let code := Hash32.ofBytes32 (FixedBytes.ofNat codeHash)
  let root := Hash32.ofBytes32 (FixedBytes.ofNat missingRoot)
  let provider : PreState Probe := {
    base.tx.block.preState with
    getAccount? := fun address trace =>
      let reply := if mode == 2 then .error (.missing (.node root))
        else if mode == 1 then .ok none
        else .ok (some ⟨7, U256.ofNat 233, code⟩)
      (reply, trace ++ [([0xa1] ++ address.toBytes.toList, (0, 0, 0, 0, 0, 0))])
    getCode := fun hash trace =>
      let reply := if mode == 3 then .error (.missing (.code hash)) else .ok (Bytes.ofList bytes).toByteArray
      (reply, trace ++ [([0xc1] ++ hash.toBytes32.toBytes.toList, (0, 0, 0, 0, 0, 0))])
  }
  { base with tx.block.preState := provider }

private def externalCodeTestContext (byte : UInt8) (prices : Nat × Nat × Nat × Nat × Nat) : FrameCtx :=
  let base := pushTestContext [0x00, 0x5b, byte, 0xfe]
  let (warm, cold, copy, memory, seed) := prices
  { base with
    isStatic := true
    config.costs.warmAccess := warm
    config.costs.coldAccountAccess := cold
    config.costs.opcodeCopyPerWord := copy
    config.costs.memoryPerWord := memory
    config.costs.zero := seed }

private def externalCodeTestCallbacks (account code : List Nat) : List (List UInt8 × MeterFields) :=
  (account.map fun address => ([0xa1] ++ (Address.ofNat address).toBytes.toList, (0, 0, 0, 0, 0, 0))) ++
    (code.map fun hash => ([0xc1] ++ (FixedBytes.ofNat (n := 32) hash).toBytes.toList, (0, 0, 0, 0, 0, 0)))

private def externalCodeTest (byte : UInt8) (prices : Nat × Nat × Nat × Nat × Nat)
    (mode codeHash missingRoot : Nat) (bytes : List UInt8)
    (opening reached : BalanceControlFrame) (tag : Nat) (account code : List Nat) : Bool := Id.run do
  let ctx := externalCodeTestContext byte prices
  let frame := balanceControlFrame opening
  let wanted := balanceControlFrame { reached with memory := opening.memory }
  let world := externalCodeTestWorld opening mode codeHash missingRoot bytes
  let cache := [([0xff], meterFields frame.gasMeter)]
  let expected := cache ++ externalCodeTestCallbacks account code
  let certified := fetchCertifiedOpcode
    (overrideCertifiedInstruction externalCodeOverrides (overrideProbe true))
  let (reply, reachedCache) := (((certified ctx frame).run world).run).run cache
  let (raw, rawCache) := (((step ctx frame).run world).run).run cache
  let matchesStep (result : StepResult ctx) :=
    match balanceControlResult result with
    | some (actual, next) => actual == tag && next.memory.toBytes == reached.memory &&
        jumpTestFrameModel { next with memory := wanted.memory } == jumpTestFrameModel wanted
    | none => false
  let matchesWorld (after : VmWorld Probe) :=
    balanceControlWorldMatches after reached && (after.tx.obs.codeReads.toList.map Hash32.toNat) == code
  reachedCache == expected && rawCache == expected &&
    match reply, raw with
    | .ok (selected, after), .ok (result, observed) =>
      matchesStep (eraseOpcode selected) && matchesStep result && matchesWorld after && matchesWorld observed
    | .error (.state (.witness (.missing (.node a)))), .error (.state (.witness (.missing (.node b)))) =>
      tag == 3 && a.toNat == missingRoot && a == b
    | .error (.state (.witness (.missing (.code a)))), .error (.state (.witness (.missing (.code b)))) =>
      tag == 4 && a.toNat == codeHash && a == b
    | _, _ => false

private def externalCodeFallback : Bool := Id.run do
  let ctx := pushTestContext [0x43]
  let opening := jumpTestFrame 19 Stack.empty
  let initial := testInitial 20
  let run (fault : Bool) :=
    fetchCertifiedOpcode (overrideCertifiedInstruction externalCodeOverrides (overrideProbe fault))
  let cache := [([0xff], meterFields opening.gasMeter)]
  let reached := cache ++ [([0, 0], meterFields opening.gasMeter)]
  let (success, successCache) := ((((run false) ctx opening).run initial).run).run cache
  let (failure, failureCache) := ((((run true) ctx opening).run initial).run).run cache
  match success, failure with
  | .ok (selected, after), .error (.u256Overflow .refundCounter) =>
    pushTestModel (eraseOpcode selected) == some (3, jumpTestFrameModel opening, [0x43]) &&
      jumpTestWorldModel after == jumpTestWorldModel initial && successCache == reached && failureCache == reached
  | _, _ => false

private def externalCodeOverrideCount : Nat :=
  let ctx := pushTestContext []
  let opening := jumpTestFrame 0 Stack.empty
  ((List.range 256).filter fun byte =>
    ((Ops.ofByte? (UInt8.ofNat byte)).bind fun op =>
      externalCodeOverrides (m := Probe) op ctx opening).isSome).length

#guard externalCodeOverrideCount == 126
#guard externalCodeFallback
#guard externalCodeTest 0x3b (100, 3000, 3, 3, 0) 2 89477152217924674838424037953991966239322087453347756267410168184682657981552 108072616621495115728666252674775380663051985687931193103493745074052254330606 []
  ⟨2, [], ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, [], ⟨0, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩ 1 [] []
#guard externalCodeTest 0x3b (100, 3000, 3, 3, 0) 0 78454022903823801550692115332922867243367624296255333180938246761869965103497 108072616621495115728666252674775380663051985687931193103493745074052254330606 [128, 141, 154, 167, 180, 193, 206, 219, 232, 245, 2, 15, 28, 41, 54, 67, 80, 93, 106, 119, 132, 145, 158, 171, 184, 197, 210, 223, 236, 249, 6, 19, 32, 45, 58, 71, 84, 97, 110, 123]
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 11], ⟨3099, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, [11], ⟨3099, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩ 2 [] []
#guard externalCodeTest 0x3b (100, 3000, 3, 3, 0) 0 78454022903823801550692115332922867243367624296255333180938246761869965103497 108072616621495115728666252674775380663051985687931193103493745074052254330606 [128, 141, 154, 167, 180, 193, 206, 219, 232, 245, 2, 15, 28, 41, 54, 67, 80, 93, 106, 119, 132, 145, 158, 171, 184, 197, 210, 223, 236, 249, 6, 19, 32, 45, 58, 71, 84, 97, 110, 123]
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 13], ⟨199, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, [13], ⟨199, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩ 2 [] []
#guard externalCodeTest 0x3b (100, 3000, 3, 3, 0) 0 78454022903823801550692115332922867243367624296255333180938246761869965103497 108072616621495115728666252674775380663051985687931193103493745074052254330606 [128, 141, 154, 167, 180, 193, 206, 219, 232, 245, 2, 15, 28, 41, 54, 67, 80, 93, 106, 119, 132, 145, 158, 171, 184, 197, 210, 223, 236, 249, 6, 19, 32, 45, 58, 71, 84, 97, 110, 123]
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 17], ⟨3100, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [40, 17], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873] [78454022903823801550692115332922867243367624296255333180938246761869965103497]
#guard externalCodeTest 0x3b (100, 3000, 3, 3, 0) 0 123669366891890069743157092924377344040037862364148951253465263693681807699 108072616621495115728666252674775380663051985687931193103493745074052254330606 [239, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 191]
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 19], ⟨200, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [23, 19], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873] [123669366891890069743157092924377344040037862364148951253465263693681807699]
#guard externalCodeTest 0x3b (100, 3000, 3, 3, 0) 1 89477152217924674838424037953991966239322087453347756267410168184682657981552 108072616621495115728666252674775380663051985687931193103493745074052254330606 []
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 23], ⟨200, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [0, 23], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873] []
#guard externalCodeTest 0x3b (100, 3000, 3, 3, 0) 2 89477152217924674838424037953991966239322087453347756267410168184682657981552 108072616621495115728666252674775380663051985687931193103493745074052254330606 []
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 29], ⟨3100, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, [29], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 3 [730750818665451459101842416358141509827966274873] []
#guard externalCodeTest 0x3b (100, 3000, 3, 3, 0) 3 78454022903823801550692115332922867243367624296255333180938246761869965103497 108072616621495115728666252674775380663051985687931193103493745074052254330606 [128, 141, 154, 167, 180, 193, 206, 219, 232, 245, 2, 15, 28, 41, 54, 67, 80, 93, 106, 119, 132, 145, 158, 171, 184, 197, 210, 223, 236, 249, 6, 19, 32, 45, 58, 71, 84, 97, 110, 123]
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 31], ⟨200, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨2, [31], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 4 [730750818665451459101842416358141509827966274873] [78454022903823801550692115332922867243367624296255333180938246761869965103497]
#guard externalCodeTest 0x3b (100, 3000, 3, 3, 0) 0 78454022903823801550692115332922867243367624296255333180938246761869965103497 108072616621495115728666252674775380663051985687931193103493745074052254330606 [128, 141, 154, 167, 180, 193, 206, 219, 232, 245, 2, 15, 28, 41, 54, 67, 80, 93, 106, 119, 132, 145, 158, 171, 184, 197, 210, 223, 236, 249, 6, 19, 32, 45, 58, 71, 84, 97, 110, 123]
  ⟨2, ([57896044618658097713354767938921374936259391147724041040112522374900539723065] ++ (List.range 1023).map (· + 1)), ⟨200, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, ([40] ++ (List.range 1023).map (· + 1)), ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873] [78454022903823801550692115332922867243367624296255333180938246761869965103497]
#guard externalCodeTest 0x3b (7, 11, 5, 6, 2) 0 123669366891890069743157092924377344040037862364148951253465263693681807699 108072616621495115728666252674775380663051985687931193103493745074052254330606 [239, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 191]
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 37], ⟨18, 31, 37, (-3), 7, 11⟩, [197], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [23, 37], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873] [123669366891890069743157092924377344040037862364148951253465263693681807699]
#guard externalCodeTest 0x3b (0, 0, 0, 0, 0) 0 78454022903823801550692115332922867243367624296255333180938246761869965103497 108072616621495115728666252674775380663051985687931193103493745074052254330606 [128, 141, 154, 167, 180, 193, 206, 219, 232, 245, 2, 15, 28, 41, 54, 67, 80, 93, 106, 119, 132, 145, 158, 171, 184, 197, 210, 223, 236, 249, 6, 19, 32, 45, 58, 71, 84, 97, 110, 123]
  ⟨2, [57896044618658097713354767938921374936259391147724041040112522374900539723065, 41], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151], [149], [], []⟩
  ⟨3, [40, 41], ⟨0, 31, 37, (-3), 7, 11⟩, [197, 730750818665451459101842416358141509827966274873], [(131, 115792089237316195423570985008687907853269984665640564039457584007913129639799)], [165, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 195], [(105, [107], [190, 0, 239])], [113], [169, 0, 189, 255], [151, 730750818665451459101842416358141509827966274873], [149], [], []⟩ 0 [730750818665451459101842416358141509827966274873] [78454022903823801550692115332922867243367624296255333180938246761869965103497]

end CertifiedExternalCode


section CertifiedSload

open STFSpec.Vm.Instructions (Ops Handler opImplementation sload)

private theorem sloadRoom_after_pop (stack tail : Stack) (word : U256)
    (popped : stack.pop = .ok (word, tail)) : tail.size < 1024 := by
  have bound := stack.size_le
  rw [Stack.size_eq_length_toList, (Stack.pop_eq_ok_iff stack tail word).mp popped,
    List.length_cons] at bound
  rw [Stack.size_eq_length_toList]
  omega

private def sloadPopFrameReference (f : Frame) : Except (Frame × ExceptionalHalt) (U256 × Frame) :=
  match f.stack.pop with
  | .error error => .error (f, error)
  | .ok (word, tail) => .ok (word, { f with stack := tail })

private theorem sloadPop_error_on_nonempty (f : Frame) (error : ExceptionalHalt)
    (nonempty : 0 < f.stack.size) (failed : f.stack.pop = .error error) : False := by
  have empty := ((Stack.pop_eq_error_iff f.stack error).mp failed).1
  simp [Stack.size_eq_length_toList, empty] at nonempty

private def sloadPopFrame (f : Frame) : Except (Frame × ExceptionalHalt) (U256 × Frame) :=
  if nonempty : 0 < f.stack.size then
    match popped : f.stack.pop with
    | .error error => False.elim (sloadPop_error_on_nonempty f error nonempty popped)
    | .ok (word, tail) => .ok (word, { f with stack := tail })
  else
    sloadPopFrameReference f

private theorem sloadPopFrame_eq (f : Frame) : sloadPopFrame f = sloadPopFrameReference f := by
  unfold sloadPopFrame
  split
  · rename_i nonempty
    unfold sloadPopFrameReference
    split
    · rename_i error failed
      exact False.elim (sloadPop_error_on_nonempty f error nonempty failed)
    · rename_i word tail popped
      rw [popped]
  · rfl

private theorem sloadPoppedFrame_room (f residual : Frame) (word : U256)
    (popped : sloadPopFrame f = .ok (word, residual)) : residual.stack.size < 1024 := by
  rw [sloadPopFrame_eq] at popped
  cases observed : f.stack.pop with
  | error error => simp [sloadPopFrameReference, observed] at popped
  | ok result =>
    rcases result with ⟨value, tail⟩
    have same : (value, { f with stack := tail }) = (word, residual) := by
      apply Except.ok.inj
      simpa only [sloadPopFrameReference, observed] using popped
    rw [← (Prod.mk.inj same).2]
    exact sloadRoom_after_pop f.stack tail value observed

private theorem sloadPush_error_with_room (tail : Stack) (word : U256) (room : tail.size < 1024)
    (error : ExceptionalHalt) (failed : tail.push word = .error error) : False :=
  (Nat.ne_of_lt room) ((Stack.push_eq_error_iff tail word error).mp failed).1

private def sloadPushLoaded (tail : Stack) (word : U256) (room : tail.size < 1024) : Stack :=
  match pushed : tail.push word with
  | .ok stack => stack
  | .error error => False.elim (sloadPush_error_with_room tail word room error pushed)

private theorem sloadPushLoaded_actual (tail : Stack) (word : U256) (room : tail.size < 1024) :
    tail.push word = .ok (sloadPushLoaded tail word room) := by
  unfold sloadPushLoaded
  split
  · rename_i stack pushed
    exact pushed
  · rename_i error failed
    exact False.elim (sloadPush_error_with_room tail word room error failed)

private def sloadPaidResult (ctx : FrameCtx) (f : Frame) (room : f.stack.size < 1024)
    (slots : SlotSet) (meter : GasMeter) (value : U256) : StepResult ctx :=
  match f with
  | ⟨pc, stack, memory, _, logs, deleted, returnData, addresses, _⟩ =>
    .continue ⟨pc + 1, sloadPushLoaded stack value room, memory, meter, logs, deleted,
      returnData, addresses, slots⟩

private theorem sloadPaidResult_eq (ctx : FrameCtx) (f : Frame) (room : f.stack.size < 1024)
    (slots : SlotSet) (meter : GasMeter) (value : U256) :
    sloadPaidResult ctx f room slots meter value =
      .continue { f with
        pc := f.pc + 1
        stack := sloadPushLoaded f.stack value room
        gasMeter := meter
        accessedStorageKeys := slots } := by
  cases f
  rfl

private def sloadWarmAndPrice (cfg : VmConfig) (warm : SlotSet) (slot : Address × Bytes32) :
    SlotSet × Nat :=
  if slot ∈ warm then (warm, cfg.costs.warmAccess)
  else (warm.insert slot, cfg.costs.coldStorageAccess)

private def sloadLoadAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame)
    (word : U256) (room : f.stack.size < 1024) : VmM m (StepResult ctx) :=
  let key := word.toBeBytes32
  let (slots, price) := sloadWarmAndPrice ctx.config f.accessedStorageKeys (ctx.currentTarget, key)
  match chargeGas f.gasMeter price with
  | .error error => pure (.halt { f with accessedStorageKeys := slots } error)
  | .ok meter => do
    let value ← liftState (getStorage ctx.currentTarget key)
    pure (sloadPaidResult ctx f room slots meter value)

/-- Pop the slot word, charge for its original warmth, then read current storage.
EELS `src/ethereum/forks/amsterdam/vm/instructions/storage.py:37–65` at the pin. -/
private def sloadPublicShape {m : Type → Type} [Monad m] : Handler m := fun ctx f ↦
  match popped : sloadPopFrame f with
  | .error (residual, error) => pure (.halt residual error)
  | .ok (word, residual) => sloadLoadAfterPop ctx residual word (sloadPoppedFrame_room f residual word popped)

private theorem sloadPublicShapeExact {m : Type → Type} [Monad m] :
    (sload : Handler m) = sloadPublicShape := rfl


private theorem sloadReachedPopMeter (opening : Frame) :
    match sloadPopFrame opening with
    | .error (residual, _) | .ok (_, residual) => residual.gasMeter = opening.gasMeter := by
  rw [sloadPopFrame_eq]
  cases observed : opening.stack.pop with
  | error fault => simp only [sloadPopFrameReference, observed]
  | ok pair =>
    rcases pair with ⟨word, stack⟩
    simp only [sloadPopFrameReference, observed]

private theorem sloadPaidMeter (before paid : GasMeter) (price : Nat)
    (charged : chargeGas before price = .ok paid) :
    paid.stateGasBaseline = before.stateGasBaseline ∧
      paid.stateGasCommittedSpill = before.stateGasCommittedSpill := by
  unfold chargeGas at charged
  split at charged
  · contradiction
  · cases charged
    exact ⟨rfl, rfl⟩

@[inline] private def sloadCertifiedAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (opening residual : Frame) (same : residual.gasMeter = opening.gasMeter)
    (word : U256) (room : residual.stack.size < 1024) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  let key := word.toBeBytes32
  let (slots, price) := sloadWarmAndPrice ctx.config residual.accessedStorageKeys (ctx.currentTarget, key)
  match charged : chargeGas residual.gasMeter price with
  | .error error => pure ⟨.halt { residual with accessedStorageKeys := slots } error,
      ⟨congrArg GasMeter.stateGasBaseline same, congrArg GasMeter.stateGasCommittedSpill same⟩⟩
  | .ok meter => do
    let value ← liftState (getStorage ctx.currentTarget key)
    let kept := sloadPaidMeter residual.gasMeter meter price charged
    let reached := sloadPaidResult ctx residual room slots meter value
    have coords : OpcodeCoordinates opening reached := by
      change OpcodeCoordinates opening (sloadPaidResult ctx residual room slots meter value)
      rw [sloadPaidResult_eq]
      exact ⟨kept.1.trans (congrArg GasMeter.stateGasBaseline same),
        kept.2.trans (congrArg GasMeter.stateGasCommittedSpill same)⟩
    pure ⟨reached, coords⟩

private theorem sloadCertifiedAfterPop_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening residual : Frame) (same : residual.gasMeter = opening.gasMeter)
    (word : U256) (room : residual.stack.size < 1024) :
    Subtype.val <$> sloadCertifiedAfterPop (m := m) ctx opening residual same word room =
      sloadLoadAfterPop ctx residual word room := by
  unfold sloadCertifiedAfterPop sloadLoadAfterPop
  generalize selected : sloadWarmAndPrice ctx.config residual.accessedStorageKeys
    (ctx.currentTarget, word.toBeBytes32) = rates
  rcases rates with ⟨slots, tariff⟩
  dsimp only
  split
  · rename_i fault charged
    conv => rhs; rw [charged]
    simp only [map_pure]
  · rename_i meter charged
    conv => rhs; rw [charged]
    simp only [map_bind, map_pure]

private def sloadCertifiedLoadBody {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match popped : sloadPopFrame opening with
  | .error (residual, fault) =>
    have same : residual.gasMeter = opening.gasMeter := by
      simpa only [popped] using sloadReachedPopMeter opening
    pure ⟨.halt residual fault,
      ⟨congrArg GasMeter.stateGasBaseline same, congrArg GasMeter.stateGasCommittedSpill same⟩⟩
  | .ok (word, residual) =>
    have same : residual.gasMeter = opening.gasMeter := by
      simpa only [popped] using sloadReachedPopMeter opening
    sloadCertifiedAfterPop ctx opening residual same word (sloadPoppedFrame_room opening residual word popped)

/-- The selected action can transfer ownership at fetch time, then execute with the supplied world. -/
private def sloadCertifiedLoad {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  fun world ↦ (sloadCertifiedLoadBody ctx opening).run world

private theorem sloadCertifiedLoadErases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> sloadCertifiedLoad (m := m) ctx opening = sload ctx opening := by
  change Subtype.val <$> sloadCertifiedLoadBody (m := m) ctx opening = sload ctx opening
  rw [sloadPublicShapeExact]
  unfold sloadCertifiedLoadBody sloadPublicShape
  split
  · simp only [map_pure]
  · exact sloadCertifiedAfterPop_erases _ _ _ _ _ _

private theorem sloadCertifiedLoadRun {σ : Type} (ctx : FrameCtx) (opening : Frame)
    (original : VmWorld (StateM σ)) (cache : σ) :
    (((sload ctx opening).run original).run).run cache =
      let (reply, reachedCache) := ((((sloadCertifiedLoad ctx opening).run original).run).run cache)
      (reply.map fun (result, reachedWorld) => (result.val, reachedWorld), reachedCache) := by
  have erased := (congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run original).run).run cache)) (sloadCertifiedLoadErases (m := StateM σ) ctx opening)).symm
  simp only [StateT.run_map, ExceptT.run_map] at erased
  cases observed : ((((sloadCertifiedLoad ctx opening).run original).run).run cache) with
  | mk reply outside =>
    rw [observed] at erased
    exact erased


private def sloadOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .sload, ctx, opening => some (sloadCertifiedLoad ctx opening)
  | other, ctx, opening => externalCodeOverrides other ctx opening

private theorem sloadOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (sloadOverrides (m := m) op ctx opening).isSome =
      ((externalCodeOverrides (m := m) op ctx opening).isSome || op.toByte == 0x54) := by
  cases op <;> rfl

private theorem sloadOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : sloadOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact externalCodeOverrides_erases _ _ _ _ found
  simp only [sloadOverrides, Option.some.injEq] at found
  subst action
  exact sloadCertifiedLoadErases ctx opening

private theorem sloadFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, sloadOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction sloadOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases sloadOverrides fallback sloadOverrides_erases otherwise)
    ctx opening

private theorem sloadFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening, sloadOverrides (m := StateM σ) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((fetchCertifiedOpcode
        (overrideCertifiedInstruction sloadOverrides fallback) ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have same := (congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (sloadFetchErases fallback otherwise ctx opening)).symm
  simp only [StateT.run_map, ExceptT.run_map] at same
  cases reached : ((((fetchCertifiedOpcode
      (overrideCertifiedInstruction sloadOverrides fallback) ctx opening).run world).run).run cache) with
  | mk reply outside =>
    rw [reached] at same
    exact same

private def storageWordOverrideCount : Nat :=
  let ctx := pushTestContext []
  let opening := jumpTestFrame 0 Stack.empty
  ((List.range 256).filter fun byte =>
    ((Ops.ofByte? (UInt8.ofNat byte)).bind fun op =>
      sloadOverrides (m := Probe) op ctx opening).isSome).length

#guard storageWordOverrideCount == 127

end CertifiedSload


section CertifiedCheckedWords

open STFSpec.Vm.Instructions (Ops Handler opImplementation gasprice baseFee number gasLimit blobBaseFee pc gasLeft)

private inductive CheckedWordOp where
  | gasPrice | baseFee | blockNumber | blockGasLimit | blobBaseFee | pc | gasLeft

private def checkedWordOp : Ops → Option CheckedWordOp
  | .gasprice => some .gasPrice
  | .basefee => some .baseFee
  | .number => some .blockNumber
  | .gaslimit => some .blockGasLimit
  | .blobbasefee => some .blobBaseFee
  | .pc => some .pc
  | .gas => some .gasLeft
  | _ => none

private def checkedWordPrice (ctx : FrameCtx) : CheckedWordOp → Nat
  | .gasPrice => ctx.config.costs.opcodeGasPrice
  | .baseFee => ctx.config.costs.opcodeBaseFee
  | .blockNumber => ctx.config.costs.opcodeNumber
  | .blockGasLimit => ctx.config.costs.opcodeGasLimit
  | .blobBaseFee => ctx.config.costs.opcodeBlobBaseFee
  | .pc => ctx.config.costs.opcodePc
  | .gasLeft => ctx.config.costs.opcodeGas

private def checkedWordHandler {m : Type → Type} [Monad m] : CheckedWordOp → Handler m
  | .gasPrice => gasprice
  | .baseFee => baseFee
  | .blockNumber => number
  | .blockGasLimit => gasLimit
  | .blobBaseFee => blobBaseFee
  | .pc => pc
  | .gasLeft => gasLeft

private def checkedWordQuote (ctx : FrameCtx) (entryPc : Nat) (paid : GasMeter) :
    CheckedWordOp → Except VmFault (OverflowSite × Nat)
  | .gasPrice => .ok (.gasPrice, ctx.txEnv.effectiveGasPrice)
  | .baseFee => .ok (.baseFee, ctx.blockEnv.baseFeePerGas)
  | .blockNumber => .ok (.blockNumber, ctx.blockEnv.number)
  | .blockGasLimit => .ok (.blockGasLimit, ctx.blockEnv.blockGasLimit)
  | .blobBaseFee =>
    if positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction then
      .ok (.blobBaseFee, taylorExponential ctx.config.costs.blobMinGasPrice
        ctx.blockEnv.excessBlobGas.toNat ctx.config.costs.blobBaseFeeUpdateFraction positive)
    else .error .blobBaseFeeDenominatorZero
  | .pc => .ok (.pc, entryPc)
  | .gasLeft => .ok (.gasLeft, paid.gasLeft)

private def checkedWordPush (ctx : FrameCtx) (paid : Frame) (word : U256) : StepResult ctx :=
  if full : paid.stack.size = 1024 then
    .halt paid .stackOverflow
  else
    match pushed : paid.stack.push word with
    | .error fault => False.elim (full ((Stack.push_eq_error_iff paid.stack word fault).mp pushed).1)
    | .ok stack => .continue { paid with stack, pc := paid.pc + 1 }

private theorem checkedWordPush_coordinates (ctx : FrameCtx) (opening paid : Frame) (word : U256)
    (baseline : paid.gasMeter.stateGasBaseline = opening.gasMeter.stateGasBaseline)
    (committed : paid.gasMeter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill) :
    OpcodeCoordinates opening (checkedWordPush ctx paid word) := by
  unfold checkedWordPush
  split
  · exact ⟨baseline, committed⟩
  · rename_i full
    split
    · rename_i fault pushed
      exact False.elim (full ((Stack.push_eq_error_iff _ _ fault).mp pushed).1)
    · exact ⟨baseline, committed⟩

private def checkedWordFault {m : Type → Type} [Monad m] {α : Type} (fault : VmFault) : VmM m α :=
  fun _ ↦ ExceptT.mk (pure (.error fault))

private def checkedWordRawAfterPayment {m : Type → Type} [Monad m] (selected : CheckedWordOp)
    (ctx : FrameCtx) (opening : Frame) (meter : GasMeter) : VmM m (StepResult ctx) :=
  match checkedWordQuote ctx opening.pc meter selected with
  | .error fault => checkedWordFault fault
  | .ok (site, value) =>
    match U256.ofNat? value with
    | none => checkedWordFault (.u256Overflow site)
    | some word => pure (checkedWordPush ctx { opening with gasMeter := meter } word)

private def checkedWordRaw {m : Type → Type} [Monad m] (selected : CheckedWordOp)
    (ctx : FrameCtx) (opening : Frame) : VmM m (StepResult ctx) :=
  match chargeGas opening.gasMeter (checkedWordPrice ctx selected) with
  | .error fault => pure (.halt opening fault)
  | .ok meter => checkedWordRawAfterPayment selected ctx opening meter

private theorem checkedWordRaw_eq {m : Type → Type} [Monad m]
    (selected : CheckedWordOp) (ctx : FrameCtx) (opening : Frame) :
    checkedWordRaw (m := m) selected ctx opening = checkedWordHandler selected ctx opening := by
  cases selected <;> try rfl
  unfold checkedWordRaw
  change (match chargeGas opening.gasMeter ctx.config.costs.opcodeBlobBaseFee with
    | .error fault => pure (.halt opening fault)
    | .ok meter => checkedWordRawAfterPayment .blobBaseFee ctx opening meter) = blobBaseFee ctx opening
  unfold blobBaseFee
  cases charged : chargeGas opening.gasMeter ctx.config.costs.opcodeBlobBaseFee with
  | error fault => rfl
  | ok meter =>
    unfold checkedWordRawAfterPayment checkedWordQuote
    by_cases positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction
    · simp only [dite_eq_left positive] <;> rfl
    · simp only [dite_eq_right positive] <;> rfl

private def checkedWordCertifiedBody {m : Type → Type} [Monad m] (selected : CheckedWordOp)
    (ctx : FrameCtx) (opening : Frame) : VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  match charged : chargeGas opening.gasMeter (checkedWordPrice ctx selected) with
  | .error fault => pure ⟨.halt opening fault, ⟨rfl, rfl⟩⟩
  | .ok meter =>
    match checkedWordQuote ctx opening.pc meter selected with
    | .error fault => checkedWordFault fault
    | .ok (site, value) =>
      match U256.ofNat? value with
      | none => checkedWordFault (.u256Overflow site)
      | some word =>
        let paid := { opening with gasMeter := meter }
        have same := (certifiedPushCharge _ _ _ charged).2
        have baseline : meter.stateGasBaseline = opening.gasMeter.stateGasBaseline := by rw [same]
        have committed : meter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill := by rw [same]
        pure ⟨checkedWordPush ctx paid word, checkedWordPush_coordinates ctx opening paid word baseline committed⟩

private def certifyCheckedWord {m : Type → Type} [Monad m] (selected : CheckedWordOp)
    (ctx : FrameCtx) (opening : Frame) : VmM m {result : StepResult ctx // OpcodeCoordinates opening result} :=
  fun world ↦ (checkedWordCertifiedBody selected ctx opening).run world

private theorem checkedWordFault_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (map : α → β) (fault : VmFault) :
    map <$> (checkedWordFault (m := m) (α := α) fault) = checkedWordFault (α := β) fault := by
  funext world
  change ((map <$> checkedWordFault (m := m) (α := α) fault).run world).run =
    ((checkedWordFault (m := m) (α := β) fault).run world).run
  rw [StateT.run_map, ExceptT.run_map]
  change (_ <$> (pure (Except.error fault) : m (Except VmFault (α × VmWorld m)))) =
    (pure (Except.error fault) : m (Except VmFault (β × VmWorld m)))
  simp only [map_pure] <;> rfl

private theorem certifyCheckedWord_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (selected : CheckedWordOp) (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyCheckedWord (m := m) selected ctx opening = checkedWordHandler selected ctx opening := by
  change Subtype.val <$> checkedWordCertifiedBody (m := m) selected ctx opening = _
  rw [← checkedWordRaw_eq]
  unfold checkedWordCertifiedBody checkedWordRaw
  split
  · rename_i fault charged
    simp only [charged, map_pure]
  · rename_i meter charged
    simp only [charged, checkedWordRawAfterPayment]
    cases quoted : checkedWordQuote ctx opening.pc meter selected with
    | error fault =>
      exact (checkedWordFault_map (m := m)
        (fun packed : {result : StepResult ctx // OpcodeCoordinates opening result} => packed.val) fault)
    | ok price =>
      rcases price with ⟨site, value⟩
      cases converted : U256.ofNat? value with
      | none =>
        simpa only [converted] using (checkedWordFault_map (m := m)
          (fun packed : {result : StepResult ctx // OpcodeCoordinates opening result} => packed.val) (.u256Overflow site))
      | some word => simp only [converted, map_pure]

private theorem checkedWordOp_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (selected : CheckedWordOp) (ctx : FrameCtx) (opening : Frame)
    (found : checkedWordOp op = some selected) :
    opImplementation (m := m) op ctx opening = checkedWordHandler selected ctx opening := by
  cases op <;> simp only [checkedWordOp] at found <;> cases found <;> rfl

private def checkedWordOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match checkedWordOp op with
    | some selected => some (certifyCheckedWord selected ctx opening)
    | none => sloadOverrides op ctx opening

private theorem checkedWordOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    (checkedWordOverrides (m := m) op ctx opening).isSome =
      ((sloadOverrides (m := m) op ctx opening).isSome ||
        [0x3a, 0x43, 0x45, 0x48, 0x4a, 0x58, 0x5a].contains op.toByte) := by
  cases op <;> rfl

private theorem checkedWordOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : checkedWordOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases selected : checkedWordOp op with
  | none =>
    exact sloadOverrides_erases op ctx opening action
      (by simpa only [checkedWordOverrides, selected] using found)
  | some chosen =>
    simp only [checkedWordOverrides, selected, Option.some.injEq] at found
    rw [← found, certifyCheckedWord_erases, checkedWordOp_action op chosen ctx opening selected]

private theorem checkedWordFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, checkedWordOverrides (m := m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> (fetchCertifiedOpcode
      (overrideCertifiedInstruction checkedWordOverrides fallback) ctx opening) = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases checkedWordOverrides fallback checkedWordOverrides_erases otherwise)
    ctx opening

end CertifiedCheckedWords


section CertifiedMcopy

open STFSpec.Vm.Instructions (Ops opImplementation mcopy)

private def mcopyPopReference (f : Frame) : Except (Frame × ExceptionalHalt) (U256 × Frame) :=
  match f.stack.pop with
  | .error error => .error (f, error)
  | .ok (word, stack) => .ok (word, { f with stack })

private theorem mcopy_pop_nonempty (f : Frame) (error : ExceptionalHalt)
    (nonempty : 0 < f.stack.size) (failed : f.stack.pop = .error error) : False := by
  have empty := ((Stack.pop_eq_error_iff f.stack error).mp failed).1
  simp [Stack.size_eq_length_toList, empty] at nonempty

private def mcopyPop (f : Frame) : Except (Frame × ExceptionalHalt) (U256 × Frame) :=
  if nonempty : 0 < f.stack.size then
    match popped : f.stack.pop with
    | .error error => False.elim (mcopy_pop_nonempty f error nonempty popped)
    | .ok (word, stack) => .ok (word, { f with stack })
  else
    mcopyPopReference f

private theorem mcopyPop_eq_reference (f : Frame) : mcopyPop f = mcopyPopReference f := by
  unfold mcopyPop
  split
  · rename_i nonempty
    unfold mcopyPopReference
    split
    · rename_i error failed
      exact False.elim (mcopy_pop_nonempty f error nonempty failed)
    · rename_i word stack popped
      rw [popped]
  · rfl

private def mcopyCharge (cfg : VmConfig) (base : Nat) (length : U256) (quote : ExtendMemory) : Nat :=
  base + cfg.costs.opcodeCopyPerWord * (ceil32 length.toNat / 32) + quote.cost

private theorem mcopy_expanded_size (memory : Memory) (extent : Nat) (aligned : extent % 32 = 0) :
    (memory.expand extent aligned).size = memory.size + extent := by
  rw [← Memory.length_toBytes, Memory.toBytes_expand, List.length_append,
    Memory.length_toBytes, List.length_replicate]

private def mcopyAdvance (ctx : FrameCtx) (f : Frame) (meter : GasMeter)
    (update : (memory : Memory) → memory = f.memory → Memory) : StepResult ctx :=
  match f with
  | ⟨pc, stack, memory, _, logs, deleted, ret, addresses, slots⟩ =>
    .continue ⟨pc + 1, stack, update memory rfl, meter, logs, deleted, ret, addresses, slots⟩

private theorem mcopyAdvance_eq (ctx : FrameCtx) (f : Frame) (meter : GasMeter)
    (update : (memory : Memory) → memory = f.memory → Memory) :
    mcopyAdvance ctx f meter update =
      .continue { f with pc := f.pc + 1, memory := update f.memory rfl, gasMeter := meter } := by
  cases f
  rfl

@[inline] private def mcopyResult (ctx : FrameCtx) (f : Frame)
    (afterPops : Frame → U256 → U256 → U256 → StepResult ctx) : StepResult ctx :=
  match mcopyPop f with
  | .error (residual, error) => .halt residual error
  | .ok (destination, rest) =>
    match mcopyPop rest with
    | .error (residual, error) => .halt residual error
    | .ok (offset, rest) =>
      match mcopyPop rest with
      | .error (residual, error) => .halt residual error
      | .ok (length, residual) => afterPops residual destination offset length

private abbrev mcopyQuote (cfg : VmConfig) (memory : Memory)
    (destination source length : U256) : ExtendMemory :=
  calculateGasExtendMemory cfg memory [(source, length), (destination, length)]

private theorem mcopy_read_size (memory : Memory) (offset length : Nat)
    (covered : length = 0 ∨ offset + length ≤ memory.size) :
    (memory.readBytes offset length covered).size = length := by
  rw [← Bytes.length_toList, Memory.readBytes_toList, List.length_take,
    List.length_drop, Memory.length_toBytes]
  rcases covered with empty | within
  · rw [empty, Nat.zero_min]
  · exact Nat.min_eq_left (by omega)

private def mcopySnapshotCopyWindow (destination source length : U256)
    (memory : Memory) (extent : Nat) (aligned : extent % 32 = 0)
    (sourceCovered : length.toNat = 0 ∨ source.toNat + length.toNat ≤ memory.size + extent)
    (destinationCovered : length.toNat = 0 ∨ destination.toNat + length.toNat ≤ memory.size + extent) :
    Memory :=
  let expanded := memory.expand extent aligned
  have sourceFits : length.toNat = 0 ∨ source.toNat + length.toNat ≤ expanded.size := by
    rw [mcopy_expanded_size]
    exact sourceCovered
  let value := expanded.readBytes source.toNat length.toNat sourceFits
  have valueSize : value.size = length.toNat := mcopy_read_size _ _ _ sourceFits
  expanded.write destination.toNat value (by
    rw [valueSize, mcopy_expanded_size]
    exact destinationCovered)

private def mcopyReferenceAfterPops (ctx : FrameCtx) (f : Frame)
    (destination source length : U256) : StepResult ctx :=
  let windows := [(source, length), (destination, length)]
  let quote := mcopyQuote ctx.config f.memory destination source length
  let price := mcopyCharge ctx.config ctx.config.costs.opcodeMcopyBase length quote
  match chargeGas f.gasMeter price with
  | .error error => .halt f error
  | .ok meter =>
    have src := calculateGasExtendMemory_covers ctx.config f.memory windows
      source length (by simp [windows])
    have dst := calculateGasExtendMemory_covers ctx.config f.memory windows
      destination length (by simp [windows])
    mcopyAdvance ctx f meter fun memory same ↦
      mcopySnapshotCopyWindow destination source length memory quote.expandBy
        (calculateGasExtendMemory_aligned ctx.config f.memory windows)
        (same.symm ▸ src) (same.symm ▸ dst)

private def mcopyReferenceResult (ctx : FrameCtx) (f : Frame) : StepResult ctx :=
  mcopyResult ctx f (mcopyReferenceAfterPops ctx)

private def mcopyProofWorld : VmWorld Id :=
  let pre : PreState Id := ⟨fun _ ↦ .ok none, fun _ _ ↦ .ok U256.zero,
    fun _ ↦ .ok ByteArray.empty, fun _ ↦ .ok HashConsts.literals.emptyTrieRoot⟩
  ⟨TxState.new (BlockState.new pre HashConsts.literals)⟩

private def McopyLocalCoordinates {ctx : FrameCtx} (opening : Frame) : StepResult ctx → Prop
  | .continue reached | .halt reached _ =>
    reached.gasMeter.stateGasBaseline = opening.gasMeter.stateGasBaseline ∧
      reached.gasMeter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill
  | _ => False

private theorem mcopyInheritsMeter {ctx : FrameCtx} (before next : Frame) (result : StepResult ctx)
    (same : next.gasMeter = before.gasMeter) (kept : McopyLocalCoordinates next result) :
    McopyLocalCoordinates before result := by
  cases result <;> simp only [McopyLocalCoordinates, same] at * <;> exact kept

private theorem mcopyPopMeter (frame : Frame) :
    match mcopyPop frame with
    | .error (residual, _) | .ok (_, residual) => residual.gasMeter = frame.gasMeter := by
  rw [mcopyPop_eq_reference]
  cases observed : frame.stack.pop with
  | error fault => simp only [mcopyPopReference, observed]
  | ok pair =>
    rcases pair with ⟨word, stack⟩
    simp only [mcopyPopReference, observed]

private theorem mcopyPaidKeeps (ctx : FrameCtx) (frame : Frame) (destination source length : U256) :
    McopyLocalCoordinates frame (mcopyReferenceAfterPops ctx frame destination source length) := by
  unfold mcopyReferenceAfterPops
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · rename_i meter paid
    rw [mcopyAdvance_eq]
    change meter.stateGasBaseline = frame.gasMeter.stateGasBaseline ∧
      meter.stateGasCommittedSpill = frame.gasMeter.stateGasCommittedSpill
    unfold chargeGas at paid
    split at paid
    · contradiction
    · cases paid
      exact ⟨rfl, rfl⟩

private theorem mcopyResultKeeps (ctx : FrameCtx) (opening : Frame)
    (afterPops : Frame → U256 → U256 → U256 → StepResult ctx)
    (kept : ∀ residual destination source length,
      McopyLocalCoordinates residual (afterPops residual destination source length)) :
    McopyLocalCoordinates opening (mcopyResult ctx opening afterPops) := by
  unfold mcopyResult
  cases first : mcopyPop opening with
  | error pair =>
    rcases pair with ⟨residual, fault⟩
    have same := mcopyPopMeter opening
    rw [first] at same
    exact mcopyInheritsMeter _ _ _ same ⟨rfl, rfl⟩
  | ok pair =>
    rcases pair with ⟨destination, rest⟩
    dsimp only
    have entry := mcopyPopMeter opening
    rw [first] at entry
    cases second : mcopyPop rest with
    | error pair =>
      rcases pair with ⟨residual, fault⟩
      have same := mcopyPopMeter rest
      rw [second] at same
      exact mcopyInheritsMeter _ _ _ (same.trans entry) ⟨rfl, rfl⟩
    | ok pair =>
      rcases pair with ⟨source, next⟩
      dsimp only
      have after := mcopyPopMeter rest
      rw [second] at after
      cases third : mcopyPop next with
      | error pair =>
        rcases pair with ⟨residual, fault⟩
        have same := mcopyPopMeter next
        rw [third] at same
        exact mcopyInheritsMeter _ _ _ (same.trans (after.trans entry)) ⟨rfl, rfl⟩
      | ok pair =>
        rcases pair with ⟨length, residual⟩
        have same := mcopyPopMeter next
        rw [third] at same
        exact mcopyInheritsMeter _ _ _ (same.trans (after.trans entry)) (kept _ _ _ _)

private theorem mcopyReference_eq {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    mcopy (m := m) ctx opening = pure (mcopyReferenceResult ctx opening) := rfl

private theorem mcopyReachedCoordinates (ctx : FrameCtx) (opening : Frame) (result : StepResult ctx) (reached : VmWorld Id)
    (observed : ((mcopy ctx opening).run mcopyProofWorld).run = .ok (result, reached)) :
    McopyLocalCoordinates opening result := by
  rw [mcopyReference_eq] at observed
  cases observed
  exact mcopyResultKeeps ctx opening _ (mcopyPaidKeeps ctx)

private theorem mcopyFaultImpossible (ctx : FrameCtx) (opening : Frame) (fault : VmFault)
    (failed : ((mcopy ctx opening).run mcopyProofWorld).run = .error fault) : False := by
  rw [mcopyReference_eq] at failed
  cases failed

private def certifiedMcopyResult (ctx : FrameCtx) (opening : Frame) :
    {result : StepResult ctx // McopyLocalCoordinates opening result} :=
  match ran : ((mcopy ctx opening).run mcopyProofWorld).run with
  | .ok (raw, reached) => ⟨raw, mcopyReachedCoordinates ctx opening raw reached ran⟩
  | .error fault => False.elim (mcopyFaultImpossible ctx opening fault ran)

private def certifyMcopy {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // McopyLocalCoordinates opening result} :=
  fun world ↦ pure (certifiedMcopyResult ctx opening, world)

private theorem certifyMcopy_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyMcopy (m := m) ctx opening = mcopy ctx opening := by
  have run : ((mcopy ctx opening).run mcopyProofWorld).run = .ok (mcopyReferenceResult ctx opening, mcopyProofWorld) := by
    rw [mcopyReference_eq]
    rfl
  have projected : (certifiedMcopyResult ctx opening).val = mcopyReferenceResult ctx opening := by
    unfold certifiedMcopyResult
    split
    · rename_i actual reached observed
      exact (Prod.mk.inj (Except.ok.inj (observed.symm.trans run))).1
    · rename_i fault observed
      rw [run] at observed
      cases observed
  change (Subtype.val <$> (pure (certifiedMcopyResult ctx opening) : VmM m _)) = _
  rw [map_pure, projected, mcopyReference_eq]


private def mcopyAttach {ctx : FrameCtx} {opening : Frame} (packed : {raw : StepResult ctx // McopyLocalCoordinates opening raw}) :
    {raw : StepResult ctx // OpcodeCoordinates opening raw} :=
  ⟨packed.val, by
    rcases packed with ⟨raw, kept⟩
    cases raw <;> first | exact SettlementCoordinates.mk kept.1 kept.2 | exact False.elim kept⟩

private def mcopyOverrides {m : Type → Type} [Monad m] : PartialCertifiedInstruction m
  | .mcopy, ctx, opening => some (mcopyAttach <$> certifyMcopy ctx opening)
  | op, ctx, opening => checkedWordOverrides op ctx opening

private theorem mcopyOverrideDomain {m : Type → Type} [Monad m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    ((mcopyOverrides : PartialCertifiedInstruction m) op ctx opening).isSome =
      (((checkedWordOverrides : PartialCertifiedInstruction m) op ctx opening).isSome ||
        op.toByte == 0x5e) := by
  cases op <;> rfl

private theorem mcopyOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : mcopyOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact checkedWordOverrides_erases _ _ _ _ found
  simp only [mcopyOverrides, Option.some.injEq] at found
  subst action
  change (Subtype.val <$> (mcopyAttach <$> certifyMcopy ctx opening)) = mcopy ctx opening
  rw [Functor.map_map]
  exact certifyMcopy_erases ctx opening

private abbrev mcopyFetch {m : Type → Type} [Monad m] (fallback : CertifiedInstruction m) :=
  fetchCertifiedOpcode (overrideCertifiedInstruction mcopyOverrides fallback)

private theorem mcopyFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, (mcopyOverrides : PartialCertifiedInstruction m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> mcopyFetch fallback ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases _ _ mcopyOverrides_erases otherwise) ctx opening

private theorem mcopyFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening,
      (mcopyOverrides : PartialCertifiedInstruction (StateM σ)) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((mcopyFetch fallback ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have same := (congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (mcopyFetchErases fallback otherwise ctx opening)).symm
  simp only [StateT.run_map, ExceptT.run_map] at same
  cases reached : ((((mcopyFetch fallback ctx opening).run world).run).run cache) with
  | mk reply outside =>
    rw [reached] at same
    exact same

private def selectedMcopyBytes (select : PartialCertifiedInstruction Probe) : List Nat :=
  let ctx := pushTestContext []
  let opening := jumpTestFrame 0 Stack.empty
  (List.range 256).filter fun byte =>
    ((Ops.ofByte? (UInt8.ofNat byte)).bind fun op => select op ctx opening).isSome

#guard (selectedMcopyBytes checkedWordOverrides).length == 134
#guard (selectedMcopyBytes mcopyOverrides).length == 135
#guard (selectedMcopyBytes mcopyOverrides).filter (fun n ↦ n != 0x5e) ==
  selectedMcopyBytes checkedWordOverrides

end CertifiedMcopy


section CertifiedKeccak

open STFSpec.Vm.Instructions (Handler Ops keccak opImplementation)

private def keccakPopWordReference (stack : Stack) : Except Stack (U256 × Stack) :=
  match stack.pop with
  | .error _ => .error stack
  | .ok result => .ok result

private theorem keccakPopWord_nonempty (stack : Stack) (nonempty : stack.size ≠ 0)
    (error : ExceptionalHalt) (failed : stack.pop = .error error) : False := by
  have empty := ((Stack.pop_eq_error_iff stack error).mp failed).1
  apply nonempty
  simp [Stack.size_eq_length_toList, empty]

private def keccakPopWord (stack : Stack) : Except Stack (U256 × Stack) :=
  if empty : stack.size = 0 then .error stack
  else
    match popped : stack.pop with
    | .error error => False.elim (keccakPopWord_nonempty stack empty error popped)
    | .ok result => .ok result

private theorem keccakPopWord_eq_reference (stack : Stack) :
    keccakPopWord stack = keccakPopWordReference stack := by
  unfold keccakPopWord keccakPopWordReference
  split
  · rename_i empty
    rw [Stack.size_eq_length_toList] at empty
    rw [(Stack.pop_eq_error_iff stack .stackUnderflow).mpr
      ⟨List.length_eq_zero_iff.mp empty, rfl⟩]
  · rename_i nonempty
    split
    · rename_i error failed
      exact False.elim (keccakPopWord_nonempty stack nonempty error failed)
    · rename_i result popped
      rw [popped]

private def keccakPopOperands (stack : Stack) : Except Stack (U256 × U256 × Stack) :=
  match keccakPopWord stack with
  | .error residual => .error residual
  | .ok (offset, tail) =>
    match keccakPopWord tail with
    | .error residual => .error residual
    | .ok (size, residual) => .ok (offset, size, residual)

private theorem keccakPushRoom (stack residual : Stack) (offset size : U256)
    (parsed : keccakPopOperands stack = .ok (offset, size, residual)) :
    residual.size < 1024 := by
  unfold keccakPopOperands at parsed
  rw [keccakPopWord_eq_reference] at parsed
  cases first : stack.pop with
  | error _ => simp [keccakPopWordReference, first] at parsed
  | ok one =>
    obtain ⟨start, tail⟩ := one
    simp only [keccakPopWordReference, first, keccakPopWord_eq_reference] at parsed
    cases second : tail.pop with
    | error _ => simp [second] at parsed
    | ok two =>
      obtain ⟨count, rest⟩ := two
      simp only [second, Except.ok.injEq, Prod.mk.injEq] at parsed
      obtain ⟨_, _, rfl⟩ := parsed
      have length := congrArg List.length ((Stack.pop_eq_ok_iff tail rest count).mp second)
      rw [List.length_cons, ← Stack.size_eq_length_toList, ← Stack.size_eq_length_toList] at length
      have bound := tail.size_le
      omega

private def keccakPushDigest (stack : Stack) (word : U256) (room : stack.size < 1024) : Stack :=
  match pushed : stack.push word with
  | .error _ => False.elim ((Nat.ne_of_lt room) ((Stack.push_eq_error_iff _ _ _).mp pushed).1)
  | .ok next => next

private def keccakPrice (cfg : VmConfig) (size : U256) (memoryCost : Nat) : Nat :=
  cfg.costs.opcodeKeccak256Base + cfg.costs.opcodeKeccak256PerWord * (ceil32 size.toNat / 32) +
    memoryCost

private theorem keccakExpandedWindow (cfg : VmConfig) (memory : Memory) (offset size : U256) :
    let quote := calculateGasExtendMemory cfg memory [(offset, size)]
    let expanded := memory.expand quote.expandBy
      (calculateGasExtendMemory_aligned cfg memory [(offset, size)])
    size.toNat = 0 ∨ offset.toNat + size.toNat ≤ expanded.size := by
  dsimp only
  let quote := calculateGasExtendMemory cfg memory [(offset, size)]
  have sizeAfter : (memory.expand quote.expandBy
      (calculateGasExtendMemory_aligned cfg memory [(offset, size)])).size =
      memory.size + quote.expandBy := by
    rw [← Memory.length_toBytes, Memory.toBytes_expand, List.length_append,
      List.length_replicate, Memory.length_toBytes]
  rw [sizeAfter]
  exact calculateGasExtendMemory_covers cfg memory [(offset, size)] offset size (by simp)

private def keccakPaid {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (entry : Frame) (offset size : U256)
    (room : entry.stack.size < 1024) (paid : GasMeter) (extent : Nat) (aligned : extent % 32 = 0)
    (covered : size.toNat = 0 ∨ offset.toNat + size.toNat ≤ (entry.memory.expand extent aligned).size) :
    VmM m (StepResult ctx) :=
  match entry with
  | ⟨pc, residual, initial, _, logs, deleted, ret, addresses, slots⟩ =>
    let memory := initial.expand extent aligned
    let data := memory.readBytes offset.toNat size.toNat covered
    fun world ↦ ExceptT.mk do
      let answer ← KeccakQuery.keccak (m := m) data.toByteArray
      let stack := keccakPushDigest residual (U256.ofBeBytes32 answer.toBytes32) room
      pure (.ok (.continue ⟨pc + 1, stack, memory, paid, logs, deleted, ret, addresses, slots⟩, world))

private def keccakReference {m : Type → Type} [Monad m] [KeccakQuery m] : Handler m :=
  fun ctx entry ↦
    match entry with
    | ⟨pc, stack, memory, meter, logs, deleted, ret, addresses, slots⟩ =>
      match parsed : keccakPopOperands stack with
      | .error residual =>
        pure (.halt ⟨pc, residual, memory, meter, logs, deleted, ret, addresses, slots⟩ .stackUnderflow)
      | .ok (offset, size, residual) =>
        let quote := calculateGasExtendMemory ctx.config memory [(offset, size)]
        let popped : Frame := ⟨pc, residual, memory, meter, logs, deleted, ret, addresses, slots⟩
        match chargeGas meter (keccakPrice ctx.config size quote.cost) with
        | .error error => pure (.halt popped error)
        | .ok paid =>
          keccakPaid ctx popped offset size (keccakPushRoom stack residual offset size parsed)
            paid quote.expandBy (calculateGasExtendMemory_aligned ctx.config memory [(offset, size)])
            (keccakExpandedWindow ctx.config memory offset size)

private theorem keccakReference_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (opening : Frame) : keccak (m := m) ctx opening = keccakReference ctx opening := rfl

private abbrev KeepsKeccakSettlement (before after : GasMeter) : Prop :=
  after.stateGasBaseline = before.stateGasBaseline ∧ after.stateGasCommittedSpill = before.stateGasCommittedSpill

private def KeccakCoordinates {ctx : FrameCtx} (opening : Frame) : StepResult ctx → Prop
  | .continue reached | .halt reached _ => KeepsKeccakSettlement opening.gasMeter reached.gasMeter
  | _ => False

private theorem keccakPaidSettlement (before after : GasMeter) (price : Nat)
    (paid : chargeGas before price = .ok after) : KeepsKeccakSettlement before after := by
  unfold chargeGas at paid
  split at paid
  · contradiction
  · cases paid
    exact ⟨rfl, rfl⟩

private def certifiedKeccakPaid {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (opening entry : Frame) (offset size : U256)
    (room : entry.stack.size < 1024) (paid : GasMeter) (kept : KeepsKeccakSettlement opening.gasMeter paid)
    (extent : Nat) (aligned : extent % 32 = 0)
    (covered : size.toNat = 0 ∨ offset.toNat + size.toNat ≤ (entry.memory.expand extent aligned).size) :
    VmM m {result : StepResult ctx // KeccakCoordinates opening result} :=
  match entry with
  | ⟨pc, residual, initial, _, logs, deleted, ret, addresses, slots⟩ =>
    let memory := initial.expand extent aligned
    let data := memory.readBytes offset.toNat size.toNat covered
    fun world ↦ ExceptT.mk do
      let answer ← KeccakQuery.keccak (m := m) data.toByteArray
      let stack := keccakPushDigest residual (U256.ofBeBytes32 answer.toBytes32) room
      pure (.ok (⟨.continue ⟨pc + 1, stack, memory, paid, logs, deleted, ret, addresses, slots⟩, kept⟩, world))

private theorem certifiedKeccakPaid_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (ctx : FrameCtx) (opening entry : Frame) (offset size : U256)
    (room : entry.stack.size < 1024) (paid : GasMeter) (kept : KeepsKeccakSettlement opening.gasMeter paid)
    (extent : Nat) (aligned : extent % 32 = 0)
    (covered : size.toNat = 0 ∨ offset.toNat + size.toNat ≤ (entry.memory.expand extent aligned).size) :
    Subtype.val <$> certifiedKeccakPaid (m := m) ctx opening entry offset size room paid kept extent aligned covered =
      keccakPaid ctx entry offset size room paid extent aligned covered := by
  cases entry
  funext world
  apply ExceptT.ext
  change ((Subtype.val <$> certifiedKeccakPaid (m := m) ctx opening _ offset size room paid kept extent aligned covered).run world).run = _
  rw [StateT.run_map, ExceptT.run_map]
  unfold certifiedKeccakPaid keccakPaid
  dsimp only [StateT.run, ExceptT.run, ExceptT.mk]
  simp only [map_bind, map_pure, Except.map]

private def certifyKeccakBody {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (opening : Frame) : VmM m {result : StepResult ctx // KeccakCoordinates opening result} :=
  match opening with
  | ⟨pc, stack, memory, meter, logs, deleted, ret, addresses, slots⟩ =>
    match parsed : keccakPopOperands stack with
    | .error residual =>
      pure ⟨.halt ⟨pc, residual, memory, meter, logs, deleted, ret, addresses, slots⟩ .stackUnderflow,
        ⟨rfl, rfl⟩⟩
    | .ok (offset, size, residual) =>
      let quote := calculateGasExtendMemory ctx.config memory [(offset, size)]
      let popped : Frame := ⟨pc, residual, memory, meter, logs, deleted, ret, addresses, slots⟩
      match charged : chargeGas meter (keccakPrice ctx.config size quote.cost) with
      | .error error => pure ⟨.halt popped error, ⟨rfl, rfl⟩⟩
      | .ok paid =>
        certifiedKeccakPaid ctx ⟨pc, stack, memory, meter, logs, deleted, ret, addresses, slots⟩
          popped offset size (keccakPushRoom stack residual offset size parsed)
          paid (keccakPaidSettlement meter paid _ charged) quote.expandBy
          (calculateGasExtendMemory_aligned ctx.config memory [(offset, size)])
          (keccakExpandedWindow ctx.config memory offset size)

/-- The selected action receives its VM world before transferring stack and memory to the producer. -/
private def certifyKeccak {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (opening : Frame) : VmM m {result : StepResult ctx // KeccakCoordinates opening result} :=
  fun world ↦ (certifyKeccakBody ctx opening).run world

private theorem certifyKeccak_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyKeccak (m := m) ctx opening = keccak ctx opening := by
  change Subtype.val <$> certifyKeccakBody (m := m) ctx opening = keccak ctx opening
  rw [keccakReference_eq]
  cases opening
  unfold certifyKeccakBody keccakReference
  dsimp only
  split
  · simp only [map_pure]
  · rename_i offset size residual _
    split
    · rename_i fault charged
      conv => rhs; rw [charged]
      simp only [map_pure]
    · rename_i paid charged
      conv => rhs; rw [charged]
      exact certifiedKeccakPaid_erases _ _ _ _ _ _ _ _ _ _ _

private def keccakAttach {ctx : FrameCtx} {opening : Frame} (packed : {raw : StepResult ctx // KeccakCoordinates opening raw}) :
    {raw : StepResult ctx // OpcodeCoordinates opening raw} :=
  ⟨packed.val, by
    rcases packed with ⟨raw, kept⟩
    cases raw <;> first | exact SettlementCoordinates.mk kept.1 kept.2 | exact False.elim kept⟩

private def keccakOverrides {m : Type → Type} [Monad m] [KeccakQuery m] : PartialCertifiedInstruction m
  | .keccak, ctx, opening => some (keccakAttach <$> certifyKeccak ctx opening)
  | op, ctx, opening => mcopyOverrides op ctx opening

private theorem keccakOverrideDomain {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    ((keccakOverrides : PartialCertifiedInstruction m) op ctx opening).isSome =
      (((mcopyOverrides : PartialCertifiedInstruction m) op ctx opening).isSome ||
        op.toByte == 0x20) := by
  cases op <;> rfl

private theorem keccakOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : keccakOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact mcopyOverrides_erases _ _ _ _ found
  simp only [keccakOverrides, Option.some.injEq] at found
  subst action
  change (Subtype.val <$> (keccakAttach <$> certifyKeccak ctx opening)) = keccak ctx opening
  rw [Functor.map_map]
  exact certifyKeccak_erases ctx opening

private abbrev keccakFetch {m : Type → Type} [Monad m] [KeccakQuery m] (fallback : CertifiedInstruction m) :=
  fetchCertifiedOpcode (overrideCertifiedInstruction keccakOverrides fallback)

private theorem keccakFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening, (keccakOverrides : PartialCertifiedInstruction m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> keccakFetch fallback ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases _ _ keccakOverrides_erases otherwise) ctx opening

private theorem keccakFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening,
      (keccakOverrides : PartialCertifiedInstruction (StateM σ)) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((keccakFetch fallback ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) => (eraseOpcode result, reachedWorld), reachedCache) := by
  have same := (congrArg (fun action : VmM (StateM σ) (StepResult ctx) =>
    (((action.run world).run).run cache)) (keccakFetchErases fallback otherwise ctx opening)).symm
  simp only [StateT.run_map, ExceptT.run_map] at same
  cases reached : ((((keccakFetch fallback ctx opening).run world).run).run cache) with
  | mk reply outside =>
    rw [reached] at same
    exact same

private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

#guard (selectedMcopyBytes mcopyOverrides).length == 135
#guard (selectedMcopyBytes keccakOverrides).length == 136
#guard (selectedMcopyBytes keccakOverrides).filter (· != 0x20) == selectedMcopyBytes mcopyOverrides

end CertifiedKeccak

section CertifiedSstore

open STFSpec.Vm.Instructions (Handler Ops SstoreCharges opImplementation sstore sstoreCharges)

/-- The reached meter keeps the state gas baseline and committed spill of the opening
meter. -/
private def SstoreMeterCoordinates (opening reached : GasMeter) : Prop :=
  reached.stateGasBaseline = opening.stateGasBaseline ∧
  reached.stateGasCommittedSpill = opening.stateGasCommittedSpill

/-- Meter coordinates compose along a sequence of reached meters. -/
private theorem sstoreCoordinatesTrans {opening middle reached : GasMeter}
    (first : SstoreMeterCoordinates opening middle)
    (rest : SstoreMeterCoordinates middle reached) : SstoreMeterCoordinates opening reached :=
  ⟨rest.1.trans first.1, rest.2.trans first.2⟩

/-- Add the signed refund delta of `charges` to the meter, then credit its optional state
gas refund. This restates the first step of the private `payCharges` in
`STFSpec/Vm/Instructions/Sstore.lean`. -/
private def sstoreCreditedMeter (meter : GasMeter) (charges : SstoreCharges) : GasMeter :=
  let refunded := addRefund meter charges.refundDelta
  match charges.stateCredit with
  | none => refunded
  | some amount => creditStateGasRefund refunded amount

/-- The refund and the optional state credit keep the meter coordinates. -/
private theorem sstoreCreditedMeter_coordinates (opening : GasMeter) (charges : SstoreCharges) :
    SstoreMeterCoordinates opening (sstoreCreditedMeter opening charges) := by
  unfold sstoreCreditedMeter
  split <;> exact ⟨rfl, rfl⟩

/-- A successful execution charge keeps the meter coordinates. -/
private theorem sstoreExecutionCharge_coordinates {opening paid : GasMeter} {price : Nat}
    (reached : chargeGas opening price = .ok paid) : SstoreMeterCoordinates opening paid := by
  unfold chargeGas at reached
  split at reached
  · contradiction
  · cases reached
    exact ⟨rfl, rfl⟩

/-- A successful state charge keeps the meter coordinates. -/
private theorem sstoreStateCharge_coordinates {opening paid : GasMeter} {price : Nat}
    (reached : chargeStateGas opening price = .ok paid) : SstoreMeterCoordinates opening paid := by
  unfold chargeStateGas at reached
  split at reached
  · cases reached
    exact ⟨rfl, rfl⟩
  · split at reached
    · cases reached
      exact ⟨rfl, rfl⟩
    · contradiction

/-- Apply the refund and state credit, then charge execution gas and then state gas. A
failed charge returns its reason with the meter that the charge started from. This
restates the private `payCharges` of `STFSpec/Vm/Instructions/Sstore.lean`. -/
private def payStoreCharges (opening : GasMeter) (charges : SstoreCharges) :
    Except (ExceptionalHalt × GasMeter) GasMeter :=
  let credited := sstoreCreditedMeter opening charges
  match chargeGas credited charges.execution with
  | .error reason => .error (reason, credited)
  | .ok paid =>
    match chargeStateGas paid charges.state with
    | .error reason => .error (reason, paid)
    | .ok settled => .ok settled

/-- The meter that `payStoreCharges` returns, on failure or on success, keeps the meter
coordinates of the opening meter. -/
private theorem payStoreCharges_coordinates (opening : GasMeter) (charges : SstoreCharges) :
    match payStoreCharges opening charges with
    | .error (_, reached) | .ok reached => SstoreMeterCoordinates opening reached := by
  unfold payStoreCharges
  dsimp only
  have credited := sstoreCreditedMeter_coordinates opening charges
  cases execution : chargeGas (sstoreCreditedMeter opening charges) charges.execution with
  | error reason => simpa only [execution] using credited
  | ok paid =>
    have once := sstoreCoordinatesTrans credited (sstoreExecutionCharge_coordinates execution)
    cases charged : chargeStateGas paid charges.state with
    | error reason => simpa only [execution, charged] using once
    | ok settled =>
      simpa only [execution, charged] using
        sstoreCoordinatesTrans once (sstoreStateCharge_coordinates charged)

/-- Read the original and current values of the slot, quote the charges and pay them. A
failed payment halts with the meter it reached. A paid store writes the slot and advances
the PC. This restates the private `readChargeWrite` of
`STFSpec/Vm/Instructions/Sstore.lean`. -/
private def sstoreReadChargeWrite {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame)
    (key : Bytes32) (value : U256) (cold : Bool) : VmM m (StepResult ctx) := do
  let original ← liftState (getStorageOriginal ctx.currentTarget key)
  let current ← liftState (getStorage ctx.currentTarget key)
  let charges := sstoreCharges ctx.config original current value cold
  match payStoreCharges f.gasMeter charges with
  | .error (reason, reached) => pure (.halt { f with gasMeter := reached } reason)
  | .ok paid =>
    liftState (setStorage ctx.currentTarget key value)
    pure (.continue { f with gasMeter := paid, pc := f.pc + 1 })

/-- The SSTORE sentry price. It is the larger of the cold or warm access price and one
more than the call stipend. -/
private def sstoreSentryPrice (cfg : VmConfig) (cold : Bool) : Nat :=
  let access :=
    cfg.costs.zero + (if cold then cfg.costs.coldStorageAccess else cfg.costs.warmAccess)
  max access (cfg.costs.callStipend + 1)

/-- After both pops, check the sentry price before warming the slot. Then read, charge and
write with `sstoreReadChargeWrite`. This restates the private `afterPops` of
`STFSpec/Vm/Instructions/Sstore.lean`. -/
private def sstoreAfterPops {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame)
    (key : Bytes32) (value : U256) : VmM m (StepResult ctx) :=
  let slot := (ctx.currentTarget, key)
  let cold := decide (slot ∉ f.accessedStorageKeys)
  match checkGas f.gasMeter (sstoreSentryPrice ctx.config cold) with
  | .error reason => pure (.halt f reason)
  | .ok () =>
    let slots := if cold then f.accessedStorageKeys.insert slot else f.accessedStorageKeys
    sstoreReadChargeWrite ctx { f with accessedStorageKeys := slots } key value cold

/-- A pop from a nonempty stack cannot fail. -/
private theorem sstorePopFailureImpossible (stack : Stack) (reason : ExceptionalHalt)
    (nonempty : stack.size ≠ 0) (failed : stack.pop = .error reason) : False := by
  have empty := ((Stack.pop_eq_error_iff stack reason).mp failed).1
  apply nonempty
  simp [Stack.size_eq_length_toList, empty]

/-- A restatement of `sstore` over the restated helpers in this section. Static execution
halts before the pops, and a pop from an empty stack halts with stack underflow.
EELS `src/ethereum/forks/amsterdam/vm/instructions/storage.py:68–161` at the pin. -/
private def sstoreModel {m : Type → Type} [Monad m] : Handler m := fun ctx f ↦
  if ctx.isStatic then
    pure (.halt f .writeInStaticContext)
  else if empty : f.stack.size = 0 then
    pure (.halt f .stackUnderflow)
  else
    match popped : f.stack.pop with
    | .error reason => False.elim (sstorePopFailureImpossible f.stack reason empty popped)
    | .ok (word, rest) =>
      let key := word.toBeBytes32
      if empty : rest.size = 0 then
        pure (.halt { f with stack := rest } .stackUnderflow)
      else
        match popped : rest.pop with
        | .error reason => False.elim (sstorePopFailureImpossible rest reason empty popped)
        | .ok (value, tail) =>
          sstoreAfterPops ctx { f with stack := tail } key value

/-- `sstore` unfolds definitionally to `sstoreModel`. -/
private theorem sstore_public_shape {m : Type → Type} [Monad m] :
    (sstore : Handler m) = sstoreModel := rfl

/-- An SSTORE step result with its `OpcodeCoordinates` certificate for `opening`. -/
private abbrev CertifiedStoreResult (ctx : FrameCtx) (opening : Frame) :=
  {result : StepResult ctx // OpcodeCoordinates opening result}

/-- If `frame` has the meter of `opening`, a meter that keeps the coordinates of the meter
of `frame` keeps those of the meter of `opening`. -/
private theorem sstoreKeepMeter (opening frame : Frame) (meter : GasMeter)
    (same : frame.gasMeter = opening.gasMeter)
    (kept : SstoreMeterCoordinates frame.gasMeter meter) :
    meter.stateGasBaseline = opening.gasMeter.stateGasBaseline ∧
      meter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill := by
  rw [← same]
  exact kept

/-- `sstoreReadChargeWrite` with an `OpcodeCoordinates` certificate. `same` says that
`frame` has the meter of `opening`. -/
@[inline] private def certifiedReadChargeWrite {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter)
    (key : Bytes32) (value : U256) (cold : Bool) : VmM m (CertifiedStoreResult ctx opening) := do
  let original ← liftState (getStorageOriginal ctx.currentTarget key)
  let current ← liftState (getStorage ctx.currentTarget key)
  let charges := sstoreCharges ctx.config original current value cold
  match paid : payStoreCharges frame.gasMeter charges with
  | .error (reason, reached) =>
    have kept : SstoreMeterCoordinates frame.gasMeter reached := by
      simpa only [paid] using payStoreCharges_coordinates frame.gasMeter charges
    have opened := sstoreKeepMeter opening frame reached same kept
    pure ⟨.halt { frame with gasMeter := reached } reason,
      SettlementCoordinates.mk opened.1 opened.2⟩
  | .ok settled =>
    liftState (setStorage ctx.currentTarget key value)
    have kept : SstoreMeterCoordinates frame.gasMeter settled := by
      simpa only [paid] using payStoreCharges_coordinates frame.gasMeter charges
    have opened := sstoreKeepMeter opening frame settled same kept
    pure ⟨.continue { frame with gasMeter := settled, pc := frame.pc + 1 },
      SettlementCoordinates.mk opened.1 opened.2⟩

/-- Erasing the certificate of `certifiedReadChargeWrite` gives `sstoreReadChargeWrite`. -/
private theorem certifiedReadChargeWrite_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter)
    (key : Bytes32) (value : U256) (cold : Bool) :
    Subtype.val <$> certifiedReadChargeWrite (m := m) ctx opening frame same key value cold =
      sstoreReadChargeWrite ctx frame key value cold := by
  unfold certifiedReadChargeWrite
  change _ = (do
    let original ← liftState (getStorageOriginal ctx.currentTarget key)
    let current ← liftState (getStorage ctx.currentTarget key)
    let charges := sstoreCharges ctx.config original current value cold
    match payStoreCharges frame.gasMeter charges with
    | .error (reason, reached) => pure (.halt { frame with gasMeter := reached } reason)
    | .ok paid =>
      liftState (setStorage ctx.currentTarget key value)
      pure (.continue
        { frame with gasMeter := paid, pc := frame.pc + 1 }) : VmM m (StepResult ctx))
  rw [map_bind]
  congr 1
  funext original
  rw [map_bind]
  congr 1
  funext current
  dsimp only
  split
  · rename_i paid
    simp only [paid, map_pure]
  · rename_i paid
    simp only [paid, map_bind, map_pure]

/-- A certified halt on `reached` with `fault`. `same` says that `reached` has the meter of
`opening`. -/
private def certifiedStoreHalt (ctx : FrameCtx) (opening reached : Frame)
    (same : reached.gasMeter = opening.gasMeter) (fault : ExceptionalHalt) :
    CertifiedStoreResult ctx opening :=
  ⟨.halt reached fault, SettlementCoordinates.mk
    (congrArg GasMeter.stateGasBaseline same) (congrArg GasMeter.stateGasCommittedSpill same)⟩

/-- `sstoreAfterPops` with an `OpcodeCoordinates` certificate. `same` says that `frame` has
the meter of `opening`. -/
@[inline] private def certifiedAfterStorePops {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter)
    (key : Bytes32) (value : U256) : VmM m (CertifiedStoreResult ctx opening) :=
  let slot := (ctx.currentTarget, key)
  let cold := decide (slot ∉ frame.accessedStorageKeys)
  match checkGas frame.gasMeter (sstoreSentryPrice ctx.config cold) with
  | .error reason => pure (certifiedStoreHalt ctx opening frame same reason)
  | .ok () =>
    let slots := if cold then frame.accessedStorageKeys.insert slot else frame.accessedStorageKeys
    certifiedReadChargeWrite ctx opening
      { frame with accessedStorageKeys := slots } same key value cold

/-- Erasing the certificate of `certifiedAfterStorePops` gives `sstoreAfterPops`. -/
private theorem certifiedAfterStorePops_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter)
    (key : Bytes32) (value : U256) :
    Subtype.val <$> certifiedAfterStorePops (m := m) ctx opening frame same key value =
      sstoreAfterPops ctx frame key value := by
  unfold certifiedAfterStorePops
  unfold sstoreAfterPops at ⊢
  dsimp only
  split
  · rename_i reason denied
    simp only [map_pure, certifiedStoreHalt]
  · rename_i admitted
    simpa only [admitted] using (certifiedReadChargeWrite_erases (m := m) ctx opening
      { frame with accessedStorageKeys :=
          if decide ((ctx.currentTarget, key) ∉ frame.accessedStorageKeys)
          then frame.accessedStorageKeys.insert (ctx.currentTarget, key)
          else frame.accessedStorageKeys }
      same key value (decide ((ctx.currentTarget, key) ∉ frame.accessedStorageKeys)))

/-- `sstoreModel` with an `OpcodeCoordinates` certificate for `opening`. -/
private def certifiedStoreBody {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (opening : Frame) : VmM m (CertifiedStoreResult ctx opening) :=
  if ctx.isStatic then
    pure (certifiedStoreHalt ctx opening opening rfl .writeInStaticContext)
  else if empty : opening.stack.size = 0 then
    pure (certifiedStoreHalt ctx opening opening rfl .stackUnderflow)
  else
    match popped : opening.stack.pop with
    | .error reason => False.elim (sstorePopFailureImpossible opening.stack reason empty popped)
    | .ok (word, rest) =>
      if empty : rest.size = 0 then
        pure (certifiedStoreHalt ctx opening { opening with stack := rest } rfl .stackUnderflow)
      else
        match popped : rest.pop with
        | .error reason => False.elim (sstorePopFailureImpossible rest reason empty popped)
        | .ok (value, tail) =>
          certifiedAfterStorePops ctx opening { opening with stack := tail } rfl
            word.toBeBytes32 value

/-- The certified SSTORE producer. It runs `certifiedStoreBody` on the supplied world. -/
private def certifyStore {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m (CertifiedStoreResult ctx opening) :=
  fun world ↦ (certifiedStoreBody ctx opening).run world

/-- Erasing the certificate of `certifyStore` gives `sstore`. -/
private theorem certifyStore_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyStore (m := m) ctx opening = sstore ctx opening := by
  change Subtype.val <$> certifiedStoreBody (m := m) ctx opening = sstore ctx opening
  rw [sstore_public_shape]
  unfold certifiedStoreBody
  unfold sstoreModel at ⊢
  split
  · rename_i static
    simp only [map_pure, certifiedStoreHalt]
  · rename_i static
    split
    · rename_i empty
      simp only [map_pure, certifiedStoreHalt]
    · rename_i nonempty
      split
      · rename_i reason failed
        exact False.elim (sstorePopFailureImpossible opening.stack reason nonempty failed)
      · rename_i word rest firstPopped
        split
        · simp only [map_pure, certifiedStoreHalt]
        · rename_i restNonempty
          split
          · rename_i reason failed
            exact False.elim (sstorePopFailureImpossible rest reason restNonempty failed)
          · rename_i value tail secondPopped
            exact certifiedAfterStorePops_erases (m := m) ctx opening
              { opening with stack := tail } rfl word.toBeBytes32 value

/-- Select `certifyStore` for SSTORE and defer every other opcode to `keccakOverrides`. -/
private def sstoreOverrides {m : Type → Type} [Monad m] [KeccakQuery m] :
    PartialCertifiedInstruction m
  | .sstore, ctx, opening => some (certifyStore ctx opening)
  | op, ctx, opening => keccakOverrides op ctx opening

/-- `sstoreOverrides` selects exactly the opcodes that `keccakOverrides` selects and the
byte 0x55. -/
private theorem sstoreOverrideDomain {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    ((sstoreOverrides : PartialCertifiedInstruction m) op ctx opening).isSome =
      (((keccakOverrides : PartialCertifiedInstruction m) op ctx opening).isSome ||
        op.toByte == 0x55) := by
  cases op <;> rfl

/-- Erasing the certificate of any action that `sstoreOverrides` selects gives
`opImplementation`. -/
private theorem sstoreOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : sstoreOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact keccakOverrides_erases _ _ _ _ found
  simp only [sstoreOverrides, Option.some.injEq] at found
  subst action
  exact certifyStore_erases ctx opening

/-- The certified fetch that tries `sstoreOverrides` before the supplied fallback. -/
private abbrev sstoreFetch {m : Type → Type} [Monad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m) :=
  fetchCertifiedOpcode (overrideCertifiedInstruction sstoreOverrides fallback)

/-- If the fallback erases to `opImplementation` on every opcode that `sstoreOverrides`
leaves unselected, the erased `sstoreFetch` is `step`. -/
private theorem sstoreFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening,
      (sstoreOverrides : PartialCertifiedInstruction m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> sstoreFetch fallback ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases _ _ sstoreOverrides_erases otherwise) ctx opening

/-- Under the same fallback premise in `StateM`, running `step` gives the erased result of
`sstoreFetch` with the same reached world and outer cache. -/
private theorem sstoreFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening,
      (sstoreOverrides : PartialCertifiedInstruction (StateM σ)) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) := ((((sstoreFetch fallback ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld),
        reachedCache) := by
  have same := (congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache)) (sstoreFetchErases fallback otherwise ctx opening)).symm
  simp only [StateT.run_map, ExceptT.run_map] at same
  cases reached : ((((sstoreFetch fallback ctx opening).run world).run).run cache) with
  | mk reply outside =>
    rw [reached] at same
    exact same

/-- Control helper: a KECCAK query that returns the empty code hash. -/
private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

#guard (selectedMcopyBytes sstoreOverrides).length == 137
#guard (selectedMcopyBytes sstoreOverrides).filter (· != 0x55) ==
  selectedMcopyBytes keccakOverrides

end CertifiedSstore

section CertifiedMemoryWords

open STFSpec.Vm.Instructions

/-- The three memory word instructions: MLOAD, MSTORE and MSTORE8. -/
private inductive MemoryWordAccess where
  | load
  | store
  | storeByte

/-- The existing handler of each memory word instruction. -/
private def memoryWordRaw {m : Type → Type} [Monad m] : MemoryWordAccess → Handler m
  | .load => mload
  | .store => mstore
  | .storeByte => mstore8

/-- A continuing or halted result whose frame keeps the state gas baseline and committed
spill of `opening`. No other result satisfies it. -/
private def MemoryWordCoordinates {ctx : FrameCtx} (opening : Frame) : StepResult ctx → Prop
  | .continue reached | .halt reached _ =>
    reached.gasMeter.stateGasBaseline = opening.gasMeter.stateGasBaseline ∧
      reached.gasMeter.stateGasCommittedSpill = opening.gasMeter.stateGasCommittedSpill
  | _ => False

/-- A successful reply whose result satisfies `MemoryWordCoordinates`. A VM fault does not
satisfy it. -/
private def MemoryWordReplyCoordinates {ctx : FrameCtx} (opening : Frame) :
    Except VmFault (StepResult ctx × VmWorld Id) → Prop
  | .ok (result, _) => MemoryWordCoordinates opening result
  | .error _ => False

/-- A fixed `Id` world over a stub pre-state with no accounts, zero storage, empty code and
the empty trie root. The memory word handlers do not read it. -/
private def memoryWordProofWorld : VmWorld Id :=
  let pre : PreState Id := ⟨fun _ ↦ .ok none, fun _ _ ↦ .ok U256.zero,
    fun _ ↦ .ok ByteArray.empty, fun _ ↦ .ok HashConsts.literals.emptyTrieRoot⟩
  ⟨TxState.new (BlockState.new pre HashConsts.literals)⟩

/-- Run a memory word handler at `Id` against `memoryWordProofWorld`. -/
private def evaluateMemoryWord (op : MemoryWordAccess) (ctx : FrameCtx) (opening : Frame) :=
  ((memoryWordRaw (m := Id) op ctx opening).run memoryWordProofWorld).run

/-- A halt on the opening frame with a replaced stack, returned with the proof world,
satisfies `MemoryWordReplyCoordinates`. -/
private theorem memoryWordHalted (stack : Stack) (fault : ExceptionalHalt) (ctx : FrameCtx)
    (opening : Frame) (op : MemoryWordAccess)
    (ran : evaluateMemoryWord op ctx opening =
      .ok (.halt {opening with stack} fault, memoryWordProofWorld)) :
    MemoryWordReplyCoordinates opening (evaluateMemoryWord op ctx opening) := by
  rw [ran]
  exact ⟨rfl, rfl⟩

/-- A continuing result that advances the PC, replaces the stack and memory, and changes
only the remaining gas of the meter satisfies `MemoryWordReplyCoordinates` when it is
returned with the proof world. -/
private theorem memoryWordPaid (opening : Frame) (ctx : FrameCtx) (op : MemoryWordAccess)
    (stack : Stack) (memory : Memory)
    (price : Nat) (ran : evaluateMemoryWord op ctx opening = .ok (.continue { opening with
      pc := opening.pc + 1, stack, memory,
      gasMeter := { opening.gasMeter with gasLeft := opening.gasMeter.gasLeft - price } },
      memoryWordProofWorld)) :
    MemoryWordReplyCoordinates opening (evaluateMemoryWord op ctx opening) := by
  rw [ran]
  exact ⟨rfl, rfl⟩

/-- A failed pop fails with stack underflow. -/
private theorem memoryWordMissing (stack : Stack) (error : ExceptionalHalt)
    (observed : stack.pop = .error error) : stack.pop = .error .stackUnderflow := by
  rw [observed, ((Stack.pop_eq_error_iff stack error).mp observed).2]

/-- Every MLOAD reply at `Id` satisfies `MemoryWordReplyCoordinates`. -/
private theorem memoryWordLoadRetains (ctx : FrameCtx) (opening : Frame) :
    MemoryWordReplyCoordinates opening (evaluateMemoryWord .load ctx opening) := by
  cases first : opening.stack.pop with
  | error error =>
    exact memoryWordHalted opening.stack .stackUnderflow ctx opening .load
      (mload_run_underflow ctx opening memoryWordProofWorld (memoryWordMissing _ _ first))
  | ok operand =>
    rcases operand with ⟨offset, tail⟩
    by_cases enough : ctx.config.costs.opcodeMloadBase +
        (calculateGasExtendMemory ctx.config opening.memory [(offset, U256.ofNat 32)]).cost ≤
          opening.gasMeter.gasLeft
    · obtain ⟨memory, _, _, stack, _, _, _, _, _, _, ran⟩ :=
        mload_run_success ctx opening memoryWordProofWorld offset tail first enough
      exact memoryWordPaid opening ctx .load stack memory _ ran
    · exact memoryWordHalted tail .outOfGas ctx opening .load
        (mload_run_oog ctx opening memoryWordProofWorld offset tail first (by omega))

/-- Every MSTORE reply at `Id` satisfies `MemoryWordReplyCoordinates`. -/
private theorem memoryWordStoreRetains (ctx : FrameCtx) (opening : Frame) :
    MemoryWordReplyCoordinates opening (evaluateMemoryWord .store ctx opening) := by
  cases first : opening.stack.pop with
  | error error =>
    exact memoryWordHalted opening.stack .stackUnderflow ctx opening .store
      (mstore_run_first_underflow ctx opening memoryWordProofWorld (memoryWordMissing _ _ first))
  | ok operand =>
    rcases operand with ⟨offset, tail⟩
    cases second : tail.pop with
    | error error =>
      exact memoryWordHalted tail .stackUnderflow ctx opening .store
        (mstore_run_second_underflow ctx opening memoryWordProofWorld offset tail first
          (memoryWordMissing _ _ second))
    | ok operand =>
      rcases operand with ⟨word, rest⟩
      by_cases enough : ctx.config.costs.opcodeMstoreBase +
          (calculateGasExtendMemory ctx.config opening.memory [(offset, U256.ofNat 32)]).cost ≤
            opening.gasMeter.gasLeft
      · obtain ⟨memory, _, ran⟩ := mstore_run_success ctx opening memoryWordProofWorld
          offset word tail rest first second enough
        exact memoryWordPaid opening ctx .store rest memory _ ran
      · exact memoryWordHalted rest .outOfGas ctx opening .store
          (mstore_run_oog ctx opening memoryWordProofWorld offset word tail rest first second
            (by omega))

/-- Every MSTORE8 reply at `Id` satisfies `MemoryWordReplyCoordinates`. -/
private theorem memoryWordStoreByteRetains (ctx : FrameCtx) (opening : Frame) :
    MemoryWordReplyCoordinates opening (evaluateMemoryWord .storeByte ctx opening) := by
  cases first : opening.stack.pop with
  | error error =>
    exact memoryWordHalted opening.stack .stackUnderflow ctx opening .storeByte
      (mstore8_run_first_underflow ctx opening memoryWordProofWorld (memoryWordMissing _ _ first))
  | ok operand =>
    rcases operand with ⟨offset, tail⟩
    cases second : tail.pop with
    | error error =>
      exact memoryWordHalted tail .stackUnderflow ctx opening .storeByte
        (mstore8_run_second_underflow ctx opening memoryWordProofWorld offset tail first
          (memoryWordMissing _ _ second))
    | ok operand =>
      rcases operand with ⟨word, rest⟩
      by_cases enough : ctx.config.costs.opcodeMstore8Base +
          (calculateGasExtendMemory ctx.config opening.memory [(offset, U256.ofNat 1)]).cost ≤
            opening.gasMeter.gasLeft
      · obtain ⟨memory, _, ran⟩ := mstore8_run_success ctx opening memoryWordProofWorld
          offset word tail rest first second enough
        exact memoryWordPaid opening ctx .storeByte rest memory _ ran
      · exact memoryWordHalted rest .outOfGas ctx opening .storeByte
          (mstore8_run_oog ctx opening memoryWordProofWorld offset word tail rest first second
            (by omega))

/-- Every memory word reply at `Id` satisfies `MemoryWordReplyCoordinates`. -/
private theorem memoryWordRetains (op : MemoryWordAccess) (ctx : FrameCtx) (opening : Frame) :
    MemoryWordReplyCoordinates opening (evaluateMemoryWord op ctx opening) := by
  cases op
  · exact memoryWordLoadRetains ctx opening
  · exact memoryWordStoreRetains ctx opening
  · exact memoryWordStoreByteRetains ctx opening

/-- Package a reply that satisfies `MemoryWordReplyCoordinates` as a result with its
`MemoryWordCoordinates` certificate. A VM fault cannot satisfy the premise. -/
private def checkedMemoryWordReply {ctx : FrameCtx} {opening : Frame} :
    (observation : Except VmFault (StepResult ctx × VmWorld Id)) →
      MemoryWordReplyCoordinates opening observation →
      {result : StepResult ctx // MemoryWordCoordinates opening result}
  | .ok (result, _), kept => ⟨result, kept⟩
  | .error _, impossible => False.elim impossible

/-- Evaluate the world-independent memory handler at `Id` and return its result with the
supplied world unchanged. -/
private def certifyMemoryWord {m : Type → Type} [Monad m] (op : MemoryWordAccess)
    (ctx : FrameCtx) (opening : Frame) :
    VmM m {result : StepResult ctx // MemoryWordCoordinates opening result} := fun world ↦
  ExceptT.mk (pure (.ok (checkedMemoryWordReply (evaluateMemoryWord op ctx opening)
    (memoryWordRetains op ctx opening), world)))

/-- In every monad, each memory word handler is `pure` of its result at `Id` against the
proof world. -/
private theorem memoryWordMonadShape {m : Type → Type} [Monad m] (op : MemoryWordAccess)
    (ctx : FrameCtx) (opening : Frame) :
    memoryWordRaw (m := m) op ctx opening =
      pure (checkedMemoryWordReply (evaluateMemoryWord op ctx opening)
        (memoryWordRetains op ctx opening)).val := by
  cases op <;> rfl

/-- Erasing the certificate of `certifyMemoryWord` gives the memory word handler. -/
private theorem certifyMemoryWord_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (op : MemoryWordAccess) (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyMemoryWord (m := m) op ctx opening = memoryWordRaw op ctx opening := by
  change Subtype.val <$> pure (checkedMemoryWordReply (evaluateMemoryWord op ctx opening)
    (memoryWordRetains op ctx opening)) = _
  rw [map_pure, memoryWordMonadShape]

/-- Erasing the certificate of the MLOAD producer gives `mload`. -/
private theorem memoryWordLoadErases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyMemoryWord (m := m) .load ctx opening = mload ctx opening :=
  certifyMemoryWord_erases .load ctx opening

/-- Erasing the certificate of the MSTORE producer gives `mstore`. -/
private theorem memoryWordStoreErases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyMemoryWord (m := m) .store ctx opening = mstore ctx opening :=
  certifyMemoryWord_erases .store ctx opening

/-- Erasing the certificate of the MSTORE8 producer gives `mstore8`. -/
private theorem memoryWordStoreByteErases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifyMemoryWord (m := m) .storeByte ctx opening = mstore8 ctx opening :=
  certifyMemoryWord_erases .storeByte ctx opening

/-- Weaken the `MemoryWordCoordinates` certificate to `OpcodeCoordinates`. -/
private def attachMemoryWord {ctx : FrameCtx} {opening : Frame}
    (packed : {memoryWordRaw : StepResult ctx // MemoryWordCoordinates opening memoryWordRaw}) :
    {memoryWordRaw : StepResult ctx // OpcodeCoordinates opening memoryWordRaw} :=
  ⟨packed.val, by
    rcases packed with ⟨memoryWordRaw, kept⟩
    cases memoryWordRaw <;> first
      | exact SettlementCoordinates.mk kept.1 kept.2
      | exact False.elim kept⟩

/-- The memory word instruction of MLOAD, MSTORE and MSTORE8. Every other opcode has
none. -/
private def memoryWordAccess : Ops → Option MemoryWordAccess
  | .mload => some .load
  | .mstore => some .store
  | .mstore8 => some .storeByte
  | _ => none

/-- Select `certifyMemoryWord` for MLOAD, MSTORE and MSTORE8 and defer every other opcode
to `sstoreOverrides`. -/
private def memoryWordOverrides {m : Type → Type} [Monad m] [KeccakQuery m] :
    PartialCertifiedInstruction m :=
  fun op ctx opening ↦
    match memoryWordAccess op with
    | some access => some (attachMemoryWord <$> certifyMemoryWord access ctx opening)
    | none => sstoreOverrides op ctx opening

/-- `memoryWordOverrides` selects exactly the opcodes that `sstoreOverrides` selects and
the bytes 0x51, 0x52 and 0x53. -/
private theorem memoryWordOverrideDomain {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    ((memoryWordOverrides : PartialCertifiedInstruction m) op ctx opening).isSome =
      (((sstoreOverrides : PartialCertifiedInstruction m) op ctx opening).isSome ||
        ([0x51, 0x52, 0x53] : List UInt8).contains op.toByte) := by
  cases op <;> rfl

/-- Erasing the certificate of any action that `memoryWordOverrides` selects gives
`opImplementation`. -/
private theorem memoryWordOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : memoryWordOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases assignment : memoryWordAccess op with
  | none =>
    apply sstoreOverrides_erases op ctx opening action
    simpa only [memoryWordOverrides, assignment] using found
  | some access =>
    simp only [memoryWordOverrides, assignment, Option.some.injEq] at found
    subst action
    rw [Functor.map_map]
    cases op <;> simp only [memoryWordAccess, Option.some.injEq, reduceCtorEq] at assignment
    · subst access
      exact memoryWordLoadErases ctx opening
    · subst access
      exact memoryWordStoreErases ctx opening
    · subst access
      exact memoryWordStoreByteErases ctx opening

/-- The certified fetch that tries `memoryWordOverrides` before the supplied fallback. -/
private abbrev memoryWordFetch {m : Type → Type} [Monad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m) :=
  fetchCertifiedOpcode (overrideCertifiedInstruction memoryWordOverrides fallback)

/-- If the fallback erases to `opImplementation` on every opcode that `memoryWordOverrides`
leaves unselected, the erased `memoryWordFetch` is `step`. -/
private theorem memoryWordFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening,
      (memoryWordOverrides : PartialCertifiedInstruction m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> memoryWordFetch fallback ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases _ _ memoryWordOverrides_erases otherwise) ctx opening

/-- Under the same fallback premise in `StateM`, running `step` gives the erased result of
`memoryWordFetch` with the same reached world and outer cache. -/
private theorem memoryWordFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening,
      (memoryWordOverrides : PartialCertifiedInstruction (StateM σ)) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((memoryWordFetch fallback ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld),
        reachedCache) := by
  have same := (congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache))
    (memoryWordFetchErases fallback otherwise ctx opening)).symm
  simp only [StateT.run_map, ExceptT.run_map] at same
  cases reached : ((((memoryWordFetch fallback ctx opening).run world).run).run cache) with
  | mk reply outside =>
    rw [reached] at same
    exact same

/-- Control helper: a KECCAK query that returns the empty code hash. -/
private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

#guard (selectedMcopyBytes memoryWordOverrides).length == 140
#guard (selectedMcopyBytes memoryWordOverrides).filter
    (fun n ↦ !([0x51, 0x52, 0x53] : List Nat).contains n) ==
  selectedMcopyBytes sstoreOverrides

end CertifiedMemoryWords

section CertifiedSelfdestruct

open STFSpec.Vm.Instructions (Handler Ops opImplementation selfdestruct)

/-- Emit the transfer log when the beneficiary differs from the current target. Then
register the current target for deletion when `created` holds. This restates the private
`recordSweep` of `STFSpec/Vm/Instructions/Selfdestruct.lean`. -/
private def selfdestructRecordSweep (ctx : FrameCtx) (paid : Frame) (beneficiary : Address)
    (amount : U256) (topic : Hash32) (created : Bool) : Frame :=
  let logged :=
    if beneficiary = ctx.currentTarget then paid
    else emitTransferLog paid ctx.systemAddress topic ctx.currentTarget beneficiary amount
  if created then
    { logged with accountsToDelete := logged.accountsToDelete.insert ctx.currentTarget }
  else logged

/-- The optional transfer log keeps the meter and the PC. -/
private theorem selfdestructLogKeepsMeterAndPc (ctx : FrameCtx) (paid : Frame)
    (beneficiary : Address) (amount : U256) (topic : Hash32) :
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

/-- `selfdestructRecordSweep` keeps the meter and the PC. -/
private theorem selfdestructRecordSweepMeterAndPc (ctx : FrameCtx) (paid : Frame)
    (beneficiary : Address) (amount : U256) (topic : Hash32) (created : Bool) :
    (selfdestructRecordSweep ctx paid beneficiary amount topic created).gasMeter = paid.gasMeter ∧
    (selfdestructRecordSweep ctx paid beneficiary amount topic created).pc = paid.pc := by
  have inherited := selfdestructLogKeepsMeterAndPc ctx paid beneficiary amount topic
  cases created <;> exact inherited

/-- After payment, read the account of the current target and move its whole balance to
the beneficiary. Then stop with empty output on the frame that `selfdestructRecordSweep`
returns, with the transfer topic and created accounts of the reached world. This restates
the private `afterPaid` of `STFSpec/Vm/Instructions/Selfdestruct.lean`. -/
private def selfdestructAfterPaid {m : Type → Type} [Monad m] (ctx : FrameCtx) (paid : Frame)
    (beneficiary : Address) : VmM m (StepResult ctx) :=
  fun world ↦ ExceptT.mk do
    let queried ← ((liftState (getAccount ctx.currentTarget)).run world).run
    match queried with
    | .error fault => pure (.error fault)
    | .ok (origin, observed) =>
      let moved ← ((liftState
        (moveEther ctx.currentTarget beneficiary origin.balance)).run observed).run
      pure (moved.map fun (_, reached) ↦
        let final := selfdestructRecordSweep ctx paid beneficiary origin.balance
          reached.tx.block.consts.transferTopic
          (reached.tx.obs.createdAccounts.contains ctx.currentTarget)
        (.stop final Bytes.empty, reached))

/-- `selfdestructAfterPaid` unfolds definitionally to its explicit `run` form. -/
private theorem selfdestructAfterPaid_run {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (paid : Frame) (beneficiary : Address) (world : VmWorld m) :
    ((selfdestructAfterPaid ctx paid beneficiary).run world).run = (do
      let queried ← ((liftState (getAccount ctx.currentTarget)).run world).run
      match queried with
      | .error fault => pure (.error fault)
      | .ok (origin, observed) =>
        let moved ← ((liftState
          (moveEther ctx.currentTarget beneficiary origin.balance)).run observed).run
        pure (moved.map fun (_, reached) ↦
          let final := selfdestructRecordSweep ctx paid beneficiary origin.balance
            reached.tx.block.consts.transferTopic
            (reached.tx.obs.createdAccounts.contains ctx.currentTarget)
          (.stop final Bytes.empty, reached))) := rfl

/-- Return whether the sweep creates the beneficiary. That holds when the beneficiary is
not alive and the current target has a nonzero balance. The balance is read only when the
beneficiary is not alive. This restates the private `requiresCreation` of
`STFSpec/Vm/Instructions/Selfdestruct.lean`. -/
private def selfdestructRequiresCreation {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (beneficiary : Address) : VmM m Bool := do
  let alive ← liftState (isAccountAlive beneficiary)
  if alive then pure false else do
    let emitter ← liftState (getAccount ctx.currentTarget)
    pure (decide (emitter.balance ≠ U256.zero))

/-- Charge execution gas, then state gas, then sweep with `selfdestructAfterPaid`. A failed
charge halts with the meter that the charge started from. This restates the private
`payAndSweep` of `STFSpec/Vm/Instructions/Selfdestruct.lean`. -/
private def selfdestructPayAndSweep {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (beneficiary : Address) (execution state : Nat) : VmM m (StepResult ctx) :=
  match chargeGas frame.gasMeter execution with
  | .error fault => pure (.halt frame fault)
  | .ok execMeter =>
    match chargeStateGas execMeter state with
    | .error fault => pure (.halt {frame with gasMeter := execMeter} fault)
    | .ok stateMeter => selfdestructAfterPaid ctx {frame with gasMeter := stateMeter} beneficiary

/-- Price the sweep, then pay and sweep. A creating sweep adds the account write price to
`base` and charges `newAccount` state gas. Any other sweep adds `writeSeed` and charges no
state gas. This restates the private `completeQuote` of
`STFSpec/Vm/Instructions/Selfdestruct.lean`. -/
private def selfdestructCompleteQuote {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (beneficiary : Address) (base writeSeed newAccount : Nat) : VmM m (StepResult ctx) := do
  let create ← selfdestructRequiresCreation ctx beneficiary
  let write := if create then ctx.config.costs.accountWrite else writeSeed
  let state := if create then newAccount else 0
  selfdestructPayAndSweep ctx frame beneficiary (base + write) state

/-- After the pop, check the base price plus any cold access price before warming the
beneficiary. Then quote, pay and sweep. This restates the private `afterPop` of
`STFSpec/Vm/Instructions/Selfdestruct.lean`. -/
private def selfdestructAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (beneficiary : Address) (writeSeed newAccount : Nat) : VmM m (StepResult ctx) :=
  let cold := !frame.accessedAddresses.contains beneficiary
  let amount := ctx.config.costs.opcodeSelfDestructBase +
    if cold then ctx.config.costs.coldAccountAccess else 0
  match checkGas frame.gasMeter amount with
  | .error fault => pure (.halt frame fault)
  | .ok () =>
    let warmed :=
      if cold then {frame with accessedAddresses := frame.accessedAddresses.insert beneficiary}
      else frame
    selfdestructCompleteQuote ctx warmed beneficiary amount writeSeed newAccount

/-- A restatement of `selfdestruct` over the restated helpers in this section. Static
execution halts before the pop. The beneficiary is the popped word masked to an address. -/
private def selfdestructModel {m : Type → Type} [Monad m] : Handler m :=
  fun ctx frame ↦
  if ctx.isStatic then pure (.halt frame .writeInStaticContext)
  else
    match frame.stack.pop with
    | .error fault => pure (.halt frame fault)
    | .ok (operand, stack) =>
      selfdestructAfterPop ctx {frame with stack} (Address.ofU256Masked operand)
        ctx.config.costs.zero ctx.config.stateCosts.newAccount

/-- `selfdestruct` unfolds definitionally to `selfdestructModel`. -/
private theorem selfdestruct_eq_model {m : Type → Type} [Monad m] :
    (selfdestruct : Handler m) = selfdestructModel := rfl

/-- A stop or halt whose meter potential is at most that of `opening`. No other result
satisfies it. -/
private def selfdestructTerminalPotential {ctx : FrameCtx} (opening : Frame) :
    StepResult ctx → Prop
  | .stop reached _ | .halt reached _ => reached.gasMeter.phi ≤ opening.gasMeter.phi
  | _ => False

/-- A SELFDESTRUCT step result with its `OpcodeCoordinates` certificate and its terminal
potential bound. -/
private abbrev SelfdestructResult (ctx : FrameCtx) (opening : Frame) :=
  {raw : StepResult ctx //
    OpcodeCoordinates opening raw ∧ selfdestructTerminalPotential opening raw}

/-- A certified halt on `reached` with `fault`. -/
private def selfdestructHalt {ctx : FrameCtx} (opening reached : Frame) (fault : ExceptionalHalt)
    (kept : SettlementCoordinates opening reached)
    (bounded : reached.gasMeter.phi ≤ opening.gasMeter.phi) :
    SelfdestructResult ctx opening :=
  ⟨.halt reached fault, kept, bounded⟩

/-- A certified stop with empty output on the frame that `selfdestructRecordSweep` returns.
The certificate of `paid` carries over because the sweep keeps the meter. -/
private def selfdestructComplete {ctx : FrameCtx} (opening paid : Frame) (beneficiary : Address)
    (amount : U256) (topic : Hash32) (created : Bool)
    (kept : SettlementCoordinates opening paid)
    (bounded : paid.gasMeter.phi ≤ opening.gasMeter.phi) :
    SelfdestructResult ctx opening :=
  let final := selfdestructRecordSweep ctx paid beneficiary amount topic created
  have observed : final.gasMeter = paid.gasMeter :=
    (selfdestructRecordSweepMeterAndPc ctx paid beneficiary amount topic created).1
  ⟨.stop final Bytes.empty,
    SettlementCoordinates.mk
      ((congrArg GasMeter.stateGasBaseline observed).trans (SettlementCoordinates.baseline kept))
      ((congrArg GasMeter.stateGasCommittedSpill observed).trans
        (SettlementCoordinates.committed kept)),
    by
      change final.gasMeter.phi ≤ opening.gasMeter.phi
      rwa [observed]⟩

/-- `selfdestructAfterPaid` with a certified result. `kept` and `bounded` carry the
certificate of `paid` to the stop. -/
private def certifiedSelfdestructSweep {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (opening paid : Frame) (beneficiary : Address) (kept : SettlementCoordinates opening paid)
    (bounded : paid.gasMeter.phi ≤ opening.gasMeter.phi) :
    VmM m (SelfdestructResult ctx opening) :=
  fun world ↦ ExceptT.mk do
    let queried ← ((liftState (getAccount ctx.currentTarget)).run world).run
    match queried with
    | .error fault => pure (.error fault)
    | .ok (emitterAccount, observed) =>
      let moved ← ((liftState
        (moveEther ctx.currentTarget beneficiary emitterAccount.balance)).run observed).run
      pure (moved.map fun (_, reached) ↦
        (selfdestructComplete opening paid beneficiary emitterAccount.balance
          reached.tx.block.consts.transferTopic
          (reached.tx.obs.createdAccounts.contains ctx.currentTarget) kept bounded, reached))

/-- Erasing the certificate of `certifiedSelfdestructSweep` gives `selfdestructAfterPaid`. -/
private theorem certifiedSelfdestructSweep_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening paid : Frame) (beneficiary : Address)
    (kept : SettlementCoordinates opening paid)
    (bounded : paid.gasMeter.phi ≤ opening.gasMeter.phi) :
    Subtype.val <$> certifiedSelfdestructSweep (m := m) ctx opening paid beneficiary kept bounded =
      selfdestructAfterPaid ctx paid beneficiary := by
  funext world
  apply ExceptT.ext
  change (((Subtype.val <$>
      certifiedSelfdestructSweep ctx opening paid beneficiary kept bounded).run world).run) =
    ((selfdestructAfterPaid ctx paid beneficiary).run world).run
  rw [StateT.run_map, ExceptT.run_map, selfdestructAfterPaid_run]
  dsimp only [StateT.run, ExceptT.run, ExceptT.mk, certifiedSelfdestructSweep]
  rw [map_bind]
  congr 1
  funext queried
  rcases queried with fault | ⟨emitterAccount, observed⟩
  · simp only [map_pure]
    rfl
  · rw [map_bind]
    congr 1
    funext moved
    cases moved <;> simp only [map_pure] <;> rfl

/-- `selfdestructPayAndSweep` with a certified result. `same` says that `frame` has the
meter of `opening`. Each charge keeps the coordinates and does not raise the potential. -/
private def certifiedSelfdestructPay {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter) (beneficiary : Address)
    (execution state : Nat) :
    VmM m (SelfdestructResult ctx opening) :=
  match charged : chargeGas frame.gasMeter execution with
  | .error problem =>
    pure (selfdestructHalt opening frame problem
      (SettlementCoordinates.mk (congrArg GasMeter.stateGasBaseline same)
        (congrArg GasMeter.stateGasCommittedSpill same))
      (Nat.le_of_eq (congrArg GasMeter.phi same)))
  | .ok executionMeter =>
    let stable := sstoreExecutionCharge_coordinates charged
    let executionKept : SettlementCoordinates opening { frame with gasMeter := executionMeter } :=
      SettlementCoordinates.mk (stable.1.trans (congrArg GasMeter.stateGasBaseline same))
        (stable.2.trans (congrArg GasMeter.stateGasCommittedSpill same))
    have executionBound : executionMeter.phi ≤ opening.gasMeter.phi := by
      have debit := chargeGas_phi _ _ _ charged
      rw [same] at debit
      omega
    match stateCharged : chargeStateGas executionMeter state with
    | .error problem => pure (selfdestructHalt opening
        { frame with gasMeter := executionMeter } problem executionKept executionBound)
    | .ok stateMeter =>
      let final := { frame with gasMeter := stateMeter }
      have stableState := sstoreStateCharge_coordinates stateCharged
      have retained : SettlementCoordinates opening final :=
        SettlementCoordinates.mk
          (stableState.1.trans (SettlementCoordinates.baseline executionKept))
          (stableState.2.trans (SettlementCoordinates.committed executionKept))
      have phi : stateMeter.phi = executionMeter.phi := chargeStateGas_phi _ _ _ stateCharged
      certifiedSelfdestructSweep ctx opening final beneficiary retained
        (Nat.le_trans (Nat.le_of_eq phi) executionBound)

/-- Erasing the certificate of `certifiedSelfdestructPay` gives `selfdestructPayAndSweep`. -/
private theorem certifiedSelfdestructPay_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter)
    (beneficiary : Address) (execution state : Nat) :
    Subtype.val <$>
        certifiedSelfdestructPay (m := m) ctx opening frame same beneficiary execution state =
      selfdestructPayAndSweep ctx frame beneficiary execution state := by
  rw [selfdestructPayAndSweep.eq_def]
  dsimp only [certifiedSelfdestructPay]
  split <;> rename_i paid charged <;> (try conv => rhs; rw [charged])
  · simp only [map_pure]
    rfl
  · try dsimp only
    split <;> rename_i result reached <;> (try conv => rhs; rw [reached])
    · simp only [map_pure]
      rfl
    · exact certifiedSelfdestructSweep_erases _ _ _ _ _ _

/-- `selfdestructCompleteQuote` with a certified result. `same` says that `frame` has the
meter of `opening`. -/
private def certifiedSelfdestructQuote {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter) (beneficiary : Address)
    (base writeSeed newAccount : Nat) :
    VmM m (SelfdestructResult ctx opening) := do
  let create ← selfdestructRequiresCreation ctx beneficiary
  let write := if create then ctx.config.costs.accountWrite else writeSeed
  let state := if create then newAccount else 0
  certifiedSelfdestructPay ctx opening frame same beneficiary (base + write) state

/-- Erasing the certificate of `certifiedSelfdestructQuote` gives
`selfdestructCompleteQuote`. -/
private theorem certifiedSelfdestructQuote_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter)
    (beneficiary : Address) (base writeSeed newAccount : Nat) :
    Subtype.val <$> certifiedSelfdestructQuote (m := m) ctx opening frame same beneficiary
        base writeSeed newAccount =
      selfdestructCompleteQuote ctx frame beneficiary base writeSeed newAccount := by
  rw [selfdestructCompleteQuote.eq_def]
  simp only [certifiedSelfdestructQuote, map_bind]
  congr 1
  funext create
  exact certifiedSelfdestructPay_erases _ _ _ _ _ _ _

/-- `selfdestructAfterPop` with a certified result. `same` says that `frame` has the meter
of `opening`. -/
private def certifiedSelfdestructAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter) (beneficiary : Address)
    (writeSeed newAccount : Nat) :
    VmM m (SelfdestructResult ctx opening) :=
  let cold := !frame.accessedAddresses.contains beneficiary
  let amount := ctx.config.costs.opcodeSelfDestructBase +
    if cold then ctx.config.costs.coldAccountAccess else 0
  match checkGas frame.gasMeter amount with
  | .error problem =>
    pure (selfdestructHalt opening frame problem
      (SettlementCoordinates.mk (congrArg GasMeter.stateGasBaseline same)
        (congrArg GasMeter.stateGasCommittedSpill same))
      (Nat.le_of_eq (congrArg GasMeter.phi same)))
  | .ok () =>
    if cold then
      certifiedSelfdestructQuote ctx opening
        {frame with accessedAddresses := frame.accessedAddresses.insert beneficiary}
        same beneficiary amount writeSeed newAccount
    else certifiedSelfdestructQuote ctx opening frame same beneficiary amount writeSeed newAccount

/-- Erasing the certificate of `certifiedSelfdestructAfterPop` gives
`selfdestructAfterPop`. -/
private theorem certifiedSelfdestructAfterPop_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening frame : Frame) (same : frame.gasMeter = opening.gasMeter)
    (beneficiary : Address) (writeSeed newAccount : Nat) :
    Subtype.val <$> certifiedSelfdestructAfterPop (m := m) ctx opening frame same beneficiary
        writeSeed newAccount =
      selfdestructAfterPop ctx frame beneficiary writeSeed newAccount := by
  rw [selfdestructAfterPop.eq_def]
  dsimp only [certifiedSelfdestructAfterPop]
  split
  · simp only [map_pure]
    rfl
  · cases reached : frame.accessedAddresses.contains beneficiary
    · simp only [Bool.not_false, ite_true]
      exact certifiedSelfdestructQuote_erases _ _ _ _ _ _ _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact certifiedSelfdestructQuote_erases _ _ _ _ _ _ _ _

/-- The certified SELFDESTRUCT producer. It follows `selfdestructModel` and certifies each
halt and the stop with the meter coordinates and the terminal potential bound. -/
private def certifySelfdestruct {m : Type → Type} [Monad m] (ctx : FrameCtx) (opening : Frame) :
    VmM m (SelfdestructResult ctx opening) :=
  if ctx.isStatic then
    pure (selfdestructHalt opening opening .writeInStaticContext (SettlementCoordinates.mk rfl rfl)
      (Nat.le_refl _))
  else
    match opening.stack.pop with
    | .error problem =>
      pure (selfdestructHalt opening opening problem (SettlementCoordinates.mk rfl rfl)
        (Nat.le_refl _))
    | .ok (operand, stack) =>
      certifiedSelfdestructAfterPop ctx opening { opening with stack } rfl
        (Address.ofU256Masked operand) ctx.config.costs.zero ctx.config.stateCosts.newAccount

/-- Erasing the certificate of `certifySelfdestruct` gives `selfdestruct`. -/
private theorem certifySelfdestruct_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> certifySelfdestruct (m := m) ctx opening = selfdestruct ctx opening := by
  rw [selfdestruct_eq_model, selfdestructModel.eq_def]
  unfold certifySelfdestruct
  split
  · simp only [map_pure]
    rfl
  · split
    · simp only [map_pure]
      rfl
    · exact certifiedSelfdestructAfterPop_erases _ _ _ _ _ _ _

/-- At `Id`, every result that `selfdestruct` returns is a stop or halt whose meter
potential is at most that of `opening`. -/
private theorem selfdestruct_returned_terminalPotential (ctx : FrameCtx) (opening : Frame)
    (world reached : VmWorld Id) (result : StepResult ctx)
    (ran : ((selfdestruct ctx opening).run world).run = .ok (result, reached)) :
    selfdestructTerminalPotential opening result := by
  rw [← certifySelfdestruct_erases] at ran
  simp only [StateT.run_map, ExceptT.run_map] at ran
  cases checked : ((certifySelfdestruct (m := Id) ctx opening).run world).run with
  | error fault =>
    rw [checked] at ran
    change Except.error fault = Except.ok (result, reached) at ran
    contradiction
  | ok pair =>
    rcases pair with ⟨packed, next⟩
    rw [checked] at ran
    change Except.ok (packed.val, next) = Except.ok (result, reached) at ran
    have observed : packed.val = result := congrArg Prod.fst (Except.ok.inj ran)
    rw [← observed]
    exact packed.property.2

/-- Keep the `OpcodeCoordinates` certificate of a SELFDESTRUCT result and drop its
terminal potential bound. -/
private def attachSelfdestruct {ctx : FrameCtx} {opening : Frame}
    (returned : SelfdestructResult ctx opening) :
    {result : StepResult ctx // OpcodeCoordinates opening result} :=
  ⟨returned.val, returned.property.1⟩

/-- Select `certifySelfdestruct` without its potential bound for SELFDESTRUCT, and defer
every other opcode to `memoryWordOverrides`. -/
private def selfdestructOverrides {m : Type → Type} [Monad m] [KeccakQuery m] :
    PartialCertifiedInstruction m
  | .selfdestruct, ctx, opening => some (attachSelfdestruct <$> certifySelfdestruct ctx opening)
  | op, ctx, opening => memoryWordOverrides op ctx opening

/-- `selfdestructOverrides` selects exactly the opcodes that `memoryWordOverrides` selects
and the byte 0xff. -/
private theorem selfdestructOverrideDomain {m : Type → Type} [Monad m] [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame) :
    ((selfdestructOverrides : PartialCertifiedInstruction m) op ctx opening).isSome =
      (((memoryWordOverrides : PartialCertifiedInstruction m) op ctx opening).isSome ||
        op.toByte == 0xff) := by
  cases op <;> rfl

/-- Erasing the certificate of any action that `selfdestructOverrides` selects gives
`opImplementation`. -/
private theorem selfdestructOverrides_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m]
    (op : Ops) (ctx : FrameCtx) (opening : Frame)
    (action : VmM m {result : StepResult ctx // OpcodeCoordinates opening result})
    (found : selfdestructOverrides op ctx opening = some action) :
    Subtype.val <$> action = opImplementation op ctx opening := by
  cases op <;> try exact memoryWordOverrides_erases _ _ _ _ found
  simp only [selfdestructOverrides, Option.some.injEq] at found
  subst action
  change Subtype.val <$> (attachSelfdestruct <$> certifySelfdestruct ctx opening) =
    selfdestruct ctx opening
  rw [Functor.map_map]
  exact certifySelfdestruct_erases ctx opening

/-- The certified fetch that tries `selfdestructOverrides` before the supplied fallback. -/
private abbrev selfdestructFetch {m : Type → Type} [Monad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m) :=
  fetchCertifiedOpcode (overrideCertifiedInstruction selfdestructOverrides fallback)

/-- If the fallback erases to `opImplementation` on every opcode that
`selfdestructOverrides` leaves unselected, the erased `selfdestructFetch` is `step`. -/
private theorem selfdestructFetchErases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (fallback : CertifiedInstruction m)
    (otherwise : ∀ op ctx opening,
      (selfdestructOverrides : PartialCertifiedInstruction m) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) :
    eraseOpcode <$> selfdestructFetch fallback ctx opening = step ctx opening :=
  fetchCertifiedOpcode_erases _
    (overrideCertifiedInstruction_erases _ _ selfdestructOverrides_erases otherwise) ctx opening

/-- Under the same fallback premise in `StateM`, running `step` gives the erased result of
`selfdestructFetch` with the same reached world and outer cache. -/
private theorem selfdestructFetchStateM {σ : Type} [KeccakQuery (StateM σ)]
    (fallback : CertifiedInstruction (StateM σ))
    (otherwise : ∀ op ctx opening,
      (selfdestructOverrides : PartialCertifiedInstruction (StateM σ)) op ctx opening = none →
      Subtype.val <$> fallback op ctx opening = opImplementation op ctx opening)
    (ctx : FrameCtx) (opening : Frame) (world : VmWorld (StateM σ)) (cache : σ) :
    (((step ctx opening).run world).run).run cache =
      let (reply, reachedCache) :=
        ((((selfdestructFetch fallback ctx opening).run world).run).run cache)
      (reply.map fun (result, reachedWorld) ↦ (eraseOpcode result, reachedWorld),
        reachedCache) := by
  have same := (congrArg (fun action : VmM (StateM σ) (StepResult ctx) ↦
    (((action.run world).run).run cache))
    (selfdestructFetchErases fallback otherwise ctx opening)).symm
  simp only [StateT.run_map, ExceptT.run_map] at same
  cases reached : ((((selfdestructFetch fallback ctx opening).run world).run).run cache) with
  | mk reply outside =>
    rw [reached] at same
    exact same

/-- Control helper: a KECCAK query that returns the empty code hash. -/
private local instance : KeccakQuery Probe where
  keccak _ := pure HashConsts.literals.emptyCodeHash

#guard (selectedMcopyBytes selfdestructOverrides).length == 141
#guard (selectedMcopyBytes selfdestructOverrides).filter (· != 0xff) ==
  selectedMcopyBytes memoryWordOverrides

end CertifiedSelfdestruct

end STFSpec.Vm.Runner.Internal
