/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Core.Jumpdest
import STFSpec.Vm.Runner.Environment
import STFSpec.Vm.Runner.MessageEntry
import STFSpec.Vm.Runner.RunCertifiedPrecompile

/-!
# Private message dispatch

Library `EthVmRunner`. Select a local precompile handoff after message entry.
Ordinary execution and the composed caller are not supplied here.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` R-CALL-3 and §7.
-/

namespace STFSpec.Vm.Runner.Internal
open STFSpec.Base STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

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

private theorem disabled_hit_no_action {m : Type → Type} [Monad m] (env : RunnerEnv m) (ctx : FrameCtx)
    (f : Frame) (snap : TxRevertible) (a : Address) (p : PrecompileFn m)
    (code : ctx.codeAddress = some a) (hit : env.precompiles.lookup a = some p)
    (disabled : ctx.disablePrecompiles = true) :
    dispatchPrepared env ctx f snap = pure .disabled := by
  simp only [dispatchPrepared, code, disabled]
  split <;> simp_all

private theorem enabled_hit_actual {m : Type → Type} [Monad m] (env : RunnerEnv m) (ctx : FrameCtx)
    (f : Frame) (snap : TxRevertible) (a : Address) (p : PrecompileFn m)
    (code : ctx.codeAddress = some a) (hit : env.precompiles.lookup a = some p)
    (enabled : ctx.disablePrecompiles = false) :
    dispatchPrepared env ctx f snap =
      MessageBranch.ran <$> runCertifiedPrecompile env.precompiles a p hit f ctx.callData snap := by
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
    (prepared : ((prepareMessageTransfer ctx entry).run world).run = pure (.ok ((f, snapshot), reached))) :
    ((prepareAndDispatch env ctx entry).run world).run =
      (fun result : Except VmFault (MessageBranch f × VmWorld m) =>
        result.map (fun v => (⟨f, v.1⟩, v.2))) <$>
        ((dispatchPrepared env ctx f snapshot).run reached).run := by
  unfold prepareAndDispatch
  rw [StateT.run_bind, ExceptT.run_bind, prepared, pure_bind]
  simp only [StateT.run_bind, ExceptT.run_bind, StateT.run_pure, ExceptT.run_pure, map_eq_pure_bind]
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
    (env : RunnerEnv m) (ctx : FrameCtx) (f : Frame) (snapshot : TxRevertible) (world : VmWorld m) :
    (fun r : Except VmFault (MessageBranch f × VmWorld m) => r.map fun v => (v.1.erase, v.2)) <$>
      ((dispatchPrepared env ctx f snapshot).run world).run = rawDispatch env ctx f snapshot world := by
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
      ((prepareAndDispatch env ctx entry).run world).run = rawPrepareAndDispatch env ctx entry world := by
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
    (prepared : ((prepareMessageTransfer ctx entry).run world).run = pure (.ok ((f, saved), reached)))
    (absent : ctx.codeAddress = none) :
    ((prepareAndDispatch env ctx entry).run world).run =
      pure (.ok ((⟨f, .loop saved⟩ : Sigma MessageBranch), reached)) := by
  rw [reached_transfer_dispatch env ctx entry f world reached saved prepared,
    absent_code env ctx f saved absent]
  simp only [StateT.run_pure, ExceptT.run_pure, map_pure, Except.map]

private theorem reached_miss_keeps_snapshot {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : RunnerEnv m) (ctx : FrameCtx) (entry f : Frame) (world reached : VmWorld m)
    (saved : TxRevertible)
    (prepared : ((prepareMessageTransfer ctx entry).run world).run = pure (.ok ((f, saved), reached)))
    (address : Address) (code : ctx.codeAddress = some address)
    (miss : env.precompiles.lookup address = none) :
    ((prepareAndDispatch env ctx entry).run world).run =
      pure (.ok ((⟨f, .loop saved⟩ : Sigma MessageBranch), reached)) := by
  rw [reached_transfer_dispatch env ctx entry f world reached saved prepared,
    miss_keeps_loop env ctx f saved address code miss]
  simp only [StateT.run_pure, ExceptT.run_pure, map_pure, Except.map]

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

private def testContext (cfg : VmConfig) (selected : Option Address) (disabled : Bool) : FrameCtx :=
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

end Controls

end STFSpec.Vm.Runner.Internal
