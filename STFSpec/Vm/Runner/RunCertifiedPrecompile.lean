/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.TransactionSnapshot
import STFSpec.Vm.Core.StateLift
import STFSpec.Vm.Runner.RunPrecompile

/-!
# Q138 precompile adapter

Library `EthVmRunner`. Run an already selected entry and settle its result.
Message entry and dispatch supply the selected hit and rollback snapshot.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` R-LOOP-3 and §7.
-/

namespace STFSpec.Vm.Runner.Internal
open STFSpec.Base STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

/-- The returned frame and the local facts needed at a top or non-top return. -/
structure CertifiedPrecompileResult (entry : Frame) where
  /-- Complete frame result, with output independent of frame return data. -/
  result : FrameResult
  /-- The baseline is the entry baseline. -/
  baseline : result.frame.gasMeter.stateGasBaseline = entry.gasMeter.stateGasBaseline
  /-- Committed spill is the entry committed spill. -/
  committed : result.frame.gasMeter.stateGasCommittedSpill = entry.gasMeter.stateGasCommittedSpill
  /-- Potential does not increase. -/
  within : result.frame.gasMeter.phi ≤ entry.gasMeter.phi
  /-- Failure resets pending spill, refund and the reservoir. -/
  failedReset : if result.error.isSome then
    result.frame.gasMeter.stateGasSpilled = 0 ∧ result.frame.gasMeter.refundCounter = 0 ∧
      result.frame.gasMeter.stateGasLeft = result.frame.gasMeter.stateGasBaseline else True

/-- Produce the existing F11 return from the non-top entry's committed-spill proof. -/
def CertifiedPrecompileResult.toNonTop {f : Frame} (returned : CertifiedPrecompileResult f)
    (zero : f.gasMeter.stateGasCommittedSpill = 0) :
    {r : FrameResult // ChildSettled r.frame r.error.isSome} :=
  ⟨returned.result, returned.committed.trans zero, returned.failedReset⟩

/-- Transport the opening grant bound independently of F11 settlement. -/
theorem CertifiedPrecompileResult.returned_le_grant {f : Frame}
    (returned : CertifiedPrecompileResult f) (grant : Nat) (opening : f.gasMeter.phi ≤ grant) :
    returned.result.frame.gasMeter.phi ≤ grant :=
  Nat.le_trans returned.within opening

private def haltedFrame (f : Frame) (cause : ExceptionalHalt) : FrameResult :=
  let restored := restoreStateGas f.gasMeter
  let forfeited := forfeitRemainingGas restored (restoreStateGas_post f.gasMeter).1
  ⟨{f with gasMeter := forfeited}, Bytes.empty, some (.halt cause)⟩

private def certifyResult (f : Frame) : PrecompileResult → CertifiedPrecompileResult f
  | .ok reported output =>
    let paid : GasMeter := {f.gasMeter with gasLeft := min reported.gasLeft f.gasMeter.gasLeft}
    have within : paid.phi ≤ f.gasMeter.phi :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.min_le_right _ _) _) _
    ⟨⟨{f with gasMeter := paid}, output, none⟩, rfl, rfl, within, trivial⟩
  | .halt cause =>
    ⟨haltedFrame f cause, rfl, rfl, by
      simp [haltedFrame, forfeitRemainingGas, restoreStateGas, GasMeter.phi],
      restoreStateGas_post f.gasMeter⟩

private def rawFrame (f : Frame) : PrecompileResult → FrameResult
  | .ok paid output => ⟨{f with gasMeter := paid}, output, none⟩
  | .halt cause => haltedFrame f cause

private theorem erase_certifyResult (f : Frame) (raw : PrecompileResult)
    (ok : MeterOk f.gasMeter raw) : (certifyResult f raw).result = rawFrame f raw := by
  cases raw with
  | halt => rfl
  | ok meter data =>
    obtain ⟨within, sameFields⟩ := ok
    change FrameResult.mk {f with gasMeter := {f.gasMeter with
      gasLeft := min meter.gasLeft f.gasMeter.gasLeft}} data none =
      FrameResult.mk {f with gasMeter := meter} data none
    rw [Nat.min_eq_left within, ← sameFields]

private theorem runPrecompile_bind {m : Type → Type} [Monad m]
    (p : PrecompileFn m) (f : Frame) (input : Bytes) :
    runPrecompile p f input = (p input f.gasMeter >>= fun answer => pure (rawFrame f answer)) := by
  unfold runPrecompile
  apply congrArg (fun next => p input f.gasMeter >>= next)
  funext answer
  cases answer <;> rfl

private def finish {m : Type → Type} [Monad m] {α : Type}
    (answer : α) (failed : Bool) (saved : TxRevertible) (world : VmWorld m) :
    m (Except VmFault (α × VmWorld m)) := do
  if failed then
    let restored ← ((liftState (m := m) (restoreTxState saved)).run world).run
    pure (restored.map fun returned => (answer, returned.2))
  else pure (.ok (answer, world))

private theorem finish_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (answer : α) (failed : Bool) (saved : TxRevertible) (world : VmWorld m) :
    finish answer failed saved world =
      pure (Except.ok (answer, if failed then {world with tx.rev := saved} else world)) := by
  cases failed with
  | false => rfl
  | true =>
    have restored : ((restoreTxState saved).run world.tx).run =
        pure (.ok ((), {world.tx with rev := saved})) := rfl
    simp only [finish, ite_true, liftState_run, restored, pure_bind, Except.map]

/-- Run the selected entry once on the input and entry meter. Reconstruct the
success meter and keep the output. On halt restore the supplied snapshot and
settle gas, retaining the original cause. EELS `vm/interpreter.py:432–436,467–468`. -/
def runCertifiedPrecompile {m : Type → Type} [Monad m] (table : PrecompileTable m)
    (address : Address) (p : PrecompileFn m) (_ : table.lookup address = some p)
    (f : Frame) (input : Bytes) (saved : TxRevertible) : VmM m (CertifiedPrecompileResult f) :=
  fun world => ExceptT.mk do
    let reported ← p input f.gasMeter
    let returned := certifyResult f reported
    finish returned returned.result.error.isSome saved world

/-- Under lawful sequencing, erase to the complete raw action followed by the
same lifted restore on halt. The lookup witness is used only in the proof. -/
theorem runCertifiedPrecompile_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (table : PrecompileTable m) (address : Address) (p : PrecompileFn m)
    (hit : table.lookup address = some p) (f : Frame) (input : Bytes)
    (saved : TxRevertible) (world : VmWorld m) :
    (fun r : Except VmFault (CertifiedPrecompileResult f × VmWorld m) =>
      r.map fun v => (v.1.result, v.2)) <$>
        ((runCertifiedPrecompile table address p hit f input saved).run world).run = (do
      let answer ← runPrecompile p f input
      if answer.error.isSome then
        let restored ← ((liftState (m := m) (restoreTxState saved)).run world).run
        pure (restored.map fun returned => (answer, returned.2))
      else pure (.ok (answer, world))) := by
  obtain ⟨certified, erased⟩ := table.meter_law address p input f.gasMeter hit
  change _ <$> (p input f.gasMeter >>= _) = (runPrecompile p f input >>=
    fun answer => finish answer answer.error.isSome saved world)
  simp only [runPrecompile_bind, ← erased, map_eq_pure_bind, bind_assoc, pure_bind]
  apply congrArg (fun next => certified >>= next)
  funext r
  simp only [finish_eq, pure_bind, Except.map, erase_certifyResult f r.val r.property]

end STFSpec.Vm.Runner.Internal
