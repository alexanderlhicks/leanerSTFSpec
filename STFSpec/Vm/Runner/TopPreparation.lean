/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.TransactionSnapshot
import STFSpec.Vm.Core.StateLift
import STFSpec.Vm.Runner.CreateEvm
import STFSpec.Vm.Runner.Output

/-!
# Top-level transaction preparation and typed halt

Library `EthVmRunner`. Form the entry meter, save the transaction writes,
and run `createEvm`. On a typed preparation halt, restore the saved writes
and return the entry paid-write set (Q137).
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§2.1, 3 and 7.
-/

namespace STFSpec.Vm.Runner.Internal
open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core

private def entryMeter (te : TransactionEnvironment) : GasMeter :=
  ⟨te.executionGasGrant,te.stateGasReservoir,te.stateGasReservoir,0,0,0⟩

private def haltMeter (te : TransactionEnvironment) : GasMeter :=
  let entry := entryMeter te
  let restored := restoreStateGasToEntry entry te.stateGasReservoir (Nat.le_refl _) rfl
  forfeitRemainingGas restored
    (restoreStateGasToEntry_post entry te.stateGasReservoir (Nat.le_refl _) rfl).1

private theorem haltMeter_eq (te : TransactionEnvironment) :
    haltMeter te = ⟨0,te.stateGasReservoir,te.stateGasReservoir,0,0,0⟩ := rfl

private def haltOutput (te : TransactionEnvironment) (err : ExceptionalHalt) : TransactionOutput :=
  let g := haltMeter te
  have within : g.stateGasBaseline ≤ te.stateGasReservoir := by
    change (haltMeter te).stateGasBaseline ≤ te.stateGasReservoir
    rw [haltMeter_eq]
    exact Nat.le_refl _
  ⟨g.gasLeft,g.refundCounter.toNat,.empty,∅,some (.halt err),Bytes.empty,
    g.stateGasLeft,txStateGasUsed g te.stateGasReservoir within⟩

private theorem haltOutput_eq (te : TransactionEnvironment) (err : ExceptionalHalt) :
    haltOutput te err = ⟨0,0,.empty,∅,some (.halt err),Bytes.empty,te.stateGasReservoir,0⟩ := by
  simp [haltOutput,txStateGasUsed_eq,haltMeter_eq]

/-- Prepare one top frame or return the settled typed preparation halt.
A VM fault remains in the outer channel. Only the typed halt restores the
saved writes and returns the entry set. A prepared frame keeps its reached set.
Pinned EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:261–288`. -/
def prepareTopLevel {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment) (paid : AddrSet) :
    VmM m (Except (TransactionOutput × AddrSet) (FrameCtx × Frame × AddrSet)) := do
  let entry : VmWorld m ← get
  let saved := copyTxState entry.tx
  match ← createEvm env be te paid (entryMeter te) (fun _ ↦ Nat.le_refl _) with
  | .error err =>
    liftState (restoreTxState saved)
    pure (.error (haltOutput te err,paid))
  | .ok prepared => pure (.ok prepared)

/-- The complete preparation routing for a lawful base monad.
The observation runs `createEvm` once. The typed halt restores only the saved
writes. Either other result retains its exact payload and available world. -/
theorem prepareTopLevel_run {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment) (paid : AddrSet)
    (entry : VmWorld m) :
    ((prepareTopLevel env be te paid).run entry).run = (do
      match ← ((createEvm env be te paid
        ⟨te.executionGasGrant,te.stateGasReservoir,te.stateGasReservoir,0,0,0⟩
        (fun _ ↦ Nat.le_refl _)).run entry).run with
      | .error fault => pure (.error fault)
      | .ok (.error err,reached) =>
        pure (.ok (.error
          (⟨0,0,.empty,∅,some (.halt err),Bytes.empty,te.stateGasReservoir,0⟩,paid),
          {reached with tx.rev := copyTxState entry.tx}))
      | .ok (.ok prepared,reached) => pure (.ok (.ok prepared,reached))) := by
  simp only [prepareTopLevel,StateT.run_bind,ExceptT.run_bind,StateT.run_get,pure_bind]
  congr 1
  funext observed
  rcases observed with fault | ⟨result,reached⟩
  · rfl
  · cases result
    case error err =>
      have restored : ((restoreTxState (copyTxState entry.tx)).run reached.tx).run =
          pure (.ok ((),{reached.tx with rev := copyTxState entry.tx})) := rfl
      simp only [StateT.run_bind,ExceptT.run_bind,liftState_run,restored,pure_bind,
        StateT.run_pure,ExceptT.run_pure,haltOutput_eq]
    case ok prepared => rfl

/-- The successful concrete checked preparation bounds the prepared frame's state
gas baseline by the transaction reservoir.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:261–288` at the pin. -/
theorem prepareTopLevel_stateGasBaseline_le_of_success (env : RunnerEnv Id)
    (be : BlockEnvironment) (te : TransactionEnvironment) (paid returned : AddrSet)
    (world reached : VmWorld Id)
    (ctx : FrameCtx) (frame : Frame)
    (success : ((prepareTopLevel env be te paid).run world).run =
      .ok (.ok (ctx, frame, returned), reached)) :
    frame.gasMeter.stateGasBaseline ≤ te.stateGasReservoir := by
  rw [prepareTopLevel_run] at success
  let initial : GasMeter :=
    ⟨te.executionGasGrant, te.stateGasReservoir, te.stateGasReservoir, 0, 0, 0⟩
  have fits (_ : te.authorizations.isEmpty = false) :
      initial.stateGasLeft ≤ initial.stateGasBaseline :=
    Nat.le_refl _
  cases prepared : ((createEvm env be te paid initial fits).run world).run with
  | error fault =>
    rw [prepared] at success
    cases success
  | ok pair =>
    rcases pair with ⟨result, post⟩
    cases result with
    | error halt =>
      rw [prepared] at success
      cases success
    | ok preparedFrame =>
      rw [prepared] at success
      cases success
      exact createEvm_stateGasBaseline_le_of_success env be te paid returned initial fits
        world reached ctx frame prepared


private theorem mapBindErase {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β γ δ : Type} (eraseInput : α → β) (eraseOutput : γ → δ)
    (first : m α) (original : m β) (next : α → m γ) (finish : β → m δ)
    (erases : eraseInput <$> first = original)
    (continues : ∀ value, eraseOutput <$> next value = finish (eraseInput value)) :
    eraseOutput <$> (first >>= next) = (original >>= finish) := by
  rw [map_bind, ← erases, bind_map_left]
  simp only [continues]

def prepareTopLevelBounded {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment) (paid : AddrSet) :
    VmM m (Except (TransactionOutput × AddrSet) (BoundTopFrame env.vm te te.stateGasReservoir te.executionGasGrant)) := do
  let entry : VmWorld m ← get
  let saved := copyTxState entry.tx
  match ← createEvmBounded env be te paid (entryMeter te) (fun _ => Nat.le_refl _) with
  | .error err =>
    liftState (restoreTxState saved)
    pure (.error (haltOutput te err, paid))
  | .ok prepared => pure (.ok prepared)

theorem prepareTopLevelBounded_erases {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment) (paid : AddrSet) :
    Except.map Subtype.val <$> prepareTopLevelBounded env be te paid = prepareTopLevel env be te paid := by
  unfold prepareTopLevelBounded prepareTopLevel
  rw [map_bind]
  apply congrArg (fun next => (get : VmM m (VmWorld m)) >>= next)
  funext entry
  apply mapBindErase (Except.map Subtype.val) (Except.map Subtype.val)
  · exact createEvmBounded_erases env be te paid (entryMeter te) (fun _ => Nat.le_refl _)
  · intro result
    cases result <;> simp only [Except.map, map_bind, map_pure] <;> rfl



end STFSpec.Vm.Runner.Internal
