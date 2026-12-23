/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.AccountExists
import STFSpec.State.AccountScalars
import STFSpec.State.Code
import STFSpec.State.PreStateAccount
import STFSpec.State.SetCode
import STFSpec.Vm.Core.GasMeter
import STFSpec.Vm.Runner.ValidateAuthorization

/-!
# Authorization fold

Library `EthVmRunner`. Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` R-AUTH-3 and F12.
-/

namespace STFSpec.Vm.Runner

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

/-- The EIP-7702 destination that clears delegation.
EELS `src/ethereum/forks/amsterdam/vm/eoa_delegation.py:39`. -/
def NULL_ADDRESS : Address := Address.ofNat 0

private def retainedMeter (entry current : GasMeter) : Prop :=
  current.stateGasBaseline = entry.stateGasBaseline ∧
    current.refundCounter = entry.refundCounter ∧ current.stateGasLeft ≤ entry.stateGasLeft ∧
      current.phi ≤ entry.phi

private abbrev Meter (entry : GasMeter) := {current : GasMeter // retainedMeter entry current}

private theorem chargeGas_retains (before after : GasMeter) (price : Nat)
    (charged : chargeGas before price = .ok after) : retainedMeter before after := by
  have potential : after.phi ≤ before.phi := by
    have equation := chargeGas_phi _ _ _ charged
    omega
  unfold chargeGas at charged
  split at charged
  · cases charged
  · cases charged
    exact ⟨rfl, rfl, Nat.le_refl _, potential⟩

private theorem chargeStateGas_retains (before after : GasMeter) (price : Nat)
    (charged : chargeStateGas before price = .ok after) : retainedMeter before after := by
  have potential := Nat.le_of_eq (chargeStateGas_phi _ _ _ charged)
  unfold chargeStateGas at charged
  split at charged
  · cases charged
    exact ⟨rfl, rfl, Nat.sub_le _ _, potential⟩
  · split at charged
    · cases charged
      exact ⟨rfl, rfl, Nat.zero_le _, potential⟩
    · cases charged

private structure Progress (entry : GasMeter) where
  warm : AddrSet
  paidWrites : AddrSet
  delegationSetFor : AddrSet
  meter : Meter entry

private abbrev AuthorizationM (m : Type → Type) := ExceptT ExceptionalHalt (VmM m)

private def charge {m : Type → Type} [Monad m] {entry : GasMeter} (current : Meter entry)
    (pay : GasMeter → Except ExceptionalHalt GasMeter)
    (retained : ∀ before after, pay before = .ok after → retainedMeter before after) :
    AuthorizationM m (Meter entry) :=
  ExceptT.mk (pure (match charged : pay current.val with
    | .error fault => .error fault
    | .ok after =>
      let step := retained current.val after charged
      .ok ⟨after, step.1.trans current.property.1, step.2.1.trans current.property.2.1,
        Nat.le_trans step.2.2.1 current.property.2.2.1,
        Nat.le_trans step.2.2.2 current.property.2.2.2⟩))

private def chargeState {m : Type → Type} [Monad m] {entry : GasMeter}
    (meter : Meter entry) (price : Nat) : AuthorizationM m (Meter entry) :=
  charge meter (chargeStateGas · price) (fun before after => chargeStateGas_retains before after price)

private def chargeExecution {m : Type → Type} [Monad m] {entry : GasMeter}
    (meter : Meter entry) (price : Nat) : AuthorizationM m (Meter entry) :=
  charge meter (chargeGas · price) (fun before after => chargeGas_retains before after price)

private def applyAuthorization {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) {entry : GasMeter}
    (prior : Progress entry) (auth : Authorization) : AuthorizationM m (Progress entry) := do
  let (selected, warm) ← ExceptT.lift (validateAuthorization env be prior.warm auth)
  let some authority := selected | return { prior with warm }
  let existsNow ← ExceptT.lift (liftState (accountExists authority))
  let meter ← if existsNow then pure prior.meter
    else chargeState prior.meter env.vm.stateCosts.newAccount
  let (meter, paidWrites) ← if authority ∈ prior.paidWrites then pure (meter, prior.paidWrites) else do
    let paidMeter ← chargeExecution meter env.vm.costs.accountWrite
    pure (paidMeter, prior.paidWrites.insert authority)
  let old ← ExceptT.lift (liftState (getPreStateAccount authority))
  let oldCode ← ExceptT.lift (liftState (getCode old.codeHash))
  let delegatedBefore := isValidDelegation (Bytes.ofByteArray oldCode)
  let (meter, delegationSetFor, code) ← if auth.address = NULL_ADDRESS then
    pure (meter, prior.delegationSetFor, Bytes.empty)
  else do
    let meter ← if !delegatedBefore && !decide (authority ∈ prior.delegationSetFor) then
      chargeState meter env.vm.stateCosts.authBase else pure meter
    pure (meter, prior.delegationSetFor.insert authority, EOA_DELEGATION_MARKER ++ auth.address.toBytes)
  let codeHash ← KeccakQuery.keccak code.toByteArray
  ExceptT.lift (liftState (setCode authority code.toByteArray codeHash))
  ExceptT.lift (liftState (incrementNonce authority))
  return ⟨warm, paidWrites, delegationSetFor, meter⟩

private def finish {g : GasMeter} (result : Progress g) :
    AddrSet × AddrSet × {g' : GasMeter //
      g.stateGasLeft ≤ g.stateGasBaseline → g'.stateGasLeft ≤ g'.stateGasBaseline} :=
  ⟨result.warm, result.paidWrites, ⟨result.meter.val, fun bound =>
    result.meter.property.1.symm ▸ (Nat.le_trans result.meter.property.2.2.1 bound)⟩⟩

/-- Apply authorizations in order and return the resulting meter with its conditional state-gas bound.
EELS `src/ethereum/forks/amsterdam/vm/eoa_delegation.py:231–321`. -/
def setDelegation {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter) :
    VmM m (Except ExceptionalHalt (AddrSet × AddrSet × {g' : GasMeter //
      g.stateGasLeft ≤ g.stateGasBaseline → g'.stateGasLeft ≤ g'.stateGasBaseline})) :=
  if te.isCreate then throw .authorizationInCreation
  else
    let entry : Progress g := ⟨∅, paidWrites, ∅, ⟨g, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩
    (fun result => result.map finish) <$> (te.authorizations.foldlM (applyAuthorization env be) entry).run

namespace Internal

/-- A successful `Id` authorization fold leaves its reservoir at most the entry reservoir.
EELS `src/ethereum/forks/amsterdam/vm/eoa_delegation.py:286–321` at the pin. -/
theorem setDelegation_stateGasLeft_le_of_success (env : RunnerEnv Id) (be : BlockEnvironment)
    (te : TransactionEnvironment) (entryPaid authorities reachedPaid : AddrSet) (meter : GasMeter)
    (world reached : VmWorld Id)
    (after : {g : GasMeter //
      meter.stateGasLeft ≤ meter.stateGasBaseline → g.stateGasLeft ≤ g.stateGasBaseline})
    (success : ((setDelegation env be te entryPaid meter).run world).run =
      .ok (.ok (authorities, reachedPaid, after), reached)) :
    after.val.stateGasLeft ≤ meter.stateGasLeft := by
  have runMap {α β : Type} (action : VmM Id α) (f : α → β) (initial : VmWorld Id) :
      ((f <$> action).run initial).run =
        match (action.run initial).run with
        | .error fault => .error fault
        | .ok (result, post) => .ok (f result, post) := by
    simp only [StateT.run_map, ExceptT.run_map]
    cases (action.run initial).run <;> rfl
  unfold setDelegation at success
  split at success
  · cases success
  · rw [runMap] at success
    split at success
    · cases success
    · rename_i result post evaluated
      cases result with
      | error halt =>
        cases success
      | ok progress =>
        have reservoir := progress.meter.property.2.2.1
        simp only [Except.map] at success
        cases success
        exact reservoir

/-- Apply the ordered authorization fold and retain its reservoir and potential
bounds. EELS `src/ethereum/forks/amsterdam/vm/eoa_delegation.py:231–321` at the
pin. -/
def setDelegationWith {m : Type → Type} [Monad m] [KeccakQuery m] {α : Type}
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter)
    (complete : AddrSet → AddrSet → (reached : GasMeter) →
      (g.stateGasLeft ≤ g.stateGasBaseline → reached.stateGasLeft ≤ reached.stateGasBaseline) →
      reached.stateGasLeft ≤ g.stateGasLeft → reached.phi ≤ g.phi → α) :
    VmM m (Except ExceptionalHalt α) :=
  if te.isCreate then throw .authorizationInCreation
  else
    let entry : Progress g := ⟨∅, paidWrites, ∅, ⟨g, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩⟩
    (fun result ↦ result.map fun next ↦
      let checked := finish next
      complete checked.1 checked.2.1 checked.2.2.val checked.2.2.property next.meter.property.2.2.1
        next.meter.property.2.2.2) <$>
      (te.authorizations.foldlM (applyAuthorization env be) entry).run

/-- Mapping over `setDelegationWith` composes the projection into its
continuation. -/
theorem setDelegationWith_map {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    {α β : Type} (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter)
    (complete : AddrSet → AddrSet → (reached : GasMeter) →
      (g.stateGasLeft ≤ g.stateGasBaseline → reached.stateGasLeft ≤ reached.stateGasBaseline) →
      reached.stateGasLeft ≤ g.stateGasLeft → reached.phi ≤ g.phi → α) (project : α → β) :
    Except.map project <$> setDelegationWith env be te paidWrites g complete =
      setDelegationWith env be te paidWrites g
        (fun authorities paid reached right left potential ↦
          project (complete authorities paid reached right left potential)) := by
  unfold setDelegationWith
  split
  · apply StateT.ext
    intro world
    rw [StateT.run_map]
    change (fun (result : Except ExceptionalHalt α × VmWorld m) ↦
      (result.1.map project, result.2)) <$>
        ((throw VmFault.authorizationInCreation : ExceptT VmFault m (Except ExceptionalHalt α)) >>=
          fun value ↦ pure (value, world)) =
        ((throw VmFault.authorizationInCreation : ExceptT VmFault m (Except ExceptionalHalt β)) >>=
          fun value ↦ pure (value, world))
    simp only [ExceptT.bind_throw, ExceptT.map_throw]
  · rw [Functor.map_map]
    congr 1
    funext result
    cases result <;> rfl

/-- With a continuation that keeps only the conditional bound,
`setDelegationWith` is `setDelegation`. -/
theorem setDelegationWith_erases {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter) :
    setDelegationWith env be te paidWrites g
      (fun authorities paid reached bounded _ _ ↦
        (authorities, paid, (⟨reached, bounded⟩ : {r : GasMeter //
          g.stateGasLeft ≤ g.stateGasBaseline → r.stateGasLeft ≤ r.stateGasBaseline}))) =
      setDelegation env be te paidWrites g :=
  rfl

/-- Control: from a 40-gas opening, a state charge that spills 15 and an
execution charge of 9 leave the potential at 31, and the commit keeps it. -/
private def authorizationChargePotential (world : VmWorld Id) : Bool :=
  let opening : GasMeter :=
    { gasLeft := 40, stateGasLeft := 20, stateGasBaseline := 20, refundCounter := 0,
      stateGasSpilled := 0, stateGasCommittedSpill := 0 }
  let meter : Meter opening := ⟨opening, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  let action : AuthorizationM Id (Meter opening) := do
    let paid ← chargeState meter 35
    chargeExecution paid 9
  match ((action.run.run world).run) with
  | .ok (.ok reached, _) =>
    let g := reached.val
    if fits : g.stateGasLeft ≤ g.stateGasBaseline then
      let committed := commitStateGas g fits
      g.phi == 31 && g.gasLeft == 16 && g.stateGasSpilled == 15 &&
        committed.phi == 31 && committed.stateGasCommittedSpill == 15
    else false
  | _ => false

private theorem authorizationChargePotential_eq (world : VmWorld Id) :
    authorizationChargePotential world = true := rfl

end Internal

end STFSpec.Vm.Runner
