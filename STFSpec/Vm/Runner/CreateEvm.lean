/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.AccountDeployable
import STFSpec.Vm.Instructions.DelegationResolution
import STFSpec.Vm.Runner.ChargeValueTransfer
import STFSpec.Vm.Runner.SetDelegation

/-!
# Top-level frame preparation

Library `EthVmRunner`. Apply authorizations, price the selected dispatch, and build
one depth-zero frame. Rollback and dispatch remain with the caller.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§2.1–2.3, 5 and 7.
-/

namespace STFSpec.Vm.Runner

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

private def initialWarm {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (be : BlockEnvironment) (te : TransactionEnvironment) (authorities : AddrSet) : AddrSet :=
  let warm := ((authorities.insert be.coinbase) ∪ env.precompiles.addresses).insert te.origin
  (warm ∪ te.accessListAddresses).insert te.recipient

private theorem mem_initialWarm {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (be : BlockEnvironment) (te : TransactionEnvironment)
    (authorities : AddrSet) (address : Address) :
    address ∈ initialWarm env be te authorities ↔
      address = te.recipient ∨ (address = te.origin ∨
        ((address = be.coinbase ∨ address ∈ authorities) ∨
          address ∈ env.precompiles.addresses)) ∨
          address ∈ te.accessListAddresses := by
  simp only [initialWarm, Std.ExtTreeSet.mem_insert, Std.ExtTreeSet.mem_union_iff,
    Std.LawfulEqOrd.compare_eq_iff_eq]
  simp only [eq_comm]

private def topFrame {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (be : BlockEnvironment) (te : TransactionEnvironment) (callData : Bytes)
    (codeAddress : Option Address) (disablePrecompiles : Bool) (code : Bytes)
    (g : GasMeter) (warm : AddrSet) : FrameCtx × Frame :=
  let ctx : FrameCtx := {
    config := env.vm
    blockEnv := be
    txEnv := te
    caller := te.origin
    currentTarget := te.recipient
    value := te.value
    callData
    codeAddress
    code
    jumpdests := validJumpDestinations code
    depth := 0
    depth_le := Nat.zero_le _
    shouldTransferValue := true
    isStatic := false
    disablePrecompiles
    systemAddress := env.systemAddress }
  let frame : Frame := {
    pc := 0
    stack := Stack.empty
    memory := Memory.empty
    gasMeter := g
    logs := .empty
    accountsToDelete := ∅
    returnData := Bytes.empty
    accessedAddresses := warm
    accessedStorageKeys := te.accessListStorageKeys }
  (ctx, frame)

private theorem topFrame_policy {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (be : BlockEnvironment) (te : TransactionEnvironment) (callData : Bytes)
    (address : Option Address) (disabled : Bool) (code : Bytes) (g : GasMeter) (warm : AddrSet) :
    let (ctx, frame) := topFrame env be te callData address disabled code g warm
    ctx.config = env.vm ∧ ctx.systemAddress = env.systemAddress ∧ ctx.depth = 0 ∧
      ctx.blockEnv = be ∧ ctx.txEnv = te ∧ ctx.jumpdests = validJumpDestinations code ∧
      frame.gasMeter = g ∧ frame.accessedAddresses = warm ∧
      frame.accessedStorageKeys = te.accessListStorageKeys :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def prepareCreation {m : Type → Type} [Monad m] (cfg : VmConfig)
    (te : TransactionEnvironment) (g : GasMeter) : VmM m (Except ExceptionalHalt GasMeter) := do
  let deployable ← liftState (accountDeployable te.recipient)
  if !deployable then return .error .addressCollision
  let account ← liftState (getPreStateAccount te.recipient)
  let world : VmWorld m ← get
  if account = emptyAccount world.tx.block.consts then
    return chargeStateGas g cfg.stateCosts.newAccount
  else return .ok g

private def prepareCall {m : Type → Type} [Monad m] (cfg : VmConfig)
    (te : TransactionEnvironment) (g : GasMeter) (warm : AddrSet) :
    VmM m (Except ExceptionalHalt (Address × Bool × Bytes × GasMeter × AddrSet)) :=
  ExceptT.run do
    let paid ← ExceptT.mk (chargeValueTransferToNonAliveAccount cfg g te.recipient te.value)
    let (address, disabled, charged, accessed) ← ExceptT.mk
      (resolveDelegatedCodeAddress cfg.costs paid warm te.recipient)
    let account ← ExceptT.lift (ε := ExceptionalHalt) (m := VmM m)
      (liftState (getAccount address))
    let code ← ExceptT.lift (ε := ExceptionalHalt) (m := VmM m)
      (liftState (getCode account.codeHash))
    return (address, disabled, Bytes.ofByteArray code, charged, accessed)

private def prepareDispatch {m : Type → Type} [Monad m] (env : RunnerEnv m)
    (be : BlockEnvironment) (te : TransactionEnvironment) (paidWrites authorities : AddrSet)
    (g : GasMeter) : VmM m (Except ExceptionalHalt (FrameCtx × Frame × AddrSet)) :=
  let warm := initialWarm env be te authorities
  if te.isCreate then
    (fun result => result.map fun paid =>
      let (ctx, frame) := topFrame env be te Bytes.empty none false te.data paid warm
      (ctx, frame, paidWrites)) <$> prepareCreation env.vm te g
  else
    (fun result => result.map fun (address, disabled, code, paid, accessed) =>
      let (ctx, frame) := topFrame env be te te.data (some address) disabled code paid accessed
      (ctx, frame, paidWrites)) <$> prepareCall env.vm te g warm

/-- The result of a nonempty authorization fold after the state gas commit. -/
private structure AuthorizedOpening where
  /-- The authorities recovered from the authorizations, including rejected
  ones. The frame warms them. -/
  authorities : AddrSet
  /-- The reached paid writes. -/
  paidWrites : AddrSet
  /-- The committed meter. -/
  meter : GasMeter
  /-- The commit sets the baseline to the remaining state gas reservoir. -/
  reservoir_eq_baseline : meter.stateGasLeft = meter.stateGasBaseline

/-- Commit the state gas of the reached post-fold meter with its exact baseline and
reservoir equations. EELS `src/ethereum/forks/amsterdam/vm/gas.py:459–490` at the pin. -/
private def commitAuthorization (reached : GasMeter)
    (bound : reached.stateGasLeft ≤ reached.stateGasBaseline) :
    {committed : GasMeter // committed.stateGasBaseline = reached.stateGasLeft ∧
      committed.stateGasLeft = reached.stateGasLeft} :=
  ⟨commitStateGas reached bound, rfl, rfl⟩

/-- Run the authorization fold, then commit its reached meter. EELS
`src/ethereum/forks/amsterdam/vm/interpreter.py:160–163` at the pin. -/
private def prepareAuthorizedOpening {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter) (bound : g.stateGasLeft ≤ g.stateGasBaseline) :
    VmM m (Except ExceptionalHalt AuthorizedOpening) :=
  (fun result ↦ result.map fun (authorities, paid, next) ↦
    let committed := commitAuthorization next.val (next.property bound)
    ⟨authorities, paid, committed.val, committed.property.2.trans committed.property.1.symm⟩) <$>
      setDelegation env be te paidWrites g

/-- Forgetting the commit equation gives the fold followed by `commitStateGas`. -/
private theorem prepareAuthorizedOpening_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter) (bound : g.stateGasLeft ≤ g.stateGasBaseline) :
    Except.map (fun opening : AuthorizedOpening ↦
        (opening.authorities, opening.paidWrites, opening.meter)) <$>
        prepareAuthorizedOpening env be te paidWrites g bound =
      (fun result ↦ result.map fun (authorities, paid, next) ↦
        (authorities, paid, commitStateGas next.val (next.property bound))) <$>
        setDelegation env be te paidWrites g := by
  rw [prepareAuthorizedOpening, Functor.map_map]
  apply congrArg (fun project ↦ project <$> setDelegation env be te paidWrites g)
  funext result
  cases result <;> rfl

/-- Prepare one depth-zero frame, preserving typed halts and outer VM faults.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:133–232`. -/
def createEvm {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter)
    (entryBound : te.authorizations.isEmpty = false → g.stateGasLeft ≤ g.stateGasBaseline) :
    VmM m (Except ExceptionalHalt (FrameCtx × Frame × AddrSet)) :=
  if nonempty : te.authorizations.isEmpty = false then do
    match ← setDelegation env be te paidWrites g with
    | .error halt => return .error halt
    | .ok (authorities, paid, next) =>
      let committed := commitStateGas next.val (next.property (entryBound nonempty))
      prepareDispatch env be te paid authorities committed
  else prepareDispatch env be te paidWrites ∅ g

/-- With a nonempty authorization list, `createEvm` prepares the authorized opening and
then dispatch preparation on its committed meter. -/
private theorem createEvm_with_authorizations {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter)
    (entryBound : te.authorizations.isEmpty = false → g.stateGasLeft ≤ g.stateGasBaseline)
    (nonempty : te.authorizations.isEmpty = false) :
    createEvm env be te paidWrites g entryBound = (do
      match ← prepareAuthorizedOpening env be te paidWrites g (entryBound nonempty) with
      | .error halt => return .error halt
      | .ok opening =>
        prepareDispatch env be te opening.paidWrites opening.authorities opening.meter) := by
  rw [createEvm, dite_eq_left nonempty, prepareAuthorizedOpening, bind_map_left]
  apply congrArg (fun finish ↦ setDelegation env be te paidWrites g >>= finish)
  funext result
  cases result <;> rfl

private theorem createEvm_without_authorizations {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter)
    (entryBound : te.authorizations.isEmpty = false → g.stateGasLeft ≤ g.stateGasBaseline)
    (empty : te.authorizations.isEmpty = true) :
    createEvm env be te paidWrites g entryBound = prepareDispatch env be te paidWrites ∅ g := by
  simp [createEvm, empty]

private theorem createEvm_authorized_creation (env : RunnerEnv Id) (be : BlockEnvironment)
    (te : TransactionEnvironment) (paidWrites : AddrSet) (g : GasMeter) (world : VmWorld Id)
    (entryBound : te.authorizations.isEmpty = false → g.stateGasLeft ≤ g.stateGasBaseline)
    (nonempty : te.authorizations.isEmpty = false) (isCreate : te.isCreate = true) :
    ((createEvm env be te paidWrites g entryBound).run world).run =
      .error .authorizationInCreation := by
  simp [createEvm, nonempty, setDelegation, isCreate, StateT.run_bind, ExceptT.run_bind]
  rfl

private theorem run_map_id {α β : Type} (action : VmM Id α) (f : α → β)
    (world : VmWorld Id) :
    ((f <$> action).run world).run =
      match (action.run world).run with
      | .error fault => .error fault
      | .ok (result, reached) => .ok (f result, reached) := by
  simp only [StateT.run_map, ExceptT.run_map]
  cases (action.run world).run <;> rfl

private theorem run_bind_id {α β : Type} (action : VmM Id α) (next : α → VmM Id β)
    (world : VmWorld Id) :
    ((action >>= next).run world).run =
      match (action.run world).run with
      | .error fault => .error fault
      | .ok (result, reached) => ((next result).run reached).run := by
  simp only [StateT.run_bind, ExceptT.run_bind]
  cases (action.run world).run <;> rfl

private theorem run_bind_success {α β : Type} {action : VmM Id α} {next : α → VmM Id β}
    {world reached : VmWorld Id} {result : β}
    (success : (((action >>= next).run world).run) = .ok (result, reached)) :
    ∃ value post, ((action.run world).run) = .ok (value, post) ∧
      (((next value).run post).run) = .ok (result, reached) := by
  rw [run_bind_id] at success
  split at success
  · cases success
  · rename_i value post evaluated
    exact ⟨value, post, evaluated, success⟩

private theorem run_map_checked_success {α β : Type}
    {action : VmM Id (Except ExceptionalHalt α)}
    {project : α → β} {world reached : VmWorld Id} {result : β}
    (success : (((Except.map project <$> action).run world).run) =
      .ok (.ok result, reached)) :
    ∃ value, ((action.run world).run) = .ok (.ok value, reached) ∧ project value = result := by
  rw [run_map_id] at success
  split at success
  · cases success
  · rename_i result post evaluated
    cases result with
    | error halt => cases success
    | ok value =>
      simp only [Except.map] at success
      obtain ⟨sameResult, rfl⟩ := Prod.mk.inj (Except.ok.inj success)
      exact ⟨value, evaluated, Except.ok.inj sameResult⟩

private theorem chargeState_baseline {before after : GasMeter} {price : Nat}
    (charged : chargeStateGas before price = .ok after) :
    after.stateGasBaseline = before.stateGasBaseline := by
  unfold chargeStateGas at charged
  split at charged
  · cases charged
    rfl
  · split at charged
    · cases charged
      rfl
    · cases charged

private theorem chargeExecution_baseline {before after : GasMeter} {price : Nat}
    (charged : chargeGas before price = .ok after) :
    after.stateGasBaseline = before.stateGasBaseline := by
  unfold chargeGas at charged
  split at charged
  · cases charged
  · cases charged
    rfl

private theorem valueTransfer_baseline (cfg : VmConfig) (meter after : GasMeter)
    (recipient : Address) (value : U256) (world reached : VmWorld Id)
    (success : ((chargeValueTransferToNonAliveAccount cfg meter recipient value).run world).run =
      .ok (.ok after, reached)) :
    after.stateGasBaseline = meter.stateGasBaseline := by
  unfold chargeValueTransferToNonAliveAccount at success
  split at success
  · obtain ⟨alive, post, _, success⟩ := run_bind_success success
    cases alive with
    | true =>
      cases success
      rfl
    | false =>
      change Except.ok (chargeStateGas meter cfg.stateCosts.newAccount, post) = _ at success
      exact chargeState_baseline (congrArg Prod.fst (Except.ok.inj success))
  · cases success
    rfl

private theorem resolution_baseline (costs : GasCosts) (meter after : GasMeter)
    (initial final : AddrSet)
    (recipient selected : Address) (disabled : Bool) (world reached : VmWorld Id)
    (success : ((resolveDelegatedCodeAddress costs meter initial recipient).run world).run =
      .ok (.ok (selected, disabled, after, final), reached)) :
    after.stateGasBaseline = meter.stateGasBaseline := by
  rw [resolveDelegatedCodeAddress_run] at success
  obtain ⟨account, post, _, success⟩ := run_bind_success success
  dsimp only at success
  obtain ⟨code, finalWorld, _, success⟩ := run_bind_success success
  change Except.ok (_, finalWorld) = _ at success
  split at success
  · cases success
    rfl
  · split at success
    · cases success
    · rename_i paid charged
      cases success
      exact chargeExecution_baseline charged

private theorem creation_baseline (cfg : VmConfig) (te : TransactionEnvironment)
    (meter after : GasMeter)
    (world reached : VmWorld Id)
    (success : ((prepareCreation cfg te meter).run world).run = .ok (.ok after, reached)) :
    after.stateGasBaseline = meter.stateGasBaseline := by
  unfold prepareCreation at success
  obtain ⟨deployable, post, _, success⟩ := run_bind_success success
  cases deployable with
  | false => cases success
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at success
    obtain ⟨account, withRead, _, success⟩ := run_bind_success success
    rw [run_bind_id] at success
    change ((if account = emptyAccount withRead.tx.block.consts then
        pure (chargeStateGas meter cfg.stateCosts.newAccount) else pure (.ok meter) :
        VmM Id (Except ExceptionalHalt GasMeter)).run withRead).run = _ at success
    split at success
    · exact chargeState_baseline (congrArg Prod.fst (Except.ok.inj success))
    · cases success
      rfl

private theorem run_inner_bind {α β : Type} (action : VmM Id (Except ExceptionalHalt α))
    (next : α → ExceptT ExceptionalHalt (VmM Id) β) (world : VmWorld Id) :
    ((((ExceptT.mk action : ExceptT ExceptionalHalt (VmM Id) α) >>= next).run).run world).run =
      match (action.run world).run with
      | .error fault => .error fault
      | .ok (.error halt, reached) => .ok (.error halt, reached)
      | .ok (.ok value, reached) => (((next value).run).run reached).run := by
  rw [ExceptT.run_bind, ExceptT.run_mk, run_bind_id]
  cases run : (action.run world).run with
  | error fault => rfl
  | ok pair =>
    rcases pair with ⟨result, reached⟩
    cases result <;> rfl

private theorem run_inner_bind_success {α β : Type}
    {action : VmM Id (Except ExceptionalHalt α)}
    {next : α → ExceptT ExceptionalHalt (VmM Id) β} {world reached : VmWorld Id} {result : β}
    (success :
      ((((ExceptT.mk action : ExceptT ExceptionalHalt (VmM Id) α) >>= next).run).run
        world).run = .ok (.ok result, reached)) :
    ∃ value post, ((action.run world).run) = .ok (.ok value, post) ∧
      (((next value).run).run post).run = .ok (.ok result, reached) := by
  rw [run_inner_bind] at success
  split at success
  · cases success
  · cases success
  · rename_i value post evaluated
    exact ⟨value, post, evaluated, success⟩

private theorem call_baseline (cfg : VmConfig) (te : TransactionEnvironment)
    (meter after : GasMeter) (warm final : AddrSet) (selected : Address) (disabled : Bool)
    (code : Bytes) (world reached : VmWorld Id)
    (success : ((prepareCall cfg te meter warm).run world).run =
      .ok (.ok (selected, disabled, code, after, final), reached)) :
    after.stateGasBaseline = meter.stateGasBaseline := by
  unfold prepareCall at success
  obtain ⟨paid, paidWorld, payment, success⟩ := run_inner_bind_success success
  obtain ⟨⟨address, delegate, charged, accessed⟩, resolvedWorld, resolution, success⟩ :=
    run_inner_bind_success success
  simp only [ExceptT.run_bind_lift, ExceptT.run_pure] at success
  obtain ⟨account, withAccount, _, success⟩ := run_bind_success success
  obtain ⟨bytes, withCode, _, success⟩ := run_bind_success success
  have baseline := (resolution_baseline cfg.costs paid charged warm accessed te.recipient
    address delegate paidWorld resolvedWorld resolution).trans
      (valueTransfer_baseline cfg meter paid te.recipient te.value world paidWorld payment)
  cases success
  exact baseline

private theorem dispatch_baseline (env : RunnerEnv Id) (be : BlockEnvironment)
    (te : TransactionEnvironment)
    (paid authorities returned : AddrSet) (meter : GasMeter) (world reached : VmWorld Id)
    (ctx : FrameCtx) (frame : Frame)
    (success : ((prepareDispatch env be te paid authorities meter).run world).run =
      .ok (.ok (ctx, frame, returned), reached)) :
    frame.gasMeter.stateGasBaseline = meter.stateGasBaseline := by
  unfold prepareDispatch at success
  split at success
  · obtain ⟨after, prepared, frameEq⟩ := run_map_checked_success success
    obtain ⟨rfl, rfl, _⟩ := frameEq
    exact creation_baseline env.vm te meter after world reached prepared
  · obtain ⟨⟨address, disabled, code, after, final⟩, prepared, frameEq⟩ :=
      run_map_checked_success success
    obtain ⟨rfl, rfl, _⟩ := frameEq
    exact call_baseline env.vm te meter after _ final address disabled code world reached prepared

private theorem prepareDispatch_builds_topFrame (env : RunnerEnv Id) (be : BlockEnvironment)
    (te : TransactionEnvironment) (paidWrites authorities paid' : AddrSet) (g : GasMeter)
    (world reached : VmWorld Id) (ctx : FrameCtx) (frame : Frame)
    (success : ((prepareDispatch env be te paidWrites authorities g).run world).run =
      .ok (.ok (ctx, frame, paid'), reached)) :
    ∃ callData address disabled code meter warm,
      (ctx, frame) = topFrame env be te callData address disabled code meter warm := by
  unfold prepareDispatch at success
  split at success
  · rw [run_map_id] at success
    cases ran : ((prepareCreation env.vm te g).run world).run with
    | error fault =>
      rw [ran] at success
      cases success
    | ok pair =>
      rcases pair with ⟨result, post⟩
      cases result with
      | error halt =>
        rw [ran] at success
        cases success
      | ok meter =>
        rw [ran] at success
        simp [Except.map] at success
        obtain ⟨rfl, rfl, _, _⟩ := success
        exact ⟨Bytes.empty, none, false, te.data, meter, initialWarm env be te authorities, rfl⟩
  · rw [run_map_id] at success
    cases ran : ((prepareCall env.vm te g (initialWarm env be te authorities)).run world).run with
    | error fault =>
      rw [ran] at success
      cases success
    | ok pair =>
      rcases pair with ⟨result, post⟩
      cases result with
      | error halt =>
        rw [ran] at success
        cases success
      | ok fields =>
        rcases fields with ⟨address, disabled, code, meter, warm⟩
        rw [ran] at success
        simp [Except.map] at success
        obtain ⟨rfl, rfl, _, _⟩ := success
        exact ⟨te.data, some address, disabled, code, meter, warm, rfl⟩

private theorem createEvm_builds_topFrame (env : RunnerEnv Id) (be : BlockEnvironment)
    (te : TransactionEnvironment) (paidWrites paid' : AddrSet) (g : GasMeter)
    (entryBound : te.authorizations.isEmpty = false → g.stateGasLeft ≤ g.stateGasBaseline)
    (world reached : VmWorld Id) (ctx : FrameCtx) (frame : Frame)
    (success : ((createEvm env be te paidWrites g entryBound).run world).run =
      .ok (.ok (ctx, frame, paid'), reached)) :
    ∃ callData address disabled code meter warm,
      (ctx, frame) = topFrame env be te callData address disabled code meter warm := by
  unfold createEvm at success
  split at success
  · next nonempty =>
    rw [run_bind_id] at success
    cases ran : ((setDelegation env be te paidWrites g).run world).run with
    | error fault =>
      rw [ran] at success
      cases success
    | ok pair =>
      rcases pair with ⟨result, post⟩
      cases result with
      | error halt =>
        rw [ran] at success
        cases success
      | ok fields =>
        rcases fields with ⟨authorities, paid, next⟩
        rw [ran] at success
        exact prepareDispatch_builds_topFrame env be te paid authorities paid' _ post reached
          ctx frame success
  · exact prepareDispatch_builds_topFrame env be te paidWrites ∅ paid' g world reached
      ctx frame success

namespace Internal

/-- Successful `Id` frame preparation leaves the returned baseline at most the entry baseline.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:160–232` at the pin. -/
theorem createEvm_stateGasBaseline_le_of_success (env : RunnerEnv Id) (be : BlockEnvironment)
    (te : TransactionEnvironment) (paid returned : AddrSet) (meter : GasMeter)
    (entryBound :
      te.authorizations.isEmpty = false → meter.stateGasLeft ≤ meter.stateGasBaseline)
    (world reached : VmWorld Id) (ctx : FrameCtx) (frame : Frame)
    (success : ((createEvm env be te paid meter entryBound).run world).run =
      .ok (.ok (ctx, frame, returned), reached)) :
    frame.gasMeter.stateGasBaseline ≤ meter.stateGasBaseline := by
  unfold createEvm at success
  split at success
  · rename_i nonempty
    obtain ⟨result, post, evaluated, success⟩ := run_bind_success success
    rcases result with halt | ⟨authorities, paidWrites, after⟩
    · cases success
    · have dispatched := dispatch_baseline env be te paidWrites authorities returned
        (commitStateGas after.val (after.property (entryBound nonempty))) post reached ctx frame
        success
      change frame.gasMeter.stateGasBaseline = after.val.stateGasLeft at dispatched
      rw [dispatched]
      have reservoir := Internal.setDelegation_stateGasLeft_le_of_success env be te paid
        authorities paidWrites meter world post after evaluated
      exact Nat.le_trans reservoir (entryBound nonempty)
  · have dispatched :=
      dispatch_baseline env be te paid ∅ returned meter world reached ctx frame success
    exact Nat.le_of_eq dispatched

end Internal

#guard
  let reached : GasMeter := ⟨29, 7, 23, -4, 5, 11⟩
  let committed := (commitAuthorization reached (by decide)).val
  (committed.gasLeft, committed.stateGasLeft, committed.stateGasBaseline,
    committed.refundCounter, committed.stateGasSpilled, committed.stateGasCommittedSpill) ==
      (29, 7, 7, -4, 0, 16)

end STFSpec.Vm.Runner
