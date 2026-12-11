/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Precompiles.Addresses
import STFSpec.Precompiles.Ecrecover
import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Runner

/-!
# Q138 precompile adapter controls

Library `EthConformance`. Exercise the selected entry through the Runner facade.
See `STFSpec/informal/modules/EthVmRunner.md` §§4 and 7.
-/

namespace STFSpec.Conformance.Vm.Runner.RunCertifiedPrecompileControls
open STFSpec.Base STFSpec.Hash STFSpec.Precompiles STFSpec.State STFSpec.Vm.Core
open STFSpec.Vm.Runner STFSpec.Vm.Runner.Internal

private def rawAtWorld {m : Type → Type} [Monad m] (p : PrecompileFn m)
    (f : Frame) (input : Bytes) (saved : TxRevertible) : VmM m FrameResult := fun world =>
  ExceptT.mk do
    let answer ← runPrecompile p f input
    if answer.error.isSome then
      let restored ← ((liftState (m := m) (restoreTxState saved)).run world).run
      pure (restored.map fun returned => (answer, returned.2))
    else pure (.ok (answer, world))

private def checked {m : Type → Type} [Monad m] {α : Type}
    (action : VmM m α) (world : VmWorld m) :=
  runVmChecked (ExceptT.lift (m := VmM m) action) world

private theorem checked_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (action : VmM m α) (world : VmWorld m) :
    checked action world = Except.ok <$> (action.run world).run := by
  unfold checked
  rw [runVmChecked_eq]
  change (((Except.ok (ε := InternalError)) <$> action).run world).run >>= _ = _
  rw [StateT.run_map, ExceptT.run_map]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1
  funext result
  cases result <;> rfl

private theorem checked_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (table : PrecompileTable m) (address : Address) (p : PrecompileFn m)
    (hit : table.lookup address = some p) (f : Frame) (input : Bytes)
    (saved : TxRevertible) (world : VmWorld m) :
    (fun r : CheckedResult VmFault (CertifiedPrecompileResult f × VmWorld m) =>
      r.map (·.map (fun v => (v.1.result, v.2)))) <$>
        checked (runCertifiedPrecompile table address p hit f input saved) world =
      checked (rawAtWorld p f input saved) world := by
  have erases := runCertifiedPrecompile_erases table address p hit f input saved world
  change _ = ((rawAtWorld p f input saved).run world).run at erases
  rw [checked_eq, checked_eq, ← erases]
  simp only [Functor.map_map]
  congr 1

private theorem nonTop_return (f : Frame) (r : CertifiedPrecompileResult f)
    (zero : f.gasMeter.stateGasCommittedSpill = 0) (grant : Nat)
    (opening : f.gasMeter.phi ≤ grant) :
    let child := r.toNonTop zero
    child.val.toChildOutcome child.property = ⟨r.result.frame, r.result.output, r.result.error,
      r.committed.trans zero, r.failedReset⟩ ∧ child.val.frame.gasMeter.phi ≤ grant :=
  ⟨rfl, r.returned_le_grant grant opening⟩

private def singletonTable {m : Type → Type} [Monad m] (key : Address) (entry : PrecompileFn m)
    (law : ∀ i g, SatisfiesM (MeterOk g) (entry i g)) : PrecompileTable m where
  lookup a := if a = key then some entry else none
  addresses := (∅ : AddrSet).insert key
  lookup_iff a := by
    by_cases h : a = key
    · subst a
      simp
    · have h' : key ≠ a := fun e => h e.symm
      simp [h, h']
  meter_law a p i g hit := by
    by_cases h : a = key
    · have same := Option.some.inj
        (show some entry = some p by simpa only [h, ite_true] using hit)
      subst p
      exact law i g
    · simp [h] at hit

private def worldOf {m : Type → Type} (p : PreState m) : VmWorld m :=
  ⟨TxState.new (BlockState.new p HashConsts.literals)⟩

private def addr (n : Nat) : Address := Address.ofNat n
private def slot (n : Nat) : Bytes32 := FixedBytes.ofNat n
private def hash (n : Nat) : Hash32 := Hash32.ofBytes32 (slot n)
private def word (n : Nat) : U256 := U256.ofNat n
private def bytes (data : List UInt8) : Bytes := Bytes.ofList data

private def frame (g : GasMeter) : Frame :=
  let log : Log := ⟨addr 11, #[hash 13, hash 17], bytes [19, 0, 255]⟩
  ⟨2 ^ 256 + 21, (Stack.empty.push (word 23)).toOption.getD Stack.empty,
    Memory.empty.expand 32 (by decide), g, .concat .empty (.leaf [log]),
    (∅ : AddrSet).insert (addr 25), bytes [27, 128], (∅ : AddrSet).insert (addr 29),
    (∅ : SlotSet).insert (addr 31, slot 33)⟩

private def meterFields (g : GasMeter) :=
  (g.gasLeft, g.stateGasLeft, g.stateGasBaseline, g.refundCounter,
    g.stateGasSpilled, g.stateGasCommittedSpill)

private def frameFields (f : Frame) :=
  (f.pc, f.stack.toList.map U256.toNat, f.memory.toBytes, meterFields f.gasMeter,
    f.logs.toList.map (fun log =>
      (log.address.toNat, log.topics.toList.map Hash32.toNat, log.data.toList)),
    f.accountsToDelete.toList.map Address.toNat, f.returnData.toList,
    f.accessedAddresses.toList.map Address.toNat,
    f.accessedStorageKeys.toList.map (fun (a, s) => (a.toNat, s.toNat)))

private abbrev Trace := StateT (List (List UInt8)) Id

private def generatorX := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
private def generatorY := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
private def recoveryInput (v : Nat) : Bytes :=
  (slot 0).toBytes ++ (slot v).toBytes ++ (slot generatorX).toBytes ++ (slot generatorX).toBytes
private def keyInput : List UInt8 :=
  ((slot generatorX).toBytes ++ (slot generatorY).toBytes).toList
private def expectedOutput : List UInt8 :=
  List.replicate 12 0 ++ [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31]

private local instance : KeccakQuery Trace := ⟨fun key => do
  modify (· ++ [key.data.toList])
  pure (hash 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f)⟩

private def provider : PreState Trace where
  getAccount? := fun _ => do
    modify (· ++ [[0xb1]])
    pure (.ok none)
  getStorage := fun _ _ => do
    modify (· ++ [[0xb2]])
    pure (.ok U256.zero)
  getCode := fun _ => do
    modify (· ++ [[0xb3]])
    pure (.ok ByteArray.empty)
  stateRoot := fun _ => do
    modify (· ++ [[0xb4]])
    pure (.ok (hash 43))

private def writes (n : Nat) : TxRevertible :=
  let rev := (worldOf provider).tx.rev
  let a := addr n
  let s := slot (n + 1)
  {rev with
    accountWrites := rev.accountWrites.insert a (some ⟨n + 2, word (n + 3), hash (n + 4)⟩)
    accountOrder := rev.accountOrder.record a
    storageWrites :=
      rev.storageWrites.insert a ((∅ : Std.ExtTreeMap Bytes32 U256).insert s (word (n + 5)))
    storageAddressOrder := rev.storageAddressOrder.record a
    storageSlotOrder := rev.storageSlotOrder.insert a (WriteOrder.empty.record s)
    codeWrites := rev.codeWrites.insert (hash (n + 6)) (bytes [81, 0, 82]).toByteArray
    storageClears := rev.storageClears.insert a
    transient := rev.transient.insert (a, s) (word (n + 7))}

private def saved : TxRevertible := writes 101
private def changed : TxRevertible := writes 201

private def reached : VmWorld Trace :=
  let tx := (worldOf provider).tx
  let w := writes 301
  ⟨{tx with
    rev := changed
    obs.accountReads := tx.obs.accountReads.insert (addr 401)
    obs.storageReads := tx.obs.storageReads.insert (addr 402, slot 403)
    obs.codeReads := tx.obs.codeReads.insert (hash 404)
    obs.createdAccounts := tx.obs.createdAccounts.insert (addr 405)
    block := {tx.block with
      consts := ⟨hash 501, hash 502, hash 503, hash 504⟩
      accountWrites := w.accountWrites
      accountOrder := w.accountOrder
      storageWrites := w.storageWrites
      storageAddressOrder := w.storageAddressOrder
      storageSlotOrder := w.storageSlotOrder
      codeWrites := w.codeWrites
      storageClears := w.storageClears
      accountReads := tx.block.accountReads.insert (addr 505)
      storageReads := tx.block.storageReads.insert (addr 506, slot 507)
      codeReads := tx.block.codeReads.insert (hash 508)
      oldestAncestorOffset := some 509}}⟩

private def writeFields (w : TxRevertible) :=
  (w.accountWrites.toList.map (fun (a, v) =>
    (a.toNat, v.map fun (acc : Account) => (acc.nonce, acc.balance.toNat, acc.codeHash.toNat))),
    w.accountOrder.toList.map Address.toNat,
    w.storageWrites.toList.map (fun (a, slots) =>
      (a.toNat, slots.toList.map (fun v : Bytes32 × U256 => (v.1.toNat, v.2.toNat)))),
    w.storageAddressOrder.toList.map Address.toNat,
    w.storageSlotOrder.toList.map (fun (a, slots) => (a.toNat, slots.toList.map FixedBytes.toNat)),
    w.codeWrites.toList.map (fun (h, code) => (h.toNat, code.data.toList)),
    w.storageClears.toList.map Address.toNat,
    w.transient.toList.map (fun ((a, s), v) => (a.toNat, s.toNat, v.toNat)))

private def observationFields (o : TxObs) :=
  (o.accountReads.toList.map Address.toNat,
    o.storageReads.toList.map (fun (a, s) => (a.toNat, s.toNat)),
    o.codeReads.toList.map Hash32.toNat, o.createdAccounts.toList.map Address.toNat)

private def blockFields (b : BlockState Trace) :=
  (writeFields ⟨b.accountWrites, b.accountOrder, b.storageWrites, b.storageAddressOrder,
    b.storageSlotOrder, b.codeWrites, b.storageClears, ∅⟩,
    observationFields ⟨b.accountReads, b.storageReads, b.codeReads, {}⟩,
    [b.consts.emptyTrieRoot.toNat, b.consts.emptyCodeHash.toNat,
      b.consts.emptyOmmerHash.toNat, b.consts.transferTopic.toNat], b.oldestAncestorOffset)

private def recovery : PrecompileFn Trace := ecrecover STFSpec.Fork.Amsterdam.vmConfig

private theorem meterAfterCharge (g paid : GasMeter) (price : Nat) (output : Bytes)
    (payment : chargeGas g price = .ok paid) : MeterOk g (.ok paid output) := by
  by_cases short : g.gasLeft < price
  · rw [(chargeGas_eq_error_iff _ _ _).mpr ⟨short, rfl⟩] at payment
    contradiction
  · rw [chargeGas_of_le _ _ (Nat.le_of_not_gt short)] at payment
    cases payment
    exact ⟨Nat.sub_le _ _, by cases g <;> rfl⟩

-- Prove the fixture's table contract using only the actual provider definition and gas laws.
private theorem recovery_certified (input : Bytes) (g : GasMeter) :
    SatisfiesM (MeterOk g) (recovery input g) := by
  unfold recovery ecrecover
  split
  · rename_i fault _
    exact ⟨pure ⟨.halt fault, trivial⟩, by simp⟩
  · rename_i paid payment
    split
    · exact ⟨pure ⟨.ok paid Bytes.empty, meterAfterCharge g paid _ _ payment⟩, by simp⟩
    · have factor (query : Trace Hash32) (output : Hash32 → Bytes) :
          SatisfiesM (MeterOk g) (query >>= fun digest => pure (.ok paid (output digest))) := by
        refine ⟨(do
          let digest ← query
          pure ⟨.ok paid (output digest), meterAfterCharge g paid _ _ payment⟩), ?_⟩
        simp only [map_eq_pure_bind, bind_assoc, pure_bind]
      exact factor _ _

private def recoveryTable := singletonTable ecrecoverAddress recovery recovery_certified

private def scenario (input : Bytes) (gas : Nat) (g : GasMeter) (output : List UInt8)
    (isHalt : Bool) (trace : List (List UInt8)) : Bool :=
  let f := frame ⟨gas, 31, 37, -3, 7, 11⟩
  let action := runCertifiedPrecompile recoveryTable ecrecoverAddress recovery
    (by simp [recoveryTable, singletonTable]) f input saved
  match (checked action reached).run [[0xa5]] with
  | (.ok (.ok (done, after)), seen) =>
    let haltMatches := match done.result.error with
      | none => !isHalt
      | some (.halt .outOfGas) => isHalt
      | _ => false
    haltMatches && frameFields done.result.frame == frameFields (frame g) &&
      done.result.output.toList == output && seen == trace &&
      writeFields after.tx.rev == writeFields (if isHalt then saved else changed) &&
      observationFields after.tx.obs == observationFields reached.tx.obs &&
      blockFields after.tx.block == blockFields reached.tx.block
  | _ => false

#guard scenario (recoveryInput 27) 3007 ⟨7, 31, 37, -3, 7, 11⟩ expectedOutput false
  [[0xa5], keyInput]
#guard scenario (recoveryInput 29) 3000 ⟨0, 31, 37, -3, 7, 11⟩ [] false [[0xa5]]
#guard scenario (recoveryInput 27) 2999 ⟨0, 37, 37, 0, 0, 11⟩ [] true [[0xa5]]

private def absent : PrecompileFn Option := fun _ _ => none
private def absentTable := singletonTable (addr 601) absent (fun _ _ => ⟨none, rfl⟩)

private def absentWorld : VmWorld Option :=
  worldOf ⟨fun _ => none, fun _ _ => none, fun _ => none, fun _ => none⟩

#guard (checked (runCertifiedPrecompile absentTable (addr 601) absent
  (by simp [absentTable, singletonTable]) (frame ⟨19, 23, 31, -3, 5, 0⟩) Bytes.empty saved)
  absentWorld).isNone

private def halted (cause : ExceptionalHalt) : PrecompileFn Id := fun _ _ => .halt cause
private def haltTable (cause : ExceptionalHalt) :=
  singletonTable (addr 613) (halted cause) (fun _ _ => ⟨⟨.halt cause, trivial⟩, rfl⟩)

private theorem id_halt_exact (cause : ExceptionalHalt) (f : Frame) (input : Bytes)
    (snapshot : TxRevertible) (world : VmWorld Id) :
    let action := runCertifiedPrecompile (haltTable cause) (addr 613) (halted cause)
      (by simp [haltTable, singletonTable]) f input snapshot
    (fun r : Except VmFault (CertifiedPrecompileResult f × VmWorld Id) =>
      r.map fun v => (v.1.result, v.2)) <$> ((action.run world).run) =
        .ok (⟨{f with gasMeter := {f.gasMeter with
          gasLeft := 0
          stateGasLeft := f.gasMeter.stateGasBaseline
          stateGasSpilled := 0
          refundCounter := 0}}, Bytes.empty, some (.halt cause)⟩,
          {world with tx.rev := snapshot}) := by
  have erases := runCertifiedPrecompile_erases (haltTable cause) (addr 613) (halted cause)
    (by simp [haltTable, singletonTable]) f input snapshot world
  exact erases.trans rfl

-- A bind counter deliberately violates the left identity law.
private def Counted (α : Type) := Nat × α

private instance : Monad Counted where
  map f x := (x.1, f x.2)
  pure a := (0, a)
  bind x f := let next := f x.2; (x.1 + 1 + next.1, next.2)

private def counted : PrecompileFn Counted := fun input g => (7, .ok g input)

private def countedTable := singletonTable (addr 617) counted
  (fun input g => ⟨(7, ⟨.ok g input, Nat.le_refl _, by cases g <;> rfl⟩), rfl⟩)

private def countedWorld : VmWorld Counted := worldOf
  ⟨fun _ => (0, .ok none), fun _ _ => (0, .ok U256.zero),
    fun _ => (0, .ok ByteArray.empty), fun _ => (0, .ok (hash 619))⟩

private theorem nonlawful_bind_counts (f : Frame) (input : Bytes) (snapshot : TxRevertible) :
    (((runCertifiedPrecompile countedTable (addr 617) counted
      (by simp [countedTable, singletonTable])
      f input snapshot).run countedWorld).run).1 = 8 ∧
    (((rawAtWorld counted f input snapshot).run countedWorld).run).1 = 9 :=
  ⟨rfl, rfl⟩

end STFSpec.Conformance.Vm.Runner.RunCertifiedPrecompileControls
