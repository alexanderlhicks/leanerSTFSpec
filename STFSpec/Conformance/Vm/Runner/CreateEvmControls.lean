/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.State
import STFSpec.Vm.Runner

/-!
# Top-level frame preparation controls

Library `EthConformance`. Inspect prepared frames and reached State effects without
running bytecode, dispatching precompiles or rolling back preparation.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§2.2, 4 and 7.
-/

namespace STFSpec.Conformance.Vm.Runner.CreateEvmControls

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

private inductive Event where
  | account (address : Address)
  | code (digest : Hash32)
  | keccak (bytes : List UInt8)
  | storage
  | root
  deriving BEq

private abbrev Trace := _root_.StateM (List Event)

private local instance : KeccakQuery Trace where
  keccak input trace := (KeccakQuery.keccak (m := Id) input, .keccak input.data.toList :: trace)

private def a (n : Nat) : Address := Address.ofNat n
private def hash (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)
private def digest (bytes : Bytes) : Hash32 := KeccakQuery.keccak (m := Id) bytes.toByteArray
private def authority : Address := a 0x3bc8287f1d872df4217283b7920d363f13cf39d8
private def coldTarget : Address := a 0x000406080a0c0e10121416181a1c1e2022242628
private def testCode : Bytes := Bytes.ofList [0x60, 0x5b, 0x5b, 0x61, 0x5b, 0x55, 0x5b, 0x00]
private def initCode : Bytes := Bytes.ofList [0x5b, 0x60, 0x5b, 0x5b, 0x00]
private def designator (destination : Address) : Bytes :=
  Bytes.ofList [0xef, 0x01, 0x00] ++ destination.toBytes

private def installed : AddrSet :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 256] : List Nat).foldl
    (fun s n => s.insert (a n)) ∅

private def placeholderPrecompile : PrecompileFn Trace := fun _ g => pure (.ok g Bytes.empty)

private def table : PrecompileTable Trace where
  lookup address := if address ∈ installed then some placeholderPrecompile else none
  addresses := installed
  lookup_iff address := by
    by_cases h : address ∈ installed <;> simp [h]
  meter_law address p i g h := by
    split at h
    · cases h
      exact ⟨pure ⟨.ok g Bytes.empty, Nat.le_refl _, rfl⟩, rfl⟩
    · contradiction

private def env : RunnerEnv Trace := ⟨table, STFSpec.Fork.Amsterdam.vmConfig, a 41⟩

private def block : BlockEnvironment :=
  ⟨U64.ofNat 19, 53, #[hash 110, hash 111], a 47, 59, 61, U256.ofNat 67,
    FixedBytes.ofNat 71, U64.ofNat 73, hash 79, U64.ofNat 83⟩

private def authorization : Authorization := ⟨U256.ofNat 19, coldTarget, U64.ofNat 0, U8.ofNat 0,
  U256.ofNat 0xb44c5eb03f8530600fe75b2aca8054a8c1dada98187232f3bac533a06e6bb416,
  U256.ofNat 0x4fcd4bf1585eddecc28d5b26efba8b3bd52acd279daad81c2b16ec59753475a8⟩

private def emptyHash : Hash32 := HashConsts.literals.emptyCodeHash
private def existing : Account := ⟨0, U256.ofNat 19, emptyHash⟩
private def ordinary : Account := ⟨1, U256.ofNat 23, digest testCode⟩
private def delegated (address : Address) : Account :=
  ⟨1, U256.ofNat 29, digest (designator address)⟩
private def normalMeter : GasMeter := ⟨500000, 20000, 20000, 0, 0, 0⟩
private def inputPaid : AddrSet := (∅ : AddrSet).insert (a 97)

private structure Scenario where
  label : String
  create : Bool := false
  recipient : Address := a 89
  baseAccount : Option Account := some ordinary
  currentAccount : Option Account := none
  value : U256 := U256.zero
  meter : GasMeter := normalMeter
  authorizations : Array Authorization := #[]
  delegate : Address := coldTarget
  failCode : Bool := false

private instance : Inhabited Scenario := ⟨{label := "unused"}⟩

private def scenarios : List Scenario :=
  [{label := "create-current-alive-pre-absent", create := true, baseAccount := none,
    currentAccount := some existing},
   {label := "create-existing-pre", create := true, baseAccount := some existing},
   {label := "create-collision", create := true},
   {label := "create-denied", create := true, baseAccount := none, meter := ⟨3, 0, 0, 0, 0, 0⟩},
   {label := "call-ordinary"},
   {label := "call-delegated-cold", baseAccount := some (delegated coldTarget)},
   {label := "call-delegated-installed-warm", baseAccount := some (delegated (a 1)),
    delegate := a 1},
   {label := "call-delegated-denied", baseAccount := some (delegated coldTarget),
    meter := ⟨2999, 20000, 20000, 0, 0, 0⟩},
   {label := "call-new-account-denied", baseAccount := none, value := U256.ofNat 1,
    meter := ⟨3, 0, 0, 0, 0, 0⟩},
   {label := "post-authorization-success", recipient := authority, baseAccount := some existing,
    authorizations := #[authorization]},
   {label := "post-authorization-denied", recipient := authority, baseAccount := some existing,
    authorizations := #[authorization], meter := ⟨25000, 20000, 20000, 0, 0, 0⟩},
   {label := "code-provider-fault", failCode := true},
   {label := "call-new-account-paid", baseAccount := none, value := U256.ofNat 1}]

private def txEnv (scenario : Scenario) : TransactionEnvironment :=
  ⟨a 87, scenario.recipient, scenario.create, initCode, scenario.value, 121, 127, 131, 137, 139,
    (∅ : AddrSet).insert (a 91), (∅ : SlotSet).insert (a 93, FixedBytes.ofNat 95), #[hash 103],
    scenario.authorizations, some 107, some (hash 109)⟩

private def provider (s : Scenario) : PreState Trace where
  getAccount? address := do
    modify (.account address :: ·)
    pure (.ok (if address = s.recipient then s.baseAccount
               else if address = s.delegate then some ordinary else none))
  getCode h := do
    modify (.code h :: ·)
    if s.failCode then return .error (.missing (.code h))
    if h = digest testCode then return .ok testCode.toByteArray
    let delegatedCode := designator s.delegate
    if h = digest delegatedCode then return .ok delegatedCode.toByteArray
    return .error (.missing (.code h))
  getStorage _ _ := do
    modify (.storage :: ·)
    pure (.error (.missing .leaf))
  stateRoot _ := do
    modify (.root :: ·)
    pure (.error (.missing .leaf))

private def world (s : Scenario) : VmWorld Trace :=
  let t := TxState.new (BlockState.new (provider s) HashConsts.literals)
  ⟨match s.currentAccount with
   | none => t
   | some account =>
     let rev := {t.rev with
       accountWrites := t.rev.accountWrites.insert s.recipient (some account)
       accountOrder := t.rev.accountOrder.record s.recipient }
     {t with rev}⟩

private abbrev Prepared := Except ExceptionalHalt (FrameCtx × Frame × AddrSet)

private def run (s : Scenario) :
    Option (Except VmFault (Prepared × VmWorld Trace) × List Event) :=
  if h : (txEnv s).authorizations.isEmpty = false →
      s.meter.stateGasLeft ≤ s.meter.stateGasBaseline then
    some ((((createEvm env block (txEnv s) inputPaid s.meter h).run (world s)).run).run [])
  else none

private def checkContext (s : Scenario) (c : FrameCtx) (f : Frame) : Bool :=
  c.caller == a 87 && c.currentTarget == s.recipient && c.value == s.value &&
    c.depth == 0 && c.shouldTransferValue && !c.isStatic && c.systemAddress == env.systemAddress &&
    c.config.costs.warmAccess == env.vm.costs.warmAccess && c.blockEnv.coinbase == a 47 &&
    c.txEnv.txHash == some (hash 109) && f.pc == 0 && f.stack.size == 0 && f.memory.size == 0 &&
    f.logs.toList.isEmpty && f.accountsToDelete.toList.isEmpty && f.returnData.size == 0 &&
    f.accessedStorageKeys.toList == (txEnv s).accessListStorageKeys.toList &&
    installed.toList.all (fun address => decide (address ∈ f.accessedAddresses)) &&
    [a 47, a 87, a 91, s.recipient].all (fun address => decide (address ∈ f.accessedAddresses))

private def checkCreation (s : Scenario) (e : Nat) (spill : Nat) (trace : List Event) : Bool :=
  match run s with
  | some (.ok (.ok (c, f, paid), _), observed) =>
    checkContext s c f && c.callData.size == 0 && c.codeAddress.isNone && !c.disablePrecompiles &&
      c.code.toList == initCode.toList && c.jumpdests.contains 0 && !c.jumpdests.contains 2 &&
      c.jumpdests.contains 3 && f.gasMeter.gasLeft == e &&
      f.gasMeter.stateGasSpilled == spill && paid.toList == inputPaid.toList &&
      observed.reverse == trace
  | _ => false

private def checkCall (s : Scenario) (codeAddress : Address) (disabled : Bool) (e : Nat)
    (baseline committed : Nat) (paidExpected : AddrSet) : Bool :=
  match run s with
  | some (.ok (.ok (c, f, paid), _), _) =>
    checkContext s c f && c.callData.toList == initCode.toList &&
      c.codeAddress == some codeAddress &&
      c.disablePrecompiles == disabled && c.code.toList == testCode.toList &&
      !c.jumpdests.contains 1 && c.jumpdests.contains 2 && c.jumpdests.contains 6 &&
      f.gasMeter.gasLeft == e && f.gasMeter.stateGasBaseline == baseline &&
      f.gasMeter.stateGasCommittedSpill == committed && paid.toList == paidExpected.toList &&
      decide (codeAddress ∈ f.accessedAddresses)
  | _ => false

private def sameHalt : ExceptionalHalt → ExceptionalHalt → Bool
  | .outOfGas, .outOfGas => true
  | .addressCollision, .addressCollision => true
  | _, _ => false

private def checkHalt (s : Scenario) (expected : ExceptionalHalt) (trace : List Event) : Bool :=
  match run s with
  | some (.ok (.error actual, world), events) =>
    sameHalt actual expected && events.reverse == trace && !world.tx.obs.accountReads.isEmpty
  | _ => false

#guard checkCreation scenarios[0]! 336400 163600 [.account (a 89)]
#guard checkCreation scenarios[1]! 500000 0 [.account (a 89), .account (a 89)]
#guard checkHalt scenarios[2]! .addressCollision [.account (a 89)]
#guard checkHalt scenarios[3]! .outOfGas [.account (a 89), .account (a 89)]
#guard checkCall scenarios[4]! (a 89) false 500000 20000 0 inputPaid
#guard checkCall scenarios[5]! coldTarget true 497000 20000 0 inputPaid
#guard checkCall scenarios[6]! (a 1) true 499900 20000 0 inputPaid
#guard checkHalt scenarios[7]! .outOfGas [.account (a 89), .code (digest (designator coldTarget))]
#guard checkHalt scenarios[8]! .outOfGas [.account (a 89)]
#guard checkCall scenarios[9]! coldTarget true 472810 0 15190 (inputPaid.insert authority)

#guard match run scenarios[10]! with
  | some (.ok (.error .outOfGas, world), _) =>
    world.tx.rev.accountWrites.contains authority &&
      world.tx.rev.codeWrites.contains (digest (designator coldTarget))
  | _ => false

#guard match run scenarios[11]! with
  | some (.error (.state (.witness (.missing (.code h)))), trace) =>
    h == digest testCode && trace.reverse == [.account (a 89), .code h]
  | _ => false

#guard match run scenarios[12]! with
  | some (.ok (.ok (c, f, paid), reached), trace) =>
    checkContext scenarios[12]! c f && c.code.size == 0 && c.codeAddress == some (a 89) &&
      !c.disablePrecompiles && f.gasMeter.gasLeft == 336400 && f.gasMeter.stateGasLeft == 0 &&
      f.gasMeter.stateGasSpilled == 163600 && reached.tx.rev.accountWrites.isEmpty &&
      paid.toList == inputPaid.toList && trace.reverse == List.replicate 3 (.account (a 89))
  | _ => false

private def authorizedCreation : Scenario := {
  label := "authorized-creation"
  create := true
  authorizations := #[authorization] }

#guard match run authorizedCreation with
  | some (.error .authorizationInCreation, []) => true
  | _ => false

private def emptyAdmission : Scenario := {
  label := "empty-auth-inconsistent-meter"
  meter := ⟨11, 99, 0, -13, 5, 7⟩ }

#guard match run emptyAdmission with
  | some (.ok (.ok (_, frame, _), _), _) =>
    let g := frame.gasMeter
    g.gasLeft == 11 && g.stateGasLeft == 99 && g.stateGasBaseline == 0 &&
      g.refundCounter == -13 && g.stateGasSpilled == 5 && g.stateGasCommittedSpill == 7
  | _ => false

end STFSpec.Conformance.Vm.Runner.CreateEvmControls
