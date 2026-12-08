/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.State
import STFSpec.Vm.Runner

/-!
# Authorization fold controls

Library `EthConformance`. Use the actual Runner facade and pinned source
controls to check delegation, clearing, admission, repeated prices,
complete meters and State effects.
-/

namespace STFSpec.Conformance.Vm.Runner.SetDelegationControls

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

private inductive Event where
  | keccak (input : List UInt8)
  | account (address : Address)
  | code (digest : Hash32)
  | storage
  | stateRoot
  deriving BEq

private abbrev Trace := _root_.StateM (List Event)

private local instance : KeccakQuery Trace where
  keccak input trace :=
    (KeccakQuery.keccak (m := Id) input, .keccak input.data.toList :: trace)

private def emptyTable : PrecompileTable Trace where
  lookup _ := none
  addresses := ∅
  lookup_iff _ := by
    simp only [Option.isSome_none, Bool.false_eq_true, Std.ExtTreeSet.not_mem_empty]
  meter_law _ _ _ _ h := by contradiction

private def env : RunnerEnv Trace :=
  ⟨emptyTable, STFSpec.Fork.Amsterdam.vmConfig, Address.ofNat 41⟩

private def block : BlockEnvironment :=
  ⟨U64.ofNat 19, 43, #[], Address.ofNat 47, 53, 59, U256.ofNat 61, FixedBytes.ofNat 67,
    U64.ofNat 71, Hash32.ofBytes32 (FixedBytes.ofNat 73), U64.ofNat 79⟩

private def transaction (create : Bool) (auths : Array Authorization) : TransactionEnvironment :=
  ⟨Address.ofNat 83, Address.ofNat 89, create, Bytes.empty, U256.ofNat 97,
    101, 103, 107, 109, 113, ∅, ∅, #[], auths, none, none⟩

private def hash (value : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat value)

private def authority : Address := Address.ofNat 0x3bc8287f1d872df4217283b7920d363f13cf39d8
private def priorAddress : Address := Address.ofNat 0x7171717171717171717171717171717171717171
private def oldHash : Hash32 := hash 0xef9f664e16ed9b2725362373e1a495d92edd60c14c5386774e16645d576eca24
private def firstHash : Hash32 := hash 0xade69950d20ce3c6a648028907cf643ff18fd652552dc1d9af7bc31cb5972fd9
private def secondHash : Hash32 := hash 0x8f3d21c9377b7fc14f21885c71bcb840c20079dc42a5c8feb6691a18ac079903

private def setInput : List UInt8 :=
  [0x05, 0xd7, 0x13, 0x94, 0x00, 0x04, 0x06, 0x08, 0x0a, 0x0c, 0x0e, 0x10,
   0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x24, 0x26, 0x28,
   0x80]

private def clearInitialInput : List UInt8 :=
  [0x05, 0xd7, 0x13, 0x94, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x80]

private def clearInput : List UInt8 :=
  [0x05, 0xd7, 0x13, 0x94, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01]

private def setAgainInput : List UInt8 :=
  [0x05, 0xd7, 0x13, 0x94, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
   0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13,
   0x02]

private def mismatchedNonceInput : List UInt8 :=
  [0x05, 0xd7, 0x13, 0x94, 0x00, 0x04, 0x06, 0x08, 0x0a, 0x0c, 0x0e, 0x10,
   0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x24, 0x26, 0x28,
   0x01]

private def publicKey : List UInt8 :=
  [0x2f, 0xa2, 0x10, 0x4d, 0x6b, 0x38, 0xd1, 0x1b, 0x02, 0x30, 0x01, 0x05,
   0x59, 0x87, 0x91, 0x24, 0xe4, 0x2a, 0xb8, 0xdf, 0xef, 0xf5, 0xff, 0x29,
   0xdc, 0x9c, 0xda, 0xdd, 0x4e, 0xca, 0xcc, 0x3f, 0x02, 0xde, 0x10, 0x68,
   0x29, 0x5d, 0xd8, 0x65, 0xb6, 0x45, 0x69, 0x33, 0x5b, 0xd5, 0xdd, 0x80,
   0x18, 0x1d, 0x70, 0xec, 0xfc, 0x88, 0x26, 0x48, 0x42, 0x3b, 0xa7, 0x6b,
   0x53, 0x2b, 0x7d, 0x67]

private def oldCode : List UInt8 :=
  [0xef, 0x01, 0x00, 0x71, 0x71, 0x71, 0x71, 0x71, 0x71, 0x71, 0x71, 0x71,
   0x71, 0x71, 0x71, 0x71, 0x71, 0x71, 0x71, 0x71, 0x71, 0x71, 0x71]

private def firstCode : List UInt8 :=
  [0xef, 0x01, 0x00, 0x00, 0x04, 0x06, 0x08, 0x0a, 0x0c, 0x0e, 0x10, 0x12,
   0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x24, 0x26, 0x28]

private def secondCode : List UInt8 :=
  [0xef, 0x01, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13]

private def provider (account : Option Account) : PreState Trace where
  getAccount? address := do
    modify (.account address :: ·)
    pure (.ok account)
  getCode digest := do
    modify (.code digest :: ·)
    if digest = oldHash then pure (.ok (ByteArray.mk oldCode.toArray))
    else pure (.error (.missing (.code digest)))
  getStorage _ _ := do
    modify (.storage :: ·)
    pure (.error (.missing .leaf))
  stateRoot _ := do
    modify (.stateRoot :: ·)
    pure (.error (.missing .leaf))

private def world (account : Option Account) : VmWorld Trace :=
  ⟨TxState.new (BlockState.new (provider account) HashConsts.literals)⟩

private def existing : Account := ⟨0, U256.ofNat 19, HashConsts.literals.emptyCodeHash⟩
private def delegated : Account := ⟨0, U256.zero, oldHash⟩

private def paid (alreadyPaid : Bool) : AddrSet :=
  let initial := (∅ : AddrSet).insert priorAddress
  if alreadyPaid then initial.insert authority else initial

private def meter (gas reservoir baseline : Nat) : GasMeter :=
  ⟨gas, reservoir, baseline, -13, 5, 7⟩

private abbrev MeterFields := Nat × Nat × Nat × Int × Nat × Nat

private def fields (g : GasMeter) : MeterFields :=
  (g.gasLeft, g.stateGasLeft, g.stateGasBaseline, g.refundCounter, g.stateGasSpilled,
    g.stateGasCommittedSpill)

private abbrev AccountFields := Nat × Nat × Hash32

private def accountFields (a : Account) : AccountFields := (a.nonce, a.balance.toNat, a.codeHash)

private structure ExpectedState where
  accounts : List (Address × Option AccountFields) := []
  code : List (Hash32 × List UInt8) := []
  accountReads : List Address := []
  codeReads : List Hash32 := []
  storageClears : List Address := []

private def hasState (actual : TxState Trace) (expected : ExpectedState) : Bool :=
  actual.rev.accountWrites.toList.map (fun (a, v) => (a, v.map accountFields)) == expected.accounts &&
    actual.rev.accountOrder.toList == expected.accounts.map Prod.fst &&
    actual.rev.codeWrites.toList.map (fun (h, code) => (h, code.data.toList)) == expected.code &&
    actual.rev.storageClears.toList == expected.storageClears &&
    actual.rev.storageWrites.isEmpty && actual.rev.storageAddressOrder.toList.isEmpty &&
    actual.rev.storageSlotOrder.isEmpty && actual.rev.transient.isEmpty &&
    actual.obs.accountReads.toList == expected.accountReads &&
    actual.obs.codeReads.toList == expected.codeReads &&
    actual.obs.storageReads.isEmpty && actual.obs.createdAccounts.isEmpty

private def run (create : Bool) (auths : Array Authorization) (account : Option Account)
    (alreadyPaid : Bool) (entry : GasMeter) :=
  (((setDelegation env block (transaction create auths) (paid alreadyPaid) entry).run
    (world account)).run).run []

private def checkSuccess (auths : Array Authorization) (account : Option Account) (alreadyPaid : Bool)
    (entry : GasMeter) (expected : MeterFields) (warm expectedPaid : List Address)
    (state : ExpectedState) (trace : List Event) : Bool :=
  match run false auths account alreadyPaid entry with
  | (.ok (.ok (warmActual, paidActual, after), reached), actualTrace) =>
    fields after.val == expected && warmActual.toList == warm && paidActual.toList == expectedPaid &&
      hasState reached.tx state && actualTrace.reverse == trace
  | _ => false

private def checkOog (auths : Array Authorization) (account : Option Account) (entry : GasMeter)
    (state : ExpectedState) (trace : List Event) : Bool :=
  match run false auths account false entry with
  | (.ok (.error .outOfGas, reached), actualTrace) =>
    hasState reached.tx state && actualTrace.reverse == trace
  | _ => false

private def rejectsCreation (auths : Array Authorization) : Bool :=
  match run true auths none false (meter 0 0 0) with
  | (.error .authorizationInCreation, []) => true
  | _ => false

private theorem useReturnedBound {g : GasMeter} (input : g.stateGasLeft ≤ g.stateGasBaseline)
    (out : {g' : GasMeter // g.stateGasLeft ≤ g.stateGasBaseline → g'.stateGasLeft ≤ g'.stateGasBaseline}) :
    out.val.stateGasLeft ≤ out.val.stateGasBaseline :=
  out.property input

private def authorization (chain : Nat) (destination : Address) (nonce parity r s : Nat) : Authorization :=
  ⟨U256.ofNat chain, destination, U64.ofNat nonce, U8.ofNat parity, U256.ofNat r, U256.ofNat s⟩

private def setInitial : Authorization :=
  authorization 19 (Address.ofNat 0x000406080a0c0e10121416181a1c1e2022242628) 0 0
    0xb44c5eb03f8530600fe75b2aca8054a8c1dada98187232f3bac533a06e6bb416
    0x4fcd4bf1585eddecc28d5b26efba8b3bd52acd279daad81c2b16ec59753475a8

private def clearInitial : Authorization :=
  authorization 19 NULL_ADDRESS 0 1
    0x50f9872d60cda54cc016d2080d53dee285122508588beb962c9742af43016b28
    0x3571364a40561624eb88089aa91ead9b9907170d3bef98bead2691f8f1586b24

private def clearNext : Authorization :=
  authorization 19 NULL_ADDRESS 1 0
    0x5c7445c8132da23045de858677ef87cb7a0dd1c3991ad7f83633007a09498fc3
    0x5e9308540d24989e39fa36c19cbfebb87dd3becb7505449765581121a3e8cd59

private def setAgain : Authorization :=
  authorization 19 (Address.ofNat 0x000102030405060708090a0b0c0d0e0f10111213) 2 1
    0x9bdd1b022f080afc416d55ae4e1e817fb2c6713da268cefc2b530d27e03901a
    0x16428deacd03b7b35666d6c74da409178aba65dd4e1793bc29f72b34042cd3a4

private def wrongChain : Authorization :=
  authorization 31 (Address.ofNat 0x000406080a0c0e10121416181a1c1e2022242628) 0 1
    0x4c1600845644161a6acb86e0219765a65f7b65f68351b04e685ed5634f457ce4
    0x2c4c7ab4059291731b8987a14dd82669e619defe99e34a19b1aeee6b7ea7a2ea

private def wrongNonce : Authorization :=
  authorization 19 (Address.ofNat 0x000406080a0c0e10121416181a1c1e2022242628) 1 1
    0xea989ac0f42a20349a9e9ac1f0d93d1468d310e3c95208d69bc5fd5c5f55ed0e
    0x39fa8ccd5ee7e327401667fac3a04810b938b489d45c9e4d75bcc68784554c8d

-- Create empty.
#guard rejectsCreation #[]

-- Create nonempty.
#guard rejectsCreation #[wrongChain]

-- Empty raw.
#guard checkSuccess #[] none false (meter 17 40 4)
  (17, 40, 4, -13, 5, 7) [] [priorAddress]
  {}
  []

-- Wrong chain.
#guard checkSuccess #[wrongChain] none false (meter 17 40 4)
  (17, 40, 4, -13, 5, 7) [] [priorAddress]
  {}
  []

-- Nonce rejected after recovery.
#guard checkSuccess #[wrongNonce] (some existing) false (meter 17 40 4)
  (17, 40, 4, -13, 5, 7) [authority] [priorAddress]
  { accountReads := [authority] }
  [.keccak mismatchedNonceInput, .keccak publicKey, .account authority]

-- New account.
#guard checkSuccess #[setInitial] none false (meter 10000 230000 240000)
  (1000, 11210, 240000, -13, 5, 7) [authority] [authority, priorAddress]
  { accounts := [(authority, some (1, 0, firstHash))],
    code := [(firstHash, firstCode)],
    accountReads := [authority] }
  [.keccak setInput, .keccak publicKey, .account authority, .account authority,
   .account authority, .keccak firstCode, .account authority]

-- Repeated write clear.
#guard checkSuccess #[setInitial, clearNext] (some existing) false (meter 10000 50000 55000)
  (1000, 14810, 55000, -13, 5, 7) [authority] [authority, priorAddress]
  { accounts := [(authority, some (2, 19, HashConsts.literals.emptyCodeHash))],
    code := [(firstHash, firstCode)],
    accountReads := [authority] }
  [.keccak setInput, .keccak publicKey, .account authority, .account authority,
   .account authority, .keccak firstCode, .account authority, .keccak clearInput,
   .keccak publicKey, .account authority, .keccak []]

-- Set clear set.
#guard checkSuccess #[setInitial, clearNext, setAgain] (some existing) false (meter 10000 50000 55000)
  (1000, 14810, 55000, -13, 5, 7) [authority] [authority, priorAddress]
  { accounts := [(authority, some (3, 19, secondHash))],
    code := [(secondHash, secondCode), (firstHash, firstCode)],
    accountReads := [authority] }
  [.keccak setInput, .keccak publicKey, .account authority, .account authority,
   .account authority, .keccak firstCode, .account authority, .keccak clearInput,
   .keccak publicKey, .account authority, .keccak [], .keccak setAgainInput,
   .keccak publicKey, .account authority, .keccak secondCode]

-- Preexisting designator.
#guard checkSuccess #[setInitial] (some delegated) true (meter 17 31 31)
  (17, 31, 31, -13, 5, 7) [authority] [authority, priorAddress]
  { accounts := [(authority, some (1, 0, firstHash))],
    code := [(firstHash, firstCode)],
    accountReads := [authority],
    codeReads := [oldHash] }
  [.keccak setInput, .keccak publicKey, .account authority, .code oldHash,
   .account authority, .account authority, .code oldHash, .keccak firstCode,
   .account authority]

-- Clear preexisting designator.
#guard checkSuccess #[clearInitial] (some delegated) true (meter 17 31 31)
  (17, 31, 31, -13, 5, 7) [authority] [authority, priorAddress]
  { accounts := [(authority, some (1, 0, HashConsts.literals.emptyCodeHash))],
    accountReads := [authority],
    codeReads := [oldHash],
    storageClears := [authority] }
  [.keccak clearInitialInput, .keccak publicKey, .account authority, .code oldHash,
   .account authority, .account authority, .code oldHash, .keccak [],
   .account authority]

-- New account oog.
#guard checkOog #[setInitial] none (meter 0 0 0)
  { accountReads := [authority] }
  [.keccak setInput, .keccak publicKey, .account authority, .account authority]

-- First write oog.
#guard checkOog #[setInitial] (some existing) (meter 8999 50000 50000)
  { accountReads := [authority] }
  [.keccak setInput, .keccak publicKey, .account authority, .account authority]

-- New designator oog.
#guard checkOog #[setInitial] (some existing) (meter 9000 0 0)
  { accountReads := [authority] }
  [.keccak setInput, .keccak publicKey, .account authority, .account authority,
   .account authority]

end STFSpec.Conformance.Vm.Runner.SetDelegationControls
