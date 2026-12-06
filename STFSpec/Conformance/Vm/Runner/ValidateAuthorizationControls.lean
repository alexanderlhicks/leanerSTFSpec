/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.State
import STFSpec.Vm.Runner

/-!
# Authorization validation controls

Library `EthConformance`. Check the complete validation result, authority
set, ordered queries and reads, and State observations through Runner.
-/

namespace STFSpec.Conformance.Vm.Runner.ValidateAuthorizationControls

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

private def provider (account : Except WitnessError (Option Account))
    (code : Except WitnessError ByteArray) : PreState Trace where
  getAccount? address := do
    modify (.account address :: ·)
    pure account
  getCode digest := do
    modify (.code digest :: ·)
    pure code
  getStorage _ _ := do
    modify (.storage :: ·)
    pure (.error (.missing .leaf))
  stateRoot _ := do
    modify (.stateRoot :: ·)
    pure (.error (.missing .leaf))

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

private def address : Address := Address.ofNat 0x000406080a0c0e10121416181a1c1e2022242628
private def authority : Address := Address.ofNat 0x3bc8287f1d872df4217283b7920d363f13cf39d8
private def prior : Address := Address.ofNat 0x7171717171717171717171717171717171717171
private def codeHash : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat 0x00112233445566778899aabbccddeeff102030405060708090a0b0c0d0e0f102)
private def oldHash : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat 97)
private def oldSlot : Address × Bytes32 := (prior, FixedBytes.ofNat 101)

private def warm : AddrSet := (∅ : AddrSet).insert prior

private def world (account : Except WitnessError (Option Account))
    (code : Except WitnessError ByteArray) : VmWorld Trace :=
  let tx := TxState.new (BlockState.new (provider account code) HashConsts.literals)
  ⟨{ tx with obs := ⟨
    (∅ : Std.HashSet Address).insert prior,
    (∅ : Std.HashSet (Address × Bytes32)).insert oldSlot,
    (∅ : Std.HashSet Hash32).insert oldHash,
    (∅ : Std.HashSet Address).insert prior⟩ }⟩

private def current (nonce : Nat) : Account := ⟨nonce, U256.ofNat 103, codeHash⟩

private def authorization (chain nonce parity r s : Nat) : Authorization :=
  ⟨U256.ofNat chain, address, U64.ofNat nonce, U8.ofNat parity, U256.ofNat r, U256.ofNat s⟩

private def matching : Authorization :=
  authorization 19 37 1
    0x5b632b4d0726e64b066fb3aecee824c6542f945533e5a9a7d4e4bb5700fb6af2
    0x373e539cd239c80a9386176d17d8c8e6f3ce0ebc5097f392b3c732c58d610bc7

private def wildcard : Authorization :=
  authorization 0 37 1
    0xfc8c7d28a7f4cdb3537d8fce496d10aa53c9e777cd4aea7c05157a4fa39061c5
    0x450bdd7f2d168f2d2ddce30f2d9b3267adfde7cd039867d8f02b26823ad87df6

private def wrongChain : Authorization :=
  authorization (2 ^ 64 + 19) 37 0
    0x4718172e48c585a7ec9e0bb8fe891f83a8f5b09af75a51e62bfaf81a8eda768d
    0x231cfaa552dd9e2d5d47c9e0906ab7b7ec5d7853e37f6f99ff6d65176da8a073

private def maximumNonce : Authorization :=
  authorization 19 (2 ^ 64 - 1) 1
    0xe59e0dd49daef461d0bd9cf544f9c2446db813fbddd1aa0b0547296c30eb1c2
    0x12df199d40baed2b5e40af8c9e79bfa9725e8dae23a110fce0adf772797351fe

private def signingInput : List UInt8 :=
  [0x05, 0xd7, 0x13, 0x94, 0x00, 0x04, 0x06, 0x08, 0x0a, 0x0c, 0x0e, 0x10,
   0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x24, 0x26, 0x28,
   0x25]

private def wildcardInput : List UInt8 :=
  [0x05, 0xd7, 0x80, 0x94, 0x00, 0x04, 0x06, 0x08, 0x0a, 0x0c, 0x0e, 0x10,
   0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x24, 0x26, 0x28,
   0x25]

private def publicKey : List UInt8 :=
  [0x2f, 0xa2, 0x10, 0x4d, 0x6b, 0x38, 0xd1, 0x1b, 0x02, 0x30, 0x01, 0x05,
   0x59, 0x87, 0x91, 0x24, 0xe4, 0x2a, 0xb8, 0xdf, 0xef, 0xf5, 0xff, 0x29,
   0xdc, 0x9c, 0xda, 0xdd, 0x4e, 0xca, 0xcc, 0x3f, 0x02, 0xde, 0x10, 0x68,
   0x29, 0x5d, 0xd8, 0x65, 0xb6, 0x45, 0x69, 0x33, 0x5b, 0xd5, 0xdd, 0x80,
   0x18, 0x1d, 0x70, 0xec, 0xfc, 0x88, 0x26, 0x48, 0x42, 0x3b, 0xa7, 0x6b,
   0x53, 0x2b, 0x7d, 0x67]

private def designator : List UInt8 :=
  [0xef, 0x01, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
   0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13]

private def reads (input : List UInt8) : List Event :=
  [.keccak input, .keccak publicKey, .account authority, .code codeHash]

private def checkObservations (obs : TxObs) (reachedReads : Bool) : Bool :=
  let expectedSize := if reachedReads then 2 else 1
  obs.accountReads.size == expectedSize && obs.accountReads.contains prior &&
    obs.accountReads.contains authority == reachedReads &&
    obs.codeReads.size == expectedSize && obs.codeReads.contains oldHash &&
    obs.codeReads.contains codeHash == reachedReads &&
    obs.storageReads.size == 1 && obs.storageReads.contains oldSlot &&
    obs.createdAccounts.size == 1 && obs.createdAccounts.contains prior

private def validate (auth : Authorization) (world : VmWorld Trace) :=
  (((validateAuthorization env block warm auth).run world).run).run []

private def check (auth : Authorization) (nonce : Nat) (code : List UInt8)
    (expected : Option Address) (reachedReads : Bool) (trace : List Event) : Bool :=
  match validate auth (world (.ok (some (current nonce))) (.ok (ByteArray.mk code.toArray))) with
  | (.ok ((result, afterWarm), after), actualTrace) =>
    let expectedWarm := if reachedReads then warm.insert authority else warm
    result == expected && afterWarm.toList == expectedWarm.toList &&
      checkObservations after.tx.obs reachedReads && actualTrace.reverse == trace
  | _ => false

#guard check wrongChain 37 [] none false []
#guard check maximumNonce 37 [] none false []
#guard check (authorization 19 37 2 0 0) 37 [] none false []
#guard check (authorization 19 37 1 35 1) 37 [] none false [.keccak signingInput]
#guard check matching 37 [] (some authority) true (reads signingInput)
#guard check wildcard 37 designator (some authority) true (reads wildcardInput)
#guard check matching 37 (designator.take 22) none true (reads signingInput)
#guard check matching 36 [] none true (reads signingInput)

-- Outer account failure forwards the fault without making the code read.
#guard match validate matching (world (.error (.missing .leaf)) (.ok ByteArray.empty)) with
  | (.error (.state (.witness (.missing .leaf))), trace) =>
    trace.reverse == [.keccak signingInput, .keccak publicKey, .account authority]
  | _ => false

-- Outer code failure retains its exact digest and the complete read prefix.
#guard match validate matching (world (.ok (some (current 37))) (.error (.missing (.code codeHash)))) with
  | (.error (.state (.witness (.missing (.code digest)))), trace) =>
    digest == codeHash && trace.reverse == reads signingInput
  | _ => false

end STFSpec.Conformance.Vm.Runner.ValidateAuthorizationControls
