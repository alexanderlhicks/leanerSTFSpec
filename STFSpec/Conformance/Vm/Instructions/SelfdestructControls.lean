/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Hash.KeccakQuery
import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Instructions

/-!
# SELFDESTRUCT controls

Library `EthConformance`. Check the standalone handler through the instructions facade.
Spec guidance: `STFSpec/informal/modules/EthVmInstructions.md` §2.7.
-/

namespace STFSpec.Conformance.Vm.Instructions.SelfdestructControls

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

private def addr := Address.ofNat
private def digest (n : Nat) := Hash32.ofBytes32 (FixedBytes.ofNat n)
private def origin := addr 50
private def beneficiary := addr 71
private def system := addr 77
private def topic := digest 89

private def context : FrameCtx :=
  let code := Bytes.empty
  let block : BlockEnvironment := ⟨U64.ofNat 11, 13, #[], addr 23, 29, 31,
    U256.ofNat 37, FixedBytes.ofNat 41, U64.ofNat 43, digest 47, U64.ofNat 53⟩
  let transaction : TransactionEnvironment := ⟨addr 59, addr 61, true, Bytes.empty,
    U256.ofNat 67, 71, 73, 79, 83, 89, ∅, ∅, #[], #[], none, none⟩
  ⟨STFSpec.Fork.Amsterdam.vmConfig, block, transaction, addr 1, origin, U256.zero, Bytes.empty,
    some origin, code, validJumpDestinations code, 0, by decide, false, false, false, system⟩

private def world (balance : Nat) (recipientBalance : Option Nat) (marked : Bool) : VmWorld Id :=
  let consts := { (HashConsts.query (m := Id)) with transferTopic := topic }
  let missing : WitnessError := .missing (.node (digest 88))
  let provider : PreState Id :=
    ⟨fun _ => .ok none, fun _ _ => .error missing, fun _ => .error missing, fun _ => .error missing⟩
  let tx := TxState.new (BlockState.new provider consts)
  let writes := tx.rev.accountWrites.insert origin (some ⟨3, U256.ofNat balance, digest 19⟩)
  let writes := recipientBalance.elim writes
    (fun value => writes.insert beneficiary (some ⟨4, U256.ofNat value, digest 20⟩))
  let created := if marked then tx.obs.createdAccounts.insert origin else tx.obs.createdAccounts
  ⟨{ tx with rev.accountWrites := writes, obs.createdAccounts := created }⟩

private def frame (target : Address) (available : Nat) (warm : Bool) (highBits : Nat := 0) : Frame :=
  let stack := (Stack.empty.push (U256.ofNat 113)).toOption.getD Stack.empty
  let stack := (stack.push (U256.ofNat (highBits + target.toNat))).toOption.getD stack
  let memory := (Memory.empty.expand 32 (by decide)).write 0
    (Bytes.ofList ((List.range 32).map UInt8.ofNat)) (by decide)
  let addresses : AddrSet := if warm then (∅ : AddrSet).insert target else ∅
  ⟨11, stack, memory, ⟨available, 1000000, 1000000, -5, 3, 13⟩, LogRope.empty,
    (∅ : AddrSet).insert (addr 67), Bytes.ofList [112,114,105,111,114], addresses, ∅⟩

private def meterFields (meter : GasMeter) : List Int :=
  [meter.gasLeft, meter.stateGasLeft, meter.stateGasBaseline, meter.refundCounter,
    meter.stateGasSpilled, meter.stateGasCommittedSpill]

private def balanceAt (reached : VmWorld Id) (address : Address) : Option Nat :=
  (reached.tx.rev.accountWrites[address]?.join).map (·.balance.toNat)

private def reachesSweep (target : Address) (initial : VmWorld Id) (entry : Frame)
    (gas : Nat) (state : Nat) (afterOrigin : Nat) (afterBeneficiary : Option Nat)
    (logs : Bool) (deletion : Bool) (ctx : FrameCtx := context) (pendingSpill : Nat := 3) : Bool :=
  match ((selfdestruct ctx entry).run initial).run with
  | .ok (.stop final output, reached) =>
    let observedLogs := final.logs.toList.map fun log =>
      (log.address.toNat, log.topics.toList.map Hash32.toNat, log.data.toList.map UInt8.toNat)
    let expectedLogs := if logs then
      [(system.toNat, [topic.toNat, origin.toNat, target.toNat], (List.replicate 31 0) ++ [5])] else []
    output.size == 0 && final.pc == 11 && final.stack.toList.map U256.toNat == [113] &&
      final.memory.toBytes == entry.memory.toBytes && final.returnData == entry.returnData &&
      meterFields final.gasMeter == [(gas : Int), (state : Int), 1000000, -5, pendingSpill, 13] &&
      final.accessedAddresses.contains target && final.accountsToDelete.contains (addr 67) &&
      final.accountsToDelete.contains origin == deletion && observedLogs == expectedLogs &&
      balanceAt reached origin == some afterOrigin && balanceAt reached beneficiary == afterBeneficiary
  | _ => false

#guard reachesSweep beneficiary (world 5 (some 7) true) (frame beneficiary 200000 false)
  192000 1000000 0 (some 12) true true
#guard reachesSweep beneficiary (world 5 (some 7) true) (frame beneficiary 200000 false (2 ^ 220))
  192000 1000000 0 (some 12) true true
#guard reachesSweep beneficiary (world 5 (some 7) false) (frame beneficiary 200000 true)
  195000 1000000 0 (some 12) true false
#guard reachesSweep origin (world 5 none true) (frame origin 200000 true)
  195000 1000000 5 none false true
#guard reachesSweep beneficiary (world 0 none false) (frame beneficiary 200000 false)
  192000 1000000 0 none false false
#guard reachesSweep beneficiary (world 5 none true) (frame beneficiary 200000 false)
  183000 816400 0 (some 5) true true
#guard reachesSweep beneficiary (world 5 none true) (frame beneficiary 200000 false)
  183000 999923 0 (some 5) true true
  { context with config := { context.config with
      costs.zero := 7, stateCosts := StateGasCosts.mk 11 7 5 3 } }

private def deniedAtRawSeed : Bool :=
  let ctx := { context with config.costs.zero := 7 }
  let entry := frame beneficiary 5006 true
  match ((selfdestruct ctx entry).run (world 5 (some 7) false)).run with
  | .ok (.halt final .outOfGas, reached) =>
    meterFields final.gasMeter == meterFields entry.gasMeter &&
      final.stack.toList.map U256.toNat == [113] &&
      reached.tx.obs.accountReads.toList.map Address.toNat == [beneficiary.toNat] &&
      balanceAt reached origin == some 5 && balanceAt reached beneficiary == some 7 &&
      final.logs.toList.isEmpty
  | _ => false

#guard deniedAtRawSeed
#guard reachesSweep beneficiary (world 5 (some 7) false) (frame beneficiary 5006 true)
  6 1000000 0 (some 12) true false

private def staticStopsBeforePop : Bool :=
  let ctx := { context with isStatic := true }
  let entry := { frame beneficiary 0 false with stack := Stack.empty }
  let initial := world 5 (some 7) false
  match ((selfdestruct ctx entry).run initial).run with
  | .ok (.halt final .writeInStaticContext, reached) =>
    final.stack.toList.isEmpty && meterFields final.gasMeter == meterFields entry.gasMeter &&
      reached.tx.obs.accountReads.isEmpty
  | _ => false

#guard staticStopsBeforePop

private def underflowStopsBeforeSentry : Bool :=
  let entry := { frame beneficiary 0 false with stack := Stack.empty }
  match ((selfdestruct context entry).run (world 5 none false)).run with
  | .ok (.halt final .stackUnderflow, reached) =>
    final.stack.toList.isEmpty && meterFields final.gasMeter == meterFields entry.gasMeter &&
      final.accessedAddresses.toList.isEmpty && reached.tx.obs.accountReads.isEmpty
  | _ => false

#guard underflowStopsBeforeSentry

private def creationContext : FrameCtx :=
  { context with config := { context.config with
      costs.zero := 7, stateCosts := StateGasCosts.mk 11 7 5 3 } }

private def accountEntries (w : VmWorld Id) : List (Nat × Option (List Nat)) :=
  w.tx.rev.accountWrites.toList.map fun (who, account) =>
    (who.toNat, account.map fun a => [a.nonce, a.balance.toNat, a.codeHash.toNat])

private def deniesCreation (entryGas remainingGas : Nat) (warm : List Address)
    (reads : List Nat) : Bool :=
  let initial := world 5 none true
  let entry := { frame beneficiary entryGas false with gasMeter.stateGasLeft := 2 }
  match ((selfdestruct creationContext entry).run initial).run with
  | .ok (.halt final .outOfGas, reached) =>
    final.pc == entry.pc && final.stack.toList.map U256.toNat == [113] &&
      final.memory.toBytes == entry.memory.toBytes && final.returnData == entry.returnData &&
      meterFields final.gasMeter == [(remainingGas : Int), 2, 1000000, -5, 3, 13] &&
      final.accessedAddresses.toList == warm && final.accessedStorageKeys.toList.isEmpty &&
      final.accountsToDelete.toList == [addr 67] && final.logs.toList.isEmpty &&
      accountEntries reached == accountEntries initial &&
      (reached.tx.obs.accountReads.toList.map Address.toNat).mergeSort == reads
  | _ => false

-- The cold sentry precedes both warming and account observation.
#guard deniesCreation 7999 7999 [] []
-- Execution denial leaves the whole meter. State denial retains the execution debit.
#guard deniesCreation 16999 16999 [beneficiary] [50, 71]
#guard deniesCreation 17000 0 [beneficiary] [50, 71]
-- The 77-unit creation price spends the two-unit reservoir and spills the remaining 75.
#guard reachesSweep beneficiary (world 5 none true)
  { frame beneficiary 17075 false with gasMeter.stateGasLeft := 2 }
  0 0 0 (some 5) true true creationContext 78

private def lookupFault (initial : VmWorld Id) (location : Address) (gas : Nat) : Bool :=
  let pre := initial.tx.block.preState
  let missing : WitnessError := .missing (.node (digest 88))
  let accountLookup (a : Address) : Except WitnessError (Option Account) :=
    if a = location then .error missing else pre.getAccount? a
  let provider : PreState Id := { pre with getAccount? := accountLookup }
  let withFault : VmWorld Id := ⟨{ initial.tx with block.preState := provider }⟩
  match ((selfdestruct context (frame beneficiary gas false)).run withFault).run with
  | .error (.state (.witness (.missing (.node hash)))) => hash == digest 88
  | _ => false

private def withoutOrigin (w : VmWorld Id) : VmWorld Id :=
  ⟨{ w.tx with rev.accountWrites := w.tx.rev.accountWrites.erase origin }⟩

-- The beneficiary and dead-beneficiary origin lookups precede either payment.
#guard lookupFault (world 5 none false) beneficiary 8000
#guard lookupFault (withoutOrigin (world 5 none false)) origin 8000
-- A live beneficiary skips the first origin read. The paid origin read can still fail.
#guard lookupFault (withoutOrigin (world 5 (some 7) false)) origin 8000

end STFSpec.Conformance.Vm.Instructions.SelfdestructControls
