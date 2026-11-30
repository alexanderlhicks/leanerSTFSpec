/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.State
import STFSpec.Vm.Instructions

/-!
# Standalone SSTORE controls

Library `EthConformance`. Check the whole frame, stored words, read
observations and provider calls through the public facades.
-/

namespace STFSpec.Conformance.Vm.Instructions.SstoreControls

open STFSpec.Base STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

example {m : Type → Type} [Monad m] : Handler m := sstore

private inductive Event where
  | account (address : Address)
  | storage (address : Address) (key : Bytes32)
  | other
  deriving BEq

private abbrev Trace := StateT (List Event) Id

private def target : Address := Address.ofNat (2 ^ 160 - 1)
private def other : Address := Address.ofNat 41
private def keyWord : Nat := 2 ^ 251 + 2 ^ 145 + 2 ^ 64 + 257
private def key : Bytes32 := FixedBytes.ofNat keyWord
private def otherKey : Bytes32 := FixedBytes.ofNat 257
private def slot : Address × Bytes32 := (target, key)
private def otherSlot : Address × Bytes32 := (other, key)
private def hash (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)
private def marker : Hash32 := hash 61
private def accountFault : WitnessError := .missing (.node (hash 73))
private def originalFault : WitnessError := .missing (.node (hash 79))
private def currentFault : WitnessError := .missing (.node (hash 83))

private def context (isStatic : Bool) (config : VmConfig := Fork.Amsterdam.vmConfig) :
    FrameCtx :=
  let block : BlockEnvironment :=
    ⟨U64.ofNat 11, 13, #[hash 17, hash 19], Address.ofNat 23, 29, 31,
      U256.ofNat 37, FixedBytes.ofNat 41, U64.ofNat 43, hash 47, U64.ofNat 53⟩
  let tx : TransactionEnvironment :=
    ⟨Address.ofNat 59, other, true, Bytes.ofList [0, 128, 0], U256.ofNat 67, 71, 73,
      79, 83, 89, ∅, ∅, #[], #[], some 0, some (hash 97)⟩
  ⟨config, block, tx, other, target, U256.max, Bytes.ofList [255, 0, 128],
    some other, Bytes.ofList [85], validJumpDestinations (Bytes.ofList [85, 0, 91]),
    7, by decide, true, isStatic, false, Address.ofNat 107⟩

private def entry (stack : Stack) (warm : Bool) (gas reservoir : Nat) : Frame :=
  let log : Log := ⟨other, #[hash 3, hash 7], Bytes.ofList [255, 0, 128]⟩
  let slots : SlotSet := ((∅ : SlotSet).insert otherSlot).insert (target, otherKey)
  ⟨31, stack, Memory.empty.expand 32 (by decide), ⟨gas, reservoir, 200000, 19, 700, 11⟩,
    .concat (.leaf [log]) (.leaf [log]), (∅ : AddrSet).insert target,
    Bytes.ofList [0, 255, 128], (∅ : AddrSet).insert other,
    if warm then slots.insert slot else slots⟩

private def putSlot (slots : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256))
    (key : Bytes32) (value : U256) : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256) :=
  slots.insert target ((slots[target]?.getD ∅).insert key value)

private def observe {α : Type} (event : Event) (answer : α) : Trace α := do
  modify (fun events ↦ events ++ [event])
  pure answer

private def storageValue (original current : Option Nat)
    (account : Except WitnessError (Option Account))
    (faultAt : Option Nat) : VmWorld Trace :=
  let provider : PreState Trace :=
    ⟨fun a ↦ observe (.account a) account,
      fun a k ↦ do
        let calls ← get
        let count := calls.length + 1
        observe (.storage a k) <|
          if faultAt == some count then
            .error (if count == 1 then originalFault else currentFault)
          else .ok (U256.ofNat 17),
      fun _ ↦ observe .other (.error accountFault),
      fun _ ↦ observe .other (.error accountFault)⟩
  let sentinelAccount : Account := ⟨7, U256.ofNat 9, marker⟩
  let block := BlockState.new provider ⟨hash 107, hash 109, hash 113, hash 127⟩
  let block := { block with
    accountWrites := block.accountWrites.insert other (some sentinelAccount)
    accountOrder := block.accountOrder.record other
    storageWrites := match original with
      | none => putSlot block.storageWrites otherKey U256.max
      | some word => putSlot (putSlot block.storageWrites otherKey U256.max) key (U256.ofNat word)
    storageAddressOrder := block.storageAddressOrder.record target
    storageSlotOrder := block.storageSlotOrder.insert target
      (let order := WriteOrder.empty.record otherKey
       if original.isSome then order.record key else order)
    codeWrites := block.codeWrites.insert marker ⟨#[0, 255]⟩
    storageClears := block.storageClears.insert other
    accountReads := block.accountReads.insert other
    storageReads := block.storageReads.insert otherSlot
    codeReads := block.codeReads.insert marker
    oldestAncestorOffset := some 3 }
  let tx := TxState.new block
  ⟨{ tx with
    rev.accountWrites := tx.rev.accountWrites.insert other none
    rev.accountOrder := tx.rev.accountOrder.record other
    rev.storageWrites := match current with
      | none => tx.rev.storageWrites.insert other ((∅ : Std.ExtTreeMap Bytes32 U256).insert
          otherKey (U256.ofNat 37))
      | some word =>
        putSlot (putSlot tx.rev.storageWrites otherKey (U256.ofNat 37)) key (U256.ofNat word)
    rev.storageAddressOrder := tx.rev.storageAddressOrder.record
      (if current.isSome then target else other)
    rev.storageSlotOrder := tx.rev.storageSlotOrder.insert (if current.isSome then target else other)
      (let order := WriteOrder.empty.record otherKey
       if current.isSome then order.record key else order)
    rev.codeWrites := tx.rev.codeWrites.insert marker ⟨#[255, 0, 128]⟩
    rev.storageClears := tx.rev.storageClears.insert other
    rev.transient := tx.rev.transient.insert otherSlot U256.max
    obs.accountReads := tx.obs.accountReads.insert other
    obs.storageReads := tx.obs.storageReads.insert otherSlot
    obs.codeReads := tx.obs.codeReads.insert marker
    obs.createdAccounts := tx.obs.createdAccounts.insert other }⟩

private def present : Except WitnessError (Option Account) :=
  .ok (some ⟨1, U256.ofNat 2, marker⟩)

private def stackOf (words : List Nat) : Except ExceptionalHalt Stack :=
  words.reverse.foldlM (fun stack word ↦ stack.push (U256.ofNat word)) Stack.empty

private def run (ctx : FrameCtx) (f : Frame) (w : VmWorld Trace) :=
  Id.run <| (((sstore ctx f).run w).run).run []

private abbrev MeterFields := Nat × Nat × Nat × Int × Nat × Nat

private def meter (gas : GasMeter) : MeterFields :=
  (gas.gasLeft, gas.stateGasLeft, gas.stateGasBaseline, gas.refundCounter,
    gas.stateGasSpilled, gas.stateGasCommittedSpill)

private def frameMatches (before after : Frame) (pc : Nat) (words : List Nat) (warm : Bool)
    (expected : MeterFields) : Bool :=
  let logs (f : Frame) := f.logs.toList.map (fun log ↦ (log.address, log.topics, log.data))
  let expectedSlots : SlotSet := ((∅ : SlotSet).insert otherSlot).insert (target, otherKey)
  let expectedSlots := if warm then expectedSlots.insert slot else expectedSlots
  after.pc == pc && after.stack.toList.map U256.toNat == words &&
    meter after.gasMeter == expected && after.accessedStorageKeys.toList == expectedSlots.toList &&
    after.memory.toBytes == before.memory.toBytes && logs after == logs before &&
    after.returnData == before.returnData &&
    after.accountsToDelete.toList == before.accountsToDelete.toList &&
    after.accessedAddresses.toList == before.accessedAddresses.toList

private def sameSet {α : Type} [BEq α] [Hashable α] (left right : Std.HashSet α) : Bool :=
  left.size == right.size && left.toList.all right.contains

private def storageEntries (slots : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)) :
    List (Address × List (Bytes32 × U256)) :=
  slots.toList.map (fun (a, words) ↦ (a, words.toList))

private def slotOrderEntries (slots : Std.ExtTreeMap Address (WriteOrder Bytes32)) :
    List (Address × List Bytes32) :=
  slots.toList.map (fun (a, order) ↦ (a, order.toList))

private def accountEntries (accounts : Std.ExtTreeMap Address (Option Account)) :
    List (Address × Option (Nat × U256 × Hash32)) :=
  accounts.toList.map (fun (a, account) ↦ (a, account.map (fun v ↦ (v.nonce, v.balance, v.codeHash))))

private def blockMatches (old new : BlockState Trace) : Bool :=
  new.consts.emptyCodeHash == old.consts.emptyCodeHash &&
    new.consts.emptyTrieRoot == old.consts.emptyTrieRoot &&
    new.consts.emptyOmmerHash == old.consts.emptyOmmerHash &&
    new.consts.transferTopic == old.consts.transferTopic &&
    accountEntries new.accountWrites == accountEntries old.accountWrites &&
    new.accountOrder.toList == old.accountOrder.toList &&
    storageEntries new.storageWrites == storageEntries old.storageWrites &&
    new.storageAddressOrder.toList == old.storageAddressOrder.toList &&
    slotOrderEntries new.storageSlotOrder == slotOrderEntries old.storageSlotOrder &&
    new.codeWrites.toList == old.codeWrites.toList &&
    new.storageClears.toList == old.storageClears.toList &&
    sameSet new.accountReads old.accountReads && sameSet new.storageReads old.storageReads &&
    sameSet new.codeReads old.codeReads && new.oldestAncestorOffset == old.oldestAncestorOffset

private def stateMatches (before after : VmWorld Trace) (read : Bool)
    (written : Option U256) : Bool :=
  let old := before.tx
  let new := after.tx
  let expectedSlots := written.elim old.rev.storageWrites (putSlot old.rev.storageWrites key)
  let expectedOrder := written.elim old.rev.storageSlotOrder (fun _ ↦
    old.rev.storageSlotOrder.insert target ((old.rev.storageSlotOrder[target]?.getD
      WriteOrder.empty).record key))
  let expectedAddresses := if written.isSome then old.rev.storageAddressOrder.record target
    else old.rev.storageAddressOrder
  let expectedAccounts := if written.isSome then old.obs.accountReads.insert target else old.obs.accountReads
  let expectedReads := if read then old.obs.storageReads.insert slot else old.obs.storageReads
  blockMatches old.block new.block &&
    accountEntries new.rev.accountWrites == accountEntries old.rev.accountWrites &&
    new.rev.accountOrder.toList == old.rev.accountOrder.toList &&
    storageEntries new.rev.storageWrites == storageEntries expectedSlots &&
    new.rev.storageAddressOrder.toList == expectedAddresses.toList &&
    slotOrderEntries new.rev.storageSlotOrder == slotOrderEntries expectedOrder &&
    new.rev.codeWrites.toList == old.rev.codeWrites.toList &&
    new.rev.storageClears.toList == old.rev.storageClears.toList &&
    new.rev.transient.toList == old.rev.transient.toList &&
    sameSet new.obs.accountReads expectedAccounts && sameSet new.obs.storageReads expectedReads &&
    sameSet new.obs.codeReads old.obs.codeReads && sameSet new.obs.createdAccounts old.obs.createdAccounts

private def paid (ctx : FrameCtx) (world : VmWorld Trace) (next : Nat) (cold : Bool)
    (gas reservoir : Nat) (calls : List Event) (expected : MeterFields) : Bool := Id.run do
  let .ok stack := stackOf [keyWord, next, 19] | return false
  let frame := entry stack (!cold) gas reservoir
  match run ctx frame world with
  | (.ok (.continue after, result), trace) =>
    return trace == calls && frameMatches frame after 32 [19] true expected &&
      stateMatches world result true (some (U256.ofNat next))
  | _ => return false

private def exactPaid (original current next : Nat) (cold : Bool) (expected : MeterFields) : Bool :=
  paid (context false) (storageValue (some original) (some current) present none)
    next cold 200000 200000 [.account target] expected

private def sameHalt (actual expected : ExceptionalHalt) : Bool :=
  match actual, expected with
  | .writeInStaticContext, .writeInStaticContext => true
  | .stackUnderflow, .stackUnderflow => true
  | .outOfGas, .outOfGas => true
  | _, _ => false

private def halt (ctx : FrameCtx) (world : VmWorld Trace) (words residual : List Nat)
    (gas reservoir : Nat) (cause : ExceptionalHalt) (reachedRead : Bool)
    (expected : MeterFields) : Bool := Id.run do
  let .ok stack := stackOf words | return false
  let frame := entry stack false gas reservoir
  match run ctx frame world with
  | (.ok (.halt after reason, result), trace) =>
    return sameHalt reason cause && trace.isEmpty &&
      frameMatches frame after 31 residual reachedRead expected &&
      stateMatches world result reachedRead none
  | _ => return false

private def sameFault (actual expected : StateError) : Bool :=
  match actual, expected with
  | .storageOnMissingAccount, .storageOnMissingAccount => true
  | .witness (.missing (.node actual)), .witness (.missing (.node expected)) => actual == expected
  | _, _ => false

private def fault (world : VmWorld Trace) (next : Nat) (calls : List Event)
    (expected : StateError) : Bool := Id.run do
  let .ok stack := stackOf [keyWord, next, 19] | return false
  match run (context false) (entry stack false 200000 200000) world with
  | (.error (.state error), trace) => return sameFault error expected && trace == calls
  | _ => return false

private def repricedSentry : VmConfig :=
  let cfg := Fork.Amsterdam.vmConfig
  { cfg with costs := { cfg.costs with zero := 7, coldStorageAccess := 2300 } }

private def zeroCredit : VmConfig :=
  let cfg := Fork.Amsterdam.vmConfig
  { cfg with stateCosts := { cfg.stateCosts with costPerStateByte := 0 } }

private def inaccessible : VmWorld Trace := storageValue none none (.error accountFault) (some 1)
private def existing (original current : Nat) : VmWorld Trace :=
  storageValue (some original) (some current) present none

#guard halt (context true) inaccessible [keyWord, 29, 19] [keyWord, 29, 19] 0 0
  .writeInStaticContext false (0, 0, 200000, 19, 700, 11)
#guard halt (context true) inaccessible [] [] 0 0
  .writeInStaticContext false (0, 0, 200000, 19, 700, 11)
#guard halt (context false) inaccessible [] [] 0 0
  .stackUnderflow false (0, 0, 200000, 19, 700, 11)
#guard halt (context false) inaccessible [keyWord] [] 0 0
  .stackUnderflow false (0, 0, 200000, 19, 700, 11)
#guard halt (context false) inaccessible [keyWord, 29, 19] [19] 2300 200000
  .outOfGas false (2300, 200000, 200000, 19, 700, 11)
#guard halt (context false repricedSentry) inaccessible [keyWord, 29, 19] [19] 2301 200000
  .outOfGas false (2301, 200000, 200000, 19, 700, 11)
#guard halt (context false) (existing 0 0) [keyWord, 29, 19] [19] 2301 200000
  .outOfGas true (2301, 200000, 200000, 19, 700, 11)
#guard halt (context false) (existing 17 17) [keyWord, 0, 19] [19] 2301 200000
  .outOfGas true (2301, 200000, 200000, 11635, 700, 11)
#guard halt (context false) (existing 0 0) [keyWord, 29, 19] [19] 20000 0
  .outOfGas true (7900, 0, 200000, 19, 700, 11)
#guard fault (storageValue none none present (some 1)) 29 [.storage target key]
  (.witness originalFault)
#guard fault (storageValue none none present (some 2)) 29 [.storage target key, .storage target key]
  (.witness currentFault)
#guard fault (storageValue (some 17) (some 17) (.ok none) none) 17 [.account target]
  .storageOnMissingAccount
#guard fault (storageValue none none (.error accountFault) none) 29
  [.storage target key, .storage target key, .account target] (.witness accountFault)
#guard paid (context false) (storageValue none none present none) 29 true 200000 200000
  [.storage target key, .storage target key, .account target] (187900, 200000, 200000, 19, 700, 11)
#guard paid (context false zeroCredit) (existing 0 17) 0 true 2301 0
  [.account target] (201, 0, 200000, 10019, 700, 11)
#guard paid (context false) (existing 0 0) 29 true 112020 0
  [.account target] (2000, 0, 200000, 19, 98620, 11)

#guard exactPaid 0 0 0 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 0 0 0 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 0 0 17 false (189900, 102080, 200000, 19, 700, 11)
#guard exactPaid 0 0 17 true (187900, 102080, 200000, 19, 700, 11)
#guard exactPaid 0 0 29 false (189900, 102080, 200000, 19, 700, 11)
#guard exactPaid 0 0 29 true (187900, 102080, 200000, 19, 700, 11)
#guard exactPaid 0 17 0 false (200600, 297220, 200000, 10019, 0, 11)
#guard exactPaid 0 17 0 true (198600, 297220, 200000, 10019, 0, 11)
#guard exactPaid 0 17 17 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 0 17 17 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 0 17 29 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 0 17 29 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 0 29 0 false (200600, 297220, 200000, 10019, 0, 11)
#guard exactPaid 0 29 0 true (198600, 297220, 200000, 10019, 0, 11)
#guard exactPaid 0 29 17 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 0 29 17 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 0 29 29 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 0 29 29 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 17 0 0 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 17 0 0 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 17 0 17 false (199900, 200000, 200000, -1597, 700, 11)
#guard exactPaid 17 0 17 true (197900, 200000, 200000, -1597, 700, 11)
#guard exactPaid 17 0 29 false (199900, 200000, 200000, -11597, 700, 11)
#guard exactPaid 17 0 29 true (197900, 200000, 200000, -11597, 700, 11)
#guard exactPaid 17 17 0 false (189900, 200000, 200000, 11635, 700, 11)
#guard exactPaid 17 17 0 true (187900, 200000, 200000, 11635, 700, 11)
#guard exactPaid 17 17 17 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 17 17 17 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 17 17 29 false (189900, 200000, 200000, 19, 700, 11)
#guard exactPaid 17 17 29 true (187900, 200000, 200000, 19, 700, 11)
#guard exactPaid 17 29 0 false (199900, 200000, 200000, 11635, 700, 11)
#guard exactPaid 17 29 0 true (197900, 200000, 200000, 11635, 700, 11)
#guard exactPaid 17 29 17 false (199900, 200000, 200000, 10019, 700, 11)
#guard exactPaid 17 29 17 true (197900, 200000, 200000, 10019, 700, 11)
#guard exactPaid 17 29 29 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 17 29 29 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 29 0 0 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 29 0 0 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 29 0 17 false (199900, 200000, 200000, -11597, 700, 11)
#guard exactPaid 29 0 17 true (197900, 200000, 200000, -11597, 700, 11)
#guard exactPaid 29 0 29 false (199900, 200000, 200000, -1597, 700, 11)
#guard exactPaid 29 0 29 true (197900, 200000, 200000, -1597, 700, 11)
#guard exactPaid 29 17 0 false (199900, 200000, 200000, 11635, 700, 11)
#guard exactPaid 29 17 0 true (197900, 200000, 200000, 11635, 700, 11)
#guard exactPaid 29 17 17 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 29 17 17 true (197900, 200000, 200000, 19, 700, 11)
#guard exactPaid 29 17 29 false (199900, 200000, 200000, 10019, 700, 11)
#guard exactPaid 29 17 29 true (197900, 200000, 200000, 10019, 700, 11)
#guard exactPaid 29 29 0 false (189900, 200000, 200000, 11635, 700, 11)
#guard exactPaid 29 29 0 true (187900, 200000, 200000, 11635, 700, 11)
#guard exactPaid 29 29 17 false (189900, 200000, 200000, 19, 700, 11)
#guard exactPaid 29 29 17 true (187900, 200000, 200000, 19, 700, 11)
#guard exactPaid 29 29 29 false (199900, 200000, 200000, 19, 700, 11)
#guard exactPaid 29 29 29 true (197900, 200000, 200000, 19, 700, 11)

end STFSpec.Conformance.Vm.Instructions.SstoreControls
