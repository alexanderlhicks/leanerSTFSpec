/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.State
import STFSpec.Vm.Runner

/-!
# Message entry controls

Library `EthConformance`. Check the entry snapshot, value transfer, ordered
provider effects and the emitted log through the Runner facade. Spec guidance:
`STFSpec/informal/modules/EthVmRunner.md` §§4 and 7.
-/

namespace STFSpec.Conformance

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

private theorem prepare_run {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame)
    (world : VmWorld m) :
    ((prepareMessageTransfer ctx f).run world).run =
      if ctx.shouldTransferValue && decide (ctx.value ≠ U256.zero) then
        ((liftState (moveEther ctx.caller ctx.currentTarget ctx.value)).run world).run >>=
          fun result ↦
          match result with
          | .error fault => pure (.error fault)
          | .ok ((), reached) =>
            let next := if ctx.caller = ctx.currentTarget then f else
              emitTransferLog f ctx.systemAddress reached.tx.block.consts.transferTopic
                ctx.caller ctx.currentTarget ctx.value
            pure (.ok ((next, copyTxState world.tx), reached))
      else pure (.ok ((f, copyTxState world.tx), world)) := rfl

private inductive Event where
  | account (address : Address)
  | storage
  | code
  | root
  deriving BEq

private abbrev Trace := _root_.StateM (List Event)

private def caller : Address := Address.ofNat 11
private def target : Address := Address.ofNat 22
private def marker : Address := Address.ofNat 55
private def addr (n : Nat) : Address := Address.ofNat n
private def hash (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)
private def slot : Bytes32 := FixedBytes.ofNat 91
private def unavailable : Hash32 := hash 97

private def account (nonce balance : Nat) : Account :=
  ⟨nonce, U256.ofNat balance, HashConsts.literals.emptyCodeHash⟩

private def source (lookup : Address → Except WitnessError (Option Account)) :
    PreState Trace where
  getAccount? address := do
    modify (· ++ [.account address])
    pure (lookup address)
  getStorage _ _ := do
    modify (· ++ [.storage])
    pure (.error (.missing .leaf))
  getCode _ := do
    modify (· ++ [.code])
    pure (.error (.missing .leaf))
  stateRoot _ := do
    modify (· ++ [.root])
    pure (.error (.missing .leaf))

private def initial (lookup : Address → Except WitnessError (Option Account)) (topic : Hash32) :
    VmWorld Trace :=
  let consts := {HashConsts.literals with transferTopic := topic}
  let tx := TxState.new (BlockState.new (source lookup) consts)
  let rev := tx.rev
  let marked := {rev with
    accountWrites := rev.accountWrites.insert marker (some (account 7 41))
    accountOrder := rev.accountOrder.record marker
    storageClears := rev.storageClears.insert marker
    transient := rev.transient.insert (marker, slot) (U256.ofNat 61)}
  let obs := {tx.obs with createdAccounts := tx.obs.createdAccounts.insert marker}
  ⟨{tx with rev := marked, obs}⟩

private def block : BlockEnvironment :=
  ⟨U64.ofNat 19, 53, #[hash 110], addr 47, 59, 61, U256.ofNat 67,
    FixedBytes.ofNat 71, U64.ofNat 73, hash 79, U64.ofNat 83⟩

private def context (recipient system : Address) (value : U256) (transfer : Bool) : FrameCtx :=
  let tx : TransactionEnvironment :=
    ⟨caller, caller, false, Bytes.empty, U256.zero, 0, 0, 0, 0, 0, ∅, ∅, #[], #[], none,
      none⟩
  ⟨STFSpec.Fork.Amsterdam.vmConfig, block, tx, caller, recipient, value,
    Bytes.ofList [0xaa], some (addr 67), Bytes.empty, validJumpDestinations Bytes.empty,
    STACK_DEPTH_LIMIT, Nat.le_refl _,
    transfer, true, true, system⟩

private def entryLog : Log := ⟨addr 91, #[hash 92], Bytes.ofList [0xaa, 0xbb]⟩

private def entry : Frame :=
  let stack := (Stack.empty.push (U256.ofNat 31)).toOption.getD Stack.empty
  let memory :=
    (Memory.empty.expand 32 (by decide)).write 0 (Bytes.ofList [0x12, 0x34]) (by decide)
  ⟨17, stack, memory, ⟨7, 11, 101, -5, 19, 23⟩, LogRope.leaf [entryLog], {marker},
    Bytes.ofList [0xcc], {addr 41}, {(addr 43, slot)}⟩

private def meterView (g : GasMeter) : Nat × Nat × Nat × Int × Nat × Nat :=
  (g.gasLeft, g.stateGasLeft, g.stateGasBaseline, g.refundCounter,
    g.stateGasSpilled, g.stateGasCommittedSpill)

private def frameKept (f : Frame) : Bool :=
  f.pc == entry.pc && f.stack.toList == entry.stack.toList &&
    f.memory.toBytes == entry.memory.toBytes &&
    meterView f.gasMeter == (7, 11, 101, -5, 19, 23) &&
    f.accountsToDelete.toList == entry.accountsToDelete.toList &&
    f.returnData.toList == entry.returnData.toList &&
    f.accessedAddresses.toList == entry.accessedAddresses.toList &&
    f.accessedStorageKeys.toList == entry.accessedStorageKeys.toList

private def accountAt (writes : TxRevertible) (a : Address) (nonce balance : Nat) : Bool :=
  ((writes.accountWrites[a]?).join).any fun stored ↦
    stored.nonce == nonce && stored.balance.toNat == balance &&
      stored.codeHash == HashConsts.literals.emptyCodeHash

private def markerKept (rev : TxRevertible) : Bool :=
  accountAt rev marker 7 41 && rev.storageClears.toList == [marker] && rev.transient.size == 1 &&
    (rev.transient[(marker, slot)]?).any (fun word ↦ word.toNat == 61) &&
    rev.storageWrites.isEmpty && rev.storageAddressOrder.toList.isEmpty &&
    rev.storageSlotOrder.isEmpty && rev.codeWrites.isEmpty

private def snapshotKept (rev : TxRevertible) : Bool :=
  markerKept rev && rev.accountOrder.toList == [marker] && rev.accountWrites.size == 1

private def observationsKept (world : VmWorld Trace) (reads : List Address) (topic : Hash32) :
    Bool :=
  let obs := world.tx.obs
  obs.createdAccounts.contains marker && obs.createdAccounts.size == 1 &&
    obs.accountReads.size == reads.length && reads.all obs.accountReads.contains &&
    obs.storageReads.isEmpty && obs.codeReads.isEmpty &&
    world.tx.block.consts.transferTopic == topic

private def sameLog (l r : Log) : Bool :=
  l.address == r.address && l.topics.toList == r.topics.toList && l.data.toList == r.data.toList

private def expectedLogs (f : Frame) (system : Address) (topic : Hash32) : Bool :=
  match f.logs.toList with
  | [prior, next] =>
    sameLog prior entryLog && next.address == system &&
      next.topics.toList == [topic, hash 11, hash 22] &&
      next.data.toList == List.replicate 31 0 ++ [7]
  | _ => false

private def entryLogOnly (f : Frame) : Bool :=
  match f.logs.toList with
  | [prior] => sameLog prior entryLog
  | _ => false

private def basicLookup (a : Address) : Except WitnessError (Option Account) :=
  if a == caller then .ok (some (account 1 19))
  else if a == target then .ok (some (account 2 31))
  else .error (.missing .leaf)

private def run (ctx : FrameCtx) (lookup : Address → Except WitnessError (Option Account))
    (topic : Hash32) :=
  (((prepareMessageTransfer ctx entry).run (initial lookup topic)).run).run [.root]

private def skips (transfer : Bool) (value : U256) : Bool :=
  let topic := hash 101
  match run (context target (addr 67) value transfer) (fun _ ↦ .error (.missing .leaf)) topic
  with
  | (.ok ((f, snapshot), reached), effects) =>
    frameKept f && entryLogOnly f && snapshotKept snapshot && snapshotKept reached.tx.rev &&
      observationsKept reached [] topic && effects == [.root]
  | _ => false

private def selfTransfer : Bool :=
  let topic := hash 103
  match run (context caller (addr 67) (U256.ofNat 19) true) basicLookup topic with
  | (.ok ((f, snapshot), reached), effects) =>
    frameKept f && entryLogOnly f && snapshotKept snapshot && markerKept reached.tx.rev &&
      accountAt reached.tx.rev caller 1 19 &&
      reached.tx.rev.accountOrder.toList == [marker, caller] &&
      reached.tx.rev.accountWrites.size == 2 && observationsKept reached [caller] topic &&
      effects == [.root, .account caller]
  | _ => false

private def distinctTransfer (system : Address) (topic : Hash32) : Bool :=
  match run (context target system (U256.ofNat 7) true) basicLookup topic with
  | (.ok ((f, snapshot), reached), effects) =>
    frameKept f && expectedLogs f system topic && snapshotKept snapshot &&
      markerKept reached.tx.rev &&
      accountAt reached.tx.rev caller 1 12 && accountAt reached.tx.rev target 2 38 &&
      reached.tx.rev.accountOrder.toList == [marker, caller, target] &&
      reached.tx.rev.accountWrites.size == 3 &&
      observationsKept reached [caller, target] topic &&
      effects == [.root, .account caller, .account target]
  | _ => false

#guard skips false (U256.ofNat 7)
#guard skips true U256.zero
#guard selfTransfer
#guard distinctTransfer (addr 67) (hash 101) && distinctTransfer (addr 71) (hash 101) &&
  distinctTransfer (addr 67) (hash 103)

#guard match run (context target (addr 67) (U256.ofNat 7) true)
    (fun _ ↦ .error (.missing .leaf)) (hash 101) with
  | (.error (.state (.witness (.missing .leaf))), effects) => effects == [.root, .account caller]
  | _ => false

#guard match run (context target (addr 67) (U256.ofNat 7) true)
    (fun a ↦ if a == target then .error (.missing (.node unavailable)) else basicLookup a)
    (hash 101) with
  | (.error (.state (.witness (.missing (.node h)))), effects) =>
    h == unavailable && effects == [.root, .account caller, .account target]
  | _ => false

#guard match run (context caller (addr 67) (U256.ofNat 20) true) basicLookup (hash 101) with
  | (.error (.state .balanceUnderflow), effects) => effects == [.root, .account caller]
  | _ => false

#guard match run (context target (addr 67) (U256.ofNat 7) true)
    (fun a ↦ if a == target then .ok (some (account 2 (2^256 - 1))) else basicLookup a)
    (hash 101) with
  | (.error (.state .balanceOverflow), effects) =>
    effects == [.root, .account caller, .account target]
  | _ => false

end STFSpec.Conformance
