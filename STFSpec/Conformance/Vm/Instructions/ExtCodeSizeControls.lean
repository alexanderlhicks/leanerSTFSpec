/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Instructions
import STFSpec.Fork.Amsterdam
import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization

/-!
# EXTCODESIZE controls

Library `EthConformance`. Check the complete frame, State observations and
provider order through the Instructions facade. See EthVmInstructions §4.
-/

namespace STFSpec.Conformance.Vm.Instructions.ExtCodeSizeControls

open STFSpec.Base STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

private def address (n : Nat) := Address.ofNat n
private def hash (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)
private def target := address 22475995960490625424124334220934763854762515
private def maskedWord := 2 ^ 250 + target.toNat
private def codeHash := hash 3632692995680508091719874039488248089514352460098527499277100674758058969096
private def emptyHash := hash 6
private def missingNode := hash 7
private def originalCode := (Bytes.ofList [3, 255, 0, 7]).toByteArray
private def designator :=
  (Bytes.ofList ([0xef, 1, 0] ++ (List.range 20).reverse.map UInt8.ofNat)).toByteArray

private inductive Route where
  | ordinary
  | delegation
  | absent
  | txOverlay
  | blockOverlay
  | accountFault
  | codeFault

private abbrev Recorded := StateT (List (Nat × Nat)) Id

private def getAccountFromProvider (route : Route) (target : Address) :
    Recorded (Except WitnessError (Option Account)) := do
  modify (fun prior ↦ prior ++ [(1, target.toNat)])
  match route with
  | .absent => pure (.ok none)
  | .accountFault => pure (.error (.missing (.node missingNode)))
  | _ => pure (.ok (some ⟨1, U256.ofNat 2, codeHash⟩))

private def getCodeFromProvider (route : Route) (digest : Hash32) :
    Recorded (Except WitnessError ByteArray) := do
  modify (fun prior ↦ prior ++ [(2, digest.toNat)])
  match route with
  | .codeFault => pure (.error (.missing (.code digest)))
  | .delegation => pure (.ok designator)
  | _ => pure (.ok originalCode)

private def world (route : Route) : VmWorld Recorded :=
  let provider : PreState Recorded := ⟨getAccountFromProvider route,
    fun _ _ ↦ pure (.ok U256.zero), getCodeFromProvider route, fun _ ↦ pure (.ok (hash 11))⟩
  let block := BlockState.new provider ⟨emptyHash, hash 13, hash 17, hash 19⟩
  let block := match route with
    | .blockOverlay => { block with codeWrites := block.codeWrites.insert codeHash originalCode }
    | _ => block
  let tx := TxState.new { block with oldestAncestorOffset := some (2 ^ 260 + 23) }
  let tx := match route with
    | .txOverlay => { tx with rev.codeWrites := tx.rev.codeWrites.insert codeHash originalCode }
    | _ => tx
  ⟨{ tx with
      obs.accountReads := tx.obs.accountReads.insert (address 29)
      obs.codeReads := tx.obs.codeReads.insert (hash 31)
      obs.createdAccounts := tx.obs.createdAccounts.insert (address 37) }⟩

private def context (costs : GasCosts) (static : Bool) : FrameCtx :=
  let block : BlockEnvironment :=
    ⟨U64.ofNat 3, 5, #[hash 7], address 11, 13, 17, U256.ofNat 19,
      FixedBytes.ofNat 23, U64.ofNat 29, hash 31, U64.ofNat 37⟩
  let tx : TransactionEnvironment :=
    ⟨address 41, address 43, true, Bytes.ofList [0, 128], U256.ofNat 47, 53, 59, 61,
      67, 71, ∅, ∅, #[], #[], some 0, some (hash 73)⟩
  ⟨⟨costs, ⟨0, 7, 2 ^ 300 + 11, 13⟩, ⟨7, 0, 2 ^ 301 + 17⟩⟩, block, tx,
    address 79, address 83, U256.max, Bytes.ofList [255, 0, 128], some (address 0),
    Bytes.ofList [0x3b], validJumpDestinations (Bytes.ofList [0x3b]), 1024, by decide,
    true, static, false, address 89⟩

private def memory : Memory := Memory.empty.expand 32 (by decide)

private def stackOf (words : List Nat) : Option Stack :=
  words.reverse.foldlM (fun stack word ↦ (stack.push (U256.ofNat word)).toOption) Stack.empty

private def frame (pc gas : Nat) (stack : Stack) (warm : Bool) : Frame :=
  let event : Log := ⟨address 97, #[hash 101, hash 103], Bytes.ofList [0x89, 0, 0xff]⟩
  let addresses := (∅ : AddrSet).insert (address 107)
  ⟨pc, stack, memory, ⟨gas, 109, 2, -17, 5, 11⟩, .concat (.leaf [event]) .empty,
    (∅ : AddrSet).insert (address 113), Bytes.ofList [0, 117, 0xff],
    if warm then addresses.insert target else addresses,
    (∅ : SlotSet).insert (address 127, FixedBytes.ofNat 131)⟩

private def frameModel (f : Frame) :=
  (f.pc, f.stack.toList.map U256.toNat, f.memory.toBytes,
    (f.gasMeter.gasLeft, f.gasMeter.stateGasLeft, f.gasMeter.stateGasBaseline,
      f.gasMeter.refundCounter, f.gasMeter.stateGasSpilled, f.gasMeter.stateGasCommittedSpill),
    f.logs.toList.map (fun l ↦ (l.address.toNat, l.topics.toList.map Hash32.toNat, l.data.toList)),
    f.accountsToDelete.toList.map Address.toNat, f.returnData.toList,
    f.accessedAddresses.toList.map Address.toNat,
    f.accessedStorageKeys.toList.map (fun (a, k) ↦ (a.toNat, k.toNat)))

private def worldModel (w : VmWorld Recorded) :=
  let tx := w.tx
  (tx.block.oldestAncestorOffset, tx.block.consts.emptyCodeHash.toNat,
    tx.block.codeWrites.toList.map (fun (key, value) ↦ (key.toNat, value.data.toList)),
    tx.rev.codeWrites.toList.map (fun (key, value) ↦ (key.toNat, value.data.toList)),
    tx.obs.accountReads.toList.map Address.toNat |>.mergeSort (· ≤ ·),
    tx.obs.codeReads.toList.map Hash32.toNat |>.mergeSort (· ≤ ·),
    tx.obs.createdAccounts.toList.map Address.toNat |>.mergeSort (· ≤ ·))

private inductive Outcome where
  | underflow
  | denied
  | accountFault
  | codeFault
  | success

private structure Expected where
  outcome : Outcome
  pc : Nat
  gas : Nat
  words : List Nat
  warm : Bool
  accountRead : Bool
  codeRead : Bool
  trace : List (Nat × Nat)

private def control (costs : GasCosts) (route : Route) (static warm : Bool) (pc gas : Nat)
    (words : List Nat) (expected : Expected) : Bool := Id.run do
  let some stack := stackOf words | return false
  let some expectedStack := stackOf expected.words | return false
  let entry := frame pc gas stack warm
  let prior := world route
  let (result, trace) := (((extcodesize (context costs static) entry).run prior).run).run []
  let desiredFrame := frameModel (frame expected.pc expected.gas expectedStack expected.warm)
  let desiredWorld : VmWorld Recorded := ⟨{ prior.tx with
    obs.accountReads := if expected.accountRead then prior.tx.obs.accountReads.insert target
      else prior.tx.obs.accountReads
    obs.codeReads := if expected.codeRead then prior.tx.obs.codeReads.insert codeHash
      else prior.tx.obs.codeReads }⟩
  let complete := fun after w ↦ frameModel after == desiredFrame && worldModel w == worldModel desiredWorld
  let agrees := match result, expected.outcome with
    | .ok (.halt after .stackUnderflow, w), .underflow
    | .ok (.halt after .outOfGas, w), .denied
    | .ok (.continue after, w), .success => complete after w
    | .error (.state (.witness (.missing (.node h)))), .accountFault => h == missingNode
    | .error (.state (.witness (.missing (.code h)))), .codeFault => h == codeHash
    | _, _ => false
  return agrees && trace == expected.trace

private def pinned := STFSpec.Fork.Amsterdam.gasCosts
private def raw := { pinned with warmAccess := 11, coldAccountAccess := 37, zero := 19 }
private def readAccount := [(1, target.toNat)]
private def readBoth := readAccount ++ [(2, codeHash.toNat)]
private def shortStack := [maskedWord, 12]

#guard control pinned .ordinary false false 7 0 [] ⟨.underflow, 7, 0, [], false, false, false, []⟩
#guard control pinned .ordinary false false 7 3099 shortStack
  ⟨.denied, 7, 3099, [12], true, false, false, []⟩
#guard control pinned .ordinary true true 7 199 shortStack
  ⟨.denied, 7, 199, [12], true, false, false, []⟩
#guard control pinned .ordinary false false 7 3100 shortStack
  ⟨.success, 8, 0, [4, 12], true, true, true, readBoth⟩
#guard control pinned .ordinary true true 7 200 shortStack
  ⟨.success, 8, 0, [4, 12], true, true, true, readBoth⟩
#guard control pinned .delegation true false 7 3100 shortStack
  ⟨.success, 8, 0, [23, 12], true, true, true, readBoth⟩
#guard control pinned .absent false true 7 200 shortStack
  ⟨.success, 8, 0, [0, 12], true, true, false, readAccount⟩
#guard control pinned .txOverlay false false 7 3100 shortStack
  ⟨.success, 8, 0, [4, 12], true, true, false, readAccount⟩
#guard control pinned .blockOverlay true true 7 200 shortStack
  ⟨.success, 8, 0, [4, 12], true, true, false, readAccount⟩
#guard control pinned .accountFault true false 7 3100 shortStack
  ⟨.accountFault, 7, 0, [12], true, true, false, readAccount⟩
#guard control pinned .codeFault false false 7 3100 shortStack
  ⟨.codeFault, 7, 0, [12], true, true, true, readBoth⟩

#guard control raw .ordinary true true (2 ^ 270) 21 shortStack
  ⟨.denied, 2 ^ 270, 21, [12], true, false, false, []⟩
#guard control raw .ordinary false true (2 ^ 270) 22 shortStack
  ⟨.success, 2 ^ 270 + 1, 0, [4, 12], true, true, true, readBoth⟩
#guard control raw .ordinary true false (2 ^ 270) 47 shortStack
  ⟨.denied, 2 ^ 270, 47, [12], true, false, false, []⟩
#guard control raw .ordinary false false (2 ^ 270) 51 shortStack
  ⟨.success, 2 ^ 270 + 1, 3, [4, 12], true, true, true, readBoth⟩
#guard control { raw with warmAccess := 0, coldAccountAccess := 0 } .ordinary true false 7 0 shortStack
  ⟨.success, 8, 0, [4, 12], true, true, true, readBoth⟩

private def capacityTail := List.range 1023

#guard control pinned .delegation false false 32768 3100 (maskedWord :: capacityTail)
  ⟨.success, 32769, 0, 23 :: capacityTail, true, true, true, readBoth⟩
#guard control pinned .delegation true true 32768 200 (maskedWord :: capacityTail)
  ⟨.success, 32769, 0, 23 :: capacityTail, true, true, true, readBoth⟩

end STFSpec.Conformance.Vm.Instructions.ExtCodeSizeControls
