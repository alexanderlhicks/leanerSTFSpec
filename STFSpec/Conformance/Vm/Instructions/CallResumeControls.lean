/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Instructions

/-!
# CALL-family resume controls

Library `EthConformance`. Check the complete resumed frame on supplied settled
outcomes. A separate CALL action establishes the stronger requested window for a
concrete reached suspension.
Spec guidance: `STFSpec/informal/modules/EthVmInstructions.md` §4.
-/

namespace STFSpec.Conformance.Vm.Instructions.CallResumeControls
open STFSpec.Base STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

private abbrev copiedWindow (parent : Frame) (req : CallRequest) (out : Bytes) : Prop :=
  let n := min req.outSize.toNat out.size
  n = 0 ∨ req.outOffset.toNat + n ≤ parent.memory.size

private abbrev requestedWindow (parent : Frame) (req : CallRequest) : Prop :=
  req.outSize.toNat = 0 ∨ req.outOffset.toNat + req.outSize.toNat ≤ parent.memory.size

private theorem requestedWindow_suppliesCopy (parent : Frame) (req : CallRequest)
    (out : Bytes) (h : requestedWindow parent req) : copiedWindow parent req out := by
  rcases h with empty | fits
  · exact Or.inl (by rw [empty, Nat.zero_min])
  · exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) fits)

private def absorbed (parent child : GasMeter) : GasMeter :=
  ⟨parent.gasLeft + child.gasLeft, parent.stateGasLeft + child.stateGasLeft,
    parent.stateGasBaseline, parent.refundCounter + child.refundCounter,
    parent.stateGasSpilled + child.stateGasSpilled, parent.stateGasCommittedSpill⟩

private theorem success_incorporation (cfg : VmConfig) (parent child : Frame) (req : CallRequest)
    (out : Bytes) (settled : ChildSettled child false) (hs : parent.stack.size < STACK_DEPTH_LIMIT)
    (hw : copiedWindow parent req out) :
    let resumed := resumeAfterCall cfg parent req ⟨child, out, none, settled⟩ hs hw
    let m := absorbed parent.gasMeter child.gasMeter
    let repaid := min m.stateGasLeft m.stateGasSpilled
    resumed.gasMeter = ⟨m.gasLeft + repaid, m.stateGasLeft - repaid, m.stateGasBaseline,
      m.refundCounter, m.stateGasSpilled - repaid, m.stateGasCommittedSpill⟩ ∧
    resumed.logs = parent.logs.append child.logs ∧
    resumed.accountsToDelete = parent.accountsToDelete.union child.accountsToDelete ∧
    resumed.accessedAddresses = parent.accessedAddresses.union child.accessedAddresses ∧
    resumed.accessedStorageKeys = parent.accessedStorageKeys.union child.accessedStorageKeys :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem failure_incorporation (cfg : VmConfig) (parent child : Frame) (req : CallRequest)
    (out : Bytes) (error : FrameError) (settled : ChildSettled child true)
    (hs : parent.stack.size < STACK_DEPTH_LIMIT) (hw : copiedWindow parent req out) :
    let resumed := resumeAfterCall cfg parent req ⟨child, out, some error, settled⟩ hs hw
    let m := absorbed parent.gasMeter child.gasMeter
    let price := cfg.stateCosts.bytesPerNewAccount * cfg.stateCosts.costPerStateByte
    let credit := min price m.stateGasSpilled
    resumed.gasMeter = (if req.newAccountCharged then
      ⟨m.gasLeft + credit, m.stateGasLeft + (price - credit), m.stateGasBaseline,
        m.refundCounter, m.stateGasSpilled - credit, m.stateGasCommittedSpill⟩ else m) ∧
    resumed.logs = parent.logs ∧ resumed.accountsToDelete = parent.accountsToDelete ∧
    resumed.accessedAddresses = parent.accessedAddresses ∧
    resumed.accessedStorageKeys = parent.accessedStorageKeys := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  have price := StateGasCosts.newAccount_eq cfg.stateCosts
  rw [← price]
  rfl

private structure FrameView where
  pc : Nat
  stack : List Nat
  memory : List UInt8
  meter : Nat × Nat × Nat × Int × Nat × Nat
  logs : List (Nat × List Nat × List UInt8)
  deleted : List Nat
  returnData : List UInt8
  addresses : List Nat
  slots : List (Nat × Nat)
deriving DecidableEq

private def observe (f : Frame) : FrameView :=
  let m := f.gasMeter
  ⟨f.pc, f.stack.toList.map U256.toNat, f.memory.toBytes,
    (m.gasLeft, m.stateGasLeft, m.stateGasBaseline, m.refundCounter, m.stateGasSpilled,
      m.stateGasCommittedSpill),
    f.logs.toList.map (fun log =>
      (log.address.toNat, log.topics.toList.map Hash32.toNat, log.data.toList)),
    f.accountsToDelete.toList.map Address.toNat, f.returnData.toList,
    f.accessedAddresses.toList.map Address.toNat,
    f.accessedStorageKeys.toList.map (fun (a, k) => (a.toNat, k.toNat))⟩

private def address := Address.ofNat
private def digest (n : Nat) := Hash32.ofBytes32 (FixedBytes.ofNat n)

private def stackOf (words : List Nat) : Stack :=
  words.reverse.foldl (fun s v => (s.push (U256.ofNat v)).toOption.getD s) Stack.empty

private def originalMemory : List UInt8 := (List.range 32).map UInt8.ofNat

private def parent : Frame :=
  ⟨2 ^ 263 + 700, stackOf [3, 5],
    (Memory.empty.expand 32 (by decide)).write 0 (Bytes.ofList originalMemory) (by decide),
    ⟨20, 0, 43, -7, 17, 3⟩, .leaf [⟨address 87, #[digest 91], Bytes.ofList [9, 0]⟩],
    (∅ : AddrSet).insert (address 88), Bytes.ofList [9, 1],
    (∅ : AddrSet).insert (address 90), (∅ : SlotSet).insert (address 92, FixedBytes.ofNat 49)⟩

private def child (error : Option FrameError) : Frame :=
  { parent with
    pc := 41
    stack := stackOf [6]
    memory := Memory.empty
    gasMeter := match error with
      | none => ⟨8, 13, 257, 5, 11, 0⟩
      | some .revert => ⟨8, 13, 13, 0, 0, 0⟩
      | some (.halt _) => ⟨0, 13, 13, 0, 0, 0⟩
    logs := .leaf [⟨address 93, #[digest 97, digest 99], Bytes.ofList [0, 11]⟩]
    accountsToDelete := (∅ : AddrSet).insert (address 98)
    returnData := Bytes.ofList [23, 24]
    accessedAddresses := (∅ : AddrSet).insert (address 93)
    accessedStorageKeys := (∅ : SlotSet).insert (address 94, FixedBytes.ofNat 39) }

private def request (offset count : Nat) (charged : Bool) : CallRequest :=
  ⟨99, 101, U256.ofNat 19, address 13, address 17, address 17, true, false, false,
    charged, Bytes.ofList [29, 0, 31], Bytes.ofList [0x00], U256.ofNat offset, U256.ofNat count⟩

private def cfg (width rate : Nat) : VmConfig :=
  let c := STFSpec.Fork.Amsterdam.vmConfig
  { c with stateCosts := { c.stateCosts with bytesPerNewAccount := width, costPerStateByte := rate } }

private def check (config : VmConfig) (req : CallRequest) (out : List UInt8)
    (error : Option FrameError) (settled : ChildSettled (child error) error.isSome)
    (hw : copiedWindow parent req (Bytes.ofList out)) (expected : FrameView) : Bool :=
  observe (resumeAfterCall config parent req ⟨child error, Bytes.ofList out, error, settled⟩
    (by decide) hw) == expected

private def successful : FrameView :=
  ⟨2 ^ 263 + 701, [1, 3, 5], originalMemory, (41, 0, 43, -2, 15, 3),
    [(87, [91], [9, 0]), (93, [97, 99], [0, 11])], [88, 98], [],
    [90, 93], [(92, 49), (94, 39)]⟩

private def failed : FrameView :=
  ⟨2 ^ 263 + 701, [0, 3, 5], originalMemory, (28, 13, 43, -7, 17, 3),
    [(87, [91], [9, 0])], [88], [], [90], [(92, 49)]⟩

#guard check (cfg 3 5) (request 4 2 true) [0xa7, 0xbc, 0xff] none (by decide) (by decide)
  { successful with
    returnData := [0xa7, 0xbc, 0xff]
    memory := [0, 1, 2, 3, 0xa7, 0xbc] ++ originalMemory.drop 6 }

#guard check (cfg 3 5) (request 31 2 false) [0xa7] none (by decide) (by decide)
  { successful with returnData := [0xa7], memory := originalMemory.take 31 ++ [0xa7] }

#guard check (cfg 3 5) (request 31 2 false) [0xa7] (some .revert) (by decide) (by decide)
  { failed with returnData := [0xa7], memory := originalMemory.take 31 ++ [0xa7] }

#guard check (cfg 3 5) (request 31 2 true) [0xa7] (some .revert) (by decide) (by decide)
  { failed with
    meter := (43, 13, 43, -7, 2, 3)
    returnData := [0xa7]
    memory := originalMemory.take 31 ++ [0xa7] }

#guard check (cfg 4 6) (request 31 2 true) [0xa7] (some .revert) (by decide) (by decide)
  { failed with
    meter := (45, 20, 43, -7, 0, 3)
    returnData := [0xa7]
    memory := originalMemory.take 31 ++ [0xa7] }

#guard check (cfg 3 5) (request (2 ^ 256 - 1) 2 true) [] (some (.halt .outOfGas))
  (by decide) (by decide) { failed with meter := (35, 13, 43, -7, 2, 3) }

#guard check (cfg 3 5) (request (2 ^ 256 - 1) 0 false) [0xa7] none (by decide) (by decide)
  { successful with returnData := [0xa7] }

#guard check (cfg 3 5) (request 4 1 false) [0xa7, 0xbc] (some (.halt .outOfGas))
  (by decide) (by decide)
  { failed with
    meter := (20, 13, 43, -7, 17, 3)
    returnData := [0xa7, 0xbc]
    memory := [0, 1, 2, 3, 0xa7] ++ originalMemory.drop 5 }

private theorem shortCopy_notFullRequest :
    copiedWindow parent (request 31 2 true) (Bytes.ofList [0xa7]) ∧
      ¬ requestedWindow parent (request 31 2 true) :=
  by decide

private theorem twoByteCopy_outsideDomain :
    ¬ copiedWindow parent (request 31 2 true) (Bytes.ofList [0xa7, 0xbc]) :=
  by decide

private def reachedCtx : FrameCtx :=
  let code := Bytes.ofList [0xf1]
  ⟨STFSpec.Fork.Amsterdam.vmConfig,
    ⟨U64.ofNat 11, 13, #[digest 17], address 23, 29, 31, U256.ofNat 37,
      FixedBytes.ofNat 41, U64.ofNat 43, digest 47, U64.ofNat 53⟩,
    ⟨address 59, address 61, true, Bytes.empty, U256.ofNat 67, 71, 73, 79, 83,
      89, ∅, ∅, #[], #[], some 0, some (digest 97)⟩,
    address 1, address 2, U256.zero, Bytes.empty, some (address 2), code,
    validJumpDestinations code, 0, by decide, false, false, false, address 107⟩

private def provider : PreState Id :=
  ⟨fun _ => .ok (some ⟨0, U256.ofNat 17, digest 23⟩),
    fun _ _ => .ok U256.zero, fun _ => .ok (Bytes.ofList [0x00]).toByteArray,
    fun _ => .ok (digest 11)⟩

private def reachedAction : Except VmFault (StepResult reachedCtx × VmWorld Id) :=
  let hashes : HashConsts := ⟨digest 1, digest 2, digest 3, digest 4⟩
  let world : VmWorld Id := ⟨TxState.new (BlockState.new provider hashes)⟩
  let opening := { parent with
    stack := stackOf [27, 7, 0, 0, 0, 31, 2, 113]
    gasMeter := ⟨5000, 0, 43, -7, 17, 3⟩ }
  Id.run ((call reachedCtx opening).run world)

private def reachedWindow : Except VmFault (StepResult reachedCtx × VmWorld Id) → Prop
  | .ok (.call suspended req _ _, _) => req.outOffset.toNat = 31 ∧ req.outSize.toNat = 2 ∧
      suspended.memory.size = 64
  | _ => False

private theorem reachedCall_expanded : reachedWindow reachedAction := by
  change (31 : Nat) = 31 ∧ (2 : Nat) = 2 ∧ (64 : Nat) = 64
  decide

private def reachedResume (action : Except VmFault (StepResult reachedCtx × VmWorld Id))
    (window : reachedWindow action) : Option Frame :=
  match action with
  | .ok (.call suspended req _ hs, _) =>
    let outcome : ChildOutcome := ⟨child none, Bytes.ofList [0xa7], none, by decide⟩
    have requested : requestedWindow suspended req := Or.inr (by
      change req.outOffset.toNat = 31 ∧ req.outSize.toNat = 2 ∧ suspended.memory.size = 64 at window
      rw [window.1, window.2.1, window.2.2]
      decide)
    some (resumeAfterCall reachedCtx.config suspended req outcome hs
      (requestedWindow_suppliesCopy suspended req outcome.output requested))
  | _ => none

#guard (reachedResume reachedAction reachedCall_expanded).map
    (fun f => (f.memory.toBytes, f.stack.toList.map U256.toNat, f.returnData.toList)) =
  some (originalMemory.take 31 ++ [0xa7] ++ List.replicate 32 0, [1, 113], [0xa7])

end STFSpec.Conformance.Vm.Instructions.CallResumeControls
