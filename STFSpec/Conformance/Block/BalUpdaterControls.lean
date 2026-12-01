/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization

/-!
# BAL updater controls

Run the supplied Q118 operation through the Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–7.
-/

namespace STFSpec.Conformance.Block.BalUpdaterControls

open STFSpec.Base STFSpec.Block STFSpec.State

private inductive Visit where
  | account (address : Address)
  | storage (address : Address) (key : Bytes32)
  | code (digest : Hash32)
  deriving BEq

private abbrev Observe := _root_.StateM (Array Visit)

private def word (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)

private def low := Address.ofNat 3
private def high := Address.ofNat 9
private def codeId := word 33

private def provide (before : Address → Option Account) (missingCode : Bool) : PreState Observe where
  getAccount? address := do
    modify (·.push (.account address))
    pure (.ok (before address))
  getStorage address key := do
    modify (·.push (.storage address key))
    pure (.ok U256.zero)
  getCode digest := do
    let history ← get
    set (history.push (.code digest))
    if missingCode then pure (.error (.missing (.code digest)))
    else pure (.ok (ByteArray.mk #[UInt8.ofNat (history.size + 1)]))
  stateRoot _ := pure (.error (.missing .leaf))

private def initial (before : Address → Option Account) (missingCode : Bool) : TxState Observe :=
  TxState.new (BlockState.new (provide before missingCode) ⟨word 0, word 1, word 2, word 3⟩)

private def rawOrder {α : Type} [Ord α] [Std.TransOrd α] (keys : List α) : WriteOrder α :=
  ⟨keys.length, ∅, keys.zipIdx.foldl (fun order (key, pos) => order.insert pos key) ∅⟩

private def sample (keys : List Address) (before : Address → Option Account)
    (missingCode : Bool) : TxState Observe :=
  let tx := initial before missingCode
  { tx with
    rev.accountWrites := ((∅ : Std.ExtTreeMap Address (Option Account)).insert low
      (some ⟨1, U256.ofNat 13, codeId⟩)).insert high
      (some ⟨2 ^ 64, U256.ofNat 15, codeId⟩)
    rev.accountOrder := rawOrder keys }

private def duplicateReads : Bool :=
  let tx := sample [low, low] (fun _ => none) false
  let (result, visits) := (updateBuilderFromTx (BalBuilder.empty.setIndex (U32.ofNat 7)) tx).run #[]
  visits == #[Visit.account low, .code codeId, .code codeId] &&
    match result with
    | .error _ => false
    | .ok (builder, observed) =>
      observed.obs.codeReads.contains codeId &&
      match builder.build.toList with
      | [a] => a.address == low && a.codeChanges.map (·.newCode) == [ByteArray.mk #[3]] &&
          a.balanceChanges.map (·.postBalance) == [U256.ofNat 13] &&
          a.nonceChanges.map (·.newNonce) == [U64.one]
      | _ => false

private def rawOverflow : Bool :=
  let tx := sample [Address.ofNat 29, high, low] (fun _ => none) false
  let (result, visits) := (updateBuilderFromTx BalBuilder.empty tx).run #[]
  visits == #[Visit.account high] &&
    match result with
    | .error (.nonceOverflow a n) => a == high && n == 2 ^ 64
    | _ => false

private def unchangedThenCode : Bool :=
  let tx := sample [high, low] (fun _ => some ⟨2 ^ 64, U256.ofNat 10, word 0⟩) true
  let (result, visits) := (updateBuilderFromTx BalBuilder.empty tx).run #[]
  visits == #[Visit.account high, .code codeId] &&
    match result with
    | .error (.state (.witness (.missing (.code h)))) => h == codeId
    | _ => false

private def missingKeys : Bool :=
  let tx := sample [] (fun _ => none) false
  let slot : Bytes32 := FixedBytes.ofNat 81
  let blockSlot := (∅ : Std.ExtTreeMap Bytes32 U256).insert slot (U256.ofNat 11)
  let changed := (∅ : Std.ExtTreeMap Bytes32 U256).insert slot (U256.ofNat 20)
  let tx := { tx with
    block.storageWrites := tx.block.storageWrites.insert low blockSlot
    block.storageClears := tx.block.storageClears.insert low
    rev.storageWrites := tx.rev.storageWrites.insert low changed
    rev.storageAddressOrder := rawOrder [low] }
  let (omitted, visits) := (updateBuilderFromTx BalBuilder.empty tx).run #[]
  let slotOrder := (WriteOrder.empty : WriteOrder Bytes32).record slot
  let tx' := { tx with rev.storageSlotOrder := tx.rev.storageSlotOrder.insert low slotOrder }
  let (selected, laterVisits) := (updateBuilderFromTx BalBuilder.empty tx').run #[]
  visits.isEmpty && laterVisits.isEmpty &&
    match omitted, selected with
    | .ok (emptyBuilder, _), .ok (selectedBuilder, _) =>
      emptyBuilder.build.isEmpty &&
      match selectedBuilder.build.toList with
      | [a] => a.address == low &&
        a.storageChanges.map (fun entry => (entry.slot, entry.changes.map (·.newValue))) ==
          [(U256.ofNat 81, [U256.ofNat 20])]
      | _ => false
    | _, _ => false

#guard duplicateReads
#guard rawOverflow
#guard unchangedThenCode
#guard missingKeys


private def exactFacade {m : Type → Type} [Monad m] :
    BalBuilder → TxState m → m (Except BalUpdateError (BalBuilder × TxState m)) :=
  updateBuilderFromTx

private def rawStorageReplay : Bool :=
  let tx := sample [Address.ofNat 29] (fun _ => none) false
  let absentAddress := Address.ofNat 29
  let selected : Bytes32 := FixedBytes.ofNat (2 ^ 248)
  let zeroSlot : Bytes32 := FixedBytes.ofNat 2
  let unrecorded : Bytes32 := FixedBytes.ofNat 3
  let missing : Bytes32 := FixedBytes.ofNat 4
  let rawMap := (∅ : Std.ExtTreeMap Bytes32 U256)
    |>.insert selected (U256.ofNat 12) |>.insert zeroSlot U256.zero
    |>.insert unrecorded (U256.ofNat 77)
  let overlay := (∅ : Std.ExtTreeMap Bytes32 U256).insert zeroSlot (U256.ofNat 15)
  let tx := { tx with
    block.storageWrites := tx.block.storageWrites.insert high overlay
    rev.storageWrites := tx.rev.storageWrites.insert high rawMap |>.insert low rawMap
    rev.storageAddressOrder := rawOrder [absentAddress, high, high]
    rev.storageSlotOrder := tx.rev.storageSlotOrder
      |>.insert absentAddress (rawOrder [selected])
      |>.insert high (rawOrder [selected, missing, selected, zeroSlot])
      |>.insert low (rawOrder [selected]) }
  let (result, visits) := (exactFacade (BalBuilder.empty.setIndex (U32.ofNat 7)) tx).run #[]
  visits == #[Visit.storage high selected] &&
    match result with
    | .error _ => false
    | .ok (builder, observed) =>
      observed.rev.storageAddressOrder.toList == [absentAddress, high, high] &&
      (observed.rev.storageSlotOrder[high]?.map WriteOrder.toList) ==
        some [selected, missing, selected, zeroSlot] &&
      observed.obs.codeReads.isEmpty &&
      match builder.build.toList with
      | [a] => a.address == high && a.storageReads.isEmpty && a.balanceChanges.isEmpty &&
          a.nonceChanges.isEmpty && a.codeChanges.isEmpty &&
          (a.storageChanges.map (fun entry => (entry.slot.toNat,
            entry.changes.map (fun change => (change.blockAccessIndex.toNat, change.newValue.toNat))))) ==
            [(2, [(7, 0)]), (2 ^ 248, [(7, 12)])]
      | _ => false

#guard rawStorageReplay

end STFSpec.Conformance.Block.BalUpdaterControls
