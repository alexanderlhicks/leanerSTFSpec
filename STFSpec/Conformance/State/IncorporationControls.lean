/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State
import STFSpec.Conformance.State.BlockDiffGuards

/-!
# State incorporation controls

Library `EthConformance`. Check Q120's complete diff and fresh transaction,
including live replay, omitted keys, absent indexes and empty raw patches.
Spec guidance `STFSpec/informal/modules/EthState.md` §§4 and 7.5.
-/

namespace STFSpec.Conformance.State.IncorporationControls

open STFSpec.Base STFSpec.State
open BlockDiffGuards (Model build expected observe)

private def addr := Address.ofNat
private def slot (n : Nat) : Bytes32 := FixedBytes.ofNat n
private def word := U256.ofNat
private def hash (n : Nat) : Hash32 := Hash32.ofBytes32 (slot n)
private def bytes (data : List UInt8) : ByteArray := data.toByteArray

private def account (nonce balance : Nat) : Account :=
  ⟨nonce, word balance, HashConsts.literals.emptyCodeHash⟩

private def order {K : Type} [Ord K] [Std.TransOrd K] (keys : List K) : WriteOrder K :=
  keys.foldl WriteOrder.record WriteOrder.empty

private def provider : PreState Id where
  getAccount? _ := .error (.missing .leaf)
  getStorage _ _ := .error (.missing .leaf)
  getCode _ := .error (.missing .leaf)
  stateRoot _ := .error (.missing .leaf)

private def blockOf (model : Model) : BlockState Id :=
  let d := build model
  { BlockState.new provider HashConsts.literals with
    accountWrites := d.accountChanges
    accountOrder := order model.accountOrder
    storageWrites := d.storageChanges
    storageAddressOrder := order model.storageOrder
    storageSlotOrder := d.storageSlotOrder.map (fun _ keys ↦ order keys)
    codeWrites := d.codeChanges
    storageClears := d.storageClears }

private def transactionOf (block : BlockState Id) (model : Model) : TxState Id :=
  let d := build model
  let next := TxState.new block
  { next with
    rev.accountWrites := d.accountChanges
    rev.accountOrder := order model.accountOrder
    rev.storageWrites := d.storageChanges
    rev.storageAddressOrder := order model.storageOrder
    rev.storageSlotOrder := d.storageSlotOrder.map (fun _ keys ↦ order keys)
    rev.codeWrites := d.codeChanges
    rev.storageClears := d.storageClears }

private def old : Model :=
  { accounts := [(addr 3, some (account 4 5)), (addr 4, some (account 6 7))]
    accountOrder := [addr 3, addr 4]
    storage := [(addr 3, [(slot 2, word 1), (slot 5, word 1)]),
      (addr 4, [(slot 8, word 4)]), (addr 5, [(slot 8, word 5)]),
      (addr 7, [(slot 8, word 7)]), (addr 9, [(slot 2, word 9)])]
    storageOrder := [addr 3, addr 4, addr 5, addr 7, addr 9]
    slotOrder := [(addr 2, [slot 11]), (addr 3, [slot 5]), (addr 4, [slot 8]),
      (addr 5, [slot 8]), (addr 7, [slot 8]), (addr 8, [slot 99])]
    code := [(hash 91, bytes [8]), (hash 92, bytes [9])]
    clears := [addr 1] }

private def incoming : Model :=
  { accounts := [(addr 4, some (account 8 9)), (addr 7, some (account 10 11)), (addr 8, none)]
    accountOrder := [addr 4, addr 7, addr 7, addr 15]
    storage := [(addr 3, [(slot 7, word 0), (slot 13, word 4)]), (addr 4, []),
      (addr 7, []), (addr 8, []), (addr 9, [(slot 17, word 21)])]
    storageOrder := [addr 3, addr 3, addr 7, addr 8, addr 9, addr 15]
    slotOrder := [(addr 3, [slot 7, slot 7, slot 33]), (addr 9, [slot 17]), (addr 15, [slot 42])]
    code := [(hash 91, bytes []), (hash 93, bytes [255, 0])]
    clears := [addr 4, addr 5, addr 7] }

private def result : Model :=
  { accounts := [(addr 3, some (account 4 5)), (addr 4, some (account 8 9)),
      (addr 7, some (account 10 11)), (addr 8, none)]
    accountOrder := [addr 3, addr 4, addr 7]
    storage := [(addr 3, [(slot 2, word 1), (slot 5, word 1), (slot 7, word 0), (slot 13, word 4)]),
      (addr 4, []), (addr 7, []), (addr 8, []), (addr 9, [(slot 2, word 9), (slot 17, word 21)])]
    storageOrder := [addr 3, addr 9, addr 7, addr 8]
    slotOrder := [(addr 2, [slot 11]), (addr 3, [slot 5, slot 7]),
      (addr 7, []), (addr 8, []), (addr 9, [slot 17])]
    code := [(hash 91, bytes []), (hash 92, bytes [9]), (hash 93, bytes [255, 0])]
    clears := [addr 1, addr 4, addr 5, addr 7] }

#guard observe ((build old).merge (build incoming)) == expected result

private def rawVisits {K : Type} [Ord K] [Std.TransOrd K] (keys : List K) : WriteOrder K :=
  let valid := order keys
  { valid with keysByPosition := keys.zipIdx.foldl (fun map (key, position) ↦ map.insert position key) ∅ }

private def rawTransaction : TxState Id :=
  let block := blockOf old
  let orphan : WriteOrder Bytes32 :=
    ⟨41, (∅ : Std.ExtTreeMap Bytes32 Nat).insert (slot 11) 19 |>.insert (slot 21) 30,
      (∅ : Std.ExtTreeMap Nat Bytes32).insert 19 (slot 11)⟩
  let block := { block with
    storageSlotOrder := block.storageSlotOrder.insert (addr 2) orphan
    accountReads := block.accountReads.insert (addr 51)
    storageReads := block.storageReads.insert (addr 52, slot 1)
    codeReads := block.codeReads.insert (hash 94)
    oldestAncestorOffset := some 6 }
  let tx := transactionOf block incoming
  { tx with
    rev.accountOrder := rawVisits incoming.accountOrder
    rev.storageAddressOrder := rawVisits incoming.storageOrder
    rev.storageSlotOrder := tx.rev.storageSlotOrder.insert (addr 3) (rawVisits [slot 7, slot 7, slot 33])
    rev.transient := tx.rev.transient.insert (addr 3, slot 7) (word 14)
    obs.accountReads := tx.obs.accountReads.insert (addr 55)
    obs.storageReads := tx.obs.storageReads.insert (addr 56, slot 2)
    obs.codeReads := tx.obs.codeReads.insert (hash 95)
    obs.createdAccounts := tx.obs.createdAccounts.insert (addr 57) }

#guard let (block, next) := incorporateTxIntoBlock rawTransaction
  observe (extractBlockDiff block) == expected result &&
  block.storageSlotOrder[addr 2]?.map WriteOrder.next == some 41 &&
  block.storageSlotOrder[addr 2]?.map (fun index ↦ index.positions[slot 11]?) == some (some 19) &&
  block.storageSlotOrder[addr 2]?.map (fun index ↦ index.positions[slot 21]?) == some (some 30) &&
  block.storageSlotOrder[addr 3]?.map WriteOrder.next == some 2 &&
  block.storageWrites[addr 4]?.map Std.ExtTreeMap.isEmpty == some true &&
  block.storageSlotOrder[addr 4]?.isNone && block.storageWrites[addr 5]?.isNone &&
  block.storageSlotOrder[addr 7]?.map WriteOrder.next == some 0 &&
  block.storageSlotOrder[addr 8]?.map WriteOrder.next == some 0 &&
  block.storageSlotOrder[addr 9]?.map WriteOrder.toList == some [slot 17] &&
  block.oldestAncestorOffset == some 6 &&
  (block.accountReads.toList.map Address.toNat).mergeSort == [51, 55] &&
  (block.storageReads.toList.map (fun (a, k) ↦ (a.toNat, k.toNat))).mergeSort
      (fun a b ↦ decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) == [(52, 1), (56, 2)] &&
  (block.codeReads.toList.map Hash32.toNat).mergeSort == [94, 95] &&
  observe (extractBlockDiff next.block) == expected result &&
  next.obs.accountReads.isEmpty && next.obs.storageReads.isEmpty && next.obs.codeReads.isEmpty &&
  next.obs.createdAccounts.isEmpty && next.rev.transient.isEmpty

#guard let block := rawTransaction.block
  let reverseOnly : WriteOrder Address :=
    ⟨7, ∅, (∅ : Std.ExtTreeMap Nat Address).insert 5 (addr 11)⟩
  let tx := TxState.new { block with storageAddressOrder := reverseOnly }
  let tx := { tx with rev.storageClears := tx.rev.storageClears.insert (addr 11) }
  let after := (incorporateTxIntoBlock tx).1
  after.storageAddressOrder.toList == [addr 11] &&
    after.storageAddressOrder.positions[addr 11]?.isNone && after.storageAddressOrder.next == 7

private theorem extracts_with_no_edits {m : Type → Type} (block : BlockState m) :
    extractBlockDiff (incorporateTxIntoBlock (TxState.new block)).1 =
      (extractBlockDiff block).merge ⟨∅, [], ∅, [], ∅, ∅, ∅⟩ := by
  apply extractBlockDiff_incorporateTxIntoBlock (TxState.new block)
  · intro nonempty
    exact False.elim (nonempty rfl)
  · intro reached
    exact reached.elim (fun clear ↦ False.elim (clear rfl)) (fun visit ↦ False.elim (visit rfl))
  · intro a reached
    exact False.elim (List.not_mem_nil reached)

private theorem fresh_transaction_exact {m : Type → Type} (tx : TxState m) :
    (incorporateTxIntoBlock tx).2 = ⟨(incorporateTxIntoBlock tx).1,
      ⟨∅, WriteOrder.empty, ∅, WriteOrder.empty, ∅, ∅, ∅, ∅⟩,
      ⟨∅, ∅, ∅, ∅⟩⟩ := incorporateTxIntoBlock_next tx

private def freshBlock : BlockState Id := BlockState.new provider HashConsts.literals

private def oneVisit : TxState Id :=
  let tx := TxState.new freshBlock
  { tx with
    rev.accountWrites := tx.rev.accountWrites.insert (addr 3) (some (account 4 5))
    rev.accountOrder := tx.rev.accountOrder.record (addr 3)
    rev.storageWrites := tx.rev.storageWrites.insert (addr 3)
      ((∅ : Std.ExtTreeMap Bytes32 U256).insert (slot 5) (word 7))
    rev.storageAddressOrder := tx.rev.storageAddressOrder.record (addr 3)
    rev.storageSlotOrder := tx.rev.storageSlotOrder.insert (addr 3) (order [slot 5]) }

private theorem extracts_with_live_edits :
    extractBlockDiff (incorporateTxIntoBlock oneVisit).1 = (extractBlockDiff freshBlock).merge
      ⟨oneVisit.rev.accountWrites, oneVisit.rev.accountOrder.toList,
        oneVisit.rev.storageWrites, oneVisit.rev.storageAddressOrder.toList,
        oneVisit.rev.storageSlotOrder.map (fun _ index ↦ index.toList),
        oneVisit.rev.codeWrites, oneVisit.rev.storageClears⟩ := by
  apply extractBlockDiff_incorporateTxIntoBlock oneVisit
  · intro _
    exact WriteOrder.wf_empty
  · intro _
    exact WriteOrder.wf_empty
  · intro a _ _ _ patch
    simp [oneVisit, freshBlock, BlockState.new, TxState.new] at patch

private def changedCodeHash :=
  hash 0x204f3060c8398f14402d34a719731a4c5550579e83d3520722f40ad75ff7f934

private def retainedCodeHash :=
  hash 0x2d77408da3306b352eab6c1fe1b1f7db897c780691837d8d1f7f79a50607c0cc

private def sourceInitial : Model :=
  { accounts := [(addr 9, some (account 8 77)), (addr 8, some (account 4 45))]
    accountOrder := [addr 9, addr 8]
    storage := [(addr 8, [(slot 27, word 15)]), (addr 9, [(slot 41, word 4)]),
      (addr 7, [(slot 11, word 35), (slot 3, word 9)])]
    storageOrder := [addr 8, addr 9, addr 7]
    slotOrder := [(addr 8, [slot 27]), (addr 9, [slot 41]), (addr 7, [slot 11, slot 3])]
    code := [(retainedCodeHash, bytes [114, 101, 116, 97, 105, 110, 101, 100])]
    clears := [] }

private def sourceFirstInput : Model :=
  { accounts := [(addr 8, some (account 5 96)), (addr 3, none),
      (addr 9, some ⟨9, word 77, changedCodeHash⟩)]
    accountOrder := [addr 8, addr 3, addr 9]
    storage := [(addr 8, []), (addr 7, [(slot 3, word 23), (slot 19, word 0)])]
    storageOrder := [addr 8, addr 7]
    slotOrder := [(addr 8, []), (addr 7, [slot 3, slot 19])]
    code := []
    clears := [addr 8] }

private def sourceFirst : Model :=
  { accounts := [(addr 9, some ⟨9, word 77, changedCodeHash⟩),
      (addr 8, some (account 5 96)), (addr 3, none)]
    accountOrder := [addr 9, addr 8, addr 3]
    storage := [(addr 9, [(slot 41, word 4)]),
      (addr 7, [(slot 11, word 35), (slot 3, word 23), (slot 19, word 0)]), (addr 8, [])]
    storageOrder := [addr 9, addr 7, addr 8]
    slotOrder := [(addr 9, [slot 41]), (addr 7, [slot 11, slot 3, slot 19]), (addr 8, [])]
    code := sourceInitial.code
    clears := [addr 8] }

private def sourceSecond : Model := { sourceFirst with
  storage := [(addr 9, [(slot 41, word 4)]), (addr 8, [])]
  storageOrder := [addr 9, addr 8]
  slotOrder := [(addr 9, [slot 41]), (addr 8, [])]
  clears := [addr 7, addr 8] }

private def sourceThird : Model := { sourceSecond with
  storage := sourceSecond.storage ++ [(addr 7, [(slot 19, word 2), (slot 11, word 0)])]
  storageOrder := sourceSecond.storageOrder ++ [addr 7]
  slotOrder := sourceSecond.slotOrder ++ [(addr 7, [slot 19, slot 11])] }

private def sourceObservations (block : BlockState Id) : Bool :=
  (block.accountReads.toList.map Address.toNat).mergeSort == [19, 39] &&
  block.storageReads.toList.map (fun (a, k) ↦ (a.toNat, k.toNat)) == [(39, 11)] &&
  block.codeReads.toList.map Hash32.toNat == [changedCodeHash.toNat] &&
  block.oldestAncestorOffset == some 5

-- The three pinned source histories supply the post-BAL observation sets.
#guard let initial := blockOf sourceInitial
  let initial := { initial with
    accountReads := initial.accountReads.insert (addr 19), oldestAncestorOffset := some 5 }
  let first := transactionOf initial sourceFirstInput
  let first := { first with
    obs.accountReads := first.obs.accountReads.insert (addr 39)
    obs.storageReads := first.obs.storageReads.insert (addr 39, slot 11)
    obs.codeReads := first.obs.codeReads.insert changedCodeHash
    obs.createdAccounts := first.obs.createdAccounts.insert (addr 39)
    rev.transient := first.rev.transient.insert (addr 39, slot 6) (word 17) }
  let (b1, second) := incorporateTxIntoBlock first
  let second := { second with rev.storageClears := second.rev.storageClears.insert (addr 7) }
  let (b2, third) := incorporateTxIntoBlock second
  let third := { third with
    rev.storageWrites := third.rev.storageWrites.insert (addr 7)
      ((∅ : Std.ExtTreeMap Bytes32 U256).insert (slot 19) (word 2) |>.insert (slot 11) (word 0))
    rev.storageAddressOrder := third.rev.storageAddressOrder.record (addr 7)
    rev.storageSlotOrder := third.rev.storageSlotOrder.insert (addr 7) (order [slot 19, slot 11]) }
  let (b3, _) := incorporateTxIntoBlock third
  observe (extractBlockDiff b1) == expected sourceFirst && sourceObservations b1 &&
  observe (extractBlockDiff b2) == expected sourceSecond && sourceObservations b2 &&
  observe (extractBlockDiff b3) == expected sourceThird && sourceObservations b3

end STFSpec.Conformance.State.IncorporationControls
