/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.StateFull

/-!
# Certified full-state diff application checks

Library `EthConformance`. Check the complete applied state and root actions
through the public full-state facade.
Spec guidance: `STFSpec/informal/modules/EthStateFull.md` §§3–5 and 7.
-/

namespace STFSpec.Conformance.StateFull.ApplyChangesChecks

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.StateCommit STFSpec.StateFull

private theorem applied_state (s : FullState) (d : BlockDiff) (h : BlockDiff.WF s.σ d)
    (hc : CodeChangesAuthentic d) : (s.applyChanges d h hc).σ = s.σ.apply d := rfl

private theorem applied_root {m : Type → Type} [Monad m] [KeccakQuery m]
    (s : FullState) (d : BlockDiff) (h : BlockDiff.WF s.σ d)
    (hc : CodeChangesAuthentic d) (consts : HashConsts) :
    (s.toPreState (m := m) consts).stateRoot d = (do
      let root ← (s.applyChanges d h hc).stateRoot (m := m) consts
      pure (.ok root)) := rfl

private abbrev Accounts := Std.ExtTreeMap Address Account
private abbrev AccountChanges := Std.ExtTreeMap Address (Option Account)
private abbrev Slots := Std.ExtTreeMap Bytes32 U256
private abbrev Storage := Std.ExtTreeMap Address Slots
private abbrev Code := Std.ExtTreeMap Hash32 ByteArray

private def a : Address := Address.ofNat 1
private def b : Address := Address.ofNat 2
private def c : Address := Address.ofNat 3
private def x : Bytes32 := FixedBytes.ofNat 11
private def y : Bytes32 := FixedBytes.ofNat 12
private def z : Bytes32 := FixedBytes.ofNat 13
private def oldCode : ByteArray := ByteArray.mk #[0, 0x80, 111, 108, 100, 0xff]
private def newCode : ByteArray := ByteArray.mk #[0, 0x81, 110, 101, 119, 0xff]
private def oldDigest : Hash32 := Id.run (KeccakQuery.keccak (m := Id) oldCode)
private def newDigest : Hash32 := Id.run (KeccakQuery.keccak (m := Id) newCode)
private abbrev consts : HashConsts := Id.run (HashConsts.query (m := Id))
private def accountA : Account := ⟨1, U256.ofNat 70, oldDigest⟩
private def accountB : Account := ⟨2, U256.ofNat 80, consts.emptyCodeHash⟩
private def accountC : Account := ⟨4, U256.ofNat 90, consts.emptyCodeHash⟩
private def rewrittenAccount : Account := ⟨3, U256.ofNat 60, newDigest⟩

private def slotsA : Slots := ((∅ : Slots).insert x (U256.ofNat 101)).insert y (U256.ofNat 102)
private def slotsB : Slots := (∅ : Slots).insert x (U256.ofNat 201)

private def pre : MathState :=
  ⟨((∅ : Accounts).insert a accountA).insert b accountB,
    ((∅ : Storage).insert a slotsA).insert b slotsB,
    (∅ : Code).insert oldDigest oldCode⟩

private theorem pre_storage_entries (address : Address) (slots : Slots)
    (found : pre.storage[address]? = some slots) :
    (address = a ∧ slots = slotsA) ∨ (address = b ∧ slots = slotsB) := by
  simp only [pre, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty,
    Std.LawfulEqOrd.compare_eq_iff_eq] at found
  split at found
  · rename_i h
    exact .inr ⟨h.symm, (Option.some.inj found).symm⟩
  · split at found
    · rename_i h
      exact .inl ⟨h.symm, (Option.some.inj found).symm⟩
    · contradiction

private theorem pre_wf : MathState.WF pre := by
  rw [MathState.wf_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro address slots found key value slot
    rcases pre_storage_entries address slots found with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [slotsA, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty,
        Std.LawfulEqOrd.compare_eq_iff_eq] at slot
      split at slot
      · cases slot
        decide
      · split at slot
        · cases slot
          decide
        · contradiction
    · simp only [slotsB, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty,
        Std.LawfulEqOrd.compare_eq_iff_eq] at slot
      split at slot
      · cases slot
        decide
      · contradiction
  · intro address slots found
    rcases pre_storage_entries address slots found with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · rfl
  · intro address slots found
    rcases pre_storage_entries address slots found with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · rfl

private theorem pre_authentic : CodeAuthentic pre := by
  intro hash code found
  simp only [pre, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty,
    Std.LawfulEqOrd.compare_eq_iff_eq] at found
  split at found
  · rename_i h
    cases found
    exact h
  · cases found

private def initial : FullState := FullState.ofMath pre pre_wf pre_authentic

private def fromMaps (accounts : AccountChanges) (storage : Storage) (code : Code)
    (clears : Std.ExtTreeSet Address) : BlockDiff :=
  ⟨accounts, accounts.keys, storage, storage.keys, storage.map (fun _ slots ↦ slots.keys),
    code, clears⟩

private theorem map_order_wf (σ : MathState) (accounts : AccountChanges) (storage : Storage)
    (code : Code) (clears : Std.ExtTreeSet Address)
    (structural : BlockDiff.StructuralPremises σ (fromMaps accounts storage code clears)) :
    BlockDiff.WF σ (fromMaps accounts storage code clears) := by
  rw [BlockDiff.wf_iff]
  refine ⟨structural, ⟨Std.ExtTreeMap.nodup_keys, ?_⟩, ⟨Std.ExtTreeMap.nodup_keys, ?_⟩, ?_⟩
  · intro address
    exact Std.ExtTreeMap.mem_keys.trans Std.ExtTreeMap.mem_iff_isSome_getElem?
  · intro address
    exact Std.ExtTreeMap.mem_keys.trans Std.ExtTreeMap.mem_iff_isSome_getElem?
  · intro address patch found
    change storage[address]? = some patch at found
    change ((storage.map (fun _ slots ↦ slots.keys))[address]?.getD []).Nodup ∧
      ∀ key : Bytes32, key ∈ ((storage.map (fun _ slots ↦ slots.keys))[address]?.getD []) ↔
        patch[key]?.isSome = true
    rw [Std.ExtTreeMap.getElem?_map, found]
    exact ⟨Std.ExtTreeMap.nodup_keys, fun _ ↦
      Std.ExtTreeMap.mem_keys.trans Std.ExtTreeMap.mem_iff_isSome_getElem?⟩

private inductive Sample where
  | empty | clearRewrite | deleteClear | lastZero | emptyPatch | createWithSlot

private def delta : Sample → BlockDiff
  | .empty => fromMaps ∅ ∅ ∅ ∅
  | .clearRewrite =>
    let slots := (((∅ : Slots).insert x (U256.ofNat 900)).insert y U256.zero).insert z (U256.ofNat 901)
    fromMaps ((∅ : AccountChanges).insert a (some rewrittenAccount)) ((∅ : Storage).insert a slots)
      ((∅ : Code).insert newDigest newCode) ((∅ : Std.ExtTreeSet Address).insert a)
  | .deleteClear =>
    fromMaps ((∅ : AccountChanges).insert a none) ∅ ∅ ((∅ : Std.ExtTreeSet Address).insert a)
  | .lastZero =>
    fromMaps ∅ ((∅ : Storage).insert b ((∅ : Slots).insert x U256.zero)) ∅ ∅
  | .emptyPatch => fromMaps ∅ (((∅ : Storage).insert a ∅).insert b ∅) ∅ ∅
  | .createWithSlot =>
    fromMaps ((∅ : AccountChanges).insert c (some accountC))
      ((∅ : Storage).insert c ((∅ : Slots).insert z (U256.ofNat 444))) ∅ ∅

private theorem delta_wf (sample : Sample) : BlockDiff.WF initial.σ (delta sample) := by
  cases sample <;> apply map_order_wf <;> rw [BlockDiff.structuralPremises_iff] <;> constructor
  all_goals
    intro address observed
    try rw [MathState.apply_account?_eq]
    by_cases atA : a = address <;> by_cases atB : b = address <;> by_cases atC : c = address <;>
      simp_all [fromMaps, MathState.account?_eq_lookup, initial, FullState.ofMath, pre]

private theorem delta_authentic (sample : Sample) : CodeChangesAuthentic (delta sample) := by
  intro hash code found
  cases sample <;> simp [delta, fromMaps] at found
  case clearRewrite =>
    simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty,
      Std.LawfulEqOrd.compare_eq_iff_eq] at found
    split at found
    · rename_i h
      cases found
      exact h
    · cases found

private def post (sample : Sample) : FullState :=
  initial.applyChanges (delta sample) (delta_wf sample) (delta_authentic sample)

private def fields (σ : MathState) :
    List (Nat × Nat × Nat × Nat) × List (Nat × List (Nat × Nat)) ×
      List (Nat × List UInt8) :=
  (σ.accounts.toList.map fun (address, entry) =>
      (address.toNat, entry.nonce, entry.balance.toNat, entry.codeHash.toNat),
    σ.storage.toList.map fun (address, slots) =>
      (address.toNat, slots.toList.map fun (key, value) => (key.toNat, value.toNat)),
    σ.code.toList.map fun (digest, bytes) => (digest.toNat, bytes.toList))

private def rootIs (sample : Sample) (expected : Nat) : Bool :=
  let hash := Hash32.ofBytes32 (FixedBytes.ofNat expected)
  let root : Hash32 := (post sample).stateRoot (m := Id) consts
  ((initial.toPreState (m := Id) consts).stateRoot (delta sample)).toOption == some hash &&
    root == hash

#guard fields (post .empty).σ == fields pre
#guard fields (post .emptyPatch).σ == fields pre
#guard rootIs .empty 0xaf646080c472afd8b82b2a00f67e3500f5001a91d9c583408194e43ac38b8eef
#guard rootIs .clearRewrite 0x53ac098374e798016f4ed2e16eca1d4727dc06ed35df836516fa77491828c514
#guard rootIs .deleteClear 0x305ff6548010c5b87e35859b0a7d1e30398bc2ff78da2481b44e5828d63be8f8
#guard rootIs .lastZero 0x501f0cc131ea44d29093b6af50aa86ea79792b1baee7ad81c612d4189df67553
#guard rootIs .emptyPatch 0xaf646080c472afd8b82b2a00f67e3500f5001a91d9c583408194e43ac38b8eef
#guard rootIs .createWithSlot 0xbc7f2cc10ad7a713eeefb1624cea5d0b2a695d299cf6d50372320234a6ecc59a

end STFSpec.Conformance.StateFull.ApplyChangesChecks
