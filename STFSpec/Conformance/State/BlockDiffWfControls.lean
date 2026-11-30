/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State

/-!
# Static block diff well-formedness controls

Library `EthConformance`. Check exact raw address and slot enumeration through
the State facade. Exercise both empty-patch order tags and explicit zero writes.
Spec guidance: `STFSpec/informal/modules/EthState.md` §§4 and 7.4.
-/

namespace STFSpec.Conformance.State.BlockDiffWfControls

open STFSpec.Base STFSpec.State

private theorem appliedStateWf (σ : MathState) (d : BlockDiff)
    (prior : MathState.WF σ) (diff : BlockDiff.WF σ d) : MathState.WF (σ.apply d) :=
  MathState.wf_apply_of_structuralPremises σ d prior ((BlockDiff.wf_iff σ d).mp diff).1

private theorem index_domain_ignores_extras (σ : MathState) (d : BlockDiff)
    (order : Std.ExtTreeMap Address (List Bytes32))
    (kept : ∀ (a : Address) (patch : Std.ExtTreeMap Bytes32 U256),
      d.storageChanges[a]? = some patch → order[a]? = d.storageSlotOrder[a]?) :
    let updated := { d with storageSlotOrder := order }
    BlockDiff.WF σ updated ↔ BlockDiff.WF σ d := by
  have effects := BlockDiff.structuralPremises_congr_effects σ
    {d with storageSlotOrder := order} d rfl rfl rfl rfl
  simp only [BlockDiff.wf_iff]
  constructor
  · intro valid
    refine ⟨effects.mp valid.1, valid.2.1, valid.2.2.1, ?_⟩
    intro a patch written
    have atPatch := valid.2.2.2 a patch written
    simpa only [kept a patch written] using atPatch
  · intro valid
    refine ⟨effects.mpr valid.1, valid.2.1, valid.2.2.1, ?_⟩
    intro a patch written
    have atPatch := valid.2.2.2 a patch written
    simpa only [kept a patch written] using atPatch

private abbrev Patch := Std.ExtTreeMap Bytes32 U256
private abbrev Orders := Std.ExtTreeMap Address (List Bytes32)

private def active : Address := Address.ofNat 17
private def inactive : Address := Address.ofNat 18
private def activeSlot : Bytes32 := FixedBytes.ofNat 23
private def staleSlot : Bytes32 := FixedBytes.ofNat 29
private def presentAccount : Account := emptyAccount HashConsts.literals

private theorem active_ne_inactive : active ≠ inactive := by decide

private def priorState : MathState :=
  ⟨(∅ : Std.ExtTreeMap Address Account).insert active presentAccount, ∅, ∅⟩

private def withPatch (patch : Patch) (orders : Orders) : BlockDiff :=
  ⟨∅, [], (∅ : Std.ExtTreeMap Address Patch).insert active patch, [active], orders, ∅, ∅⟩

private def inactiveOrder : Orders :=
  (∅ : Orders).insert inactive [staleSlot, staleSlot]

private theorem active_slot_clause (patch : Patch) (orders : Orders) :
    BlockDiff.WF priorState (withPatch patch orders) ↔
      let order := orders[active]?.getD []
      order.Nodup ∧ ∀ k : Bytes32, k ∈ order ↔ patch[k]?.isSome = true := by
  have lookup (address : Address) :
      (withPatch patch orders).storageChanges[address]? =
        if active = address then some patch else none := by
    simp [withPatch, Std.ExtTreeMap.getElem?_insert]
  have reached : (withPatch patch orders).storageChanges[active]? = some patch := by
    simp [lookup]
  constructor
  · intro valid
    exact ((BlockDiff.wf_iff _ _).mp valid).2.2.2 active patch reached
  · intro localClause
    apply (BlockDiff.wf_iff _ _).mpr
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (BlockDiff.structuralPremises_iff priorState (withPatch patch orders)).mpr
      constructor
      · intro address deleted
        simp [withPatch] at deleted
      · intro address selected
        rw [lookup] at selected
        by_cases same : active = address
        · subst address
          rw [MathState.apply_account?_eq]
          simp [withPatch, priorState, MathState.account?]
        · simp [same] at selected
    · simp [withPatch]
    · refine ⟨by simp [withPatch], ?_⟩
      intro address
      rw [lookup]
      by_cases same : active = address
      · subst address
        simp [withPatch]
      · simp [withPatch, same, Ne.symm same]
    · intro address child selected
      rw [lookup] at selected
      by_cases same : active = address
      · subst address
        have identical : patch = child := by simpa using selected
        subst child
        exact localClause
      · simp [same] at selected

private theorem missing_order_at_active : inactiveOrder[active]? = none := by
  simp [inactiveOrder, Ne.symm active_ne_inactive]

private theorem empty_patch_missing_order :
    BlockDiff.WF priorState (withPatch ∅ inactiveOrder) := by
  apply (active_slot_clause ∅ inactiveOrder).mpr
  simp [missing_order_at_active]

private theorem empty_patch_present_empty_order :
    BlockDiff.WF priorState (withPatch ∅ (inactiveOrder.insert active [])) := by
  apply (active_slot_clause ∅ _).mpr
  simp

private def zeroPatch : Patch := (∅ : Patch).insert activeSlot U256.zero

private theorem zero_key_rejects_missing_order :
    ¬ BlockDiff.WF priorState (withPatch zeroPatch inactiveOrder) := by
  intro valid
  have slotRule := ((active_slot_clause _ _).mp valid).2 activeSlot
  simp [missing_order_at_active, zeroPatch] at slotRule

private theorem zero_key_accepts_exact_order :
    BlockDiff.WF priorState (withPatch zeroPatch (inactiveOrder.insert active [activeSlot])) := by
  apply (active_slot_clause _ _).mpr
  refine ⟨by simp, ?_⟩
  intro key
  by_cases same : activeSlot = key
  · subst key
    simp [zeroPatch]
  · simp [zeroPatch, same, Ne.symm same]

private theorem duplicate_active_order_rejected :
    ¬ BlockDiff.WF priorState
      (withPatch zeroPatch (inactiveOrder.insert active [activeSlot, activeSlot])) := by
  intro valid
  have unique := ((active_slot_clause _ _).mp valid).1
  simp at unique

private theorem misplaced_active_slot_rejected :
    ¬ BlockDiff.WF priorState
      (withPatch zeroPatch (inactiveOrder.insert active [activeSlot, staleSlot])) := by
  intro valid
  have slotRule := ((active_slot_clause _ _).mp valid).2 staleSlot
  have distinct : activeSlot ≠ staleSlot := by decide
  simp [zeroPatch, distinct] at slotRule

private def withTombstone : BlockDiff :=
  { withPatch ∅ inactiveOrder with
    accountChanges := (∅ : Std.ExtTreeMap Address (Option Account)).insert inactive none
    accountOrder := [inactive]
    storageClears := (∅ : Std.ExtTreeSet Address).insert inactive }

private theorem tombstone_and_empty_patch_admitted : BlockDiff.WF priorState withTombstone := by
  have patchRules := (BlockDiff.wf_iff _ _).mp empty_patch_missing_order
  apply (BlockDiff.wf_iff _ _).mpr
  refine ⟨?_, ?_, patchRules.2.2.1, patchRules.2.2.2⟩
  · apply (BlockDiff.structuralPremises_iff _ _).mpr
    constructor
    · intro address deleted
      by_cases same : inactive = address
      · subst address
        simp [withTombstone]
      · simp [withTombstone, same] at deleted
    · intro address selected
      by_cases same : active = address
      · subst address
        rw [MathState.apply_account?_eq]
        simp [withTombstone, priorState, MathState.account?, Ne.symm active_ne_inactive]
      · simp [withTombstone, withPatch, same] at selected
  · refine ⟨by simp [withTombstone], ?_⟩
    intro address
    by_cases same : inactive = address
    · subst address
      simp [withTombstone]
    · simp [withTombstone, same, Ne.symm same]

private theorem missing_tombstone_rejected :
    ¬ BlockDiff.WF priorState { withTombstone with accountOrder := [] } := by
  intro valid
  have coverage := ((BlockDiff.wf_iff _ _).mp valid).2.1.2 inactive
  simp [withTombstone] at coverage

private theorem duplicate_tombstone_rejected :
    ¬ BlockDiff.WF priorState { withTombstone with accountOrder := [inactive, inactive] } := by
  intro valid
  have unique := ((BlockDiff.wf_iff _ _).mp valid).2.1.1
  simp at unique

private theorem misplaced_account_rejected :
    ¬ BlockDiff.WF priorState { withTombstone with accountOrder := [inactive, active] } := by
  intro valid
  have coverage := ((BlockDiff.wf_iff _ _).mp valid).2.1.2 active
  simp [withTombstone, Ne.symm active_ne_inactive] at coverage

private theorem missing_empty_patch_rejected :
    ¬ BlockDiff.WF priorState { withTombstone with storageAddressOrder := [] } := by
  intro valid
  have coverage := ((BlockDiff.wf_iff _ _).mp valid).2.2.1.2 active
  simp [withTombstone, withPatch] at coverage

private theorem duplicate_patch_rejected :
    ¬ BlockDiff.WF priorState { withTombstone with storageAddressOrder := [active, active] } := by
  intro valid
  have unique := ((BlockDiff.wf_iff _ _).mp valid).2.2.1.1
  simp at unique

private theorem clear_without_patch_rejected_in_patch_order :
    ¬ BlockDiff.WF priorState
      { withTombstone with storageAddressOrder := [active, inactive] } := by
  intro valid
  have coverage := ((BlockDiff.wf_iff _ _).mp valid).2.2.1.2 inactive
  simp [withTombstone, withPatch, active_ne_inactive] at coverage

end STFSpec.Conformance.State.BlockDiffWfControls
