/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.Apply
import STFSpec.State.TransactionView
import STFSpec.State.TransactionInitialization
import STFSpec.State.Structural

/-!
# State incorporation after the BAL update

Library `EthState`. Replay recorded order and merge every raw effect under
Q120. The caller supplies the transaction returned by successful BAL
processing. See `STFSpec/informal/modules/EthState.md` §§5 and 7.5.
-/

namespace STFSpec.State

open Base

private abbrev SlotMap := Std.ExtTreeMap Bytes32 U256

private def removeClears {α : Type} (old : Std.ExtTreeMap Address α) (addresses : List Address) :
    Std.ExtTreeMap Address α :=
  addresses.foldl (fun map address ↦ map.erase address) old

private theorem removeClears_lookup {α : Type} (old : Std.ExtTreeMap Address α)
    (addresses : List Address) (a : Address) :
    (removeClears old addresses)[a]? = if a ∈ addresses then none else old[a]? := by
  induction addresses generalizing old with
  | nil => simp [removeClears]
  | cons address rest ih =>
    change (removeClears (old.erase address) rest)[a]? = _
    rw [ih, Std.ExtTreeMap.getElem?_erase]
    by_cases h : a = address
    · subst a
      simp
    · by_cases hr : a ∈ rest
      · simp [hr]
      · have ho : compare address a ≠ .eq := by
          intro heq
          exact h (Std.LawfulEqOrd.eq_of_compare heq).symm
        simp [h, hr, ho]

private def survivingPatches (old incoming : BlockDiff) : Std.ExtTreeMap Address SlotMap :=
  removeClears old.storageChanges incoming.storageClears.toList

private def mergeStorageAfterClears (surviving incoming : Std.ExtTreeMap Address SlotMap) :
    Std.ExtTreeMap Address SlotMap :=
  surviving ∪ incoming.map (fun address writes ↦
    (surviving[address]?.getD ∅) ∪ writes)

private def mergeStorage (old incoming : BlockDiff) : Std.ExtTreeMap Address SlotMap :=
  mergeStorageAfterClears (survivingPatches old incoming) incoming.storageChanges

private def mergeEffects (old incoming metadata : BlockDiff) : BlockDiff :=
  { metadata with
    accountChanges := old.accountChanges ∪ incoming.accountChanges
    storageChanges := mergeStorage old incoming
    codeChanges := old.codeChanges ∪ incoming.codeChanges
    storageClears := old.storageClears ∪ incoming.storageClears }

private theorem surviving_lookup (old incoming : BlockDiff) (a : Address) :
    (survivingPatches old incoming)[a]? =
      if a ∈ incoming.storageClears then none else old.storageChanges[a]? := by
  rw [survivingPatches, removeClears_lookup]
  simp

private theorem mergeStorage_lookup (old incoming : BlockDiff) (a : Address) :
    (mergeStorage old incoming)[a]? =
      let surviving := if a ∈ incoming.storageClears then none else old.storageChanges[a]?
      match incoming.storageChanges[a]? with
      | none => surviving
      | some writes => some (surviving.getD ∅ ∪ writes) := by
  unfold mergeStorage mergeStorageAfterClears
  rw [Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_map, surviving_lookup]
  cases incoming.storageChanges[a]? <;> simp

private def rawSlot (storage : Option SlotMap) (k : Bytes32) : Option U256 :=
  storage.bind (fun slots ↦ slots[k]?)

private theorem rawSlot_getD (storage : Option SlotMap) (k : Bytes32) :
    (storage.getD ∅)[k]? = rawSlot storage k := by
  cases storage <;> simp [rawSlot]

private theorem mergeStorage_slot (old incoming : BlockDiff) (a : Address) (k : Bytes32) :
    rawSlot ((mergeStorage old incoming)[a]?) k =
      (rawSlot incoming.storageChanges[a]? k).or
        (if a ∈ incoming.storageClears then none else rawSlot old.storageChanges[a]? k) := by
  rw [mergeStorage_lookup]
  cases incoming.storageChanges[a]? with
  | none =>
    by_cases hc : a ∈ incoming.storageClears <;> simp [hc, rawSlot]
  | some writes =>
    simp only [rawSlot, Option.bind_some]
    rw [Std.ExtTreeMap.getElem?_union, rawSlot_getD]
    by_cases hc : a ∈ incoming.storageClears <;> simp [hc, rawSlot]

private theorem apply_slot (σ : MathState) (d : BlockDiff) (a : Address) (k : Bytes32) :
    rawSlot ((σ.apply d).storage[a]?) k =
      match rawSlot d.storageChanges[a]? k with
      | none => if a ∈ d.storageClears then none else rawSlot σ.storage[a]? k
      | some value => if value = U256.zero then none else some value := by
  cases hv : rawSlot d.storageChanges[a]? k with
  | none => exact MathState.apply_storage_slot_of_no_write σ d a k hv
  | some value =>
    by_cases hz : value = U256.zero
    · subst value
      simpa only [rawSlot, ite_true] using MathState.apply_storage_slot_of_write_zero σ d a k hv
    · simpa only [rawSlot, ite_eq_right hz] using
        MathState.apply_storage_slot_of_write_ne_zero σ d a k value hv hz

private theorem sequential_slot (σ : MathState) (old incoming metadata : BlockDiff)
    (a : Address) (k : Bytes32) :
    rawSlot (((σ.apply old).apply incoming).storage[a]?) k =
      rawSlot ((σ.apply (mergeEffects old incoming metadata)).storage[a]?) k := by
  rw [apply_slot, apply_slot (σ := σ) (d := old), apply_slot]
  simp only [mergeEffects, mergeStorage_slot, Std.ExtTreeSet.mem_union_iff]
  cases rawSlot incoming.storageChanges[a]? k <;> cases rawSlot old.storageChanges[a]? k <;>
    by_cases h₁ : a ∈ old.storageClears <;> by_cases h₂ : a ∈ incoming.storageClears <;>
    simp [h₁, h₂]

private def touches (d : BlockDiff) (a : Address) : Prop :=
  a ∈ d.storageClears ∨ (d.storageChanges[a]?).isSome

private theorem merge_touches (old incoming metadata : BlockDiff) (a : Address) :
    touches (mergeEffects old incoming metadata) a ↔ touches old a ∨ touches incoming a := by
  simp only [touches, mergeEffects, Std.ExtTreeSet.mem_union_iff, mergeStorage_lookup]
  cases old.storageChanges[a]? <;> cases incoming.storageChanges[a]? <;>
    by_cases hc : a ∈ incoming.storageClears <;> simp [hc]

private theorem untouched_storage (σ : MathState) (d : BlockDiff) (a : Address)
    (ht : ¬ touches d a) : (σ.apply d).storage[a]? = σ.storage[a]? := by
  have hc : a ∉ d.storageClears := fun h ↦ ht (Or.inl h)
  have hw : d.storageChanges[a]? = none := by
    cases hs : d.storageChanges[a]? with
    | none => rfl
    | some writes => exact False.elim (ht (Or.inr (by simp [hs])))
  exact MathState.apply_storage_of_untouched σ d a hw hc

private theorem touched_storage_not_empty (σ : MathState) (d : BlockDiff) (a : Address)
    (ht : touches d a) : (σ.apply d).storage[a]? ≠ some (∅ : SlotMap) := by
  rw [MathState.apply_storage_lookup]
  cases hw : d.storageChanges[a]? with
  | none =>
    have hc : a ∈ d.storageClears := ht.resolve_right (by simp [hw])
    simp [hc]
  | some writes =>
    let out := writes.foldl (fun out k v ↦ if v = U256.zero then out.erase k else out.insert k v)
      ((if a ∈ d.storageClears then none else σ.storage[a]?).getD ∅)
    change (if out.isEmpty then none else some out) ≠ some ∅
    by_cases h : out.isEmpty = true
    · simp [h]
    · intro he
      have he' : out = ∅ := by simpa [h] using he
      exact h (Std.ExtTreeMap.isEmpty_iff.mpr he')

private theorem optional_map_eq (left right : Option SlotMap)
    (hl : left ≠ some ∅) (hr : right ≠ some ∅)
    (h : ∀ k, rawSlot left k = rawSlot right k) : left = right := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some slots =>
      exact False.elim (hr (congrArg some (Std.ExtTreeMap.ext_getElem? (fun k ↦ by
        simpa [rawSlot] using (h k).symm))))
  | some slots =>
    cases right with
    | none =>
      exact False.elim (hl (congrArg some (Std.ExtTreeMap.ext_getElem? (fun k ↦ by
        simpa [rawSlot] using h k))))
    | some other =>
      exact congrArg some (Std.ExtTreeMap.ext_getElem? (fun k ↦ h k))

private theorem sequential_storage (σ : MathState) (old incoming metadata : BlockDiff)
    (a : Address) : ((σ.apply old).apply incoming).storage[a]? =
      (σ.apply (mergeEffects old incoming metadata)).storage[a]? := by
  by_cases ht : touches old a ∨ touches incoming a
  · apply optional_map_eq
    · by_cases hi : touches incoming a
      · exact touched_storage_not_empty (σ.apply old) incoming a hi
      · rw [untouched_storage (σ.apply old) incoming a hi]
        exact touched_storage_not_empty σ old a (ht.resolve_right hi)
    · exact touched_storage_not_empty σ (mergeEffects old incoming metadata) a
        ((merge_touches old incoming metadata a).mpr ht)
    · exact sequential_slot σ old incoming metadata a
  · rw [untouched_storage _ incoming a (fun hi ↦ ht (Or.inr hi)),
      untouched_storage σ old a (fun ho ↦ ht (Or.inl ho)),
      untouched_storage σ (mergeEffects old incoming metadata) a
        (fun hm ↦ ht ((merge_touches old incoming metadata a).mp hm))]

private theorem apply_mergeEffects (σ : MathState) (old incoming metadata : BlockDiff) :
    (σ.apply old).apply incoming = σ.apply (mergeEffects old incoming metadata) := by
  apply MathState.ext_lookup
  · intro a
    rw [MathState.apply_accounts_lookup, MathState.apply_accounts_lookup σ,
      MathState.apply_accounts_lookup σ]
    simp only [mergeEffects, Std.ExtTreeMap.getElem?_union]
    cases incoming.accountChanges[a]? <;> rfl
  · exact sequential_storage σ old incoming metadata
  · intro hash
    rw [MathState.apply_code_lookup, MathState.apply_code_lookup σ,
      MathState.apply_code_lookup σ]
    simp only [mergeEffects, Std.ExtTreeMap.getElem?_union]
    cases incoming.codeChanges[hash]? <;> rfl

private def recordKey {Key : Type} [DecidableEq Key] (observed : List Key) (key : Key) : List Key :=
  if key ∈ observed then observed else observed ++ [key]

private def replayKeys {Key : Type} [DecidableEq Key] (observed keys : List Key) : List Key :=
  keys.foldl recordKey observed

private def observedTransaction (r : TxRevertible) : BlockDiff where
  accountChanges := r.accountWrites
  accountOrder := r.accountOrder.toList
  storageChanges := r.storageWrites
  storageAddressOrder := r.storageAddressOrder.toList
  storageSlotOrder := r.storageSlotOrder.map (fun _ index ↦ index.toList)
  codeChanges := r.codeWrites
  storageClears := r.storageClears

private def replayIndex {Key : Type} [Ord Key] [Std.TransOrd Key]
    (index : WriteOrder Key) (keys : List Key) : WriteOrder Key :=
  keys.foldl WriteOrder.record index

private theorem replayIndex_observes {Key : Type} [Ord Key] [Std.TransOrd Key] [Std.LawfulEqOrd Key]
    [DecidableEq Key] (index : WriteOrder Key) (keys : List Key) (wf : index.WF) :
    (replayIndex index keys).toList = replayKeys index.toList keys := by
  induction keys generalizing index with
  | nil => rfl
  | cons key tail ih =>
    change (replayIndex (index.record key) tail).toList = replayKeys (recordKey index.toList key) tail
    rw [ih _ (index.wf_record key wf), index.toList_record key wf]
    by_cases present : key ∈ index.toList
    · have indexed := (index.mem_toList_iff key wf).mp present
      simp [indexed, recordKey, present]
    · have unindexed : ¬(index.positions[key]?).isSome :=
        fun witness ↦ present ((index.mem_toList_iff key wf).mpr witness)
      simp [unindexed, recordKey, present]

private def eraseKeys {K : Type} [Ord K] [Std.TransOrd K] (original : WriteOrder K) (keys : List K) :
    WriteOrder K := keys.foldl WriteOrder.erase original

private def keepKey {K : Type} [DecidableEq K] (removed : List K) (key : K) : Bool :=
  decide (key ∉ removed)

private theorem filter_no_removals {K : Type} [DecidableEq K] (order : List K) :
    order.filter (keepKey []) = order :=
  List.filter_eq_self.mpr fun _ _ ↦ by simp [keepKey]

private theorem eraseKeys_wf {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (original : WriteOrder K) (keys : List K) (valid : original.WF) :
    (eraseKeys original keys).WF := by
  induction keys generalizing original with
  | nil => exact valid
  | cons key tail ih =>
    exact ih (original.erase key) (original.wf_erase key valid)

private theorem eraseKeys_observe {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    [DecidableEq K] (original : WriteOrder K) (removed : List K) (valid : original.WF) :
    (eraseKeys original removed).toList = original.toList.filter (keepKey removed) := by
  induction removed generalizing original with
  | nil => exact (filter_no_removals original.toList).symm
  | cons key tail ih =>
    change (eraseKeys (original.erase key) tail).toList = _
    rw [ih _ (original.wf_erase key valid), original.toList_erase key valid, List.filter_filter]
    apply List.filter_congr
    intro current _
    by_cases same : current = key
    · subst current
      simp [keepKey]
    · have cmp : compare key current ≠ .eq :=
        fun equal ↦ same (Std.LawfulEqOrd.eq_of_compare equal).symm
      simp [keepKey, cmp, same]

private theorem address_order {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    [DecidableEq K] (original : WriteOrder K) (removed visited : List K)
    (validWhenEdited : removed ≠ [] ∨ visited ≠ [] → original.WF) :
    (replayIndex (eraseKeys original removed) visited).toList =
      replayKeys (original.toList.filter (keepKey removed)) visited := by
  by_cases unchanged : removed = [] ∧ visited = []
  · obtain ⟨rfl, rfl⟩ := unchanged
    exact (filter_no_removals original.toList).symm
  · have edit : removed ≠ [] ∨ visited ≠ [] := by
      by_cases empty : removed = []
      · exact Or.inr (fun rest ↦ unchanged ⟨empty, rest⟩)
      · exact Or.inl empty
    have edited := validWhenEdited edit
    rw [replayIndex_observes _ _ (eraseKeys_wf original removed edited), eraseKeys_observe _ _ edited]

section

variable {K : Type} [Ord K] [Std.TransOrd K]

private theorem record_includes (order : WriteOrder K) (key : K) :
    ∃ position, (order.record key).positions[key]? = some position := by
  cases found : order.positions[key]? with
  | none =>
    refine ⟨order.next, ?_⟩
    simp [WriteOrder.record, found]
  | some position =>
    exact ⟨position, by simpa only [order.record_of_present key position found] using found⟩

private theorem replay_retains_all_present (keys : List K) (order : WriteOrder K)
    (present : ∀ key ∈ keys, ∃ position, order.positions[key]? = some position) :
    replayIndex order keys = order := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    obtain ⟨position, found⟩ := present key (List.mem_cons_self ..)
    have tailPresent : ∀ key ∈ rest, ∃ position, order.positions[key]? = some position :=
      fun key member ↦ present key (List.mem_cons_of_mem _ member)
    simpa only [replayIndex, List.foldl_cons, order.record_of_present key position found] using
      ih tailPresent

variable [Std.LawfulEqOrd K]

private theorem record_retains_position (order : WriteOrder K) (added selected : K)
    (position : Nat) (was : order.positions[selected]? = some position) :
    (order.record added).positions[selected]? = some position := by
  cases existing : order.positions[added]? with
  | some old => simpa only [order.record_of_present added old existing] using was
  | none =>
    have different : compare added selected ≠ .eq := by
      intro equal
      have same := Std.compare_eq_iff_eq.mp equal
      subst selected
      rw [existing] at was
      cases was
    simp [WriteOrder.record, existing, Std.ExtTreeMap.getElem?_insert, different, was]

private theorem replay_retains_position (keys : List K) (order : WriteOrder K) (selected : K)
    (position : Nat) (was : order.positions[selected]? = some position) :
    (replayIndex order keys).positions[selected]? = some position := by
  induction keys generalizing order with
  | nil => exact was
  | cons key rest ih =>
    simpa only [replayIndex, List.foldl_cons] using
      ih (order.record key) (record_retains_position order key selected position was)

private theorem replay_includes (keys : List K) (order : WriteOrder K) (selected : K)
    (member : selected ∈ keys) :
    ∃ position, (replayIndex order keys).positions[selected]? = some position := by
  induction keys generalizing order with
  | nil => cases member
  | cons key rest ih =>
    rcases List.mem_cons.mp member with rfl | inRest
    · obtain ⟨position, found⟩ := record_includes order selected
      exact ⟨position, by
        simpa only [replayIndex, List.foldl_cons] using
          replay_retains_position rest (order.record selected) selected position found⟩
    · simpa only [replayIndex, List.foldl_cons] using ih (order.record key) inRest

private theorem replay_idempotent (order : WriteOrder K) (keys : List K) :
    replayIndex (replayIndex order keys) keys = replayIndex order keys :=
  replay_retains_all_present keys (replayIndex order keys) fun selected member ↦
    replay_includes keys order selected member

end

private def observeSlots (indexes : Std.ExtTreeMap Address (WriteOrder Bytes32)) :
    Std.ExtTreeMap Address (List Bytes32) :=
  indexes.map (fun _ index ↦ index.toList)

private def assignVisited {α : Type} (old : Std.ExtTreeMap Address α)
    (visits : List Address) (choose : Address → α) : Std.ExtTreeMap Address α :=
  visits.foldl (fun order address ↦ order.insert address (choose address)) old

private theorem assignVisited_lookup {α : Type} (old : Std.ExtTreeMap Address α)
    (visits : List Address) (choose : Address → α) (a : Address) :
    (assignVisited old visits choose)[a]? = if a ∈ visits then some (choose a) else old[a]? := by
  induction visits generalizing old with
  | nil => simp [assignVisited]
  | cons address rest ih =>
    change (assignVisited (old.insert address (choose address)) rest choose)[a]? = _
    rw [ih, Std.ExtTreeMap.getElem?_insert]
    by_cases same : a = address
    · subst a
      by_cases later : address ∈ rest <;> simp [later]
    · have cmp : compare address a ≠ .eq :=
        fun sameOrder ↦ same (Std.LawfulEqOrd.eq_of_compare sameOrder).symm
      simp [same, cmp]

private theorem observed_assignVisited
    (old : Std.ExtTreeMap Address (WriteOrder Bytes32)) (removed visits : List Address)
    (oldPatch : Address → Bool) (keys : Address → List Bytes32)
    (wellFormedWhenReplayed : ∀ a ∈ visits, keys a ≠ [] → oldPatch a →
      ∀ (index : WriteOrder Bytes32), old[a]? = some index → index.WF) :
    let packed := assignVisited (removeClears old removed) visits (fun a ↦
      let seed := if oldPatch a then old[a]?.getD WriteOrder.empty else WriteOrder.empty
      replayIndex seed (keys a))
    let model := assignVisited (removeClears (observeSlots old) removed) visits (fun a ↦
      let seed := if oldPatch a then (observeSlots old)[a]?.getD [] else []
      replayKeys seed (keys a))
    observeSlots packed = model := by
  apply Std.ExtTreeMap.ext_getElem?
  intro a
  simp only [observeSlots, Std.ExtTreeMap.getElem?_map, assignVisited_lookup, removeClears_lookup]
  by_cases visited : a ∈ visits
  · simp only [visited, ↓reduceIte, Option.map_some, Option.some.injEq]
    by_cases hasPatch : oldPatch a
    · simp only [hasPatch, ↓reduceIte]
      cases found : old[a]? with
      | none =>
        simpa [WriteOrder.toList_empty] using replayIndex_observes (WriteOrder.empty : WriteOrder Bytes32) (keys a) WriteOrder.wf_empty
      | some index =>
        by_cases noKeys : keys a = []
        · simp [noKeys, replayIndex, replayKeys]
        · simpa [found] using replayIndex_observes index (keys a)
            (wellFormedWhenReplayed a visited noKeys hasPatch index found)
    · simpa [hasPatch, WriteOrder.toList_empty] using replayIndex_observes (WriteOrder.empty : WriteOrder Bytes32) (keys a) WriteOrder.wf_empty
  · simp only [visited, ↓reduceIte]
    by_cases cleared : a ∈ removed <;> simp [cleared]

private abbrev SlotIndexes := Std.ExtTreeMap Address (WriteOrder Bytes32)
private abbrev Seen := Std.ExtTreeSet Address

private def slotChoice (initial : SlotIndexes) (oldPatch : Address → Bool)
    (keys : Address → List Bytes32) (a : Address) : WriteOrder Bytes32 :=
  replayIndex (if oldPatch a then initial[a]?.getD WriteOrder.empty else WriteOrder.empty) (keys a)

private def visitSlot (oldPatch : Address → Bool) (keys : Address → List Bytes32)
    (acc : SlotIndexes × Seen) (a : Address) : SlotIndexes × Seen :=
  let (indexes, seen) := acc
  let seed := if seen.contains a || oldPatch a then indexes[a]?.getD WriteOrder.empty else WriteOrder.empty
  (indexes.insert a (replayIndex seed (keys a)), seen.insert a)

private theorem visitSlot_lookup (initial : SlotIndexes) (oldPatch : Address → Bool)
    (keys : Address → List Bytes32) (current : SlotIndexes) (seen : Seen) (a visiting : Address)
    (atQuery : current[a]? = if a ∈ seen then some (slotChoice initial oldPatch keys a) else initial[a]?) :
    let next := visitSlot oldPatch keys (current, seen) visiting
    next.1[a]? = if a ∈ next.2 then some (slotChoice initial oldPatch keys a) else initial[a]? := by
  change (current.insert visiting _)[a]? = if a ∈ seen.insert visiting then _ else _
  by_cases same : a = visiting
  · subst visiting
    rw [Std.ExtTreeMap.getElem?_insert_self, ite_eq_left Std.ExtTreeSet.mem_insert_self]
    by_cases duplicate : a ∈ seen
    · have hBool : seen.contains a = true := Std.ExtTreeSet.mem_iff_contains.mp duplicate
      rw [ite_eq_left duplicate] at atQuery
      simp only [hBool, Bool.true_or, ↓reduceIte, atQuery, Option.getD_some]
      simp only [slotChoice, replay_idempotent]
    · have hBool : seen.contains a = false := Bool.eq_false_iff.mpr
        (fun found ↦ duplicate (Std.ExtTreeSet.mem_iff_contains.mpr found))
      rw [ite_eq_right duplicate] at atQuery
      simp only [hBool, Bool.false_or, atQuery, slotChoice]
  · have cmp : compare visiting a ≠ .eq :=
      fun sameOrder ↦ same (Std.LawfulEqOrd.eq_of_compare sameOrder).symm
    simpa only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeSet.mem_insert, cmp, false_or, ↓reduceIte]
      using atQuery

private theorem visitSlots_lookup (initial : SlotIndexes) (oldPatch : Address → Bool)
    (keys : Address → List Bytes32) (visits : List Address)
    (current : SlotIndexes) (seen : Seen) (a : Address)
    (atQuery : current[a]? = if a ∈ seen then some (slotChoice initial oldPatch keys a) else initial[a]?) :
    (visits.foldl (visitSlot oldPatch keys) (current, seen)).1[a]? =
      if a ∈ visits ∨ a ∈ seen then some (slotChoice initial oldPatch keys a) else initial[a]? := by
  induction visits generalizing current seen with
  | nil => simpa using atQuery
  | cons visiting rest ih =>
    let next := visitSlot oldPatch keys (current, seen) visiting
    change (rest.foldl (visitSlot oldPatch keys) next).1[a]? = _
    rw [ih next.1 next.2 (visitSlot_lookup initial oldPatch keys current seen a visiting atQuery)]
    have order : compare visiting a = .eq ↔ a = visiting := by
      rw [Std.compare_eq_iff_eq, eq_comm]
    simp only [next, visitSlot, Std.ExtTreeSet.mem_insert, order, List.mem_cons]
    simp only [or_left_comm, or_assoc]

private theorem repeatedVisits_eq_assignVisited (initial : SlotIndexes) (visits : List Address)
    (oldPatch : Address → Bool) (keys : Address → List Bytes32) :
    (visits.foldl (visitSlot oldPatch keys) (initial, (∅ : Seen))).1 =
      assignVisited initial visits (slotChoice initial oldPatch keys) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro a
  rw [assignVisited_lookup]
  simpa using (visitSlots_lookup initial oldPatch keys visits initial ∅ a (by simp))

private theorem observed_repeatedVisits (old : SlotIndexes) (removed visits : List Address)
    (oldPatch : Address → Bool) (keys : Address → List Bytes32)
    (patchSurvives : ∀ a, oldPatch a → a ∉ removed)
    (wellFormedWhenReplayed : ∀ a ∈ visits, keys a ≠ [] → oldPatch a →
      ∀ (index : WriteOrder Bytes32), old[a]? = some index → index.WF) :
    let packed := (visits.foldl (visitSlot oldPatch keys) (removeClears old removed, (∅ : Seen))).1
    let model := assignVisited (removeClears (observeSlots old) removed) visits (fun a ↦
      let seed := if oldPatch a then (observeSlots old)[a]?.getD [] else []
      replayKeys seed (keys a))
    observeSlots packed = model := by
  dsimp only
  rw [repeatedVisits_eq_assignVisited]
  have choice_eq : slotChoice (removeClears old removed) oldPatch keys = fun a ↦
      replayIndex (if oldPatch a then old[a]?.getD WriteOrder.empty else WriteOrder.empty) (keys a) := by
    funext a
    unfold slotChoice
    by_cases keep : oldPatch a
    · rw [removeClears_lookup, ite_eq_right (patchSurvives a keep)]
    · simp [keep]
  rw [choice_eq]
  exact observed_assignVisited old removed visits oldPatch keys wellFormedWhenReplayed

private def liveAccounts (incoming : BlockDiff) : List Address :=
  incoming.accountOrder.filter (fun address ↦ (incoming.accountChanges[address]?).isSome)

private def liveStorage (incoming : BlockDiff) : List Address :=
  incoming.storageAddressOrder.filter (fun address ↦ (incoming.storageChanges[address]?).isSome)

private def liveSlots (incoming : BlockDiff) (address : Address) : List Bytes32 :=
  let patch := incoming.storageChanges[address]?.getD ∅
  (incoming.storageSlotOrder[address]?.getD []).filter (fun key ↦ (patch[key]?).isSome)

/-- Merge all incoming effects and replay their recorded live key order.
This total mathematical model retains optional slot metadata at untouched
addresses. Q120 distinguishes the model from the packed State operation. -/
def BlockDiff.merge (old incoming : BlockDiff) : BlockDiff :=
  let surviving := survivingPatches old incoming
  let visits := liveStorage incoming
  let clears := incoming.storageClears.toList
  let survivingAddresses := old.storageAddressOrder.filter (keepKey clears)
  let survivingSlots := removeClears old.storageSlotOrder clears
  let slotOrder := assignVisited survivingSlots visits (fun address ↦
    let seed := if (surviving[address]?).isSome then old.storageSlotOrder[address]?.getD [] else []
    replayKeys seed (liveSlots incoming address))
  { accountChanges := old.accountChanges ∪ incoming.accountChanges
    accountOrder := replayKeys old.accountOrder (liveAccounts incoming)
    storageChanges := mergeStorageAfterClears surviving incoming.storageChanges
    storageAddressOrder := replayKeys survivingAddresses visits
    storageSlotOrder := slotOrder
    codeChanges := old.codeChanges ∪ incoming.codeChanges
    storageClears := old.storageClears ∪ incoming.storageClears }

/-- Sequential raw application is exactly application of the merged diff. -/
theorem MathState.apply_merge (σ : MathState) (old incoming : BlockDiff) :
    (σ.apply old).apply incoming = σ.apply (old.merge incoming) := by
  rw [apply_mergeEffects σ old incoming (old.merge incoming)]
  exact MathState.apply_congr_effects _ _ _ rfl rfl rfl rfl

private def liveSlotsTx (r : TxRevertible) (a : Address) : List Bytes32 :=
  let patch := r.storageWrites[a]?.getD ∅
  let recorded := (r.storageSlotOrder[a]?.map WriteOrder.toList).getD []
  recorded.filter (fun key ↦ (patch[key]?).isSome)

private theorem liveSlotsTx_eq (r : TxRevertible) : liveSlotsTx r = liveSlots (observedTransaction r) := by
  funext a
  simp only [liveSlotsTx, liveSlots, observedTransaction, Std.ExtTreeMap.getElem?_map]

/-- Merge the successful post-BAL transaction into its block and reset the transaction.
EELS `src/ethereum/forks/amsterdam/state_tracker.py:823–858` at the pin owns
read accumulation, cumulative writes and reset. Q120 owns the raw replay
order. The preceding BAL action belongs to the caller. -/
def incorporateTxIntoBlock {m : Type → Type} (tx : TxState m) : BlockState m × TxState m :=
  let old := tx.block
  let incoming := tx.rev
  let clears := incoming.storageClears.toList
  let surviving := removeClears old.storageWrites clears
  let accountKeys := incoming.accountOrder.toList.filter (fun a ↦ (incoming.accountWrites[a]?).isSome)
  let addresses := eraseKeys old.storageAddressOrder clears
  let visits := incoming.storageAddressOrder.toList.filter (fun a ↦ (incoming.storageWrites[a]?).isSome)
  let slotIndexes := removeClears old.storageSlotOrder clears
  let slotIndexes := (visits.foldl
    (visitSlot (fun address ↦ (surviving[address]?).isSome) (liveSlotsTx incoming))
    (slotIndexes, (∅ : Seen))).1
  let block : BlockState m := { old with
    accountWrites := old.accountWrites ∪ incoming.accountWrites
    accountOrder := replayIndex old.accountOrder accountKeys
    storageWrites := mergeStorageAfterClears surviving incoming.storageWrites
    storageAddressOrder := replayIndex addresses visits
    storageSlotOrder := slotIndexes
    codeWrites := old.codeWrites ∪ incoming.codeWrites
    storageClears := old.storageClears ∪ incoming.storageClears
    accountReads := old.accountReads ∪ tx.obs.accountReads
    storageReads := old.storageReads ∪ tx.obs.storageReads
    codeReads := old.codeReads ∪ tx.obs.codeReads }
  (block, TxState.new block)

private theorem incorporate_extracts {m : Type → Type} (tx : TxState m)
    (accountValid : liveAccounts (observedTransaction tx.rev) ≠ [] → tx.block.accountOrder.WF)
    (addressValid : tx.rev.storageClears.toList ≠ [] ∨ liveStorage (observedTransaction tx.rev) ≠ [] →
      tx.block.storageAddressOrder.WF)
    (slotValid : ∀ a ∈ liveStorage (observedTransaction tx.rev),
      liveSlots (observedTransaction tx.rev) a ≠ [] →
      (survivingPatches (extractBlockDiff tx.block) (observedTransaction tx.rev))[a]?.isSome →
      ∀ (index : WriteOrder Bytes32), tx.block.storageSlotOrder[a]? = some index → index.WF) :
    extractBlockDiff (incorporateTxIntoBlock tx).1 =
      (extractBlockDiff tx.block).merge (observedTransaction tx.rev) := by
  have accounts : (replayIndex tx.block.accountOrder (liveAccounts (observedTransaction tx.rev))).toList =
      replayKeys tx.block.accountOrder.toList (liveAccounts (observedTransaction tx.rev)) := by
    by_cases noEdits : liveAccounts (observedTransaction tx.rev) = []
    · simp [noEdits, replayIndex, replayKeys]
    · exact replayIndex_observes _ _ (accountValid noEdits)
  have slots := observed_repeatedVisits tx.block.storageSlotOrder tx.rev.storageClears.toList
    (liveStorage (observedTransaction tx.rev))
    (fun a ↦ (survivingPatches (extractBlockDiff tx.block) (observedTransaction tx.rev))[a]?.isSome)
    (liveSlots (observedTransaction tx.rev)) (by
      intro a survives removed
      have cleared : a ∈ (observedTransaction tx.rev).storageClears := by simpa [observedTransaction] using removed
      simp [surviving_lookup, cleared] at survives) slotValid
  refine BlockDiff.ext rfl accounts rfl (address_order _ _ _ addressValid) ?_ rfl rfl
  simp only [incorporateTxIntoBlock, extractBlockDiff, BlockDiff.merge]
  rw [show liveSlotsTx tx.rev = liveSlots (observedTransaction tx.rev) from liveSlotsTx_eq tx.rev]
  exact slots

/-- The returned block carries the same mathematical view as the input transaction. -/
theorem incorporateTxIntoBlock_view {m : Type → Type} (σ : MathState) (tx : TxState m) :
    (incorporateTxIntoBlock tx).1.view σ = tx.view σ := by
  change σ.apply (extractBlockDiff (incorporateTxIntoBlock tx).1) =
    (σ.apply (extractBlockDiff tx.block)).apply (observedTransaction tx.rev)
  rw [MathState.apply_merge]
  exact MathState.apply_congr_effects _ _ _ rfl rfl rfl rfl

/-- The provider, acquired constants and oldest ancestor offset are retained. -/
theorem incorporateTxIntoBlock_context {m : Type → Type} (tx : TxState m) :
    let block := (incorporateTxIntoBlock tx).1
    (block.preState, block.consts, block.oldestAncestorOffset) =
    (tx.block.preState, tx.block.consts, tx.block.oldestAncestorOffset) := rfl

/-- Incorporation unions all three complete read sets. -/
theorem incorporateTxIntoBlock_reads {m : Type → Type} (tx : TxState m) :
    let block := (incorporateTxIntoBlock tx).1
    (block.accountReads, block.storageReads, block.codeReads) =
      (tx.block.accountReads ∪ tx.obs.accountReads,
        tx.block.storageReads ∪ tx.obs.storageReads,
        tx.block.codeReads ∪ tx.obs.codeReads) := rfl

/-- The returned transaction is fresh over the returned block. -/
theorem incorporateTxIntoBlock_next {m : Type → Type} (tx : TxState m) :
    (incorporateTxIntoBlock tx).2 = TxState.new (incorporateTxIntoBlock tx).1 := rfl

/-- Complete extraction agrees with diff merge when the old indexes that receive
replay or erasure are well formed. Empty replay and untouched slot metadata
require no index premise. The equality preserves all seven raw diff fields. -/
theorem extractBlockDiff_incorporateTxIntoBlock {m : Type → Type} (tx : TxState m)
    (accounts :
      tx.rev.accountOrder.toList.filter (fun a ↦ (tx.rev.accountWrites[a]?).isSome) ≠ [] →
        tx.block.accountOrder.WF)
    (addresses : tx.rev.storageClears.toList ≠ [] ∨
      tx.rev.storageAddressOrder.toList.filter (fun a ↦ (tx.rev.storageWrites[a]?).isSome) ≠ [] →
        tx.block.storageAddressOrder.WF)
    (slots : ∀ a ∈ tx.rev.storageAddressOrder.toList.filter
          (fun a ↦ (tx.rev.storageWrites[a]?).isSome),
      (((tx.rev.storageSlotOrder[a]?).map WriteOrder.toList).getD []).filter
        (fun k ↦ (((tx.rev.storageWrites[a]?).getD ∅)[k]?).isSome) ≠ [] →
      a ∉ tx.rev.storageClears → (tx.block.storageWrites[a]?).isSome →
      ∀ (index : WriteOrder Bytes32), tx.block.storageSlotOrder[a]? = some index → index.WF) :
    extractBlockDiff (incorporateTxIntoBlock tx).1 = (extractBlockDiff tx.block).merge
      ⟨tx.rev.accountWrites, tx.rev.accountOrder.toList, tx.rev.storageWrites,
        tx.rev.storageAddressOrder.toList, tx.rev.storageSlotOrder.map (fun _ index ↦ index.toList),
        tx.rev.codeWrites, tx.rev.storageClears⟩ := by
  apply incorporate_extracts tx accounts addresses
  intro a visited replayed surviving index found
  rw [surviving_lookup] at surviving
  by_cases cleared : a ∈ tx.rev.storageClears
  · simp [observedTransaction, cleared] at surviving
  · have oldPatch : (tx.block.storageWrites[a]?).isSome := by
      simpa only [observedTransaction, extractBlockDiff, cleared, ↓reduceIte] using surviving
    rw [← liveSlotsTx_eq] at replayed
    exact slots a visited replayed cleared oldPatch index found

/-- A key is in the recorded list exactly when it was observed or is the visited key. -/
private theorem recordKey_membership {K : Type} [DecidableEq K] (observed : List K)
    (visited key : K) :
    key ∈ recordKey observed visited ↔ key ∈ observed ∨ key = visited := by
  by_cases already : visited ∈ observed
  · rw [recordKey, ite_eq_left already]
    constructor
    · exact Or.inl
    · rintro (member | rfl)
      · exact member
      · exact already
  · rw [recordKey, ite_eq_right already]
    simp only [List.mem_append, List.mem_singleton]

/-- A key is in the replayed list exactly when it was observed or visited. -/
private theorem replayKeys_membership {K : Type} [DecidableEq K] (observed visits : List K)
    (key : K) :
    key ∈ replayKeys observed visits ↔ key ∈ observed ∨ key ∈ visits := by
  induction visits generalizing observed with
  | nil => simp only [replayKeys, List.foldl_nil, List.not_mem_nil, or_false]
  | cons visited rest induction =>
    change key ∈ replayKeys (recordKey observed visited) rest ↔ _
    rw [induction, recordKey_membership, List.mem_cons, or_assoc]

/-- Replaying visits into a well-formed index keeps it well formed. -/
private theorem replayIndex_wf {K : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (index : WriteOrder K) (visits : List K) (wf : index.WF) : (replayIndex index visits).WF := by
  induction visits generalizing index with
  | nil => exact wf
  | cons visited rest induction =>
    exact induction (index.record visited) (index.wf_record visited wf)

/-- For a well-formed index that agrees with a write map, the live keys of the index are
exactly the keys present in the map. -/
private theorem live_keys_cover {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (index : WriteOrder K) (writes : Std.ExtTreeMap K V) (wf : index.WF)
    (agrees : index.Agrees writes) (key : K) :
    key ∈ index.toList.filter (fun k ↦ writes[k]?.isSome) ↔ writes[key]?.isSome = true := by
  rw [List.mem_filter, index.mem_toList_iff key wf, agrees key, and_self]

/-- Replaying the keys of an incoming map into an index that agrees with an old map gives a
well-formed index that agrees with their union. -/
private theorem replayIndex_agrees_union {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    [DecidableEq K] (index : WriteOrder K) (old incoming : Std.ExtTreeMap K V) (keys : List K)
    (wf : index.WF) (agrees : index.Agrees old)
    (covers : ∀ key, key ∈ keys ↔ incoming[key]?.isSome = true) :
    (replayIndex index keys).WF ∧ (replayIndex index keys).Agrees (old ∪ incoming) := by
  have replayWF := replayIndex_wf index keys wf
  refine ⟨replayWF, ?_⟩
  intro key
  rw [Bool.eq_iff_iff, ← (replayIndex index keys).mem_toList_iff key replayWF,
    replayIndex_observes index keys wf, replayKeys_membership, index.mem_toList_iff key wf,
    agrees key, covers key, Std.ExtTreeMap.getElem?_union, Option.isSome_or, Bool.or_eq_true,
    or_comm]

/-- Erasing the same addresses from an index and its write map preserves agreement. -/
private theorem eraseKeys_agrees {V : Type} (index : WriteOrder Address)
    (writes : Std.ExtTreeMap Address V) (removed : List Address) (agrees : index.Agrees writes) :
    (eraseKeys index removed).Agrees (removeClears writes removed) := by
  induction removed generalizing index writes with
  | nil => exact agrees
  | cons address rest induction =>
    change (eraseKeys (index.erase address) rest).Agrees (removeClears (writes.erase address) rest)
    exact induction _ _ (index.agrees_erase_erase writes address agrees)

/-- Incorporation preserves well-formedness and agreement of the account index. -/
private theorem incorporated_account_index {m : Type → Type} (tx : TxState m)
    (old : tx.block.accountOrder.WF ∧ tx.block.accountOrder.Agrees tx.block.accountWrites)
    (incoming : tx.rev.accountOrder.WF ∧ tx.rev.accountOrder.Agrees tx.rev.accountWrites) :
    let b := (incorporateTxIntoBlock tx).1
    b.accountOrder.WF ∧ b.accountOrder.Agrees b.accountWrites := by
  exact replayIndex_agrees_union _ _ _ _ old.1 old.2
    (live_keys_cover tx.rev.accountOrder tx.rev.accountWrites incoming.1 incoming.2)

/-- Incorporation preserves well-formedness and agreement of the storage-address index. -/
private theorem incorporated_storage_address_index {m : Type → Type} (tx : TxState m)
    (old : tx.block.storageAddressOrder.WF ∧
      tx.block.storageAddressOrder.Agrees tx.block.storageWrites)
    (incoming : tx.rev.storageAddressOrder.WF ∧
      tx.rev.storageAddressOrder.Agrees tx.rev.storageWrites) :
    let b := (incorporateTxIntoBlock tx).1
    b.storageAddressOrder.WF ∧ b.storageAddressOrder.Agrees b.storageWrites := by
  let removed := tx.rev.storageClears.toList
  apply replayIndex_agrees_union _ _ _ _
    (eraseKeys_wf tx.block.storageAddressOrder removed old.1)
    (eraseKeys_agrees tx.block.storageAddressOrder tx.block.storageWrites removed old.2)
  intro address
  rw [live_keys_cover tx.rev.storageAddressOrder tx.rev.storageWrites incoming.1 incoming.2,
    Std.ExtTreeMap.getElem?_map, Option.isSome_map]

/-- An optional slot index covers a patch when the index, or `WriteOrder.empty` if it is
absent, is well formed and agrees with the patch. -/
private def IndexCoversSlots (index : Option (WriteOrder Bytes32)) (patch : SlotMap) : Prop :=
  let order := index.getD WriteOrder.empty
  order.WF ∧ order.Agrees patch

/-- When the transaction slot index at an address covers the transaction patch there, the
live slots at that address are exactly the slots present in the patch. -/
private theorem live_slots_tx_cover_patch (tx : TxRevertible) (address : Address)
    (patch : SlotMap)
    (binding : tx.storageWrites[address]? = some patch)
    (covered : IndexCoversSlots tx.storageSlotOrder[address]? patch) :
    ∀ key, key ∈ liveSlotsTx tx address ↔ patch[key]?.isSome = true := by
  let order := tx.storageSlotOrder[address]?.getD WriteOrder.empty
  have observed :
      (tx.storageSlotOrder[address]?.map WriteOrder.toList).getD [] = order.toList := by
    unfold order
    cases tx.storageSlotOrder[address]? with
    | none => exact WriteOrder.toList_empty.symm
    | some index => rfl
  intro key
  unfold liveSlotsTx
  rw [binding, Option.getD_some, observed]
  exact live_keys_cover order patch covered.1 covered.2 key

/-- The slot index that seeds incorporation at an address covers the surviving block patch
when the block slot index at an uncleared address covers the block patch there. A cleared
address starts from the empty index and the empty patch. -/
private theorem surviving_slot_seed_covers {m : Type → Type} (tx : TxState m) (address : Address)
    (old : address ∉ tx.rev.storageClears.toList → ∀ patch : SlotMap,
      tx.block.storageWrites[address]? = some patch →
      IndexCoversSlots tx.block.storageSlotOrder[address]? patch) :
    let removed := tx.rev.storageClears.toList
    let surviving := (removeClears tx.block.storageWrites removed)[address]?
    let initial := (removeClears tx.block.storageSlotOrder removed)[address]?
    let seed := if surviving.isSome then initial.getD WriteOrder.empty else WriteOrder.empty
    seed.WF ∧ seed.Agrees (surviving.getD ∅) := by
  dsimp only
  rw [removeClears_lookup, removeClears_lookup]
  by_cases cleared : address ∈ tx.rev.storageClears.toList
  · rw [ite_eq_left cleared, ite_eq_left cleared]
    exact ⟨WriteOrder.wf_empty, fun _ ↦ rfl⟩
  · rw [ite_eq_right cleared, ite_eq_right cleared]
    cases existing : tx.block.storageWrites[address]? with
    | none => exact ⟨WriteOrder.wf_empty, fun _ ↦ rfl⟩
    | some patch => exact old cleared patch existing

/-- After incorporation, the slot index at an address covers its final storage patch. The
premises are that the block slot index at an uncleared address covers the block patch
there, that the transaction slot index covers the transaction patch, and that an address
with a transaction patch is visited. -/
private theorem incorporated_present_patch_slot_index {m : Type → Type} (tx : TxState m)
    (address : Address) (patch : SlotMap)
    (old : address ∉ tx.rev.storageClears.toList → ∀ prior : SlotMap,
      tx.block.storageWrites[address]? = some prior →
      IndexCoversSlots tx.block.storageSlotOrder[address]? prior)
    (incoming : ∀ next : SlotMap, tx.rev.storageWrites[address]? = some next →
      IndexCoversSlots tx.rev.storageSlotOrder[address]? next)
    (visitNeeded : tx.rev.storageWrites[address]?.isSome = true →
      address ∈ tx.rev.storageAddressOrder.toList.filter
        (fun a ↦ tx.rev.storageWrites[a]?.isSome))
    (binding : (incorporateTxIntoBlock tx).1.storageWrites[address]? = some patch) :
    IndexCoversSlots (incorporateTxIntoBlock tx).1.storageSlotOrder[address]? patch := by
  let removed := tx.rev.storageClears.toList
  let surviving := removeClears tx.block.storageWrites removed
  let initial := removeClears tx.block.storageSlotOrder removed
  let visits :=
    tx.rev.storageAddressOrder.toList.filter (fun a ↦ tx.rev.storageWrites[a]?.isSome)
  let oldPatch := fun (a : Address) ↦ (surviving[a]?).isSome
  let keys := liveSlotsTx tx.rev
  change (mergeStorageAfterClears surviving tx.rev.storageWrites)[address]? = some patch at binding
  change IndexCoversSlots
    (visits.foldl (visitSlot oldPatch keys) (initial, (∅ : Seen))).1[address]? patch
  rw [repeatedVisits_eq_assignVisited, assignVisited_lookup]
  unfold mergeStorageAfterClears at binding
  rw [Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_map] at binding
  cases new : tx.rev.storageWrites[address]? with
  | none =>
    have unvisited : address ∉ visits := by
      intro member
      have present : tx.rev.storageWrites[address]?.isSome = true :=
        (List.mem_filter.mp member).2
      rw [new] at present
      cases present
    rw [ite_eq_right unvisited]
    have survives : surviving[address]? = some patch := by simpa [new] using binding
    unfold surviving at survives
    rw [removeClears_lookup] at survives
    split at survives
    next cleared => contradiction
    next uncleared =>
      unfold initial
      rw [removeClears_lookup, ite_eq_right uncleared]
      exact old uncleared patch survives
  | some next =>
    have visited : address ∈ visits := visitNeeded (by simp [new])
    rw [ite_eq_left visited]
    have result : (surviving[address]?.getD ∅) ∪ next = patch := by simpa [new] using binding
    rw [← result]
    have seed := surviving_slot_seed_covers tx address old
    exact replayIndex_agrees_union _ _ next _ seed.1 seed.2
      (live_slots_tx_cover_patch tx.rev address next new (incoming next new))

/-- Assume that the block and transaction account and storage-address indexes are well
formed and agree with their write maps. Assume the same for the slot indexes of the
present transaction patches and of the block patches at uncleared addresses. Then after
incorporation, the account index, the storage-address index and the slot index of each
present patch are well formed and agree with their write maps. Source:
`src/ethereum/forks/amsterdam/state_tracker.py:835–846` at `59c1473d`. -/
private theorem incorporated_order_indexes {m : Type → Type} (tx : TxState m)
    (oldAccount : tx.block.accountOrder.WF ∧ tx.block.accountOrder.Agrees tx.block.accountWrites)
    (incomingAccount : tx.rev.accountOrder.WF ∧ tx.rev.accountOrder.Agrees tx.rev.accountWrites)
    (oldAddresses : tx.block.storageAddressOrder.WF ∧
      tx.block.storageAddressOrder.Agrees tx.block.storageWrites)
    (incomingAddresses : tx.rev.storageAddressOrder.WF ∧
      tx.rev.storageAddressOrder.Agrees tx.rev.storageWrites)
    (oldSlots : ∀ address : Address, address ∉ tx.rev.storageClears.toList → ∀ patch : SlotMap,
      tx.block.storageWrites[address]? = some patch →
      IndexCoversSlots tx.block.storageSlotOrder[address]? patch)
    (incomingSlots : ∀ (address : Address) (patch : SlotMap),
      tx.rev.storageWrites[address]? = some patch →
      IndexCoversSlots tx.rev.storageSlotOrder[address]? patch) :
    let b := (incorporateTxIntoBlock tx).1
    (b.accountOrder.WF ∧ b.accountOrder.Agrees b.accountWrites) ∧
    (b.storageAddressOrder.WF ∧ b.storageAddressOrder.Agrees b.storageWrites) ∧
    (∀ (address : Address) (patch : SlotMap), b.storageWrites[address]? = some patch →
      IndexCoversSlots b.storageSlotOrder[address]? patch) := by
  refine ⟨incorporated_account_index tx oldAccount incomingAccount,
    incorporated_storage_address_index tx oldAddresses incomingAddresses,
    ?_⟩
  intro address patch binding
  exact incorporated_present_patch_slot_index tx address patch (oldSlots address)
    (incomingSlots address)
    (live_keys_cover tx.rev.storageAddressOrder tx.rev.storageWrites incomingAddresses.1
      incomingAddresses.2 address).mpr
    binding

private theorem structural_merge (state : MathState) (old incoming : BlockDiff)
    (oldValid : BlockDiff.StructuralPremises state old)
    (incomingValid : BlockDiff.StructuralPremises (state.apply old) incoming) :
    BlockDiff.StructuralPremises state (old.merge incoming) := by
  refine ⟨?_, ?_⟩
  · intro a deletion
    change (old.accountChanges ∪ incoming.accountChanges)[a]? = some none at deletion
    rw [Std.ExtTreeMap.getElem?_union] at deletion
    change a ∈ old.storageClears ∪ incoming.storageClears
    rw [Std.ExtTreeSet.mem_union_iff]
    cases incomingAccount : incoming.accountChanges[a]? with
    | none =>
      rw [incomingAccount] at deletion
      exact Or.inl (oldValid.1 a deletion)
    | some account =>
      rw [incomingAccount] at deletion
      exact Or.inr (incomingValid.1 a (incomingAccount.trans deletion))
  · intro a patch
    rw [← MathState.apply_merge state old incoming]
    change (mergeStorage old incoming)[a]?.isSome = true at patch
    cases incomingPatch : incoming.storageChanges[a]? with
    | some slots => exact incomingValid.2 a (by simp only [incomingPatch, Option.isSome_some])
    | none =>
      rw [mergeStorage_lookup, incomingPatch] at patch
      have notCleared : a ∉ incoming.storageClears := by
        intro cleared
        simp only [cleared, ite_true, Option.isSome_none, Bool.false_eq_true] at patch
      have oldPatch : old.storageChanges[a]?.isSome = true := by
        simpa only [notCleared, ite_false] using patch
      rw [MathState.apply_account?_eq]
      cases incomingAccount : incoming.accountChanges[a]? with
      | none => exact oldValid.2 a oldPatch
      | some account =>
        cases account with
        | none => exact False.elim (notCleared (incomingValid.1 a incomingAccount))
        | some _ => simp only [ne_eq, reduceCtorEq, not_false_eq_true]

private theorem incorporated_structural {m : Type → Type} (state : MathState) (tx : TxState m)
    (oldValid : BlockDiff.StructuralPremises state (extractBlockDiff tx.block))
    (incomingValid :
      BlockDiff.StructuralPremises (tx.block.view state) (observedTransaction tx.rev)) :
    BlockDiff.StructuralPremises state (extractBlockDiff (incorporateTxIntoBlock tx).1) := by
  rw [← tx.block.apply_extractBlockDiff state] at incomingValid
  exact (BlockDiff.structuralPremises_congr_effects state
    ((extractBlockDiff tx.block).merge (observedTransaction tx.rev))
    (extractBlockDiff (incorporateTxIntoBlock tx).1) rfl rfl rfl rfl).mp
    (structural_merge state (extractBlockDiff tx.block) (observedTransaction tx.rev)
      oldValid incomingValid)

private theorem order_enumerates {K V : Type} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (index : WriteOrder K) (writes : Std.ExtTreeMap K V)
    (wf : index.WF) (agrees : index.Agrees writes) :
    index.toList.Nodup ∧ ∀ key, key ∈ index.toList ↔ writes[key]?.isSome = true := by
  refine ⟨index.toList_nodup wf, ?_⟩
  intro key
  rw [index.mem_toList_iff key wf, agrees key]

private theorem extracted_slot_order {m : Type → Type} (b : BlockState m) (address : Address) :
    ((extractBlockDiff b).storageSlotOrder[address]?).getD [] =
      ((b.storageSlotOrder[address]?).getD WriteOrder.empty).toList := by
  rw [extractBlockDiff_storageSlotOrder, Std.ExtTreeMap.getElem?_map]
  cases b.storageSlotOrder[address]? with
  | none => exact WriteOrder.toList_empty.symm
  | some ordered => rfl

private theorem incorporated_extracted_wf_from_inputs {m : Type → Type}
    (state : MathState) (tx : TxState m)
    (oldStructural : BlockDiff.StructuralPremises state (extractBlockDiff tx.block))
    (incomingStructural :
      BlockDiff.StructuralPremises (tx.block.view state) (observedTransaction tx.rev))
    (oldAccount : tx.block.accountOrder.WF ∧ tx.block.accountOrder.Agrees tx.block.accountWrites)
    (incomingAccount : tx.rev.accountOrder.WF ∧ tx.rev.accountOrder.Agrees tx.rev.accountWrites)
    (oldAddresses : tx.block.storageAddressOrder.WF ∧
      tx.block.storageAddressOrder.Agrees tx.block.storageWrites)
    (incomingAddresses : tx.rev.storageAddressOrder.WF ∧
      tx.rev.storageAddressOrder.Agrees tx.rev.storageWrites)
    (oldSlots : ∀ address : Address, address ∉ tx.rev.storageClears.toList →
      ∀ patch : SlotMap, tx.block.storageWrites[address]? = some patch →
        IndexCoversSlots tx.block.storageSlotOrder[address]? patch)
    (incomingSlots : ∀ (address : Address) (patch : SlotMap),
      tx.rev.storageWrites[address]? = some patch →
        IndexCoversSlots tx.rev.storageSlotOrder[address]? patch) :
    BlockDiff.WF state (extractBlockDiff (incorporateTxIntoBlock tx).1) := by
  let block := (incorporateTxIntoBlock tx).1
  obtain ⟨account, addresses, slots⟩ :=
    incorporated_order_indexes tx oldAccount incomingAccount oldAddresses incomingAddresses
      oldSlots incomingSlots
  apply (BlockDiff.wf_iff state (extractBlockDiff block)).mpr
  refine ⟨incorporated_structural state tx oldStructural incomingStructural, ?_, ?_, ?_⟩
  · rw [extractBlockDiff_accountOrder, extractBlockDiff_accountChanges]
    exact order_enumerates block.accountOrder block.accountWrites account.1 account.2
  · rw [extractBlockDiff_storageAddressOrder, extractBlockDiff_storageChanges]
    exact order_enumerates block.storageAddressOrder block.storageWrites addresses.1 addresses.2
  · intro address patch present
    rw [extractBlockDiff_storageChanges] at present
    rw [extracted_slot_order]
    obtain ⟨wf, agrees⟩ := slots address patch present
    exact order_enumerates _ patch wf agrees

end STFSpec.State
