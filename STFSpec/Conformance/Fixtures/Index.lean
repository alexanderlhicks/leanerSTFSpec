/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/
import STFSpec.Conformance.Fixtures.Types
import Std.Data.TreeMap

/-!
# Internal fixture identity indexing

Deterministic order and explicit bounds for `EthConformance` tooling. This does
not implement the `core`/`ci` tier policies, whose membership/bound inputs remain open.
Spec guidance: `STFSpec/informal/modules/EthConformance.md`.
-/

namespace STFSpec.Conformance.Internal

private def identityCompare (a b : FixtureId) : Ordering :=
  (compare a.file b.file).then ((compare a.testId b.testId).then
    ((compare a.blockIndex b.blockIndex).then (compare a.infoHash b.infoHash)))

/-- Sort a fixture identity index and reject duplicate complete identities. -/
def sortedIndex (index : Array FixtureId) : Except FixtureError (Array FixtureId) := do
  let result := index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt) |>.toArray
  let mut previous : Option FixtureId := none
  for id in result do
    if previous == some id then throw (.duplicateIdentity id)
    previous := some id
  return result

private def directory (file : String) : String :=
  String.intercalate "/" (file.splitOn "/" |>.dropLast)

/-- Internal bounded index: include guest-specific EIP-8025 identities and the first
`bound` identities in each file's containing directory, after sorting. The caller supplies
`bound`; this helper does not choose a CI time budget or implement `selectSlice`. -/
def boundedIndex (bound : Nat) (index : Array FixtureId) :
    Except FixtureError (Array FixtureId) := do
  let index ← sortedIndex index
  let mut counts : Std.TreeMap String Nat := {}
  let mut selected := #[]
  for id in index do
    let dir := directory id.file
    let count := counts.getD dir 0
    counts := counts.insert dir (count + 1)
    if (id.file.splitOn "/").contains "eip8025_optional_proofs" || count < bound then
      selected := selected.push id
  return selected

end STFSpec.Conformance.Internal

namespace STFSpec.Conformance.Internal

attribute [local instance] lexOrd

private def identityKey (id : FixtureId) : String × String × Nat × String :=
  (id.file, id.testId, id.blockIndex, id.infoHash)

private theorem identityCompare_eq_key (a b : FixtureId) :
    identityCompare a b = compareOn identityKey a b := rfl

private instance : Std.TransCmp identityCompare := by
  change Std.TransCmp (compareOn identityKey)
  infer_instance

private theorem identity_compatible (o : Ordering) : (o != .gt) = o.isLE := by
  cases o <;> rfl

private theorem identity_trans (a b c : FixtureId) :
    (identityCompare a b != .gt) → (identityCompare b c != .gt) →
      (identityCompare a c != .gt) := by
  simp only [identity_compatible]
  exact Std.TransCmp.isLE_trans

private theorem identity_total (a b : FixtureId) :
    (identityCompare a b != .gt) || (identityCompare b a != .gt) := by
  rw [Std.OrientedCmp.eq_swap (cmp := identityCompare) (a := b) (b := a)]
  cases identityCompare a b <;> rfl

private theorem sortedIndex_success_result (index result : Array FixtureId)
    (returned : sortedIndex index = .ok result) :
    result = (index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt)).toArray := by
  unfold sortedIndex at returned
  simp only [bind, Except.bind] at returned
  split at returned
  · contradiction
  · exact (Except.ok.inj returned).symm

/-- A successful sorted index is a permutation of its input. -/
private theorem sortedIndex_success_perm (index result : Array FixtureId)
    (returned : sortedIndex index = .ok result) : result.Perm index := by
  rw [sortedIndex_success_result index result returned, Array.perm_iff_toList_perm,
    List.toList_toArray]
  exact List.mergeSort_perm _ _

/-- A successful sorted index is ordered by `identityCompare`. -/
private theorem sortedIndex_success_pairwise (index result : Array FixtureId)
    (returned : sortedIndex index = .ok result) :
    result.toList.Pairwise (fun a b ↦ identityCompare a b != .gt) := by
  rw [sortedIndex_success_result index result returned, List.toList_toArray]
  exact List.pairwise_mergeSort identity_trans identity_total _

private theorem identity_key_injective {a b : FixtureId}
    (equal : identityKey a = identityKey b) : a = b := by
  cases a
  cases b
  simp [identityKey, Prod.mk.injEq, FixtureId.mk.injEq] at equal ⊢
  exact equal

private theorem identity_antisymm {a b : FixtureId}
    (forward : identityCompare a b != .gt) (backward : identityCompare b a != .gt) : a = b := by
  rw [identity_compatible] at forward backward
  rw [Std.OrientedCmp.eq_swap (cmp := identityCompare) (a := b) (b := a)] at backward
  have cmpEq := Ordering.eq_eq_of_isLE_of_isLE_swap forward backward
  rw [identityCompare_eq_key] at cmpEq
  exact identity_key_injective (Std.compare_eq_iff_eq.mp cmpEq)

private theorem identity_beq_iff (a b : FixtureId) : (a == b) = true ↔ a = b := by
  cases a
  cases b
  simp [BEq.beq, instBEqFixtureId.beq]

private def checkPrevious (id : FixtureId) (previous : Option FixtureId) :
    Except FixtureError (ForInStep (Option FixtureId)) := do
  if previous == some id then throw (.duplicateIdentity id)
  return .yield (some id)

private theorem checkPrevious_cons (id : FixtureId) (rest : List FixtureId)
    (previous : Option FixtureId) :
    forIn (id :: rest) previous checkPrevious =
      if previous == some id then .error (.duplicateIdentity id)
      else forIn rest (some id) checkPrevious := by
  rw [List.forIn_cons]
  unfold checkPrevious
  split <;> rfl

private theorem successfulScan_nodup (ids : List FixtureId) (previous final : Option FixtureId)
    (ordered : ids.Pairwise (fun a b ↦ identityCompare a b != .gt))
    (scanned : forIn ids previous checkPrevious = .ok final) :
    (∀ first, ids.head? = some first → previous ≠ some first) ∧ ids.Nodup := by
  induction ids generalizing previous final with
  | nil => simp
  | cons id rest ih =>
    rw [checkPrevious_cons] at scanned
    have oldDiffers : previous ≠ some id := by
      intro equal
      subst previous
      have reflexive : ((some id : Option FixtureId) == some id) = true :=
        (identity_beq_iff id id).mpr rfl
      simp [reflexive] at scanned
    have checkFalse : (previous == some id) = false := by
      cases previous with
      | none => rfl
      | some value =>
        change (value == id) = false
        rw [Bool.eq_false_iff]
        intro equal
        exact oldDiffers (congrArg some ((identity_beq_iff _ _).mp equal))
    simp only [checkFalse, Bool.false_eq_true, ite_false] at scanned
    obtain ⟨afterHead, restNodup⟩ := ih (some id) final ordered.tail scanned
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, restNodup⟩⟩
    · intro first headEq
      cases headEq
      exact oldDiffers
    · intro repeated
      cases rest with
      | nil => simp at repeated
      | cons next tail =>
        have forward := (List.pairwise_cons.mp ordered).1 next (List.mem_cons_self ..)
        have backward : identityCompare next id != .gt := by
          rcases List.mem_cons.mp repeated with rfl | inTail
          · rw [Std.ReflCmp.compare_self (cmp := identityCompare)]
            rfl
          · exact (List.pairwise_cons.mp ordered.tail).1 id inTail
        have equal := identity_antisymm forward backward
        exact afterHead next rfl (congrArg some equal)

private theorem sortedIndex_eq_scan (index : Array FixtureId) :
    let ordered := index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt)
    sortedIndex index = (forIn ordered none checkPrevious >>= fun _ ↦ pure ordered.toArray) := by
  have throw_eq {α : Type} (error : FixtureError) :
      (throw error : Except FixtureError α) = .error error := rfl
  unfold sortedIndex
  simp only [bind, Except.bind, List.forIn_toArray, throw_eq, pure, Except.pure]
  have body : (fun (id : FixtureId) (previous : Option FixtureId) ↦
      if previous == some id then Except.error (.duplicateIdentity id)
      else Except.ok (.yield (some id))) = checkPrevious := by
    funext id previous
    unfold checkPrevious
    split <;> rfl
  rw [body]

private theorem sortedIndex_success_scan (index result : Array FixtureId)
    (returned : sortedIndex index = .ok result) :
    ∃ final, forIn result.toList none checkPrevious = .ok final := by
  rw [sortedIndex_success_result index result returned, List.toList_toArray]
  rw [sortedIndex_eq_scan] at returned
  simp only [bind, Except.bind] at returned
  split at returned
  · contradiction
  · exact ⟨_, ‹_›⟩

/-- A successful sorted index has no repeated identity. -/
private theorem sortedIndex_success_nodup (index result : Array FixtureId)
    (returned : sortedIndex index = .ok result) : result.toList.Nodup := by
  obtain ⟨final, scanned⟩ := sortedIndex_success_scan index result returned
  exact (successfulScan_nodup result.toList none final
    (sortedIndex_success_pairwise index result returned) scanned).2

private theorem nodup_successfulScan (ids : List FixtureId) (previous : Option FixtureId)
    (nodup : ids.Nodup) (different : ∀ id ∈ ids, previous ≠ some id) :
    ∃ final, forIn ids previous checkPrevious = .ok final := by
  induction ids generalizing previous with
  | nil => exact ⟨previous, rfl⟩
  | cons id rest ih =>
    have previousDiffers := different id (List.mem_cons_self ..)
    have checkFalse : (previous == some id) = false := by
      cases previous with
      | none => rfl
      | some value =>
        change (value == id) = false
        rw [Bool.eq_false_iff]
        intro equal
        exact previousDiffers (congrArg some ((identity_beq_iff _ _).mp equal))
    obtain ⟨headAbsent, restNodup⟩ := List.nodup_cons.mp nodup
    obtain ⟨final, scanned⟩ := ih (some id) restNodup (by
      intro other member equal
      cases equal
      exact headAbsent member)
    exact ⟨final, by simp only [checkPrevious_cons, checkFalse, Bool.false_eq_true, ite_false,
      scanned]⟩

/-- Sorting succeeds exactly when the input has no repeated identity. -/
private theorem sortedIndex_success_iff_input_nodup (index : Array FixtureId) :
    (∃ result, sortedIndex index = .ok result) ↔ index.toList.Nodup := by
  constructor
  · rintro ⟨result, returned⟩
    have same := Array.perm_iff_toList_perm.mp (sortedIndex_success_perm index result returned)
    exact same.nodup_iff.mp (sortedIndex_success_nodup index result returned)
  · intro nodup
    let ordered := index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt)
    have sortedNodup : ordered.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr nodup
    obtain ⟨final, scanned⟩ := nodup_successfulScan ordered none sortedNodup (by simp)
    exact ⟨ordered.toArray, by
      rw [sortedIndex_eq_scan]
      change (forIn ordered none checkPrevious >>= fun _ ↦ pure ordered.toArray) =
        .ok ordered.toArray
      rw [scanned]
      rfl⟩

/-- The first list identity equal to the one before it, starting from `previous`. -/
private def firstAdjacentRepeat (previous : Option FixtureId) : List FixtureId → Option FixtureId
  | [] => none
  | id :: rest =>
    if previous = some id then some id
    else firstAdjacentRepeat (some id) rest

private theorem optional_identity_beq_iff (previous : Option FixtureId) (id : FixtureId) :
    (previous == some id) = true ↔ previous = some id := by
  cases previous with
  | none =>
    change false = true ↔ (none : Option FixtureId) = some id
    simp
  | some value =>
    change (value == id) = true ↔ some value = some id
    simpa only [Option.some.injEq] using identity_beq_iff value id

private theorem scan_firstAdjacentRepeat
    (ids : List FixtureId) (previous : Option FixtureId) :
    match firstAdjacentRepeat previous ids with
    | none => ∃ final, forIn ids previous checkPrevious = .ok final
    | some repeated =>
      forIn ids previous checkPrevious = .error (.duplicateIdentity repeated) := by
  induction ids generalizing previous with
  | nil => exact ⟨previous, rfl⟩
  | cons id rest ih =>
    rw [checkPrevious_cons, firstAdjacentRepeat]
    by_cases same : previous = some id
    · have compares := (optional_identity_beq_iff _ _).mpr same
      rw [ite_eq_left compares, ite_eq_left same]
    · have compares : ¬ (previous == some id) = true :=
        fun tested ↦ same ((optional_identity_beq_iff _ _).mp tested)
      rw [ite_eq_right compares, ite_eq_right same]
      exact ih (some id)

/-- `sortedIndex` returns the merge-sorted identities, or reports their first adjacent
repeat. -/
private theorem sortedIndex_firstAdjacentRepeat (index : Array FixtureId) :
    let ordered := index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt)
    sortedIndex index = match firstAdjacentRepeat none ordered with
      | none => .ok ordered.toArray
      | some repeated => .error (.duplicateIdentity repeated) := by
  dsimp only
  rw [sortedIndex_eq_scan]
  let ordered := index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt)
  have scanned := scan_firstAdjacentRepeat ordered none
  change (forIn ordered none checkPrevious >>= fun _ ↦ pure ordered.toArray) = _
  cases found : firstAdjacentRepeat none ordered with
  | none =>
    rw [found] at scanned
    obtain ⟨_, finished⟩ := scanned
    rw [finished]
    rfl
  | some repeated =>
    rw [found] at scanned
    rw [scanned]
    rfl

private theorem sortedIndex_error_firstAdjacentRepeat (index : Array FixtureId)
    (reported : FixtureId) :
    sortedIndex index = .error (.duplicateIdentity reported) ↔
      firstAdjacentRepeat none (index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt)) =
        some reported := by
  rw [sortedIndex_firstAdjacentRepeat]
  cases found : firstAdjacentRepeat none
      (index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt)) with
  | none => simp
  | some repeated => simp

private theorem sortedIndex_scan_pairwise (index : Array FixtureId) :
    (index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt)).Pairwise
      (fun a b ↦ identityCompare a b != .gt) :=
  List.pairwise_mergeSort identity_trans identity_total _

private theorem firstAdjacentRepeat_prefix (ids : List FixtureId)
    (previous : Option FixtureId) (reported : FixtureId)
    (found : firstAdjacentRepeat previous ids = some reported) :
    (previous = some reported ∧ ∃ suffix, ids = reported :: suffix) ∨
    ∃ earlierIds suffix, ids = earlierIds ++ reported :: reported :: suffix ∧
      firstAdjacentRepeat previous (earlierIds ++ [reported]) = none := by
  induction ids generalizing previous with
  | nil => simp [firstAdjacentRepeat] at found
  | cons id rest ih =>
    rw [firstAdjacentRepeat] at found
    by_cases same : previous = some id
    · rw [ite_eq_left same] at found
      obtain rfl := Option.some.inj found
      exact .inl ⟨same, rest, rfl⟩
    · rw [ite_eq_right same] at found
      rcases ih (some id) found with
        ⟨sameId, suffix, restEq⟩ | ⟨earlierIds, suffix, restEq, earlier⟩
      · obtain rfl := Option.some.inj sameId
        exact .inr ⟨[], suffix, congrArg (List.cons id) restEq,
          by simp [firstAdjacentRepeat, same]⟩
      · exact .inr ⟨id :: earlierIds, suffix, congrArg (List.cons id) restEq,
          by simp [firstAdjacentRepeat, same, earlier]⟩

private theorem sortedIndex_duplicate_starts_at_first_pair (index : Array FixtureId)
    (reported : FixtureId)
    (returned : sortedIndex index = .error (.duplicateIdentity reported)) :
    ∃ earlierIds suffix,
      index.toList.mergeSort (fun a b ↦ identityCompare a b != .gt) =
        earlierIds ++ reported :: reported :: suffix ∧
      firstAdjacentRepeat none (earlierIds ++ [reported]) = none := by
  have found := (sortedIndex_error_firstAdjacentRepeat index reported).mp returned
  rcases firstAdjacentRepeat_prefix _ none reported found with ⟨impossible, _⟩ | witness
  · contradiction
  · exact witness

private def precedingDirectoryCount (earlier : List FixtureId) (dir : String) : Nat :=
  earlier.countP fun id ↦ directory id.file == dir

private def isGuestProofPath (id : FixtureId) : Bool :=
  (id.file.splitOn "/").contains "eip8025_optional_proofs"

/-- Keep an identity when it has a guest proof path or when fewer than `bound` earlier
identities share its directory. -/
private def boundedProjection (bound : Nat) (rest : List FixtureId) (earlier : List FixtureId) :
    List FixtureId :=
  match rest with
  | [] => []
  | id :: tail =>
    let following := boundedProjection bound tail (id :: earlier)
    if isGuestProofPath id || decide (precedingDirectoryCount earlier (directory id.file) < bound)
    then id :: following
    else following

private def selectionVisit (bound : Nat) (id : FixtureId)
    (acc : Std.TreeMap String Nat × Array FixtureId) :
    Except FixtureError (ForInStep (Std.TreeMap String Nat × Array FixtureId)) :=
  let dir := directory id.file
  let count := acc.1.getD dir 0
  let counts := acc.1.insert dir (count + 1)
  let selected := if isGuestProofPath id || decide (count < bound) then acc.2.push id else acc.2
  pure (.yield (counts, selected))

private theorem selection_counts_insert (counts : Std.TreeMap String Nat) (id : FixtureId)
    (earlier : List FixtureId)
    (agrees : ∀ dir, counts.getD dir 0 = precedingDirectoryCount earlier dir) :
    ∀ dir, (counts.insert (directory id.file) (counts.getD (directory id.file) 0 + 1)).getD dir 0 =
      precedingDirectoryCount (id :: earlier) dir := by
  intro dir
  rw [Std.TreeMap.getD_insert]
  unfold precedingDirectoryCount
  rw [List.countP_cons]
  by_cases same : directory id.file = dir
  · subst dir
    simp [agrees, precedingDirectoryCount]
  · have compared : compare (directory id.file) dir ≠ .eq :=
      fun equal ↦ same (Std.compare_eq_iff_eq.mp equal)
    have unequal : (directory id.file == dir) = false := by simp [same]
    simp [compared, unequal, agrees, precedingDirectoryCount]

private theorem bounded_scan_projection (bound : Nat) (rest earlier : List FixtureId)
    (selected : Array FixtureId) (counts : Std.TreeMap String Nat)
    (agrees : ∀ dir, counts.getD dir 0 = precedingDirectoryCount earlier dir) :
    ∃ updated : Std.TreeMap String Nat,
      forIn rest (counts, selected) (selectionVisit bound) =
        Except.ok
          (updated, (selected.toList ++ boundedProjection bound rest earlier).toArray) := by
  induction rest generalizing earlier selected counts with
  | nil => exact ⟨counts, by simp [boundedProjection]; rfl⟩
  | cons id tail ih =>
    let nextCounts := counts.insert (directory id.file) (counts.getD (directory id.file) 0 + 1)
    have preserved : ∀ dir, nextCounts.getD dir 0 = precedingDirectoryCount (id :: earlier) dir :=
      selection_counts_insert counts id earlier agrees
    rw [List.forIn_cons]
    unfold selectionVisit
    dsimp only [Prod.fst, Prod.snd]
    simp only [pure, Except.pure, bind, Except.bind]
    have count := agrees (directory id.file)
    unfold boundedProjection
    by_cases keep : (isGuestProofPath id ||
        decide (precedingDirectoryCount earlier (directory id.file) < bound)) = true
    · obtain ⟨updated, result⟩ := ih (id :: earlier) (selected.push id) nextCounts preserved
      refine ⟨updated, ?_⟩
      change forIn tail
        (nextCounts, (if isGuestProofPath id ||
            decide (counts.getD (directory id.file) 0 < bound) then selected.push id
          else selected)) (selectionVisit bound) = _
      simpa only [count, keep, ite_true, Array.toList_push, List.append_assoc,
        List.singleton_append] using result
    · obtain ⟨updated, result⟩ := ih (id :: earlier) selected nextCounts preserved
      refine ⟨updated, ?_⟩
      change forIn tail
        (nextCounts, (if isGuestProofPath id ||
            decide (counts.getD (directory id.file) 0 < bound) then selected.push id
          else selected)) (selectionVisit bound) = _
      simpa only [count, keep, Bool.false_eq_true, ite_false] using result

/-- After a successful sort, `boundedIndex` equals `boundedProjection` of the sorted order. -/
private theorem bounded_index_projection (bound : Nat) (input ordered : Array FixtureId)
    (sorted : sortedIndex input = .ok ordered) :
    boundedIndex bound input = .ok (boundedProjection bound ordered.toList []).toArray := by
  unfold boundedIndex
  rw [sorted]
  simp only [bind, Except.bind]
  let empty : Std.TreeMap String Nat := {}
  have empty_agrees : ∀ dir, empty.getD dir 0 = precedingDirectoryCount [] dir :=
    fun dir ↦ by simp [empty, precedingDirectoryCount]
  obtain ⟨updated, scanned⟩ :=
    bounded_scan_projection bound ordered.toList [] #[] empty empty_agrees
  have body : (fun (id : FixtureId) (acc : Std.TreeMap String Nat × Array FixtureId) ↦
      if (id.file.splitOn "/").contains "eip8025_optional_proofs" ||
          decide (acc.1.getD (directory id.file) 0 < bound) then
        (pure (.yield (acc.1.insert (directory id.file)
          (acc.1.getD (directory id.file) 0 + 1), acc.2.push id)) :
          Except FixtureError (ForInStep (Std.TreeMap String Nat × Array FixtureId)))
      else pure (.yield (acc.1.insert (directory id.file)
        (acc.1.getD (directory id.file) 0 + 1), acc.2))) = selectionVisit bound := by
    funext id acc
    unfold selectionVisit isGuestProofPath
    by_cases keep : ((id.file.splitOn "/").contains "eip8025_optional_proofs" ||
          decide (acc.1.getD (directory id.file) 0 < bound)) = true
    · simp only [keep, ite_true]
    · simp only [keep, Bool.false_eq_true, ite_false]
  rw [body, ← Array.forIn_toList, scanned]
  rfl

private theorem bounded_projection_sublist (bound : Nat) (rest earlier : List FixtureId) :
    (boundedProjection bound rest earlier).Sublist rest := by
  induction rest generalizing earlier with
  | nil => exact List.Sublist.slnil
  | cons id tail ih =>
    unfold boundedProjection
    split
    · exact (ih (id :: earlier)).cons_cons id
    · exact (ih (id :: earlier)).cons id

private theorem bounded_projection_keeps_guest_proofs (bound : Nat) (rest earlier : List FixtureId)
    (id : FixtureId) (member : id ∈ rest) (guest : isGuestProofPath id = true) :
    id ∈ boundedProjection bound rest earlier := by
  induction rest generalizing earlier with
  | nil => simp at member
  | cons front tail ih =>
    unfold boundedProjection
    rcases List.mem_cons.mp member with rfl | inTail
    · rw [guest, Bool.true_or, ite_eq_left rfl]
      exact List.mem_cons_self ..
    · have kept := ih (front :: earlier) inTail
      split
      · exact List.mem_cons_of_mem _ kept
      · exact kept

/-- `boundedIndex` returns the exact sort error. -/
private theorem bounded_index_propagates_error (bound : Nat) (index : Array FixtureId)
    (error : FixtureError) (failed : sortedIndex index = .error error) :
    boundedIndex bound index = .error error := by
  unfold boundedIndex
  rw [failed]
  rfl

/-- A bounded selection is a sublist of the sorted order. -/
private theorem bounded_index_result_sublist (bound : Nat)
    (input ordered selected : Array FixtureId)
    (sorted : sortedIndex input = .ok ordered)
    (bounded : boundedIndex bound input = .ok selected) :
    selected.toList.Sublist ordered.toList := by
  obtain rfl :=
    Except.ok.inj ((bounded_index_projection bound input ordered sorted).symm.trans bounded)
  rw [List.toList_toArray]
  exact bounded_projection_sublist bound ordered.toList []

/-- A bounded selection keeps every sorted identity with a guest proof path. -/
private theorem bounded_index_keeps_guest_proofs (bound : Nat)
    (input ordered selected : Array FixtureId)
    (sorted : sortedIndex input = .ok ordered) (bounded : boundedIndex bound input = .ok selected)
    (id : FixtureId) (member : id ∈ ordered.toList) (guest : isGuestProofPath id = true) :
    id ∈ selected.toList := by
  obtain rfl :=
    Except.ok.inj ((bounded_index_projection bound input ordered sorted).symm.trans bounded)
  rw [List.toList_toArray]
  exact bounded_projection_keeps_guest_proofs bound ordered.toList [] id member guest

end STFSpec.Conformance.Internal
