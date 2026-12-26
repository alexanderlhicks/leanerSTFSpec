/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/
import ToVCVio.Trie.PatriciaSupport
import Std.Data.ExtTreeMap.Lemmas

/-!
# Canonical finite-map observational realization

Library `ToVCVio` in `STFSpecSecurity`. Every actual finite map satisfying
`NonemptyValues`, including the empty map, has a canonical resolved optional root
with the same complete byte observations at every finite key.
A private executable constructor supplies the witness for the public existence law.
The constructor and its proof of the complete lookup law stay in this module.
Spec guidance: `STFSpec/informal/modules/ToVCVio.md` §§5/7.
-/

open STFSpec.Commit

namespace ToVCVio.Trie

private abbrev Key := List (Fin 16)
private abbrev Entry := Key × PresentValue
private abbrev Entries := List Entry

/-! ### Residual entries and strict descent -/

private def mass : Entries → Nat
  | [] => 0
  | e :: rest => e.1.length + 1 + mass rest
private def childEntries (digit : Fin 16) : Entries → Entries
  | [] => []
  | ([], _) :: rest => childEntries digit rest
  | (head :: tail, value) :: rest =>
    if head = digit then (tail, value) :: childEntries digit rest else childEntries digit rest
private def terminal : Entries → Terminal
  | [] => none
  | ([], value) :: _ => some value
  | (_ :: _, _) :: rest => terminal rest
private def Distinct (es : Entries) : Prop := (es.map Prod.fst).Nodup
private def Realizes (root : Option FullTree) (es : Entries) : Prop :=
  ∀ key value, lookupRoot root key = some value ↔ (key, value) ∈ es
private theorem mass_child_le (digit : Fin 16) (es : Entries) :
    mass (childEntries digit es) ≤ mass es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
    rcases e with ⟨key, value⟩
    cases key with
    | nil => simp only [childEntries, mass]; omega
    | cons head tail =>
      simp only [childEntries]
      split
      · simp only [mass, List.length_cons]; omega
      · simp only [mass, List.length_cons]; omega
private theorem mass_child_lt (digit : Fin 16) (e : Entry) (rest : Entries) :
    mass (childEntries digit (e :: rest)) < mass (e :: rest) := by
  have h := mass_child_le digit rest
  rcases e with ⟨key, value⟩
  cases key with
  | nil => simp only [childEntries, mass]; omega
  | cons head tail =>
    simp only [childEntries]
    split
    · simp only [mass, List.length_cons]; omega
    · simp only [mass, List.length_cons]; omega
private theorem mem_child (digit : Fin 16) (es : Entries) (key : Key) (value : PresentValue) :
    (key, value) ∈ childEntries digit es ↔ (digit :: key, value) ∈ es := by
  induction es with
  | nil => simp [childEntries]
  | cons e rest ih =>
    rcases e with ⟨path, v⟩
    cases path with
    | nil => simp [childEntries, ih]
    | cons head tail =>
      by_cases hh : head = digit
      · subst head
        simp [childEntries, ih]
      · simp [childEntries, hh, ih, Ne.symm hh]
private theorem distinct_tail (e : Entry) (es : Entries) (hd : Distinct (e :: es)) :
    Distinct es := (List.nodup_cons.mp hd).2
private theorem distinct_key (e : Entry) (es : Entries) (hd : Distinct (e :: es)) :
    e.1 ∉ es.map Prod.fst := (List.nodup_cons.mp hd).1
private theorem distinct_child (digit : Fin 16) (es : Entries) (hd : Distinct es) :
    Distinct (childEntries digit es) := by
  induction es with
  | nil => simp [Distinct, childEntries]
  | cons e rest ih =>
    have ht := ih (distinct_tail e rest hd)
    have hk := distinct_key e rest hd
    rcases e with ⟨key, value⟩
    cases key with
    | nil => exact ht
    | cons head tail =>
      simp only [childEntries]
      split
      · next hh =>
        subst head
        apply List.nodup_cons.mpr
        refine ⟨?_, ht⟩
        intro hm
        obtain ⟨⟨q, v⟩, hv, hq⟩ := List.mem_map.mp hm
        change q = tail at hq
        subst q
        have he := (mem_child digit rest tail v).mp hv
        exact hk (List.mem_map.mpr ⟨(digit :: tail, v), he, rfl⟩)
      · exact ht
private theorem terminal_some (es : Entries) (hd : Distinct es) (value : PresentValue) :
    terminal es = some value ↔ ([], value) ∈ es := by
  induction es with
  | nil => simp [terminal]
  | cons e rest ih =>
    have ht := distinct_tail e rest hd
    have hk := distinct_key e rest hd
    rcases e with ⟨key, v⟩
    cases key with
    | nil =>
      have hn : ([], value) ∉ rest := by
        intro hm
        exact hk (List.mem_map.mpr ⟨([], value), hm, rfl⟩)
      simp [terminal, hn, eq_comm]
    | cons head tail => simp [terminal, ih ht]
/-! ### Actual numeric occupancy and canonical existential assembly -/

private def slots (children : Fin 16 → Option FullTree) : List (Fin 16) :=
  (List.ofFn (fun i : Fin 16 ↦ i)).filter (fun i ↦ (children i).isSome)
private theorem fullCount_slots (children : Fin 16 → Option FullTree) :
    fullCount children = (slots children).length := by
  have hm : (List.ofFn (fun i : Fin 16 ↦ i)).map children = List.ofFn children := by
    simpa only [Function.comp_def] using
      (List.map_ofFn (f := fun i : Fin 16 ↦ i) (g := children))
  rw [fullCount, ← hm, List.filter_map, List.length_map]
  rfl
private theorem slot_some (children : Fin 16 → Option FullTree) (i : Fin 16)
    (hi : i ∈ slots children) : ∃ child, children i = some child := by
  have hs := (List.mem_filter.mp hi).2
  cases hc : children i with
  | none => simp [hc] at hs
  | some child => exact ⟨child, rfl⟩
private theorem slot_none (children : Fin 16 → Option FullTree) (i : Fin 16)
    (hi : i ∉ slots children) : children i = none := by
  cases hc : children i with
  | none => rfl
  | some child =>
    apply False.elim
    apply hi
    apply List.mem_filter.mpr
    exact ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, by simp [hc]⟩
/-- Normalize the branch with children `cs` and terminal `t` to an optional root.
No child and no terminal give `none`, and a lone terminal gives a leaf with the empty path.
A lone child without a terminal gets its digit through `prepend`.
Every other case keeps the branch. -/
private def makeBranch (cs : Fin 16 → Option FullTree) (t : Terminal) : Option FullTree :=
  match slots cs, t with
  | [], none => none
  | [], some v => some (.leaf (Nibbles.ofList []) v)
  | [i], none => (cs i).map (prepend (Nibbles.ofList [i]))
  | _, _ => some (.branch cs t)

/-- If every present child of `cs` is canonical, then `makeBranch cs t` is a canonical root.
It has the same lookup as the branch with children `cs` and terminal `t` at every key. -/
private theorem makeBranch_spec (cs : Fin 16 → Option FullTree) (t : Terminal)
    (hc : ∀ i tree, cs i = some tree → Canonical tree) :
    CanonicalRoot (makeBranch cs t) ∧
      ∀ key, lookupRoot (makeBranch cs t) key = lookup (.branch cs t) key := by
  have canonical_many (hm : 2 ≤ fullCount cs + terminalCount t) :
      Canonical (.branch cs t) := Canonical.branch cs t hc hm
  cases hs : slots cs with
  | nil =>
    have hn (i : Fin 16) : cs i = none := slot_none cs i (by simp [hs])
    cases t with
    | none =>
      simp only [makeBranch, hs]
      refine ⟨True.intro, ?_⟩
      intro key
      cases key with
      | nil => rw [lookupRoot_none, lookup_branch_nil]
      | cons i rest => rw [lookupRoot_none, lookup_branch_cons, hn, lookupRoot_none]
    | some v =>
      simp only [makeBranch, hs]
      refine ⟨Canonical.leaf _ _, ?_⟩
      intro key
      rw [lookupRoot_some, lookup_leaf, Nibbles.toList_ofList]
      cases key with
      | nil => rw [lookup_branch_nil]; rfl
      | cons i rest => rw [lookup_branch_cons, hn, lookupRoot_none]; rfl
  | cons i rest =>
    cases rest with
    | nil =>
      cases t with
      | some v =>
        simp only [makeBranch, hs]
        refine ⟨?_, fun _ ↦ lookupRoot_some _ _⟩
        apply canonical_many
        rw [fullCount_slots, hs]
        simp [terminalCount]
      | none =>
        obtain ⟨tree, ht⟩ := slot_some cs i (by simp [hs])
        have hn (j : Fin 16) (hj : j ≠ i) : cs j = none :=
          slot_none cs j (by simp [hs, hj])
        simp only [makeBranch, hs, ht, Option.map_some]
        refine ⟨prepend_canonical _ tree (hc i tree ht), ?_⟩
        intro key
        rw [lookupRoot_some, lookup_prepend, Nibbles.toList_ofList]
        cases key with
        | nil => rw [stripPrefix_short, lookup_branch_nil]; rfl
        | cons j rest =>
          rw [stripPrefix_cons, lookup_branch_cons]
          by_cases hj : j = i
          · subst j
            rw [ite_eq_left rfl, stripPrefix_nil, ht, lookupRoot_some]; rfl
          · rw [ite_eq_right (Ne.symm hj), hn j hj, lookupRoot_none]; rfl
    | cons j tail =>
      have hb : Canonical (.branch cs t) := by
        apply canonical_many
        rw [fullCount_slots, hs]
        simp only [List.length_cons]
        omega
      cases t <;> simp only [makeBranch, hs] <;> exact ⟨hb, fun _ ↦ lookupRoot_some _ _⟩

/-- Build the optional resolved root of a residual entry list.
The empty list gives `none`. A nonempty list builds one child for each numeric digit from
the entries below that digit, and stores the sixteen children in a vector.
Then `makeBranch` combines the children with the terminal of the list.
Each child list has a smaller `mass`, so the recursion terminates. -/
private def buildEntries : (es : Entries) → Option FullTree
  | [] => none
  | e :: rest =>
    let children := Vector.ofFn (fun digit : Fin 16 ↦
      buildEntries (childEntries digit (e :: rest)))
    makeBranch (fun digit ↦ children[digit.val]) (terminal (e :: rest))
termination_by es => mass es
decreasing_by exact mass_child_lt _ _ _

/-- On a nonempty list, `buildEntries` equals `makeBranch` applied to the direct recursive
children and the terminal of the list. -/
private theorem buildEntries_cons (e : Entry) (rest : Entries) :
    buildEntries (e :: rest) =
      makeBranch (fun i ↦ buildEntries (childEntries i (e :: rest))) (terminal (e :: rest)) := by
  rw [buildEntries]
  change makeBranch
      (fun i ↦ (Vector.ofFn fun digit : Fin 16 ↦
        buildEntries (childEntries digit (e :: rest)))[i.val])
      (terminal (e :: rest)) = _
  congr 1
  funext i
  rw [Vector.getElem_ofFn]

/-- For residual entries with distinct keys, `buildEntries` returns a canonical root.
Its lookup returns `some value` at a key exactly when the key and value form an entry. -/
private theorem buildEntries_spec (es : Entries) (hd : Distinct es) :
    CanonicalRoot (buildEntries es) ∧ Realizes (buildEntries es) es := by
  have all (n : Nat) : ∀ es : Entries, mass es = n → Distinct es →
      CanonicalRoot (buildEntries es) ∧ Realizes (buildEntries es) es := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro entries hn distinct
      cases entries with
      | nil =>
        rw [buildEntries]
        exact ⟨True.intro, by simp [Realizes, lookupRoot_none]⟩
      | cons e rest =>
        let children (i : Fin 16) : Option FullTree := buildEntries (childEntries i (e :: rest))
        have child_proof (i : Fin 16) : CanonicalRoot (children i) ∧
            Realizes (children i) (childEntries i (e :: rest)) := by
          change CanonicalRoot (buildEntries (childEntries i (e :: rest))) ∧
            Realizes (buildEntries (childEntries i (e :: rest))) (childEntries i (e :: rest))
          apply ih (mass (childEntries i (e :: rest)))
          · rw [← hn]
            exact mass_child_lt i e rest
          · exact rfl
          · exact distinct_child i (e :: rest) distinct
        have children_canonical (i : Fin 16) (tree : FullTree) (found : children i = some tree) :
            Canonical tree := by
          have h := (child_proof i).1
          rw [found] at h
          exact h
        rw [buildEntries_cons]
        change CanonicalRoot (makeBranch children (terminal (e :: rest))) ∧
          Realizes (makeBranch children (terminal (e :: rest))) (e :: rest)
        have spec := makeBranch_spec children (terminal (e :: rest)) children_canonical
        refine ⟨spec.1, ?_⟩
        intro key value
        rw [spec.2]
        cases key with
        | nil => rw [lookup_branch_nil]; exact terminal_some _ distinct value
        | cons i tail =>
          rw [lookup_branch_cons]
          exact ((child_proof i).2 tail value).trans (mem_child i _ tail value)
  exact all (mass es) es rfl hd

/-! ### Actual finite-map and complete-byte observation bridge -/

private def mapEntries (obj : Std.ExtTreeMap Nibbles ByteArray) (values : NonemptyValues obj) :
    Entries := obj.toList.attach.map fun e ↦
      (e.val.1.toList, ⟨e.val.2, values e.val.1 e.val.2
        (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp e.property)⟩)
private theorem mapEntries_keys (obj : Std.ExtTreeMap Nibbles ByteArray)
    (values : NonemptyValues obj) :
    (mapEntries obj values).map Prod.fst = obj.toList.map (fun e ↦ e.1.toList) := by
  unfold mapEntries
  rw [List.map_map]
  change obj.toList.attach.map (fun e ↦ e.val.1.toList) = _
  exact List.attach_map_val (l := obj.toList) (f := fun e : Nibbles × ByteArray ↦ e.1.toList)
private theorem mapEntries_distinct (obj : Std.ExtTreeMap Nibbles ByteArray)
    (values : NonemptyValues obj) : Distinct (mapEntries obj values) := by
  rw [Distinct, mapEntries_keys]
  apply List.pairwise_map.mpr
  exact (Std.ExtTreeMap.distinct_keys_toList (t := obj)).imp fun {a b} hab he ↦
    hab ((Nibbles.compare_eq_eq_iff a.1 b.1).mpr (Nibbles.ext he))
private theorem mem_mapEntries (obj : Std.ExtTreeMap Nibbles ByteArray)
    (values : NonemptyValues obj) (key : Nibbles) (value : PresentValue) :
    (key.toList, value) ∈ mapEntries obj values ↔ obj[key]? = some value.val := by
  constructor
  · intro hm
    obtain ⟨e, _, he⟩ := List.mem_map.mp hm
    have hk := Nibbles.ext (congrArg Prod.fst he)
    have hv := congrArg (fun pair : Entry ↦ pair.2.val) he
    have hl := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp e.property
    change e.val.2 = value.val at hv
    rw [hk, hv] at hl
    exact hl
  · intro hl
    let e : {e // e ∈ obj.toList} :=
      ⟨(key, value.val), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hl⟩
    apply List.mem_map.mpr
    refine ⟨e, List.mem_attach _ _, ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext; rfl
private theorem observe_projection (root : Option FullTree) (key : Nibbles) :
    observe root key = (lookupRoot root key.toList).map Subtype.val := by
  cases root with
  | none => rw [observe_none, lookupRoot_none]; rfl
  | some tree => rw [observe_some, lookupRoot_some]

/-- Construct the resolved reference root from the finite map and its erased value premise. -/
private def buildRoot (obj : Std.ExtTreeMap Nibbles ByteArray) (values : NonemptyValues obj) :
    Option FullTree :=
  buildEntries (mapEntries obj values)

/-- The root that `buildRoot` constructs is canonical. -/
private theorem buildRoot_canonical (obj : Std.ExtTreeMap Nibbles ByteArray)
    (values : NonemptyValues obj) : CanonicalRoot (buildRoot obj values) :=
  (buildEntries_spec _ (mapEntries_distinct obj values)).1

/-- The root that `buildRoot` constructs has the same optional byte observation as the map
at every finite key. -/
private theorem buildRoot_observe (obj : Std.ExtTreeMap Nibbles ByteArray)
    (values : NonemptyValues obj) (key : Nibbles) :
    observe (buildRoot obj values) key = obj[key]? := by
  have hr := (buildEntries_spec _ (mapEntries_distinct obj values)).2
  change Realizes (buildRoot obj values) (mapEntries obj values) at hr
  rw [observe_projection]
  cases hl : lookupRoot (buildRoot obj values) key.toList with
  | none =>
    cases hm : obj[key]? with
    | none => rfl
    | some bytes =>
      let v : PresentValue := ⟨bytes, values key bytes hm⟩
      have he := (hr key.toList v).mpr ((mem_mapEntries obj values key v).mpr hm)
      rw [hl] at he
      cases he
  | some v =>
    have hm := (mem_mapEntries obj values key v).mp ((hr key.toList v).mp hl)
    rw [hm]; rfl

/-- Every actual finite map satisfying `NonemptyValues`, including the empty map,
has a canonical optional root with exact full byte observations at every finite key. -/
theorem nonemptyValues_realized (obj : Std.ExtTreeMap Nibbles ByteArray)
    (values : NonemptyValues obj) :
    ∃ root : Option FullTree, CanonicalRoot root ∧
      ∀ key : Nibbles, observe root key = obj[key]? :=
  ⟨buildRoot obj values, buildRoot_canonical obj values, buildRoot_observe obj values⟩

section ConstructionControls

/-- A present test value with the bytes `head :: tail`.
The bytes are nonempty because the list has a head. -/
private def testValue (head : UInt8) (tail : List UInt8) : PresentValue :=
  ⟨⟨(head :: tail).toArray⟩, by
    intro equal
    have lengthEq := congrArg ByteArray.size equal
    simp [ByteArray.size] at lengthEq⟩

/-- Observe a root at an unpacked digit key, with the observed bytes as a list. -/
private def observeBytes (root : Option FullTree) (key : List (Fin 16)) : Option (List UInt8) :=
  (observe root (Nibbles.ofList key)).map (fun bytes ↦ bytes.data.toList)

/-- The test value with the bytes `[0, 0, 255, 0]`. -/
private def firstValue := testValue 0 [0, 255, 0]
/-- The test value with the bytes `[255, 0, 2, 0]`. -/
private def secondValue := testValue 255 [0, 2, 0]
/-- A test path of 137 copies of the digit 15. -/
private def longFront : List (Fin 16) := List.replicate 137 15

/-- Insert a test key and its present value into a finite byte map. -/
private def insertChecked (entries : Std.ExtTreeMap Nibbles ByteArray)
    (kv : Nibbles × PresentValue) : Std.ExtTreeMap Nibbles ByteArray :=
  entries.insert kv.1 kv.2.val

/-- `insertChecked` preserves `NonemptyValues`. -/
private theorem insertChecked_values (entries : Std.ExtTreeMap Nibbles ByteArray)
    (kv : Nibbles × PresentValue) (safe : NonemptyValues entries) :
    NonemptyValues (insertChecked entries kv) := by
  intro key bytes hit
  rw [insertChecked, Std.ExtTreeMap.getElem?_insert] at hit
  split at hit
  · cases hit
    exact kv.2.property
  · exact safe key bytes hit

/-- Build a finite byte map from test entries by insertion from left to right.
A later binding of a key replaces an earlier one. -/
private def fromEntries (es : List (Nibbles × PresentValue)) : Std.ExtTreeMap Nibbles ByteArray :=
  es.foldl insertChecked ∅

/-- Every map that `fromEntries` builds satisfies `NonemptyValues`. -/
private theorem fromEntries_values (es : List (Nibbles × PresentValue)) :
    NonemptyValues (fromEntries es) := by
  apply List.foldlRecOn (motive := NonemptyValues)
  · intro key value h
    rw [Std.ExtTreeMap.getElem?_empty] at h
    contradiction
  · intro accum safe pair _
    exact insertChecked_values accum pair safe

/-- Run `buildRoot` on the map that `fromEntries` builds from test entries. -/
private def buildFromEntries (es : List (Nibbles × PresentValue)) : Option FullTree :=
  buildRoot (fromEntries es) (fromEntries_values es)

/-- Pair an unpacked digit key with a test value. -/
private def entry (key : List (Fin 16)) (value : PresentValue) : Nibbles × PresentValue :=
  (Nibbles.ofList key, value)

/-- Test entries that store `firstValue` at `longFront`.
For each of the sixteen digits `d`, they also store `secondValue` at `longFront ++ [d, 7]`. -/
private def atAllSlots : List (Nibbles × PresentValue) :=
  entry longFront firstValue ::
    List.ofFn (fun digit : Fin 16 ↦ entry (longFront ++ [digit, 7]) secondValue)

/-- Test entries with values at `[]`, `[0]`, `[0, 9]` and `[0, 9, 15]` on one path.
Two further keys diverge after `[15, 9]`. -/
private def atNestedBranches : List (Nibbles × PresentValue) :=
  [entry [] firstValue, entry [0] firstValue, entry [0, 9] secondValue,
    entry [0, 9, 15] firstValue, entry [15, 9, 15] firstValue, entry [15, 9, 0] secondValue]

#guard observeBytes (buildFromEntries []) [] == none
#guard observeBytes (buildFromEntries [entry [0, 1, 0] firstValue]) [0, 1, 0] ==
  some [0, 0, 255, 0]
#guard observeBytes (buildFromEntries [entry [0, 1, 0] firstValue]) [0, 1] == none
#guard observeBytes (buildFromEntries [entry [] firstValue, entry [] secondValue]) [] ==
  some [255, 0, 2, 0]
#guard observeBytes (buildFromEntries atAllSlots) longFront == some [0, 0, 255, 0]
#guard let root := buildFromEntries atAllSlots
  (List.ofFn (fun digit : Fin 16 ↦ digit)).all (fun digit ↦
    observeBytes root (longFront ++ [digit, 7]) == some [255, 0, 2, 0])
#guard let root := buildFromEntries atAllSlots
  (List.ofFn (fun digit : Fin 16 ↦ digit)).all (fun digit ↦
    observeBytes root (longFront ++ [digit]) == none)
#guard observeBytes (buildFromEntries atAllSlots) (0 :: longFront.tail) == none
#guard observeBytes (buildFromEntries atNestedBranches) [] == some [0, 0, 255, 0]
#guard observeBytes (buildFromEntries atNestedBranches) [0] == some [0, 0, 255, 0]
#guard observeBytes (buildFromEntries atNestedBranches) [0, 9] == some [255, 0, 2, 0]
#guard observeBytes (buildFromEntries atNestedBranches) [0, 9, 15] == some [0, 0, 255, 0]
#guard observeBytes (buildFromEntries atNestedBranches) [15, 9] == none
#guard observeBytes (buildFromEntries atNestedBranches) [15, 9, 0] == some [255, 0, 2, 0]
#guard observeBytes (buildFromEntries atNestedBranches) [15, 9, 15] == some [0, 0, 255, 0]
#guard observeBytes (buildFromEntries atNestedBranches) [15, 9, 15, 0] == none

/-- Check that a root is one extension along `longFront` to a branch with all sixteen
children and a terminal. -/
private def extensionShape (root : Option FullTree) : Bool :=
  match root with
  | some (.extension segment (.branch children t)) =>
    segment.toList == longFront && fullCount children == 16 && t.isSome
  | _ => false

#guard extensionShape (buildFromEntries atAllSlots)

end ConstructionControls

end ToVCVio.Trie
