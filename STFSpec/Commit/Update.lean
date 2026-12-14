/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Commit.Leaf
import STFSpec.Commit.ChildRef
import STFSpec.Commit.TrieError
import STFSpec.Commit.Lookup

/-!
# Total bare partial-trie insertion

Library `EthCommit`. Pinned EELS `incremental_mpt.py:466–670`.
Insertion preserves the reached source constructors and completes fresh nodes in
old-side/new-side/child/parent order. Untouched occurrences retain their fields and caches.
The private copying reference has the same literal CPS monad action on all inputs.
Source mutable invalidation and later materialization have separate local premises.
Private concrete `Id` laws prove lookup preservation for a nonempty present-key overwrite
and for a distinct present key of the same width across a successful update or ordered fold.
Spec guidance: `STFSpec/informal/modules/EthCommit.md` C23/Q60/§§7.0.10/7.2.
-/

namespace STFSpec.Commit
open STFSpec.Base STFSpec.Codec STFSpec.Hash
variable {m : Type → Type} [Monad m] [KeccakQuery m]

private theorem compact_model (p : Nibbles) (leaf : Bool) :
    nibbleListToCompact p leaf = (nibbleListToCompactModel p.toList leaf).toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa only [List.toList_data_toByteArray] using nibbleListToCompact_eq_model p leaf

private theorem wire_model (item : RlpItem) :
    Rlp.encode item = (Rlp.encodeModel item).toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa only [List.toList_data_toByteArray] using Rlp.toList_encode item

private def branchItem (xs : Array Ref) (v : ByteArray) : RlpItem :=
  .list (List.ofFn (fun i : Fin xs.size => childRef xs[i]) ++ [.bytes v])
private def branchItemReference (xs : List Ref) (v : ByteArray) : RlpItem :=
  .list (xs.map childRef ++ [.bytes v])

private theorem branchItem_eq (xs : Array Ref) (v : ByteArray) :
    branchItem xs v = branchItemReference xs.toList v := by
  have indexed : List.ofFn (fun i : Fin xs.size => childRef xs[i]) =
      xs.toList.map childRef := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [branchItem, branchItemReference, indexed]

private def freshExt (p : Nibbles) (child : Node) : m Node :=
  let raw := Rlp.encode (.list [.bytes (nibbleListToCompact p false), childRef (some child)])
  if raw.size < 32 then pure (.ext p child ⟨raw, none⟩)
  else KeccakQuery.keccak raw >>= fun answer => pure (.ext p child ⟨raw, some answer⟩)

private def freshBranch (xs : Array Ref) (v : ByteArray) : m Node :=
  let raw := Rlp.encode (branchItem xs v)
  if raw.size < 32 then pure (.branch xs v ⟨raw, none⟩)
  else KeccakQuery.keccak raw >>= fun answer => pure (.branch xs v ⟨raw, some answer⟩)

private def freshLeafReference (p : List (Fin 16)) (v : ByteArray) : m Node :=
  let raw := (Rlp.encodeModel (.list
    [.bytes (nibbleListToCompactModel p true).toByteArray, .bytes v])).toByteArray
  if raw.size < 32 then pure (.leaf (Nibbles.ofList p) v ⟨raw, none⟩)
  else KeccakQuery.keccak raw >>= fun answer =>
    pure (.leaf (Nibbles.ofList p) v ⟨raw, some answer⟩)

private def freshExtReference (p : List (Fin 16)) (child : Node) : m Node :=
  let raw := (Rlp.encodeModel (.list
    [.bytes (nibbleListToCompactModel p false).toByteArray, childRef (some child)])).toByteArray
  if raw.size < 32 then pure (.ext (Nibbles.ofList p) child ⟨raw, none⟩)
  else KeccakQuery.keccak raw >>= fun answer =>
    pure (.ext (Nibbles.ofList p) child ⟨raw, some answer⟩)

private def freshBranchReference (xs : List Ref) (v : ByteArray) : m Node :=
  let raw := (Rlp.encodeModel (branchItemReference xs v)).toByteArray
  if raw.size < 32 then pure (.branch xs.toArray v ⟨raw, none⟩)
  else KeccakQuery.keccak raw >>= fun answer => pure (.branch xs.toArray v ⟨raw, some answer⟩)

private theorem freshLeaf_eq_reference (p : Nibbles) (v : ByteArray) :
    mkLeaf (m := m) p v = freshLeafReference p.toList v := by
  have raw : Rlp.encode (assembleInternalNode (some (.leaf p (.bytes v)))) =
      (Rlp.encodeModel (.list [.bytes (nibbleListToCompactModel p.toList true).toByteArray,
        .bytes v])).toByteArray := by
    rw [assembleInternalNode_leaf, compact_model, wire_model]
  by_cases h : (Rlp.encode (assembleInternalNode (some (.leaf p (.bytes v))))).size < 32
  · rw [mkLeaf_inline p v h, freshLeafReference, ← raw]
    simp only [h, ↓reduceIte, Nibbles.ofList_toList]
  · rw [mkLeaf_hash p v (by omega), freshLeafReference, ← raw]
    simp only [h, ↓reduceIte, Nibbles.ofList_toList]

private theorem freshExt_eq_reference (p : Nibbles) (c : Node) :
    freshExt (m := m) p c = freshExtReference p.toList c := by
  simp only [freshExt, freshExtReference, compact_model, wire_model, Nibbles.ofList_toList]

private theorem freshBranch_eq_reference (xs : Array Ref) (v : ByteArray) :
    freshBranch (m := m) xs v = freshBranchReference xs.toList v := by
  simp only [freshBranch, freshBranchReference, wire_model, branchItem_eq,
    Array.toArray_toList]

private theorem selected_set_model (xs : Array Ref) (i : Nat) (v : Ref)
    (hi : i < xs.size) :
    (xs.set i v hi).toList = xs.toList.set i v := by simp

private def digitAt (p : Nibbles) (i : Nat) : Fin 16 :=
  if hi : i < p.size then p.get ⟨i, hi⟩ else 0

private def prefixWindowScan (p key : Nibbles) (pos : Nat) : Nat → Nat → Nat
  | 0, i => i
  | remaining + 1, i =>
    if digitAt p i = digitAt key (pos + i) then
      prefixWindowScan p key pos remaining (i + 1)
    else i

private def prefixWindow (p key : Nibbles) (pos : Nat) : Nat :=
  prefixWindowScan p key pos (min p.size (key.size - pos)) 0

private theorem prefixWindowScan_model (p key : Nibbles) (pos remaining i : Nat)
    (h : remaining + i = min p.size (key.size - pos)) :
    prefixWindowScan p key pos remaining i =
      i + commonPrefixLengthModel (p.toList.drop i) (key.toList.drop (pos + i)) := by
  induction remaining generalizing i with
  | zero =>
    have he : p.toList.drop i = [] ∨ key.toList.drop (pos + i) = [] := by
      by_cases hp : p.size ≤ key.size - pos
      · left
        rw [List.drop_of_length_le (by rw [Nibbles.length_toList]; omega)]
      · right
        rw [List.drop_of_length_le (by rw [Nibbles.length_toList]; omega)]
    rcases he with he | he
    · simp [prefixWindowScan, he, commonPrefixLengthModel]
    · cases hx : p.toList.drop i <;> simp [prefixWindowScan, he, commonPrefixLengthModel]
  | succ remaining ih =>
    have hp : i < p.size := by omega
    have hk : pos + i < key.size := by omega
    have ep : p.toList.drop i = p.get ⟨i, hp⟩ :: p.toList.drop (i + 1) := by
      rw [← List.getElem_cons_drop (by rw [Nibbles.length_toList]; exact hp),
        Nibbles.getElem_toList _ _ hp]
    have ek : key.toList.drop (pos + i) =
        key.get ⟨pos + i, hk⟩ :: key.toList.drop (pos + (i + 1)) := by
      rw [← List.getElem_cons_drop (by rw [Nibbles.length_toList]; exact hk),
        Nibbles.getElem_toList _ _ hk]
      simp only [Nat.add_assoc]
    rw [prefixWindowScan, ep, ek, commonPrefixLengthModel]
    simp only [digitAt, dite_eq_left hp, dite_eq_left hk]
    split
    · rw [ih (i + 1) (by omega)]
      omega
    · omega

private theorem prefixWindow_model (p key : Nibbles) (pos : Nat) :
    prefixWindow p key pos = commonPrefixLengthModel p.toList (key.toList.drop pos) := by
  rw [prefixWindow, prefixWindowScan_model _ _ _ _ _ (by omega)]
  simp

-- The source collision assertion cannot be reached by a maximal-prefix split.
private theorem split_digits_distinct (p key : Nibbles) (pos : Nat)
    (hp : prefixWindow p key pos < p.size)
    (hk : prefixWindow p key pos < key.size - pos) :
    p.get ⟨prefixWindow p key pos, hp⟩ ≠
      key.get ⟨pos + prefixWindow p key pos, by omega⟩ := by
  have window : prefixWindow p key pos = commonPrefixLength p (key.drop pos) := by
    rw [prefixWindow_model, commonPrefixLength_eq_model, Nibbles.toList_drop]
  have h := commonPrefixLength_maximal p (key.drop pos)
    (by rwa [← window]) (by rwa [← window, Nibbles.size_drop])
  simpa only [← window, Nibbles.get_drop] using h

private theorem ext_split_nonempty (p key : Nibbles) (pos : Nat)
    (h : prefixWindow p key pos ≠ p.size) : (p.drop (prefixWindow p key pos)).size > 0 := by
  have bound : prefixWindow p key pos ≤ p.size := by
    rw [prefixWindow_model, ← Nibbles.toList_drop, ← commonPrefixLength_eq_model]
    exact commonPrefixLength_le_left _ _
  rw [Nibbles.size_drop]
  omega

private theorem ext_smaller (p : Nibbles) (c : Node) (e : Enc) :
    sizeOf (some c : Ref) < sizeOf (some (.ext p c e) : Ref) := by
  simp only [Option.some.sizeOf_spec, Node.ext.sizeOf_spec]
  omega

private theorem branch_smaller (xs : Array Ref) (v : ByteArray) (e : Enc)
    (i : Nat) (hi : i < xs.size) :
    sizeOf (xs[i]'hi) < sizeOf (some (.branch xs v e) : Ref) := by
  have h := Array.sizeOf_getElem xs i hi
  simp only [Option.some.sizeOf_spec, Node.branch.sizeOf_spec]
  omega

private def reference (root : Ref) (key : List (Fin 16)) (v : ByteArray)
    (k : Node → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match root with
  | none => freshLeafReference key v >>= k
  | some (.hashed h) => pure (.error (.unresolved h))
  | some (.leaf p old _) =>
    if p.toList = key then freshLeafReference p.toList v >>= k
    else
      let l := commonPrefixLengthModel p.toList key
      let finish := fun xs terminal => freshBranchReference xs terminal >>= fun b =>
        if 0 < l then freshExtReference (p.toList.take l) b >>= k else k b
      let newSide := fun xs terminal =>
        match key.drop l with
        | [] => finish xs v
        | i :: tail => freshLeafReference tail v >>= fun n =>
          finish (xs.set i.val (some n)) terminal
      match p.toList.drop l with
      | [] => newSide (List.replicate 16 none) old
      | i :: tail => freshLeafReference tail old >>= fun n =>
        newSide ((List.replicate 16 none).set i.val (some n)) ByteArray.empty
  | some (.ext p child _enc) =>
    let l := commonPrefixLengthModel p.toList key
    if l = p.size then reference (some child) (key.drop l) v
      (fun child' => freshExtReference p.toList child' >>= k)
    else
      let finish := fun xs terminal => freshBranchReference xs terminal >>= fun b =>
        if 0 < l then freshExtReference (p.toList.take l) b >>= k else k b
      let newSide := fun xs =>
        match key.drop l with
        | [] => finish xs v
        | i :: tail => freshLeafReference tail v >>= fun n =>
          finish (xs.set i.val (some n)) ByteArray.empty
      match p.toList.drop l with
      | [] => newSide (List.replicate 16 none)
      | i :: [] => newSide ((List.replicate 16 none).set i.val (some child))
      | i :: j :: tail => freshExtReference (j :: tail) child >>= fun n =>
        newSide ((List.replicate 16 none).set i.val (some n))
  | some (.branch xs old _enc) =>
    match key with
    | [] => freshBranchReference xs.toList v >>= k
    | i :: tail =>
      if hi : i.val < xs.size then reference (xs[i.val]'hi) tail v
        (fun child' => freshBranchReference (xs.toList.set i.val (some child')) old >>= k)
      else pure (.error (.malformed (.branchIndex i.val xs.size)))
termination_by sizeOf root
decreasing_by
  · exact ext_smaller _ _ _
  · exact branch_smaller _ _ _ _ _

private def cursor (root : Ref) (key : Nibbles) (pos : Nat) (v : ByteArray)
    (k : Node → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match root with
  | none => mkLeaf (key.drop pos) v >>= k
  | some (.hashed h) => pure (.error (.unresolved h))
  | some (.leaf p old _) =>
    let l := prefixWindow p key pos
    if l = p.size ∧ p.size = key.size - pos then mkLeaf p v >>= k
    else
      let finish := fun xs terminal => freshBranch xs terminal >>= fun b =>
        if 0 < l then freshExt (p.take l) b >>= k else k b
      let newSide := fun (xs : Array Ref) terminal =>
        match (key.drop (pos + l)).toList with
        | [] => finish xs v
        | i :: tail => mkLeaf (Nibbles.ofList tail) v >>= fun n =>
          finish (xs.setIfInBounds i.val (some n)) terminal
      match (p.drop l).toList with
      | [] => newSide (Array.replicate 16 none) old
      | i :: tail => mkLeaf (Nibbles.ofList tail) old >>= fun n =>
        newSide ((Array.replicate 16 none).setIfInBounds i.val (some n)) ByteArray.empty
  | some (.ext p child _enc) =>
    let l := prefixWindow p key pos
    if l = p.size then cursor (some child) key (pos + l) v
      (fun child' => freshExt p child' >>= k)
    else
      let finish := fun xs terminal => freshBranch xs terminal >>= fun b =>
        if 0 < l then freshExt (p.take l) b >>= k else k b
      let newSide := fun (xs : Array Ref) =>
        match (key.drop (pos + l)).toList with
        | [] => finish xs v
        | i :: tail => mkLeaf (Nibbles.ofList tail) v >>= fun n =>
          finish (xs.setIfInBounds i.val (some n)) ByteArray.empty
      match (p.drop l).toList with
      | [] => newSide (Array.replicate 16 none)
      | i :: [] => newSide ((Array.replicate 16 none).setIfInBounds i.val (some child))
      | i :: j :: tail => freshExt (Nibbles.ofList (j :: tail)) child >>= fun n =>
        newSide ((Array.replicate 16 none).setIfInBounds i.val (some n))
  | some (.branch xs old _enc) =>
    if hk : pos < key.size then
      let i := (key.get ⟨pos, hk⟩).val
      if hi : i < xs.size then cursor (xs[i]'hi) key (pos + 1) v
        (fun child' => freshBranch (xs.set i (some child') hi) old >>= k)
      else pure (.error (.malformed (.branchIndex i xs.size)))
    else freshBranch xs v >>= k
termination_by sizeOf root
decreasing_by
  · exact ext_smaller _ _ _
  · exact branch_smaller _ _ _ _ _

private theorem leaf_match (p key : Nibbles) (pos : Nat) :
    (prefixWindow p key pos = p.size ∧ p.size = key.size - pos) ↔
      p.toList = key.toList.drop pos := by
  have window : prefixWindow p key pos = commonPrefixLength p (key.drop pos) := by
    rw [prefixWindow_model, commonPrefixLength_eq_model, Nibbles.toList_drop]
  rw [window, ← Nibbles.toList_drop, Nibbles.toList_inj]
  constructor
  · rintro ⟨hp, hs⟩
    apply Nibbles.ext
    have h := commonPrefixLength_equal_prefixes p (key.drop pos)
    rw [hp, ← Nibbles.length_toList p, List.take_length] at h
    rw [← Nibbles.size_drop key pos] at hs
    have lengths : p.toList.length = (key.drop pos).toList.length := by
      simpa only [Nibbles.length_toList] using hs
    rw [lengths, List.take_length] at h
    exact h
  · intro he
    subst p
    exact ⟨commonPrefixLength_self _, Nibbles.size_drop _ _⟩

private theorem cursor_eq_reference (root : Ref) (key : Nibbles) (pos : Nat)
    (v : ByteArray) (k : Node → m (Except TrieError Ref)) :
    cursor root key pos v k = reference root (key.toList.drop pos) v k := by
  cases root with
  | none =>
    rw [cursor, reference, freshLeaf_eq_reference, Nibbles.toList_drop]
  | some node =>
    cases node with
    | hashed h => rw [cursor, reference]
    | leaf p old e =>
      rw [cursor, reference]
      dsimp only
      simp only [leaf_match]
      simp only [prefixWindow_model, freshLeaf_eq_reference,
        freshExt_eq_reference, freshBranch_eq_reference, Nibbles.toList_take,
        Nibbles.toList_drop, Nibbles.toList_ofList, Array.toList_replicate,
        Array.toList_setIfInBounds, List.drop_drop]
    | ext p c e =>
      rw [cursor, reference]
      simp only [prefixWindow_model]
      split
      · rw [cursor_eq_reference]
        simp only [freshExt_eq_reference, List.drop_drop]
      · simp only [freshLeaf_eq_reference, freshExt_eq_reference,
          freshBranch_eq_reference, Nibbles.toList_take, Nibbles.toList_drop,
          Nibbles.toList_ofList, Array.toList_replicate, Array.toList_setIfInBounds,
          List.drop_drop]
    | branch xs old e =>
      rw [cursor, reference.eq_def]
      by_cases hp : pos < key.size
      · have hk : key.toList.drop pos =
            key.get ⟨pos, hp⟩ :: key.toList.drop (pos + 1) := by
          rw [← List.getElem_cons_drop (by rw [Nibbles.length_toList]; exact hp),
            Nibbles.getElem_toList _ _ hp]
        simp only [hp, ↓reduceDIte, hk]
        split
        · rw [cursor_eq_reference]
          simp only [freshBranch_eq_reference, selected_set_model]
        · rfl
      · have hk : key.toList.drop pos = [] := by
          rw [List.drop_of_length_le (by rw [Nibbles.length_toList]; omega)]
        simp only [hp, ↓reduceDIte, hk, freshBranch_eq_reference]
termination_by sizeOf root
decreasing_by
  · exact ext_smaller _ _ _
  · exact branch_smaller _ _ _ _ _

/-- Insert every finite value, including empty bytes, into a bare partial tree.
Pinned EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:234–240,466–670`.
Only reached stubs and missing selected branch slots produce structural errors;
strict fresh completion forwards the actual query action and answer unchanged. -/
def update (t : Ref) (key : Nibbles) (value : ByteArray) : m (Except TrieError Ref) :=
  cursor t key 0 value (fun n => pure (.ok (some n)))

/-- Root selected-slot failure precedes every completion and query, with the
exact actual nibble and supplied arity, under plain `Monad` (Q60). -/
theorem update_branch_oob (children : Array Ref) (value : ByteArray)
    (enc : Enc) (key : Nibbles) (newValue : ByteArray)
    (hkey : 0 < key.size)
    (hindex : children.size ≤ (key.get ⟨0, hkey⟩).val) :
    update (m := m) (some (.branch children value enc)) key newValue =
      pure (.error (.malformed
        (.branchIndex (key.get ⟨0, hkey⟩).val children.size))) := by
  rw [update, cursor]
  simp only [hkey, ↓reduceDIte]
  rw [dite_eq_right (show ¬ (key.get ⟨0, hkey⟩).val < children.size by omega)]

-- Colocated direct helper controls expose preserving completion and literal binds.
private structure Count (α : Type) where
  value : α
  ticks : Nat
private instance : Monad Count where
  pure a := ⟨a,1⟩
  bind a k := let b := k a.value; ⟨b.value,2*a.ticks+b.ticks+1⟩
private def countAnswer : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat 77)
private abbrev countQuery : KeccakQuery Count := ⟨fun _ => ⟨countAnswer,5⟩⟩

private def countChild : Node :=
  .leaf (Nibbles.ofList [0,15]) ([0,255] : List UInt8).toByteArray
    ⟨([255,0] : List UInt8).toByteArray,some countAnswer⟩
#guard let child := countChild
  let action := @freshExt Count inferInstance countQuery (Nibbles.ofList []) child
  let model := @freshExtReference Count inferInstance countQuery [] child
  action.ticks == 12 && action.ticks == model.ticks &&
    match action.value with
    | .ext p (.leaf q v e) own =>
      p.size == 0 && q.toList == [0,15] && v.data.toList == [0,255] &&
        e.rlp.data.toList == [255,0] && e.hash? == some countAnswer &&
        own.rlp.size ≥ 32 && own.hash? == some countAnswer
    | _ => false
#guard let slots : Array Ref := #[none,some (.hashed countAnswer),none]
  let action := @freshBranch Count inferInstance countQuery slots ByteArray.empty
  let model := @freshBranchReference Count inferInstance countQuery slots.toList ByteArray.empty
  action.ticks == 12 && action.ticks == model.ticks &&
    match action.value with
    | .branch xs v own =>
      xs.size == 3 && v.size == 0 && own.hash? == some countAnswer &&
        match xs[0]?,xs[1]?,xs[2]? with
        | some none,some (some (Node.hashed h)),some none => h == countAnswer
        | _,_,_ => false
    | _ => false
#guard let key := Nibbles.ofList [0,15,0,2]
  let value := (List.replicate 40 (255 : UInt8)).toByteArray
  let root : Ref := some (.ext (Nibbles.ofList [0,15])
    (.leaf (Nibbles.ofList [0,1]) value ⟨ByteArray.empty,none⟩) ⟨ByteArray.empty,none⟩)
  let k := fun n => (pure (.ok (some n)) : Count (Except TrieError Ref))
  (@cursor Count inferInstance countQuery root key 0 value k).ticks ==
    (@reference Count inferInstance countQuery root key.toList value k).ticks

/-- Fresh leaf completion in `Id` returns a leaf with the given path and value and some
encoding. -/
private theorem mkLeaf_id (path : Nibbles) (value : ByteArray) :
    ∃ enc, Id.run (mkLeaf (m := Id) path value) = .leaf path value enc := by
  let wire := Rlp.encode (assembleInternalNode (some (.leaf path (.bytes value))))
  by_cases short : wire.size < 32
  · rw [mkLeaf, ite_eq_left short]
    exact ⟨_, rfl⟩
  · rw [mkLeaf, ite_eq_right short]
    exact ⟨_, rfl⟩

/-- Fresh extension completion in `Id` returns an extension with the given path and child and
some encoding. -/
private theorem freshExt_id (path : Nibbles) (child : Node) :
    ∃ enc, Id.run (freshExt (m := Id) path child) = .ext path child enc := by
  let wire := Rlp.encode (.list [.bytes (nibbleListToCompact path false), childRef (some child)])
  by_cases short : wire.size < 32
  · rw [freshExt, ite_eq_left short]
    exact ⟨_, rfl⟩
  · rw [freshExt, ite_eq_right short]
    exact ⟨_, rfl⟩

/-- Fresh branch completion in `Id` returns a branch with the given slots and terminal value
and some encoding. -/
private theorem freshBranch_id (slots : Array Ref) (value : ByteArray) :
    ∃ enc, Id.run (freshBranch (m := Id) slots value) = .branch slots value enc := by
  let wire := Rlp.encode (branchItem slots value)
  by_cases short : wire.size < 32
  · rw [freshBranch, ite_eq_left short]
    exact ⟨_, rfl⟩
  · rw [freshBranch, ite_eq_right short]
    exact ⟨_, rfl⟩

/-- When `path` is a prefix of the key suffix from `pos`, the prefix window spans all of
`path`. -/
private theorem matched_prefix_window (path key : Nibbles) (pos : Nat)
    (same : path = (key.drop pos).take path.size) : prefixWindow path key pos = path.size := by
  have size := congrArg Nibbles.size same
  rw [Nibbles.size_take] at size
  have bounded : path.size ≤ (key.drop pos).size := by omega
  have prefixes : path.take path.size = (key.drop pos).take path.size := by
    rwa [Nibbles.take_size]
  have lower := (Nibbles.take_eq_iff_le_commonPrefixLength path (key.drop pos) path.size
    (Nat.le_refl _) bounded).mp prefixes
  have upper := commonPrefixLength_le_left path (key.drop pos)
  rw [prefixWindow_model, ← Nibbles.toList_drop, ← commonPrefixLength_eq_model]
  exact Nat.le_antisymm upper lower

/-- Two distinct keys that both start with `path` still differ after `path` is dropped. -/
private theorem suffix_ne_of_matching_prefix (path selected other : Nibbles)
    (left : path = selected.take path.size) (right : path = other.take path.size)
    (different : other ≠ selected) : other.drop path.size ≠ selected.drop path.size := by
  intro tails
  apply different
  apply Nibbles.ext
  have equalHead := congrArg Nibbles.toList (right.symm.trans left)
  have equalTail := congrArg Nibbles.toList tails
  rw [Nibbles.toList_take, Nibbles.toList_take] at equalHead
  rw [Nibbles.toList_drop, Nibbles.toList_drop] at equalTail
  calc
    other.toList = other.toList.take path.size ++ other.toList.drop path.size :=
      (List.take_append_drop _ _).symm
    _ = selected.toList.take path.size ++ selected.toList.drop path.size := by
      rw [equalHead, equalTail]
    _ = selected.toList := List.take_append_drop _ _

/-- Two distinct nonempty keys with the same first nibble still differ after that nibble is
dropped. -/
private theorem suffix_ne_of_matching_first (selected other : Nibbles)
    (selectedMore : 0 < selected.size) (otherMore : 0 < other.size)
    (same : other.get ⟨0, otherMore⟩ = selected.get ⟨0, selectedMore⟩)
    (different : other ≠ selected) : other.drop 1 ≠ selected.drop 1 := by
  intro tails
  apply different
  apply Nibbles.ext
  have pieces (key : Nibbles) (more : 0 < key.size) :
      key.toList = key.get ⟨0, more⟩ :: (key.drop 1).toList := by
    rw [Nibbles.toList_drop, ← Nibbles.getElem_toList key 0 more]
    exact (List.getElem_cons_drop (as := key.toList) (i := 0)
      (by rw [Nibbles.length_toList]; exact more)).symm
  rw [pieces other otherMore, pieces selected selectedMore, same, tails]

/-- Two empty nibble sequences are equal. -/
private theorem equal_empty_nibbles (left right : Nibbles) (hl : left.size = 0)
    (hr : right.size = 0) :
    left = right := by
  apply Nibbles.ext
  have leftEmpty : left.toList = [] :=
    List.eq_nil_iff_length_eq_zero.mpr (by rw [Nibbles.length_toList, hl])
  have rightEmpty : right.toList = [] :=
    List.eq_nil_iff_length_eq_zero.mpr (by rw [Nibbles.length_toList, hr])
  exact leftEmpty.trans rightEmpty.symm

set_option maxHeartbeats 2400000 in
/-- If the key suffix from `pos` is present under `root` and the new value is nonempty, the
cursor passes one node to every continuation. That node maps the suffix to the new value and
keeps every other lookup result, including errors. -/
private theorem existing_cursor_replaces (root : Ref) (key : Nibbles) (pos : Nat)
    (old value : ByteArray) (present : lookup root (key.drop pos) = .ok (some old))
    (nonempty : 0 < value.size) :
    ∃ node, (∀ next : Node → Id (Except TrieError Ref),
        cursor (m := Id) root key pos value next = next node) ∧
      lookup (some node) (key.drop pos) = .ok (some value) ∧
      ∀ other, other ≠ key.drop pos → lookup (some node) other = lookup root other := by
  cases atRoot : root with
  | none => rw [atRoot, lookup_none] at present; cases Except.ok.inj present
  | some node =>
    cases atNode : node with
    | hashed hash => rw [atRoot, atNode, lookup_hashed] at present; contradiction
    | leaf path bytes enc =>
      rw [atRoot, atNode, lookup_leaf] at present
      by_cases same : path = key.drop pos
      · obtain ⟨completed, wire⟩ := mkLeaf_id path value
        refine ⟨.leaf path value completed, ?_, ?_, ?_⟩
        · intro next
          rw [cursor,
            ite_eq_left ((leaf_match path key pos).mpr (by rw [same, Nibbles.toList_drop]))]
          change next (Id.run (mkLeaf (m := Id) path value)) = _
          rw [wire]
        · rw [lookup_leaf, ite_eq_left same]
        · intro other different
          have misses : path ≠ other := fun equal ↦ different (equal.symm.trans same)
          rw [lookup_leaf, lookup_leaf, ite_eq_right misses, ite_eq_right misses]
      · rw [ite_eq_right same] at present
        cases Except.ok.inj present
    | ext path child enc =>
      rw [atRoot, atNode, lookup_ext] at present
      by_cases same : path = (key.drop pos).take path.size
      · rw [ite_eq_left same, Nibbles.drop_drop] at present
        obtain ⟨updated, step, read, preserved⟩ :=
          existing_cursor_replaces (some child) key (pos + path.size) old value present nonempty
        obtain ⟨completed, wire⟩ := freshExt_id path updated
        have window := matched_prefix_window path key pos same
        refine ⟨.ext path updated completed, ?_, ?_, ?_⟩
        · intro next
          rw [cursor, ite_eq_left window, window, step]
          change next (Id.run (freshExt (m := Id) path updated)) = _
          rw [wire]
        · rw [lookup_ext, ite_eq_left same, Nibbles.drop_drop, read]
        · intro other different
          rw [lookup_ext, lookup_ext]
          by_cases prefixMatch : path = other.take path.size
          · rw [ite_eq_left prefixMatch, ite_eq_left prefixMatch]
            apply preserved
            rw [← Nibbles.drop_drop]
            exact suffix_ne_of_matching_prefix path (key.drop pos) other same prefixMatch different
          · rw [ite_eq_right prefixMatch, ite_eq_right prefixMatch]
      · rw [ite_eq_right same] at present
        cases Except.ok.inj present
    | branch slots terminal enc =>
      rw [atRoot, atNode] at present
      by_cases more : pos < key.size
      · have tail : 0 < (key.drop pos).size := by rw [Nibbles.size_drop]; omega
        have selected : ((key.drop pos).get ⟨0, tail⟩).val = (key.get ⟨pos, more⟩).val := by
          simp only [Nibbles.get_drop, Nat.add_zero]
        let index := (key.get ⟨pos, more⟩).val
        by_cases bounded : index < slots.size
        · have inTail : ((key.drop pos).get ⟨0, tail⟩).val < slots.size := selected.symm ▸ bounded
          rw [lookup_branch_index slots terminal enc _ tail inTail, Nibbles.drop_drop] at present
          have child : slots[((key.drop pos).get ⟨0, tail⟩).val]'inTail =
              slots[index]'bounded := by
            have sameIndex : (⟨_, inTail⟩ : Fin slots.size) = ⟨index, bounded⟩ := Fin.ext selected
            exact congrArg (fun i : Fin slots.size ↦ slots[i.val]'i.isLt) sameIndex
          rw [child] at present
          obtain ⟨updated, step, read, preserved⟩ := existing_cursor_replaces
            (slots[index]'bounded) key (pos + 1) old value present nonempty
          let changed := slots.set index (some updated) bounded
          obtain ⟨completed, wire⟩ := freshBranch_id changed terminal
          refine ⟨.branch changed terminal completed, ?_, ?_, ?_⟩
          · intro next
            rw [cursor, dite_eq_left more, dite_eq_left bounded, step]
            change next (Id.run (freshBranch (m := Id) changed terminal)) = _
            rw [wire]
          · have inChanged : ((key.drop pos).get ⟨0, tail⟩).val < changed.size := by
              simpa only [changed, Array.size_set] using inTail
            rw [lookup_branch_index changed terminal completed _ tail inChanged,
              Nibbles.drop_drop]
            have written : changed[((key.drop pos).get ⟨0, tail⟩).val]'inChanged =
                some updated := by
              simp only [changed, Array.getElem_set, selected, index, ite_true]
            rw [written, read]
          · intro other different
            by_cases otherMore : 0 < other.size
            · let otherIndex := (other.get ⟨0, otherMore⟩).val
              by_cases otherBound : otherIndex < slots.size
              · have newBound : otherIndex < changed.size := by
                  simpa only [changed, Array.size_set] using otherBound
                rw [lookup_branch_index _ _ _ other otherMore newBound,
                  lookup_branch_index _ _ _ other otherMore otherBound]
                by_cases sameIndex : index = otherIndex
                · have newSlot : changed[otherIndex]'newBound = some updated := by
                    simp only [changed, Array.getElem_set, sameIndex, ite_true]
                  have oldSlot : slots[otherIndex]'otherBound = slots[index]'bounded :=
                    congrArg (fun i : Fin slots.size ↦ slots[i.val]'i.isLt)
                      (Fin.ext sameIndex.symm :
                        (⟨otherIndex, otherBound⟩ : Fin slots.size) = ⟨index, bounded⟩)
                  rw [newSlot, oldSlot]
                  apply preserved
                  rw [← Nibbles.drop_drop]
                  have equalFirst : other.get ⟨0, otherMore⟩ = (key.drop pos).get ⟨0, tail⟩ :=
                    Fin.ext (sameIndex.symm.trans selected.symm)
                  exact suffix_ne_of_matching_first (key.drop pos) other tail otherMore equalFirst
                    different
                · rw [Array.getElem_set_ne bounded otherBound sameIndex]
              · have outside : slots.size ≤ otherIndex := Nat.le_of_not_gt otherBound
                have newOutside : changed.size ≤ otherIndex := by
                  simpa only [changed, Array.size_set] using outside
                rw [lookup_branch_oob _ _ _ other otherMore newOutside,
                  lookup_branch_oob _ _ _ other otherMore outside, Array.size_set]
            · rw [lookup_branch_emptyKey changed terminal completed other
                  (Nat.eq_zero_of_not_pos otherMore),
                lookup_branch_emptyKey slots terminal enc other (Nat.eq_zero_of_not_pos otherMore)]
        · have outside : slots.size ≤ ((key.drop pos).get ⟨0, tail⟩).val := by rw [selected]; omega
          rw [lookup_branch_oob slots terminal enc _ tail outside] at present
          contradiction
      · have exhausted : (key.drop pos).size = 0 := by rw [Nibbles.size_drop]; omega
        obtain ⟨completed, wire⟩ := freshBranch_id slots value
        refine ⟨.branch slots value completed, ?_, ?_, ?_⟩
        · intro next
          rw [cursor, dite_eq_right more]
          change next (Id.run (freshBranch (m := Id) slots value)) = _
          rw [wire]
        · rw [lookup_branch_emptyKey slots value completed _ exhausted,
            ite_eq_right (Nat.ne_of_gt nonempty)]
        · intro other different
          have otherMore : 0 < other.size := by
            by_cases positive : 0 < other.size
            · exact positive
            · exact False.elim (different (equal_empty_nibbles other (key.drop pos)
                (Nat.eq_zero_of_not_pos positive) exhausted))
          by_cases bounded : (other.get ⟨0, otherMore⟩).val < slots.size
          · rw [lookup_branch_index _ _ _ other otherMore bounded,
              lookup_branch_index _ _ _ other otherMore bounded]
          · rw [lookup_branch_oob _ _ _ other otherMore (Nat.le_of_not_gt bounded),
              lookup_branch_oob _ _ _ other otherMore (Nat.le_of_not_gt bounded)]
termination_by sizeOf root
decreasing_by
  · rw [atRoot, atNode]
    exact ext_smaller _ _ _
  · rw [atRoot, atNode]
    exact branch_smaller _ _ _ _ _

/-- A present-key overwrite returns the exact new bytes at that key and preserves every other
lookup result, including errors. -/
private theorem update_replaces_present (root : Ref) (key : Nibbles) (old value : ByteArray)
    (present : lookup root key = .ok (some old)) (nonempty : 0 < value.size) :
    ∃ node, Id.run (update (m := Id) root key value) = .ok (some node) ∧
      lookup (some node) key = .ok (some value) ∧
      ∀ other, other ≠ key → lookup (some node) other = lookup root other := by
  obtain ⟨node, action, found, preserved⟩ := existing_cursor_replaces root key 0 old value
    (by simpa only [Nibbles.drop_zero] using present) nonempty
  exact ⟨node, action _, by simpa only [Nibbles.drop_zero] using found,
    by simpa only [Nibbles.drop_zero] using preserved⟩

/-! ### Preserving a distinct present key -/

/-- Dropping `level` nibbles leaves the nibble at `level` followed by the nibbles after it. -/
private theorem drop_split_nibble (key : Nibbles) (level : Nat) (inside : level < key.size) :
    (key.drop level).toList = key.get ⟨level, inside⟩ :: (key.drop (level + 1)).toList := by
  rw [Nibbles.toList_drop, Nibbles.toList_drop, ← Nibbles.getElem_toList key level inside]
  exact (List.getElem_cons_drop (as := key.toList) (i := level)
    (by rw [Nibbles.length_toList]; exact inside)).symm

/-- Two distinct paths of the same width have a common prefix strictly shorter than `path`. -/
private theorem leaf_split_proper (path selected : Nibbles) (sameWidth : path.size = selected.size)
    (distinct : path ≠ selected) : commonPrefixLength path selected < path.size := by
  have atMost := commonPrefixLength_le_left path selected
  by_cases strict : commonPrefixLength path selected < path.size
  · exact strict
  · have full : commonPrefixLength path selected = path.size :=
      Nat.le_antisymm atMost (Nat.le_of_not_gt strict)
    have agree := Nibbles.take_commonPrefixLength path selected
    rw [full, Nibbles.take_size, sameWidth, Nibbles.take_size] at agree
    exact False.elim (distinct agree)

/-- An extension on the first `level` nibbles of `path` sends a lookup of a key with the same
first `level` nibbles to its child, on the rest of the key. -/
private theorem lookup_with_shared_split_prefix (path key : Nibbles) (level : Nat) (child : Node)
    (enc : Enc) (bounded : level ≤ path.size) (shared : path.take level = key.take level) :
    lookup (some (.ext (path.take level) child enc)) key =
      lookup (some child) (key.drop level) := by
  rw [lookup_ext, Nibbles.size_take, Nat.min_eq_left bounded, ite_eq_left shared]

/-- A branch whose slot at the nibble of the key at `level` holds a leaf for the rest of the
key returns that leaf's value for the key suffix from `level`. -/
private theorem split_branch_retains_leaf (slots : Array Ref) (terminal wire : ByteArray)
    (own leafEnc : Enc) (key : Nibbles) (level : Nat) (inside : level < key.size)
    (bound : (key.get ⟨level, inside⟩).val < slots.size)
    (child : slots[(key.get ⟨level, inside⟩).val]'bound =
      some (.leaf (key.drop (level + 1)) wire leafEnc)) :
    lookup (some (.branch slots terminal own)) (key.drop level) = .ok (some wire) := by
  have more : 0 < (key.drop level).size := by rw [Nibbles.size_drop]; omega
  have index : ((key.drop level).get ⟨0, more⟩).val = (key.get ⟨level, inside⟩).val := by
    simp only [Nibbles.get_drop, Nat.add_zero]
  have reached : ((key.drop level).get ⟨0, more⟩).val < slots.size := index.symm ▸ bound
  rw [lookup_branch_index _ _ _ _ more reached, Nibbles.drop_drop]
  have chosen : slots[((key.drop level).get ⟨0, more⟩).val]'reached =
      slots[(key.get ⟨level, inside⟩).val]'bound :=
    congrArg (fun i : Fin slots.size ↦ slots[i.val]'i.isLt)
      (Fin.ext index : (⟨_, reached⟩ : Fin slots.size) = ⟨_, bound⟩)
  rw [chosen, child, lookup_leaf, ite_eq_left rfl]

/-- In `Id`, a bind applies the continuation to the result of the action. -/
private theorem id_bind_eq_run {α β : Type} (action : Id α) (next : α → Id β) :
    action >>= next = next (Id.run action) := rfl

set_option maxHeartbeats 1000000 in
/-- Inserting a distinct key of the same width into a leaf succeeds. The result keeps the old
value at the leaf path and maps the inserted key to the new value. -/
private theorem leaf_split_insertion_preserves_present (path selected : Nibbles)
    (old value : ByteArray) (enc : Enc) (sameWidth : path.size = selected.size)
    (distinct : path ≠ selected) :
    ∃ node, Id.run (update (m := Id) (some (.leaf path old enc)) selected value) =
        .ok (some node) ∧
      lookup (some node) path = .ok (some old) ∧
      lookup (some node) selected = .ok (some value) := by
  let level := commonPrefixLength path selected
  have withinOld : level < path.size := leaf_split_proper path selected sameWidth distinct
  have withinNew : level < selected.size := sameWidth ▸ withinOld
  let oldDigit := path.get ⟨level, withinOld⟩
  let newDigit := selected.get ⟨level, withinNew⟩
  have different : oldDigit.val ≠ newDigit.val := by
    intro equal
    exact commonPrefixLength_maximal path selected withinOld withinNew (Fin.ext equal)
  have window : prefixWindow path selected 0 = level := by
    rw [prefixWindow_model, List.drop_zero, ← commonPrefixLength_eq_model]
  have dropOld : (path.drop level).toList = oldDigit :: (path.drop (level + 1)).toList :=
    drop_split_nibble path level withinOld
  have dropNew : (selected.drop level).toList = newDigit :: (selected.drop (level + 1)).toList :=
    drop_split_nibble selected level withinNew
  obtain ⟨oldEnc, keepOld⟩ := mkLeaf_id (path.drop (level + 1)) old
  obtain ⟨newEnc, putNew⟩ := mkLeaf_id (selected.drop (level + 1)) value
  let oldLeaf := Node.leaf (path.drop (level + 1)) old oldEnc
  let newLeaf := Node.leaf (selected.drop (level + 1)) value newEnc
  let slots : Array Ref :=
    ((Array.replicate 16 (none : Ref)).setIfInBounds oldDigit.val (some oldLeaf))
    |>.setIfInBounds newDigit.val (some newLeaf)
  obtain ⟨branchEnc, branchDone⟩ := freshBranch_id slots ByteArray.empty
  let branch := Node.branch slots ByteArray.empty branchEnc
  have oldBound : oldDigit.val < slots.size := by
    simpa only [slots, Array.size_setIfInBounds, Array.size_replicate] using oldDigit.isLt
  have newBound : newDigit.val < slots.size := by
    simpa only [slots, Array.size_setIfInBounds, Array.size_replicate] using newDigit.isLt
  have oldSlot : slots[oldDigit.val]'oldBound = some oldLeaf := by
    have before : oldDigit.val <
        ((Array.replicate 16 (none : Ref)).setIfInBounds oldDigit.val (some oldLeaf)).size := by
      simpa only [Array.size_setIfInBounds, Array.size_replicate] using oldDigit.isLt
    dsimp only [slots]
    rw [Array.getElem_setIfInBounds_ne before different.symm, Array.getElem_setIfInBounds_self]
  have newSlot : slots[newDigit.val]'newBound = some newLeaf := by
    simp only [slots, Array.getElem_setIfInBounds_self]
  have oldLookup := split_branch_retains_leaf slots ByteArray.empty old branchEnc oldEnc path level
    withinOld oldBound oldSlot
  have newLookup := split_branch_retains_leaf slots ByteArray.empty value branchEnc newEnc selected
    level withinNew newBound newSlot
  have acted (finish : Node → Id (Except TrieError Ref)) :
      cursor (m := Id) (some (.leaf path old enc)) selected 0 value finish =
        if 0 < level then finish (Id.run (freshExt (m := Id) (path.take level) branch))
          else finish branch := by
    have noMatch : ¬ (level = path.size ∧ path.size = selected.size - 0) :=
      fun h ↦ (Nat.ne_of_lt withinOld) h.1
    rw [cursor, window, ite_eq_right noMatch]
    simp only [Nat.zero_add, dropOld, dropNew, Nibbles.ofList_toList, id_bind_eq_run, keepOld,
      putNew]
    rw [branchDone]
  by_cases positive : 0 < level
  · obtain ⟨extEnc, extDone⟩ := freshExt_id (path.take level) branch
    refine ⟨.ext (path.take level) branch extEnc, ?_, ?_, ?_⟩
    · rw [update, acted, ite_eq_left positive, extDone]
      rfl
    · rwa [lookup_with_shared_split_prefix path path level branch extEnc (Nat.le_of_lt withinOld)
        rfl]
    · rwa [lookup_with_shared_split_prefix path selected level branch extEnc
        (Nat.le_of_lt withinOld) (Nibbles.take_commonPrefixLength path selected)]
  · refine ⟨branch, ?_, ?_, ?_⟩
    · rw [update, acted, ite_eq_right positive]
      rfl
    · simpa only [show level = 0 by omega, Nibbles.drop_zero] using oldLookup
    · simpa only [show level = 0 by omega, Nibbles.drop_zero] using newLookup

/-- Given a present value at a distinct key of the same width, inserting into a leaf
succeeds and keeps that value. -/
private theorem leaf_insertion_preserves_exact_present_lookup (path selected retained : Nibbles)
    (old wire value : ByteArray) (enc : Enc) (sameWidth : retained.size = selected.size)
    (different : retained ≠ selected)
    (present : lookup (some (.leaf path old enc)) retained = .ok (some wire)) :
    ∃ node, Id.run (update (m := Id) (some (.leaf path old enc)) selected value) =
        .ok (some node) ∧
      lookup (some node) retained = .ok (some wire) := by
  rw [lookup_leaf] at present
  by_cases same : path = retained
  · rw [ite_eq_left same] at present
    have oldWire := Option.some.inj (Except.ok.inj present)
    cases same
    cases oldWire
    obtain ⟨node, action, found, _⟩ := leaf_split_insertion_preserves_present path selected old
      value enc sameWidth different
    exact ⟨node, action, found⟩
  · rw [ite_eq_right same] at present
    cases Except.ok.inj present

set_option maxHeartbeats 2400000 in
/-- A transform that passes errors through and sends each result of `first` to the result of
`second` on the same node sends the copying reference with continuation `first` to the
reference with continuation `second`. -/
private theorem insertion_reference_transform (root : Ref) (key : List (Fin 16))
    (value : ByteArray) (first second : Node → Id (Except TrieError Ref))
    (transform : Except TrieError Ref → Except TrieError Ref)
    (carryError : ∀ error, transform (.error error) = .error error)
    (carryNode : ∀ node, transform (first node) = second node) :
    transform (reference (m := Id) root key value first) =
      reference (m := Id) root key value second := by
  cases atRoot : root with
  | none =>
      rw [reference, reference, id_bind_eq_run, id_bind_eq_run]
      apply carryNode
  | some node =>
    cases atNode : node with
    | hashed hash =>
        rw [reference, reference]
        exact carryError (.unresolved hash)
    | leaf path old enc =>
        rw [reference, reference]
        dsimp only
        split
        · simp only [id_bind_eq_run, carryNode]
        · generalize commonPrefixLengthModel path.toList key = level
          cases oldSide : path.toList.drop level <;> cases newSide : key.drop level <;>
            simp only [id_bind_eq_run] <;>
            split <;> apply carryNode
    | ext path child enc =>
        rw [reference, reference]
        dsimp only
        split
        · apply insertion_reference_transform (some child) _ value _ _ transform carryError
          intro freshChild
          simp only [id_bind_eq_run, carryNode]
        · generalize commonPrefixLengthModel path.toList key = level
          cases oldSide : path.toList.drop level with
          | nil =>
              cases newSide : key.drop level <;>
                simp only [id_bind_eq_run] <;>
                split <;> apply carryNode
          | cons digit rest =>
              cases rest <;> cases newSide : key.drop level <;>
                simp only [id_bind_eq_run] <;>
                split <;> apply carryNode
    | branch slots terminal enc =>
        cases key with
        | nil =>
            simp only [reference, id_bind_eq_run, carryNode]
        | cons digit trailing =>
            rw [reference, reference]
            split
            · apply insertion_reference_transform _ trailing value _ _ transform carryError
              intro freshChild
              simp only [id_bind_eq_run, carryNode]
            · apply carryError
termination_by sizeOf root
decreasing_by
  · exact ext_smaller _ _ _
  · exact branch_smaller _ _ _ _ _

/-- Continue a bare insertion result with `finish` when it holds a node. An error passes
through, and an empty result stays empty. -/
private def resumeInserted (result : Except TrieError Ref)
    (finish : Node → Id (Except TrieError Ref)) :
    Except TrieError Ref :=
  result.bind (fun node ↦ node.elim (.ok none) finish)

/-- The cursor at `pos` with continuation `finish` equals the bare update of the key suffix
from `pos`, resumed with `finish`. -/
private theorem insertion_cursor_from_suffix (root : Ref) (key : Nibbles) (pos : Nat)
    (value : ByteArray) (finish : Node → Id (Except TrieError Ref)) :
    cursor (m := Id) root key pos value finish =
      resumeInserted (Id.run (update (m := Id) root (key.drop pos) value)) finish := by
  rw [cursor_eq_reference, update, cursor_eq_reference, List.drop_zero, Nibbles.toList_drop]
  symm
  exact insertion_reference_transform root _ value (fun result ↦ pure (.ok (some result))) finish
    (fun result ↦ resumeInserted result finish) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- If the path of an extension prefixes both keys, and the child update succeeds and keeps
the value at the retained suffix, then the update of the extension succeeds and keeps the
value at the retained key. -/
private theorem extension_lifts_retained_lookup (path selected retained : Nibbles)
    (child next : Node) (value wire : ByteArray) (enc : Enc)
    (selectedPrefix : path = selected.take path.size)
    (retainedPrefix : path = retained.take path.size)
    (completed : Id.run (update (m := Id) (some child) (selected.drop path.size) value) =
      .ok (some next))
    (preserved : lookup (some next) (retained.drop path.size) = .ok (some wire)) :
    ∃ node, Id.run (update (m := Id) (some (.ext path child enc)) selected value) =
        .ok (some node) ∧
      lookup (some node) retained = .ok (some wire) := by
  have window : prefixWindow path selected 0 = path.size := by
    apply matched_prefix_window
    simpa only [Nibbles.drop_zero] using selectedPrefix
  obtain ⟨parentEnc, parentDone⟩ := freshExt_id path next
  refine ⟨.ext path next parentEnc, ?_, ?_⟩
  · rw [update, cursor, ite_eq_left window, window, Nat.zero_add, insertion_cursor_from_suffix,
      completed]
    simp only [resumeInserted, Except.bind, Option.elim, id_bind_eq_run, parentDone]
    rfl
  · rwa [lookup_ext, ite_eq_left retainedPrefix]

/-- If the child update in the selected branch slot succeeds, the branch update succeeds and
keeps a present key whose first nibble selects a different slot. -/
private theorem branch_keeps_other_slot_on_insertion (slots : Array Ref)
    (terminal wire value : ByteArray) (enc : Enc) (selected retained : Nibbles) (next : Node)
    (selectedMore : 0 < selected.size) (retainedMore : 0 < retained.size)
    (selectedBound : (selected.get ⟨0, selectedMore⟩).val < slots.size)
    (retainedBound : (retained.get ⟨0, retainedMore⟩).val < slots.size)
    (diverges : (selected.get ⟨0, selectedMore⟩).val ≠ (retained.get ⟨0, retainedMore⟩).val)
    (completed : Id.run (update (m := Id)
      (slots[(selected.get ⟨0, selectedMore⟩).val]'selectedBound) (selected.drop 1) value) =
        .ok (some next))
    (present : lookup (some (.branch slots terminal enc)) retained = .ok (some wire)) :
    ∃ node, Id.run (update (m := Id) (some (.branch slots terminal enc)) selected value) =
        .ok (some node) ∧
      lookup (some node) retained = .ok (some wire) := by
  let inserted := slots.set _ (some next) selectedBound
  obtain ⟨branchEnc, branchDone⟩ := freshBranch_id inserted terminal
  refine ⟨.branch inserted terminal branchEnc, ?_, ?_⟩
  · rw [update, cursor, dite_eq_left selectedMore, dite_eq_left selectedBound,
      insertion_cursor_from_suffix, completed]
    simp only [resumeInserted, Except.bind, Option.elim, id_bind_eq_run]
    change Except.ok (some (Id.run (freshBranch (m := Id) inserted terminal))) = _
    rw [branchDone]
  · have bound : (retained.get ⟨0, retainedMore⟩).val < inserted.size := by
      simpa only [inserted, Array.size_set] using retainedBound
    rw [lookup_branch_index _ _ _ _ retainedMore bound, Array.getElem_set_ne selectedBound
      retainedBound diverges]
    rwa [lookup_branch_index _ _ _ _ retainedMore retainedBound] at present

/-- If `path` prefixes `retained`, the tail of `path` after `start` prefixes the tail of
`retained` after `start`. -/
private theorem retained_tail_matches_prefix (path retained : Nibbles) (start : Nat)
    (matched : path = retained.take path.size) :
    path.drop start = (retained.drop start).take ((path.drop start).size) := by
  apply Nibbles.ext
  have same := congrArg Nibbles.toList matched
  rw [Nibbles.toList_take] at same
  rw [Nibbles.toList_drop, Nibbles.toList_take, Nibbles.toList_drop, Nibbles.size_drop, same,
    List.drop_take]

/-- If `path` prefixes `retained`, the two agree at every index inside `path`. -/
private theorem retained_prefix_digit (path retained : Nibbles) (index : Nat)
    (inside : index < path.size) (reached : index < retained.size)
    (matched : path = retained.take path.size) :
    path.get ⟨index, inside⟩ = retained.get ⟨index, reached⟩ := by
  have same := congrArg Nibbles.toList matched
  rw [Nibbles.toList_take] at same
  have atIndex : path.toList[index]? = retained.toList[index]? := by
    rw [same, List.getElem?_take_of_lt inside]
  rw [List.getElem?_eq_getElem (by simpa only [Nibbles.length_toList] using inside),
    List.getElem?_eq_getElem (by simpa only [Nibbles.length_toList] using reached),
    Nibbles.getElem_toList path index inside, Nibbles.getElem_toList retained index reached]
      at atIndex
  exact Option.some.inj atIndex

/-- If a branch slot at the nibble of the key at `level` holds `child`, a lookup of the key
suffix from `level` in the branch equals the lookup of the suffix from `level + 1` in
`child`. -/
private theorem lookup_rebuilt_branch_slot (slots : Array Ref) (terminal : ByteArray) (own : Enc)
    (child : Node) (key : Nibbles) (level : Nat) (inside : level < key.size)
    (bound : (key.get ⟨level, inside⟩).val < slots.size)
    (slot : slots[(key.get ⟨level, inside⟩).val]'bound = some child) :
    lookup (some (.branch slots terminal own)) (key.drop level) =
      lookup (some child) (key.drop (level + 1)) := by
  have more : 0 < (key.drop level).size := by rw [Nibbles.size_drop]; omega
  have index : ((key.drop level).get ⟨0, more⟩).val = (key.get ⟨level, inside⟩).val := by
    simp only [Nibbles.get_drop, Nat.add_zero]
  have reached : ((key.drop level).get ⟨0, more⟩).val < slots.size := index.symm ▸ bound
  rw [lookup_branch_index _ _ _ _ more reached, Nibbles.drop_drop]
  have chosen : slots[((key.drop level).get ⟨0, more⟩).val]'reached =
      slots[(key.get ⟨level, inside⟩).val]'bound :=
    congrArg (fun i : Fin slots.size ↦ slots[i.val]'i.isLt)
      (Fin.ext index : (⟨_, reached⟩ : Fin slots.size) = ⟨_, bound⟩)
  rw [chosen, slot]

set_option maxHeartbeats 2400000 in
/-- Given a present key of the same width, inserting a key whose prefix differs from the path
of an extension succeeds and keeps the value of the present key. -/
private theorem extension_split_insertion_preserves_present (path selected retained : Nibbles)
    (child : Node) (wire value : ByteArray) (enc : Enc)
    (sameWidth : retained.size = selected.size) (diverges : path ≠ selected.take path.size)
    (present : lookup (some (.ext path child enc)) retained = .ok (some wire)) :
    ∃ node, Id.run (update (m := Id) (some (.ext path child enc)) selected value) =
        .ok (some node) ∧
      lookup (some node) retained = .ok (some wire) := by
  have matched : path = retained.take path.size := by
    by_cases same : path = retained.take path.size
    · exact same
    · rw [lookup_ext, ite_eq_right same] at present
      cases Except.ok.inj present
  rw [lookup_ext, ite_eq_left matched] at present
  have pathBound : path.size ≤ retained.size := by
    have size := congrArg Nibbles.size matched
    rw [Nibbles.size_take] at size
    omega
  let level := commonPrefixLength path selected
  have withinOld : level < path.size := by
    by_cases strict : level < path.size
    · exact strict
    · have full : commonPrefixLength path selected = path.size :=
        Nat.le_antisymm (commonPrefixLength_le_left path selected) (Nat.le_of_not_gt strict)
      have how := Nibbles.take_commonPrefixLength path selected
      rw [full, Nibbles.take_size] at how
      exact False.elim (diverges how)
  have withinRetained : level < retained.size := Nat.lt_of_lt_of_le withinOld pathBound
  have withinNew : level < selected.size := sameWidth ▸ withinRetained
  let oldDigit := path.get ⟨level, withinOld⟩
  let newDigit := selected.get ⟨level, withinNew⟩
  have retainedDigit : retained.get ⟨level, withinRetained⟩ = oldDigit :=
    (retained_prefix_digit path retained level withinOld withinRetained matched).symm
  have different : oldDigit.val ≠ newDigit.val := by
    intro equal
    exact commonPrefixLength_maximal path selected withinOld withinNew (Fin.ext equal)
  have window : prefixWindow path selected 0 = level := by
    rw [prefixWindow_model, List.drop_zero, ← commonPrefixLength_eq_model]
  let rest := path.drop (level + 1)
  let oldChild := if rest.size = 0 then child else Id.run (freshExt (m := Id) rest child)
  have merge : level + 1 + rest.size = path.size := by
    dsimp only [rest]
    rw [Nibbles.size_drop]
    omega
  have preservedChild : lookup (some oldChild) (retained.drop (level + 1)) = .ok (some wire) := by
    by_cases empty : rest.size = 0
    · have rightEnd : level + 1 = path.size := by omega
      dsimp only [oldChild]
      rwa [ite_eq_left empty, rightEnd]
    · obtain ⟨complete, formed⟩ := freshExt_id rest child
      dsimp only [oldChild]
      rw [ite_eq_right empty, formed, lookup_ext,
        ite_eq_left (retained_tail_matches_prefix path retained (level + 1) matched),
        Nibbles.drop_drop, merge]
      exact present
  have dropOld : (path.drop level).toList = oldDigit :: rest.toList :=
    drop_split_nibble path level withinOld
  have dropNew : (selected.drop level).toList = newDigit :: (selected.drop (level + 1)).toList :=
    drop_split_nibble selected level withinNew
  obtain ⟨newEnc, putNew⟩ := mkLeaf_id (selected.drop (level + 1)) value
  let newLeaf := Node.leaf (selected.drop (level + 1)) value newEnc
  let slots : Array Ref :=
    ((Array.replicate 16 (none : Ref)).setIfInBounds oldDigit.val (some oldChild))
    |>.setIfInBounds newDigit.val (some newLeaf)
  obtain ⟨branchEnc, branchDone⟩ := freshBranch_id slots ByteArray.empty
  let branch := Node.branch slots ByteArray.empty branchEnc
  have oldBound : oldDigit.val < slots.size := by
    simpa only [slots, Array.size_setIfInBounds, Array.size_replicate] using oldDigit.isLt
  have oldSlot : slots[oldDigit.val]'oldBound = some oldChild := by
    have before : oldDigit.val <
        ((Array.replicate 16 (none : Ref)).setIfInBounds oldDigit.val (some oldChild)).size := by
      simpa only [Array.size_setIfInBounds, Array.size_replicate] using oldDigit.isLt
    dsimp only [slots]
    rw [Array.getElem_setIfInBounds_ne before different.symm, Array.getElem_setIfInBounds_self]
  let index := (retained.get ⟨level, withinRetained⟩).val
  have sameIndex : index = oldDigit.val := congrArg Fin.val retainedDigit
  have retainedBound : index < slots.size := sameIndex.symm ▸ oldBound
  have retainedSlot : slots[index]'retainedBound = some oldChild := by
    have same : (⟨index, retainedBound⟩ : Fin slots.size) = ⟨oldDigit.val, oldBound⟩ :=
      Fin.ext sameIndex
    exact (congrArg (fun i : Fin slots.size ↦ slots[i.val]'i.isLt) same).trans oldSlot
  have preservedBranch : lookup (some branch) (retained.drop level) = .ok (some wire) := by
    rw [lookup_rebuilt_branch_slot slots ByteArray.empty branchEnc oldChild retained level
      withinRetained retainedBound retainedSlot]
    exact preservedChild
  have acted (finish : Node → Id (Except TrieError Ref)) :
      cursor (m := Id) (some (.ext path child enc)) selected 0 value finish =
        if 0 < level then finish (Id.run (freshExt (m := Id) (path.take level) branch))
          else finish branch := by
    rw [cursor, window, ite_eq_right (Nat.ne_of_lt withinOld)]
    simp only [Nat.zero_add, dropOld, dropNew, Nibbles.ofList_toList]
    cases tail : rest.toList with
    | nil =>
        have empty : rest.size = 0 := by
          rw [← Nibbles.length_toList, tail]
          rfl
        have carried : oldChild = child := ite_eq_left empty
        simp only [id_bind_eq_run, putNew]
        rw [← carried, branchDone]
    | cons digit restKeys =>
        have nonempty : rest.size ≠ 0 := by
          rw [← Nibbles.length_toList, tail, List.length_cons]
          omega
        have carried : oldChild = Id.run (freshExt (m := Id) rest child) := ite_eq_right nonempty
        simp only [← tail, Nibbles.ofList_toList, id_bind_eq_run, putNew]
        rw [← carried, branchDone]
  by_cases positive : 0 < level
  · obtain ⟨extEnc, extDone⟩ := freshExt_id (path.take level) branch
    refine ⟨.ext (path.take level) branch extEnc, ?_, ?_⟩
    · rw [update, acted, ite_eq_left positive, extDone]
      rfl
    · have shared : path.take level = retained.take level := by
        calc
          path.take level = (retained.take path.size).take level :=
            congrArg (fun segment ↦ segment.take level) matched
          _ = retained.take level := by
            rw [Nibbles.take_take, Nat.min_eq_left (Nat.le_of_lt withinOld)]
      rwa [lookup_with_shared_split_prefix path retained level branch extEnc
        (Nat.le_of_lt withinOld) shared]
  · refine ⟨branch, ?_, ?_⟩
    · rw [update, acted, ite_eq_right positive]
      rfl
    · simpa only [show level = 0 by omega, Nibbles.drop_zero] using preservedBranch

/-- A successful bare update returns a node, never an empty reference. -/
private theorem bare_update_success_has_node (root result : Ref) (key : Nibbles)
    (value : ByteArray) (done : Id.run (update (m := Id) root key value) = .ok result) :
    ∃ node, result = some node := by
  cases result with
  | some node => exact ⟨node, rfl⟩
  | none =>
      let boxed : Node → Id (Except TrieError Ref) := fun node ↦ pure (.ok (some node))
      let marker := Node.leaf key value ⟨ByteArray.empty, none⟩
      let distinguish : Except TrieError Ref → Except TrieError Ref := fun answer ↦
        match answer with
        | .ok none => .ok (some marker)
        | other => other
      have unchanged := insertion_reference_transform root key.toList value boxed boxed distinguish
        (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [update, cursor_eq_reference, List.drop_zero] at done
      change reference (m := Id) root key.toList value boxed = .ok none at done
      rw [done] at unchanged
      cases unchanged

/-- Updating through an extension whose path prefixes the key updates the child on the key
suffix and then completes a fresh extension over the new child. -/
private theorem extension_update_rebuilds_child (path key : Nibbles) (child : Node) (enc : Enc)
    (value : ByteArray) (selectedPrefix : path = key.take path.size) :
    Id.run (update (m := Id) (some (.ext path child enc)) key value) =
      resumeInserted (Id.run (update (m := Id) (some child) (key.drop path.size) value))
        (fun fresh ↦ freshExt (m := Id) path fresh >>= fun parent ↦ pure (.ok (some parent))) := by
  have window : prefixWindow path key 0 = path.size := by
    apply matched_prefix_window
    simpa only [Nibbles.drop_zero] using selectedPrefix
  rw [update, cursor, ite_eq_left window, window, Nat.zero_add, insertion_cursor_from_suffix]
  rfl

/-- Updating through a branch whose selected slot is in range updates that child on the key
tail and then completes a fresh branch with the new child in that slot. -/
private theorem branch_update_rebuilds_child (slots : Array Ref) (terminal value : ByteArray)
    (enc : Enc) (key : Nibbles) (more : 0 < key.size)
    (bound : (key.get ⟨0, more⟩).val < slots.size) :
    Id.run (update (m := Id) (some (.branch slots terminal enc)) key value) =
      resumeInserted
        (Id.run (update (m := Id) (slots[(key.get ⟨0, more⟩).val]'bound) (key.drop 1) value))
        (fun fresh ↦ freshBranch (m := Id) (slots.set _ (some fresh) bound) terminal >>=
          fun parent ↦ pure (.ok (some parent))) := by
  rw [update, cursor, dite_eq_left more, dite_eq_left bound, insertion_cursor_from_suffix]
  rfl

set_option maxHeartbeats 2400000 in
/-- A successful update that returns a node keeps the value of each present key that differs
from the selected key and has the same width. -/
private theorem successful_update_keeps_distinct_present_node (root : Ref) (updated : Node)
    (selected retained : Nibbles) (value wire : ByteArray)
    (sameWidth : retained.size = selected.size)
    (different : retained ≠ selected) (present : lookup root retained = .ok (some wire))
    (done : Id.run (update (m := Id) root selected value) = .ok (some updated)) :
    lookup (some updated) retained = .ok (some wire) := by
  cases atRoot : root with
  | none => rw [atRoot, lookup_none] at present; cases Except.ok.inj present
  | some node =>
    cases atNode : node with
    | hashed hash => rw [atRoot, atNode, lookup_hashed] at present; contradiction
    | leaf path old enc =>
        rw [atRoot, atNode] at present done
        obtain ⟨node, action, found⟩ :=
          leaf_insertion_preserves_exact_present_lookup path selected retained old wire value enc
            sameWidth different present
        have same := Option.some.inj (Except.ok.inj (done.symm.trans action))
        rwa [same]
    | ext path child enc =>
        rw [atRoot, atNode] at present done
        by_cases selectedPrefix : path = selected.take path.size
        · have retainedPrefix : path = retained.take path.size := by
            by_cases matched : path = retained.take path.size
            · exact matched
            · rw [lookup_ext, ite_eq_right matched] at present
              cases Except.ok.inj present
          rw [lookup_ext, ite_eq_left retainedPrefix] at present
          have finished := done
          rw [extension_update_rebuilds_child path selected child enc value selectedPrefix]
            at finished
          cases inner : Id.run (update (m := Id) (some child) (selected.drop path.size) value) with
          | error error => rw [inner] at finished; contradiction
          | ok result =>
              obtain ⟨fresh, rfl⟩ := bare_update_success_has_node _ result _ _ inner
              have suffixWidth :
                  (retained.drop path.size).size = (selected.drop path.size).size := by
                rw [Nibbles.size_drop, Nibbles.size_drop, sameWidth]
              have suffixDistinct := suffix_ne_of_matching_prefix path selected retained
                selectedPrefix retainedPrefix different
              have preserved := successful_update_keeps_distinct_present_node (some child) fresh
                (selected.drop path.size) (retained.drop path.size) value wire suffixWidth
                suffixDistinct present inner
              obtain ⟨node, action, found⟩ := extension_lifts_retained_lookup path selected
                retained child fresh value wire enc selectedPrefix retainedPrefix inner preserved
              have same := Option.some.inj (Except.ok.inj (done.symm.trans action))
              rwa [same]
        · obtain ⟨node, action, found⟩ := extension_split_insertion_preserves_present path selected
            retained child wire value enc sameWidth selectedPrefix present
          have same := Option.some.inj (Except.ok.inj (done.symm.trans action))
          rwa [same]
    | branch slots terminal enc =>
        rw [atRoot, atNode] at present done
        have retainedMore : 0 < retained.size := by
          by_cases h : 0 < retained.size
          · exact h
          · have empty := Nat.eq_zero_of_not_pos h
            exact False.elim
              (different (equal_empty_nibbles retained selected empty (sameWidth ▸ empty)))
        have selectedMore : 0 < selected.size := sameWidth ▸ retainedMore
        let chosen := (selected.get ⟨0, selectedMore⟩).val
        let observed := (retained.get ⟨0, retainedMore⟩).val
        have selectedBound : chosen < slots.size := by
          by_cases bounded : chosen < slots.size
          · exact bounded
          · rw [update_branch_oob slots terminal enc selected value selectedMore
              (Nat.le_of_not_gt bounded)] at done
            contradiction
        have retainedBound : observed < slots.size := by
          by_cases bounded : observed < slots.size
          · exact bounded
          · rw [lookup_branch_oob slots terminal enc retained retainedMore
              (Nat.le_of_not_gt bounded)] at present
            contradiction
        have finished := done
        rw [branch_update_rebuilds_child slots terminal value enc selected selectedMore
          selectedBound] at finished
        cases inner : Id.run (update (m := Id) (slots[chosen]'selectedBound) (selected.drop 1)
          value) with
        | error error => rw [inner] at finished; contradiction
        | ok result =>
            obtain ⟨fresh, rfl⟩ := bare_update_success_has_node _ result _ _ inner
            by_cases sameIndex : chosen = observed
            · rw [lookup_branch_index _ _ _ _ retainedMore retainedBound] at present
              have sameSlot : slots[observed]'retainedBound = slots[chosen]'selectedBound :=
                congrArg (fun i : Fin slots.size ↦ slots[i.val]'i.isLt)
                  (Fin.ext sameIndex.symm :
                    (⟨observed, retainedBound⟩ : Fin slots.size) = ⟨chosen, selectedBound⟩)
              rw [sameSlot] at present
              have suffixWidth : (retained.drop 1).size = (selected.drop 1).size := by
                rw [Nibbles.size_drop, Nibbles.size_drop, sameWidth]
              have sameDigit : retained.get ⟨0, retainedMore⟩ = selected.get ⟨0, selectedMore⟩ :=
                Fin.ext sameIndex.symm
              have suffixDistinct := suffix_ne_of_matching_first selected retained selectedMore
                retainedMore sameDigit different
              have kept := successful_update_keeps_distinct_present_node
                (slots[chosen]'selectedBound) fresh (selected.drop 1) (retained.drop 1) value wire
                suffixWidth suffixDistinct present inner
              let inserted := slots.set chosen (some fresh) selectedBound
              obtain ⟨branchEnc, branchDone⟩ := freshBranch_id inserted terminal
              rw [inner] at finished
              simp only [resumeInserted, Except.bind, Option.elim, id_bind_eq_run] at finished
              change Except.ok (some (Id.run (freshBranch (m := Id) inserted terminal))) =
                _ at finished
              rw [branchDone] at finished
              rw [← Option.some.inj (Except.ok.inj finished)]
              have bound : observed < inserted.size := by
                simpa only [inserted, Array.size_set] using retainedBound
              rw [lookup_branch_index _ _ _ _ retainedMore bound]
              have written : inserted[observed]'bound = some fresh := by
                simp only [inserted, Array.getElem_set, sameIndex, ite_true]
              rwa [written]
            · obtain ⟨node, action, found⟩ := branch_keeps_other_slot_on_insertion slots terminal
                wire value enc selected retained fresh selectedMore retainedMore selectedBound
                retainedBound sameIndex inner present
              have same := Option.some.inj (Except.ok.inj (done.symm.trans action))
              rwa [same]
termination_by sizeOf root
decreasing_by
  · try rw [atRoot, atNode]
    exact ext_smaller _ _ _
  · try rw [atRoot, atNode]
    exact branch_smaller _ _ _ _ _

/-- A successful update keeps the full value at each distinct present key of the same width. -/
private theorem successful_update_keeps_distinct_present (root output : Ref)
    (selected retained : Nibbles) (value wire : ByteArray)
    (sameWidth : retained.size = selected.size) (different : retained ≠ selected)
    (present : lookup root retained = .ok (some wire))
    (done : Id.run (update (m := Id) root selected value) = .ok output) :
    lookup output retained = .ok (some wire) := by
  obtain ⟨node, rfl⟩ := bare_update_success_has_node root output selected value done
  exact successful_update_keeps_distinct_present_node root node selected retained value wire
    sameWidth different present done

/-- A successful fold of updates keeps the present value at `retained` when every edit key
differs from `retained` and has the same width. -/
private theorem successful_update_fold_keeps_distinct_present (root output : Ref)
    (retained : Nibbles) (wire : ByteArray) (edits : List (Nibbles × ByteArray))
    (distinctPaths : ∀ edit ∈ edits, retained.size = edit.1.size ∧ retained ≠ edit.1)
    (present : lookup root retained = .ok (some wire))
    (done : edits.foldlM (fun current edit ↦ Id.run (update (m := Id) current edit.1 edit.2))
      root = .ok output) :
    lookup output retained = .ok (some wire) := by
  induction edits generalizing root with
  | nil =>
      have same : root = output := Except.ok.inj done
      rwa [← same]
  | cons edit rest induction =>
      rw [List.foldlM_cons] at done
      cases step : Id.run (update (m := Id) root edit.1 edit.2) with
      | error error => rw [step] at done; contradiction
      | ok next =>
          rw [step] at done
          obtain ⟨sameWidth, different⟩ := distinctPaths edit List.mem_cons_self
          exact induction next
            (fun record member ↦ distinctPaths record (List.mem_cons_of_mem edit member))
            (successful_update_keeps_distinct_present root next edit.1 retained edit.2 wire
              sameWidth different present step) done

/-- A leaf split with an empty local common prefix puts the old leaf in the branch slot
selected by its first nibble. The relocated path reconstructs the original key. For a long
rebuilt wire, the fresh leaf carries the old payload and its newly computed wire and digest. -/
private theorem cursor_leaf_split_tracks_old_occurrence
    (path key : Nibbles) (old value : ByteArray) (previous : Enc) (pos : Nat)
    (oldNonempty : 0 < path.size) (newNonempty : pos < key.size)
    (differentHead : prefixWindow path key pos = 0)
    (finish : Node → Id (Except TrieError Ref))
    (long :
      32 ≤ (Rlp.encode (assembleInternalNode (some (.leaf (path.drop 1) (.bytes old))))).size) :
    let digit := path.get ⟨0, oldNonempty⟩
    let raw := Rlp.encode (assembleInternalNode (some (.leaf (path.drop 1) (.bytes old))))
    let child := Node.leaf (path.drop 1) old ⟨raw, some (keccak256 raw)⟩
    ∃ (slots : Array Ref) (branchEnc : Enc),
      cursor (m := Id) (some (.leaf path old previous)) key pos value finish =
        finish (.branch slots ByteArray.empty branchEnc) ∧
      slots.size = 16 ∧ slots[digit.val]? = some (some child) ∧
      ∀ parentPath : List (Fin 16),
        parentPath ++ path.toList = (parentPath ++ [digit]) ++ (path.drop 1).toList := by
  let oldDigit := path.get ⟨0, oldNonempty⟩
  let newDigit := key.get ⟨pos, newNonempty⟩
  let raw := Rlp.encode (assembleInternalNode (some (.leaf (path.drop 1) (.bytes old))))
  let child := Node.leaf (path.drop 1) old ⟨raw, some (keccak256 raw)⟩
  have keepOld : Id.run (mkLeaf (m := Id) (path.drop 1) old) = child := by
    rw [mkLeaf_hash _ _ long]
    rfl
  have different : oldDigit.val ≠ newDigit.val := by
    intro equal
    have boundOld : prefixWindow path key pos < path.size := by omega
    have boundNew : prefixWindow path key pos < key.size - pos := by omega
    have disjoint := split_digits_distinct path key pos boundOld boundNew
    apply disjoint
    simpa only [differentHead, Nat.add_zero] using (Fin.ext equal : oldDigit = newDigit)
  have dropOld : path.toList = oldDigit :: (path.drop 1).toList := by
    simpa only [Nibbles.drop_zero, Nat.zero_add] using drop_split_nibble path 0 oldNonempty
  have dropNew : (key.drop pos).toList = newDigit :: (key.drop (pos + 1)).toList :=
    drop_split_nibble key pos newNonempty
  obtain ⟨newEnc, putNew⟩ := mkLeaf_id (key.drop (pos + 1)) value
  let newLeaf := Node.leaf (key.drop (pos + 1)) value newEnc
  let before := (Array.replicate 16 (none : Ref)).setIfInBounds oldDigit.val (some child)
  let slots := before.setIfInBounds newDigit.val (some newLeaf)
  obtain ⟨branchEnc, branchDone⟩ := freshBranch_id slots ByteArray.empty
  have sizeSlots : slots.size = 16 := by
    simp only [slots, before, Array.size_setIfInBounds, Array.size_replicate]
  have oldBound : oldDigit.val < slots.size := by
    simpa only [sizeSlots] using oldDigit.isLt
  have beforeBound : oldDigit.val < before.size := by
    simpa only [before, Array.size_setIfInBounds, Array.size_replicate] using oldDigit.isLt
  have held : slots[oldDigit.val]'oldBound = some child := by
    dsimp only [slots]
    rw [Array.getElem_setIfInBounds_ne beforeBound different.symm]
    simp only [before, Array.getElem_setIfInBounds_self]
  refine ⟨slots, branchEnc, ?_, sizeSlots, ?_, ?_⟩
  · have noMatch : ¬ (0 = path.size ∧ path.size = key.size - pos) := by omega
    rw [cursor, differentHead, ite_eq_right noMatch]
    simp only [Nat.add_zero, Nibbles.drop_zero, dropOld, dropNew, Nibbles.ofList_toList,
      id_bind_eq_run, keepOld, putNew]
    rw [branchDone, ite_eq_right (Nat.lt_irrefl _)]
  · exact (Array.getElem?_eq_getElem oldBound).trans (congrArg some held)
  · intro parentPath
    rw [List.append_assoc]
    exact congrArg (parentPath ++ ·) dropOld

/-- An extension split finishes with an extension over `path.take level` whose child is a fresh
branch. Here `level` is the length of the local common prefix, and the premises require that
`level` is positive, that the extension path has a digit after its digit at `level` and that the
remaining key has a digit at `level`. The branch slot selected by the path digit at `level` holds
a fresh extension with the remaining path suffix and the old child. That extension caches its wire
and, for a long wire, its digest. The last conjunct is a list identity: under any inherited path,
the common prefix, the old slot digit and the suffix recompose the old extension path. -/
private theorem cursor_extension_split_tracks_old_child
    (path key : Nibbles) (child : Node) (previous : Enc) (pos : Nat) (value : ByteArray)
    (shared : 0 < prefixWindow path key pos)
    (oldTail : prefixWindow path key pos + 1 < path.size)
    (newTail : prefixWindow path key pos < key.size - pos)
    (finish : Node → Id (Except TrieError Ref)) :
    let level := prefixWindow path key pos
    let digit := path.get ⟨level, by omega⟩
    let suffix := path.drop (level + 1)
    let raw :=
      Rlp.encode (.list [.bytes (nibbleListToCompact suffix false), childRef (some child)])
    let oldEnc : Enc := ⟨raw, if raw.size < 32 then none else some (keccak256 raw)⟩
    ∃ (slots : Array Ref) (branchEnc prefixEnc : Enc),
      cursor (m := Id) (some (.ext path child previous)) key pos value finish =
        finish (.ext (path.take level) (.branch slots ByteArray.empty branchEnc) prefixEnc) ∧
      slots.size = 16 ∧ slots[digit.val]? = some (some (.ext suffix child oldEnc)) ∧
      ∀ inherited : List (Fin 16),
        inherited ++ path.toList =
          ((inherited ++ (path.take level).toList) ++ [digit]) ++ suffix.toList := by
  let level := prefixWindow path key pos
  have withinOld : level < path.size := by omega
  have withinNew : pos + level < key.size := by omega
  let oldDigit := path.get ⟨level, withinOld⟩
  let newDigit := key.get ⟨pos + level, withinNew⟩
  let suffix := path.drop (level + 1)
  let raw := Rlp.encode (.list [.bytes (nibbleListToCompact suffix false), childRef (some child)])
  let oldEnc : Enc := ⟨raw, if raw.size < 32 then none else some (keccak256 raw)⟩
  have builtOld : Id.run (freshExt (m := Id) suffix child) = .ext suffix child oldEnc := by
    by_cases short : raw.size < 32
    · rw [freshExt, ite_eq_left short]
      simp only [oldEnc, short, ite_true]
      rfl
    · rw [freshExt, ite_eq_right short]
      simp only [oldEnc, short, ite_false]
      rfl
  have different : oldDigit.val ≠ newDigit.val :=
    fun equal ↦ split_digits_distinct path key pos withinOld newTail (Fin.ext equal)
  have oldEntries : (path.drop level).toList = oldDigit :: suffix.toList :=
    drop_split_nibble path level withinOld
  have newEntries : (key.drop (pos + level)).toList =
      newDigit :: (key.drop (pos + level + 1)).toList :=
    drop_split_nibble key (pos + level) withinNew
  have suffixNonempty : suffix.toList ≠ [] := by
    intro empty
    have size : suffix.size = 0 := by rw [← Nibbles.length_toList, empty]; rfl
    dsimp only [suffix] at size
    rw [Nibbles.size_drop] at size
    omega
  obtain ⟨newEnc, builtNew⟩ := mkLeaf_id (key.drop (pos + level + 1)) value
  let oldSide := Node.ext suffix child oldEnc
  let newSide := Node.leaf (key.drop (pos + level + 1)) value newEnc
  let before := (Array.replicate 16 (none : Ref)).setIfInBounds oldDigit.val (some oldSide)
  let slots := before.setIfInBounds newDigit.val (some newSide)
  obtain ⟨branchEnc, builtBranch⟩ := freshBranch_id slots ByteArray.empty
  obtain ⟨prefixEnc, builtPrefix⟩ :=
    freshExt_id (path.take level) (.branch slots ByteArray.empty branchEnc)
  have sizeSlots : slots.size = 16 := by
    simp only [slots, before, Array.size_setIfInBounds, Array.size_replicate]
  have bounded : oldDigit.val < slots.size := by
    simpa only [sizeSlots] using oldDigit.isLt
  have priorBounded : oldDigit.val < before.size := by
    simpa only [before, Array.size_setIfInBounds, Array.size_replicate] using oldDigit.isLt
  have remains : slots[oldDigit.val]'bounded = some oldSide := by
    dsimp only [slots]
    rw [Array.getElem_setIfInBounds_ne priorBounded different.symm]
    simp only [before, Array.getElem_setIfInBounds_self]
  refine ⟨slots, branchEnc, prefixEnc, ?_, sizeSlots, ?_, ?_⟩
  · rw [cursor, ite_eq_right (Nat.ne_of_lt withinOld)]
    rw [oldEntries, newEntries]
    cases carried : suffix.toList with
    | nil => exact False.elim (suffixNonempty carried)
    | cons first rest =>
      simp only [← carried, Nibbles.ofList_toList, id_bind_eq_run, builtOld, builtNew,
        ite_eq_left shared]
      change finish (Id.run (freshExt (m := Id) (path.take level)
        (Id.run (freshBranch (m := Id) slots ByteArray.empty)))) = _
      rw [builtBranch, builtPrefix]
  · exact (Array.getElem?_eq_getElem bounded).trans (congrArg some remains)
  · intro inherited
    have split : (path.take level).toList ++ (path.drop level).toList = path.toList := by
      simp only [Nibbles.toList_take, Nibbles.toList_drop, List.take_append_drop]
    calc
      inherited ++ path.toList =
          inherited ++ ((path.take level).toList ++ (path.drop level).toList) :=
        congrArg (inherited ++ ·) split.symm
      _ = ((inherited ++ (path.take level).toList) ++ [oldDigit]) ++ suffix.toList := by
        rw [oldEntries]
        simp only [List.append_assoc, List.singleton_append]

end STFSpec.Commit
