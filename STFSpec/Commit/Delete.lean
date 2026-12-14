/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/
import STFSpec.Commit.Branch

/-!
# Total bare partial-trie deletion

Library `EthCommit`. Pinned EELS
`src/ethereum/forks/amsterdam/incremental_mpt.py:673–821`.
Visited surviving nodes are strictly recompleted, including no-op nodes. Private
source-control metadata distinguishes clean same-origin returns from changes;
nominal structural or allocation equality never decides source changedness.
Off-path fields and caches remain intact. The independent List-wire/CPS reference
has the same complete action under plain Monad. Mutable source correspondence
requires the precise local observed-clean and embedding premises in the guidance.
Spec guidance: `STFSpec/informal/modules/EthCommit.md` C19/C24/C25/§7.0.10.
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

private structure ChangedResult where
  ref : Ref
  sameOrigin : Bool
  dirty : Bool

private def hasPresent (xs : Array Ref) : Bool := xs.any Option.isSome

private def collapseThen {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray)
    (k : ChangedResult → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  if v.size = 0 && hasPresent xs = false then
    pure (.error (.malformed (.occupancy 0)))
  else
    mkBranch xs v >>= fun result =>
      match result with
      | .error e => pure (.error e)
      | .ok ref => k ⟨ref, (match ref with | some (.branch ..) => true | _ => false),
          ref.isSome⟩

private def collapseReferenceThen {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : List Ref) (v : ByteArray)
    (k : ChangedResult → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  if v.size = 0 && xs.any Option.isSome = false then
    pure (.error (.malformed (.occupancy 0)))
  else
    mkBranch xs.toArray v >>= fun result =>
      match result with
      | .error e => pure (.error e)
      | .ok ref => k ⟨ref, (match ref with | some (.branch ..) => true | _ => false),
          ref.isSome⟩

private theorem collapseThen_eq_reference {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray)
    (k : ChangedResult → m (Except TrieError Ref)) :
    collapseThen xs v k = collapseReferenceThen xs.toList v k := by
  simp only [collapseThen, collapseReferenceThen, hasPresent, Array.any_toList,
    Array.toArray_toList]
  rfl

private theorem reached_zero_literal {m : Type → Type} [Monad m] [KeccakQuery m]
    (k : ChangedResult → m (Except TrieError Ref)) :
    collapseThen #[] ByteArray.empty k = pure (.error (.malformed (.occupancy 0))) := by
  simp [collapseThen, hasPresent]

private def digitAt (p : Nibbles) (i : Nat) : Fin 16 :=
  if hi : i < p.size then p.get ⟨i, hi⟩ else 0

private def scan (p key : Nibbles) (pos : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => digitAt p i == digitAt key (pos + i) && scan p key pos n (i + 1)

private theorem scan_true (p key : Nibbles) (pos n i : Nat) :
    scan p key pos n i = true ↔
      ∀ j, j < n → digitAt p (i + j) = digitAt key (pos + (i + j)) := by
  induction n generalizing i with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨hzero, hrest⟩ j hj
      cases j with
      | zero => simpa using hzero
      | succ j => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest j (by omega)
    · intro h
      constructor
      · simpa using h 0 (by omega)
      · intro j hj
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (by omega)

private def matchWindow (p key : Nibbles) (pos : Nat) : Bool :=
  decide (p.size ≤ key.size - pos) && scan p key pos p.size 0

private theorem matchWindow_true (p key : Nibbles) (pos : Nat) :
    matchWindow p key pos = true ↔ p = (key.drop pos).take p.size := by
  rw [matchWindow, Bool.and_eq_true, decide_eq_true_eq, scan_true]
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨hlen, hdigits⟩
    apply Nibbles.ext
    apply List.ext_getElem
    · simp only [Nibbles.length_toList, Nibbles.size_take, Nibbles.size_drop]
      omega
    · intro i hi hj
      have hp : i < p.size := by rwa [Nibbles.length_toList] at hi
      have hk : pos + i < key.size := by omega
      rw [Nibbles.getElem_toList _ _ hp, Nibbles.getElem_toList _ _
        (by rwa [Nibbles.length_toList] at hj), Nibbles.get_take, Nibbles.get_drop]
      simpa [digitAt, hp, hk] using hdigits i hp
  · intro he
    have hs := congrArg Nibbles.size he
    simp only [Nibbles.size_take, Nibbles.size_drop] at hs
    have hlen : p.size ≤ key.size - pos := by omega
    refine ⟨hlen, ?_⟩
    intro i hi
    have hk : pos + i < key.size := by omega
    have hd := congrArg (fun x => x.toList[i]?) he
    have hr : i < ((key.drop pos).take p.size).toList.length := by
      rw [Nibbles.length_toList, Nibbles.size_take, Nibbles.size_drop]
      omega
    rw [List.getElem?_eq_getElem (by rw [Nibbles.length_toList]; exact hi),
      List.getElem?_eq_getElem hr] at hd
    have hrsize : i < ((key.drop pos).take p.size).size := by
      rwa [Nibbles.length_toList] at hr
    rw [Nibbles.getElem_toList p i hi, Nibbles.getElem_toList _ i hrsize,
      Nibbles.get_take, Nibbles.get_drop] at hd
    simpa [digitAt, hi, hk] using Option.some.inj hd

private theorem leaf_matchWindow (p key : Nibbles) (pos : Nat) :
    (p.size = key.size - pos ∧ matchWindow p key pos = true) ↔ p = key.drop pos := by
  rw [matchWindow_true]
  constructor
  · rintro ⟨hs, he⟩
    rw [hs, ← Nibbles.size_drop key pos, Nibbles.take_size] at he
    exact he
  · intro he
    subst p
    refine ⟨Nibbles.size_drop _ _, ?_⟩
    exact (Nibbles.take_size _).symm

private theorem ext_smaller (p : Nibbles) (c : Node) (enc : Enc) :
    sizeOf (some c : Ref) < sizeOf (some (.ext p c enc) : Ref) := by
  simp only [Option.some.sizeOf_spec, Node.ext.sizeOf_spec]
  omega

private theorem branch_smaller (xs : Array Ref) (v : ByteArray) (enc : Enc)
    (i : Nat) (hi : i < xs.size) :
    sizeOf (xs[i]'hi) < sizeOf (some (.branch xs v enc) : Ref) := by
  have h := Array.sizeOf_getElem xs i hi
  simp only [Option.some.sizeOf_spec, Node.branch.sizeOf_spec]
  omega

private def extThen {m : Type → Type} [Monad m] [KeccakQuery m]
    (p : Nibbles) (r : ChangedResult)
    (k : ChangedResult → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match r.ref with
  | none => k ⟨none, false, false⟩
  | some (.hashed h) => pure (.error (.unresolved h))
  | some n@(.leaf ..) | some n@(.ext ..) =>
    mkExt p n >>= fun parent => k ⟨some parent, false, true⟩
  | some n@(.branch ..) =>
    freshExt p n >>= fun parent => k ⟨some parent, true, (!r.sameOrigin || r.dirty)⟩

private def branchThen {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray) (i : Nat) (hi : i < xs.size) (r : ChangedResult)
    (k : ChangedResult → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match r.ref with
  | some (.hashed h) => pure (.error (.unresolved h))
  | _ =>
    let changed := xs.set i r.ref (h := hi)
    if r.sameOrigin && !r.dirty then
      freshBranch changed v >>= fun parent => k ⟨some parent, true, false⟩
    else collapseThen changed v k

private def extReferenceThen (p : List (Fin 16)) (r : ChangedResult)
    (k : ChangedResult → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match r.ref with
  | none => k ⟨none, false, false⟩
  | some (.hashed h) => pure (.error (.unresolved h))
  | some n@(.leaf ..) | some n@(.ext ..) =>
    mkExt (Nibbles.ofList p) n >>= fun parent => k ⟨some parent, false, true⟩
  | some n@(.branch ..) =>
    freshExtReference p n >>= fun parent =>
      k ⟨some parent, true, (!r.sameOrigin || r.dirty)⟩

private def branchReferenceThen (xs : List Ref) (v : ByteArray) (i : Nat)
    (r : ChangedResult) (k : ChangedResult → m (Except TrieError Ref)) :
    m (Except TrieError Ref) :=
  match r.ref with
  | some (.hashed h) => pure (.error (.unresolved h))
  | _ =>
    let changed := xs.set i r.ref
    if r.sameOrigin && !r.dirty then
      freshBranchReference changed v >>= fun parent => k ⟨some parent, true, false⟩
    else collapseReferenceThen changed v k

private theorem extThen_eq_reference (p : Nibbles) (r : ChangedResult)
    (k : ChangedResult → m (Except TrieError Ref)) :
    extThen p r k = extReferenceThen p.toList r k := by
  cases hr : r.ref with
  | none => simp only [extThen, extReferenceThen, hr]
  | some node =>
    cases node <;> simp only [extThen, extReferenceThen, hr,
      Nibbles.ofList_toList, freshExt_eq_reference]

private theorem branchThen_eq_reference (xs : Array Ref) (v : ByteArray)
    (i : Nat) (hi : i < xs.size) (r : ChangedResult)
    (k : ChangedResult → m (Except TrieError Ref)) :
    branchThen xs v i hi r k = branchReferenceThen xs.toList v i r k := by
  cases hr : r.ref with
  | none =>
    simp only [branchThen, branchReferenceThen, hr, freshBranch_eq_reference,
      collapseThen_eq_reference, selected_set_model]
  | some node =>
    cases node <;> simp only [branchThen, branchReferenceThen, hr,
      freshBranch_eq_reference, collapseThen_eq_reference, selected_set_model]

private def cursor {m : Type → Type} [Monad m] [KeccakQuery m]
    (root : Ref) (key : Nibbles) (pos : Nat)
    (k : ChangedResult → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match root with
  | none => k ⟨none, true, false⟩
  | some (.hashed h) => pure (.error (.unresolved h))
  | some (.leaf p v _) =>
    if p.size = key.size - pos ∧ matchWindow p key pos = true then k ⟨none, false, false⟩
    else mkLeaf p v >>= fun n => k ⟨some n, true, false⟩
  | some (.ext p child _) =>
    if matchWindow p key pos then
      cursor (some child) key (pos + p.size) (fun r => extThen p r k)
    else freshExt p child >>= fun n => k ⟨some n, true, false⟩
  | some (.branch xs v _) =>
    if hp : pos < key.size then
      let i := (key.get ⟨pos, hp⟩).val
      if hi : i < xs.size then
        cursor (xs[i]'hi) key (pos + 1) (fun r => branchThen xs v i hi r k)
      else pure (.error (.malformed (.branchIndex i xs.size)))
    else
      if v.size = 0 then freshBranch xs v >>= fun n => k ⟨some n, true, false⟩
      else collapseThen xs ByteArray.empty k
termination_by sizeOf root
decreasing_by
  · exact ext_smaller _ _ _
  · exact branch_smaller _ _ _ _ _

private def reference {m : Type → Type} [Monad m] [KeccakQuery m]
    (root : Ref) (key : List (Fin 16))
    (k : ChangedResult → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match root with
  | none => k ⟨none, true, false⟩
  | some (.hashed h) => pure (.error (.unresolved h))
  | some (.leaf p v _) =>
    if p.toList = key then k ⟨none, false, false⟩
    else freshLeafReference p.toList v >>= fun n => k ⟨some n, true, false⟩
  | some (.ext p child _) =>
    if p.toList = key.take p.size then
      reference (some child) (key.drop p.size) (fun r => extReferenceThen p.toList r k)
    else freshExtReference p.toList child >>= fun n => k ⟨some n, true, false⟩
  | some (.branch xs v _) =>
    match key with
    | [] =>
      if v.size = 0 then freshBranchReference xs.toList v >>= fun n => k ⟨some n, true, false⟩
      else collapseReferenceThen xs.toList ByteArray.empty k
    | digit :: tail =>
      if hi : digit.val < xs.size then
        reference (xs[digit.val]'hi) tail (fun r => branchReferenceThen xs.toList v digit.val r k)
      else pure (.error (.malformed (.branchIndex digit.val xs.size)))
termination_by sizeOf root
decreasing_by
  · exact ext_smaller _ _ _
  · exact branch_smaller _ _ _ _ _

private theorem cursor_eq_reference (root : Ref) (key : Nibbles) (pos : Nat)
    (k : ChangedResult → m (Except TrieError Ref)) :
    cursor root key pos k = reference root (key.toList.drop pos) k := by
  cases root with
  | none => rw [cursor, reference]
  | some node =>
    cases node with
    | hashed h => rw [cursor, reference]
    | leaf p v enc =>
      rw [cursor, reference]
      have hc : (p = key.drop pos) ↔ p.toList = key.toList.drop pos := by
        rw [← Nibbles.toList_inj, Nibbles.toList_drop]
      simp only [leaf_matchWindow, hc, freshLeaf_eq_reference]
    | ext p child enc =>
      rw [cursor, reference]
      have hc : matchWindow p key pos = true ↔
          p.toList = (key.toList.drop pos).take p.size := by
        rw [matchWindow_true, ← Nibbles.toList_inj, Nibbles.toList_take,
          Nibbles.toList_drop]
      simp only [hc]
      split
      · rw [cursor_eq_reference, List.drop_drop]
        have hk : (fun r => extThen (m := m) p r k) =
            (fun r => extReferenceThen (m := m) p.toList r k) :=
          funext (fun r => extThen_eq_reference p r k)
        rw [hk]
      · rw [freshExt_eq_reference]
    | branch xs v enc =>
      rw [cursor]
      by_cases hp : pos < key.size
      · have hs : key.toList.drop pos = key.get ⟨pos, hp⟩ :: key.toList.drop (pos + 1) := by
          have hp' : pos < key.toList.length := by simpa [Nibbles.length_toList] using hp
          rw [List.drop_eq_getElem_cons hp', Nibbles.getElem_toList key pos hp]
        rw [hs, reference]
        simp only [hp, ↓reduceDIte]
        split
        · rename_i hi
          rw [cursor_eq_reference]
          have hk : (fun r => branchThen (m := m) xs v (key.get ⟨pos, hp⟩).val hi r k) =
              (fun r => branchReferenceThen (m := m) xs.toList v
                (key.get ⟨pos, hp⟩).val r k) :=
            funext (fun r => branchThen_eq_reference xs v (key.get ⟨pos, hp⟩).val hi r k)
          rw [hk]
        · rfl
      · have hs : key.toList.drop pos = [] := by
          apply List.drop_eq_nil_of_le
          rw [Nibbles.length_toList]
          omega
        rw [hs, reference]
        simp only [hp, ↓reduceDIte, freshBranch_eq_reference, collapseThen_eq_reference]
termination_by sizeOf root
decreasing_by
  · exact ext_smaller _ _ _
  · exact branch_smaller _ _ _ _ _

/-- Total deletion on all finite bare partial tries. Pinned EELS
`src/ethereum/forks/amsterdam/incremental_mpt.py:673–821`. -/
def delete {m : Type → Type} [Monad m] [KeccakQuery m]
    (root : Ref) (key : Nibbles) : m (Except TrieError Ref) :=
  cursor root key 0 (fun r => pure (.ok r.ref))

/-- A reached root missing selected slot fails before any query or completion. -/
theorem delete_branch_oob {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray) (enc : Enc) (key : Nibbles)
    (hkey : 0 < key.size) (hindex : xs.size ≤ (key.get ⟨0, hkey⟩).val) :
    delete (m := m) (some (.branch xs v enc)) key =
      pure (.error (.malformed (.branchIndex (key.get ⟨0, hkey⟩).val xs.size))) := by
  simp only [delete, cursor, hkey, ↓reduceDIte]
  simp only [show ¬ (key.get ⟨0, hkey⟩).val < xs.size from Nat.not_lt.mpr hindex,
    ↓reduceDIte]

/-- Clearing a nonempty terminal value in an empty actual array returns bare `occupancy 0`. -/
theorem delete_terminal_clear_empty {m : Type → Type} [Monad m]
    [KeccakQuery m] (v : ByteArray) (enc : Enc) (key : Nibbles)
    (hkey : key.size = 0) (hvalue : 0 < v.size) :
    delete (m := m) (some (.branch #[] v enc)) key =
      pure (.error (.malformed (.occupancy 0))) := by
  simp only [delete, cursor, hkey, Nat.lt_irrefl, ↓reduceDIte,
    show v.size ≠ 0 from Nat.ne_of_gt hvalue, ↓reduceIte]
  exact reached_zero_literal _

/-! ### Private source-control and literal-error guards

These observers stay with their private owner. Synthetic flag payloads are test
observations; they introduce no protocol error site or public metadata API.
-/
private structure Probe (α : Type) where
  value : α
  ticks : Nat
private instance : Monad Probe where
  pure a := ⟨a, 1⟩
  bind a k := let b := k a.value; ⟨b.value, 2 * a.ticks + b.ticks + 1⟩
private abbrev probeQuery : KeccakQuery Probe :=
  ⟨fun _ => ⟨Hash32.ofBytes32 (FixedBytes.ofNat 37), 5⟩⟩
private def probeClassify (r : ChangedResult) : Probe (Except TrieError Ref) :=
  pure (.error (.malformed (.branchIndex (if r.sameOrigin then 1 else 0)
    (if r.dirty then 1 else 0))))
private def probeFlags (r : Probe (Except TrieError Ref)) : List Nat :=
  match r.value with
  | .error (.malformed (.branchIndex a b)) => [a,b,r.ticks]
  | .error (.malformed (.occupancy n)) => [2,n,r.ticks]
  | .error (.unresolved _) => [3,r.ticks]
  | _ => []
private def probeEnc : Enc :=
  ⟨[255].toByteArray, some (Hash32.ofBytes32 (FixedBytes.ofNat 99))⟩
private def probeLeaf : Node :=
  .leaf (Nibbles.ofList [1]) [170].toByteArray probeEnc
#guard probeFlags (@cursor Probe inferInstance probeQuery none (Nibbles.ofList []) 0
  probeClassify) == [1,0,1]
#guard probeFlags (@cursor Probe inferInstance probeQuery (some probeLeaf)
  (Nibbles.ofList [1]) 0 probeClassify) == [0,0,1]
#guard probeFlags (@cursor Probe inferInstance probeQuery (some probeLeaf)
  (Nibbles.ofList [2]) 0 probeClassify) == [1,0,4]
#guard probeFlags (@cursor Probe inferInstance probeQuery
  (some (.ext (Nibbles.ofList []) probeLeaf probeEnc))
  (Nibbles.ofList [2]) 0 probeClassify) == [0,1,7]
#guard probeFlags (@cursor Probe inferInstance probeQuery
  (some (.branch #[some probeLeaf,none] ByteArray.empty probeEnc))
  (Nibbles.ofList [0,2]) 0 probeClassify) == [1,0,7]
#guard probeFlags (@cursor Probe inferInstance probeQuery
  (some (.branch #[some probeLeaf,none] [255].toByteArray probeEnc))
  (Nibbles.ofList [0,1]) 0 probeClassify) == [0,1,10]
#guard probeFlags (@cursor Probe inferInstance probeQuery
  (some (.branch #[some probeLeaf,some probeLeaf] [255].toByteArray probeEnc))
  (Nibbles.ofList [0,1]) 0 probeClassify) == [1,1,54]
#guard probeFlags (@collapseThen Probe inferInstance probeQuery #[] ByteArray.empty
  probeClassify) == [2,0,1]
#guard probeFlags (@collapseThen Probe inferInstance probeQuery
  ((Array.replicate 17 none).push (some (.hashed
    (Hash32.ofBytes32 (FixedBytes.ofNat 17))))) ByteArray.empty probeClassify) == [3,4]

/-- On `Id`, binding an action to a continuation applies the continuation to the value of the
action. -/
private theorem delete_id_bind {α β : Type} (action : Id α) (next : α → Id β) :
    action >>= next = next (Id.run action) := rfl

/-- On `Id`, `mkLeaf` returns a leaf with the supplied path and value and some encoding. -/
private theorem delete_leaf_shape (path : Nibbles) (value : ByteArray) :
    ∃ enc, Id.run (mkLeaf (m := Id) path value) = .leaf path value enc := by
  let wire := Rlp.encode (assembleInternalNode (some (.leaf path (.bytes value))))
  by_cases short : wire.size < 32
  · rw [mkLeaf, ite_eq_left short]
    exact ⟨_, rfl⟩
  · rw [mkLeaf, ite_eq_right short]
    exact ⟨_, rfl⟩

/-- On `Id`, `freshExt` returns an extension with the supplied path and child and some
encoding. -/
private theorem delete_ext_shape (path : Nibbles) (child : Node) :
    ∃ enc, Id.run (freshExt (m := Id) path child) = .ext path child enc := by
  let wire := Rlp.encode (.list [.bytes (nibbleListToCompact path false), childRef (some child)])
  by_cases short : wire.size < 32
  · rw [freshExt, ite_eq_left short]
    exact ⟨_, rfl⟩
  · rw [freshExt, ite_eq_right short]
    exact ⟨_, rfl⟩

/-- On `Id`, `freshBranch` returns a branch with the supplied slots and value and some
encoding. -/
private theorem delete_branch_shape (slots : Array Ref) (value : ByteArray) :
    ∃ enc, Id.run (freshBranch (m := Id) slots value) = .branch slots value enc := by
  let wire := Rlp.encode (branchItem slots value)
  by_cases short : wire.size < 32
  · rw [freshBranch, ite_eq_left short]
    exact ⟨_, rfl⟩
  · rw [freshBranch, ite_eq_right short]
    exact ⟨_, rfl⟩

/-- If `collapseThen` succeeds on `Id` with `out`, then its continuation `finish` returns
`.ok out` on some changed result. -/
private theorem collapse_reaches_continuation (slots : Array Ref) (terminal : ByteArray)
    (finish : ChangedResult → Id (Except TrieError Ref)) (out : Ref)
    (done : Id.run (collapseThen slots terminal finish) = .ok out) :
    ∃ result, finish result = .ok out := by
  rw [collapseThen] at done
  split at done
  · contradiction
  · simp only [delete_id_bind] at done
    cases answered : Id.run (mkBranch (m := Id) slots terminal) with
    | error error => rw [answered] at done; contradiction
    | ok ref =>
        rw [answered] at done
        exact ⟨_, done⟩

/-- If `extThen` succeeds on `Id` with `out`, then its continuation `finish` returns `.ok out` on
some changed result. -/
private theorem ext_reaches_continuation (path : Nibbles) (current : ChangedResult)
    (finish : ChangedResult → Id (Except TrieError Ref)) (out : Ref)
    (done : Id.run (extThen path current finish) = .ok out) :
    ∃ result, finish result = .ok out := by
  cases atRef : current.ref with
  | none =>
      simp only [extThen, atRef] at done
      exact ⟨_, done⟩
  | some node =>
    cases node with
    | hashed hash => simp only [extThen, atRef] at done; contradiction
    | leaf path wire enc =>
        simp only [extThen, atRef, delete_id_bind] at done
        exact ⟨_, done⟩
    | ext path child enc =>
        simp only [extThen, atRef, delete_id_bind] at done
        exact ⟨_, done⟩
    | branch slots terminal enc =>
        simp only [extThen, atRef, delete_id_bind] at done
        exact ⟨_, done⟩

/-- If `branchThen` succeeds on `Id` with `out`, then its continuation `finish` returns `.ok out`
on some changed result. -/
private theorem branch_reaches_continuation (slots : Array Ref) (terminal : ByteArray)
    (index : Nat) (bound : index < slots.size) (current : ChangedResult)
    (finish : ChangedResult → Id (Except TrieError Ref)) (out : Ref)
    (done : Id.run (branchThen slots terminal index bound current finish) = .ok out) :
    ∃ result, finish result = .ok out := by
  have carry (after : Array Ref)
      (reached : Id.run (if current.sameOrigin && !current.dirty then
        freshBranch (m := Id) after terminal >>= fun parent ↦ finish ⟨some parent, true, false⟩
        else collapseThen after terminal finish) = .ok out) :
      ∃ result, finish result = .ok out := by
    split at reached
    · simp only [delete_id_bind] at reached
      exact ⟨_, reached⟩
    · exact collapse_reaches_continuation after terminal finish out reached
  cases atRef : current.ref with
  | none =>
      rw [branchThen, atRef] at done
      exact carry _ done
  | some node =>
    cases node with
    | hashed hash => rw [branchThen, atRef] at done; contradiction
    | leaf path wire enc =>
        rw [branchThen, atRef] at done
        exact carry _ done
    | ext path child enc =>
        rw [branchThen, atRef] at done
        exact carry _ done
    | branch children value enc =>
        rw [branchThen, atRef] at done
        exact carry _ done

set_option maxHeartbeats 2400000 in
/-- If the deletion cursor succeeds on `Id` with `out`, then its final continuation `finish`
returns `.ok out` on some changed result. At each extension or branch level, the cursor passes
the result of the recursive call to `extThen` or `branchThen`, and these steps reach `finish`. -/
private theorem cursor_reaches_continuation (root : Ref) (key : Nibbles) (pos : Nat)
    (finish : ChangedResult → Id (Except TrieError Ref)) (out : Ref)
    (done : Id.run (cursor root key pos finish) = .ok out) :
    ∃ result, finish result = .ok out := by
  cases atRoot : root with
  | none =>
      rw [atRoot, cursor] at done
      exact ⟨_, done⟩
  | some node =>
    cases atNode : node with
    | hashed hash => rw [atRoot, atNode, cursor] at done; contradiction
    | leaf path wire enc =>
        rw [atRoot, atNode, cursor] at done
        split at done
        · exact ⟨_, done⟩
        · simp only [delete_id_bind] at done
          exact ⟨_, done⟩
    | ext path child enc =>
        rw [atRoot, atNode, cursor] at done
        split at done
        · obtain ⟨result, reached⟩ :=
            cursor_reaches_continuation (some child) key (pos + path.size) _ out done
          exact ext_reaches_continuation path result finish out reached
        · simp only [delete_id_bind] at done
          exact ⟨_, done⟩
    | branch slots terminal enc =>
        rw [atRoot, atNode, cursor] at done
        by_cases more : pos < key.size
        · rw [dite_eq_left more] at done
          let index := (key.get ⟨pos, more⟩).val
          by_cases bound : index < slots.size
          · rw [dite_eq_left bound] at done
            obtain ⟨result, reached⟩ :=
              cursor_reaches_continuation (slots[index]'bound) key (pos + 1) _ out done
            exact branch_reaches_continuation slots terminal index bound result finish out reached
          · rw [dite_eq_right bound] at done
            contradiction
        · rw [dite_eq_right more] at done
          split at done
          · simp only [delete_id_bind] at done
            exact ⟨_, done⟩
          · exact collapse_reaches_continuation slots ByteArray.empty finish out done
termination_by sizeOf root
decreasing_by
  · rw [atRoot, atNode]
    exact ext_smaller _ _ _
  · rw [atRoot, atNode]
    exact branch_smaller _ _ _ _ _

/-- If `path` is a prefix of both `deleted` and `retained` and the two keys differ, then their
suffixes after `path` differ. -/
private theorem delete_suffix_distinct_of_prefix (path deleted retained : Nibbles)
    (selected : path = deleted.take path.size) (observed : path = retained.take path.size)
    (different : retained ≠ deleted) : retained.drop path.size ≠ deleted.drop path.size := by
  intro tails
  apply different
  apply Nibbles.ext
  have headEq := congrArg Nibbles.toList (observed.symm.trans selected)
  have tailEq := congrArg Nibbles.toList tails
  rw [Nibbles.toList_take, Nibbles.toList_take] at headEq
  rw [Nibbles.toList_drop, Nibbles.toList_drop] at tailEq
  calc
    retained.toList = retained.toList.take path.size ++ retained.toList.drop path.size :=
      (List.take_append_drop _ _).symm
    _ = deleted.toList.take path.size ++ deleted.toList.drop path.size := by rw [headEq, tailEq]
    _ = deleted.toList := List.take_append_drop _ _

/-- If two nonempty keys differ and have the same first digit, then they still differ after
`drop 1`. -/
private theorem delete_suffix_distinct_of_head (selected retained : Nibbles)
    (selectedMore : 0 < selected.size) (retainedMore : 0 < retained.size)
    (same : retained.get ⟨0, retainedMore⟩ = selected.get ⟨0, selectedMore⟩)
    (different : retained ≠ selected) : retained.drop 1 ≠ selected.drop 1 := by
  intro tails
  apply different
  apply Nibbles.ext
  have pieces (key : Nibbles) (more : 0 < key.size) :
      key.toList = key.get ⟨0, more⟩ :: (key.drop 1).toList := by
    rw [Nibbles.toList_drop, ← Nibbles.getElem_toList key 0 more]
    exact (List.getElem_cons_drop (as := key.toList) (i := 0)
      (by rw [Nibbles.length_toList]; exact more)).symm
  rw [pieces retained retainedMore, pieces selected selectedMore, same, tails]

/-- Two keys of size zero are equal. -/
private theorem delete_both_empty_equal (left right : Nibbles) (hl : left.size = 0)
    (hr : right.size = 0) :
    left = right := by
  apply Nibbles.ext
  have leftEmpty : left.toList = [] :=
    List.eq_nil_iff_length_eq_zero.mpr (by rw [Nibbles.length_toList, hl])
  have rightEmpty : right.toList = [] :=
    List.eq_nil_iff_length_eq_zero.mpr (by rw [Nibbles.length_toList, hr])
  exact leftEmpty.trans rightEmpty.symm

/-- If `path` is a prefix of `retained` and `suffix` is the rest of `retained`, then prepending
`path` to the leaf with path `suffix` by `mkExt` on `Id` gives a node that holds the leaf value
at `retained`. -/
private theorem prepend_completed_leaf_preserves (path suffix retained : Nibbles)
    (value : ByteArray) (enc : Enc)
    (prefixMatches : path = retained.take path.size)
    (suffixMatches : suffix = retained.drop path.size) :
    lookup (some (Id.run (mkExt (m := Id) path (.leaf suffix value enc)))) retained =
      .ok (some value) := by
  let joined := Nibbles.ofList (path.toList ++ suffix.toList)
  have exactPath : joined = retained := by
    apply Nibbles.ext
    have headEq := congrArg Nibbles.toList prefixMatches
    have tailEq := congrArg Nibbles.toList suffixMatches
    rw [Nibbles.toList_take] at headEq
    rw [Nibbles.toList_drop] at tailEq
    dsimp only [joined]
    rw [Nibbles.toList_ofList, headEq, tailEq, List.take_append_drop]
  obtain ⟨parentEnc, formed⟩ := delete_leaf_shape joined value
  have actual :
      Id.run (mkExt (m := Id) path (.leaf suffix value enc)) = .leaf joined value parentEnc := by
    rw [mkExt_leaf]
    exact formed
  rw [actual, lookup_leaf, ite_eq_left exactPath]

/-- If `path` is a prefix of `retained`, `suffix` is a prefix of the rest of `retained`, and
`child` holds `wire` at the part of `retained` after both, then prepending `path` to the extension
with path `suffix` and child `child` by `mkExt` on `Id` gives a node that holds `wire` at
`retained`. -/
private theorem prepend_spliced_extension_preserves (path suffix retained : Nibbles) (child : Node)
    (wire : ByteArray) (enc : Enc)
    (prefixMatches : path = retained.take path.size)
    (suffixMatches : suffix = (retained.drop path.size).take suffix.size)
    (present :
      lookup (some child) ((retained.drop path.size).drop suffix.size) = .ok (some wire)) :
    lookup (some (Id.run (mkExt (m := Id) path (.ext suffix child enc)))) retained =
      .ok (some wire) := by
  let joined := Nibbles.ofList (path.toList ++ suffix.toList)
  have size : joined.size = path.size + suffix.size := by
    dsimp only [joined]
    rw [Nibbles.size_ofList, List.length_append, Nibbles.length_toList, Nibbles.length_toList]
  have joinedMatches : joined = retained.take joined.size := by
    apply Nibbles.ext
    have headEq := congrArg Nibbles.toList prefixMatches
    have tailEq := congrArg Nibbles.toList suffixMatches
    rw [Nibbles.toList_take] at headEq
    rw [Nibbles.toList_take, Nibbles.toList_drop] at tailEq
    rw [Nibbles.toList_take, size, List.take_add]
    dsimp only [joined]
    rw [Nibbles.toList_ofList, headEq, tailEq]
  let raw := Rlp.encode (assembleInternalNode (some (.extension joined (childRef (some child)))))
  have actual :
      ∃ newEnc,
        Id.run (mkExt (m := Id) path (.ext suffix child enc)) = .ext joined child newEnc := by
    rw [mkExt_ext]
    by_cases short : raw.size < 32
    · rw [ite_eq_left short]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right short]
      exact ⟨_, rfl⟩
  obtain ⟨newEnc, formed⟩ := actual
  rw [formed, lookup_ext, ite_eq_left joinedMatches, size, ← Nibbles.drop_drop]
  exact present

/-- If `path` is a prefix of `retained`, the reference of `current` holds `wire` at the rest of
`retained`, and `extThen` succeeds on `Id` with `out`, then `finish` returns `.ok out` on a
changed result whose reference holds `wire` at `retained`. -/
private theorem ext_then_preserves_present (path retained : Nibbles) (current : ChangedResult)
    (wire : ByteArray) (finish : ChangedResult → Id (Except TrieError Ref)) (out : Ref)
    (prefixMatches : path = retained.take path.size)
    (present : lookup current.ref (retained.drop path.size) = .ok (some wire))
    (done : Id.run (extThen path current finish) = .ok out) :
    ∃ result, finish result = .ok out ∧ lookup result.ref retained = .ok (some wire) := by
  cases atRef : current.ref with
  | none => rw [atRef, lookup_none] at present; cases Except.ok.inj present
  | some node =>
    cases node with
    | hashed hash => rw [atRef, lookup_hashed] at present; contradiction
    | leaf suffix value enc =>
        rw [atRef, lookup_leaf] at present
        by_cases same : suffix = retained.drop path.size
        · rw [ite_eq_left same] at present
          rw [← Option.some.inj (Except.ok.inj present)]
          simp only [extThen, atRef, delete_id_bind] at done
          refine ⟨⟨some (Id.run (mkExt (m := Id) path (.leaf suffix value enc))), false, true⟩,
            done, ?_⟩
          exact prepend_completed_leaf_preserves path suffix retained value enc prefixMatches same
        · rw [ite_eq_right same] at present
          cases Except.ok.inj present
    | ext suffix child enc =>
        rw [atRef, lookup_ext] at present
        by_cases matched : suffix = (retained.drop path.size).take suffix.size
        · rw [ite_eq_left matched] at present
          simp only [extThen, atRef, delete_id_bind] at done
          refine ⟨⟨some (Id.run (mkExt (m := Id) path (.ext suffix child enc))), false, true⟩,
            done, ?_⟩
          exact prepend_spliced_extension_preserves path suffix retained child wire enc
            prefixMatches matched present
        · rw [ite_eq_right matched] at present
          cases Except.ok.inj present
    | branch slots terminal enc =>
        let branch := Node.branch slots terminal enc
        obtain ⟨newEnc, formed⟩ := delete_ext_shape path branch
        rw [atRef] at present
        simp only [extThen, atRef, delete_id_bind] at done
        change finish ⟨some (Id.run (freshExt (m := Id) path branch)), true,
          !current.sameOrigin || current.dirty⟩ = _ at done
        rw [formed] at done
        refine
          ⟨⟨some (.ext path branch newEnc), true, !current.sameOrigin || current.dirty⟩, done, ?_⟩
        change lookup (some (.ext path branch newEnc)) retained = _
        rw [lookup_ext, ite_eq_left prefixMatches]
        exact present

/-- If the slot that the first digit of the nonempty `retained` selects holds `wire` at
`retained.drop 1` and `collapseThen` on the slots succeeds on `Id` with `out`, then `finish`
returns `.ok out` on a changed result whose reference holds `wire` at `retained`. -/
private theorem collapse_then_preserves_present (slots : Array Ref)
    (terminal wire : ByteArray) (retained : Nibbles) (more : 0 < retained.size)
    (bound : (retained.get ⟨0, more⟩).val < slots.size)
    (finish : ChangedResult → Id (Except TrieError Ref)) (out : Ref)
    (present :
      lookup (slots[(retained.get ⟨0, more⟩).val]'bound) (retained.drop 1) = .ok (some wire))
    (done : Id.run (collapseThen slots terminal finish) = .ok out) :
    ∃ result, finish result = .ok out ∧ lookup result.ref retained = .ok (some wire) := by
  rw [collapseThen] at done
  split at done
  · contradiction
  · simp only [delete_id_bind] at done
    cases answered : Id.run (mkBranch (m := Id) slots terminal) with
    | error error => rw [answered] at done; contradiction
    | ok ref =>
        rw [answered] at done
        let branchFlag : Ref → Bool := fun subject ↦ match subject with
          | some (.branch ..) => true
          | _ => false
        change finish ⟨ref, branchFlag ref, ref.isSome⟩ = .ok out at done
        exact ⟨⟨ref, branchFlag ref, ref.isSome⟩, done,
          mkBranch_observes_selected_present slots terminal retained more bound wire present ref
            answered⟩

/-- Let slot `index` take the reference of `current`. If the slot that the first digit of the
nonempty `retained` then selects holds `wire` at `retained.drop 1` and `branchThen` succeeds on
`Id` with `out`, then `finish` returns `.ok out` on a changed result whose reference holds `wire`
at `retained`. -/
private theorem branch_then_preserves_present (slots : Array Ref)
    (terminal wire : ByteArray) (index : Nat) (bound : index < slots.size)
    (current : ChangedResult)
    (retained : Nibbles) (more : 0 < retained.size)
    (observed : (retained.get ⟨0, more⟩).val < (slots.set index current.ref bound).size)
    (finish : ChangedResult → Id (Except TrieError Ref)) (out : Ref)
    (present : lookup ((slots.set index current.ref bound)[(retained.get ⟨0, more⟩).val]'observed)
      (retained.drop 1) = .ok (some wire))
    (done : Id.run (branchThen slots terminal index bound current finish) = .ok out) :
    ∃ result, finish result = .ok out ∧ lookup result.ref retained = .ok (some wire) := by
  have carry (after : Array Ref) (atSlot : (retained.get ⟨0, more⟩).val < after.size)
      (found :
        lookup (after[(retained.get ⟨0, more⟩).val]'atSlot) (retained.drop 1) = .ok (some wire))
      (reached : Id.run (if current.sameOrigin && !current.dirty then
        freshBranch (m := Id) after terminal >>= fun parent ↦ finish ⟨some parent, true, false⟩
        else collapseThen after terminal finish) = .ok out) :
      ∃ result, finish result = .ok out ∧ lookup result.ref retained = .ok (some wire) := by
    split at reached
    · obtain ⟨newEnc, formed⟩ := delete_branch_shape after terminal
      simp only [delete_id_bind, formed] at reached
      refine ⟨⟨some (.branch after terminal newEnc), true, false⟩, reached, ?_⟩
      change lookup (some (.branch after terminal newEnc)) retained = _
      rwa [lookup_branch_index _ _ _ _ more atSlot]
    · exact collapse_then_preserves_present after terminal wire retained more atSlot finish out
        found reached
  rcases current with ⟨stored, origin, dirty⟩
  cases stored with
  | none => exact carry _ _ present (by simpa only [branchThen] using done)
  | some node =>
    cases node with
    | hashed hash => simp only [branchThen] at done; contradiction
    | leaf path value enc => exact carry _ _ present (by simpa only [branchThen] using done)
    | ext path child enc => exact carry _ _ present (by simpa only [branchThen] using done)
    | branch children value enc => exact carry _ _ present (by simpa only [branchThen] using done)

set_option maxHeartbeats 2400000 in
/-- Suppose that `root` holds `wire` at `retained` and that `retained` has the size of the
remaining deleted key `key.drop pos` but differs from it. If the deletion cursor succeeds on `Id`
with `out`, then its final continuation `finish` returns `.ok out` on a changed result whose
reference holds `wire` at `retained`. Each recursive call keeps the two keys at equal sizes and
distinct. -/
private theorem delete_cursor_retains_present (root : Ref)
    (key : Nibbles) (pos : Nat) (retained : Nibbles) (wire : ByteArray)
    (finish : ChangedResult → Id (Except TrieError Ref)) (out : Ref)
    (sameWidth : retained.size = (key.drop pos).size) (different : retained ≠ key.drop pos)
    (present : lookup root retained = .ok (some wire))
    (done : Id.run (cursor root key pos finish) = .ok out) :
    ∃ result, finish result = .ok out ∧ lookup result.ref retained = .ok (some wire) := by
  cases atRoot : root with
  | none => rw [atRoot, lookup_none] at present; cases Except.ok.inj present
  | some node =>
    cases atNode : node with
    | hashed hash => rw [atRoot, atNode, lookup_hashed] at present; contradiction
    | leaf path value enc =>
        rw [atRoot, atNode, lookup_leaf] at present
        rw [atRoot, atNode, cursor] at done
        by_cases leafMatches : path = retained
        · rw [ite_eq_left leafMatches] at present
          have noHit : path ≠ key.drop pos := fun hit ↦ different (leafMatches.symm.trans hit)
          have misses : ¬ (path.size = key.size - pos ∧ matchWindow path key pos = true) :=
            fun hit ↦ noHit ((leaf_matchWindow path key pos).mp hit)
          rw [ite_eq_right misses, delete_id_bind] at done
          obtain ⟨newEnc, rebuilt⟩ := delete_leaf_shape path value
          rw [rebuilt] at done
          refine ⟨⟨some (.leaf path value newEnc), true, false⟩, done, ?_⟩
          change lookup (some (.leaf path value newEnc)) retained = _
          rwa [lookup_leaf, ite_eq_left leafMatches]
        · rw [ite_eq_right leafMatches] at present
          cases Except.ok.inj present
    | ext path child enc =>
        rw [atRoot, atNode, lookup_ext] at present
        rw [atRoot, atNode, cursor] at done
        by_cases retainedPrefix : path = retained.take path.size
        · rw [ite_eq_left retainedPrefix] at present
          by_cases selectedPrefix : path = (key.drop pos).take path.size
          · rw [ite_eq_left ((matchWindow_true path key pos).mpr selectedPrefix)] at done
            have suffixWidth :
                (retained.drop path.size).size = (key.drop (pos + path.size)).size := by
              rw [← Nibbles.drop_drop, Nibbles.size_drop, Nibbles.size_drop, sameWidth]
            have suffixDistinct : retained.drop path.size ≠ key.drop (pos + path.size) := by
              rw [← Nibbles.drop_drop]
              exact delete_suffix_distinct_of_prefix path (key.drop pos) retained selectedPrefix
                retainedPrefix different
            obtain ⟨result, reached, found⟩ :=
              delete_cursor_retains_present (some child) key (pos + path.size)
                (retained.drop path.size) wire _ out suffixWidth suffixDistinct present done
            exact ext_then_preserves_present path retained result wire finish out retainedPrefix
              found reached
          · have misses : matchWindow path key pos ≠ true :=
              fun hit ↦ selectedPrefix ((matchWindow_true path key pos).mp hit)
            rw [ite_eq_right misses, delete_id_bind] at done
            obtain ⟨newEnc, rebuilt⟩ := delete_ext_shape path child
            rw [rebuilt] at done
            refine ⟨⟨some (.ext path child newEnc), true, false⟩, done, ?_⟩
            change lookup (some (.ext path child newEnc)) retained = _
            rwa [lookup_ext, ite_eq_left retainedPrefix]
        · rw [ite_eq_right retainedPrefix] at present
          cases Except.ok.inj present
    | branch slots terminal enc =>
        rw [atRoot, atNode] at present done
        have retainedMore : 0 < retained.size := by
          by_cases positive : 0 < retained.size
          · exact positive
          · have empty := Nat.eq_zero_of_not_pos positive
            exact False.elim (different
              (delete_both_empty_equal retained (key.drop pos) empty (sameWidth ▸ empty)))
        have droppedMore : 0 < (key.drop pos).size := sameWidth ▸ retainedMore
        have selectedMore : pos < key.size := by rw [Nibbles.size_drop] at droppedMore; omega
        let chosen := (key.get ⟨pos, selectedMore⟩).val
        let observed := (retained.get ⟨0, retainedMore⟩).val
        have observedBound : observed < slots.size := by
          by_cases bound : observed < slots.size
          · exact bound
          · rw [lookup_branch_oob slots terminal enc retained retainedMore
              (Nat.le_of_not_gt bound)] at present
            contradiction
        rw [lookup_branch_index slots terminal enc retained retainedMore observedBound] at present
        rw [cursor, dite_eq_left selectedMore] at done
        by_cases chosenBound : chosen < slots.size
        · rw [dite_eq_left chosenBound] at done
          by_cases sameIndex : chosen = observed
          · have sameSlot : slots[observed]'observedBound = slots[chosen]'chosenBound :=
              congrArg (fun i : Fin slots.size ↦ slots[i.val]'i.isLt)
                (Fin.ext sameIndex.symm :
                  (⟨observed, observedBound⟩ : Fin slots.size) = ⟨chosen, chosenBound⟩)
            rw [sameSlot] at present
            have suffixWidth : (retained.drop 1).size = (key.drop (pos + 1)).size := by
              rw [← Nibbles.drop_drop, Nibbles.size_drop, Nibbles.size_drop, sameWidth]
            have sameHead :
                retained.get ⟨0, retainedMore⟩ = (key.drop pos).get ⟨0, droppedMore⟩ := by
              apply Fin.ext
              simpa only [Nibbles.get_drop, Nat.add_zero] using sameIndex.symm
            have suffixDistinct : retained.drop 1 ≠ key.drop (pos + 1) := by
              rw [← Nibbles.drop_drop]
              exact delete_suffix_distinct_of_head (key.drop pos) retained droppedMore retainedMore
                sameHead different
            obtain ⟨result, reached, found⟩ :=
              delete_cursor_retains_present (slots[chosen]'chosenBound) key (pos + 1)
                (retained.drop 1) wire _ out suffixWidth suffixDistinct present done
            have atSlot : observed < (slots.set chosen result.ref chosenBound).size := by
              simpa only [Array.size_set] using observedBound
            have preserved :
                lookup ((slots.set chosen result.ref chosenBound)[observed]'atSlot)
                  (retained.drop 1) = .ok (some wire) := by
              simpa only [Array.getElem_set, sameIndex, ite_true] using found
            exact branch_then_preserves_present slots terminal wire chosen chosenBound result
              retained retainedMore atSlot finish out preserved reached
          · obtain ⟨result, reached⟩ :=
              cursor_reaches_continuation (slots[chosen]'chosenBound) key (pos + 1) _ out done
            have atSlot : observed < (slots.set chosen result.ref chosenBound).size := by
              simpa only [Array.size_set] using observedBound
            have preserved :
                lookup ((slots.set chosen result.ref chosenBound)[observed]'atSlot)
                  (retained.drop 1) = .ok (some wire) := by
              rwa [Array.getElem_set_ne chosenBound observedBound sameIndex]
            exact branch_then_preserves_present slots terminal wire chosen chosenBound result
              retained retainedMore atSlot finish out preserved reached
        · rw [dite_eq_right chosenBound] at done
          contradiction
termination_by sizeOf root
decreasing_by
  all_goals rw [atRoot, atNode]
  all_goals first | exact ext_smaller _ _ _ | exact branch_smaller _ _ _ _ _

/-- If `root` holds `wire` at `retained`, `retained` has the size of `deleted` but differs from
it, and `delete` of `deleted` succeeds on `Id` with `out`, then `out` holds `wire` at
`retained`. -/
private theorem successful_delete_keeps_distinct_present
    (root out : Ref) (deleted retained : Nibbles) (wire : ByteArray)
    (sameWidth : retained.size = deleted.size) (different : retained ≠ deleted)
    (present : lookup root retained = .ok (some wire))
    (done : Id.run (delete (m := Id) root deleted) = .ok out) :
    lookup out retained = .ok (some wire) := by
  rw [delete] at done
  obtain ⟨result, reached, found⟩ :=
    delete_cursor_retains_present root deleted 0 retained wire _ out
      (by simpa only [Nibbles.drop_zero] using sameWidth)
      (by simpa only [Nibbles.drop_zero] using different) present done
  have same : result.ref = out := Except.ok.inj reached
  rwa [← same]

end STFSpec.Commit
