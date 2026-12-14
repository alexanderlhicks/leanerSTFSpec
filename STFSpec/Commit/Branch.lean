/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Commit.Extension
import STFSpec.Commit.TrieError
import STFSpec.Commit.Lookup

/-!
# Completed reached-branch collapse

Library `EthCommit`. Pinned EELS `incremental_mpt.py:243–257,319–349,780–821`.
All finite bare slots are admitted. A sole empty-terminal survivor is witnessed
before its index is classified; fresh outputs receive strict own completion.
The private clean supplied-cache realization is a local source correspondence
choice, not arbitrary mutable dirty/history refinement. Source immediate collapse
and later completed cache erasure are separate comparison stages (B15/Q33/Q60).
Private ordinary Array/List/wire/action equalities require only Monad.
Spec guidance: `STFSpec/informal/modules/EthCommit.md`.
-/

namespace STFSpec.Commit
open STFSpec.Base STFSpec.Codec STFSpec.Hash
universe u
variable {α : Type u}

private inductive Census (α : Type u) where
  | zero
  | sole (index : Nat) (child : α)
  | multiple

private def enumeratePresentFrom (start : Nat) : List (Option α) → List (Nat × α)
  | [] => []
  | none :: xs => enumeratePresentFrom (start + 1) xs
  | some a :: xs => (start, a) :: enumeratePresentFrom (start + 1) xs

private def classify : List (Nat × α) → Census α
  | [] => .zero
  | [(i, a)] => .sole i a
  | _ :: _ :: _ => .multiple

private def join : Census α → Census α → Census α
  | .zero, b => b
  | a, .zero => a
  | _, _ => .multiple

private theorem join_assoc (a b c : Census α) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem classify_cons (p : Nat × α) (xs : List (Nat × α)) :
    classify (p :: xs) = join (.sole p.1 p.2) (classify xs) := by
  cases xs with
  | nil => rfl
  | cons q xs => cases xs <;> rfl

private def step (s : Nat × Census α) (v : Option α) : Nat × Census α :=
  (s.1 + 1, match v with
    | none => s.2
    | some a => join s.2 (.sole s.1 a))

private def scan (xs : Array (Option α)) : Census α := (xs.foldl step (0, .zero)).2
private def censusReference (xs : Array (Option α)) : Census α :=
  classify (enumeratePresentFrom 0 xs.toList)

private theorem fold_eq (xs : List (Option α)) (i : Nat) (c : Census α) :
    (xs.foldl step (i, c)).2 = join c (classify (enumeratePresentFrom i xs)) := by
  induction xs generalizing i c with
  | nil => cases c <;> rfl
  | cons x xs ih =>
    cases x with
    | none => simpa [List.foldl_cons, step, enumeratePresentFrom] using ih (i + 1) c
    | some a =>
      simpa [List.foldl_cons, step, enumeratePresentFrom, classify_cons, join_assoc]
        using ih (i + 1) (join c (.sole i a))

private theorem scan_eq_reference (xs : Array (Option α)) : scan xs = censusReference xs := by
  unfold scan censusReference
  rw [← Array.foldl_toList]
  simpa [join] using fold_eq xs.toList 0 .zero

private theorem classify_sole_mem (xs : List (Nat × α)) (i : Nat) (a : α)
    (h : classify xs = .sole i a) : (i, a) ∈ xs := by
  cases xs with
  | nil => cases h
  | cons p xs =>
    cases xs with
    | nil =>
      simp only [classify, Census.sole.injEq] at h
      rcases p with ⟨j,b⟩
      rcases h with ⟨rfl,rfl⟩
      exact List.mem_cons_self
    | cons q xs => cases h

private theorem enumerate_mem (xs : List (Option α)) (start i : Nat) (a : α)
    (h : (i,a) ∈ enumeratePresentFrom start xs) :
    ∃ j, ∃ hj : j < xs.length, i = start + j ∧ xs[j] = some a := by
  induction xs generalizing start with
  | nil => simp [enumeratePresentFrom] at h
  | cons x xs ih =>
    cases x with
    | none =>
      obtain ⟨j,hj,hi,ha⟩ := ih (start + 1) (by simpa [enumeratePresentFrom] using h)
      refine ⟨j+1, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · omega
      · simpa using ha
    | some b =>
      simp only [enumeratePresentFrom, List.mem_cons, Prod.mk.injEq] at h
      rcases h with h | h
      · rcases h with ⟨rfl,rfl⟩
        exact ⟨0, by simp, by simp, by simp⟩
      · obtain ⟨j,hj,hi,ha⟩ := ih (start + 1) h
        refine ⟨j+1, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · omega
        · simpa using ha

private theorem scan_sole (xs : Array (Option α)) (i : Nat) (a : α)
    (h : scan xs = .sole i a) : ∃ hi : i < xs.size, xs[i] = some a := by
  rw [scan_eq_reference] at h
  have hm := classify_sole_mem (enumeratePresentFrom 0 xs.toList) i a h
  obtain ⟨j,hj,hi,ha⟩ := enumerate_mem xs.toList 0 i a hm
  have hij : i = j := by simpa using hi
  subst j
  have hs : i < xs.size := by simpa using hj
  exact ⟨hs, by simpa using ha⟩

private def branchItem (xs : Array Ref) (v : ByteArray) : RlpItem :=
  .list (List.ofFn (fun i : Fin xs.size => childRef xs[i]) ++ [.bytes v])
private def branchItemReference (xs : List Ref) (v : ByteArray) : RlpItem :=
  .list (xs.map childRef ++ [.bytes v])

private theorem indexed_map (xs : Array Ref) :
    List.ofFn (fun i : Fin xs.size => childRef xs[i]) = xs.toList.map childRef := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem branchItem_eq (xs : Array Ref) (v : ByteArray) :
    branchItem xs v = branchItemReference xs.toList v := by
  rw [branchItem, branchItemReference, indexed_map]

private def currentRootItem : Node → RlpItem
  | .leaf p v _ => .list [.bytes (nibbleListToCompact p true), .bytes v]
  | .ext p c _ => .list [.bytes (nibbleListToCompact p false), childRef (some c)]
  | .branch xs v _ => branchItem xs v
  | .hashed h => .bytes h.toBytes.toByteArray

private def currentRootItemReference : Node → RlpItem
  | .leaf p v _ => .list [.bytes (nibbleListToCompactModel p.toList true).toByteArray, .bytes v]
  | .ext p c _ => .list [.bytes (nibbleListToCompactModel p.toList false).toByteArray,
      childRef (some c)]
  | .branch xs v _ => branchItemReference xs.toList v
  | .hashed h => .bytes h.toBytes.toByteArray

private theorem compact_model (p : Nibbles) (leaf : Bool) :
    nibbleListToCompact p leaf = (nibbleListToCompactModel p.toList leaf).toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa only [List.toList_data_toByteArray] using nibbleListToCompact_eq_model p leaf

private theorem currentRootItem_eq (n : Node) :
    currentRootItem n = currentRootItemReference n := by
  cases n <;> simp only [currentRootItem, currentRootItemReference, compact_model, branchItem_eq]

private def replaceTopEnc : Node → Enc → Node
  | .leaf p v _, enc => .leaf p v enc
  | .ext p c _, enc => .ext p c enc
  | .branch xs v _, enc => .branch xs v enc
  | .hashed h, _ => .hashed h

private structure Witnessed where
  survivor : Node
  raw : ByteArray
  computedHash? : Option Hash32
  entries : List (Hash32 × ByteArray)

private def insertFirst (es : List (Hash32 × ByteArray)) (h : Hash32) (raw : ByteArray) :
    List (Hash32 × ByteArray) :=
  if es.any (fun e => decide (e.1 = h)) then es else es ++ [(h, raw)]

private theorem insertFirst_present (es : List (Hash32 × ByteArray)) (h : Hash32)
    (raw : ByteArray) (present : es.any (fun e => decide (e.1 = h)) = true) :
    insertFirst es h raw = es := by
  simp only [insertFirst, present, ↓reduceIte]

private theorem insertFirst_absent (es : List (Hash32 × ByteArray)) (h : Hash32)
    (raw : ByteArray) (absent : es.any (fun e => decide (e.1 = h)) = false) :
    insertFirst es h raw = es ++ [(h, raw)] := by
  simp only [insertFirst, absent, Bool.false_eq_true, ↓reduceIte]

private def witnessResolvedThen {m : Type → Type} [Monad m] [KeccakQuery m]
    (n : Node) (enc : Enc) (es : List (Hash32 × ByteArray))
    (k : Witnessed → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match enc.hash? with
  | some h => k ⟨n, enc.rlp, some h, insertFirst es h enc.rlp⟩
  | none =>
    if 32 ≤ enc.rlp.size then
      KeccakQuery.keccak enc.rlp >>= fun answer =>
        k ⟨n, enc.rlp, some answer, insertFirst es answer enc.rlp⟩
    else
      let raw := Rlp.encode (currentRootItem n)
      if raw.size < 32 then k ⟨replaceTopEnc n ⟨raw, none⟩, raw, none, es⟩
      else KeccakQuery.keccak raw >>= fun answer =>
        k ⟨replaceTopEnc n ⟨raw, some answer⟩, raw, some answer, insertFirst es answer raw⟩

private def witnessThen {m : Type → Type} [Monad m] [KeccakQuery m]
    (n : Node) (es : List (Hash32 × ByteArray))
    (k : Witnessed → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match n with
  | .hashed h => pure (.error (.unresolved h))
  | .leaf _ _ enc | .ext _ _ enc | .branch _ _ enc => witnessResolvedThen n enc es k

private theorem wire_model (x : RlpItem) : Rlp.encode x = (Rlp.encodeModel x).toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa only [List.toList_data_toByteArray] using Rlp.toList_encode x

private def witnessResolvedReferenceThen {m : Type → Type} [Monad m] [KeccakQuery m]
    (n : Node) (enc : Enc) (es : List (Hash32 × ByteArray))
    (k : Witnessed → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match enc.hash? with
  | some h => k ⟨n, enc.rlp, some h, insertFirst es h enc.rlp⟩
  | none =>
    if 32 ≤ enc.rlp.size then
      KeccakQuery.keccak enc.rlp >>= fun answer =>
        k ⟨n, enc.rlp, some answer, insertFirst es answer enc.rlp⟩
    else
      let raw := (Rlp.encodeModel (currentRootItemReference n)).toByteArray
      if raw.size < 32 then k ⟨replaceTopEnc n ⟨raw, none⟩, raw, none, es⟩
      else KeccakQuery.keccak raw >>= fun answer =>
        k ⟨replaceTopEnc n ⟨raw, some answer⟩, raw, some answer, insertFirst es answer raw⟩

private theorem witnessResolvedThen_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (n : Node) (enc : Enc) (es : List (Hash32 × ByteArray))
    (k : Witnessed → m (Except TrieError Ref)) :
    witnessResolvedThen n enc es k = witnessResolvedReferenceThen n enc es k := by
  simp only [witnessResolvedThen, witnessResolvedReferenceThen, wire_model, currentRootItem_eq]

private def witnessReferenceThen {m : Type → Type} [Monad m] [KeccakQuery m]
    (n : Node) (es : List (Hash32 × ByteArray))
    (k : Witnessed → m (Except TrieError Ref)) : m (Except TrieError Ref) :=
  match n with
  | .hashed h => pure (.error (.unresolved h))
  | .leaf _ _ enc | .ext _ _ enc | .branch _ _ enc => witnessResolvedReferenceThen n enc es k

private theorem witnessThen_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (n : Node) (es : List (Hash32 × ByteArray))
    (k : Witnessed → m (Except TrieError Ref)) :
    witnessThen n es k = witnessReferenceThen n es k := by
  cases n <;> simp only [witnessThen, witnessReferenceThen, witnessResolvedThen_eq]

private def freshBranch {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray) : m Node :=
  let raw := Rlp.encode (branchItem xs v)
  if raw.size < 32 then pure (.branch xs v ⟨raw, none⟩)
  else KeccakQuery.keccak raw >>= fun answer => pure (.branch xs v ⟨raw, some answer⟩)

private def freshBranchReference {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : List Ref) (v : ByteArray) : m Node :=
  let raw := (Rlp.encodeModel (branchItemReference xs v)).toByteArray
  if raw.size < 32 then pure (.branch xs.toArray v ⟨raw, none⟩)
  else KeccakQuery.keccak raw >>= fun answer => pure (.branch xs.toArray v ⟨raw, some answer⟩)

private theorem freshBranch_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray) :
    freshBranch (m := m) xs v = freshBranchReference xs.toList v := by
  simp only [freshBranch, freshBranchReference, wire_model, branchItem_eq, Array.toArray_toList]

private def singletonNibble (i : Nat) (hi : i < 16) : Nibbles :=
  Nibbles.generate 1 (fun _ => ⟨i, hi⟩)

private theorem singletonNibble_toList (i : Nat) (hi : i < 16) :
    (singletonNibble i hi).toList = [⟨i, hi⟩] := by
  simp [singletonNibble, Nibbles.toList_generate]

private def collapseContinuation {m : Type → Type} [Monad m] [KeccakQuery m]
    (index : Nat) (w : Witnessed) : m (Except TrieError Ref) :=
  if hi : index < 16 then
    mkExt (singletonNibble index hi) w.survivor >>= fun n => pure (.ok (some n))
  else pure (.error (.malformed (.collapseIndex index)))

private def controller {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray) (c : Census Node) : m (Except TrieError Ref) :=
  match c with
  | .zero =>
    if v.size = 0 then pure (.error (.malformed (.occupancy 0)))
    else mkLeaf (Nibbles.ofList []) v >>= fun n => pure (.ok (some n))
  | .sole i n =>
    if v.size = 0 then witnessThen n [] (collapseContinuation i)
    else freshBranch xs v >>= fun n => pure (.ok (some n))
  | .multiple => freshBranch xs v >>= fun n => pure (.ok (some n))

/-- Complete a reached branch on every finite bare input.
Pinned EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:780–821`.
Sole empty-terminal collapse witnesses first, then diagnoses a nonnibble actual
index. Zero-child/nonempty-terminal input makes a completed empty-path leaf;
retained branch cases preserve every actual slot/value and strictly complete own raw.
No arity/WF/dirty test or caller-side source witness contract is introduced. -/
def mkBranch {m : Type → Type} [Monad m] [KeccakQuery m]
    (children : Array Ref) (value : ByteArray) : m (Except TrieError Ref) :=
  controller children value (scan children)

private def controllerReference {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray) (c : Census Node) : m (Except TrieError Ref) :=
  match c with
  | .zero =>
    if v.size = 0 then pure (.error (.malformed (.occupancy 0)))
    else mkLeaf (Nibbles.ofList []) v >>= fun n => pure (.ok (some n))
  | .sole i n =>
    if v.size = 0 then witnessReferenceThen n [] (collapseContinuation i)
    else freshBranchReference xs.toList v >>= fun n => pure (.ok (some n))
  | .multiple => freshBranchReference xs.toList v >>= fun n => pure (.ok (some n))

private theorem controller_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray) (c : Census Node) :
    controller (m := m) xs v c = controllerReference xs v c := by
  cases c <;> simp only [controller, controllerReference, witnessThen_eq, freshBranch_eq]

private def mkBranchReference {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray) : m (Except TrieError Ref) :=
  controllerReference xs v (censusReference xs)

/-- Complete literal actions for all finite inputs, without monad laws or WF. -/
private theorem mkBranch_eq_reference {m : Type → Type} [Monad m] [KeccakQuery m]
    (xs : Array Ref) (v : ByteArray) : mkBranch (m := m) xs v = mkBranchReference xs v := by
  rw [mkBranch, mkBranchReference, scan_eq_reference, controller_eq]

/-- The digits of a nonempty key are its first digit followed by the digits of `key.drop 1`. -/
private theorem key_first_and_tail (key : Nibbles) (positive : 0 < key.size) :
    key.toList = key.get ⟨0, positive⟩ :: (key.drop 1).toList := by
  rw [Nibbles.toList_drop, ← Nibbles.getElem_toList key 0 positive]
  exact (List.getElem_cons_drop (as := key.toList) (i := 0)
    (by rw [Nibbles.length_toList]; exact positive)).symm

/-- If a leaf path equals `key.drop 1`, then prepending the first digit of the nonempty `key` to
that leaf with `mkExt` on `Id` gives a node that holds the leaf value at `key`. -/
private theorem prepended_leaf_keeps_selected (key path : Nibbles) (positive : 0 < key.size)
    (value : ByteArray) (enc : Enc)
    (same : path = key.drop 1) :
    lookup (some (Id.run (mkExt (m := Id)
      (singletonNibble (key.get ⟨0, positive⟩).val (key.get ⟨0, positive⟩).isLt)
      (.leaf path value enc)))) key = .ok (some value) := by
  let head := key.get ⟨0, positive⟩
  have joined :
      Nibbles.ofList ((singletonNibble head.val head.isLt).toList ++ path.toList) = key := by
    apply Nibbles.ext
    rw [Nibbles.toList_ofList, singletonNibble_toList, same, key_first_and_tail key positive]
    rfl
  rw [mkExt_leaf, joined]
  let wire := Rlp.encode (assembleInternalNode (some (.leaf key (.bytes value))))
  have built : ∃ next, Id.run (mkLeaf (m := Id) key value) = .leaf key value next := by
    by_cases short : wire.size < 32
    · rw [mkLeaf_inline (m := Id) key value short]
      exact ⟨_, rfl⟩
    · rw [mkLeaf_hash (m := Id) key value (Nat.le_of_not_gt short)]
      exact ⟨_, rfl⟩
  obtain ⟨next, built⟩ := built
  rw [built, lookup_leaf, ite_eq_left rfl]

/-- If slot `index` of `slots` holds `some node`, then `(start + index, node)` is an entry of the
present-slot enumeration that starts its count at `start`. -/
private theorem selected_member (slots : List (Option Node)) (start index : Nat)
    (bound : index < slots.length) (node : Node) (written : slots[index]'bound = some node) :
    (start + index, node) ∈ enumeratePresentFrom start slots := by
  induction slots generalizing start index with
  | nil => simp at bound
  | cons first slots ih =>
    cases index with
    | zero =>
      have initial : first = some node := by simpa using written
      simp [initial, enumeratePresentFrom]
    | succ index =>
      have reached : index < slots.length := by simpa using bound
      have actual : slots[index]'reached = some node := by simpa using written
      have entry := ih (start + 1) index reached actual
      rw [show start + (index + 1) = start + 1 + index by omega]
      cases first with
      | none => exact entry
      | some carried => exact List.mem_cons_of_mem _ entry

/-- If `scan` reports slot `index` with `child` as the sole occupied slot, then the present-slot
enumeration from 0 is exactly `[(index, child)]`. -/
private theorem singleton_list_exact (slots : Array Ref) (index : Nat) (child : Node)
    (census : scan slots = .sole index child) :
    enumeratePresentFrom 0 slots.toList = [(index, child)] := by
  rw [scan_eq_reference, censusReference] at census
  cases view : enumeratePresentFrom 0 slots.toList with
  | nil => simp [view, classify] at census
  | cons first tail =>
    cases tail with
    | nil =>
      obtain ⟨entry, node⟩ := first
      simp only [view, classify, Census.sole.injEq] at census
      rcases census with ⟨rfl, rfl⟩
      rfl
    | cons next tail => simp [view, classify] at census

/-- If slot `selected` holds `selectedChild` and `scan` reports slot `i` with `soleChild` as the
sole occupied slot, then `selected = i` and `selectedChild = soleChild`. -/
private theorem sole_occupied_is_selected (slots : Array Ref) (selected : Nat)
    (bound : selected < slots.size) (i : Nat) (selectedChild soleChild : Node)
    (written : slots[selected]'bound = some selectedChild)
    (census : scan slots = .sole i soleChild) : selected = i ∧ selectedChild = soleChild := by
  have reached : selected < slots.toList.length := by simpa using bound
  have actual : slots.toList[selected]'reached = some selectedChild := by simpa using written
  have entry := selected_member slots.toList 0 selected reached selectedChild actual
  rw [singleton_list_exact slots i soleChild census, Nat.zero_add] at entry
  simpa using entry

/-- If `child` holds `bytes` at `key.drop 1`, then prepending the first digit of the nonempty
`key` to `child` with `mkExt` on `Id` gives a node that holds `bytes` at `key`. -/
private theorem prepend_one_observes (key : Nibbles) (positive : 0 < key.size) (child : Node)
    (bytes : ByteArray) (present : lookup (some child) (key.drop 1) = .ok (some bytes)) :
    lookup (some (Id.run (mkExt (m := Id)
      (singletonNibble (key.get ⟨0, positive⟩).val (key.get ⟨0, positive⟩).isLt) child))) key =
      .ok (some bytes) := by
  let digit := key.get ⟨0, positive⟩
  let one := singletonNibble digit.val digit.isLt
  have oneDigits : one.toList = [digit] := by
    change (singletonNibble digit.val digit.isLt).toList = [digit]
    rw [singletonNibble_toList]
  have oneLen : one.size = 1 := by rw [← Nibbles.length_toList, oneDigits]; rfl
  have headMatch : one = key.take 1 := by
    apply Nibbles.ext
    rw [oneDigits, Nibbles.toList_take, key_first_and_tail key positive] <;> rfl
  cases child with
  | hashed digest =>
    rw [lookup_hashed] at present
    cases present
  | leaf path value enc =>
    rw [lookup_leaf] at present
    by_cases same : path = key.drop 1
    · rw [ite_eq_left same] at present
      have sameValue := Option.some.inj (Except.ok.inj present)
      subst bytes
      exact prepended_leaf_keeps_selected key path positive value enc same
    · rw [ite_eq_right same] at present
      cases Except.ok.inj present
  | ext path grandchild enc =>
    rw [lookup_ext] at present
    by_cases pref : path = (key.drop 1).take path.size
    · rw [ite_eq_left pref] at present
      let joined := Nibbles.ofList (one.toList ++ path.toList)
      have length : joined.size = path.size + 1 := by
        change (Nibbles.ofList (one.toList ++ path.toList)).size = path.size + 1
        rw [Nibbles.size_ofList, List.length_append, Nibbles.length_toList,
          Nibbles.length_toList, oneLen]
        omega
      have same : joined = key.take joined.size := by
        apply Nibbles.ext
        change (Nibbles.ofList (one.toList ++ path.toList)).toList = (key.take joined.size).toList
        rw [Nibbles.toList_ofList, oneDigits, Nibbles.toList_take,
          length, key_first_and_tail key positive, List.take_succ_cons, ← Nibbles.toList_take,
          ← pref] <;> rfl
      have dropSame : key.drop joined.size = (key.drop 1).drop path.size := by
        rw [Nibbles.drop_drop, length, Nat.add_comm]
      let wire :=
        Rlp.encode (assembleInternalNode (some (.extension joined (childRef (some grandchild)))))
      have made : ∃ final, Id.run (mkExt (m := Id) one (.ext path grandchild enc)) =
          .ext joined grandchild final := by
        rw [mkExt_ext]
        by_cases short : wire.size < 32
        · rw [ite_eq_left short]
          exact ⟨_, rfl⟩
        · rw [ite_eq_right short]
          exact ⟨_, rfl⟩
      obtain ⟨final, made⟩ := made
      change lookup (some (Id.run (mkExt (m := Id) one (.ext path grandchild enc)))) key = _
      rw [made, lookup_ext, ite_eq_left same, dropSame]
      exact present
    · rw [ite_eq_right pref] at present
      cases Except.ok.inj present
  | branch slots terminal enc =>
    let branch := Node.branch slots terminal enc
    let wire := Rlp.encode (assembleInternalNode (some (.extension one (childRef (some branch)))))
    have made : ∃ final, Id.run (mkExt (m := Id) one branch) = .ext one branch final := by
      rw [mkExt_branch]
      by_cases short : wire.size < 32
      · rw [ite_eq_left short]
        exact ⟨_, rfl⟩
      · rw [ite_eq_right short]
        exact ⟨_, rfl⟩
    obtain ⟨final, made⟩ := made
    change lookup (some (Id.run (mkExt (m := Id) one branch))) key = _
    rw [made, lookup_ext, oneLen, ite_eq_left headMatch]
    exact present

/-- Replacing the top encoding of a node with `replaceTopEnc` does not change its lookup at any
key. -/
private theorem top_cache_invisible (node : Node) (enc : Enc) (key : Nibbles) :
    lookup (some (replaceTopEnc node enc)) key = lookup (some node) key := by
  cases node with
  | hashed => rfl
  | leaf path value original =>
    change lookup (some (.leaf path value enc)) key = lookup (some (.leaf path value original)) key
    rw [lookup_leaf, lookup_leaf]
  | ext path child original =>
    change lookup (some (.ext path child enc)) key = lookup (some (.ext path child original)) key
    rw [lookup_ext, lookup_ext]
  | branch slots terminal original =>
    change lookup (some (.branch slots terminal enc)) key =
      lookup (some (.branch slots terminal original)) key
    by_cases positive : 0 < key.size
    · by_cases bound : (key.get ⟨0, positive⟩).val < slots.size
      · rw [lookup_branch_index slots terminal enc key positive bound,
            lookup_branch_index slots terminal original key positive bound]
      · have outside := Nat.le_of_not_gt bound
        rw [lookup_branch_oob slots terminal enc key positive outside,
            lookup_branch_oob slots terminal original key positive outside]
    · have empty := Nat.eq_zero_of_not_pos positive
      rw [lookup_branch_emptyKey slots terminal enc key empty,
          lookup_branch_emptyKey slots terminal original key empty]

/-- If the survivor of `w` holds `bytes` at `key.drop 1` and the collapse continuation at the
first digit of the nonempty `key` succeeds on `Id` with `out`, then `out` holds `bytes` at
`key`. -/
private theorem finish_selected (key : Nibbles) (positive : 0 < key.size)
    (bytes : ByteArray) (w : Witnessed)
    (present : lookup (some w.survivor) (key.drop 1) = .ok (some bytes)) (out : Ref)
    (success : Id.run (collapseContinuation (m := Id) (key.get ⟨0, positive⟩).val w) = .ok out) :
    lookup out key = .ok (some bytes) := by
  have bounded := (key.get ⟨0, positive⟩).isLt
  rw [collapseContinuation, dite_eq_left bounded] at success
  change (.ok (some (Id.run (mkExt (m := Id) _ w.survivor))) : Except TrieError Ref) =
    .ok out at success
  cases success
  exact prepend_one_observes key positive w.survivor bytes present

/-- If `child` holds `bytes` at `key.drop 1` and `witnessResolvedThen` on `child` with no prior
witness entries, followed by the collapse continuation at the first digit of the nonempty `key`,
succeeds on `Id` with `out`, then `out` holds `bytes` at `key`. -/
private theorem witness_resolved_keeps_selected (key : Nibbles) (positive : 0 < key.size)
    (child : Node) (enc : Enc) (bytes : ByteArray)
    (present : lookup (some child) (key.drop 1) = .ok (some bytes)) (out : Ref)
    (success : Id.run (witnessResolvedThen (m := Id) child enc []
      (collapseContinuation (key.get ⟨0, positive⟩).val)) = .ok out) :
    lookup out key = .ok (some bytes) := by
  rw [witnessResolvedThen] at success
  split at success
  · exact finish_selected key positive bytes _ present out success
  · split at success
    · exact finish_selected key positive bytes _ present out success
    · dsimp only at success
      split at success
      · exact finish_selected key positive bytes _
          ((top_cache_invisible child _ _).trans present) out success
      · exact finish_selected key positive bytes _
          ((top_cache_invisible child _ _).trans present) out success

/-- If `child` holds `bytes` at `key.drop 1` and `witnessThen` on `child` with no prior witness
entries, followed by the collapse continuation at the first digit of the nonempty `key`, succeeds
on `Id` with `out`, then `out` holds `bytes` at `key`. -/
private theorem witness_keeps_selected (key : Nibbles) (positive : 0 < key.size)
    (child : Node) (bytes : ByteArray)
    (present : lookup (some child) (key.drop 1) = .ok (some bytes)) (out : Ref)
    (success : Id.run (witnessThen (m := Id) child []
      (collapseContinuation (key.get ⟨0, positive⟩).val)) = .ok out) :
    lookup out key = .ok (some bytes) := by
  cases child with
  | hashed digest =>
    rw [lookup_hashed] at present
    cases present
  | leaf path value enc =>
    exact witness_resolved_keeps_selected key positive (.leaf path value enc) enc bytes present
      out success
  | ext path grandchild enc =>
    exact witness_resolved_keeps_selected key positive (.ext path grandchild enc) enc bytes
      present out success
  | branch slots terminal enc =>
    exact witness_resolved_keeps_selected key positive (.branch slots terminal enc) enc bytes
      present out success

/-- If slot `selected` holds a node, then `scan` does not report zero occupied slots. -/
private theorem scan_nonzero_of_selected (slots : Array Ref) (selected : Nat)
    (bound : selected < slots.size)
    (node : Node) (atSlot : slots[selected]'bound = some node) : scan slots ≠ .zero := by
  intro empty
  rw [scan_eq_reference, censusReference] at empty
  have reached : selected < slots.toList.length := by simpa using bound
  have actual : slots.toList[selected]'reached = some node := by simpa using atSlot
  have entry := selected_member slots.toList 0 selected reached node actual
  cases view : enumeratePresentFrom 0 slots.toList with
  | nil => simp [view] at entry
  | cons first tail =>
    cases tail <;> simp [view, classify] at empty

/-- If the slot that the first digit of the nonempty `key` selects holds `bytes` at `key.drop 1`,
then the branch that `freshBranch` builds on `Id` from the same slots holds `bytes` at `key`. -/
private theorem fresh_branch_keeps_selected (slots : Array Ref) (terminal : ByteArray)
    (key : Nibbles) (positive : 0 < key.size)
    (selected : (key.get ⟨0, positive⟩).val < slots.size) (bytes : ByteArray)
    (present :
      lookup (slots[(key.get ⟨0, positive⟩).val]'selected) (key.drop 1) = .ok (some bytes))
    (out : Ref)
    (success : (.ok (some (Id.run (freshBranch (m := Id) slots terminal))) :
      Except TrieError Ref) = .ok out) :
    lookup out key = .ok (some bytes) := by
  let wire := Rlp.encode (branchItem slots terminal)
  have built :
      ∃ enc, Id.run (freshBranch (m := Id) slots terminal) = .branch slots terminal enc := by
    by_cases short : wire.size < 32
    · rw [freshBranch, ite_eq_left short]
      exact ⟨_, rfl⟩
    · rw [freshBranch, ite_eq_right short]
      exact ⟨_, rfl⟩
  obtain ⟨enc, built⟩ := built
  rw [built] at success
  cases success
  rw [lookup_branch_index _ _ _ _ positive selected]
  exact present

/-- A successful Branch construction preserves a selected present lookup.
The key must be nonempty and its first nibble must select an existing slot.
The theorem concerns concrete Id construction (Q140). -/
theorem mkBranch_observes_selected_present (slots : Array Ref) (terminal : ByteArray)
    (key : Nibbles) (positive : 0 < key.size)
    (bound : (key.get ⟨0, positive⟩).val < slots.size) (bytes : ByteArray)
    (present : lookup (slots[(key.get ⟨0, positive⟩).val]'bound) (key.drop 1) = .ok (some bytes))
    (out : Ref) (success : Id.run (mkBranch (m := Id) slots terminal) = .ok out) :
    lookup out key = .ok (some bytes) := by
  cases view : scan slots with
  | multiple =>
    rw [mkBranch, view, controller] at success
    exact fresh_branch_keeps_selected slots terminal key positive bound bytes present out success
  | zero =>
    cases slot : slots[(key.get ⟨0, positive⟩).val]'bound with
    | none => rw [slot, lookup_none] at present; cases Except.ok.inj present
    | some child => exact False.elim (scan_nonzero_of_selected slots _ bound child slot view)
  | sole i child =>
    by_cases empty : terminal.size = 0
    · cases slot : slots[(key.get ⟨0, positive⟩).val]'bound with
      | none => rw [slot, lookup_none] at present; cases Except.ok.inj present
      | some observed =>
        obtain ⟨index, child⟩ := sole_occupied_is_selected slots _ bound i observed _ slot view
        rw [slot, child] at present
        rw [mkBranch, view, controller, ite_eq_left empty, ← index] at success
        exact witness_keeps_selected key positive _ bytes present out success
    · rw [mkBranch, view, controller, ite_eq_right empty] at success
      exact fresh_branch_keeps_selected slots terminal key positive bound bytes present out success

end STFSpec.Commit
