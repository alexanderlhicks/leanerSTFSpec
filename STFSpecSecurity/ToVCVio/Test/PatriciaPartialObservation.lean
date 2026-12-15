/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/
import ToVCVio.Trie.PatriciaStructure
import STFSpec.Commit.Lookup

/-!
# Partial Patricia lookup observations

Library `ToVCVio`, private proof client. A supplied partial shape may leave a
present subtree unresolved. Compare each successful packed lookup with the
complete optional bytes observed in the full tree. A private path certificate
identifies the exact lookup failure. With a supplied partial shape, the only
such failure is a stub reached along the selected path. The shape carries no
claim about the authenticity of a stub or of cached bytes.
Spec guidance: `STFSpec/informal/modules/ToVCVio.md` §§3/4.
-/

namespace ToVCVio.Test.PatriciaPartialObservation

open STFSpec.Base STFSpec.Commit STFSpec.Hash ToVCVio.Trie

mutual
  private inductive PartialNodeShape : FullTree → Node → Prop where
    | leaf (path : Nibbles) (value : PresentValue) (enc : Enc) :
        PartialNodeShape (.leaf path value) (.leaf path value.val enc)
    | extension (path : Nibbles) (child : FullTree) (childOut : Node) (enc : Enc)
        (below : PartialNodeShape child childOut) :
        PartialNodeShape (.extension path child) (.ext path childOut enc)
    | extensionStub (path : Nibbles) (child : FullTree) (digest : Hash32) (enc : Enc) :
        PartialNodeShape (.extension path child) (.ext path (.hashed digest) enc)
    | branch (children : Fin 16 → Option FullTree) (terminal : Terminal) (decoded : Array Ref)
        (enc : Enc) (arity : decoded.size = 16)
        (slots : ∀ i : Fin 16,
          PartialRefShape (children i) (decoded[i.val]'(by rw [arity]; exact i.isLt))) :
        PartialNodeShape (.branch children terminal)
          (.branch decoded (terminal.elim ByteArray.empty Subtype.val) enc)

  private inductive PartialRefShape : Option FullTree → Ref → Prop where
    | empty : PartialRefShape none none
    | present {tree : FullTree} {node : Node} (inShape : PartialNodeShape tree node) :
        PartialRefShape (some tree) (some node)
    | stub (tree : FullTree) (digest : Hash32) :
        PartialRefShape (some tree) (some (.hashed digest))
end

private def LookupResult (expected : Option ByteArray) : Except TrieError (Option ByteArray) → Prop
  | .ok value => value = expected
  | .error (.unresolved _) => True
  | .error _ => False

private theorem matching_prefix_obs (path key : Nibbles) (child : FullTree)
    (matchesPath : path = key.take path.size) :
    observe (some (.extension path child)) key = observe (some child) (key.drop path.size) := by
  rw [observe_some, observe_some]
  have front : path.toList = key.toList.take path.size :=
    (congrArg Nibbles.toList matchesPath).trans (Nibbles.toList_take key path.size)
  have join : path.toList ++ (key.drop path.size).toList = key.toList := by
    rw [Nibbles.toList_drop, front, List.take_append_drop]
  rw [← join, lookup_extension_append]

private theorem unmatched_prefix (path key : Nibbles) (mismatch : path ≠ key.take path.size) :
    stripPrefix path.toList key.toList = none := by
  cases result : stripPrefix path.toList key.toList with
  | none => rfl
  | some suffix =>
    have split := (stripPrefix_some_iff _ _ _).mp result
    exfalso
    apply mismatch
    apply Nibbles.ext
    rw [Nibbles.toList_take, split, ← Nibbles.length_toList, List.take_append_length]

private theorem mismatching_prefix_absent (path key : Nibbles) (child : FullTree)
    (different : path ≠ key.take path.size) :
    observe (some (.extension path child)) key = none := by
  rw [observe_some, lookup_extension, unmatched_prefix path key different]
  rfl

private theorem partial_node_outcome {tree : FullTree} {node : Node}
    (shape : PartialNodeShape tree node) :
    ∀ key, LookupResult (observe (some tree) key) (STFSpec.Commit.lookup (some node) key) := by
  induction shape using PartialNodeShape.rec
      (motive_2 := fun tree ref _ ↦
        ∀ key, LookupResult (observe tree key) (STFSpec.Commit.lookup ref key)) with
  | leaf path value enc =>
    intro key
    rw [STFSpec.Commit.lookup_leaf, observe_some, ToVCVio.Trie.lookup_leaf]
    by_cases same : path = key
    · simp [same, LookupResult]
    · have revised : key.toList ≠ path.toList := fun eq ↦ same (Nibbles.ext eq.symm)
      simp [same, revised, LookupResult]
  | extension path child childOut enc below ih =>
    intro key
    rw [lookup_ext]
    by_cases same : path = key.take path.size
    · rw [ite_eq_left same, matching_prefix_obs path key child same]
      exact ih _
    · rw [ite_eq_right same, mismatching_prefix_absent path key child same]
      rfl
  | extensionStub path child digest enc =>
    intro key
    rw [lookup_ext]
    by_cases same : path = key.take path.size
    · rw [ite_eq_left same, lookup_hashed]
      exact True.intro
    · rw [ite_eq_right same, mismatching_prefix_absent path key child same]
      rfl
  | branch children terminal decoded enc arity slots ih =>
    intro key
    cases whole : key.toList with
    | nil =>
      have empty : key.size = 0 := by rw [← Nibbles.length_toList, whole]; rfl
      rw [lookup_branch_emptyKey _ _ _ key empty, observe_some, whole, lookup_branch_nil]
      cases terminal with
      | none => rfl
      | some value =>
        have nonempty : value.val.size ≠ 0 := fun h ↦
          value.property (ByteArray.size_eq_zero_iff.mp h)
        simp only [Option.elim_some, nonempty, ite_false, Option.map_some, LookupResult]
    | cons digit rest =>
      have positive : 0 < key.size := by rw [← Nibbles.length_toList, whole]; simp
      have head : key.get ⟨0, positive⟩ = digit := by
        rw [← Nibbles.getElem_toList]
        simp [whole]
      have selected : (key.get ⟨0, positive⟩).val < decoded.size :=
        head.symm ▸ (arity.symm ▸ digit.isLt)
      rw [lookup_branch_index _ _ _ _ positive selected]
      have index : (decoded[(key.get ⟨0, positive⟩).val]'selected) =
          decoded[digit.val]'(arity.symm ▸ digit.isLt) := by simp [head]
      rw [index, observe_some, whole, lookup_branch_cons]
      have observation := ih digit (key.drop 1)
      have childObservation : observe (children digit) (key.drop 1) =
          (lookupRoot (children digit) rest).map Subtype.val := by
        cases child : children digit with
        | none => simp only [observe_none, lookupRoot_none, Option.map_none]
        | some tree => simp only [observe_some, lookupRoot_some, Nibbles.toList_drop, whole,
            List.drop_succ_cons, List.drop_zero]
      rw [childObservation] at observation
      exact observation
  | empty key => rw [STFSpec.Commit.lookup_none, observe_none]; rfl
  | present shape ih key => exact ih key
  | stub tree digest key => rw [lookup_hashed]; exact True.intro

private theorem partial_lookup_outcome {tree : Option FullTree} {ref : Ref}
    (shape : PartialRefShape tree ref) (key : Nibbles) :
    LookupResult (observe tree key) (STFSpec.Commit.lookup ref key) := by
  cases shape with
  | empty => rw [STFSpec.Commit.lookup_none, observe_none]; rfl
  | present shape => exact partial_node_outcome shape key
  | stub tree digest => rw [lookup_hashed]; exact True.intro

private theorem successful_partial_lookup {tree : Option FullTree} {ref : Ref}
    (shape : PartialRefShape tree ref) (key : Nibbles) (value : Option ByteArray)
    (found : STFSpec.Commit.lookup ref key = .ok value) :
    value = observe tree key := by
  have outcome := partial_lookup_outcome shape key
  rw [found] at outcome
  exact outcome

/-- A failure reached along the selected lookup path, with its exact error. -/
private inductive SelectedFailure : Ref → Nibbles → TrieError → Prop where
  | stub (digest : Hash32) (key : Nibbles) :
      SelectedFailure (some (.hashed digest)) key (.unresolved digest)
  | unavailableSlot (children : Array Ref) (terminal : ByteArray) (enc : Enc)
      (key : Nibbles) (positive : 0 < key.size)
      (outside : children.size ≤ (key.get ⟨0, positive⟩).val) :
      SelectedFailure (some (.branch children terminal enc)) key
        (.malformed (.branchIndex (key.get ⟨0, positive⟩).val children.size))
  | extension (path : Nibbles) (child : Node) (enc : Enc) (key : Nibbles)
      (pathMatches : path = key.take path.size) (error : TrieError)
      (reached : SelectedFailure (some child) (key.drop path.size) error) :
      SelectedFailure (some (.ext path child enc)) key error
  | branch (children : Array Ref) (terminal : ByteArray) (enc : Enc)
      (key : Nibbles) (positive : 0 < key.size)
      (bound : (key.get ⟨0, positive⟩).val < children.size) (error : TrieError)
      (reached :
        SelectedFailure (children[(key.get ⟨0, positive⟩).val]'bound) (key.drop 1) error) :
      SelectedFailure (some (.branch children terminal enc)) key error

private theorem SelectedFailure.lookup {root : Ref} {key : Nibbles} {error : TrieError}
    (failure : SelectedFailure root key error) :
    STFSpec.Commit.lookup root key = .error error := by
  induction failure with
  | stub digest key => exact lookup_hashed digest key
  | unavailableSlot children terminal enc key positive outside =>
    exact lookup_branch_oob children terminal enc key positive outside
  | extension path child enc key pathMatches error reached childError =>
    rw [lookup_ext, ite_eq_left pathMatches, childError]
  | branch children terminal enc key positive bound error reached childError =>
    rw [lookup_branch_index children terminal enc key positive bound, childError]

private theorem selectedFailure_of_lookup :
    (root : Ref) → (key : Nibbles) → (error : TrieError) →
      STFSpec.Commit.lookup root key = .error error → SelectedFailure root key error
  | none, key, _, observed => by rw [lookup_none] at observed; contradiction
  | some (.hashed digest), key, _, observed => by
    rw [lookup_hashed] at observed
    cases observed
    exact .stub digest key
  | some (.leaf path value enc), _, _, observed => by
    rw [lookup_leaf path value enc] at observed
    contradiction
  | some (.ext path child enc), key, error, observed => by
    rw [lookup_ext] at observed
    by_cases pathMatches : path = key.take path.size
    · rw [ite_eq_left pathMatches] at observed
      exact .extension path child enc key pathMatches error
        (selectedFailure_of_lookup (some child) (key.drop path.size) error observed)
    · rw [ite_eq_right pathMatches] at observed
      contradiction
  | some (.branch children terminal enc), key, error, observed => by
    by_cases positive : 0 < key.size
    · by_cases bound : (key.get ⟨0, positive⟩).val < children.size
      · rw [lookup_branch_index children terminal enc key positive bound] at observed
        exact .branch children terminal enc key positive bound error
          (selectedFailure_of_lookup _ (key.drop 1) error observed)
      · have outside := Nat.le_of_not_gt bound
        rw [lookup_branch_oob children terminal enc key positive outside] at observed
        cases observed
        exact .unavailableSlot children terminal enc key positive outside
    · rw [lookup_branch_emptyKey children terminal enc key
        (Nat.eq_zero_of_not_pos positive)] at observed
      contradiction
termination_by root _ _ _ => sizeOf root
decreasing_by
  · simp only [Option.some.sizeOf_spec, Node.ext.sizeOf_spec]
    omega
  · have smaller := Array.sizeOf_getElem children (key.get ⟨0, positive⟩).val bound
    simp only [Option.some.sizeOf_spec, Node.branch.sizeOf_spec]
    omega

private theorem lookup_failure_iff_selected (root : Ref) (key : Nibbles) (error : TrieError) :
    STFSpec.Commit.lookup root key = .error error ↔ SelectedFailure root key error :=
  ⟨selectedFailure_of_lookup root key error, SelectedFailure.lookup⟩

private theorem partial_lookup_exact_or_blocked {tree : Option FullTree} {ref : Ref}
    (shape : PartialRefShape tree ref) (key : Nibbles) :
    STFSpec.Commit.lookup ref key = .ok (observe tree key) ∨
      ∃ digest, SelectedFailure ref key (.unresolved digest) := by
  cases result : STFSpec.Commit.lookup ref key with
  | ok value =>
    have exactValue := successful_partial_lookup shape key value result
    exact .inl (congrArg Except.ok exactValue)
  | error error =>
    have outcome := partial_lookup_outcome shape key
    rw [result] at outcome
    cases error with
    | missingRoot _ | malformed _ => exact False.elim outcome
    | unresolved digest =>
      exact .inr ⟨digest, (lookup_failure_iff_selected ref key _).mp result⟩

private theorem partial_lookup_exact_iff_no_stub {tree : Option FullTree} {ref : Ref}
    (shape : PartialRefShape tree ref) (key : Nibbles) :
    STFSpec.Commit.lookup ref key = .ok (observe tree key) ↔
      ¬ ∃ digest, SelectedFailure ref key (.unresolved digest) := by
  constructor
  · intro observed ⟨digest, selected⟩
    have failure := (lookup_failure_iff_selected ref key (.unresolved digest)).mpr selected
    rw [observed] at failure
    contradiction
  · intro unblocked
    exact (partial_lookup_exact_or_blocked shape key).resolve_right unblocked

private def fixtureLeafValue : PresentValue :=
  ⟨([0, 255, 0] : List UInt8).toByteArray, by decide⟩

private def fixtureTerminalValue : PresentValue :=
  ⟨([255, 0, 128] : List UInt8).toByteArray, by decide⟩

private def fixtureEncoding : Enc := ⟨ByteArray.empty, none⟩

private def fixtureDigest : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat (2 ^ 255 + 71))

private def fixtureLeafPath : Nibbles := Nibbles.ofList [9, 0]

private def fixtureLeaf : Node := .leaf fixtureLeafPath fixtureLeafValue.val fixtureEncoding

private def fixtureExtension : Node :=
  .ext (Nibbles.ofList [3, 5]) (.hashed fixtureDigest) fixtureEncoding

private def checkResult : Except TrieError (Option ByteArray) →
    Except TrieError (Option ByteArray) → Bool
  | .ok actual, .ok expected => actual == expected
  | .error actual, .error expected => decide (actual = expected)
  | _, _ => false

#guard checkResult (STFSpec.Commit.lookup (some fixtureLeaf) fixtureLeafPath)
  (.ok (some fixtureLeafValue.val))
#guard checkResult (STFSpec.Commit.lookup (some fixtureLeaf) (Nibbles.ofList [9])) (.ok none)
#guard checkResult (STFSpec.Commit.lookup (some fixtureLeaf) (Nibbles.ofList [9, 1])) (.ok none)
#guard checkResult (STFSpec.Commit.lookup (some fixtureExtension) (Nibbles.ofList [3, 5, 15]))
  (.error (.unresolved fixtureDigest))
#guard checkResult (STFSpec.Commit.lookup (some fixtureExtension) (Nibbles.ofList [3, 4, 15]))
  (.ok none)
#guard checkResult (STFSpec.Commit.lookup
    (some (.ext (Nibbles.ofList [3, 5]) fixtureLeaf fixtureEncoding))
    (Nibbles.ofList [3, 5, 9, 0]))
  (.ok (some fixtureLeafValue.val))

example : observe (some (.leaf fixtureLeafPath fixtureLeafValue)) fixtureLeafPath =
    some fixtureLeafValue.val :=
  (successful_partial_lookup (.present (.leaf fixtureLeafPath fixtureLeafValue fixtureEncoding))
    fixtureLeafPath (some fixtureLeafValue.val)
    (by rw [STFSpec.Commit.lookup_leaf, ite_eq_left rfl])).symm

private def occupiedEnd (slot : Fin 16) : Bool := slot.val == 0 || slot.val == 15

private def fixtureResolvedSlots (slot : Fin 16) : Option FullTree :=
  if occupiedEnd slot then some (.leaf (Nibbles.ofList []) fixtureLeafValue) else none

private def fixtureDecodedSlots : Array Ref :=
  Array.ofFn fun slot : Fin 16 ↦
    if occupiedEnd slot then some (.leaf (Nibbles.ofList []) fixtureLeafValue.val fixtureEncoding)
    else none

private def fixtureBranch : Node :=
  .branch fixtureDecodedSlots fixtureTerminalValue.val fixtureEncoding

private theorem fixtureBranchShape :
    PartialNodeShape (.branch fixtureResolvedSlots (some fixtureTerminalValue)) fixtureBranch := by
  refine .branch _ _ _ _ (by simp [fixtureDecodedSlots]) ?_
  intro slot
  unfold fixtureResolvedSlots fixtureDecodedSlots
  rw [Array.getElem_ofFn]
  by_cases present : occupiedEnd slot = true
  · simp only [present, ite_true]
    exact .present (.leaf _ _ _)
  · simp only [ite_eq_right present]
    exact .empty

#guard checkResult (STFSpec.Commit.lookup (some fixtureBranch) (Nibbles.ofList []))
  (.ok (some fixtureTerminalValue.val))
#guard checkResult (STFSpec.Commit.lookup (some fixtureBranch) (Nibbles.ofList [0]))
  (.ok (some fixtureLeafValue.val))
#guard checkResult (STFSpec.Commit.lookup (some fixtureBranch) (Nibbles.ofList [15]))
  (.ok (some fixtureLeafValue.val))
#guard checkResult (STFSpec.Commit.lookup (some fixtureBranch) (Nibbles.ofList [7])) (.ok none)

example (found : STFSpec.Commit.lookup (some fixtureBranch) (Nibbles.ofList [15]) =
    .ok (some fixtureLeafValue.val)) :
    observe (some (.branch fixtureResolvedSlots (some fixtureTerminalValue)))
      (Nibbles.ofList [15]) = some fixtureLeafValue.val :=
  (successful_partial_lookup (.present fixtureBranchShape) _ _ found).symm

end ToVCVio.Test.PatriciaPartialObservation
