/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Field.Moduli
import Init.Data.Int.DivMod.Lemmas
import Init.Data.List.Nat.Pairwise
import Init.Data.List.Nat.Range
import Init.Data.List.Nat.Sum
import Init.Data.Vector.Lemmas
import Init.Omega

/-!
# Flat BN254 multiplication

Library `EthField`. The polynomial coefficients follow pinned py-ecc
`fields/field_properties.py:23–27`. The product reference uses the same
convolution and modulus reduction as `fields/optimized_field_elements.py:280–297`.
Spec guidance `STFSpec/informal/modules/EthField.md` R4 and §§3, 4 and 7.
-/

namespace STFSpec.Field

private abbrev FlatBn := Vector Nat 12

private def coefficient (value : FlatBn) (degree : Nat) : Nat :=
  value.toArray[degree]?.getD 0

private def convolution (left right : FlatBn) (degree : Nat) : Nat :=
  (List.range 12).foldl (fun sum index ↦
    if index ≤ degree then sum + coefficient left index * coefficient right (degree - index)
    else sum) 0

-- The relation w^12 = 18*w^6 - 82 moves a term of degree 12–17
-- into the output directly. Degrees 18–22 need the relation twice.
private def reducedCoefficient (product : Nat → Nat) (degree : Fin 12) : Int :=
  if degree.val < 6 then
    (product degree.val : Int) - 82 * product (degree.val + 12) - 1476 * product (degree.val + 18)
  else
    (product degree.val : Int) + 18 * product (degree.val + 6) + 242 * product (degree.val + 12)

private def flatProduct (left right : FlatBn) : FlatBn :=
  Vector.ofFn fun degree ↦
    (reducedCoefficient (convolution left right) degree % (Bn254.q : Int)).toNat

private theorem flatProduct_coefficient (left right : FlatBn) (degree : Fin 12) :
    (flatProduct left right)[degree.val] =
      (reducedCoefficient (convolution left right) degree % (Bn254.q : Int)).toNat := by
  unfold flatProduct
  rw [Vector.getElem_ofFn]

private theorem flatProduct_canonical (left right : FlatBn) (degree : Fin 12) :
    (flatProduct left right)[degree.val] < Bn254.q := by
  rw [flatProduct_coefficient]
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact Int.emod_lt_of_pos _ (by decide)

private theorem flatProduct_reduction_first (x : Int) (offset : Nat) :
    x ^ (offset + 12) - (18 * x ^ (offset + 6) - 82 * x ^ offset) =
      x ^ offset * (x ^ 12 - 18 * x ^ 6 + 82) := by
  simp only [Int.pow_add, Int.mul_add, Int.mul_sub]
  have middle : 18 * (x ^ offset * x ^ 6) = x ^ offset * (18 * x ^ 6) := by ac_rfl
  have constant : 82 * x ^ offset = x ^ offset * 82 := Int.mul_comm _ _
  omega

private theorem flatProduct_reduction_second (x : Int) (offset : Nat) :
    x ^ (offset + 18) - (242 * x ^ (offset + 6) - 1476 * x ^ offset) =
      (x ^ (offset + 6) + 18 * x ^ offset) * (x ^ 12 - 18 * x ^ 6 + 82) := by
  have raised := flatProduct_reduction_first x (offset + 6)
  have raised' : x ^ (offset + 18) - (18 * x ^ (offset + 12) - 82 * x ^ (offset + 6)) =
      x ^ (offset + 6) * (x ^ 12 - 18 * x ^ 6 + 82) := by
    simpa only [Nat.add_assoc] using raised
  calc
    _ = (x ^ (offset + 18) - (18 * x ^ (offset + 12) - 82 * x ^ (offset + 6))) +
        18 * (x ^ (offset + 12) - (18 * x ^ (offset + 6) - 82 * x ^ offset)) := by omega
    _ = _ := by
      rw [raised', flatProduct_reduction_first, Int.add_mul, Int.mul_assoc]

private def monomial (degree : Nat) : FlatBn :=
  Vector.ofFn fun i ↦ if i.val = degree then 1 else 0

#guard (flatProduct (monomial 2) (monomial 3)).toArray == (monomial 5).toArray
#guard (flatProduct (monomial 1) (monomial 11)).toArray ==
  #[Bn254.q - 82, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0]
#guard (flatProduct (monomial 7) (monomial 11)).toArray ==
  #[Bn254.q - 1476, 0, 0, 0, 0, 0, 242, 0, 0, 0, 0, 0]
#guard (flatProduct (monomial 11) (monomial 11)).toArray ==
  #[0, 0, 0, 0, Bn254.q - 1476, 0, 0, 0, 0, 0, 242, 0]

section BnTowerProduct

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

-- The two bases are related by i = w^6 - 9.
private def basisMonomial (degree output : Nat) : Int := if output = degree then 1 else 0

private def flatPower (degree : Nat) (output : Fin 12) : Int :=
  if degree < 12 then basisMonomial degree output.val
  else if degree < 18 then
    18 * basisMonomial (degree - 6) output.val - 82 * basisMonomial (degree - 12) output.val
  else
    242 * basisMonomial (degree - 12) output.val - 1476 * basisMonomial (degree - 18) output.val

private def flatBasisProduct (left right output : Fin 12) : Int :=
  let degree := left.val / 2 + right.val / 2
  let realOnly := flatPower degree output
  let firstImag := flatPower (degree + 6) output - 9 * realOnly
  let bothImag := flatPower (degree + 12) output - 18 * flatPower (degree + 6) output + 81 * realOnly
  if left.val % 2 = 0 then
    if right.val % 2 = 0 then realOnly else firstImag
  else
    if right.val % 2 = 0 then firstImag else bothImag

private def towerBasisProduct (left right output : Fin 12) : Int :=
  let degree := left.val / 2 + right.val / 2
  let imag := left.val % 2 + right.val % 2
  let realCoeff : Int := if imag = 0 then 1 else if imag = 2 then -1 else 0
  let imagCoeff : Int := if imag = 1 then 1 else 0
  let (target, realCoeff, imagCoeff) :=
    if degree < 6 then (degree, realCoeff, imagCoeff)
    else (degree - 6, 9 * realCoeff - imagCoeff, realCoeff + 9 * imagCoeff)
  (realCoeff - 9 * imagCoeff) * basisMonomial target output.val + imagCoeff * basisMonomial (target + 6) output.val

private theorem basisProductsAgree :
    ∀ left right output : Fin 12, flatBasisProduct left right output = towerBasisProduct left right output := by
  decide

private def coefficientProduct (kernel : Fin 12 → Fin 12 → Fin 12 → Int)
    (left right : Fin 12 → Int) (output : Fin 12) : Int :=
  ((List.finRange 12).map fun i ↦
    ((List.finRange 12).map fun j ↦ left i * right j * kernel i j output).sum).sum

private theorem signedCoefficientProductsAgree (left right : Fin 12 → Int) :
    coefficientProduct flatBasisProduct left right = coefficientProduct towerBasisProduct left right := by
  funext output
  simp only [coefficientProduct, basisProductsAgree]

private abbrev indices := List.finRange 12

private def sumAlong {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map f).sum

private theorem sumAlong_add {α : Type} (xs : List α) (f g : α → Int) :
    sumAlong xs (fun x ↦ f x + g x) = sumAlong xs f + sumAlong xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumAlong, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ac_rfl

private theorem mul_sumAlong {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    a * sumAlong xs f = sumAlong xs (fun x ↦ a * f x) := by
  induction xs with
  | nil => exact Int.mul_zero _
  | cons x xs ih =>
    simp only [sumAlong, List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.mul_add, ih]

private theorem sumAlong_mul {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    sumAlong xs f * a = sumAlong xs (fun x ↦ f x * a) := by
  simpa only [Int.mul_comm] using mul_sumAlong xs a f

private theorem sumAlong_zero {α : Type} (xs : List α) : sumAlong xs (fun _ ↦ 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumAlong, List.map_cons, List.sum_cons, Int.zero_add] at ih ⊢; exact ih

private theorem sumAlong_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumAlong xs (fun x ↦ sumAlong ys (f x)) =
      sumAlong ys (fun y ↦ sumAlong xs (fun x ↦ f x y)) := by
  induction xs with
  | nil => exact (sumAlong_zero ys).symm
  | cons x xs ih =>
    change sumAlong ys (f x) + sumAlong xs (fun x ↦ sumAlong ys (f x)) =
      sumAlong ys (fun y ↦ f x y + sumAlong xs (fun x ↦ f x y))
    rw [ih, sumAlong_add]

private theorem sumAlong_four {α β γ δ : Type} (xs : List α) (ys : List β) (is : List γ) (js : List δ)
    (f : α → β → γ → δ → Int) :
    sumAlong xs (fun x ↦ sumAlong ys (fun y ↦ sumAlong is (fun i ↦ sumAlong js (f x y i)))) =
      sumAlong is (fun i ↦ sumAlong js (fun j ↦ sumAlong xs (fun x ↦ sumAlong ys (fun y ↦ f x y i j)))) := by
  calc
    _ = sumAlong xs (fun x ↦ sumAlong is (fun i ↦ sumAlong ys (fun y ↦ sumAlong js (f x y i)))) := by
      apply congrArg (sumAlong xs)
      funext x
      exact sumAlong_swap ys is _
    _ = sumAlong is (fun i ↦ sumAlong xs (fun x ↦ sumAlong ys (fun y ↦ sumAlong js (f x y i)))) :=
        sumAlong_swap xs is _
    _ = _ := by
      apply congrArg (sumAlong is)
      funext i
      calc
        _ = sumAlong xs (fun x ↦ sumAlong js (fun j ↦ sumAlong ys (fun y ↦ f x y i j))) := by
          apply congrArg (sumAlong xs)
          funext x
          exact sumAlong_swap ys js _
        _ = _ := sumAlong_swap xs js _

private def basisToFlat (output input : Fin 12) : Int :=
  let degree := input.val / 2
  if input.val % 2 = 0 then basisMonomial degree output.val
  else basisMonomial (degree + 6) output.val - 9 * basisMonomial degree output.val

private def directFlatKernel (left right output : Fin 12) : Int :=
  flatPower (left.val + right.val) output

private def productAfterBasisChange (left right output : Fin 12) : Int :=
  sumAlong indices fun p ↦
    let a := basisToFlat p left
    if a = 0 then 0 else
      sumAlong indices fun q ↦
        let b := basisToFlat q right
        if b = 0 then 0 else a * b * directFlatKernel p q output

private theorem productAfterBasisChange_sum (left right output : Fin 12) :
    productAfterBasisChange left right output =
      sumAlong indices (fun p ↦ sumAlong indices (fun q ↦
        basisToFlat p left * basisToFlat q right * directFlatKernel p q output)) := by
  unfold productAfterBasisChange
  apply congrArg (sumAlong indices)
  funext p
  dsimp only
  by_cases zero : basisToFlat p left = 0
  · simp only [zero, ite_true, Int.zero_mul, sumAlong_zero]
  · simp only [ite_eq_right zero]
    apply congrArg (sumAlong indices)
    funext q
    by_cases zero : basisToFlat q right = 0
    · simp only [zero, ite_true, Int.mul_zero, Int.zero_mul]
    · simp only [ite_eq_right zero]

private theorem productAfterBasisChange_eq :
    ∀ left right output : Fin 12, productAfterBasisChange left right output = flatBasisProduct left right output := by
  decide

private def changeBasis (vector : Fin 12 → Int) (output : Fin 12) : Int :=
  sumAlong indices (fun input ↦ vector input * basisToFlat output input)

private theorem flatProductAfterBasisChange (left right : Fin 12 → Int) (output : Fin 12) :
    coefficientProduct directFlatKernel (changeBasis left) (changeBasis right) output =
      coefficientProduct towerBasisProduct left right output := by
  rw [← signedCoefficientProductsAgree]
  change sumAlong indices (fun p ↦ sumAlong indices (fun q ↦
      changeBasis left p * changeBasis right q * directFlatKernel p q output)) =
    sumAlong indices (fun i ↦ sumAlong indices (fun j ↦ left i * right j * flatBasisProduct i j output))
  have expanded (p q : Fin 12) :
      changeBasis left p * changeBasis right q * directFlatKernel p q output =
        sumAlong indices (fun i ↦ sumAlong indices (fun j ↦
          (left i * basisToFlat p i * (right j * basisToFlat q j)) * directFlatKernel p q output)) := by
    unfold changeBasis
    simp only [sumAlong_mul, mul_sumAlong]
    exact sumAlong_swap indices indices _
  simp only [expanded]
  rw [sumAlong_four]
  simp only [← productAfterBasisChange_eq, productAfterBasisChange_sum, mul_sumAlong]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext p
  congr 1
  funext q
  ac_rfl

private theorem sumAlong_residues {α : Type} (xs : List α) (q : Int) (f g : α → Int)
    (agrees : ∀ x, f x % q = g x % q) : sumAlong xs f % q = sumAlong xs g % q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + sumAlong xs f) % q = (g x + sumAlong xs g) % q
    rw [Int.add_emod, agrees x, ih, ← Int.add_emod]

private theorem mul_residues (q a b c d : Int) (left : a % q = c % q) (right : b % q = d % q) :
    (a * b) % q = (c * d) % q := by
  rw [Int.mul_emod, left, right, ← Int.mul_emod]

private theorem product_residues (q : Int) (kernel : Fin 12 → Fin 12 → Fin 12 → Int)
    (left right selectedLeft selectedRight : Fin 12 → Int) (output : Fin 12)
    (leftAgrees : ∀ i, left i % q = selectedLeft i % q)
    (rightAgrees : ∀ i, right i % q = selectedRight i % q) :
    coefficientProduct kernel left right output % q =
      coefficientProduct kernel selectedLeft selectedRight output % q := by
  apply sumAlong_residues
  intro i
  apply sumAlong_residues
  intro j
  exact mul_residues _ _ _ _ _ (mul_residues _ _ _ _ _ (leftAgrees i) (rightAgrees j)) rfl

private theorem normalizedProductAfterBasisChange (q : Int) (left right : Fin 12 → Int) (output : Fin 12) :
    coefficientProduct directFlatKernel
      (fun i ↦ changeBasis left i % q)
      (fun i ↦ changeBasis right i % q) output % q =
      coefficientProduct towerBasisProduct left right output % q := by
  rw [← flatProductAfterBasisChange]
  apply product_residues
  · intro i
    exact Int.emod_emod _ _
  · intro i
    exact Int.emod_emod _ _

private def natSum (indices : List Nat) (term : Nat → Nat) : Nat := (indices.map term).sum

private def sparseDegreeSum (width : Nat) (left right : Nat → Nat) (degree : Nat) : Nat :=
  natSum (List.range width) fun i ↦ natSum (List.range width) fun j ↦
    if i + j = degree then left i * right j else 0

private theorem fold_add_eq_sum (indices : List Nat) (term : Nat → Nat) (initial : Nat) :
    indices.foldl (fun sum index ↦ sum + term index) initial = initial + natSum indices term := by
  induction indices generalizing initial with
  | nil => simp [natSum]
  | cons head tail ih => simp [natSum, ← Nat.add_assoc, ih]

private theorem natSum_range_point (term : Nat → Nat) (width target : Nat) :
    natSum (List.range width) (fun j ↦ if j = target then term j else 0) =
      if target < width then term target else 0 := by
  induction width with
  | zero => simp [natSum]
  | succ width ih =>
    have step : natSum (List.range (width + 1)) (fun j ↦ if j = target then term j else 0) =
        natSum (List.range width) (fun j ↦ if j = target then term j else 0) +
          (if width = target then term width else 0) := by
      simp [natSum, List.range_succ]
    rw [step, ih]
    rcases Nat.lt_trichotomy target width with before | same | after
    · simp [before, Nat.lt_succ_of_lt before, Nat.ne_of_gt before]
    · subst target
      simp
    · have hnot : ¬ target < width := by omega
      have hw : width ≠ target := Nat.ne_of_lt after
      have hnext : ¬ target < width + 1 := by omega
      simp [hnot, hw, hnext]

private theorem sparse_row (width degree i : Nat) (left right : Nat → Nat)
    (rightZero : ∀ j, width ≤ j → right j = 0) :
    natSum (List.range width) (fun j ↦ if i + j = degree then left i * right j else 0) =
      if i ≤ degree then left i * right (degree - i) else 0 := by
  by_cases h : i ≤ degree
  · have key (j : Nat) : (i + j = degree) = (j = degree - i) := propext (by omega)
    simp only [key, natSum_range_point, ite_eq_left h]
    split
    · rfl
    · next outside => simp [rightZero (degree - i) (by omega)]
  · have impossible (j : Nat) : i + j ≠ degree := by omega
    simp [natSum, impossible, h, List.sum_eq_zero_iff_forall_eq_nat]

private theorem convolution_eq_sparse (width : Nat) (left right : Nat → Nat) (degree : Nat)
    (rightZero : ∀ j, width ≤ j → right j = 0) :
    (List.range width).foldl (fun sum i ↦ if i ≤ degree then
      sum + left i * right (degree - i) else sum) 0 = sparseDegreeSum width left right degree := by
  unfold sparseDegreeSum
  simp only [sparse_row width degree _ left right rightZero]
  have step (sum i : Nat) : (if i ≤ degree then sum + left i * right (degree - i) else sum) =
      sum + (if i ≤ degree then left i * right (degree - i) else 0) := by
    split <;> simp
  simp only [step, fold_add_eq_sum, Nat.zero_add]

private theorem coordinate_outside (value : Vector Nat 12) (degree : Nat) (outside : 12 ≤ degree) :
    coefficient value degree = 0 := by
  change value.toArray[degree]?.getD 0 = 0
  simp only [Vector.getElem?_toArray, Vector.getElem?_eq_none outside, Option.getD_none]

private theorem coordinate_inside (value : Vector Nat 12) (degree : Fin 12) :
    coefficient value degree.val = value[degree.val] := by
  change value.toArray[degree.val]?.getD 0 = value[degree.val]
  simp [getElem?_pos, degree.isLt]

private theorem flatConvolution_eq_sparse (left right : Vector Nat 12) (degree : Nat) :
    convolution left right degree = sparseDegreeSum 12 (coefficient left) (coefficient right) degree :=
  convolution_eq_sparse 12 (coefficient left) (coefficient right) degree (coordinate_outside right)

private abbrev Kernel := Fin 12 → Fin 12 → Fin 12 → Int

private def natCoordinates (value : Vector Nat 12) (degree : Fin 12) : Int := value[degree.val]

private def degreeMask (degree power : Nat) : Int := if power = degree then 1 else 0

private def maskKernel (degree : Nat) : Kernel :=
  fun i j _ ↦ degreeMask degree (i.val + j.val)

private theorem finRange_values (width : Nat) :
    (List.finRange width).map Fin.val = List.range width := by
  induction width with
  | zero => rfl
  | succ width ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.range_succ, ← ih]
    rfl

private theorem sum_range_fin (width : Nat) (term : Nat → Int) :
    sumAlong (List.range width) term = sumAlong (List.finRange width) (fun i ↦ term i.val) := by
  change ((List.range width).map term).sum = ((List.finRange width).map fun i ↦ term i.val).sum
  rw [← finRange_values, List.map_map]
  rfl

private theorem cast_natSum (indices : List Nat) (term : Nat → Nat) :
    (natSum indices term : Int) = sumAlong indices (fun i ↦ (term i : Int)) := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    change ((term head + natSum tail term : Nat) : Int) =
      (term head : Int) + sumAlong tail (fun i ↦ (term i : Int))
    rw [Int.natCast_add, ih]

private theorem flatConvolution_as_mask (left right : Vector Nat 12) (degree : Nat)
    (output : Fin 12) :
    (convolution left right degree : Int) =
      coefficientProduct (maskKernel degree) (natCoordinates left) (natCoordinates right) output := by
  rw [flatConvolution_eq_sparse]
  unfold sparseDegreeSum
  simp only [cast_natSum, sum_range_fin]
  change sumAlong (List.finRange 12) _ = sumAlong (List.finRange 12) _
  apply congrArg (sumAlong (List.finRange 12))
  funext i
  apply congrArg (sumAlong (List.finRange 12))
  funext j
  change Int.ofNat (if i.val + j.val = degree then coefficient left i.val * coefficient right j.val else 0) =
    natCoordinates left i * natCoordinates right j * degreeMask degree (i.val + j.val)
  simp only [coordinate_inside, natCoordinates, degreeMask]
  split <;> simp

private def signedMask (power : Nat) (output : Fin 12) : Int :=
  if output.val < 6 then
    degreeMask output.val power + (-82) * degreeMask (output.val + 12) power +
      (-1476) * degreeMask (output.val + 18) power
  else
    degreeMask output.val power + 18 * degreeMask (output.val + 6) power +
      242 * degreeMask (output.val + 12) power

private theorem flatPower_as_signedMask : ∀ (power : Fin 23) (output : Fin 12),
    flatPower power.val output = signedMask power.val output := by
  decide

private theorem directFlatKernel_as_signedMask (i j output : Fin 12) :
    directFlatKernel i j output = signedMask (i.val + j.val) output :=
  flatPower_as_signedMask ⟨i.val + j.val, by omega⟩ output

private theorem matrix_linear_three (inputLeft inputRight : Fin 12 → Int) (output : Fin 12)
    (first second third : Kernel) (a b : Int) :
    coefficientProduct (fun i j k ↦ first i j k + a * second i j k + b * third i j k)
      inputLeft inputRight output =
      coefficientProduct first inputLeft inputRight output +
        a * coefficientProduct second inputLeft inputRight output +
        b * coefficientProduct third inputLeft inputRight output := by
  have term (i j : Fin 12) :
      inputLeft i * inputRight j * (first i j output + a * second i j output + b * third i j output) =
        inputLeft i * inputRight j * first i j output +
          a * (inputLeft i * inputRight j * second i j output) +
          b * (inputLeft i * inputRight j * third i j output) := by
    simp only [Int.mul_add]
    ac_rfl
  change sumAlong (List.finRange 12) (fun i ↦ sumAlong (List.finRange 12) (fun j ↦
    inputLeft i * inputRight j * (first i j output + a * second i j output + b * third i j output))) = _
  simp only [term, sumAlong_add, ← mul_sumAlong]
  rfl

private theorem signedConcrete_eq_coefficientProduct (left right : FlatBn) (output : Fin 12) :
    reducedCoefficient (convolution left right) output =
      coefficientProduct directFlatKernel (natCoordinates left)
        (natCoordinates right) output := by
  have equalAtOutput (kernel : Fin 12 → Fin 12 → Fin 12 → Int)
      (same : ∀ i j, directFlatKernel i j output = kernel i j output) :
      coefficientProduct directFlatKernel (natCoordinates left)
        (natCoordinates right) output =
      coefficientProduct kernel (natCoordinates left) (natCoordinates right) output := by
    change sumAlong (List.finRange 12) _ = sumAlong (List.finRange 12) _
    simp only [same]
  change (if output.val < 6 then
      (convolution left right output.val : Int) - 82 * convolution left right (output.val + 12) -
        1476 * convolution left right (output.val + 18)
    else (convolution left right output.val : Int) + 18 * convolution left right (output.val + 6) +
      242 * convolution left right (output.val + 12)) = _
  split
  · next low =>
      rw [equalAtOutput (fun i j k ↦ maskKernel output.val i j k +
          (-82) * maskKernel (output.val + 12) i j k + (-1476) * maskKernel (output.val + 18) i j k)
        (by intros; simp only [directFlatKernel_as_signedMask, signedMask, ite_eq_left low, maskKernel]),
        matrix_linear_three, ← flatConvolution_as_mask, ← flatConvolution_as_mask, ← flatConvolution_as_mask]
      omega
  · next high =>
      rw [equalAtOutput (fun i j k ↦ maskKernel output.val i j k +
          18 * maskKernel (output.val + 6) i j k + 242 * maskKernel (output.val + 12) i j k)
        (by intros; simp only [directFlatKernel_as_signedMask, signedMask, ite_eq_right high, maskKernel]),
        matrix_linear_three, ← flatConvolution_as_mask, ← flatConvolution_as_mask, ← flatConvolution_as_mask]

private theorem flatProduct_coefficient_mod (left right : FlatBn) (output : Fin 12) :
    ((flatProduct left right)[output.val] : Int) =
      coefficientProduct directFlatKernel (natCoordinates left)
        (natCoordinates right) output % (Bn254.q : Int) := by
  rw [flatProduct_coefficient, signedConcrete_eq_coefficientProduct]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

private abbrev Residue (q : Int) := {value : Int // 0 ≤ value ∧ value < q}

private def reduce (q : Int) (positive : 0 < q) (value : Int) : Residue q :=
  ⟨value % q, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ positive⟩

private abbrev Tower (q : Int) := Fin 6 → Residue q × Residue q
private abbrev Flat (q : Int) := Fin 12 → Residue q

private def lower (i : Fin 6) : Fin 12 := ⟨i.val, by omega⟩
private def upper (i : Fin 6) : Fin 12 := ⟨i.val + 6, by omega⟩

private def toFlat (q shift : Int) (positive : 0 < q) (tower : Tower q) : Flat q := fun i ↦
  if lo : i.val < 6 then
    let (real, imag) := tower ⟨i.val, lo⟩
    reduce q positive (real.val - shift * imag.val)
  else
    (tower ⟨i.val - 6, by omega⟩).2

private theorem flat_lower (q shift : Int) (positive : 0 < q) (tower : Tower q) (i : Fin 6) :
    toFlat q shift positive tower (lower i) =
      reduce q positive ((tower i).1.val - shift * (tower i).2.val) := by
  have small : (lower i).val < 6 := i.isLt
  unfold toFlat
  rw [dite_eq_left small]
  change (let (real, imag) := tower i; reduce q positive (real.val - shift * imag.val)) = _
  cases tower i
  rfl

private theorem flat_upper (q shift : Int) (positive : 0 < q) (tower : Tower q) (i : Fin 6) :
    toFlat q shift positive tower (upper i) = (tower i).2 := by
  have high : ¬ i.val + 6 < 6 := by omega
  simp only [toFlat, upper, dite_eq_right high, Nat.add_sub_cancel]

private abbrev bnToFlat : Tower (Bn254.q : Int) → Flat (Bn254.q : Int) :=
  toFlat Bn254.q 9 (by decide)

private abbrev CanonicalTower := Tower (Bn254.q : Int)
private abbrev CanonicalFlat := Flat (Bn254.q : Int)

/-- Recover a canonical BN254 tower from canonical flat coefficients. Slot `k` takes
the coefficients `c` at degree `k` and `d` at degree `k + 6` and returns the pair
`((c + 9d) mod Bn254.q, d)`. This undoes the coordinate map of `bnToFlat`. -/
private def bnFromFlat (flat : CanonicalFlat) : CanonicalTower := fun slot ↦
  let low := flat (lower slot)
  let high := flat (upper slot)
  (reduce Bn254.q (by decide) (low.val + 9 * high.val), high)

/-- `bnFromFlat` after `bnToFlat` returns every canonical BN254 tower unchanged. -/
private theorem bnFromFlat_toFlat (tower : CanonicalTower) :
    bnFromFlat (bnToFlat tower) = tower := by
  funext slot
  unfold bnFromFlat bnToFlat
  dsimp only
  rw [flat_lower, flat_upper]
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change ((((tower slot).1.val - 9 * (tower slot).2.val) % Bn254.q) + 9 * (tower slot).2.val) %
      Bn254.q = (tower slot).1.val
  rw [Int.emod_add_emod, Int.sub_add_cancel,
    Int.emod_eq_of_lt (tower slot).1.property.1 (tower slot).1.property.2]

/-- `bnToFlat` after `bnFromFlat` returns every canonical BN254 flat vector unchanged. -/
private theorem bnToFlat_fromFlat (flat : CanonicalFlat) : bnToFlat (bnFromFlat flat) = flat := by
  funext degree
  unfold bnToFlat
  by_cases low : degree.val < 6
  · let slot : Fin 6 := ⟨degree.val, low⟩
    have atLower : lower slot = degree := rfl
    rw [← atLower, flat_lower]
    apply Subtype.ext
    change ((((flat (lower slot)).val + 9 * (flat (upper slot)).val) % Bn254.q) -
        9 * (flat (upper slot)).val) % Bn254.q = (flat (lower slot)).val
    rw [Int.emod_sub_emod, Int.add_sub_cancel,
      Int.emod_eq_of_lt (flat _).property.1 (flat _).property.2]
  · let slot : Fin 6 := ⟨degree.val - 6, by omega⟩
    have atUpper : upper slot = degree := Fin.ext (by simp only [upper, slot]; omega)
    rw [← atUpper, flat_upper]
    rfl

private def evenSlot (slot : Fin 6) : Fin 12 := ⟨2 * slot.val, by omega⟩
private def oddSlot (slot : Fin 6) : Fin 12 := ⟨2 * slot.val + 1, by omega⟩

private def interleave (pairs : Fin 6 → Int × Int) (input : Fin 12) : Int :=
  let slot : Fin 6 := ⟨input.val / 2, by omega⟩
  if input.val % 2 = 0 then (pairs slot).1 else (pairs slot).2

private def canonicalPairs (tower : CanonicalTower) (slot : Fin 6) : Int × Int :=
  ((tower slot).1.val, (tower slot).2.val)

private theorem interleave_even (pairs : Fin 6 → Int × Int) (slot : Fin 6) :
    interleave pairs (evenSlot slot) = (pairs slot).1 := by
  have divide : (2 * slot.val) / 2 = slot.val := by omega
  have parity : (2 * slot.val) % 2 = 0 := by omega
  simp only [interleave, evenSlot, divide, parity, ite_true, Fin.eta]

private theorem interleave_odd (pairs : Fin 6 → Int × Int) (slot : Fin 6) :
    interleave pairs (oddSlot slot) = (pairs slot).2 := by
  have divide : (2 * slot.val + 1) / 2 = slot.val := by omega
  have parity : ¬ (2 * slot.val + 1) % 2 = 0 := by omega
  simp only [interleave, oddSlot, divide, ite_eq_right parity, Fin.eta]

private def pointMask (point input : Fin 12) : Int := if input = point then 1 else 0

private theorem lower_mask : ∀ (slot : Fin 6) (input : Fin 12),
    basisToFlat (lower slot) input =
      pointMask (evenSlot slot) input - 9 * pointMask (oddSlot slot) input := by
  decide

private theorem upper_mask : ∀ (slot : Fin 6) (input : Fin 12),
    basisToFlat (upper slot) input = pointMask (oddSlot slot) input := by
  decide

private theorem sumAlong_sub {α : Type} (indices : List α) (left right : α → Int) :
    sumAlong indices (fun x ↦ left x - right x) = sumAlong indices left - sumAlong indices right := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    change (left head - right head) + sumAlong tail (fun x ↦ left x - right x) =
      (left head + sumAlong tail left) - (right head + sumAlong tail right)
    rw [ih]
    omega

private theorem sumAlong_point {α : Type} [DecidableEq α] (indices : List α) (point : α)
    (term : α → Int) (unique : indices.Nodup) :
    sumAlong indices (fun x ↦ if x = point then term x else 0) =
      if point ∈ indices then term point else 0 := by
  induction indices with
  | nil =>
    change (0 : Int) = if point ∈ ([] : List α) then term point else 0
    simp
  | cons head tail ih =>
    rw [List.nodup_cons] at unique
    change (if head = point then term head else 0) +
      sumAlong tail (fun x ↦ if x = point then term x else 0) = _
    rw [ih unique.2]
    by_cases same : head = point
    · subst head
      simp [unique.1]
    · simp [same, Ne.symm same, List.mem_cons]

private theorem sum_mask (term : Fin 12 → Int) (point : Fin 12) :
    sumAlong (List.finRange 12) (fun input ↦ term input * pointMask point input) = term point := by
  have entry (input : Fin 12) : term input * pointMask point input =
      if input = point then term input else 0 := by
    unfold pointMask
    split <;> simp
  simp only [entry, sumAlong_point _ _ _ (List.nodup_finRange 12), List.mem_finRange, ite_true]

private theorem changeBasis_lower (pairs : Fin 6 → Int × Int) (slot : Fin 6) :
    changeBasis (interleave pairs) (lower slot) =
      (pairs slot).1 - 9 * (pairs slot).2 := by
  change sumAlong (List.finRange 12) (fun input ↦
    interleave pairs input * basisToFlat (lower slot) input) = _
  have factor (input : Fin 12) :
      interleave pairs input * (9 * pointMask (oddSlot slot) input) =
        9 * (interleave pairs input * pointMask (oddSlot slot) input) := by
    ac_rfl
  simp only [lower_mask, Int.mul_sub, factor, sumAlong_sub, ← mul_sumAlong,
    sum_mask, interleave_even, interleave_odd]

private theorem changeBasis_upper (pairs : Fin 6 → Int × Int) (slot : Fin 6) :
    changeBasis (interleave pairs) (upper slot) = (pairs slot).2 := by
  change sumAlong (List.finRange 12) (fun input ↦
    interleave pairs input * basisToFlat (upper slot) input) = _
  simp only [upper_mask, sum_mask, interleave_odd]

private theorem towerToFlat_eq_normalized_changeBasis (tower : CanonicalTower) (output : Fin 12) :
    (bnToFlat tower output).val =
      changeBasis (interleave (canonicalPairs tower)) output % (Bn254.q : Int) := by
  by_cases small : output.val < 6
  · let slot : Fin 6 := ⟨output.val, small⟩
    have atLower : lower slot = output := rfl
    rw [← atLower, changeBasis_lower]
    change (toFlat (Bn254.q : Int) 9 (by decide) tower (lower slot)).val = _
    rw [flat_lower]
    change ((tower slot).1.val - 9 * (tower slot).2.val) % (Bn254.q : Int) = _
    rfl
  · let slot : Fin 6 := ⟨output.val - 6, by omega⟩
    have atUpper : upper slot = output := Fin.ext (by change output.val - 6 + 6 = output.val; omega)
    rw [← atUpper, changeBasis_upper]
    change (toFlat (Bn254.q : Int) 9 (by decide) tower (upper slot)).val = _
    rw [flat_upper]
    exact (Int.emod_eq_of_lt (tower slot).2.property.1 (tower slot).2.property.2).symm

private def encodeCanonicalFlat (flat : CanonicalFlat) : Vector Nat 12 :=
  Vector.ofFn fun output ↦ (flat output).val.toNat

private theorem encodedCoordinates_eq (tower : CanonicalTower) :
    natCoordinates (encodeCanonicalFlat (bnToFlat tower)) =
      fun output ↦ changeBasis (interleave (canonicalPairs tower)) output % (Bn254.q : Int) := by
  funext output
  change ((Vector.ofFn (fun k ↦ (bnToFlat tower k).val.toNat))[output.val] : Int) = _
  rw [Vector.getElem_ofFn]
  change (((bnToFlat tower output).val.toNat : Nat) : Int) = _
  rw [Int.toNat_of_nonneg (bnToFlat tower output).property.1,
    towerToFlat_eq_normalized_changeBasis]

private def towerProductCoefficient (left right : CanonicalTower) (output : Fin 12) : Int :=
  coefficientProduct towerBasisProduct
    (interleave (canonicalPairs left)) (interleave (canonicalPairs right)) output

private theorem concreteFlatProduct_eq_towerCoefficient (left right : CanonicalTower) (output : Fin 12) :
    ((flatProduct (encodeCanonicalFlat (bnToFlat left))
      (encodeCanonicalFlat (bnToFlat right)))[output.val] : Int) =
        towerProductCoefficient left right output % (Bn254.q : Int) := by
  rw [flatProduct_coefficient_mod, encodedCoordinates_eq left, encodedCoordinates_eq right]
  exact normalizedProductAfterBasisChange (Bn254.q : Int)
    (interleave (canonicalPairs left)) (interleave (canonicalPairs right)) output

private def towerMonomial (slot : Fin 6) (real imag : Int) : CanonicalTower := fun i ↦
  let (a, b) := if i = slot then (real, imag) else (0, 0)
  (reduce Bn254.q (by decide) a, reduce Bn254.q (by decide) b)

private def towerProductMatches (left right : CanonicalTower) (expected : Array Nat) : Bool :=
  let flat := flatProduct (encodeCanonicalFlat (bnToFlat left)) (encodeCanonicalFlat (bnToFlat right))
  let tower : Vector Nat 12 := Vector.ofFn fun output ↦
    (towerProductCoefficient left right output % (Bn254.q : Int)).toNat
  flat.toArray == expected && tower.toArray == expected

#guard towerProductMatches (towerMonomial 0 3 5) (towerMonomial 0 7 11)
  #[Bn254.q - 646, 0, 0, 0, 0, 0, 68, 0, 0, 0, 0, 0]

#guard towerProductMatches (towerMonomial 4 2 3) (towerMonomial 5 5 7)
  #[0, 0, 0, Bn254.q - 2378, 0, 0, 0, 0, 0, 250, 0, 0]

#guard
  let tower : CanonicalTower := fun slot ↦
    (reduce Bn254.q (by decide) (slot.val + 2),
      reduce Bn254.q (by decide) (Bn254.q - slot.val - 1))
  let recovered := bnFromFlat (bnToFlat tower)
  (List.finRange 6).all fun slot ↦
    (recovered slot).1.val == (tower slot).1.val && (recovered slot).2.val == (tower slot).2.val

#guard
  let flat : CanonicalFlat := fun degree ↦ reduce Bn254.q (by decide) (Bn254.q - degree.val - 1)
  encodeCanonicalFlat (bnToFlat (bnFromFlat flat)) == encodeCanonicalFlat flat

end BnTowerProduct

end STFSpec.Field
