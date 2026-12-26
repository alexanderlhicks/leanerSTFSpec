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
# Flat BLS12-381 multiplication

Library `EthField`. The polynomial coefficients follow pinned py-ecc
`fields/field_properties.py:28–31`. The product reference uses the same
convolution and modulus reduction as `fields/optimized_field_elements.py:280–297`.
Spec guidance: `STFSpec/informal/modules/EthField.md` R4 and §§3, 4 and 7.
-/

namespace STFSpec.Field

/-- Twelve natural coefficients of a polynomial in `w`, in ascending degree order.
A coefficient may be at or above the base modulus. -/
private abbrev FlatBls := Vector Nat 12

/-- The coefficient of `value` at `degree`, or zero when `degree` is at least 12. -/
private def coefficient (value : FlatBls) (degree : Nat) : Nat :=
  value.toArray[degree]?.getD 0

/-- The coefficient at `degree` of the unreduced polynomial product of `left` and `right`.
It is zero for every degree above 22. -/
private def convolution (left right : FlatBls) (degree : Nat) : Nat :=
  (List.range 12).foldl (fun sum index ↦
    if index ≤ degree then sum + coefficient left index * coefficient right (degree - index)
    else sum) 0

/-- The integer coefficient at output degree `k` after the reduction of the convolution
`product` by `w¹² = 2w⁶ − 2`. For `k < 6` it is `c[k] − 2c[k+12] − 4c[k+18]`, and for
`6 ≤ k` it is `c[k] + 2c[k+6] + 2c[k+12]`, where `c` is `product`. One application of
the relation moves a term of degree 12–17 into the output. Degrees 18–22 need it twice. -/
private def reducedCoefficient (product : Nat → Nat) (degree : Fin 12) : Int :=
  if degree.val < 6 then
    (product degree.val : Int) - 2 * product (degree.val + 12) - 4 * product (degree.val + 18)
  else
    (product degree.val : Int) + 2 * product (degree.val + 6) + 2 * product (degree.val + 12)

/-- The private flat BLS12-381 product modulo `w¹² − 2w⁶ + 2`. Output coefficient `k` is
`reducedCoefficient (convolution left right) k` reduced modulo `Bls12381.q`. -/
private def flatProduct (left right : FlatBls) : FlatBls :=
  Vector.ofFn fun degree ↦
    (reducedCoefficient (convolution left right) degree % (Bls12381.q : Int)).toNat

/-- Each output coefficient of `flatProduct` is the reduced convolution coefficient modulo
`Bls12381.q`. -/
private theorem flatProduct_coefficient (left right : FlatBls) (degree : Fin 12) :
    (flatProduct left right)[degree.val] =
      (reducedCoefficient (convolution left right) degree % (Bls12381.q : Int)).toNat := by
  unfold flatProduct
  rw [Vector.getElem_ofFn]

/-- Each output coefficient of `flatProduct` is strictly below `Bls12381.q`. -/
private theorem flatProduct_canonical (left right : FlatBls) (degree : Fin 12) :
    (flatProduct left right)[degree.val] < Bls12381.q := by
  rw [flatProduct_coefficient]
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact Int.emod_lt_of_pos _ (by decide)

/-- One reduction step at degree `offset + 12` subtracts `x ^ offset` times
`x ^ 12 - 2 * x ^ 6 + 2`. -/
private theorem flatProduct_reduction_first (x : Int) (offset : Nat) :
    x ^ (offset + 12) - (2 * x ^ (offset + 6) - 2 * x ^ offset) =
      x ^ offset * (x ^ 12 - 2 * x ^ 6 + 2) := by
  simp only [Int.pow_add, Int.mul_add, Int.mul_sub]
  have middle : 2 * (x ^ offset * x ^ 6) = x ^ offset * (2 * x ^ 6) := by ac_rfl
  have constant : 2 * x ^ offset = x ^ offset * 2 := Int.mul_comm _ _
  omega

/-- Two reduction steps at degree `offset + 18` subtract `x ^ (offset + 6) + 2 * x ^ offset`
times `x ^ 12 - 2 * x ^ 6 + 2`. -/
private theorem flatProduct_reduction_second (x : Int) (offset : Nat) :
    x ^ (offset + 18) - (2 * x ^ (offset + 6) - 4 * x ^ offset) =
      (x ^ (offset + 6) + 2 * x ^ offset) * (x ^ 12 - 2 * x ^ 6 + 2) := by
  have raised := flatProduct_reduction_first x (offset + 6)
  have raised' : x ^ (offset + 18) - (2 * x ^ (offset + 12) - 2 * x ^ (offset + 6)) =
      x ^ (offset + 6) * (x ^ 12 - 2 * x ^ 6 + 2) := by
    simpa only [Nat.add_assoc] using raised
  calc
    _ = (x ^ (offset + 18) - (2 * x ^ (offset + 12) - 2 * x ^ (offset + 6))) +
        2 * (x ^ (offset + 12) - (2 * x ^ (offset + 6) - 2 * x ^ offset)) := by omega
    _ = _ := by
      rw [raised', flatProduct_reduction_first, Int.add_mul, Int.mul_assoc]

/-- The flat value with coefficient one at `degree` and zero at every other degree. -/
private def monomial (degree : Nat) : FlatBls :=
  Vector.ofFn fun i ↦ if i.val = degree then 1 else 0

#guard (flatProduct (monomial 2) (monomial 3)).toArray == (monomial 5).toArray
#guard (flatProduct (monomial 1) (monomial 11)).toArray ==
  #[Bls12381.q - 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]
#guard (flatProduct (monomial 7) (monomial 11)).toArray ==
  #[Bls12381.q - 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]
#guard (flatProduct (monomial 11) (monomial 11)).toArray ==
  #[0, 0, 0, 0, Bls12381.q - 4, 0, 0, 0, 0, 0, 2, 0]

section BlsTowerProduct

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- The coefficient at `output` of the flat monomial `w^degree`. It is one when
`output = degree` and zero otherwise. -/
private def basisMonomial (degree output : Nat) : Int := if output = degree then 1 else 0

/-- The coefficient at `output` of `w^degree` after reduction by `w¹² = 2w⁶ − 2`. The closed
form is exact below degree 24, so it covers every product of two flat basis monomials. -/
private def flatPower (degree : Nat) (output : Fin 12) : Int :=
  if degree < 12 then basisMonomial degree output.val
  else if degree < 18 then
    2 * basisMonomial (degree - 6) output.val - 2 * basisMonomial (degree - 12) output.val
  else
    2 * basisMonomial (degree - 12) output.val - 4 * basisMonomial (degree - 18) output.val

/-- The coefficient at flat degree `output` of the product of two tower basis elements. Index
`2k` stands for `wᵏ` and index `2k + 1` for `i·wᵏ`. The product uses `i² = −1` and
`w⁶ = 1 + i`, and the result is written in the flat basis through `i = w⁶ − 1`. -/
private def towerBasisProduct (left right output : Fin 12) : Int :=
  let degree := left.val / 2 + right.val / 2
  let imag := left.val % 2 + right.val % 2
  let realCoeff : Int := if imag = 0 then 1 else if imag = 2 then -1 else 0
  let imagCoeff : Int := if imag = 1 then 1 else 0
  let (target, realCoeff, imagCoeff) :=
    if degree < 6 then (degree, realCoeff, imagCoeff)
    else (degree - 6, realCoeff - imagCoeff, realCoeff + imagCoeff)
  (realCoeff - imagCoeff) * basisMonomial target output.val +
    imagCoeff * basisMonomial (target + 6) output.val

/-- The `output` coefficient of the bilinear product of two coefficient vectors. The entry
`kernel i j output` is the `output` coefficient of the product of basis elements `i` and `j`. -/
private def coefficientProduct (kernel : Fin 12 → Fin 12 → Fin 12 → Int)
    (left right : Fin 12 → Int) (output : Fin 12) : Int :=
  ((List.finRange 12).map fun i ↦
    ((List.finRange 12).map fun j ↦ left i * right j * kernel i j output).sum).sum

/-- The twelve basis indices in ascending order. -/
private abbrev indices : List (Fin 12) := List.finRange 12

/-- The integer sum of `f` over the list `xs`. -/
private def sumAlong {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map f).sum

/-- A sum of pointwise sums is the sum of the two sums. -/
private theorem sumAlong_add {α : Type} (xs : List α) (f g : α → Int) :
    sumAlong xs (fun x ↦ f x + g x) = sumAlong xs f + sumAlong xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumAlong, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ac_rfl

/-- A constant factor on the left moves inside a sum. -/
private theorem mul_sumAlong {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    a * sumAlong xs f = sumAlong xs (fun x ↦ a * f x) := by
  induction xs with
  | nil => exact Int.mul_zero _
  | cons x xs ih =>
    simp only [sumAlong, List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.mul_add, ih]

/-- A constant factor on the right moves inside a sum. -/
private theorem sumAlong_mul {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    sumAlong xs f * a = sumAlong xs (fun x ↦ f x * a) := by
  simpa only [Int.mul_comm] using mul_sumAlong xs a f

/-- The sum of the zero function is zero. -/
private theorem sumAlong_zero {α : Type} (xs : List α) : sumAlong xs (fun _ ↦ 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumAlong, List.map_cons, List.sum_cons, Int.zero_add] at ih ⊢; exact ih

/-- Two nested finite sums can be exchanged. -/
private theorem sumAlong_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumAlong xs (fun x ↦ sumAlong ys (f x)) =
      sumAlong ys (fun y ↦ sumAlong xs (fun x ↦ f x y)) := by
  induction xs with
  | nil => exact (sumAlong_zero ys).symm
  | cons x xs ih =>
    change sumAlong ys (f x) + sumAlong xs (fun x ↦ sumAlong ys (f x)) =
      sumAlong ys (fun y ↦ f x y + sumAlong xs (fun x ↦ f x y))
    rw [ih, sumAlong_add]

/-- Four nested sums over `xs`, `ys`, `is` and `js` reorder so that the sums over `is` and `js`
are outermost. -/
private theorem sumAlong_four {α β γ δ : Type} (xs : List α) (ys : List β) (is : List γ)
    (js : List δ) (f : α → β → γ → δ → Int) :
    sumAlong xs (fun x ↦ sumAlong ys (fun y ↦ sumAlong is (fun i ↦ sumAlong js (f x y i)))) =
      sumAlong is (fun i ↦ sumAlong js (fun j ↦
        sumAlong xs (fun x ↦ sumAlong ys (fun y ↦ f x y i j)))) := by
  calc
    _ = sumAlong xs (fun x ↦ sumAlong is (fun i ↦
          sumAlong ys (fun y ↦ sumAlong js (f x y i)))) := by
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

/-- The coefficient at flat degree `output` of tower basis element `input`. Element `2k` is `wᵏ`,
and element `2k + 1` is `i·wᵏ = w^(k+6) − wᵏ`. -/
private def basisToFlat (output input : Fin 12) : Int :=
  let degree := input.val / 2
  if input.val % 2 = 0 then basisMonomial degree output.val
  else basisMonomial (degree + 6) output.val - basisMonomial degree output.val

/-- The flat basis kernel. The product of `w^left` and `w^right` has coefficient
`flatPower (left + right) output` at `output`. -/
private def directFlatKernel (left right output : Fin 12) : Int :=
  flatPower (left.val + right.val) output

/-- The `output` coefficient of the flat product of tower basis elements `left` and `right`,
after both are written in the flat basis. The zero tests skip vanishing terms. -/
private def productAfterBasisChange (left right output : Fin 12) : Int :=
  sumAlong indices fun p ↦
    let a := basisToFlat p left
    if a = 0 then 0 else
      sumAlong indices fun q ↦
        let b := basisToFlat q right
        if b = 0 then 0 else a * b * directFlatKernel p q output

/-- Without its zero tests, `productAfterBasisChange` is the double sum over all pairs of flat
basis elements. -/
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

/-- For all 12³ index triples, the flat product of two tower basis elements after the basis
change equals `towerBasisProduct`. The kernel checks every case. -/
private theorem productAfterBasisChange_eq :
    ∀ left right output : Fin 12,
      productAfterBasisChange left right output = towerBasisProduct left right output := by
  decide

/-- The flat coefficient at `output` of the tower coefficient vector `vector`. -/
private def changeBasis (vector : Fin 12 → Int) (output : Fin 12) : Int :=
  sumAlong indices (fun input ↦ vector input * basisToFlat output input)

/-- Bilinearity extends the basis equation. The flat product of two basis-changed tower vectors
has the same coefficients as their tower product. -/
private theorem flatProductAfterBasisChange (left right : Fin 12 → Int) (output : Fin 12) :
    coefficientProduct directFlatKernel (changeBasis left) (changeBasis right) output =
      coefficientProduct towerBasisProduct left right output := by
  change sumAlong indices (fun p ↦ sumAlong indices (fun q ↦
      changeBasis left p * changeBasis right q * directFlatKernel p q output)) =
    sumAlong indices (fun i ↦ sumAlong indices (fun j ↦
      left i * right j * towerBasisProduct i j output))
  have expanded (p q : Fin 12) :
      changeBasis left p * changeBasis right q * directFlatKernel p q output =
        sumAlong indices (fun i ↦ sumAlong indices (fun j ↦
          (left i * basisToFlat p i * (right j * basisToFlat q j)) *
            directFlatKernel p q output)) := by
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

/-- Termwise agreement modulo `q` gives agreement of the sums modulo `q`. -/
private theorem sumAlong_residues {α : Type} (xs : List α) (q : Int) (f g : α → Int)
    (agrees : ∀ x, f x % q = g x % q) : sumAlong xs f % q = sumAlong xs g % q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + sumAlong xs f) % q = (g x + sumAlong xs g) % q
    rw [Int.add_emod, agrees x, ih, ← Int.add_emod]

/-- Products of factors that agree modulo `q` agree modulo `q`. -/
private theorem mul_residues (q a b c d : Int) (left : a % q = c % q) (right : b % q = d % q) :
    (a * b) % q = (c * d) % q := by
  rw [Int.mul_emod, left, right, ← Int.mul_emod]

/-- Replacing both inputs of `coefficientProduct` by vectors that agree with them modulo `q`
keeps the result modulo `q`. -/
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

/-- The basis-change equation holds modulo `q` after each flat input coefficient is reduced
modulo `q`. -/
private theorem normalizedProductAfterBasisChange (q : Int) (left right : Fin 12 → Int)
    (output : Fin 12) :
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

/-- The natural sum of `term` over `indices`. -/
private def natSum (indices : List Nat) (term : Nat → Nat) : Nat := (indices.map term).sum

/-- The sum of `left i * right j` over all `i, j < width` with `i + j = degree`. -/
private def sparseDegreeSum (width : Nat) (left right : Nat → Nat) (degree : Nat) : Nat :=
  natSum (List.range width) fun i ↦ natSum (List.range width) fun j ↦
    if i + j = degree then left i * right j else 0

/-- An accumulating left fold equals its initial value plus the natural sum of its terms. -/
private theorem fold_add_eq_sum (indices : List Nat) (term : Nat → Nat) (initial : Nat) :
    indices.foldl (fun sum index ↦ sum + term index) initial = initial + natSum indices term := by
  induction indices generalizing initial with
  | nil => simp [natSum]
  | cons head tail ih => simp [natSum, ← Nat.add_assoc, ih]

/-- A function that vanishes away from `target` sums over `[0, width)` to its value at `target`
when `target < width`, and to zero otherwise. -/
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

/-- If `right` vanishes from `width` on, the row at `i` of `sparseDegreeSum` is
`left i * right (degree - i)` when `i ≤ degree`, and zero otherwise. -/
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

/-- The guarded fold that `convolution` uses equals `sparseDegreeSum` when `right` vanishes
from `width` on. -/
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

/-- `coefficient` is zero at every degree from 12 on. -/
private theorem coordinate_outside (value : Vector Nat 12) (degree : Nat) (outside : 12 ≤ degree) :
    coefficient value degree = 0 := by
  change value.toArray[degree]?.getD 0 = 0
  simp only [Vector.getElem?_toArray, Vector.getElem?_eq_none outside, Option.getD_none]

/-- `coefficient` reads the stored entry at every degree below 12. -/
private theorem coordinate_inside (value : Vector Nat 12) (degree : Fin 12) :
    coefficient value degree.val = value[degree.val] := by
  change value.toArray[degree.val]?.getD 0 = value[degree.val]
  simp [getElem?_pos, degree.isLt]

/-- The flat `convolution` is `sparseDegreeSum` over twelve coefficients. -/
private theorem flatConvolution_eq_sparse (left right : Vector Nat 12) (degree : Nat) :
    convolution left right degree =
      sparseDegreeSum 12 (coefficient left) (coefficient right) degree :=
  convolution_eq_sparse 12 (coefficient left) (coefficient right) degree (coordinate_outside right)

/-- A product kernel on twelve basis indices. The entry `kernel i j k` is the coefficient at `k`
of the product of basis elements `i` and `j`. -/
private abbrev Kernel := Fin 12 → Fin 12 → Fin 12 → Int

/-- The stored flat coefficients, cast to integers. -/
private def natCoordinates (value : Vector Nat 12) (degree : Fin 12) : Int := value[degree.val]

/-- One when `power = degree`, zero otherwise. -/
private def degreeMask (degree power : Nat) : Int := if power = degree then 1 else 0

/-- The kernel that keeps the basis pairs whose degrees sum to `degree`, at every output. -/
private def maskKernel (degree : Nat) : Kernel :=
  fun i j _ ↦ degreeMask degree (i.val + j.val)

/-- The values of `List.finRange width` form `List.range width`. -/
private theorem finRange_values (width : Nat) :
    (List.finRange width).map Fin.val = List.range width := by
  induction width with
  | zero => rfl
  | succ width ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.range_succ, ← ih]
    rfl

/-- A sum over `List.range width` equals the sum of the same term over the values of
`List.finRange width`. -/
private theorem sum_range_fin (width : Nat) (term : Nat → Int) :
    sumAlong (List.range width) term = sumAlong (List.finRange width) (fun i ↦ term i.val) := by
  change ((List.range width).map term).sum = ((List.finRange width).map fun i ↦ term i.val).sum
  rw [← finRange_values, List.map_map]
  rfl

/-- The cast of a natural sum to `Int` is the sum of the casts. -/
private theorem cast_natSum (indices : List Nat) (term : Nat → Nat) :
    (natSum indices term : Int) = sumAlong indices (fun i ↦ (term i : Int)) := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    change ((term head + natSum tail term : Nat) : Int) =
      (term head : Int) + sumAlong tail (fun i ↦ (term i : Int))
    rw [Int.natCast_add, ih]

/-- The flat convolution at `degree`, cast to `Int`, is `coefficientProduct` with
`maskKernel degree` at any `output`. -/
private theorem flatConvolution_as_mask (left right : Vector Nat 12) (degree : Nat)
    (output : Fin 12) :
    (convolution left right degree : Int) =
      coefficientProduct (maskKernel degree) (natCoordinates left) (natCoordinates right)
        output := by
  rw [flatConvolution_eq_sparse]
  unfold sparseDegreeSum
  simp only [cast_natSum, sum_range_fin]
  change sumAlong (List.finRange 12) _ = sumAlong (List.finRange 12) _
  apply congrArg (sumAlong (List.finRange 12))
  funext i
  apply congrArg (sumAlong (List.finRange 12))
  funext j
  change Int.ofNat (if i.val + j.val = degree then
      coefficient left i.val * coefficient right j.val else 0) =
    natCoordinates left i * natCoordinates right j * degreeMask degree (i.val + j.val)
  simp only [coordinate_inside, natCoordinates, degreeMask]
  split <;> simp

/-- The coefficient at `output` of `w^power` in the closed form of `reducedCoefficient`. For
`output < 6` it is 1, −2 or −4 when `power` is `output`, `output + 12` or `output + 18`. For
`output ≥ 6` it is 1, 2 or 2 when `power` is `output`, `output + 6` or `output + 12`. It is
zero for every other power. -/
private def signedMask (power : Nat) (output : Fin 12) : Int :=
  if output.val < 6 then
    degreeMask output.val power + (-2) * degreeMask (output.val + 12) power +
      (-4) * degreeMask (output.val + 18) power
  else
    degreeMask output.val power + 2 * degreeMask (output.val + 6) power +
      2 * degreeMask (output.val + 12) power

/-- `flatPower` and `signedMask` agree at every power below 23 and every output degree. The
kernel checks every case. -/
private theorem flatPower_as_signedMask : ∀ (power : Fin 23) (output : Fin 12),
    flatPower power.val output = signedMask power.val output := by
  decide

/-- The flat basis kernel is `signedMask` at the sum of the two degrees. -/
private theorem directFlatKernel_as_signedMask (i j output : Fin 12) :
    directFlatKernel i j output = signedMask (i.val + j.val) output :=
  flatPower_as_signedMask ⟨i.val + j.val, by omega⟩ output

/-- `coefficientProduct` is linear in a kernel of the form `first + a * second + b * third`. -/
private theorem matrix_linear_three (inputLeft inputRight : Fin 12 → Int) (output : Fin 12)
    (first second third : Kernel) (a b : Int) :
    coefficientProduct (fun i j k ↦ first i j k + a * second i j k + b * third i j k)
      inputLeft inputRight output =
      coefficientProduct first inputLeft inputRight output +
        a * coefficientProduct second inputLeft inputRight output +
        b * coefficientProduct third inputLeft inputRight output := by
  have term (i j : Fin 12) :
      inputLeft i * inputRight j *
          (first i j output + a * second i j output + b * third i j output) =
        inputLeft i * inputRight j * first i j output +
          a * (inputLeft i * inputRight j * second i j output) +
          b * (inputLeft i * inputRight j * third i j output) := by
    simp only [Int.mul_add]
    ac_rfl
  change sumAlong (List.finRange 12) (fun i ↦ sumAlong (List.finRange 12) (fun j ↦
    inputLeft i * inputRight j *
      (first i j output + a * second i j output + b * third i j output))) = _
  simp only [term, sumAlong_add, ← mul_sumAlong]
  rfl

/-- The signed integer coefficient that `flatProduct` reduces modulo `Bls12381.q`. -/
private abbrev signedConcrete (left right : Vector Nat 12) (output : Fin 12) : Int :=
  reducedCoefficient (convolution left right) output

/-- The signed coefficient equals `coefficientProduct directFlatKernel` on the stored
coordinates. -/
private theorem signedConcrete_eq_coefficientProduct (left right : Vector Nat 12)
    (output : Fin 12) :
    signedConcrete left right output =
      coefficientProduct directFlatKernel (natCoordinates left) (natCoordinates right) output := by
  have equalAtOutput (kernel : Kernel)
      (h : ∀ i j, directFlatKernel i j output = kernel i j output) :
      coefficientProduct directFlatKernel (natCoordinates left) (natCoordinates right) output =
        coefficientProduct kernel (natCoordinates left) (natCoordinates right) output := by
    change sumAlong (List.finRange 12) _ = sumAlong (List.finRange 12) _
    simp only [h]
  change (if output.val < 6 then
      (convolution left right output.val : Int) - 2 * convolution left right (output.val + 12) -
        4 * convolution left right (output.val + 18)
    else (convolution left right output.val : Int) + 2 * convolution left right (output.val + 6) +
      2 * convolution left right (output.val + 12)) = _
  split
  · next low =>
      rw [equalAtOutput (fun i j k ↦ maskKernel output.val i j k +
            (-2) * maskKernel (output.val + 12) i j k + (-4) * maskKernel (output.val + 18) i j k)
        (by intros; simp only [directFlatKernel_as_signedMask, signedMask, ite_eq_left low,
          maskKernel]),
        matrix_linear_three, ← flatConvolution_as_mask, ← flatConvolution_as_mask,
        ← flatConvolution_as_mask]
      omega
  · next high =>
      rw [equalAtOutput (fun i j k ↦ maskKernel output.val i j k +
            2 * maskKernel (output.val + 6) i j k + 2 * maskKernel (output.val + 12) i j k)
        (by intros; simp only [directFlatKernel_as_signedMask, signedMask, ite_eq_right high,
          maskKernel]),
        matrix_linear_three, ← flatConvolution_as_mask, ← flatConvolution_as_mask,
        ← flatConvolution_as_mask]

/-- Each `flatProduct` coordinate is the natural residue of the kernel product modulo
`Bls12381.q`. -/
private theorem flatProduct_eq_coefficientProduct (left right : Vector Nat 12) (output : Fin 12) :
    (flatProduct left right)[output.val] =
      (coefficientProduct directFlatKernel (natCoordinates left) (natCoordinates right) output %
        (Bls12381.q : Int)).toNat := by
  rw [flatProduct_coefficient, ← signedConcrete_eq_coefficientProduct]

/-- Each `flatProduct` coordinate, cast to `Int`, is the kernel product modulo `Bls12381.q`. -/
private theorem flatProduct_coefficient_mod (left right : Vector Nat 12) (output : Fin 12) :
    ((flatProduct left right)[output.val] : Int) =
      coefficientProduct directFlatKernel (natCoordinates left) (natCoordinates right) output %
        (Bls12381.q : Int) := by
  rw [flatProduct_eq_coefficientProduct]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

/-- The integers in `[0, q)`. -/
private abbrev Residue (q : Int) := {value : Int // 0 ≤ value ∧ value < q}

/-- The residue of `value` modulo the positive integer `q`. -/
private def reduce (q : Int) (positive : 0 < q) (value : Int) : Residue q :=
  ⟨value % q, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ positive⟩

/-- Six pairs of residues modulo `q`. Slot `k` holds the real and imaginary parts of the `Fp2`
coefficient of `wᵏ` in `Fp2[w]/(w⁶ − ξ)`. -/
private abbrev Tower (q : Int) := Fin 6 → Residue q × Residue q

/-- Twelve residues modulo `q`, indexed by flat degree. -/
private abbrev Flat (q : Int) := Fin 12 → Residue q

/-- Slot `i` as flat degree `i`. -/
private def lower (i : Fin 6) : Fin 12 := ⟨i.val, by omega⟩

/-- Slot `i` as flat degree `i + 6`. -/
private def upper (i : Fin 6) : Fin 12 := ⟨i.val + 6, by omega⟩

/-- Write a tower in the flat basis with `i = w⁶ − shift`. The pair `(a, b)` at slot `k` gives
`(a − shift * b) mod q` at degree `k` and `b` at degree `k + 6`. -/
private def toFlat (q shift : Int) (positive : 0 < q) (tower : Tower q) : Flat q := fun i ↦
  if lo : i.val < 6 then
    let (real, imag) := tower ⟨i.val, lo⟩
    reduce q positive (real.val - shift * imag.val)
  else
    (tower ⟨i.val - 6, by omega⟩).2

/-- At degree `i`, `toFlat` gives `(a − shift * b) mod q` for the pair `(a, b)` at slot `i`. -/
private theorem flat_lower (q shift : Int) (positive : 0 < q) (tower : Tower q) (i : Fin 6) :
    toFlat q shift positive tower (lower i) =
      reduce q positive ((tower i).1.val - shift * (tower i).2.val) := by
  have small : (lower i).val < 6 := i.isLt
  unfold toFlat
  rw [dite_eq_left small]
  change (let (real, imag) := tower i; reduce q positive (real.val - shift * imag.val)) = _
  cases tower i
  rfl

/-- At degree `i + 6`, `toFlat` gives the second residue of the pair at slot `i`. -/
private theorem flat_upper (q shift : Int) (positive : 0 < q) (tower : Tower q) (i : Fin 6) :
    toFlat q shift positive tower (upper i) = (tower i).2 := by
  have high : ¬ i.val + 6 < 6 := by omega
  simp only [toFlat, upper, dite_eq_right high, Nat.add_sub_cancel]

/-- The BLS12-381 basis change. With `ξ = 1 + i`, the flat basis has `i = w⁶ − 1`. -/
private abbrev blsToFlat : Tower (Bls12381.q : Int) → Flat (Bls12381.q : Int) :=
  toFlat Bls12381.q 1 (by decide)

/-- Towers of canonical BLS12-381 base residues. -/
private abbrev CanonicalTower := Tower (Bls12381.q : Int)

/-- Flat vectors of canonical BLS12-381 base residues. -/
private abbrev CanonicalFlat := Flat (Bls12381.q : Int)

/-- The tower basis index `2k` of the real part at slot `k`. -/
private def evenSlot (slot : Fin 6) : Fin 12 := ⟨2 * slot.val, by omega⟩

/-- The tower basis index `2k + 1` of the imaginary part at slot `k`. -/
private def oddSlot (slot : Fin 6) : Fin 12 := ⟨2 * slot.val + 1, by omega⟩

/-- Six integer pairs as a tower coefficient vector. Index `2k` holds the first component of
pair `k`, and index `2k + 1` holds the second. -/
private def interleave (pairs : Fin 6 → Int × Int) (input : Fin 12) : Int :=
  let slot : Fin 6 := ⟨input.val / 2, by omega⟩
  if input.val % 2 = 0 then (pairs slot).1 else (pairs slot).2

/-- The integer values of the pairs of a canonical tower. -/
private def canonicalPairs (tower : CanonicalTower) (slot : Fin 6) : Int × Int :=
  ((tower slot).1.val, (tower slot).2.val)

/-- Index `2k` of `interleave` is the first component of pair `k`. -/
private theorem interleave_even (pairs : Fin 6 → Int × Int) (slot : Fin 6) :
    interleave pairs (evenSlot slot) = (pairs slot).1 := by
  have divide : (2 * slot.val) / 2 = slot.val := by omega
  have parity : (2 * slot.val) % 2 = 0 := by omega
  simp only [interleave, evenSlot, divide, parity, ite_true, Fin.eta]

/-- Index `2k + 1` of `interleave` is the second component of pair `k`. -/
private theorem interleave_odd (pairs : Fin 6 → Int × Int) (slot : Fin 6) :
    interleave pairs (oddSlot slot) = (pairs slot).2 := by
  have divide : (2 * slot.val + 1) / 2 = slot.val := by omega
  have parity : ¬ (2 * slot.val + 1) % 2 = 0 := by omega
  simp only [interleave, oddSlot, divide, ite_eq_right parity, Fin.eta]

/-- One when `input = point`, zero otherwise. -/
private def pointMask (point input : Fin 12) : Int := if input = point then 1 else 0

/-- At degree `k`, `basisToFlat` is one at index `2k`, minus one at index `2k + 1` and zero
elsewhere. The kernel checks every case. -/
private theorem lower_mask : ∀ (slot : Fin 6) (input : Fin 12),
    basisToFlat (lower slot) input =
      pointMask (evenSlot slot) input - pointMask (oddSlot slot) input := by
  decide

/-- At degree `k + 6`, `basisToFlat` is one at index `2k + 1` and zero elsewhere. The kernel
checks every case. -/
private theorem upper_mask : ∀ (slot : Fin 6) (input : Fin 12),
    basisToFlat (upper slot) input = pointMask (oddSlot slot) input := by
  decide

/-- A sum of pointwise differences is the difference of the sums. -/
private theorem sumAlong_sub {α : Type} (indices : List α) (left right : α → Int) :
    sumAlong indices (fun x ↦ left x - right x) =
      sumAlong indices left - sumAlong indices right := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    change (left head - right head) + sumAlong tail (fun x ↦ left x - right x) =
      (left head + sumAlong tail left) - (right head + sumAlong tail right)
    rw [ih]
    omega

/-- Over a duplicate-free list, a function that vanishes away from `point` sums to its value at
`point` when `point` is in the list, and to zero otherwise. -/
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

/-- The sum of `term` weighted by `pointMask point` over the twelve indices is `term point`. -/
private theorem sum_mask (term : Fin 12 → Int) (point : Fin 12) :
    sumAlong (List.finRange 12) (fun input ↦ term input * pointMask point input) = term point := by
  have entry (input : Fin 12) : term input * pointMask point input =
      if input = point then term input else 0 := by
    unfold pointMask
    split <;> simp
  simp only [entry, sumAlong_point _ _ _ (List.nodup_finRange 12), List.mem_finRange, ite_true]

/-- At degree `k`, the basis change of an interleaved vector is `a − b` for the pair `(a, b)` at
slot `k`. -/
private theorem changeBasis_lower (pairs : Fin 6 → Int × Int) (slot : Fin 6) :
    changeBasis (interleave pairs) (lower slot) = (pairs slot).1 - (pairs slot).2 := by
  change sumAlong (List.finRange 12) (fun input ↦
    interleave pairs input * basisToFlat (lower slot) input) = _
  simp only [lower_mask, Int.mul_sub, sumAlong_sub, sum_mask, interleave_even, interleave_odd]

/-- At degree `k + 6`, the basis change of an interleaved vector is `b` for the pair `(a, b)` at
slot `k`. -/
private theorem changeBasis_upper (pairs : Fin 6 → Int × Int) (slot : Fin 6) :
    changeBasis (interleave pairs) (upper slot) = (pairs slot).2 := by
  change sumAlong (List.finRange 12) (fun input ↦
    interleave pairs input * basisToFlat (upper slot) input) = _
  simp only [upper_mask, sum_mask, interleave_odd]

/-- Each coordinate of `blsToFlat` is the basis change of the interleaved canonical pairs,
reduced modulo `Bls12381.q`. -/
private theorem towerToFlat_eq_normalized_changeBasis (tower : CanonicalTower) (output : Fin 12) :
    (blsToFlat tower output).val =
      changeBasis (interleave (canonicalPairs tower)) output % (Bls12381.q : Int) := by
  by_cases small : output.val < 6
  · let slot : Fin 6 := ⟨output.val, small⟩
    have atLower : lower slot = output := rfl
    rw [← atLower, changeBasis_lower]
    change (toFlat (Bls12381.q : Int) 1 (by decide) tower (lower slot)).val = _
    rw [flat_lower]
    change ((tower slot).1.val - 1 * (tower slot).2.val) % (Bls12381.q : Int) = _
    rw [Int.one_mul]
    rfl
  · let slot : Fin 6 := ⟨output.val - 6, by omega⟩
    have atUpper : upper slot = output :=
      Fin.ext (by change output.val - 6 + 6 = output.val; omega)
    rw [← atUpper, changeBasis_upper]
    change (toFlat (Bls12381.q : Int) 1 (by decide) tower (upper slot)).val = _
    rw [flat_upper]
    exact (Int.emod_eq_of_lt (tower slot).2.property.1 (tower slot).2.property.2).symm

/-- The natural coefficients of a canonical flat value, in the input form of `flatProduct`. -/
private def encodeCanonicalFlat (flat : CanonicalFlat) : Vector Nat 12 :=
  Vector.ofFn fun output ↦ (flat output).val.toNat

/-- The integer coordinates of an encoded `blsToFlat` image are the reduced basis change of the
interleaved canonical pairs. -/
private theorem encodedCoordinates_eq (tower : CanonicalTower) :
    natCoordinates (encodeCanonicalFlat (blsToFlat tower)) =
      fun output ↦
        changeBasis (interleave (canonicalPairs tower)) output % (Bls12381.q : Int) := by
  funext output
  change ((Vector.ofFn (fun k ↦ (blsToFlat tower k).val.toNat))[output.val] : Int) = _
  rw [Vector.getElem_ofFn]
  change (((blsToFlat tower output).val.toNat : Nat) : Int) = _
  rw [Int.toNat_of_nonneg (blsToFlat tower output).property.1,
    towerToFlat_eq_normalized_changeBasis]

/-- The flat-basis coefficient at `output` of the tower product of two canonical towers, before
reduction modulo `Bls12381.q`. The product uses `i² = −1` and `w⁶ = 1 + i`. -/
private def towerProductCoefficient (left right : CanonicalTower) (output : Fin 12) : Int :=
  coefficientProduct towerBasisProduct
    (interleave (canonicalPairs left)) (interleave (canonicalPairs right)) output

/-- The R4 product equation for BLS12-381. For two canonical towers, every coordinate of
`flatProduct` on their encoded `blsToFlat` images equals the tower product coefficient modulo
`Bls12381.q`. -/
private theorem concreteFlatProduct_eq_towerCoefficient (left right : CanonicalTower)
    (output : Fin 12) :
    ((flatProduct (encodeCanonicalFlat (blsToFlat left))
      (encodeCanonicalFlat (blsToFlat right)))[output.val] : Int) =
        towerProductCoefficient left right output % (Bls12381.q : Int) := by
  rw [flatProduct_coefficient_mod, encodedCoordinates_eq left, encodedCoordinates_eq right]
  exact normalizedProductAfterBasisChange (Bls12381.q : Int)
    (interleave (canonicalPairs left)) (interleave (canonicalPairs right)) output

/-- The canonical tower with `real + imag * i` at `slot`, both parts reduced modulo `Bls12381.q`,
and zero at every other slot. -/
private def towerMonomial (slot : Fin 6) (real imag : Int) : CanonicalTower := fun i ↦
  let (a, b) := if i = slot then (real, imag) else (0, 0)
  (reduce Bls12381.q (by decide) a, reduce Bls12381.q (by decide) b)

/-- Check that both sides of the tower product equation give `expected` for `left` and
`right`. -/
private def towerProductMatches (left right : CanonicalTower) (expected : Array Nat) : Bool :=
  let flat :=
    flatProduct (encodeCanonicalFlat (blsToFlat left)) (encodeCanonicalFlat (blsToFlat right))
  let tower : Vector Nat 12 := Vector.ofFn fun output ↦
    (towerProductCoefficient left right output % (Bls12381.q : Int)).toNat
  flat.toArray == expected && tower.toArray == expected

#guard towerProductMatches (towerMonomial 0 3 5) (towerMonomial 0 7 11)
  #[Bls12381.q - 102, 0, 0, 0, 0, 0, 68, 0, 0, 0, 0, 0]

#guard towerProductMatches (towerMonomial 4 2 3) (towerMonomial 5 5 7)
  #[0, 0, 0, Bls12381.q - 58, 0, 0, 0, 0, 0, 18, 0, 0]

end BlsTowerProduct

end STFSpec.Field
