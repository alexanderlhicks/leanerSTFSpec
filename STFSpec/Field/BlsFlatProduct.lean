/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Field.Moduli
import Init.Data.Vector.Basic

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

end STFSpec.Field
