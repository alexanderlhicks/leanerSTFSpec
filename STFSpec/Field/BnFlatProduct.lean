/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Field.Moduli
import Init.Data.Vector.Basic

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

end STFSpec.Field
