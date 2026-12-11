/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import STFSpec.Curve

/-!
# Short-Weierstrass curve group operations

Interpret valid projective points in the Mathlib affine model over a supplied field.

Library `EthCurveMathlib`.
Spec guidance: `STFSpec/informal/modules/EthCurveMathlib.md`.
-/

namespace STFSpec.Curve

/-- Interpret the supplied short-Weierstrass coefficients in Mathlib. -/
def toMathlib {F : Type} [Zero F] (curve : Weierstrass F) : WeierstrassCurve F :=
  ⟨0, 0, 0, curve.a, curve.b⟩

namespace Proj

variable {F : Type} [Field F] [DecidableEq F]

private theorem normalized_nonsingular (curve : Weierstrass F)
    (discriminant : (toMathlib curve).Δ ≠ 0) (point : Proj F) (finite : point.z ≠ 0)
    (onCurve : isOnCurve curve point = true) :
    (toMathlib curve).toAffine.Nonsingular (point.x * point.z⁻¹) (point.y * point.z⁻¹) := by
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero discriminant).mp
  rw [WeierstrassCurve.Affine.equation_iff, ← div_eq_mul_inv, ← div_eq_mul_inv]
  simp only [toMathlib, zero_mul, add_zero]
  rw [Proj.isOnCurve_eq, ite_eq_right finite, decide_eq_true_eq] at onCurve
  field_simp [finite]
  simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm, mul_add] using onCurve

private theorem toAffine_nonsingular (curve : Weierstrass F)
    (discriminant : (toMathlib curve).Δ ≠ 0) (point : Proj F)
    (onCurve : isOnCurve curve point = true) {x y : F}
    (normalized : point.toAffine (fun z => z⁻¹) = .point x y) :
    (toMathlib curve).toAffine.Nonsingular x y := by
  rw [Proj.toAffine_eq] at normalized
  by_cases zero : point.z = 0
  · simp [zero] at normalized
  · simp only [ite_eq_right zero, Affine.point.injEq] at normalized
    rcases normalized with ⟨rfl, rfl⟩
    exact normalized_nonsingular curve discriminant point zero onCurve

private def pointOfAffine (point : Proj F) (curve : Weierstrass F)
    (discriminant : (toMathlib curve).Δ ≠ 0) (onCurve : isOnCurve curve point = true)
    (affine : Affine F) (normalized : point.toAffine (fun z => z⁻¹) = affine) :
    (toMathlib curve).toAffine.Point :=
  match affine with
  | .infinity => 0
  | .point x y => .some x y (toAffine_nonsingular curve discriminant point onCurve normalized)

/-- Interpret a valid projective point through `Proj.toAffine` with the field inverse.
Infinity maps to zero. A finite result gives a nonsingular affine point. -/
def toPoint (point : Proj F) (curve : Weierstrass F)
    (discriminant : (toMathlib curve).Δ ≠ 0) (onCurve : isOnCurve curve point = true) :
    (toMathlib curve).toAffine.Point :=
  pointOfAffine point curve discriminant onCurve (point.toAffine (fun z => z⁻¹)) rfl

private theorem toPoint_eq_of_toAffine (point : Proj F) (curve : Weierstrass F)
    (discriminant : (toMathlib curve).Δ ≠ 0) (onCurve : isOnCurve curve point = true)
    {affine : Affine F} (normalized : point.toAffine (fun z => z⁻¹) = affine) :
    point.toPoint curve discriminant onCurve =
      pointOfAffine point curve discriminant onCurve affine normalized := by
  cases normalized
  rfl

private theorem neg_on_curve (curve : Weierstrass F) (point : Proj F)
    (onCurve : isOnCurve curve point = true) : isOnCurve curve point.neg = true := by
  simpa [Proj.isOnCurve_eq, Proj.neg] using onCurve

/-- Projective negation corresponds to negation in the Mathlib affine group. -/
theorem toPoint_neg (point : Proj F) (curve : Weierstrass F)
    (discriminant : (toMathlib curve).Δ ≠ 0) (onCurve : isOnCurve curve point = true) :
    point.neg.toPoint curve discriminant (neg_on_curve curve point onCurve) =
      -point.toPoint curve discriminant onCurve := by
  by_cases zero : point.z = 0
  · have normalized : point.toAffine (fun z => z⁻¹) = .infinity := by
      simp only [Proj.toAffine_eq, ite_eq_left zero]
    have negNormalized : point.neg.toAffine (fun z => z⁻¹) = .infinity := by
      simp only [Proj.toAffine_eq, Proj.neg, ite_eq_left zero]
    rw [toPoint_eq_of_toAffine point.neg curve discriminant _ negNormalized,
      toPoint_eq_of_toAffine point curve discriminant onCurve normalized]
    exact (WeierstrassCurve.Affine.Point.neg_zero).symm
  · have normalized : point.toAffine (fun z => z⁻¹) =
        .point (point.x * point.z⁻¹) (point.y * point.z⁻¹) := by
      simp only [Proj.toAffine_eq, ite_eq_right zero]
    have negNormalized : point.neg.toAffine (fun z => z⁻¹) =
        .point (point.x * point.z⁻¹) (-point.y * point.z⁻¹) := by
      simp only [Proj.toAffine_eq, Proj.neg, ite_eq_right zero]
    rw [toPoint_eq_of_toAffine point.neg curve discriminant _ negNormalized,
      toPoint_eq_of_toAffine point curve discriminant onCurve normalized]
    dsimp only [pointOfAffine]
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp [toMathlib, WeierstrassCurve.Affine.negY]

end Proj

end STFSpec.Curve

namespace STFSpec.Curve.Proj

open WeierstrassCurve.Projective
open WeierstrassCurve.Projective.Point (toAffine_of_Z_eq_zero toAffine_of_Z_ne_zero toAffine_smul)

variable {F : Type}

private def coords (point : Proj F) : Fin 3 → F := ![point.x, point.y, point.z]

@[local simp] private theorem coords_x (point : Proj F) : coords point 0 = point.x := rfl
@[local simp] private theorem coords_y (point : Proj F) : coords point 1 = point.y := rfl
@[local simp] private theorem coords_z (point : Proj F) : coords point 2 = point.z := rfl

variable [Field F] [DecidableEq F]

private theorem finite_equation_iff (curve : Weierstrass F) (point : Proj F)
    (finite : point.z ≠ 0) :
    (toMathlib curve).toProjective.Equation (coords point) ↔ isOnCurve curve point = true := by
  rw [Proj.isOnCurve_eq, ite_eq_right finite, decide_eq_true_eq, WeierstrassCurve.Projective.equation_iff]
  simp only [toMathlib, coords_x, coords_y, coords_z, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

private theorem finite_nonsingular (curve : Weierstrass F)
    (disc : (toMathlib curve).Δ ≠ 0) (point : Proj F) (finite : point.z ≠ 0)
    (onCurve : isOnCurve curve point = true) :
    (toMathlib curve).toProjective.Nonsingular (coords point) := by
  exact (nonsingular_of_Z_ne_zero (show coords point 2 ≠ 0 from finite)).mpr (by
    simpa [div_eq_mul_inv] using normalized_nonsingular curve disc point finite onCurve)

private theorem toPoint_eq_projective_toAffine (curve : Weierstrass F)
    (disc : (toMathlib curve).Δ ≠ 0) (point : Proj F) (onCurve : isOnCurve curve point = true) :
    point.toPoint curve disc onCurve =
      WeierstrassCurve.Projective.Point.toAffine (toMathlib curve).toProjective (coords point) := by
  by_cases zero : point.z = 0
  · have normalized : point.toAffine (fun z => z⁻¹) = .infinity := by
      simp only [Proj.toAffine_eq, ite_eq_left zero]
    rw [toPoint_eq_of_toAffine point curve disc onCurve normalized,
      toAffine_of_Z_eq_zero (show coords point 2 = 0 from zero)]
    rfl
  · have normalized : point.toAffine (fun z => z⁻¹) =
        .point (point.x * point.z⁻¹) (point.y * point.z⁻¹) := by
      simp only [Proj.toAffine_eq, ite_eq_right zero]
    rw [toPoint_eq_of_toAffine point curve disc onCurve normalized,
      toAffine_of_Z_ne_zero (finite_nonsingular curve disc point zero onCurve)
        (show coords point 2 ≠ 0 from zero)]
    dsimp only [pointOfAffine]
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨(div_eq_mul_inv ..).symm, (div_eq_mul_inv ..).symm⟩

private theorem double_scaled (curve : Weierstrass F) (point : Proj F)
    (finite : point.z ≠ 0) (onCurve : isOnCurve curve point = true) :
    coords (Proj.double curve point) =
      point.z ^ 2 • (toMathlib curve).toProjective.dblXYZ (coords point) := by
  let w := (toMathlib curve).toProjective
  have eqn : w.Equation (coords point) := (finite_equation_iff curve point finite).mpr onCurve
  have xEq := dblX_eq' eqn
  have yEq := negDblY_eq' eqn
  have zEq : w.dblZ (coords point) = point.z * (point.y - -point.y) ^ 3 := by
    simp [w, dblZ, negY, toMathlib]
  have negYEq (Q : Fin 3 → F) : w.negY Q = -Q 1 := by
    simp [w, negY, toMathlib]
  have pxEq : MvPolynomial.eval (coords point) w.polynomialX =
      -(3 * point.x ^ 2 + curve.a * point.z ^ 2) := by
    rw [eval_polynomialX]
    simp [w, toMathlib]
  rw [pxEq, negYEq] at xEq yEq
  have a₁ : w.a₁ = 0 := rfl
  have a₂ : w.a₂ = 0 := rfl
  simp only [a₁, a₂, coords_x, coords_y, coords_z, zero_mul, sub_zero] at xEq yEq
  funext i
  fin_cases i
  · change (Proj.double curve point).x = point.z ^ 2 * w.dblXYZ (coords point) 0
    rw [dblXYZ_X]
    simp only [Proj.double_eq]
    linear_combination -point.z * xEq
  · change (Proj.double curve point).y = point.z ^ 2 * w.dblXYZ (coords point) 1
    rw [dblXYZ_Y, dblY, negYEq]
    change (Proj.double curve point).y = point.z ^ 2 * -(w.negDblY (coords point))
    simp only [Proj.double_eq]
    linear_combination yEq
  · change (Proj.double curve point).z = point.z ^ 2 * w.dblXYZ (coords point) 2
    rw [dblXYZ_Z, zEq]
    simp only [Proj.double_eq]
    ring

private theorem double_valid (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0)
    (point : Proj F) (onCurve : isOnCurve curve point = true) :
    isOnCurve curve (Proj.double curve point) = true := by
  by_cases zero : point.z = 0
  · simp [Proj.isOnCurve_eq, Proj.double_eq, zero]
  by_cases resultZero : (Proj.double curve point).z = 0
  · simp [Proj.isOnCurve_eq, resultZero]
  let w := (toMathlib curve).toProjective
  have valid := finite_nonsingular curve disc point zero onCurve
  have hDbl : w.Nonsingular (w.dblXYZ (coords point)) :=
    w.add_self _ ▸ nonsingular_add valid valid
  apply (finite_equation_iff curve _ resultZero).mp
  rw [double_scaled curve point zero onCurve]
  exact (equation_smul _ (pow_ne_zero 2 zero).isUnit).mpr hDbl.left

/-- Projective doubling corresponds to adding the affine-group point to itself. -/
theorem toPoint_double (point : Proj F) (curve : Weierstrass F)
    (disc : (toMathlib curve).Δ ≠ 0) (onCurve : isOnCurve curve point = true) :
    (Proj.double curve point).toPoint curve disc (double_valid curve disc point onCurve) =
      point.toPoint curve disc onCurve + point.toPoint curve disc onCurve := by
  rw [toPoint_eq_projective_toAffine, toPoint_eq_projective_toAffine]
  by_cases zero : point.z = 0
  · have resultZero : (Proj.double curve point).z = 0 := by simp [Proj.double_eq, zero]
    rw [toAffine_of_Z_eq_zero (show coords (Proj.double curve point) 2 = 0 from resultZero),
      toAffine_of_Z_eq_zero (show coords point 2 = 0 from zero), zero_add]
  · rw [double_scaled curve point zero onCurve, toAffine_smul _ (pow_ne_zero 2 zero).isUnit,
      ← add_self]
    have valid := finite_nonsingular curve disc point zero onCurve
    exact WeierstrassCurve.Projective.Point.toAffine_add valid valid

private theorem add_scaled (curve : Weierstrass F) (left right : Proj F)
    (leftFinite : left.z ≠ 0) (rightFinite : right.z ≠ 0)
    (differentX : left.x * right.z ≠ right.x * left.z)
    (leftValid : isOnCurve curve left = true) (rightValid : isOnCurve curve right = true) :
    coords (Proj.add curve left right) =
      (-((left.z * right.z) ^ 2)) •
        (toMathlib curve).toProjective.addXYZ (coords left) (coords right) := by
  let w := (toMathlib curve).toProjective
  have leftEq : w.Equation (coords left) :=
    (finite_equation_iff curve left leftFinite).mpr leftValid
  have rightEq : w.Equation (coords right) :=
    (finite_equation_iff curve right rightFinite).mpr rightValid
  have xEq := addX_eq' leftEq rightEq
  have yEq := negAddY_eq' leftEq rightEq
  have zEq := addZ_eq' leftEq rightEq
  have negYEq (Q : Fin 3 → F) : w.negY Q = -Q 1 := by
    simp [w, negY, toMathlib]
  have a₁ : w.a₁ = 0 := rfl
  have a₂ : w.a₂ = 0 := rfl
  simp only [a₁, a₂, coords_x, coords_y, coords_z, zero_mul, sub_zero, add_zero] at xEq yEq
  simp only [coords_x, coords_z] at zEq
  funext i
  fin_cases i
  · change (Proj.add curve left right).x =
      -((left.z * right.z) ^ 2) * w.addXYZ (coords left) (coords right) 0
    rw [addXYZ_X]
    simp only [Proj.add_eq, ite_eq_right leftFinite, ite_eq_right rightFinite,
      ite_eq_right differentX.symm]
    linear_combination xEq
  · change (Proj.add curve left right).y =
      -((left.z * right.z) ^ 2) * w.addXYZ (coords left) (coords right) 1
    rw [addXYZ_Y, addY, negYEq]
    change (Proj.add curve left right).y =
      -((left.z * right.z) ^ 2) * -(w.negAddY (coords left) (coords right))
    simp only [Proj.add_eq, ite_eq_right leftFinite, ite_eq_right rightFinite,
      ite_eq_right differentX.symm]
    linear_combination -yEq
  · change (Proj.add curve left right).z =
      -((left.z * right.z) ^ 2) * w.addXYZ (coords left) (coords right) 2
    rw [addXYZ_Z]
    simp only [Proj.add_eq, ite_eq_right leftFinite, ite_eq_right rightFinite,
      ite_eq_right differentX.symm]
    linear_combination (left.z * right.z) * zEq

private theorem add_valid (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0)
    (left right : Proj F) (leftValid : isOnCurve curve left = true)
    (rightValid : isOnCurve curve right = true) :
    isOnCurve curve (Proj.add curve left right) = true := by
  by_cases rightZero : right.z = 0
  · simpa only [Proj.add_eq, ite_eq_left rightZero] using leftValid
  by_cases leftZero : left.z = 0
  · simpa only [Proj.add_eq, ite_eq_right rightZero, ite_eq_left leftZero] using rightValid
  by_cases equalX : left.x * right.z = right.x * left.z
  · by_cases equalY : left.y * right.z = right.y * left.z
    · simpa only [Proj.add_eq, ite_eq_right rightZero, ite_eq_right leftZero,
        ite_eq_left equalX.symm, ite_eq_left equalY.symm] using
        double_valid curve disc left leftValid
    · simp [Proj.add_eq, ite_eq_right rightZero, ite_eq_right leftZero, ite_eq_left equalX.symm,
        ite_eq_right (Ne.symm equalY), Proj.isOnCurve_eq, Proj.infinity]
  by_cases resultZero : (Proj.add curve left right).z = 0
  · simp [Proj.isOnCurve_eq, resultZero]
  let w := (toMathlib curve).toProjective
  have leftNonsingular := finite_nonsingular curve disc left leftZero leftValid
  have rightNonsingular := finite_nonsingular curve disc right rightZero rightValid
  have different : ¬ coords left ≈ coords right := not_equiv_of_X_ne equalX
  have resultNonsingular : w.Nonsingular (w.addXYZ (coords left) (coords right)) :=
    w.add_of_not_equiv different ▸ nonsingular_add leftNonsingular rightNonsingular
  apply (finite_equation_iff curve _ resultZero).mp
  rw [add_scaled curve left right leftZero rightZero equalX leftValid rightValid]
  have scaleUnit : IsUnit (-((left.z * right.z) ^ 2)) :=
    (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero leftZero rightZero))).isUnit
  exact (equation_smul _ scaleUnit).mpr resultNonsingular.left

/-- Projective addition corresponds to addition in the Mathlib affine group. -/
theorem toPoint_add (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0)
    (left right : Proj F) (leftValid : isOnCurve curve left = true)
    (rightValid : isOnCurve curve right = true) :
    (Proj.add curve left right).toPoint curve disc
      (add_valid curve disc left right leftValid rightValid) =
      left.toPoint curve disc leftValid + right.toPoint curve disc rightValid := by
  simp only [toPoint_eq_projective_toAffine]
  by_cases rightZero : right.z = 0
  · rw [toAffine_of_Z_eq_zero (show coords right 2 = 0 from rightZero), add_zero]
    simp only [Proj.add_eq, ite_eq_left rightZero]
  by_cases leftZero : left.z = 0
  · rw [toAffine_of_Z_eq_zero (show coords left 2 = 0 from leftZero), zero_add]
    simp only [Proj.add_eq, ite_eq_right rightZero, ite_eq_left leftZero]
  have leftNonsingular := finite_nonsingular curve disc left leftZero leftValid
  have rightNonsingular := finite_nonsingular curve disc right rightZero rightValid
  rw [← WeierstrassCurve.Projective.Point.toAffine_add leftNonsingular rightNonsingular]
  by_cases equalX : left.x * right.z = right.x * left.z
  · by_cases equalY : left.y * right.z = right.y * left.z
    · have equiv : coords left ≈ coords right :=
        equiv_of_X_eq_of_Y_eq (show coords left 2 ≠ 0 from leftZero)
          (show coords right 2 ≠ 0 from rightZero) equalX equalY
      rw [add_of_equiv equiv]
      simp only [Proj.add_eq, ite_eq_right rightZero, ite_eq_right leftZero,
        ite_eq_left equalX.symm, ite_eq_left equalY.symm]
      rw [double_scaled curve left leftZero leftValid,
        toAffine_smul _ (pow_ne_zero 2 leftZero).isUnit]
    · have opposite := add_of_Y_ne leftNonsingular.left rightNonsingular.left
        (show coords left 2 ≠ 0 from leftZero) (show coords right 2 ≠ 0 from rightZero)
        equalX equalY
      rw [opposite]
      simp only [Proj.add_eq, ite_eq_right rightZero, ite_eq_right leftZero,
        ite_eq_left equalX.symm, ite_eq_right (Ne.symm equalY)]
      have sumZZero :
          (addU (coords left) (coords right) • (![0, 1, 0] : Fin 3 → F)) 2 = 0 :=
        mul_zero (addU (coords left) (coords right))
      rw [toAffine_of_Z_eq_zero (show coords (Proj.infinity : Proj F) 2 = 0 from rfl),
        toAffine_of_Z_eq_zero sumZZero]
  · rw [add_scaled curve left right leftZero rightZero equalX leftValid rightValid,
      toAffine_smul _ (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero leftZero rightZero))).isUnit,
      add_of_not_equiv (not_equiv_of_X_ne equalX)]

private noncomputable def affineImage (curve : Weierstrass F) (point : Proj F) :
    (toMathlib curve).toAffine.Point :=
  WeierstrassCurve.Projective.Point.toAffine (toMathlib curve).toProjective (coords point)

private theorem mulNat_valid_and_image (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0)
    (point : Proj F) (valid : isOnCurve curve point = true) (n : Nat) :
    isOnCurve curve (Proj.mulNat curve point n) = true ∧
      affineImage curve (Proj.mulNat curve point n) = n • affineImage curve point := by
  induction n using Nat.strongRecOn generalizing point with
  | ind n ih =>
    rw [Proj.mulNat_eq]
    by_cases zero : n = 0
    · subst n
      simp only [ite_true, zero_nsmul]
      refine ⟨by simp [Proj.isOnCurve_eq, Proj.infinity], ?_⟩
      exact WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero rfl
    by_cases one : n = 1
    · subst n
      simp [valid]
    simp only [ite_eq_right zero, ite_eq_right one]
    let doubled := Proj.double curve point
    let half := Proj.mulNat curve doubled (n / 2)
    have smaller : n / 2 < n := by omega
    have validDouble := double_valid curve disc point valid
    obtain ⟨validHalf, halfLaw⟩ := ih (n / 2) smaller doubled validDouble
    have doubleLaw : affineImage curve doubled = affineImage curve point + affineImage curve point := by
      simpa only [affineImage, toPoint_eq_projective_toAffine] using
        toPoint_double point curve disc valid
    have halfValue : affineImage curve half = (n / 2 * 2) • affineImage curve point := by
      calc
        affineImage curve half = (n / 2) • affineImage curve doubled := halfLaw
        _ = (n / 2) • ((2 : Nat) • affineImage curve point) := by rw [doubleLaw, two_nsmul]
        _ = (n / 2 * 2) • affineImage curve point := (mul_nsmul' _ _ _).symm
    by_cases even : n % 2 = 0
    · simp only [ite_eq_left even]
      have count : n / 2 * 2 = n := by omega
      exact ⟨validHalf, halfValue.trans (congrArg (fun amount : Nat ↦ amount • affineImage curve point) count)⟩
    · simp only [ite_eq_right even]
      have count : n / 2 * 2 + 1 = n := by omega
      refine ⟨add_valid curve disc half point validHalf valid, ?_⟩
      have addLaw : affineImage curve (Proj.add curve half point) =
          affineImage curve half + affineImage curve point := by
        simpa only [affineImage, toPoint_eq_projective_toAffine] using
          toPoint_add curve disc half point validHalf valid
      calc
        affineImage curve (Proj.add curve half point) =
            affineImage curve half + affineImage curve point := addLaw
        _ = (n / 2 * 2) • affineImage curve point + (1 : Nat) • affineImage curve point := by
          rw [halfValue, one_nsmul]
        _ = (n / 2 * 2 + 1) • affineImage curve point := (add_nsmul _ _ _).symm
        _ = n • affineImage curve point := by rw [count]

/-- Interpret the complete natural scalar multiplication of a valid projective point.
The result validity proof is supplied by the same induction. -/
theorem toPoint_mulNat (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0)
    (point : Proj F) (valid : isOnCurve curve point = true) (n : Nat) :
    (Proj.mulNat curve point n).toPoint curve disc (mulNat_valid_and_image curve disc point valid n).1 =
      n • point.toPoint curve disc valid := by
  simpa only [affineImage, toPoint_eq_projective_toAffine] using
    (mulNat_valid_and_image curve disc point valid n).2

private theorem toPoint_eq_zero_iff (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0)
    (point : Proj F) (valid : isOnCurve curve point = true) :
    point.toPoint curve disc valid = 0 ↔ point.z = 0 := by
  rw [toPoint_eq_projective_toAffine]
  by_cases zero : point.z = 0
  · rw [toAffine_of_Z_eq_zero (show coords point 2 = 0 from zero)]
    simp [zero]
  · rw [toAffine_of_Z_ne_zero (finite_nonsingular curve disc point zero valid)
      (show coords point 2 ≠ 0 from zero)]
    simp [zero]

/-- The raw subgroup test succeeds exactly when the supplied natural multiplier
sends the interpreted point to the Mathlib group identity. -/
theorem inSubgroup_iff (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0)
    (point : Proj F) (valid : isOnCurve curve point = true) (order : Nat) :
    Proj.inSubgroup curve order point = true ↔ order • point.toPoint curve disc valid = 0 := by
  change (Proj.mulNat curve point order).isInfinity = true ↔ _
  rw [Proj.isInfinity_iff, ← toPoint_eq_zero_iff curve disc
    (Proj.mulNat curve point order) (mulNat_valid_and_image curve disc point valid order).1,
    toPoint_mulNat curve disc point valid order]

end STFSpec.Curve.Proj

namespace STFSpec.Curve.Proj.Internal

variable {F : Type} [Field F] [DecidableEq F]

/-- Observe the infinity tag and both coordinates of an affine group element. -/
def affineCoordinates (curve : Weierstrass F) :
    (toMathlib curve).toAffine.Point → Affine F
  | .zero => .infinity
  | .some x y _ => .point x y

/-- The model point has exactly the coordinates of the executable normalization. -/
theorem affineCoordinates_toPoint (curve : Weierstrass F)
    (disc : (toMathlib curve).Δ ≠ 0) (p : Proj F) (valid : isOnCurve curve p = true) :
    affineCoordinates curve (p.toPoint curve disc valid) = p.toAffine Inv.inv := by
  cases normalized : p.toAffine Inv.inv with
  | infinity =>
    rw [toPoint_eq_of_toAffine p curve disc valid normalized]
    rfl
  | point x y =>
    rw [toPoint_eq_of_toAffine p curve disc valid normalized]
    rfl

/-- The four point facts that the MSM proof needs. Addition and scalar multiplication keep
on-curve points on the curve, infinity interprets as zero, and equal interpretations give equal
affine coordinates. -/
theorem msmObservation (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0) :
    (∀ p q : Proj F, isOnCurve curve p = true → isOnCurve curve q = true →
      isOnCurve curve (Proj.add curve p q) = true) ∧
    (∀ (p : Proj F), isOnCurve curve p = true → ∀ n : Nat,
      isOnCurve curve (Proj.mulNat curve p n) = true) ∧
    (∀ valid : isOnCurve curve (Proj.infinity : Proj F) = true,
      (Proj.infinity : Proj F).toPoint curve disc valid = 0) ∧
    (∀ (p q : Proj F) (hp : isOnCurve curve p = true) (hq : isOnCurve curve q = true),
      p.toPoint curve disc hp = q.toPoint curve disc hq →
      p.toAffine Inv.inv = q.toAffine Inv.inv) := by
  refine ⟨add_valid curve disc, fun p hp n => (mulNat_valid_and_image curve disc p hp n).1, ?_, ?_⟩
  · intro valid
    have norm : (Proj.infinity : Proj F).toAffine Inv.inv = .infinity := by
      simp only [Proj.toAffine_eq, Proj.infinity, ite_true]
    rw [toPoint_eq_of_toAffine (Proj.infinity : Proj F) curve disc valid norm]
    rfl
  · intro p q hp hq same
    simpa only [affineCoordinates_toPoint] using congrArg (affineCoordinates curve) same

end STFSpec.Curve.Proj.Internal
