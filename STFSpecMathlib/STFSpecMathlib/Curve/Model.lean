/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import STFSpec.Curve

/-!
# Short-Weierstrass curves and negation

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
