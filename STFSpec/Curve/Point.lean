/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

/-!
# Curve data and point construction

Library `EthCurve`. The curve coefficients and point coordinates retain their
supplied values. Spec guidance `STFSpec/informal/modules/EthCurve.md` §§3, 5 and 7.
-/

namespace STFSpec.Curve

/-- Supplied short-Weierstrass coefficients. -/
structure Weierstrass (F : Type) where
  a : F
  b : F

/-- An affine point payload or the explicit infinity variant. -/
inductive Affine (F : Type) where
  | infinity
  | point (x y : F)

/-- Supplied homogeneous projective coordinates. -/
structure Proj (F : Type) where
  x : F
  y : F
  z : F

namespace Proj

/-- The canonical homogeneous infinity representative `(1, 1, 0)`.
See py_ecc `optimized_bn128/optimized_curve.py:54–56` and
`optimized_bls12_381/optimized_curve.py:62–64`. -/
def infinity {F : Type} [OfNat F 0] [OfNat F 1] : Proj F := ⟨1, 1, 0⟩

/-- Embed an affine point at unit `z` and map affine infinity to `infinity`. -/
def ofAffine {F : Type} [OfNat F 0] [OfNat F 1] : Affine F → Proj F
  | .infinity => infinity
  | .point x y => ⟨x, y, 1⟩

/-- Negate `y`, retaining the supplied `x` and `z` on every raw triple.
See py_ecc `optimized_bn128/optimized_curve.py:158–160` and
`optimized_bls12_381/optimized_curve.py:166–168`. -/
def neg {F : Type} [Neg F] (point : Proj F) : Proj F :=
  { point with y := -point.y }

end Proj

end STFSpec.Curve
