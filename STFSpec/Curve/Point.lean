/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

/-!
# Raw curve data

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

end STFSpec.Curve
