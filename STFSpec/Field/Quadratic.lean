/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

/-!
# Raw quadratic field data

Library `EthField`. The two coefficients follow the order of the
optimized py-ecc FQ2 carrier. Spec guidance `STFSpec/informal/modules/EthField.md`
R4 and §§3, 5 and 7.
-/

namespace STFSpec.Field

/-- The selected coefficient of the relation `i² = beta`. -/
class QuadNonResidue (F : Type) where
  beta : F

/-- The supplied coefficients of `c0 + c1 * i`, in that order. -/
structure Fp2 (F : Type) [QuadNonResidue F] where
  c0 : F
  c1 : F

end STFSpec.Field
