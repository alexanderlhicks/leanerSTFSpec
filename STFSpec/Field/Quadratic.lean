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

namespace Fp2

/-- Add both stored coefficients in order using the supplied base addition. -/
def add {F : Type} [QuadNonResidue F] [Add F] (left right : Fp2 F) : Fp2 F :=
  ⟨left.c0 + right.c0, left.c1 + right.c1⟩

/-- Subtract both stored right coefficients from their left counterparts. -/
def sub {F : Type} [QuadNonResidue F] [Sub F] (left right : Fp2 F) : Fp2 F :=
  ⟨left.c0 - right.c0, left.c1 - right.c1⟩

/-- Negate both stored coefficients using the supplied base negation. -/
def neg {F : Type} [QuadNonResidue F] [Neg F] (value : Fp2 F) : Fp2 F :=
  ⟨-value.c0, -value.c1⟩

/-- Keep the real coefficient and negate the imaginary coefficient. -/
def conj {F : Type} [QuadNonResidue F] [Neg F] (value : Fp2 F) : Fp2 F :=
  ⟨value.c0, -value.c1⟩

/-- Multiply the raw coefficients with the direct quadratic formula (Q126).
Pinned py-ecc `fields/optimized_field_elements.py:280–297,420–433`. -/
def mul {F : Type} [QuadNonResidue F] [Add F] [Mul F]
    (a b : Fp2 F) : Fp2 F :=
  ⟨a.c0 * b.c0 + QuadNonResidue.beta * (a.c1 * b.c1),
    a.c0 * b.c1 + a.c1 * b.c0⟩

/-- The complete product uses the supplied beta and the two ordered cross terms. -/
theorem mul_eq {F : Type} [QuadNonResidue F] [Add F] [Mul F]
    (a b : Fp2 F) :
    Fp2.mul a b =
      ⟨a.c0 * b.c0 + QuadNonResidue.beta * (a.c1 * b.c1),
        a.c0 * b.c1 + a.c1 * b.c0⟩ := rfl

end Fp2

end STFSpec.Field
