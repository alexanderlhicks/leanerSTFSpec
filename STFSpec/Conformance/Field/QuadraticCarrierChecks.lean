/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Field

/-!
# Quadratic coefficient carrier checks

Check the complete raw coefficients and selected dictionary through the
Field facade. Spec guidance `STFSpec/informal/modules/EthField.md` §§4 and 7.
-/

namespace STFSpec.Conformance.Field

open STFSpec.Field

private abbrev dictionaryConstructor (F : Type) : F → QuadNonResidue F :=
  @QuadNonResidue.mk F

private def coefficientConstructor (F : Type) (dictionary : QuadNonResidue F) :
    F → F → @Fp2 F dictionary :=
  @Fp2.mk F dictionary

private theorem dictionary_rebuild {F : Type} (dictionary : QuadNonResidue F) :
    dictionaryConstructor F dictionary.beta = dictionary :=
  rfl

private theorem coefficient_pair {F : Type} [QuadNonResidue F] (real imaginary : F) :
    let value : Fp2 F := ⟨real, imaginary⟩
    (value.c0, value.c1) = (real, imaginary) :=
  rfl

private theorem coefficient_rebuild {F : Type} [QuadNonResidue F] (value : Fp2 F) :
    (⟨value.c0, value.c1⟩ : Fp2 F) = value :=
  rfl

private def observe (beta real imaginary : Nat) : Nat × Nat × Nat :=
  letI : QuadNonResidue Nat := ⟨beta⟩
  let value : Fp2 Nat := ⟨real, imaginary⟩
  (QuadNonResidue.beta (F := Nat), value.c0, value.c1)

#guard observe 0 0 1 == (0, 0, 1)
#guard observe 11 1 0 == (11, 1, 0)
#guard observe 2 17 91 == (2, 17, 91)
#guard observe 100 17 91 == (100, 17, 91)

end STFSpec.Conformance.Field
