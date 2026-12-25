/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve.CompressError

/-!
# KZG validation errors

Library `EthPairing`. The diagnostics for the byte validators in EthPairing R5 and R6.
Spec guidance: `STFSpec/informal/modules/EthPairing.md` R5 and R6.
-/

namespace STFSpec.Pairing.Kzg

set_option genSizeOf false in
set_option genCtorIdx false in
/-- KZG input diagnostics, with the original codec diagnostic on an invalid G1 encoding. -/
inductive KzgError where
  | badLength (what : String)
  | invalidG1 (e : STFSpec.Curve.CompressError)
  | notInSubgroup
  | infinityNotCanonical
  | fieldElementTooLarge

end STFSpec.Pairing.Kzg
