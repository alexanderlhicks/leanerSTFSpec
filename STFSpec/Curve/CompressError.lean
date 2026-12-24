/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

/-!
# BLS12-381 compression errors

Library `EthCurve`. The diagnostic carrier for the compressed point codec in EthCurve R9.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` R9.
-/

namespace STFSpec.Curve

set_option genSizeOf false in
set_option genCtorIdx false in
/-- The four diagnostics used by the BLS12-381 compressed point codec. -/
inductive CompressError where
  | noCFlag
  | badInfinity
  | xNotCanonical
  | notOnCurve

end STFSpec.Curve
