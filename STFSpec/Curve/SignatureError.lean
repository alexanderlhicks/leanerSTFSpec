/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

/-!
# Signature errors

Library `EthCurve`. Shared ECDSA result carrier from EthCurve §5.
-/

namespace STFSpec.Curve

set_option genSizeOf false in
set_option genCtorIdx false in
/-- Diagnostic tags for the R10 recovery and R11 verification results. -/
inductive SignatureError where
  | notOnCurve
  | malformed
  | recoveredInfinity
  | invalid

end STFSpec.Curve
