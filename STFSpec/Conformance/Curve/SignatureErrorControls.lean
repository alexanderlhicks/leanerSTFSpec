/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve

/-!
# Signature error controls

Check all four nullary constructors in the Curve facade and their declaration order.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` §§4 and 5.
-/

namespace STFSpec.Conformance.Curve.SignatureErrorControls

open STFSpec.Curve

private def observe : SignatureError → Nat
  | .notOnCurve => 0
  | .malformed => 1
  | .recoveredInfinity => 2
  | .invalid => 3

private theorem observe_in_constructor_order (error : SignatureError) :
    observe error = SignatureError.rec (motive := fun _ => Nat) 0 1 2 3 error := by
  cases error <;> rfl

#guard observe .notOnCurve == 0
#guard observe .malformed == 1
#guard observe .recoveredInfinity == 2
#guard observe .invalid == 3

private theorem uses_default_sizeOf (error : SignatureError) : sizeOf error = 0 := rfl

/-- error: Unknown constant `STFSpec.Curve.SignatureError.ctorIdx` -/
#guard_msgs in
#check STFSpec.Curve.SignatureError.ctorIdx

end STFSpec.Conformance.Curve.SignatureErrorControls
