/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve
import STFSpec.Pairing

/-!
# KZG diagnostic carrier controls

Library `EthConformance`. Check the payloads and variants through the library facades.
-/

namespace STFSpec.Conformance.Pairing

open STFSpec.Curve STFSpec.Pairing.Kzg

private def compressionTag : CompressError → Nat
  | .noCFlag => 0
  | .badInfinity => 1
  | .xNotCanonical => 2
  | .notOnCurve => 3

private def observation : KzgError → Nat × Option String × Option Nat
  | .badLength what => (0, some what, none)
  | .invalidG1 error => (1, none, some (compressionTag error))
  | .notInSubgroup => (2, none, none)
  | .infinityNotCanonical => (3, none, none)
  | .fieldElementTooLarge => (4, none, none)

private theorem badLengthPayload (what : String) :
    observation (.badLength what) = (0, some what, none) := rfl

private theorem invalidG1Payload (error : CompressError) :
    observation (.invalidG1 error) = (1, none, some (compressionTag error)) := rfl

#guard ([.noCFlag, .badInfinity, .xNotCanonical, .notOnCurve].map fun error ↦
  observation (.invalidG1 error)) ==
  [(1, none, some 0), (1, none, some 1), (1, none, some 2), (1, none, some 3)]

#guard ([.notInSubgroup, .infinityNotCanonical, .fieldElementTooLarge].map observation) ==
  [(2, none, none), (3, none, none), (4, none, none)]

end STFSpec.Conformance.Pairing
