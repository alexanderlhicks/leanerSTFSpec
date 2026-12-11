/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve

/-!
# BLS12-381 effective cofactor controls

Library `EthConformance`. Check the complete values and bit widths through the
Curve facade. Spec guidance: `STFSpec/informal/modules/EthCurve.md` R8 and §4.
-/

namespace STFSpec.Conformance.Curve

open STFSpec.Curve.Bls12381 (hEffG1 hEffG2)

#guard hEffG1 == 15132376222941642753
#guard hEffG2 ==
  (2098698478373356869050803414986584776638390672357034518753068515 * 10 ^ 64 +
    2659978379657273880445933310903383423462252858887697898782244793) * 10 ^ 64 +
    6461846631641690358257586228683615991308971558879306463436166481
#guard 2 ^ 63 ≤ hEffG1 ∧ hEffG1 < 2 ^ 64
#guard 2 ^ 635 ≤ hEffG2 ∧ hEffG2 < 2 ^ 636

end STFSpec.Conformance.Curve
