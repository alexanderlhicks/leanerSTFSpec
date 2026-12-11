/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

/-!
# BLS12-381 effective cofactor constants

Library `EthCurve`. The two natural values specify the scalars used for
cofactor clearing. This module does not supply the clearing operations.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` R8.
-/

namespace STFSpec.Curve.Bls12381

/-- G1 clearing scalar from py-ecc 8.0.0 `optimized_bls12_381/constants.py:311`. -/
def hEffG1 : Nat := 0xd201000000010001

/-- G2 clearing scalar from py-ecc 8.0.0 `optimized_bls12_381/constants.py:117`. -/
def hEffG2 : Nat :=
  (0xbc69f08f2ee75b3584c6a0ea91b352888e2a8e9145ad7689986ff031508ffe1329c2f178731db95 <<< 320) +
    0x6d82bf015d1212b02ec0ec69d7477c1ae954cbc06689f6a359894c0adebbf6b4e8020005aaa95551

end STFSpec.Curve.Bls12381
