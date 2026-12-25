/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve.Point
import STFSpec.Curve.Internal.MsmKernel
import STFSpec.Curve.Internal.BlsMapConstants
import STFSpec.Curve.Internal.BlsG1MapReference
import STFSpec.Curve.Internal.BlsG1CompressionReference
import STFSpec.Curve.Internal.BlsG2MapReference
import STFSpec.Curve.CompressError
import STFSpec.Curve.SignatureError
import STFSpec.Curve.Secp256k1Recovery
import STFSpec.Curve.P256Verify
import STFSpec.Curve.BlsEffectiveCofactors

/-!
# STFSpec.Curve

Curve groups (secp256k1, P-256, BN254, BLS12-381), ECDSA recover/verify, map-to-curve.

Library `EthCurve`. Its allowed dependencies are listed in `scripts/boundaries.toml`
(see `STFSpec/informal/ARCHITECTURE.md` §3). It supplies the raw coefficient,
point, signature and compression error carriers, secp256k1 recovery, P-256
verification, the BLS12-381 effective cofactor constants, private G1 and G2
map references, and a private compressed G1 reference.
Spec guidance: `STFSpec/informal/modules/EthCurve.md`.
-/
