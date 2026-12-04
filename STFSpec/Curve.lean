/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve.Point
import STFSpec.Curve.SignatureError

/-!
# STFSpec.Curve

Curve groups (secp256k1, P-256, BN254, BLS12-381), ECDSA recover/verify, map-to-curve.

Library `EthCurve`. Its allowed dependencies are listed in `scripts/boundaries.toml`
(see `STFSpec/informal/ARCHITECTURE.md` §3). The raw coefficient, point and signature error
carriers are supplied.
Spec guidance: `STFSpec/informal/modules/EthCurve.md`.
-/
