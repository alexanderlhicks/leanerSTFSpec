/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Pairing.Internal.Bn254Predicate
import STFSpec.Pairing.KzgError
import STFSpec.Pairing.Internal.KzgScalarReference
import STFSpec.Pairing.KzgG1Constants
import STFSpec.Pairing.KzgSetup

/-!
# STFSpec.Pairing

Pairings (BN254, BLS12-381) and KZG point evaluation. The KZG wire constants
and validation diagnostics are supplied.

Library `EthPairing`. Its allowed dependencies are listed in `scripts/boundaries.toml`
(see `STFSpec/informal/ARCHITECTURE.md` §3).
Spec guidance: `STFSpec/informal/modules/EthPairing.md`.
-/
