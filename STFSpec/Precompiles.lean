/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Precompiles.Addresses
import STFSpec.Precompiles.Blake2f
import STFSpec.Precompiles.Bn254G1
import STFSpec.Precompiles.Bn254PairingWire
import STFSpec.Precompiles.Ecrecover
import STFSpec.Precompiles.BlsAdd
import STFSpec.Precompiles.Identity
import STFSpec.Precompiles.KzgVersionedHash
import STFSpec.Precompiles.Modexp
import STFSpec.Precompiles.ModexpPricing
import STFSpec.Precompiles.P256Verify
import STFSpec.Precompiles.PointEvaluationConstants
import STFSpec.Precompiles.PointEvaluationWire
import STFSpec.Precompiles.Ripemd160
import STFSpec.Precompiles.Sha256
import STFSpec.Precompiles.Table

/-!
# STFSpec.Precompiles

Precompiled contracts: input parsing, gas and output encoding over named crypto primitives.

Library `EthPrecompiles`. Its allowed dependencies are listed in `scripts/boundaries.toml`
(see `STFSpec/informal/ARCHITECTURE.md` §3).
The standalone SHA256, RIPEMD160, IDENTITY, BLAKE2F, ECRECOVER and P256VERIFY entries
and KZG versioned-hash helper are supplied.
The standalone BN254 ECADD and ECMUL, BLS12-381 G1ADD and G2ADD entries are supplied.
The standalone MODEXP entry, its pinned pricing helpers and their minimum-charge law are supplied.
The precompile address identifiers and private certified table assembly are supplied.
Table installation and the remaining precompile entries are open.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md`.
-/
