/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Precompiles.Addresses
import STFSpec.Precompiles.Blake2f
import STFSpec.Precompiles.Identity
import STFSpec.Precompiles.KzgVersionedHash
import STFSpec.Precompiles.ModexpPricing
import STFSpec.Precompiles.Ripemd160
import STFSpec.Precompiles.Sha256

/-!
# STFSpec.Precompiles

Precompiled contracts: input parsing, gas and output encoding over named crypto primitives.

Library `EthPrecompiles`. Its allowed dependencies are listed in `scripts/boundaries.toml`
(see `STFSpec/informal/ARCHITECTURE.md` §3).
The standalone SHA256, RIPEMD160, IDENTITY and BLAKE2F entries and KZG versioned-hash helper are supplied.
The address identifiers are supplied, as are the three MODEXP pricing helpers and their
minimum-charge law.
Table installation and the remaining precompile entries are open.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md`.
-/
