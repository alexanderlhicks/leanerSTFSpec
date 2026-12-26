/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Field.Reference
import STFSpec.Field.ReferencePower
import STFSpec.Field.ReferenceInverse
import STFSpec.Field.ReferenceDivision
import STFSpec.Field.ReferenceSign
import STFSpec.Field.ReferenceDecode
import STFSpec.Field.ReferenceEncode
import STFSpec.Field.Moduli
import STFSpec.Field.Quadratic
import STFSpec.Field.BlsFlatProduct
import STFSpec.Field.BnFlatProduct

/-!
# STFSpec.Field

Prime fields and extension towers for the precompiles.

Library `EthField`. Its allowed dependencies are listed in `scripts/boundaries.toml`
(see `STFSpec/informal/ARCHITECTURE.md` §3). The canonical natural reference carrier,
basic residue arithmetic, natural powers, canonical sign, checked big-endian decoding,
exact-width big-endian encoding, graph-specified inverse, reference division,
eight exact natural moduli and the raw quadratic coefficient carrier are supplied.
The flat product references for BLS12-381 and BN254 are private to their owners.
Further prime-field operations, tower arithmetic and executable Montgomery
arithmetic remain open.
Spec guidance: `STFSpec/informal/modules/EthField.md`.
-/
