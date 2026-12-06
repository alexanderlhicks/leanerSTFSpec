/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Field.Moduli
import STFSpec.Precompiles.KzgVersionedHash

/-!
# Point evaluation constants

Library `EthPrecompiles`. The blob field count and aliases of the scalar modulus
and KZG wire tag. The precompile action is separate.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§3 and 5.
-/

namespace STFSpec.Precompiles.PointEvaluation

/-- The number of field elements in a blob.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:27`. -/
def fieldElementsPerBlob : Nat := 4096

/-- The BLS12-381 scalar modulus, supplied by EthField.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:28`. -/
def blsModulus : Nat := STFSpec.Field.Bls12381.r

/-- The same version byte that the KZG versioned-hash helper uses.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:29`. -/
def versionedHashVersionKzg : UInt8 := Kzg.versionedHashVersionKzg

end STFSpec.Precompiles.PointEvaluation
