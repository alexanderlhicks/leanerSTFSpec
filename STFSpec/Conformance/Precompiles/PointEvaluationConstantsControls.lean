/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Precompiles

/-!
# Point evaluation constant controls

Library `EthConformance`. Check all three pinned values through the precompile
facade and check their stated owner equalities.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§3–5.
-/

namespace STFSpec.Conformance.Precompiles

open STFSpec.Base STFSpec.Precompiles

#guard PointEvaluation.fieldElementsPerBlob == 4096
#guard PointEvaluation.blsModulus ==
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
#guard PointEvaluation.versionedHashVersionKzg == 0x01

private def encWord (n : Nat) : List UInt8 :=
  (U256.ofNat n).toBeBytes32.toBytes.toList

#guard (encWord PointEvaluation.fieldElementsPerBlob ++ encWord PointEvaluation.blsModulus) ==
  List.replicate 30 0 ++ [0x10, 0x00,
    0x73, 0xed, 0xa7, 0x53, 0x29, 0x9d, 0x7d, 0x48,
    0x33, 0x39, 0xd8, 0x08, 0x09, 0xa1, 0xd8, 0x05,
    0x53, 0xbd, 0xa4, 0x02, 0xff, 0xfe, 0x5b, 0xfe,
    0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01]

private theorem blsModulus_eq_owner : PointEvaluation.blsModulus = STFSpec.Field.Bls12381.r :=
  rfl

private theorem versionedHashVersionKzg_eq_owner :
    PointEvaluation.versionedHashVersionKzg = Kzg.versionedHashVersionKzg :=
  rfl

end STFSpec.Conformance.Precompiles
