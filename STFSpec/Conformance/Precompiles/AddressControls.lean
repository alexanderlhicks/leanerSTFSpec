/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Precompiles

/-!
# Precompile address controls

Library `EthConformance`. Check the complete address bytes through the
precompile facade in pinned EELS declaration order.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§3–4.
-/

namespace STFSpec.Conformance.Precompiles

open STFSpec.Base STFSpec.Precompiles

private def identifiers : List Address :=
  [
    ecrecoverAddress,
    sha256Address,
    ripemd160Address,
    identityAddress,
    modexpAddress,
    altBn128AddAddress,
    altBn128MulAddress,
    altBn128PairingCheckAddress,
    blake2fAddress,
    pointEvaluationAddress,
    bls12G1AddAddress,
    bls12G1MsmAddress,
    bls12G2AddAddress,
    bls12G2MsmAddress,
    bls12PairingAddress,
    bls12MapFpToG1Address,
    bls12MapFp2ToG2Address,
    p256verifyAddress
  ]

private def expected : List (List UInt8) :=
  ([0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09,
      0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11] : List UInt8).map
      (fun last ↦ List.replicate 19 0 ++ [last]) ++
    [List.replicate 18 0 ++ [0x01, 0x00]]

#guard identifiers.map (fun address ↦ address.toBytes.toList) == expected

end STFSpec.Conformance.Precompiles
