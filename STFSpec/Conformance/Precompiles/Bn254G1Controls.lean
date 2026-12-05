/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Precompiles

/-!
# Standalone BN254 ECADD and ECMUL controls

Library `EthConformance`. Check the public entries against complete outputs
from the pinned EELS callers. See `STFSpec/informal/modules/EthPrecompiles.md`.
-/

namespace STFSpec.Conformance.Precompiles

open STFSpec.Base STFSpec.Field STFSpec.Precompiles STFSpec.Vm.Core

private def amsterdam := STFSpec.Fork.Amsterdam.vmConfig
private def add := altBn128Add (m := Id) amsterdam
private def mul := altBn128Mul (m := Id) amsterdam

private def word (n : Nat) : Bytes := (FixedBytes.ofNat (n := 32) n).toBytes
private def pair (x y : Nat) : Bytes := word x ++ word y
private def infinity : Bytes := pair 0 0
private def generator : Bytes := pair 1 2
private def negGenerator : Bytes := pair 1 (Bn254.q - 2)
private def doubled : Bytes := pair
  0x030644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd3
  0x15ed738c0e0a7c92e7845f96b2ae9c0a68a6a449e3538fc7ff3ebf7a5a18a2c4
private def shortScalarResult : Bytes := pair
  0x13b8fec4a1eb2c7e3ccc07061ad516277c3bbe57bd4a302012b58a517f6437a4
  0x224d978b5763831dff16ce9b2c42222684835fedfc70ffec005789bb0c10de36
private def maxScalarResult : Bytes := pair
  0x2f588cffe99db877a4434b598ab28f81e0522910ea52b45f0adaa772b2d5d352
  0x12f42fa8fd34fb1b33d8c6a718b6590198389b26fc9d8808d971f8b009777a97

private def meter (grant : Nat) : GasMeter := ⟨grant, 2^259 + 13, 11, -19, 17, 2^257 + 23⟩

private def check (entry : PrecompileFn Id) (input : Bytes) (grant : Nat)
    (expected : Option (Nat × Bytes)) : Bool :=
  let original := meter grant
  match entry input original, expected with
  | .ok charged output, some (remaining, result) =>
    charged.gasLeft == remaining &&
      charged.stateGasLeft == original.stateGasLeft &&
      charged.stateGasBaseline == original.stateGasBaseline &&
      charged.refundCounter == original.refundCounter &&
      charged.stateGasSpilled == original.stateGasSpilled &&
      charged.stateGasCommittedSpill == original.stateGasCommittedSpill &&
      output.toList == result.toList
  | .halt .outOfGas, none => true
  | _, _ => false

#guard check add Bytes.empty 149 none
#guard check add Bytes.empty 150 (some (0, infinity))
#guard check add generator 151 (some (1, generator))
#guard check add (infinity ++ generator) 150 (some (0, generator))
#guard check add (generator ++ generator) 161 (some (11, doubled))
#guard check add (generator ++ generator ++ Bytes.ofList [255]) 161 (some (11, doubled))
#guard check add (generator ++ negGenerator) 161 (some (11, infinity))
#guard check add (pair Bn254.q 2 ++ generator) 150 none
#guard check add (generator ++ pair 1 Bn254.q) 150 none
#guard check add (generator ++ pair 1 1) 151 none

#guard check mul Bytes.empty 5999 none
#guard check mul Bytes.empty 6000 (some (0, infinity))
#guard check mul generator 6000 (some (0, infinity))
#guard check mul (generator ++ word 1 ++ Bytes.ofList [255]) 6011 (some (11, generator))
#guard check mul (generator ++ word 2) 6011 (some (11, doubled))
#guard check mul (generator ++ (FixedBytes.ofNat (n := 16) 1).toBytes) 6011 (some (11, shortScalarResult))
#guard check mul (generator ++ word (2^256 - 1)) 6011 (some (11, maxScalarResult))
#guard check mul (pair Bn254.q 2 ++ word 1) 6000 none
#guard check mul (pair 1 1 ++ word 2) 6000 none

private def rawPrices (addPrice mulPrice : Nat) : VmConfig :=
  { amsterdam with
    costs := { amsterdam.costs with precompileEcAdd := addPrice, precompileEcMul := mulPrice } }

#guard check (altBn128Add (m := Id) (rawPrices 0 (2^270))) generator 0 (some (0, generator))
#guard check (altBn128Add (m := Id) (rawPrices (2^270) 0)) generator (2^270 - 1) none
#guard check (altBn128Mul (m := Id) (rawPrices (2^270) 0)) (generator ++ word 1) 0 (some (0, generator))
#guard check (altBn128Mul (m := Id) (rawPrices 0 (2^270))) (generator ++ word 1) (2^270) (some (0, generator))

end STFSpec.Conformance.Precompiles
