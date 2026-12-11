/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Precompiles

/-!
# Standalone BLS12-381 MSM controls

Check selected pricing, payment order, all paid meter fields and complete
standalone output bytes. See EthPrecompiles §§4 and 7.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace STFSpec.Conformance.Precompiles

open STFSpec.Base STFSpec.Field STFSpec.Hash STFSpec.Precompiles STFSpec.Vm.Core

private def amsterdam := STFSpec.Fork.Amsterdam.vmConfig
private def zeros (n : Nat) : Bytes := Bytes.empty.leftPadZero n
private def coordinate (n : Nat) : Bytes := (FixedBytes.ofNat (n := 64) n).toBytes
private def scalar (n : Nat) : Bytes := (FixedBytes.ofNat (n := 32) n).toBytes
private def meter (grant : Nat) : GasMeter := ⟨grant,23,31,-7,5,2⟩

/-- Join two 192-bit halves of a field element. -/
private def join192 (high low : Nat) : Nat := high * 2 ^ 192 + low

private def generatorG1 : Bytes :=
  coordinate (join192 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905
    0xa14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb) ++
  coordinate (join192 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af6
    0x00db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)

private def generatorG2 : Bytes :=
  coordinate (join192 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02
    0xb4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8) ++
  coordinate (join192 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61a
    0xb5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e) ++
  coordinate (join192 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a7
    0x6d429a695160d12c923ac9cc3baca289e193548608b82801) ++
  coordinate (join192 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af
    0x267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be)

/-- An on-curve G2 point with `x = 2` outside the prime-order subgroup. -/
private def nonSubgroupG2 : Bytes :=
  coordinate 2 ++ coordinate 0 ++
  coordinate (join192 0x18c6b864ae17dc9da64203ffefb966306425a7bc6aeb7c75
    0x247438372716284a4173830420cd476ba1a365b95bfcec38) ++
  coordinate (join192 0x172e93db764a8400a7d5071b6b6f5de0da2f0f4a063119ab
    0xca014006b7c40a2cfe291a1924e65db0d6d0fcfbf3bf3d5c)

private def g1 := bls12G1Msm (m := Id) amsterdam (by decide) (by decide)
private def g2 := bls12G2Msm (m := Id) amsterdam (by decide) (by decide)

private def check (handler : PrecompileFn Id) (input : Bytes) (grant : Nat)
    (expected : Except ExceptionalHalt (Nat × Bytes)) : Bool :=
  let initial := meter grant
  match handler input initial, expected with
  | .halt .invalidParameter, .error .invalidParameter => true
  | .halt .outOfGas, .error .outOfGas => true
  | .ok paid output, .ok (remaining,result) =>
    paid.gasLeft == remaining && paid.stateGasLeft == initial.stateGasLeft &&
      paid.stateGasBaseline == initial.stateGasBaseline &&
      paid.refundCounter == initial.refundCounter &&
      paid.stateGasSpilled == initial.stateGasSpilled &&
      paid.stateGasCommittedSpill == initial.stateGasCommittedSpill &&
      output.toList == result.toList
  | _, _ => false

#guard check g1 Bytes.empty 0 (.error .invalidParameter)
#guard check g2 (zeros 289) 0 (.error .invalidParameter)
#guard check g1 (coordinate Bls12381.q ++ zeros 96) 11999 (.error .outOfGas)
#guard check g1 (coordinate Bls12381.q ++ zeros 96) 12000 (.error .invalidParameter)
#guard check g2 (coordinate Bls12381.q ++ zeros 224) 22499 (.error .outOfGas)
#guard check g2 (coordinate Bls12381.q ++ zeros 224) 22500 (.error .invalidParameter)
private def g1SmallOrderPair : Bytes := coordinate 0 ++ coordinate 2 ++ scalar 0

#guard check g1 g1SmallOrderPair 11999 (.error .outOfGas)
#guard check g1 g1SmallOrderPair 12000 (.error .invalidParameter)
#guard check g1 (g1SmallOrderPair ++ zeros 160) 22776 (.error .invalidParameter)
#guard check g1 (generatorG1 ++ scalar 1 ++ g1SmallOrderPair) 22776 (.error .invalidParameter)
#guard check g2 (nonSubgroupG2 ++ scalar 0 ++ zeros 288) 45000 (.error .invalidParameter)
#guard check g1 (generatorG1 ++ scalar (Bls12381.r+1)) 12003 (.ok (3,generatorG1))
#guard check g2 (generatorG2 ++ scalar (Bls12381.r+1)) 22503 (.ok (3,generatorG2))
#guard check g1 (generatorG1 ++ scalar 1 ++ zeros 160) 22780 (.ok (4,generatorG1))
#guard check g2 (generatorG2 ++ scalar 1 ++ zeros 288) 45006 (.ok (6,generatorG2))

private def g1Only : VmConfig := {amsterdam with costs := {amsterdam.costs with
  precompileBlsG1Mul := 2, blsG1KDiscount := #[9] ++ Array.replicate 126 100 ++ #[7,501],
  blsG1MaxDiscount := 13, blsG2KDiscount := #[], blsMultiplier := 3}}

private def g2Only : VmConfig := {amsterdam with costs := {amsterdam.costs with
  precompileBlsG2Mul := 3, blsG2KDiscount := #[8] ++ Array.replicate 126 100 ++ #[11,502],
  blsG2MaxDiscount := 17, blsG1KDiscount := #[], blsMultiplier := 5}}

private def g1Raw := bls12G1Msm (m := Id) g1Only (by decide) (by decide)
private def g2Raw := bls12G2Msm (m := Id) g2Only (by decide) (by decide)

#guard check g1Raw (zeros 160) 7 (.ok (1,zeros 128))
#guard check g1Raw (zeros (128*160)) 599 (.ok (2,zeros 128))
#guard check g1Raw (zeros (129*160)) 1121 (.ok (3,zeros 128))
#guard check g2Raw (zeros 288) 5 (.ok (1,zeros 256))
#guard check g2Raw (zeros (128*288)) 846 (.ok (2,zeros 256))
#guard check g2Raw (zeros (129*288)) 1318 (.ok (3,zeros 256))

private def g1Zero : VmConfig := {g1Only with costs := {g1Only.costs with precompileBlsG1Mul := 0}}
private def g2Zero : VmConfig := {g2Only with costs := {g2Only.costs with precompileBlsG2Mul := 0}}
#guard check (bls12G1Msm (m := Id) g1Zero (by decide) (by decide)) (zeros 160) 0
    (.ok (0,zeros 128))
#guard check (bls12G2Msm (m := Id) g2Zero (by decide) (by decide)) (zeros 288) 0
    (.ok (0,zeros 256))

#guard !(decide (128 ≤ (Array.replicate 127 0).size))
#guard !(decide (0 < (0 : Nat)))

private def noMsmQueries : Bool :=
  letI : KeccakQuery (StateM Nat) := ⟨fun _ => do
    modify (· + 1)
    pure (Hash32.ofBytes32 (FixedBytes.ofNat 0))⟩
  let (_,a) := (bls12G1Msm (m := StateM Nat) g1Zero (by decide) (by decide) (zeros 320)
      (meter 0)).run 73
  let (_,b) := (bls12G2Msm (m := StateM Nat) amsterdam (by decide) (by decide) (zeros 288)
      (meter 0)).run 73
  a == 73 && b == 73

#guard noMsmQueries

end STFSpec.Conformance.Precompiles
