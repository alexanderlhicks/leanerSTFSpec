/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Precompiles

/-!
# BLS12-381 addition controls

Check the standalone facade through complete output bytes and meter fields.
The point and sum bytes come from the pinned EELS addition entries.
-/

namespace STFSpec.Conformance.Precompiles

open STFSpec.Base STFSpec.Field STFSpec.Precompiles STFSpec.Vm.Core

private def cfg := STFSpec.Fork.Amsterdam.vmConfig
private def g1 := bls12G1Add (m := Id) cfg
private def g2 := bls12G2Add (m := Id) cfg

private def word (n : Nat) : Bytes := (FixedBytes.ofNat (n := 64) n).toBytes
private def zeros (width : Nat) : Bytes := Bytes.ofList (List.replicate width 0)

private def generatorG1 : Bytes :=
  word 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb ++
  word 0x8b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

private def nonmemberG1 : Bytes :=
  word 0x0 ++
  word 0x2

private def doubledG1 : Bytes :=
  word 0x572cbea904d67468808c8eb50a9450c9721db309128012543902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e ++
  word 0x166a9d8cabc673a322fda673779d8e3822ba3ecb8670e461f73bb9021d5fd76a4c56d9d4cd16bd1bba86881979749d28

private def generatorG2 : Bytes :=
  word 0x24aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8 ++
  word 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e ++
  word 0xce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801 ++
  word 0x606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be

private def nonmemberG2 : Bytes :=
  word 0x3e1b8c765baef609443db4bba1edfa68bf60259b287426bfe6796d2545fb1c9470ea9f47ad363add11ed7087dca4b27 ++
  word 0x18149bb59a31b4a2358c0e5481a44d3df1048dcd9abbe16ce555f381158f776ecda8d437ffb3dbc0f231b4f3dea15fc6 ++
  word 0x16a155d04ee9cbaa6739b281d4d514eb0752c0550a3c3628d74748302364fc9aa9fec2c433725e855d4406637c5c53a1 ++
  word 0xbe9a8f9433c3cdc846c84bd19c23c04fafa82d8512b0d247b955037430640ba4fd58c5d0e135507342d9761d2d20004

private def doubledG2 : Bytes :=
  word 0x1638533957d540a9d2370f17cc7ed5863bc0b995b8825e0ee1ea1e1e4d00dbae81f14b0bf3611b78c952aacab827a053 ++
  word 0xa4edef9c1ed7f729f520e47730a124fd70662a904ba1074728114d1031e1572c6c886f6b57ec72a6178288c47c33577 ++
  word 0x468fb440d82b0630aeb8dca2b5256789a66da69bf91009cbfe6bd221e47aa8ae88dece9764bf3bd999d95d71e4c9899 ++
  word 0xf6d4552fa65dd2638b361543f887136a43253d9c66c411697003f7a13c308f5422e1aa0a59c8967acdefd8b6e36ccf3

private def meter (grant : Nat) : GasMeter := ⟨grant, 13, 19, -7, 4, 2⟩

private def checkAdd (handler : PrecompileFn Id) (input : Bytes) (grant : Nat)
    (expected : Except ExceptionalHalt (Nat × Bytes)) : Bool :=
  let initial := meter grant
  match handler input initial, expected with
  | .halt .invalidParameter, .error .invalidParameter => true
  | .halt .outOfGas, .error .outOfGas => true
  | .ok paid output, .ok (remaining, result) =>
    paid.gasLeft == remaining && paid.stateGasLeft == initial.stateGasLeft &&
      paid.stateGasBaseline == initial.stateGasBaseline && paid.refundCounter == initial.refundCounter &&
      paid.stateGasSpilled == initial.stateGasSpilled &&
      paid.stateGasCommittedSpill == initial.stateGasCommittedSpill && output.toList == result.toList
  | _, _ => false

#guard checkAdd g1 (zeros 255) 0 (.error .invalidParameter)
#guard checkAdd g1 (zeros 257) 375 (.error .invalidParameter)
#guard checkAdd g1 (word Bls12381.q ++ zeros 192) 374 (.error .outOfGas)
#guard checkAdd g1 (word Bls12381.q ++ zeros 192) 375 (.error .invalidParameter)
#guard checkAdd g1 (generatorG1 ++ word 1 ++ word 1) 375 (.error .invalidParameter)
#guard checkAdd g1 (zeros 256) 375 (.ok (0, zeros 128))
#guard checkAdd g1 (nonmemberG1 ++ zeros 128) 376 (.ok (1, nonmemberG1))
#guard checkAdd g1 (generatorG1 ++ generatorG1) 378 (.ok (3, doubledG1))

#guard checkAdd g2 (zeros 511) 0 (.error .invalidParameter)
#guard checkAdd g2 (zeros 513) 600 (.error .invalidParameter)
#guard checkAdd g2 (word Bls12381.q ++ zeros 448) 599 (.error .outOfGas)
#guard checkAdd g2 (word Bls12381.q ++ zeros 448) 600 (.error .invalidParameter)
#guard checkAdd g2 (generatorG2 ++ zeros 192 ++ word Bls12381.q) 600 (.error .invalidParameter)
#guard checkAdd g2 (zeros 512) 600 (.ok (0, zeros 256))
#guard checkAdd g2 (zeros 256 ++ nonmemberG2) 601 (.ok (1, nonmemberG2))
#guard checkAdd g2 (generatorG2 ++ generatorG2) 602 (.ok (2, doubledG2))

private def repriced : VmConfig :=
  { cfg with costs := { cfg.costs with precompileBlsG1Add := 17, precompileBlsG2Add := 2 ^ 257 } }

#guard checkAdd (bls12G1Add (m := Id) repriced) (zeros 256) 17 (.ok (0, zeros 128))
#guard checkAdd (bls12G2Add (m := Id) repriced) (zeros 512) (2 ^ 257 - 1) (.error .outOfGas)
#guard checkAdd (bls12G2Add (m := Id) repriced) (zeros 512) (2 ^ 257) (.ok (0, zeros 256))

end STFSpec.Conformance.Precompiles
