/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Precompiles

/-!
# BLS12-381 standalone addition and map controls

Check the standalone facade through complete output bytes and meter fields.
The point, sum and map bytes come from the corresponding pinned EELS entries.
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

/-! Standalone MAP_FP_TO_G1 through the same facade. -/

/-- The G1 map entry at the Amsterdam configuration. -/
private def mapG1 := bls12MapFpToG1 (m := Id) cfg

/-- The pinned EELS output for the field element `q - 1`. -/
private def mappedG1Upper : Bytes :=
  word 0x1073311196f8ef19477219ccee3a48035ff432295aa9419eed45d186027d88b90832e14c4f0e2aa4d15f54d1c3ed0f93 ++
  word 0x16b3a3b2e3dddf6a11459ddaf657fde21c4f10282a56029d9b55ab3ce1f41e1cf39ad27e0ea35823c7d3250e81ff3d66

/-- A canonical field element that the G1 map sends to the point at infinity. -/
private def mapG1Kernel : Bytes :=
  word 0xb3f3f9519ff3ab349e4ffc214f99998a697b02358fcfe44830e29129f58d6f9154a23fd14dfa660a75d4aaec9b607c3

#guard checkAdd mapG1 (zeros 63) 0 (.error .invalidParameter)
#guard checkAdd mapG1 (zeros 65) 5500 (.error .invalidParameter)
#guard checkAdd mapG1 (word Bls12381.q) 5499 (.error .outOfGas)
#guard checkAdd mapG1 (word Bls12381.q) 5500 (.error .invalidParameter)
#guard checkAdd mapG1 (word (Bls12381.q - 1)) 5531 (.ok (31, mappedG1Upper))
#guard checkAdd mapG1 mapG1Kernel 5543 (.ok (43, zeros 128))

/-- The Amsterdam configuration with the G1 map price set to zero. -/
private def mapG1Free : VmConfig :=
  { cfg with costs := { cfg.costs with precompileBlsG1Map := 0 } }

#guard checkAdd (bls12MapFpToG1 (m := Id) mapG1Free) (word (Bls12381.q - 1)) 0
  (.ok (0, mappedG1Upper))

/-- The Amsterdam configuration with the G1 map price raised to `2 ^ 167 + 41`. -/
private def mapG1Repriced : VmConfig :=
  { cfg with costs := { cfg.costs with precompileBlsG1Map := 2 ^ 167 + 41 } }

#guard checkAdd (bls12MapFpToG1 (m := Id) mapG1Repriced) (word Bls12381.q) (2 ^ 167 + 40)
  (.error .outOfGas)
#guard checkAdd (bls12MapFpToG1 (m := Id) mapG1Repriced) (word Bls12381.q) (2 ^ 167 + 41)
  (.error .invalidParameter)
#guard checkAdd (bls12MapFpToG1 (m := Id) mapG1Repriced) mapG1Kernel (2 ^ 167 + 41)
  (.ok (0, zeros 128))

/-! Standalone MAP_FP2_TO_G2 through the same facade. -/

/-- The G2 map entry at the Amsterdam configuration. -/
private def mapG2 := bls12MapFp2ToG2 (m := Id) cfg

/-- The pinned EELS output for the field pair `(0, 0)`. -/
private def mappedZero : Bytes :=
  word 0x18320896ec9eef9d5e619848dc29ce266f413d02dd31d9b9d44ec0c79cd61f18b075ddba6d7bd20b7ff27a4b324bfce ++
  word 0xa67d12118b5a35bb02d2e86b3ebfa7e23410db93de39fb06d7025fa95e96ffa428a7a27c3ae4dd4b40bd251ac658892 ++
  word 0x260e03644d1a2c321256b3246bad2b895cad13890cbe6f85df55106a0d334604fb143c7a042d878006271865bc35941 ++
  word 0x4c69777a43f0bda07679d5805e63f18cf4e0e7c6112ac7f70266d199b4f76ae27c6269a3ceebdae30806e9a76aadf5c

/-- The pinned EELS output for the field pair `(1, 0)`. -/
private def mappedRealOne : Bytes :=
  word 0x1770d4f641225e1a1c0f7d05857299763e98e47ec6355b81dd6cdaf6db6825052f71d35ede3af8b70f046474c48d712e ++
  word 0xe12b55d801607d9760f8637ac80a4fececd3eb74045b342ee3c7dddd2037e72dedccc27e9a89491d4e57bde555fead ++
  word 0x5695a740eaae8452a882e7647f22bc17782b00afa7b6be2d974824a2a7cba7eece26c60671d41145266582912235323 ++
  word 0x143ef77ba72f284b5b4f5c5ea227d269d98a8cf74a5c048a07852874d50632806cf66bc25db089319df2ee3f0212fc1c

/-- The pinned EELS output for the field pair `(0, 1)`. -/
private def mappedImaginaryOne : Bytes :=
  word 0xf5ab9ab512bac0e5aa9d4be326afefbfa5db2dba6c88000f1cfeaa0cd62b2b2604935e2794933d76f9887bae7ed2851 ++
  word 0x5d991fb690fdad1923ac1834188ed45d160a15ee5547a4476b836a158a9884236846408b8abd5d99217876d12f8f5d6 ++
  word 0x1055354681ba663d288d9a5256844c48ec43e27e9f2b87ce06850d4a5661095c189f8bab578093d2161db0b32550f3a0 ++
  word 0x184ee89023a361021f9d288e65deb12b2045b1e3d2560590fc3139354c51b756018cf3c54a13f60cb7b970567c39c08f

#guard checkAdd mapG2 (zeros 127) 0 (.error .invalidParameter)
#guard checkAdd mapG2 (zeros 129) 23800 (.error .invalidParameter)
#guard checkAdd mapG2 (word Bls12381.q ++ word Bls12381.q) 23799 (.error .outOfGas)
#guard checkAdd mapG2 (word Bls12381.q ++ word 0) 23800 (.error .invalidParameter)
#guard checkAdd mapG2 (word 0 ++ word Bls12381.q) 23801 (.error .invalidParameter)
#guard checkAdd mapG2 (zeros 128) 23800 (.ok (0, mappedZero))
#guard checkAdd mapG2 (word 1 ++ word 0) 23801 (.ok (1, mappedRealOne))
#guard checkAdd mapG2 (word 0 ++ word 1) 23802 (.ok (2, mappedImaginaryOne))

/-- The Amsterdam configuration with the G2 map price raised to `2 ^ 257`. -/
private def mapG2Repriced : VmConfig :=
  { cfg with costs := { cfg.costs with precompileBlsG2Map := 2 ^ 257 } }

/-- The G2 map entry at the large repriced configuration. -/
private def mapG2Large := bls12MapFp2ToG2 (m := Id) mapG2Repriced

#guard checkAdd mapG2Large (zeros 128) (2 ^ 257 - 1) (.error .outOfGas)
#guard checkAdd mapG2Large (zeros 128) (2 ^ 257) (.ok (0, mappedZero))

end STFSpec.Conformance.Precompiles
