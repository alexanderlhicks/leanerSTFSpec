/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve.BlsEffectiveCofactors
import STFSpec.Curve.Internal.BlsMapConstants
import STFSpec.Curve.Point
import STFSpec.Field

/-!
# Private BLS12-381 G1 map reference

Evaluate the literal SSWU, 11-isogeny and single cofactor multiplication over
canonical reference residues. Keep the complete homogeneous triples, including
zero z. No field backend, wire operation or precompile entry is selected.

Library `EthCurve`.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` (R8).
-/

namespace STFSpec.Curve.Internal.BlsG1MapReference

open STFSpec.Field
open BlsMapConstants
open PrimeFieldRef

private local instance : FieldModulus STFSpec.Field.Bls12381.q := ⟨by decide, none⟩
private abbrev Fq := PrimeFieldRef STFSpec.Field.Bls12381.q
private local instance (n : Nat) : OfNat Fq n := ⟨ofNat n⟩

/-- Attempt the source square-root division without inverting the denominator.
py-ecc 8.0.0 `optimized_bls12_381/optimized_swu.py:118–122`. -/
private def sqrtDivision (u v : Fq) : Bool × Fq :=
  let uv := u * v
  let y := uv * ((uv * v ^ 2) ^ g1SqrtExponent)
  (isZero (y ^ 2 * v - u), y)

/-- Map a canonical input to the auxiliary curve, before the isogeny.
py-ecc 8.0.0 `optimized_bls12_381/optimized_swu.py:32–61`. -/
private def sswuG1Ref (t : Fq) : Proj Fq :=
  let a := ofNat g1SswuA
  let b := ofNat g1SswuB
  let z := ofNat g1SswuZ
  let zt2 := z * t ^ 2
  let temp := zt2 + zt2 ^ 2
  let denominator := -(a * temp)
  let numerator := b * (temp + 1)
  let denominator := if isZero denominator then z * a else denominator
  let v := denominator ^ 3
  let u := numerator ^ 3 + a * numerator * denominator ^ 2 + b * v
  let (isRoot, y) := sqrtDivision u v
  let numerator := if isRoot then numerator else numerator * zt2
  let y := if isRoot then y else y * t ^ 3 * ofNat g1SqrtMinus11Cubed
  let y := if sgn0 t == sgn0 y then y else -y
  ⟨numerator, y * denominator, denominator⟩

private def horner (x : Fq) (zPowers : List Fq) (row : List Nat) : Fq :=
  match row.reverse with
  | [] => 0
  | leading :: rest => (rest.zip zPowers).foldl (fun value (coefficient, zPower) ↦
      value * x + zPower * ofNat coefficient) (ofNat leading)

/-- Evaluate the four homogeneous rows before their final cross-products.
py-ecc 8.0.0 `optimized_bls12_381/optimized_swu.py:173–212`. -/
private def isoMapG1Ref (point : Proj Fq) : Proj Fq :=
  let ⟨x, y, z⟩ := point
  let zPowers := (List.range 15).map (fun i ↦ z ^ (i + 1))
  let xNum := horner x zPowers g1IsoXNumerator.toList
  let xDen := horner x zPowers g1IsoXDenominator.toList * z
  let yNum := horner x zPowers g1IsoYNumerator.toList * y
  let yDen := horner x zPowers g1IsoYDenominator.toList * z
  ⟨xNum * yDen, xDen * yNum, xDen * yDen⟩

/-- Compose SSWU and the isogeny without clearing.
py-ecc 8.0.0 `bls/hash_to_curve.py:146–158`. -/
private def mapToCurveG1Ref (t : Fq) : Proj Fq := isoMapG1Ref (sswuG1Ref t)

private def g1Curve : Weierstrass Fq := ⟨0, 4⟩

/-- Apply exactly the pinned effective cofactor once after mapping.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g1.py:145–149` at
`59c1473d`. -/
private def mapFpToG1Ref (t : Fq) : Proj Fq :=
  (mapToCurveG1Ref t).mulNat g1Curve Bls12381.hEffG1

/-! ### Owner-private controls -/

private def coordinates (point : Proj Fq) : Nat × Nat × Nat :=
  (point.x.toNat, point.y.toNat, point.z.toNat)

private def matchesStages (n : Nat) (swu mapped cleared : Nat × Nat × Nat) : Bool :=
  let input : Fq := ofNat n
  coordinates (sswuG1Ref input) == swu &&
    coordinates (mapToCurveG1Ref input) == mapped &&
    coordinates (mapFpToG1Ref input) == cleared

private def encodeControl (point : Proj Fq) : List UInt8 :=
  let (x, y) := point.toXY inv0
  have fits : STFSpec.Field.Bls12381.q < 256 ^ (64 : Nat) := by decide
  (toBytesBE 64 x (Nat.lt_trans x.toNat_lt fits)).data.toList ++
    (toBytesBE 64 y (Nat.lt_trans y.toNat_lt fits)).data.toList

private def matchesWire (n : Nat) (expected : List UInt8) : Bool :=
  encodeControl (mapFpToG1Ref (ofNat n)) == expected

private def matchesRaw (input mapped : Nat × Nat × Nat) (expected : List UInt8) : Bool :=
  let point : Proj Fq := ⟨ofNat input.1, ofNat input.2.1, ofNat input.2.2⟩
  coordinates (isoMapG1Ref point) == mapped && encodeControl point == expected


-- Eight source cases cover both roots, both input parities and either sign choice.
#guard matchesStages 6
  (join192 0x152aef37ae8874b2ba59c3256d923dfef4076b477ef34376
      0x487f2d21b543231c4aab60cd4170c3ed61006d414083f90c,
    join192 0x15663d122c5a890b8f7f015c4a29148bde929fdc6a786b74
      0xd72386c03c42cdb19e935ec9d746315dbb018543d9cf15d1,
    join192 0x476b3e22e9fb20d7019c69dc454e866f83556336db1e16c
      0x7e18dcfa126a68c316261a349d293c9d41690259432a74c9)
  (join192 0x12a9d00923c53fd59b60f78e67186bd8096330739ac1f7c7
      0x2316ebd080f243299fa1d267c3b8cf9662604ee01236666f,
    join192 0x348bc976f7c340eed2bb2602e451c5ff82f522561ec62be
      0x28df2633c3a98a1cb90b0bb16577807b7506faefc7d4d175,
    join192 0x1528d1180b7827581d819c2bbbcc4daf12bad1e8d9e5d184
      0xf79e38a4f41d0826ce0736b312622d9b0c4bca94a5494e30)
  (join192 0x19911cdb5b5833ab5f09407413af0ce882063bdac830f9ce
      0x5284b7ca87c4d133a7d1b0655722fbc073462c12c9059d01,
    join192 0x774a6a4a892dad2982609c2aa76c6de0910fb102c704f18
      0xe94fa85c27154c88736b57c0b1baf909b2308be6e4f50a97,
    join192 0xe45836b8c8e72bb7053bd6bbce27cc496258e28ed1b367
      0xc0316e2619030efbd7d6fa2359960013dbfdcba241068cb1)

#guard matchesStages 2
  (join192 0x1135f1f0b9369cca0bd93f0544e49da0fa0090b329c65866
      0x192dc26abb3f31b637b11e4861fbc6b1b36e37508b2dd7d6,
    join192 0x74dcc190b4b743fb7a7afaee5f47b4fde149032a1b1f5a4
      0x47f7e085f29011296b71570826f8a4a6ef578fe5350d9147,
    join192 0x193578d548532a2913e4e86dedcd2b1368d0eab240c1814e
      0x2b5d520fb04bc810c261348e8d424aeb259360c14910fa61)
  (join192 0x122bc8366aa071b03e963ff58f01f0d55e9f4a63614cf73b
      0xee1d4cb863e340160bb0caed899fbb50b907dd69fed583f0,
    join192 0xdb5c4d170c1f5cd7d4ddd8108440bad99f013955f39ebe1
      0xe6f547de16a4f4711e3fc7534722cfddf3c5314ec5ddb590,
    join192 0x10f49c3d12f834fabffd463e1518829f5ff989943f1481d7
      0x5366284288d1a3117d759383011e4df523f4f8888bb94685)
  (join192 0x6b86d9ee8351aa30cb462336bd61b3de621893583947d88
      0xfe6034abedb89b3028daf026c69efa39af5f36a49f4eeb7a,
    join192 0x49d00a27da7acc4637425da531cc8dfc7a399bf3ae64499
      0x867c25a2466727d8fcc11774e2a62b5442dc413940f0b787,
    join192 0xa0c3799dd41fd4398e08d5e90d82e7066116fe43a9b7de5
      0x5dd62149e964ec4aa865fdb317948fa8e09d8e30c8db04b7)

#guard matchesStages 11
  (join192 0x72900723d7e770ad5247000f9106e65f585cd59c19770c7
      0x302d7ba502e4e934ba3197c40dde29be5cf45587f8b6c3e8,
    join192 0xb12b2b4d0d308501e14cfe801fe06eabe3746413df872e
      0x754f980d3df62e16bf797a3c2f82bf7465ffa5086ef7a1a2,
    join192 0x59981010d848e3ec74b70d9d37b28bda587169566511d2e
      0xdfb39fa1c72f9493e689a4a0f5ec0afd54446a722a50339c)
  (join192 0x711dc4b185ff3fbc675fd684ed371cfd1dc7fd89b4b0535
      0xb1af0c4065d679843d3afc569b7b7229e6ad80bddc453dda,
    join192 0x4e30498ca0c23ccf41214587bfbd16d80429fc8ea833e8b
      0xb9e8aca7e264c7ecb38ff49ea7c2cd313693c5293a048370,
    join192 0x789c3cc70262b0c22268a741f8edec76794c5a397cb3188
      0xa1c51496e962cf2173f33ea3503c777960b0956a9d86b8ae)
  (join192 0x18cf5471d85dce6202e5c4768b5cf365e3f0d2976375968d
      0x2a9af528a9350cb24f70aa662fa9d694ac7172527717a32c,
    join192 0xe34e7800ecb7bc098bb5205bacdb60950596198ca023939
      0xf9e251ac95028f051530a90b6f00e504ab311545405825d3,
    join192 0x596dec9bb062795f48cebb0c968964e3064a834d282b72c
      0x58e638e181b46388fd822d56c5e9a3a1e1333c52016e125e)

#guard matchesStages 5
  (join192 0xf614f9bb81a8d53912adfe22a141a72012fbd3c235b029b
      0x9adfd724c5ead6d5794cabac69ea886ca25ea65573d0cf45,
    join192 0x7af7dc7c4e4ba93437cc4106c8eba2c8df0d9bf3002dd0c
      0xf7887e6f5c7acbb59e1c2ca37b600098ad23046aa7783362,
    join192 0x15858d0700a24040a704aaed0ea5eb561a5a177d226c08df
      0x83b60f810d90b0b76b7a3432a6abe2953a8b279bf0ec44ec)
  (join192 0x16d9af0dc8bf6be5023dc442e2c88c6fd22008d505a913da
      0xbec11e0f0abc6ab4f304a526799d7df11e63734392f9b5f1,
    join192 0x36ec04c5c5b9eca55525135c4874ad8f05656bac034d3fa
      0xea4d6bc6ea538ad62959b2c8dcf713ca2deb97641fc90110,
    join192 0x177a53916d633dc14e05aaeb206ea9d2ec9a24b7b3e39c22
      0x22f683ffd72e1830dd64e9314f2cc3110162cef5efad68f4)
  (join192 0x8763de8865aa4d3591a4f3cee05f593c3b5bbb4184a3edb
      0xdf79ae6c48498039afbbd2396aff2148e8de6e3fc4e80434,
    join192 0x17808d30e874fe0119b6afbcb396613ea3a7f12ac20d8844
      0x52878ee37919ad371e0063ed3e4f06fd87c510e2f3fd9f11,
    join192 0x11a653452f9a173c5068e603f565b17cd3d58bf852f26ac5
      0xc9fbc35b4515953aa21f5449193c796195c883ba984a4cd4)

#guard matchesStages 12
  (join192 0x18ca4d6877fb0ec6dc6adf3c42b937e3b71489e205d3b1e
      0x34d86b45c7baedf43b54b83b3abc7b6a7d86fc241d27a763,
    join192 0xda8c13f30face573b7160f8443e1c0ec90dd5fd288d0e2f
      0xc84f5be2e435d6517453ee2d7368687209fd3f33fed63fd1,
    join192 0x5b77ef430e6c0bbf60b1a7cc9ec9615da14eda3a899764c
      0x64d746f4e7cd479b89bc585a5c17160630c83d5de9b1d185)
  (join192 0x11ad130b3e3eb4fe60188873b8089e30cd60ba24bb3deb74
      0x6cdbb6ab496f8edcc6ab2ddb2d605ababcb158ad244910f9,
    join192 0x17a51e8b9be5521be275a13ccadf694fee1f26695f71710e
      0x16869c4accff99eded06ba3ffbc20618da5437410b7f3edb,
    join192 0xeea2e428799b510944ab54e5a75f2f0f2912058ef40579a
      0x0cbf93ebacaaf72a6a008278f38b72aa25e81091dcc568a5)
  (join192 0x3e37ee84ab2c3a26afec22317be8d94538aed59bd38660a
      0xcf0ef75c3385bad03b63eb0c948924965cdf3fe8a8dcff56,
    join192 0xa5254b7a52f1ebe17fb070a77f12f20c1f385320234b4d1
      0x50ff9b6c7179d4e26cf2e966b0bceb94d02df47f51f5a9a2,
    join192 0x9e9e448a819a47b1ccb4d3ac13135d3dd9d8b3545e878e3
      0x2e035d2bf5d8c62060d120e115bedf698b586ff27d8ae9fa)

#guard matchesStages 8
  (join192 0xd50921ad53017f51625e37d186876190aab6c295bd5889a
      0x694d92ae09d09103a9bf8b5e854d3aa45157d3c5134cac5a,
    join192 0x428915f9257eb4883f3833e6f605e407bc4cac3c2a39f8d
      0x2e580667f4ed82a64e3fefc83a54590b3c8981b822f65a75,
    join192 0x8ad557afadc05f6f341f1890e7e56d4bb7b8dd891ff81c5
      0xfa6e06c81d1fe8d696ce22278e9eb12c7bec12978b9b6238)
  (join192 0x18f1896a899fb4ef908919728016672efb3e06e4767311a5
      0x00aca7bab17f1a855dbbb268b43e52ccbc681d7be52a202f,
    join192 0x66958711c17f61e8162dad26be1abef47f6b9c03cc1ab9b
      0x683936543528e53a96d035bae663750e4d6d98e2d1238cce,
    join192 0xc7c5bc483357d105eb25c5d6c0b33ee4c8deec419beac60
      0x8b0623099085dda3167ba44fa11c91609c327d0add653c60)
  (join192 0x100299d7b67515fe5163734dba25e7f8432a6b777d8359ca
      0xd7451c18ce6d92ea1a3e3242f0118e5059983fe7400dd858,
    join192 0x4ee0ecccf546bc5aca813e81a6dbbb4cc6347c99950f538
      0x11933d9f9c59a0ba6916b99d2dce6a553b8b95a2ce31b09e,
    join192 0xe883b7c7231420a23b35ca6f858c3d1e1ec5f5a69adaecf
      0x54f0528f34abfe1dfbab538034423730d1630ee245df1ec6)

#guard matchesStages 7
  (join192 0x1948630f1f14de7ef65f1ba6e04c9890649aaebc35a70a7c
      0x125820ed04827fe13e03157a38b53f6da411f5200aa3a663,
    join192 0x70f6bd9828e1a372a310db898883efc815f7c2c42c4d406
      0x3643ab2fa6c34f0037c08925e442955c61cf5036d117a8dd,
    join192 0xd1c728ca2cf4c00c31a700638d5dcab75cae09c1b4cd9b7
      0xa98149b9655b59969a692e94c079052d682e8efcf4ef1ad9)
  (join192 0x260d8036ed448f37d7078748f8ca31168898fc0aca0358a
      0x44b9f8dd60f66f36d4f7b4603016b18b2b7a1ddc3fcb8025,
    join192 0x2a4d7ab20cbd9f99c01442b1bc428f5625d7bdeea2a831d
      0xb650260bd9064116cc1ccdf73284993989ee3e6b17d80f9c,
    join192 0xaab707278e822a32865b82636fb7b146424b4ebc567dcbb
      0x0f40afc7025e15eeedaae9d6e71dfb5185b1eb1f943ee945)
  (join192 0x9c1698d9dae8f830c4fdbd43b41f01be4719d0d5719fb5f
      0x963b4e82853b44b8c28fbe4f5f77c25b6f104f15928557b3,
    join192 0x16c12ea6ead251cdde51cf9939ee43549cd4ff655e3cb01
      0x14fa475dc191d0dcd8d7f2d92bc290c61e2902a1a2819eee,
    join192 0x133a0342ce6fc5bbeeec66c17b67cb5064dc1c39289463f6
      0x3e061454e0faf0ecaf11c3afea083996849ca708559346e4)

#guard matchesStages 1
  (join192 0xc57c483f39dee453d0f505adeb46e599b2b0e6e88dd7da0
      0x7105f7584eb6924ee13b9fdcd2f8fac45e9aaebb07cdbbbe,
    join192 0x3c7e951106708108d59907f8d4fc3ef3f03061e54f1ab8f
      0x667e7c1539f9e9747bc0e274a5c11d6d194a28b1640bf636,
    join192 0xf8cab35ce279feea0d9be4666f1c5742b80c074ec9823af
      0x8f4264bd4b0e192572a67af7bd535a53cc1a5bc89e786bb7)
  (join192 0x161d798dd753737f67ee9ff7746e7f49d38b753e0590dc7d
      0x9f18c01df3a08fe10b2f4d08af58c5df28afc32b13143652,
    join192 0x41a582de3274158048d8b9f1593cba2a4c226cdf7a1f164
      0x272594728e0fe443431a443dee0da858e45bdc3c82e87e06,
    join192 0xe921966257d875df7e1395127dbc1deb7c2d92c2fa37968
      0xc3187f2a15d7abfc4db49e0cd8248659930f48270f548061)
  (join192 0xac626cc6c93e1264dc41182199f3ad869f559b21542be8
      0xa429a026df2c213228a95ec5ca3852b5fb5d3abe4e4b6c62,
    join192 0xc16dd49eff48459d2412c7330790378c0c7a9f5350e34fd
      0x7bff0d915f994803156ed271919bc401992d2da3bd3e4179,
    join192 0xd6e1ee6f85901e55eb2172c005b31e7fe2d515627eb77aa
      0x86dd5eb56b699707e622978e03cadca77054321818e5c41d)

-- The three denominator repairs include zero and both nonzero roots of −1/Z.
#guard matchesStages 0
  (join192 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070
      0xa0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0,
    join192 0x172dc6b967af4b4d0741bd7163e23e9287d5d8e6b3f7bea1
      0x1054c88ac725af53681672c12f29d04c7970db2792c8ebb2,
    join192 0xdf088f08f205e3a3857e1ea7b2289d9a148b96ab3e6941
      0x51fe89284e4d926a8e55cb15e9aab878fe7db859f2cb453f)
  (join192 0x27679746987dd1700718023d6896f18f24546b486620daa
      0x5cbe223692ab7393b06a561a092b082f594fae7be0392d4a,
    join192 0xe7abcd64dd63989da0c45d831659d8db96eecb43738ee1
      0x21fd7a976034329bccfd021544b17c674a64435cc7e67610,
    join192 0xe8f7b0df211660526875415e7288405c34881491b64bddb
      0xb6cd943d96dd6bccd979aec11dfbd1501ae6040485f5ef96)
  (join192 0xc8015f53419c303a1d0a5f3cc4596b9b0fd3946b821920
      0xcd56cc0f051c41465308dcc27e66a954d77621dff597b46b,
    join192 0x98f036d37ba4ce01049bf8635001542d34c53253dd0ae02
      0x10babaed18b39416041c1bbe68e2a4b0543d08ee612c041a,
    join192 0xb61a5cdf5a48aa475ee03fa0ac600bd935154c7b6d2a9df
      0x5dd0612373efefaf094bdc78ed2a96da2c4384606e2955da)

#guard matchesStages (join192 0x1f7462c8b6cbf74db38f4a9a3d71bda12f01df4948d09ff
    0x046edbdd403fc31088b69520ee5c57fb7cc51062bde821b8)
  (join192 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070
      0xa0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0,
    join192 0x172dc6b967af4b4d0741bd7163e23e9287d5d8e6b3f7bea1
      0x1054c88ac725af53681672c12f29d04c7970db2792c8ebb2,
    join192 0xdf088f08f205e3a3857e1ea7b2289d9a148b96ab3e6941
      0x51fe89284e4d926a8e55cb15e9aab878fe7db859f2cb453f)
  (join192 0x27679746987dd1700718023d6896f18f24546b486620daa
      0x5cbe223692ab7393b06a561a092b082f594fae7be0392d4a,
    join192 0xe7abcd64dd63989da0c45d831659d8db96eecb43738ee1
      0x21fd7a976034329bccfd021544b17c674a64435cc7e67610,
    join192 0xe8f7b0df211660526875415e7288405c34881491b64bddb
      0xb6cd943d96dd6bccd979aec11dfbd1501ae6040485f5ef96)
  (join192 0xc8015f53419c303a1d0a5f3cc4596b9b0fd3946b821920
      0xcd56cc0f051c41465308dcc27e66a954d77621dff597b46b,
    join192 0x98f036d37ba4ce01049bf8635001542d34c53253dd0ae02
      0x10babaed18b39416041c1bbe68e2a4b0543d08ee612c041a,
    join192 0xb61a5cdf5a48aa475ee03fa0ac600bd935154c7b6d2a9df
      0x5dd0612373efefaf094bdc78ed2a96da2c4384606e2955da)

#guard matchesStages (join192 0x1809cbbdae1327256fe2b30c9f7490fd51872d905ef808c0
    0x62c1f6c3b671331395f56addc2f7a8043d39ef9d421788f3)
  (join192 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070
      0xa0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0,
    join192 0x2d34b30d1d09b4d43d9ea44df696e44dca1729e3f8d541e
      0x56dc0a162f8b46d0b6958d3d822a2fb3408e24d86d36bef9,
    join192 0xdf088f08f205e3a3857e1ea7b2289d9a148b96ab3e6941
      0x51fe89284e4d926a8e55cb15e9aab878fe7db859f2cb453f)
  (join192 0x27679746987dd1700718023d6896f18f24546b486620daa
      0x5cbe223692ab7393b06a561a092b082f594fae7be0392d4a,
    join192 0x1919661cd4a28301ad7ae358c03552fe88e05cb9b01183de
      0x45335809967cc38851aefde96ca283986f9abca33819349b,
    join192 0xe8f7b0df211660526875415e7288405c34881491b64bddb
      0xb6cd943d96dd6bccd979aec11dfbd1501ae6040485f5ef96)
  (join192 0xc8015f53419c303a1d0a5f3cc4596b9b0fd3946b821920
      0xcd56cc0f051c41465308dcc27e66a954d77621dff597b46b,
    join192 0x10720e7d01c599ba3ad1e8300e4b9794912af85fb5b464bd
      0x567617b3ddfd620e1a8fe44048715b4f65c1f7119ed3a691,
    join192 0xb61a5cdf5a48aa475ee03fa0ac600bd935154c7b6d2a9df
      0x5dd0612373efefaf094bdc78ed2a96da2c4384606e2955da)

-- Observe all 128 finite output bytes, including their leading zeros.
#guard matchesWire 0
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x11, 0xa9, 0xa0, 0x37, 0x2b, 0x8f, 0x33, 0x2d,
    0x5c, 0x30, 0xde, 0x9a, 0xd1, 0x4e, 0x50, 0x37, 0x2a, 0x73, 0xfa, 0x4c,
    0x45, 0xd5, 0xf2, 0xfa, 0x50, 0x97, 0xf2, 0xd6, 0xfb, 0x93, 0xbc, 0xac,
    0x59, 0x2f, 0x2e, 0x17, 0x11, 0xac, 0x43, 0xdb, 0x05, 0x19, 0x87, 0x0c,
    0x7d, 0x0e, 0xa4, 0x15, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09, 0x2c, 0x0f, 0x99,
    0x41, 0x64, 0xa0, 0x71, 0x9f, 0x51, 0xc2, 0x4b, 0xa3, 0x78, 0x8d, 0xe2,
    0x40, 0xff, 0x92, 0x6b, 0x55, 0xf5, 0x8c, 0x44, 0x51, 0x16, 0xe8, 0xbc,
    0x6a, 0x47, 0xcd, 0x63, 0x39, 0x2f, 0xd4, 0xe8, 0xe2, 0x2b, 0xdf, 0x9f,
    0xea, 0xa9, 0x6e, 0xe7, 0x73, 0x22, 0x21, 0x33]

#guard matchesWire 1
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x73, 0x31, 0x11, 0x96, 0xf8, 0xef, 0x19,
    0x47, 0x72, 0x19, 0xcc, 0xee, 0x3a, 0x48, 0x03, 0x5f, 0xf4, 0x32, 0x29,
    0x5a, 0xa9, 0x41, 0x9e, 0xed, 0x45, 0xd1, 0x86, 0x02, 0x7d, 0x88, 0xb9,
    0x08, 0x32, 0xe1, 0x4c, 0x4f, 0x0e, 0x2a, 0xa4, 0xd1, 0x5f, 0x54, 0xd1,
    0xc3, 0xed, 0x0f, 0x93, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x4d, 0x6e, 0x37,
    0x55, 0xa2, 0x07, 0x30, 0x39, 0xd6, 0x09, 0xdb, 0x4c, 0xf3, 0xae, 0xf5,
    0x48, 0x28, 0x3b, 0x5c, 0xc9, 0x2f, 0x10, 0x21, 0xcb, 0xdb, 0x27, 0x64,
    0x14, 0xbc, 0xd8, 0x07, 0x2b, 0x11, 0x2d, 0x80, 0xa2, 0xb0, 0xa7, 0xdb,
    0xf2, 0x2b, 0xda, 0xf1, 0x7e, 0x00, 0x6d, 0x45]

#guard matchesWire 2
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x16, 0x3d, 0x8b, 0xde, 0x8d, 0x53, 0xa0, 0x2f,
    0x73, 0x3c, 0x7c, 0x48, 0xa5, 0x7d, 0x31, 0xe7, 0xd3, 0x41, 0x9f, 0x7c,
    0x0c, 0xa8, 0xee, 0xe2, 0x6b, 0xea, 0x10, 0x4d, 0xa6, 0xee, 0xd8, 0x64,
    0x1b, 0x27, 0x69, 0xfe, 0xda, 0x6b, 0xa1, 0xf8, 0x98, 0x4b, 0xcc, 0x84,
    0xd3, 0xc9, 0xff, 0xdc, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08, 0x43, 0x84, 0x5d,
    0x8c, 0xbf, 0x20, 0x13, 0xd6, 0x04, 0xa3, 0x5d, 0xe7, 0xc1, 0xa2, 0xae,
    0x5e, 0x9d, 0x7c, 0xa2, 0xe0, 0x48, 0xf3, 0x86, 0xe1, 0x93, 0xc6, 0x61,
    0xf9, 0x49, 0xa5, 0xeb, 0x47, 0xde, 0x84, 0xee, 0x3b, 0xf0, 0xc8, 0x56,
    0x75, 0x94, 0x27, 0x5d, 0xa9, 0x42, 0x5d, 0x0b]

-- The eight pinned EEST isogeny-kernel inputs from both archive members.
#guard matchesStages (join192 0xb3f3f9519ff3ab349e4ffc214f99998a697b02358fcfe44
    0x830e29129f58d6f9154a23fd14dfa660a75d4aaec9b607c3)
  (join192 0x16956e43ef572c09011150ea3a6f599865f49d59036bce82
      0x8ee9730817886f95efe8f21c66099b0c90a35740cd1f09a7,
    join192 0x6aff332c45fdbecd57a828f08df685976f8276d8509d48c
      0x88cab7dd1d7b289b1c1a6a60fb5ce2196c7d24e23d775195,
    join192 0x194a0a8a2ab9336dc9d4aee6eaf4b3983516068732f3c5b6
      0x92ff04f821df52676699537dc962cbc8700b6f88d5bddfdb)
  (0, 0, 0)
  (0, 0, 0)
#guard matchesWire (join192 0xb3f3f9519ff3ab349e4ffc214f99998a697b02358fcfe44
    0x830e29129f58d6f9154a23fd14dfa660a75d4aaec9b607c3)
  (List.replicate 128 0)

#guard matchesStages (join192 0x598c1367bbd9d3b73dfefb263a117bcdbcb4c7a282897d4
    0xa20589ad2ea80da73b23a465e2c291e7ef0fde593438f513)
  (join192 0x16956e43ef572c09011150ea3a6f599865f49d59036bce82
      0x8ee9730817886f95efe8f21c66099b0c90a35740cd1f09a7,
    join192 0x6aff332c45fdbecd57a828f08df685976f8276d8509d48c
      0x88cab7dd1d7b289b1c1a6a60fb5ce2196c7d24e23d775195,
    join192 0x194a0a8a2ab9336dc9d4aee6eaf4b3983516068732f3c5b6
      0x92ff04f821df52676699537dc962cbc8700b6f88d5bddfdb)
  (0, 0, 0)
  (0, 0, 0)
#guard matchesWire (join192 0x598c1367bbd9d3b73dfefb263a117bcdbcb4c7a282897d4
    0xa20589ad2ea80da73b23a465e2c291e7ef0fde593438f513)
  (List.replicate 128 0)

#guard matchesStages (join192 0x68951d10be6961019aa800a51cf48b707fc9e4070051040
    0x6be9242d0c8dd866afdec0d66f9dc2cf1dc944702ec161bb)
  (join192 0x52750b701dfc2d2abf2a2baf0cfd44a973dca853d230bb4
      0xdd204bd92ec2d4205871da6f53228888205d5305d657f1b6,
    join192 0xab5a663bea4d75beff532fc4ff2648a92b9412137f75e23
      0x45d842f61d14f28f301ead8b09038ed77345b731b1602d4d,
    join192 0xfd4bd5bc9d167593a25c17f000a653f80abfa6de60bdcc4
      0xfb3b750ec6b7c2fe85dc716f21ebc807f19e431eacabc42a)
  (0, 0, 0)
  (0, 0, 0)
#guard matchesWire (join192 0x68951d10be6961019aa800a51cf48b707fc9e4070051040
    0x6be9242d0c8dd866afdec0d66f9dc2cf1dc944702ec161bb)
  (List.replicate 128 0)

#guard matchesStages (join192 0xa2605e5991fcf3e63728a7a1468d79bacaa5f23f3816aad
    0xcd38efdd330c6d4f5bbf450f92156e0e23e16e3252bcd042)
  (join192 0x52750b701dfc2d2abf2a2baf0cfd44a973dca853d230bb4
      0xdd204bd92ec2d4205871da6f53228888205d5305d657f1b6,
    join192 0xf4b6b867adb0f3e5b2674b9f359484cd1be0a63bb8db49c
      0x21588faad99c0394ee8d5273a850712846b948ce4e9f7d5e,
    join192 0xfd4bd5bc9d167593a25c17f000a653f80abfa6de60bdcc4
      0xfb3b750ec6b7c2fe85dc716f21ebc807f19e431eacabc42a)
  (0, 0, 0)
  (0, 0, 0)
#guard matchesWire (join192 0xa2605e5991fcf3e63728a7a1468d79bacaa5f23f3816aad
    0xcd38efdd330c6d4f5bbf450f92156e0e23e16e3252bcd042)
  (List.replicate 128 0)

#guard matchesStages (join192 0xec1d2551f80abe70136a7f42e52133ebddf9b619a88147a
    0xe422a98e57581f2b0961dc019c74599f12a1b5513649a2e8)
  (join192 0x16956e43ef572c09011150ea3a6f599865f49d59036bce82
      0x8ee9730817886f95efe8f21c66099b0c90a35740cd1f09a7,
    join192 0x13511eb775200aad75a125273a6c447ded7f24176e7b3e32
      0xde661ac3d935cd890291959db5f71de64d81db1dc2885916,
    join192 0x194a0a8a2ab9336dc9d4aee6eaf4b3983516068732f3c5b6
      0x92ff04f821df52676699537dc962cbc8700b6f88d5bddfdb)
  (0, 0, 0)
  (0, 0, 0)
#guard matchesWire (join192 0xec1d2551f80abe70136a7f42e52133ebddf9b619a88147a
    0xe422a98e57581f2b0961dc019c74599f12a1b5513649a2e8)
  (List.replicate 128 0)

#guard matchesStages (join192 0x146850b3bdc2495ed73bb803dfaa951a88abff0acb5c7aea
    0xc52b48f3c808e87ce3885b98ce916e17caef21a6cbc6b598)
  (join192 0x16956e43ef572c09011150ea3a6f599865f49d59036bce82
      0x8ee9730817886f95efe8f21c66099b0c90a35740cd1f09a7,
    join192 0x13511eb775200aad75a125273a6c447ded7f24176e7b3e32
      0xde661ac3d935cd890291959db5f71de64d81db1dc2885916,
    join192 0x194a0a8a2ab9336dc9d4aee6eaf4b3983516068732f3c5b6
      0x92ff04f821df52676699537dc962cbc8700b6f88d5bddfdb)
  (0, 0, 0)
  (0, 0, 0)
#guard matchesWire (join192 0x146850b3bdc2495ed73bb803dfaa951a88abff0acb5c7aea
    0xc52b48f3c808e87ce3885b98ce916e17caef21a6cbc6b598)
  (List.replicate 128 0)

#guard matchesStages (join192 0x1377c0192d99508a317127abf17c64205c7aad448380027e
    0xfb47ae73ea231dbd6ecd3f2841b63d309c35bb8fd13e48f0)
  (join192 0x52750b701dfc2d2abf2a2baf0cfd44a973dca853d230bb4
      0xdd204bd92ec2d4205871da6f53228888205d5305d657f1b6,
    join192 0xf4b6b867adb0f3e5b2674b9f359484cd1be0a63bb8db49c
      0x21588faad99c0394ee8d5273a850712846b948ce4e9f7d5e,
    join192 0xfd4bd5bc9d167593a25c17f000a653f80abfa6de60bdcc4
      0xfb3b750ec6b7c2fe85dc716f21ebc807f19e431eacabc42a)
  (0, 0, 0)
  (0, 0, 0)
#guard matchesWire (join192 0x1377c0192d99508a317127abf17c64205c7aad448380027e
    0xfb47ae73ea231dbd6ecd3f2841b63d309c35bb8fd13e48f0)
  (List.replicate 128 0)

#guard matchesStages (join192 0xfdb0c04a060175be7a91d3c2ee2d53bb7ccec610003a811
    0x99f7e2c3c3a488d4c2ecbaef1f3e91f1961d91cdad42da69)
  (join192 0x52750b701dfc2d2abf2a2baf0cfd44a973dca853d230bb4
      0xdd204bd92ec2d4205871da6f53228888205d5305d657f1b6,
    join192 0xab5a663bea4d75beff532fc4ff2648a92b9412137f75e23
      0x45d842f61d14f28f301ead8b09038ed77345b731b1602d4d,
    join192 0xfd4bd5bc9d167593a25c17f000a653f80abfa6de60bdcc4
      0xfb3b750ec6b7c2fe85dc716f21ebc807f19e431eacabc42a)
  (0, 0, 0)
  (0, 0, 0)
#guard matchesWire (join192 0xfdb0c04a060175be7a91d3c2ee2d53bb7ccec610003a811
    0x99f7e2c3c3a488d4c2ecbaef1f3e91f1961d91cdad42da69)
  (List.replicate 128 0)

-- Check all three supplied zero-z triples and the nonzero-z polynomial control.
#guard matchesRaw (1, 1, 0)
  (0, 0, 0)
  (List.replicate 128 0)

#guard matchesRaw (0, 0, 0)
  (0, 0, 0)
  (List.replicate 128 0)

#guard matchesRaw (12, 19, 0)
  (0, 0, 0)
  (List.replicate 128 0)

#guard matchesRaw (12, 19, 2)
  (join192 0x8866bc5c25f3cb3680187d24bf84dd6355b987947607171
      0x7a138355a05dbf5754daa1ca867f3d5b0cf18556b074b146,
    join192 0xe402a585f8ef74ce54ecf3086ad342c5956da1ae1289997
      0xd2a3d08a72d1ced5097b39f55ec4e02f5b85d8be6a2688d7,
    join192 0x17c1b6d89a9dd671d663d33c5d7904dfb4d5765799330882
      0xcdb3b6dbe20aeefb8df21d5941c7864aa7cfdd127b959cb2)
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0d, 0x00, 0x88, 0xf5,
    0x1c, 0xbf, 0xf3, 0x4d, 0x25, 0x8d, 0xd3, 0xdb, 0x21, 0xa5, 0xd6, 0x6b,
    0xb2, 0x3b, 0xa5, 0xc2, 0x79, 0xc2, 0x89, 0x5f, 0xb3, 0x98, 0x69, 0x50,
    0x7b, 0x58, 0x7b, 0x12, 0x0f, 0x55, 0xff, 0xff, 0x58, 0xa9, 0xff, 0xff,
    0xdc, 0xff, 0x7f, 0xff, 0xff, 0xff, 0xd5, 0x5f]

/-- Map a canonical field element to G1 and clear the effective cofactor once. -/
def mapFpToG1CanonicalRef (input : PrimeFieldRef STFSpec.Field.Bls12381.q) :
    Proj (PrimeFieldRef STFSpec.Field.Bls12381.q) :=
  mapFpToG1Ref input

end STFSpec.Curve.Internal.BlsG1MapReference
