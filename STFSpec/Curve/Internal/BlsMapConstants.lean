/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

/-!
# Internal BLS12-381 SSWU and isogeny constants

Library `EthCurve`. The literals follow py-ecc 8.0.0
`py_ecc/optimized_bls12_381/constants.py:9–114,120–308`, locked by EELS
`uv.lock:2236–2246` at the pin. The isogeny rows start at the constant
coefficient. Each pair lists the constant component c0 and then the imaginary component c1.
The residues are canonical naturals, and the exponents are unreduced naturals.
No field representation or map operation is selected here.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` (R8).
-/

namespace STFSpec.Curve.Internal.BlsMapConstants

/-- Rebuild a literal from its high part and its low 192 bits.
Wide literals are split this way to keep lines short. -/
def join192 (high low : Nat) : Nat := high * 2 ^ 192 + low

/-- Linear coefficient of the G1 SSWU curve. -/
def g1SswuA : Nat :=
  join192 0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8
    0xd8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d

/-- Constant coefficient of the G1 SSWU curve. -/
def g1SswuB : Nat :=
  join192 0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070
    0xa0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0

/-- G1 SSWU parameter Z. -/
def g1SswuZ : Nat :=
  11

/-- Pinned G1 fallback square root of −11³. -/
def g1SqrtMinus11Cubed : Nat :=
  join192 0x3d689d1e0e762cef9f2bec6130316806b4c80eda6fc10ce
    0x77ae83eab1ea8b8b8a407c9c6db195e06f2dbeabc2baeff5

/-- G1 square-root exponent (q − 3) / 4. -/
def g1SqrtExponent : Nat :=
  join192 0x680447a8e5ff9a692c6e9ed90d2eb35d91dd2e13ce144af
    0xd9cc34a83dac3d8907aaffffac54ffffee7fbfffffffeaaa

/-- Linear coefficient of the G2 SSWU curve. -/
def g2SswuA : Nat × Nat :=
  (0, 240)

/-- Constant coefficient of the G2 SSWU curve. -/
def g2SswuB : Nat × Nat :=
  (1012, 1012)

/-- G2 SSWU parameter Z. -/
def g2SswuZ : Nat × Nat :=
  (
    join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaa9,
    join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa)

/-- G2 square-root exponent (q² − 9) / 16. -/
def g2SqrtExponent : Nat :=
  join192
    (join192
      (join192 0x2a437a4b8c35fc74bd278eaa22f25e9e2dc90e50e7046b
        0x466e59e49349e8bd050a62cfd16ddca6ef53149330978ef0)
      0x11d68619c86185c7b292e85a87091a04966bf91ed3e71b74)
    0x3162c338362113cfd7ced6b1d76382eab26aa00001c718e3

/-- G2 fallback factors in source trial order. -/
def g2Etas : Vector (Nat × Nat) 4 :=
  #v[
  (
    join192 0x699be3b8c6870965e5bf892ad5d2cc7b0e85a117402dfd8
      0x3b7f4a947e02d978498255a2aaec0ac627b5afbdf1bf1c90,
    join192 0x8157cd83046453f5dd0972b6e3949e4288020b5b8a9cc99
      0xca07e27089a2ce2436d965026adad3ef7baba37f2183e9b5),
  (
    join192 0x11eb95120939a15aed4b108ad51262f33bf72acf3adb4625
      0x9d28f0306d0e27ffe7d29afc46792c103e535c80de7bc0f6,
    join192 0x699be3b8c6870965e5bf892ad5d2cc7b0e85a117402dfd8
      0x3b7f4a947e02d978498255a2aaec0ac627b5afbdf1bf1c90),
  (
    join192 0xab1c2ffdd6c253ca155231eb3e71ba044fd562f6f72bc5b
      0xad5ec46a0b7a3b0247cf08ce6c6317f40edbc653a72dee17,
    join192 0xaa404866706722864480885d68ad0ccac1967c7544b4478
      0x73cc37e0181271e006df72162a3d3e0287bf597fbf7f8fc1),
  (
    join192 0xf5d0d63d2797471e6d39f306cc0dc0ab85de3bd9f39ce46
      0xf3649ac0de9e844417cc8de88716c1fd323fa68040801aea,
    join192 0xab1c2ffdd6c253ca155231eb3e71ba044fd562f6f72bc5b
      0xad5ec46a0b7a3b0247cf08ce6c6317f40edbc653a72dee17)]

/-- G2 positive eighth roots of unity in source trial order. -/
def g2PositiveEighthRoots : Vector (Nat × Nat) 4 :=
  #v[
  (1, 0),
  (0, 1),
  (
    join192 0x6af0e0437ff400b6831e36d6bd17ffe48395dabc2d3435e
      0x77f76e17009241c5ee67992f72ec05f4c81084fbede3cc09,
    join192 0x6af0e0437ff400b6831e36d6bd17ffe48395dabc2d3435e
      0x77f76e17009241c5ee67992f72ec05f4c81084fbede3cc09),
  (
    join192 0x6af0e0437ff400b6831e36d6bd17ffe48395dabc2d3435e
      0x77f76e17009241c5ee67992f72ec05f4c81084fbede3cc09,
    join192 0x135203e60180a68ee2e9c448d77a2cd91c3dedd930b1cf60
      0xef396489f61eb45e304466cf3e67fa0af1ee7b04121bdea2)]

/-- G1 isogeny x numerator coefficients. -/
def g1IsoXNumerator : Vector Nat 12 :=
  #v[
  join192 0x11a05f2b1e833340b809101dd99815856b303e88a2d7005f
    0xf2627b56cdb4e2c85610c2d5f2e62d6eaeac1662734649b7,
  join192 0x17294ed3e943ab2f0588bab22147a81c7c17e75b2f6a8417
    0xf565e33c70d1e86b4838f2a6f318c356e834eef1b3cb83bb,
  join192 0xd54005db97678ec1d1048c5d10a9a1bce032473295983e5
    0x6878e501ec68e25c958c3e3d2a09729fe0179f9dac9edcb0,
  join192 0x1778e7166fcc6db74e0609d307e55412d7f5e4656a8dbf25
    0xf1b33289f1b330835336e25ce3107193c5b388641d9b6861,
  join192 0xe99726a3199f4436642b4b3e4118e5499db995a1257fb3f
    0x086eeb65982fac18985a286f301e77c451154ce9ac8895d9,
  join192 0x1630c3250d7313ff01d1201bf7a74ab5db3cb17dd952799b
    0x9ed3ab9097e68f90a0870d2dcae73d19cd13c1c66f652983,
  join192 0xd6ed6553fe44d296a3726c38ae652bfb11586264f0f8ce1
    0x9008e218f9c86b2a8da25128c1052ecaddd7f225a139ed84,
  join192 0x17b81e7701abdbe2e8743884d1117e53356de5ab275b4db1
    0xa682c62ef0f2753339b7c8f8c8f475af9ccb5618e3f0c88e,
  join192 0x80d3cf1f9a78fc47b90b33563be990dc43b756ce79f5574
    0xa2c596c928c5d1de4fa295f296b74e956d71986a8497e317,
  join192 0x169b1f8e1bcfa7c42e0c37515d138f22dd2ecb803a0c5c99
    0x676314baf4bb1b7fa3190b2edc0327797f241067be390c9e,
  join192 0x10321da079ce07e272d8ec09d2565b0dfa7dccdde6787f96
    0xd50af36003b14866f69b771f8c285decca67df3f1605fb7b,
  join192 0x6e08c248e260e70bd1e962381edee3d31d79d7e22c837bc
    0x23c0bf1bc24c6b68c24b1b80b64d391fa9c8ba2e8ba2d229]

/-- G1 isogeny x denominator coefficients. -/
def g1IsoXDenominator : Vector Nat 11 :=
  #v[
  join192 0x8ca8d548cff19ae18b2e62f4bd3fa6f01d5ef4ba35b48ba
    0x9c9588617fc8ac62b558d681be343df8993cf9fa40d21b1c,
  join192 0x12561a5deb559c4348b4711298e536367041e8ca0cf0800c
    0x0126c2588c48bf5713daa8846cb026e9e5c8276ec82b3bff,
  join192 0xb2962fe57a3225e8137e629bff2991f6f89416f5a718cd1
    0xfca64e00b11aceacd6a3d0967c94fedcfcc239ba5cb83e19,
  join192 0x3425581a58ae2fec83aafef7c40eb545b08243f16b16551
    0x54cca8abc28d6fd04976d5243eecf5c4130de8938dc62cd8,
  join192 0x13a8e162022914a80a6f1d5f43e7a07dffdfc759a12062bb
    0x8d6b44e833b306da9bd29ba81f35781d539d395b3532a21e,
  join192 0xe7355f8e4e667b955390f7f0506c6e9395735e9ce9cad4d
    0x0a43bcef24b8982f7400d24bc4228f11c02df9a29f6304a5,
  join192 0x772caacf16936190f3e0c63e0596721570f5799af53a189
    0x4e2e073062aede9cea73b3538f0de06cec2574496ee84a3a,
  join192 0x14a7ac2a9d64a8b230b3f5b074cf01996e7f63c21bca68a8
    0x1996e1cdf9822c580fa5b9489d11e2d311f7d99bbdcc5a5e,
  join192 0xa10ecf6ada54f825e920b3dafc7a3cce07f8d1d7161366b
    0x74100da67f39883503826692abba43704776ec3a79a1d641,
  join192 0x95fc13ab9e92ad4476d6e3eb3a56680f682b4ee96f7d037
    0x76df533978f31c1593174e4b4b7865002d6384d168ecdd0a,
  1]

/-- G1 isogeny y numerator coefficients. -/
def g1IsoYNumerator : Vector Nat 16 :=
  #v[
  join192 0x90d97c81ba24ee0259d1f094980dcfa11ad138e48a86952
    0x2b52af6c956543d3cd0c7aee9b3ba3c2be9845719707bb33,
  join192 0x134996a104ee5811d51036d776fb46831223e96c254f383d
    0x0f906343eb67ad34d6c56711962fa8bfe097e75a2e41c696,
  join192 0xcc786baa966e66f4a384c86a3b49942552e2d658a31ce2
    0xc344be4b91400da7d26d521628b00523b8dfe240c72de1f6,
  join192 0x1f86376e8981c217898751ad8746757d42aa7b90eeb791c
    0x09e4a3ec03251cf9de405aba9ec61deca6355c77b0e5f4cb,
  join192 0x8cc03fdefe0ff135caf4fe2a21529c4195536fbe3ce50b8
    0x79833fd221351adc2ee7f8dc099040a841b6daecf2e8fedb,
  join192 0x16603fca40634b6a2211e11db8f0a6a074a7d0d4afadb7bd
    0x76505c3d3ad5544e203f6326c95a807299b23ab13633a5f0,
  join192 0x4ab0b9bcfac1bbcb2c977d027796b3ce75bb8ca2be184cb
    0x5231413c4d634f3747a87ac2460f415ec961f8855fe9d6f2,
  join192 0x987c8d5333ab86fde9926bd2ca6c674170a05bfe3bdd81f
    0xfd038da6c26c842642f64550fedfe935a15e4ca31870fb29,
  join192 0x9fc4018bd96684be88c9e221e4da1bb8f3abd16679dc26c
    0x1e8b6e6a1f20cabe69d65201c78607a360370e577bdba587,
  join192 0xe1bba7a1186bdb5223abde7ada14a23c42a0ca7915af6fe
    0x06985e7ed1e4d43b9b3f7055dd4eba6f2bafaaebca731c30,
  join192 0x19713e47937cd1be0dfd0b8f1d43fb93cd2fcbcb6caf493f
    0xd1183e416389e61031bf3a5cce3fbafce813711ad011c132,
  join192 0x18b46a908f36f6deb918c143fed2edcc523559b8aaf0c246
    0x2e6bfe7f911f643249d9cdf41b44d606ce07c8a4d0074d8e,
  join192 0xb182cac101b9399d155096004f53f447aa7b12a3426b08e
    0xc02710e807b4633f06c851c1919211f20d4c04f00b971ef8,
  join192 0x245a394ad1eca9b72fc00ae7be315dc757b3b080d4c1580
    0x13e6632d3c40659cc6cf90ad1c232a6442d9d3f5db980133,
  join192 0x5c129645e44cf1102a159f748c4a3fc5e673d81d7e86568
    0xd9ab0f5d396a7ce46ba1049b6579afb7866b1e715475224b,
  join192 0x15e6be4e990f03ce4ea50b3b42df2eb5cb181d8f84965a39
    0x57add4fa95af01b2b665027efec01c7704b456be69c8b604]

/-- G1 isogeny y denominator coefficients. -/
def g1IsoYDenominator : Vector Nat 16 :=
  #v[
  join192 0x16112c4c3a9c98b252181140fad0eae9601a6de578980be6
    0xeec3232b5be72e7a07f3688ef60c206d01479253b03663c1,
  join192 0x1962d75c2381201e1a0cbd6c43c348b885c84ff731c4d59c
    0xa4a10356f453e01f78a4260763529e3532f6102c2e49a03d,
  join192 0x58df3306640da276faaae7d6e8eb15778c4855551ae7f31
    0x0c35a5dd279cd2eca6757cd636f96f891e2538b53dbf67f2,
  join192 0x16b7d288798e5395f20d23bf89edb4d1d115c5dbddbcd30e
    0x123da489e726af41727364f2c28297ada8d26d98445f5416,
  join192 0xbe0e079545f43e4b00cc912f8228ddcc6d19c9f0f69bbb0
    0x542eda0fc9dec916a20b15dc0fd2ededda39142311a5001d,
  join192 0x8d9e5297186db2d9fb266eaac783182b70152c65550d881
    0xc5ecd87b6f0f5a6449f38db9dfa9cce202c6477faaf9b7ac,
  join192 0x166007c08a99db2fc3ba8734ace9824b5eecfdfa8d0cf8ef
    0x5dd365bc400a0051d5fa9c01a58b1fb93d1a1399126a775c,
  join192 0x16a3ef08be3ea7ea03bcddfabba6ff6ee5a4375efa1f4fd7
    0xfeb34fd206357132b920f5b00801dee460ee415a15812ed9,
  join192 0x1866c8ed336c61231a1be54fd1d74cc4f9fb0ce4c6af5920
    0xabc5750c4bf39b4852cfe2f7bb9248836b233d9d55535d4a,
  join192 0x167a55cda70a6e1cea820597d94a84903216f763e13d87bb
    0x5308592e7ea7d4fbc7385ea3d529b35e346ef48bb8913f55,
  join192 0x4d2f259eea405bd48f010a01ad2911d9c6dd039bb61a629
    0x0e591b36e636a5c871a5c29f4f83060400f8b49cba8f6aa8,
  join192 0xaccbb67481d033ff5852c1e48c50c477f94ff8aefce42d2
    0x8c0f9a88cea7913516f968986f7ebbea9684b529e2561092,
  join192 0xad6b9514c767fe3c3613144b45f1496543346d98adf0226
    0x7d5ceef9a00d9b8693000763e3b90ac11e99b138573345cc,
  join192 0x2660400eb2e4f3b628bdd0d53cd76f2bf565b94e72927c1
    0xcb748df27942480e420517bd8714cc80d1fadc1326ed06f7,
  join192 0xe0fa1d816ddc03e6b24255e0d7819c171c40f65e273b853
    0x324efcd6356caa205ca2f570f13497804415473a1d634b8f,
  1]

/-- G2 isogeny x numerator coefficients. -/
def g2IsoXNumerator : Vector (Nat × Nat) 4 :=
  #v[
  (
    join192 0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a
      0x88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6,
    join192 0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a
      0x88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6),
  (
    0,
    join192 0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f
      0x9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71a),
  (
    join192 0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f
      0x9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71e,
    join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
      0xcd104635a790520c0a395554e5c6aaaa9354ffffffffe38d),
  (
    join192 0x171d6541fa38ccfaed6dea691f5fb614cb14b4e7f4e810aa
      0x22d6108f142b85757098e38d0f671c7188e2aaaaaaaa5ed1,
    0)]

/-- G2 isogeny x denominator coefficients. -/
def g2IsoXDenominator : Vector (Nat × Nat) 4 :=
  #v[
  (
    0,
    join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa63),
  (
    12,
    join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa9f),
  (1, 0),
  (0, 0)]

/-- G2 isogeny y numerator coefficients. -/
def g2IsoYNumerator : Vector (Nat × Nat) 4 :=
  #v[
  (
    join192 0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649b
      0xf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706,
    join192 0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649b
      0xf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706),
  (
    0,
    join192 0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a
      0x88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97be),
  (
    join192 0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f
      0x9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71c,
    join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
      0xcd104635a790520c0a395554e5c6aaaa9354ffffffffe38f),
  (
    join192 0x124c9ad43b6cf79bfbf7043de3811ad0761b0f37a1e26286
      0xb0e977c69aa274524e79097a56dc4bd9e1b371c71c718b10,
    0)]

/-- G2 isogeny y denominator coefficients. -/
def g2IsoYDenominator : Vector (Nat × Nat) 4 :=
  #v[
  (
    join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb,
    join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb),
  (
    0,
    join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9d3),
  (
    18,
    join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa99),
  (1, 0)]

end STFSpec.Curve.Internal.BlsMapConstants
