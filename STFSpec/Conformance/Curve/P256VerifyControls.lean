/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve

/-!
# Direct P-256 verification controls

Check the full raw predicate and verification result through the Curve facade.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` R3/R11 and §4.
-/

namespace STFSpec.Conformance.Curve.P256VerifyControls

open STFSpec.Base STFSpec.Curve

private def check (r s x y digest : Nat) (onCurve : Bool)
    (expected : Except SignatureError Unit) : Bool :=
  let x := U256.ofNat x
  let y := U256.ofNat y
  let hash := Hash32.ofBytes32 (FixedBytes.ofNat digest)
  let observed := P256.verify (U256.ofNat r) (U256.ofNat s) x y hash
  P256.isOnCurve x y == onCurve &&
    match observed, expected with
    | .ok (), .ok () => true
    | .error .notOnCurve, .error .notOnCurve => true
    | .error .invalid, .error .invalid => true
    | _, _ => false

private def checkAliases (r s x y digest liftedX liftedY : Nat) : Bool :=
  check r s x y digest true (.ok ()) && check r s liftedX liftedY digest true (.ok ())

private def p : Nat := STFSpec.Field.P256.p
private def n : Nat := STFSpec.Field.P256.n

private def generatorX : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
private def generatorY : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

-- Each alias has the same normalized key as its canonical partner.
#guard
  let y := 0x66485c780e2f83d72433bd5d84a06bb6541c2af31dae871728bf856a174f93f4
  checkAliases
    0x3a4e97b44cbf88b90e6205a45ba957e520f63f3c6072b53c244653278a1819d8
    0x6a184aa037688a5ebd25081fd2c0b10bb64fa558b671bd81955ca86e09d9d722
    0 y 0xc3d3be9eb3577f217ae0ab360529a30b18adc751aec886328593d7d6fe042809 p y

#guard
  let y := 0xba6dbc4555a7e7fa016ec431667e8521ee35afc49b265c3accbea3f7cdb70433
  checkAliases
    0xfa19cbe154513ba348f2db951afb6e135bac5bd8891282781a032103c3f1289
    0xd9abf5c4e61098a6e653f265770bdba36ecc8073cef99548d89fe2c39a7afa9b
    5 y 0x31ce0b00fa8dd61ef28c7dc5f839c78cf70d60e625e0670bf9c9fce25e89d99f (p + 5) y

#guard
  let x := 0x9e78d4ef60d05f750f6636209092bc43cbdd6b47e11a9de20a9feb2a50bb96c
  checkAliases
    0xb0cc9e314e4180fe18d205010dd1c4410632d472cc4e7ab56cbc04091abe006
    0x8d12c4f19ac41d7877705453a247ab96394e7c093f57ec073a9d150cde6b68c6
    x 1 0x65b0e03e7a27e6f9f4989c72486fcaf0a3ecf3ef60d14f1c11fb5bf071a8fd1b x (p + 1)

#guard check 0 0 0 0 0 false (.error .notOnCurve)
#guard check 0 1 generatorX generatorY 0 true (.error .invalid)
#guard check n 1 generatorX generatorY 0 true (.error .invalid)
#guard check 1 0 generatorX generatorY 0 true (.error .invalid)
#guard check 1 n generatorX generatorY 0 true (.error .invalid)

-- The two generator multiples cancel at infinity.
#guard check 1 1 generatorX (p - generatorY) 1 true (.error .invalid)

-- Both computed points have affine x = p - 3. Their reduced comparisons differ.
#guard check
  0x4319055358e8617b0c46353d039cdaab (n - 3)
  0xad99500288d466940031d72a9f5445a4d43784640855bf0a69874d2de5fe103
  0xc5011e6ef2c42dcd50d5d3d29f99ae6eba2c80c9244f4c5422f0979ff0c3ba5e
  0xbb5a52f42f9c9261ed4361f59422a1e30036e7c32b270c8807a419feca605023 true (.ok ())

#guard check
  0xffffffff00000000ffffffffffffffff79cdf55a4e2f3d09e7739585f8c64aa6 3
  0xd705d16f80987e2d9b1a6957d29ce22febf7d10fa515153182415c8361baaca4
  0xb1fc105ee5ce80d514ec1238beae2037a6f83625593620d460819e8682160926
  0xacd155416a8b77f34089464733ff7cd39c400e9c69af7beb9eac5054ed2ec72c true (.error .invalid)

#guard check generatorX generatorX generatorX generatorY 0 true (.ok ())
#guard check generatorX generatorX generatorX generatorY n true (.ok ())
#guard check generatorX
  0x6b17d1f3e12c4246f8bce6e563a440f2ba1c82d386d3951c00e76e82dc359d44
  generatorX generatorY (2 ^ 256 - 1) true (.ok ())

end STFSpec.Conformance.Curve.P256VerifyControls
