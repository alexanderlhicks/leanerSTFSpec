/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve.BlsEffectiveCofactors
import STFSpec.Curve.Internal.BlsMapConstants
import STFSpec.Curve.Point
import STFSpec.Field

/-!
# Private BLS12-381 G2 map reference

Evaluate SSWU, the 3-isogeny and a single effective cofactor multiplication
over the canonical reference quadratic field. Keep the complete homogeneous
triples, including zero z. No field backend, wire operation or precompile
entry is selected.

Library `EthCurve`.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` (R8).
-/

namespace STFSpec.Curve.Internal.BlsG2MapReference

open STFSpec.Field
open BlsMapConstants

private local instance : FieldModulus STFSpec.Field.Bls12381.q := ⟨by decide, none⟩
private abbrev Fq := PrimeFieldRef STFSpec.Field.Bls12381.q
private local instance : QuadNonResidue Fq := ⟨-(PrimeFieldRef.ofNat 1)⟩
private abbrev Fq2 := Fp2 Fq

private def ofPair (value : Nat × Nat) : Fq2 :=
  ⟨PrimeFieldRef.ofNat value.1, PrimeFieldRef.ofNat value.2⟩

private local instance (n : Nat) : OfNat Fq2 n := ⟨ofPair (n, 0)⟩
private local instance : Add Fq2 := ⟨Fp2.add⟩
private local instance : Mul Fq2 := ⟨Fp2.mul⟩
private local instance : Sub Fq2 := ⟨Fp2.sub⟩
private local instance : Neg Fq2 := ⟨Fp2.neg⟩

private local instance : DecidableEq Fq2 := fun a b ↦
  decidable_of_iff (a.c0 = b.c0 ∧ a.c1 = b.c1) ⟨
    (fun h ↦ by cases a; cases b; cases h.1; cases h.2; rfl),
    (fun h ↦ ⟨congrArg Fp2.c0 h, congrArg Fp2.c1 h⟩)⟩

private def power (a : Fq2) (e : Nat) : Fq2 :=
  if _h : e = 0 then 1 else
    let b := power a (e / 2)
    if e % 2 = 0 then b * b else b * b * a
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.zero_lt_of_ne_zero _h) (by decide)

/-- Observe the parity of c0 if it is nonzero, or of c1 otherwise.
py-ecc 8.0.0 `fields/optimized_field_elements.py:435–450`. -/
private def sgn0 (a : Fq2) : Bool :=
  a.c0.sgn0 || (a.c0.isZero && a.c1.sgn0)

private def tryFactors (u v gamma : Fq2) (factors : List (Nat × Nat)) : Option Fq2 :=
  (factors.map fun c ↦ ofPair c * gamma).find? fun y ↦ decide (y * y * v = u)

/-- Return the primary match and the original candidate needed when it fails.
py-ecc 8.0.0 `optimized_bls12_381/optimized_swu.py:125–148`. -/
private def sqrtDivision (u v : Fq2) : Option Fq2 × Fq2 :=
  let uv7 := u * power v 7
  let uv15 := uv7 * power v 8
  let gamma := power uv15 g2SqrtExponent * uv7
  (tryFactors u v gamma g2PositiveEighthRoots.toList, gamma)

/-- Complete the ordered eta search on the canonical field. With these fixed
coefficients, a primary miss and misses at the first three eta candidates
imply that the fourth eta candidate is accepted.
py-ecc 8.0.0 `optimized_bls12_381/optimized_swu.py:94–105`. -/
private def etaRoot (u v gamma : Fq2) : Fq2 :=
  match tryFactors u v gamma [g2Etas[0], g2Etas[1], g2Etas[2]] with
  | some y => y
  | none => ofPair g2Etas[3] * gamma

/-- Map a canonical input to the auxiliary curve, before the isogeny.
py-ecc 8.0.0 `optimized_bls12_381/optimized_swu.py:66–115`. -/
private def sswuG2Ref (t : Fq2) : Proj Fq2 :=
  let a := ofPair g2SswuA
  let b := ofPair g2SswuB
  let z := ofPair g2SswuZ
  let zt2 := z * power t 2
  let temp := zt2 + power zt2 2
  let denominator := -(a * temp)
  let numerator := b * (temp + 1)
  let denominator := if denominator = 0 then z * a else denominator
  let v := power denominator 3
  let u := power numerator 3 + a * numerator * power denominator 2 + b * v
  let (primary, gamma) := sqrtDivision u v
  let (numerator, y) := match primary with
    | some y => (numerator, y)
    | none => (numerator * zt2, etaRoot (power zt2 3 * u) v (gamma * power t 3))
  let y := if sgn0 t == sgn0 y then y else -y
  ⟨numerator, y * denominator, denominator⟩

private def horner (x : Fq2) (zPowers : Fq2 × Fq2 × Fq2) (row : Vector (Nat × Nat) 4) : Fq2 :=
  let (z, z2, z3) := zPowers
  let h := ofPair row[3] * x + z * ofPair row[2]
  let h := h * x + z2 * ofPair row[1]
  h * x + z3 * ofPair row[0]

/-- Evaluate the four homogeneous rows before their final cross-products.
Use the complete x denominator row, including its zero coefficient.
py-ecc 8.0.0 `optimized_bls12_381/optimized_swu.py:152–170`. -/
private def isoMapG2Ref (point : Proj Fq2) : Proj Fq2 :=
  let ⟨x, y, z⟩ := point
  let z2 := z * z
  let zPowers := (z, z2, z2 * z)
  let xNum := horner x zPowers g2IsoXNumerator
  let xDen := horner x zPowers g2IsoXDenominator
  let yNum := horner x zPowers g2IsoYNumerator * y
  let yDen := horner x zPowers g2IsoYDenominator * z
  ⟨xNum * yDen, xDen * yNum, xDen * yDen⟩

/-- Compose SSWU and the isogeny without clearing.
py-ecc 8.0.0 `bls/hash_to_curve.py:91–92`. -/
private def mapToCurveG2Ref (t : Fq2) : Proj Fq2 := isoMapG2Ref (sswuG2Ref t)

private def g2Curve : Weierstrass Fq2 := ⟨0, ofPair (4, 4)⟩

/-- Apply exactly the pinned effective cofactor once after mapping.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g2.py:147–151`
at `59c1473d`. -/
private def mapFp2ToG2Ref (t : Fq2) : Proj Fq2 :=
  (mapToCurveG2Ref t).mulNat g2Curve Bls12381.hEffG2

/-! ### Owner-private controls -/

private abbrev Pair := Nat × Nat
private abbrev Triple := Pair × Pair × Pair

private def residues (a : Fq2) : Pair := (a.c0.toNat, a.c1.toNat)

private def coordinates (point : Proj Fq2) : Triple :=
  (residues point.x, residues point.y, residues point.z)

private def inverseForControl (a : Fq2) : Fq2 :=
  let inverseNorm := PrimeFieldRef.inv0 (a.c0 * a.c0 + a.c1 * a.c1)
  ⟨a.c0 * inverseNorm, -(a.c1 * inverseNorm)⟩

private def encodeCoefficient (a : Fq) : List UInt8 :=
  have fits : STFSpec.Field.Bls12381.q < 256 ^ (64 : Nat) := by decide
  (PrimeFieldRef.toBytesBE 64 a (Nat.lt_trans a.toNat_lt fits)).data.toList

private def encodeControl (point : Proj Fq2) : List UInt8 :=
  let (x, y) := point.toXY inverseForControl
  encodeCoefficient x.c0 ++ encodeCoefficient x.c1 ++
    encodeCoefficient y.c0 ++ encodeCoefficient y.c1

private def matchesControl (input : Pair) (swu mapped cleared : Triple)
    (wire : List UInt8) : Bool :=
  let t := ofPair input
  let result := mapFp2ToG2Ref t
  coordinates (sswuG2Ref t) == swu && coordinates (mapToCurveG2Ref t) == mapped &&
    coordinates result == cleared && encodeControl result == wire

private def rawZeroScale (input : Triple) : Bool :=
  let (x, y, z) := input
  let p : Proj Fq2 := ⟨ofPair x, ofPair y, ofPair z⟩
  coordinates (isoMapG2Ref p) == ((0, 0), (0, 0), (0, 0)) &&
    encodeControl p == List.replicate 256 0

-- The eight cases cover all four primary and all four fallback candidates.

#guard matchesControl (0, 0)
  ((0x3f4, 0x3f4),
    (join192 0x943b137129c23b21e5fba24a0c63068fcbf2d96cf38b446
        0x5cc0c39123969883c395c337d35ce49cfdd80ebe8311f487,
      join192 0x7ab14fd2921acf4c6d246e2f2ae40eb06b2d02c7ebc8542
        0xedf9ce6c72ab45732778c01ed67471c87ebcb9af400fa178),
    (0xf0,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8cb))
  ((join192 0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f
        0x9a208c6b4f20a4181472aaa9cb8d40190b6f271f91a51c72,
      join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a790520c0a395554e5c694c7f27fb63577b28e39),
    (join192 0x157872e77763f82bda36d2c0cc89b5ff5ba9b1bed68f3477
        0x1c8cba28e9d05fbd75d701bd2152f87bac5654a23e0b3860,
      join192 0x3440be54dcc80829c1e3f584f1b8365b01499ea3bcbf922
        0x64256d582772c48ef058097549f3478d2f376c3efd08d495),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153f8f1b8925a971dafaaab,
      0x182c5e96d42119300000))
  ((join192 0x119076f57e5051b69716abddc7528bb531373889a4cd5a00
        0x23122ea6057c66c76ae955b0e29c0c00e6f288c5cb49246b,
      join192 0x94532647722debf0d8260f419832efa9c9f7b3acfbcab7d
        0xba648e447eab53bf4787ee283a56d1ac2268395efbc5c21d),
    (join192 0x19ab288616df480ef7ce676273718b6b545b58b00771aaf5
        0x8046e1cc5e8575120eedd7fc645572bcb929a6ffbdde6ddf,
      join192 0xa12253c4f1e9e1a17ae8a9c8441e9f07672544f29c1796e
        0xe4df5a7c16745d90ef310ae68e2eb77d63305cdb6e8291a5),
    (join192 0x4f69ef97ee7dba8d6a5201f0634c03f6031b4c6ac7f6b3a
        0x9307214634e8bc1e998163f2aeb59d3f85ffb76b38ee650a,
      join192 0x11668630086c9b75b7972ecf24f5559066858c23d6251f1c
        0xdef83c4f867598c5fe25a3bf2f188369af56ed07a5d6f2e1))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     1, 131,  32, 137, 110, 201, 238, 249, 213, 230,  25, 132, 141, 194, 156, 226,
   102, 244,  19, 208,  45, 211,  29, 155, 157,  68, 236,  12, 121, 205,  97, 241,
   139,   7,  93, 219, 166, 215, 189,  32, 183, 255,  39, 164, 179,  36, 191, 206,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    10, 103, 209,  33,  24, 181, 163,  91, 176,  45,  46, 134, 179, 235, 250, 126,
    35,  65,  13, 185,  61, 227, 159, 176, 109, 112,  37, 250, 149, 233, 111, 250,
    66, 138, 122,  39, 195, 174,  77, 212, 180,  11, 210,  81, 172, 101, 136, 146,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     2,  96, 224,  54,  68, 209, 162, 195,  33,  37, 107,  50,  70, 186, 210, 184,
   149, 202, 209,  56, 144, 203, 230, 248,  93, 245,  81,   6, 160, 211,  52,  96,
    79, 177,  67, 199, 160,  66, 216, 120,   0,  98, 113, 134,  91, 195,  89,  65,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     4, 198, 151, 119, 164,  63,  11, 218,   7, 103, 157,  88,   5, 230,  63,  24,
   207,  78,  14, 124,  97,  18, 172, 127, 112,  38, 109,  25, 155,  79, 118, 174,
    39, 198,  38, 154,  60, 238, 189, 174,  48, 128, 110, 154, 118, 170, 223,  92]

#guard matchesControl (1, 2)
  ((0x2f30c,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffff5f8f),
    (join192 0xba605ef13ccd540570e55c1b222db2f0849c53d68287026
        0xdd56b818a5db2d75647017d4d2b164cdc7e222d6088cc007,
      join192 0x142c8a6e38e16d35d0d6f974c6ab09eac3d551565770dfd8
        0xf8f89073123d696d1f63bf9f374412ba525738b30ea59d51),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffff483b,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffff5afb))
  ((join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a790520c0a3b94999dd2b21f5218a574fec28e39,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfddefca572d226d9bb1564c7aaab),
    (join192 0x512705cf2c9f381be0fbc3a0e25b052dc2eeaf25d099dfb
        0x620016a8ddc2e69ecb494eca0eafc7ad4459cce562a1fb90,
      join192 0x75251ffb7e2ed83e6d9e57f60d18f6ea0693e7df99ae37c
        0x6733d1aa644a8dab4506433fa7636a4a47cc14cd731e6e06),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eab7efb4071ef00a4abdb84d01faaab,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eab836c456710fef6cdd0af1d9faaab))
  ((join192 0x1517b33d97a658a38485de808311f3e29e74d1d22d1e71fd
        0xdca39ec2fc6d71b6f183c0bc4bf2430a53333f0d34d0a338,
      join192 0x194330425f24444e1b1cf16c5a93fd657443816ebb784f6f
        0x3599767381e734c57e59cd5b21a3ab25717c44ec0256b6a2),
    (join192 0x8f0bccad0077752fa81aa40db3211da4d233116f9d17d62
        0xc3db6684a7f4c655647f8df884001305d7d7633f2bce66aa,
      join192 0x5ca07a31a3f93da4f92d837c03c70b4a3be69f614ea7e3c
        0xb5208c034e4736ce4f4995aa83c22d212215e914959ba147),
    (join192 0x16c07010941741764cdcc9ff7cf0c4583e940c07dd41878
        0x8567998b3568fab351b18283563008d2482623c48e4a7fb1,
      join192 0x14a4595103ad76ef2fdcfbcebf5dcd165356cc8d3b0c7f6
        0xe30f985b384a83f6f50115de579644b1c4d188a5746b81ca))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     3, 175, 254,  65,  67,  74,  11, 160, 197, 122,  18, 164,  70,  89, 203,  10,
    56, 128, 171, 104, 103,  29,  89, 225,  74, 218,   6, 151, 225, 226, 132, 162,
    75, 189,  16,  39, 231,  63, 178, 165, 250,  27, 123, 131, 162, 238,  54, 147,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    10, 251, 116,  25, 180, 140, 244, 177, 212,  32,  92, 183, 166,  91, 118, 187,
     0, 218, 122,  59, 223, 161, 184, 218,  91, 253, 163, 132, 170, 120, 226, 125,
   190,  72,  56, 210, 102,  12, 136,  92, 128, 132,  94, 131, 255,  78, 234,  48,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    22,  71,  38, 135, 178,  78, 131, 203, 183,  43,  98, 107,   4, 243, 126, 136,
    15, 242,  39,   1,  80,  10, 178, 118, 247, 165,  83, 205, 149,  49,  91,   6,
   243, 159, 143,  33,  33, 138, 171, 195,  54, 122, 236, 160,  21,  35,  34, 232,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    10,  23, 232,   0, 106, 163,  37, 134,   2,  90, 115, 251, 159,  81,  71,   6,
   122, 238, 193,   2,  65, 168, 236, 168, 216, 226, 241,  33, 207,  24,   8,  12,
   251,   6,  24, 197,  40, 217,  42,  90, 213,  56, 199, 255, 207,  70, 216,  31]

#guard matchesControl (5, 0)
  ((join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffff5a517,
      0x426a64),
    (join192 0x12f004c59d9ecaa934472b83d56253dbb14e24edf5b56a5
        0x267c0c5ac5cc1987a315f464c3ebc4ff8c89211128f9d7aa,
      join192 0x10c43585d3bd7e3aae85858df80842ccd05c309d91db13e8
        0x903bf3b5b0ee71c1111084aad84151c461cf4ce85f1ef81c),
    (0x91050,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffff8fbbb))
  ((join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a791fcb2e460e0676c2ef0be493fc48dbee28e39,
      0x74d2e63d9fd63cf3d0469f0764f751280000),
    (join192 0x255cd0c6a419582dc3db4e168efa919cdeaa355f14a0544
        0xc3f2de6f6faa33605300a0a9ec77d7fe712123e3c9de1367,
      join192 0x12ee7e5b5f965fd7ec80e5f9739bbf684a3a7b8bc366b98
        0xf1e89ba2b46af67dde75c1085d2a93d8cdcbeff279eea23f),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0b13171156052bd01d654e3ca31977d1faaab,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b07d05ea463a4f389870686be8d24ac79faaab))
  ((join192 0x787a7830fccb484cf016db5af5ab5b84f82ecafa046b513
        0xfaa0631bd7fa70dd2163c639cc9ddaa91507104ab9308ed8,
      join192 0xd3538b470cf0ddc90f383540c10aa1a69fd8a868ee32eab
        0x407b3ce5437b20c470a55208b0587b76f6ac563115d3e3a7),
    (join192 0x700b9d0248e1aab8157985408bcae7c4d24f7b1d19b07bb
        0xd74b248631a5cfd3399358a607f453b811b85c2924cfde49,
      join192 0x7c45216ef2da8126fd844ab66b0740d5eed8ef23c01c333
        0xc26a099f411b94b9cbc870ae321c9cfe1b9a037667e96367),
    (join192 0xb877a07f5eb1923e2f09a9110952be52d5d5ba33e60e3c5
        0x9b4a23bd13775234ee1b149dabb2e595181c4f6a5bd9610c,
      join192 0x22e1fbcd9432963976e0db50d0f2a1a999d15d0df056858
        0x523b51507f0ff0f4f5f70d7aa9fde6f75751a0ef17c53cc5))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     1,  25,  74, 135, 205, 239, 201, 116, 131,  90, 165,  42, 224, 200,  83, 138,
   144, 202,  29, 212, 189,  58,  22,  35, 198, 171,  16, 180, 212,   5,  25,  30,
    71,  16, 203, 102, 141,  88, 232, 190,  67,  60, 106,  16, 188, 120, 105, 105,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    19, 238,  32, 212,  36, 228, 110, 209, 199, 142, 195, 127, 137, 246,  27,  60,
   131, 166, 198,  73,  29, 244,  23, 233,   3,  19, 155, 111, 210,  61, 148, 139,
   176, 209, 158, 189, 135, 208, 172,  54, 151, 214, 155,  49,  16, 230, 175, 149,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    22, 147, 112, 136,  64, 139,  69, 192,  66, 233,  28, 230, 112, 167, 249, 251,
   164,  37, 251, 174,  90, 127, 112, 218, 199,  18,  42,  99,  24, 183,  40, 171,
   160, 203, 133,  44, 148,  61, 183, 176, 114, 238,  25, 185, 115, 195,  84, 178,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     2, 220,  74, 121,   8, 250, 154, 137,  15, 166, 136, 180, 130, 130, 235, 247,
   107,  26,  53,  75,  41, 189,  97, 201,  35,  60,  69, 218, 128, 158, 124,  23,
   125, 182, 108,  74,  41,  50, 159, 204, 128,  50, 173, 170, 191, 186,  84,  90]

#guard matchesControl (0, 5)
  ((join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffff66abf,
      0x44bb5c),
    (join192 0x89b3e263746772c0a2e55978e906c81bc52e143a1c020d
        0x679a302860f508d78c66a03ec9218974e04579743067b1bd,
      join192 0xde332362b4216563a17cf1493e9bac0936e8287e9f8a39b
        0xf6d1e52d48308954af6ff6a6d40915f9c9ba068591d5bda1),
    (0x93f30,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffff89dfb))
  ((join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a79274d582f8e3819df5d72b86afa3cf31028e39,
      join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a790a78ee20185a4b4bb8d9e8578c8e651028e39),
    (join192 0x1d328abb0a392feac254469539b7b3f460ec2a5b0bf7548
        0x1af23b49d892c813c5f61dd1511b870c0fd3b4dad9c549c0,
      join192 0x5d1c104a99c470632d2029b1f2f4d864e2595caf57d3882
        0x971fddf3412ff9aa7333429d8369e9f39d882ef0a4f3e639),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b08f76325547c20f2aa601dc8d0947401faaab,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b069376508550e29955a90be42f321fd9faaab))
  ((join192 0xb67635bd400eecdb3390d2b6054b8d01d7318a3709f3be3
        0x6ac688ab9af4ae956e727589362d59198f773f3c96095710,
      join192 0x19bf08494d8e1156dc70a474229a9234f28f782fc7abe15d
        0x0e00fa3a1fba51b82d1313728807aeb9f6ced47c51443800),
    (join192 0xdd562daa5b694cb3f78b70b06a52d1150fb6a0d7d979daf
        0x76d86aeda715e30e014e6a580eb834c5a901168ff91ebfff,
      join192 0xa42f902121280f27f0a00d5a2bca012487490a55a906366
        0x40ba0d2d2b54b990d844c6adcaa593ba8c525145ff315e8d),
    (join192 0xec9edee71b58e6d847e8622f381fff8384de61ae33973ce
        0xc1600be50b5915d7ed824ece052e7276e25eabe3cbe8714d,
      join192 0x14178eae7d73eaacd0c9b83fe971a1b1c402ca137b626838
        0xecb3c64877813557350b3b273bd3f445da07881672a87a09))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     9, 232, 164, 147, 106, 191,  27,  46, 232, 118,  98,  50,  73,  20, 110,  43,
   213, 185,  68, 142,  10,  47,  57, 218, 172,  21, 173,   0, 176,  39, 221,  62,
    22,   8,  62,  45, 227, 178, 231, 108,  66, 149,  29, 195, 250, 107, 210, 248,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     9, 218, 115,  94, 218,   5, 157, 155, 185, 143,   3, 253, 229, 143, 104,  15,
   236,  41, 231, 246, 241, 119, 148,  72, 195,  90,  52, 250,  71, 138,  76, 183,
   146,  30,  81, 217, 115,   8,   5, 192, 224,  80,  83, 222,  24, 140,  24, 186,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     3,   5, 214,  81, 159,  52,  97, 103, 227, 224, 175,  25,  88, 248,  20, 231,
   205,  38,  67, 114,  64,   0, 157,  51,  29, 174,  34, 152, 112, 110,  99,  99,
   109,  14, 173, 120,   1, 129, 152,  64,  29, 104,  47, 178,   1, 153, 193, 194,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    20,  47,  76, 254, 138,  67, 146, 174,  90,  11, 106, 161, 188,  95,  46,  18,
   173, 178, 183, 242, 243, 205, 117,  47, 169,  54,  36, 223, 102, 209,  30,  23,
     8, 202, 107,  90,   0,  98, 157, 133,  52, 192,   8, 118,  81, 164, 242, 209]

#guard matchesControl (0, 2)
  ((join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffff6963b,
      0xec330),
    (join192 0x52138d127c3f0a0dbff62a0db7239411f4bd20fbbda5e82
        0xb1a777697bca03eb347c267c0a9ed857d71b20346192f83c,
      join192 0x702905c003844e8113ff2b943e374d93282dafc4ee8fe43
        0xe90a5d965e9165bc476d9e4bdd4eb2da03b62e0e23670712),
    (0x3fc0,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffff762b))
  ((join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a7905212f0ddf4890a29d60fdaf98396aaaa8e39,
      join192 0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f
        0x9a208c6b4f20a4175efd6addc0125e1869724a8b55551c72),
    (join192 0x1765f34b8b3a112f550943ee9b32893f530440b9c03c588f
        0x64301632139a7fffefef1cf3f2500423b318b8fba9f51e1e,
      join192 0xb470f4c1fe3209d248e8737a6c61731c755af321a009acf
        0xc4a24c985ec856836aa4c57fa9bfeee3ceeed2d2d6852cfe),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f622f8bf926aa60115ff182b80bbffffaaab,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f623df6b6182bfe1ec040da06c33ffffaaab))
  ((join192 0x117b5ec861bf5a72b34811ca0cd62a4f62ec1b92dd8abdfe
        0xe51e3c4b53ca6c675248e4071c294057996bf6a7aa76c175,
      join192 0x11944bacdc12b67dfe35338c77278a752c6870ca160e98a8
        0xccf984cc6be2fb65fc00954de8c175f35b6365bb1fe9944c),
    (join192 0x187e24275209960001bde33d01077588efa988f2cebc705f
        0x9acdc8e139c22c5c5b4a8b7de026b5556330bb2273d36b03,
      join192 0xaba6581771e91283a7755f5cd6ef0e574930ee62e7e9ff6
        0x6e4ab17488339e477287d26703e533adf48180917a34542f),
    (join192 0xc6d8e39fdc7d703976f3e4a1f957404063c87c56a73cffc
        0x3664015d4a31951d19b3926f99447af4d51a0152db56e7b0,
      join192 0xe0f7282d3b5621b83d9374b1a128c7dfaaa609d47134941
        0x7f0e870ddbc64aea2025e5fffa47968c984d2f96292cd1a0))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    13, 207, 117, 144, 182,  49,  14, 220,  51,  43,  61, 124,  88, 119,   9, 111,
   210, 156, 136,  12,  68,  78, 211,  64, 161, 197,  63, 246, 165, 216, 239,  12,
    99,  98, 160,  56, 213, 116,  87,   8,  87, 228, 241, 202, 194, 196, 205, 184,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     4, 125,  56,  28,  37,  17, 108, 122,  41, 172, 255, 136,  76,  51, 200, 142,
   218, 220,  54, 203, 253,  52, 120, 141,  51, 110,  65, 214,  80,  66, 179, 184,
   173, 232,  46, 236,  58,  99, 117, 170,  26, 178,  12,   3, 157, 208,  30, 250,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    25,  39, 194, 149, 224, 181, 127, 213, 151,  75, 162, 103, 103, 185,  96,  82,
   176,   5,  87,  49,  85, 166,  51, 133, 113,  33, 197, 142, 163,  87,  85,  80,
   211, 165,  39,  79,  61, 132,  11, 249, 233, 213, 143, 131, 245,   2, 126, 106,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    18, 248,   5,  80,  50, 100,  67, 121, 216, 212, 107,  86,  58,  99, 241, 227,
   102, 236,   1, 122, 143, 198, 114, 135,  66,  31, 180, 108,  77, 132,  28, 150,
    89, 158, 184, 106,  44,  44, 195, 129, 208,  20, 181, 226,  42, 204,  68, 160]

#guard matchesControl (0, 3)
  ((join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffff993d97,
      0x9b83ec),
    (join192 0x17e109c0d6d57f4d3cc5d102031ba67f5d2560fb8f5eae4
        0xa945f069487bb5361048a0ace097edd69462ead98cc8850c,
      join192 0x3f63e1854beda7ebb0679ff87bd8c33cde5c269f314013d
        0xbab70d46157a6ee518fefca006a2601a0b5d17b40fb8ebd8),
    (0x13830,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffffeb5fb))
  ((0x4aabd61ef5e90012e7de8b90f9d9f0fa5a80000,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6072ecb462263aa819862217dcc78423a67aaab),
    (join192 0x73cfb945ce6d63c4100e44692dc2629cbff3bf79fb1841e
        0x9a0f35953e652e5d5ee0de7a979ab9d9242f5311cfedc646,
      join192 0xd4a9dd9b5c5360c43d430f783d956eb7a69426570485c06
        0xa429600951620450dcddcadcb35618a143a2b7efa808414d),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f657dd95275f06e4799af8ec219095ac799faaab,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6a0ca15ad14c397ab2769da09b0d0bd325faaab))
  ((join192 0xa20478aa495983ca8611c66963fc48fd378acc923c5fc67
        0x3aa14459ecdffbfdf8cd501e4a48f4a274816d43c9cd5fb1,
      join192 0x7ad24b77fd447bd90ab1a5694d1cfa3a8f39bef37325f1a
        0x6f60cccf526ead6a29de23ed76023c063c2a3ca1873b8ca0),
    (join192 0x1219b80f37cf5e658103e41fd36ec327706d4d8794ad5fb1
        0xe36b937af9bd7861b41a6d0e36d61fd13f8fa50e20fe8fd6,
      join192 0x106031173f5635db936437ebbbe762d060d7dcd6309e7140
        0x92e82beb30574de3b7f2b5e06a1713eb4b46ff5d1f4db25f),
    (join192 0xa87fff15cc285711ffa2e16851a3a86bce8ee19970936fa
        0x71882de48d7840ccf5d8a694ba496733e1d0bcae904fbde9,
      join192 0x100a916be008812f47131ac3b683ad18db80654c99b8f83e
        0xe6f80b5f00aa0700c2e22cb05a8b9f46989f7f351acd2307))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    16,  42,  78,  44,  37, 230,  11,  87, 217, 117,  91, 174,   3,  50,  56,  24,
   222, 251, 129, 100, 165, 193, 103, 202,   7, 175,  60, 122,  81,  30, 143,   1,
    35, 166, 166, 130, 179, 137,  26,   9, 153,   3, 241, 154, 244,  76, 251, 197,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    25, 250, 207, 178,  18, 150, 252, 195,  22,  46,  92,  13,  37,  84, 226, 112,
   169, 224, 119,  20,  49, 234, 189, 207,  50,  86, 203,  37,  26, 109, 180,  28,
    21,  31,  29,  78, 100,  95, 195, 217, 241,  97, 200,  84, 159,   4, 254,  61,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    17, 218,  68, 193,  61, 239, 148, 146, 165, 148, 244,   3,  18, 137,   5,  38,
   250,  97, 105, 145, 201, 245, 124,  40,  87, 122, 165,  17, 141,  61,  54, 123,
   112, 253, 235, 150,  91, 223,  59, 241,  68, 103,  42,  88,  18,  18, 181, 199,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     6,  93, 215,   8, 248, 171, 104, 136, 226, 169, 197, 185,  57, 100, 154,  55,
    71,  51, 217, 152,  93, 154, 174, 117,   1, 185,  66, 242, 106,  91, 230, 200,
   216, 177, 235,  72,  77, 108,   4, 167, 157, 207, 237, 110, 226, 212,   9,  83]

#guard matchesControl (6, 4)
  ((join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffff8f0d369b,
      0x486f2ed0),
    (join192 0xe2badbe7f4963ec2f4bf445d72a0ae50552d172e900154e
        0xaf1126f3c27851ee92dd0bb46c3efbea83149808ae1f385b,
      join192 0x8c9a0d9d3d412529d5e86d26e3108ad8caa2cb5cc293fac
        0xa348c09d8e314a7ce00ddd4e47c2904c5f275b66c8748c5a),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffff871eb,
      0x310380))
  ((join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7009e
        0x3aa1f38431f74dcaf6274abe304c4f0a43d103f6aaaa8e39,
      join192 0x11560bf17baa99bc32126fced787c88f984f87adf7adeff0
        0xdb94a93b0a11a8baf4449411949169a3f85f2fa755551c72),
    (join192 0xd1ae0bb58141e8a8b6775be7d141f1c19f7e09017565659
        0xe0af04a478d93849e91dc0318dba4e28dba16c0f1d50de37,
      join192 0x2f03467eb1bf7ce856a467856729d60b305868d0a343b5
        0x055ca60b7ccc2ace231ceb98ec9ca21ce8eba908ae18c6f2),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f385126b
        0x8f37eab44b7cdfd5dfbc56358faa300573523523ffffaaab,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f385128f
        0x30cb4cbf406c1cba96ad8bb5202c18ef484c7b4bffffaaab))
  ((join192 0x7a81791ad679f465c4efab7de79ffbb2d3965ec3310e788
        0x529332d41f7ddf8e9429464ea412c19e1fedf6fe06520dfb,
      join192 0x179278120b3bd49cddeaf44f19fc94059ff2b022531e7ff6
        0x623213ab6609f8a8fe71eb6ec505e7c8ac50c99deb6d94cf),
    (join192 0x10148d555add57685645208a46ebbf80c029e345ee999b4c
        0xb62e3066af635b75b19e25c52d4663e23afac38cd0144d0c,
      join192 0x138905445a90de9232b1a7892e68286bb420482a9b86d6a6
        0xe62e4d4279ad619c1e4a8b9d005f8e16492a495ce0418bd4),
    (join192 0xbd37ceec47b9e5738a74a9f464bb7665c97f85af561db55
        0xc34b76a2c3b3f16d92159f02f9bcdc2ee38643e9bca39409,
      join192 0x673be50af1db45edcd05aae57da5795bbabde5dbc3f44cd
        0xd7db976de133f3c85efdc204eccf889c793a7cf3756531b1))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    11, 127, 127,  68,  31, 101,  86,  22,  87,   3, 150, 129, 220, 149, 204, 164,
   177, 231,  21, 101, 178,  54,  42,  67,  68, 144, 225,  62, 125,  84,  96, 209,
   110,  86, 254, 209,  97, 207, 124, 166,  76, 193, 224, 165,  30, 154, 198, 233,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    22,  14, 222, 244, 241,  59, 152, 125,  34, 152,  67, 236,  73,  14, 243, 160,
   168,  61, 133,  56, 172, 121,  88, 219, 139, 194,  96, 160, 117, 198, 167, 113,
   201, 224, 198, 192,  22, 198, 150, 151,  50, 222, 234,   5, 150, 142, 225, 110,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     2,   2, 109,  31, 123,   2, 176, 145, 105, 215,  62, 244,  32,  39, 138, 231,
   118, 246, 106, 142,  10, 243,  29, 124, 217, 220, 117, 195, 172,  80, 236,  98,
   113,  96, 226, 206,  11, 179, 167, 231,  49, 250, 172,  26, 238, 227,  85,  97,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    13, 110, 140,  83, 190, 140,  26,  20,  52,  93, 178, 242, 109, 186, 236,  19,
    89, 135, 178, 141, 222,  24, 251, 136, 130,   0,  59,  34, 128, 235,  72,  48,
   226, 150, 170, 199, 238,  36,  35, 188,  56, 127, 226,  79, 241,  99,  85, 119]

#guard matchesControl (0, 1)
  ((join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffff8717,
      0x5aec),
    (join192 0xde51c5cf0f31feebc01c96699383e705571ca99f36974e5
        0xec7d5afcd14fea173c15803cf465e14b4df4c814d84b2fdc,
      join192 0x11cefa5f00dd93aca0467c0a19629fa085f53a19d7239229
        0x8183628483e2aad7c07c88380192627bdb9727a79d820305),
    (0x4b0,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa5fb))
  ((join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a790520c0a395554e8bbfec747071682e2528e39,
      join192 0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f
        0x9a208c6b4f20a4181472aaa9cf091ba5641037a5297d1c72),
    (join192 0x12d1a0245e6b146e17ede82666cc735a36c8ea918fbd8b32
        0xcc7a624ac327e485b09d2c903818432c2fa4a96eafc7c453,
      join192 0x118bb2ad540e9a5ae103d62814e75d02c858a175a9cd22a7
        0x4d13bcd567fe5cd251842c7efd7a3a319fe4a6f7f51ab106),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeaf48dd59f4406997139faaab,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeaf009f53f93d20d0a25faaab))
  ((join192 0x668ca2d3228038277bb95029a5d3b5f5346fc17fa7bc19c
        0x1c8822ce74670d4d9f1695fb38077ab6d5fa4b69f5951d68,
      join192 0xfa3b949efb56cd1e0d8117f1a59caf80ec77e1e2fcd5c
        0x5d714dba86c27e0305a4ba79df15142c7d298f44ae6d9320),
    (join192 0x154fd13dd94e4544cb6c24cf93ab3314ed689e1ca3c88b21
        0xb118b786c2432313ff0ab6c63b61bb3074d495d342ab09ec,
      join192 0x195d5c4f8ffa6778d3e4b97ffb9f9fcaa9cbea5afdfcfc97
        0x5b7b76c267aa5eb38d59e38834ffc458e11ddc4d07b964fc),
    (join192 0x1ad0909e3af39e9516f1d3d5291fc0233536e0c59031fb1
        0x3ec8dc0ebf4e5b131c4c2890dd094d164a7491b78665be4a,
      join192 0x665857fd3d4e0321882540323d9922f4150e3be8acb0b54
        0xa9759d0cb438927f1fd6cf1222049332e253c03f758ce010))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    15,  90, 185, 171,  81,  43, 172,  14,  90, 169, 212, 190,  50, 106, 254, 251,
   250,  93, 178, 219, 166, 200, 128,   0, 241, 207, 234, 160, 205,  98, 178, 178,
    96,  73,  53, 226, 121,  73,  51, 215, 111, 152, 135, 186, 231, 237,  40,  81,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     5, 217, 145, 251, 105,  15, 218, 209, 146,  58, 193, 131,  65, 136, 237,  69,
   209,  96, 161,  94, 229,  84, 122,  68, 118, 184,  54, 161,  88, 169, 136,  66,
    54, 132, 100,   8, 184, 171, 213, 217, 146,  23, 135, 109,  18, 248, 245, 214,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    16,  85,  53,  70, 129, 186, 102,  61,  40, 141, 154,  82,  86, 132,  76,  72,
   236,  67, 226, 126, 159,  43, 135, 206,   6, 133,  13,  74,  86,  97,   9,  92,
    24, 159, 139, 171,  87, 128, 147, 210,  22,  29, 176, 179,  37,  80, 243, 160,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    24,  78, 232, 144,  35, 163,  97,   2,  31, 157,  40, 142, 101, 222, 177,  43,
    32,  69, 177, 227, 210,  86,   5, 144, 252,  49,  57,  53,  76,  81, 183,  86,
     1, 140, 243, 197,  74,  19, 246,  12, 183, 185, 112,  86, 124,  57, 192, 143]


-- These cases add the remaining c0 parity lanes.

#guard matchesControl (2, 0)
  ((0x895f0,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffff45cfb),
    (join192 0xcfe779d0a7eaf6c453ce6b8dedc6eb09965234894426d71
        0x57165d56b5f552f9bf3dd15e555e98a3857d97013632e41f,
      join192 0x162c60d254214bd5504f25f95d0cef2d7c3992cf4dcfea5
        0x29181f711437d261822a572f5e19996fca6758a16070b2f8),
    (0x3840,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffff852b))
  ((0x70e342d43d227d6e33905680400000000,
      join192 0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f
        0x9a208c6b4f20a41735e0a83b918aa2301934311f55551c72),
    (join192 0x91facbca06d988e55c4ea9e7c433f308dbbce90a7e0844
        0x08d4fd002ef410a36a82020a29f0ae853ceef88436efb4ab,
      join192 0x13e9063319e5829f604f88cef3b9a6824321a1b050d8ceb1
        0x18fd88ceaa1e67155d94f107789574a270734c90e8567a2f),
    (0x12d92d42d012b818c7116e5a400000000, 0x3cfbe39f6581bf3fce118e2c00000000))
  ((join192 0x136d4d4cb361ebbacb83ea7112a07c7efaa7cc7e6af97b59
        0x00bdc1a8b02c89b287a2e7bd538a08ef7e4e802a9aa110f6,
      join192 0x7e607a8412e648351519b95840f18d3929b482231f305dd
        0xd0178beadcda1e8fb9001e11087dc0478b52e3acd9a70679),
    (join192 0x1408ce0ab6890f535ab6168d0fd2fe00a0815cdb4c5748d9
        0x07cb4434890321ac79ffb6ed741839a8c8891f1fca499c84,
      join192 0x1538584f43227e4fe978b3fa93d2dac2192e5b4a80a82f76
        0xf7899ffb632fb76e021236f79da7363fa07865ef943a385c),
    (join192 0xc44b320ae8f83aab67515cb0275c0b1fcc6dc6a8fee8579
        0x7186120b4079c4bd65264520985d37bb7f79b404d16898ef,
      join192 0x10de515749080fd636ad84714aa795067db0a7aeba95a8da
        0x7382af8cb567dd37520e573a711d490e74b964a6d9caaa5f))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    16,  26, 220,  66,  97, 168, 164, 223, 137, 176, 205, 120, 243, 144,  26,  15,
    32,  15, 144, 161, 238, 242, 155,  90,   6, 249, 126,  10, 185,  32,  91,  59,
   235,  91, 139, 112,  95,  92, 198, 153,  15, 101, 162,  18, 125,  63, 133, 237,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    13, 123, 234, 200, 248, 231, 213,  84, 143, 132, 189, 173,  69, 107, 100,  46,
   184, 148, 107,  68, 200,  41, 150,  62, 129, 168,  24, 147, 225, 136,  77,  23,
    16, 226, 241,  54,  28, 180, 217,  33, 221, 255, 183,  97, 208, 240, 144, 213,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    21,  85, 108, 170, 193, 193, 225,  25, 147, 145, 233,  25, 247,  87, 223, 125,
    38,   8, 244,  45,  41,  69, 197, 154, 131,  17,  49,  68, 186,  99,  14, 170,
    89,  42,  30,  30,  12,  57,  63, 195, 255, 116,   7, 141, 212, 167, 200, 218,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     2, 155, 199,  88, 188, 101,  25,  95,  25,  88, 223,  83, 190, 244, 255,  77,
    17, 190, 175,   5, 190,  13, 121, 244,  16, 163,  74, 184, 172, 118,  51, 132,
   155,  61, 113, 220, 129, 184, 239, 167,  17,  52,  36, 146,  95, 190,  59, 237]

#guard matchesControl (1, 0)
  ((join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa6b7,
      0x13c4),
    (join192 0x8c1432b42e411bae2fbdf81d4b1ed50b27f7fd7bc2d75db
        0x201f4cafc5aa1dff78778a9b1b2aa98faa971f414e62cc45,
      join192 0x152e5b0289200a466a96a396d458a939a339de582c216edb
        0x1356674ac9731e04a0dbe5ded0df870f3756dfd2b50ee625),
    (0x2d0,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9bb))
  ((join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a790520c0a395554e5c6b2ae102c7f536c628e39,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153f7d8d0bebdc321e7aaab),
    (join192 0x3409bc5f095527f79e6953b0f1a97b9b19af712cfd62df3
        0xc52acb4877ad08161a732374108f880e6b520d5d9f1f30ce,
      join192 0x853299ad5e3c73c87bde3c473846c7b57ed11b54a05e354
        0xa18c2c39a2b297d5ed5edb1583ecc7896e1fa472a84bae77),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153fd10bc5640e6ba1faaab,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153fd80324a93d7b29faaab))
  ((join192 0x9bebc58be8de51458e390cf1741b8fe73ab36104462069
        0xf5430de2d820d0cd17aaa5587c121d4eea30b75bfed78e72,
      join192 0xac7ff84b41bb69da842bf6dca900c172a6dcca799f9ea02
        0x78c640fe372ea4d1963bc93bd986906ef34ed355f79e20df),
    (join192 0x1556abaa9eb943c32331d867265b210d79ac6088dd246add
        0x5dc3578bcd0587bc0f7db55951315168e315ce3a85fc6fb2,
      join192 0x113d5e23690ed08a5d1d9b8792470946383d9aae63045025
        0xab3f9d7388f16d2aabe0f927daee28f1d0c6c84d5f8c4b6e),
    (join192 0x18962bbcd0f23eb625683cdd31309df1cc4e96608f32fef1
        0xd00515cf2326f2a5684ae25647a16e9a54bd6f12360ddfbb,
      join192 0x1044b7ab240a03f22aee603c3f0312f8834ecb665e692409
        0x9927c636d91250970bbf3b76fe1ed4a844134e542ccb482d))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    23, 112, 212, 246,  65,  34,  94,  26,  28,  15, 125,   5, 133, 114, 153, 118,
    62, 152, 228, 126, 198,  53,  91, 129, 221, 108, 218, 246, 219, 104,  37,   5,
    47, 113, 211,  94, 222,  58, 248, 183,  15,   4, 100, 116, 196, 141, 113,  46,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     0, 225,  43,  85, 216,   1,  96, 125, 151,  96, 248,  99, 122, 200,  10,  79,
   236, 236, 211, 235, 116,   4,  91,  52,  46, 227, 199, 221, 221,  32,  55, 231,
    45, 237, 204, 194, 126, 154, 137,  73,  29,  78,  87, 189, 229,  85, 254, 173,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     5, 105,  90, 116,  14, 170, 232,  69,  42, 136,  46, 118,  71, 242,  43, 193,
   119, 130, 176,  10, 250, 123, 107, 226, 217, 116, 130,  74,  42, 124, 186, 126,
   236, 226, 108,  96, 103,  29,  65,  20,  82, 102,  88,  41,  18,  35,  83,  35,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    20,  62, 247, 123, 167,  47,  40,  75,  91,  79,  92,  94, 162,  39, 210, 105,
   217, 138, 140, 247,  74,  92,   4, 138,   7, 133,  40, 116, 213,   6,  50, 128,
   108, 246, 107, 194,  93, 176, 137,  49, 157, 242, 238,  63,   2,  18, 252,  28]


-- The valid fixture controls include a point that reaches infinity only during clearing.

#guard matchesControl
  (join192 0x3f80ce4ff0ca2f576d797a3660e3f65b274285c054feccc
      0x3215c879e2c0589d376e83ede13f93c32f05da0f68fd6a10,
    join192 0x6488a837c5413746d868d1efb7232724da10eca410b07d
      0x8b505b9363bdccf0a1fc0029bad07d65b15ccfe6dd25e20d)
  ((join192 0x12eec0a46869fa76a61a2f36b28033c11595ac72da38c64f
        0x3997408c2e8d310e5c84963f0eeae46c1f5e29e8b850a7d4,
      join192 0x5b3e9318629d7b88ab513cdb6d5d5790ef9e85c14d18c56
        0x839532f916b3c3f3612ae53071bc33e1d0a5b31eea84ddce),
    (join192 0xf4dacb9d3dae0df48b624cf455ecab4f90c491fc6b91fe5
        0x69286e5be613393d5f92c4a1c762d0d4556112bca02d5619,
      join192 0xdccb98d431fd35508146202ecf8bfbb0f9cff2b56ca4940
        0x3f3c5c6463e3e51014ff93b2bcd7b2d07a34739e51b791a4),
    (join192 0xd55b70b56101de4cbb7f8b204adefa888bb8355a3b76d1a
        0x93d9f79cc53e7c158c909b10be3fdae043eb93cfc93da6f3,
      join192 0x59c1d3f9d87bc57853141496fc8ce6025bb0b2d631a3e1e
        0xff47751ff1b2dbaa813ae43521d0176d0e5841deb7100fc9))
  ((join192 0xd0bc7a825b7015cdacd9c015af229c217c54f3893ca57d8
        0xfce47bd0933935bc355c83f194af7c024c610b3d77c7a15d,
      join192 0xa7ed9128edee915c9109064e524e72b6fe79e2f5e183c58
        0x1ba1b6d131c9419d9077d57d15e76b937858f33564e7fb72),
    (join192 0x1550c527e9cae0a10ea9d0ea5e4cbb8646b178e9cb286bbd
        0x0d355eabfbeb8e9644745a1a1f406f6125711c083ab6b582,
      join192 0x12f7e59082d594ac840b5da731c24b7324ea4d07b770dafc
        0x6c2234506e1f6e102a80c1c8aea9ae1599f05599d6fcac34),
    (join192 0x8a4f566b2bc72f51c77f650310dff569d0d1924723879d2
        0x2213b53dc854c0ca04548206c07a72b6afd0ac40d9e37857,
      join192 0xfa985b81c46d256604ade0b48d3cb9c01787799644e69b4
        0xecee92f8bb8e2c23638b53196c88a1ba06ee846d29f5bc75))
  ((join192 0x3ccb41e9099a264bb4770dab75085a911c71ab0883fc400
        0x45d71586076452a6d1892222bcf0eb787bf36a06e5b8d905,
      join192 0x19a8f735360e2a78bb800020ed7eb1c7e9903ec2729e21b2
        0x7efbecc723d4eeb054e024b239ca2337b10bed1c55bd071e),
    (join192 0xc4b661fe03c59497456de7f1beed69e31d06929fbd01984
        0x7096af7dac5661209cfe53c5ad0915e1c829f1db33668202,
      join192 0x16983dbb0cb92be4fab84ab3ab90d14bf8d63774bd9042ec
        0xcbbce943935a3e81f6435ca4d2fd12f90bab49460cf7baad),
    (join192 0x114904ccfc33c466190959edddaf2690ccc6bd9874ad90e
        0x06f404e858ddf77db2b36f23a8c6e60bcd668c2816769dac,
      join192 0xcb78dd292f63de52529b05ee1889b9f1c5dfc8cf2a024bd
        0xbd62f6c2676a76189d0714f756844b8ad49217e76bd24246))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    14, 164, 231, 195,  61,  67, 225, 124, 197,  22, 167,  47, 118,  67, 124,  75,
   248,  29, 143,  78, 172, 105, 172,  53,  93,  59, 249, 183,  27, 129,  56, 213,
    93, 193,  15, 212,  88, 190,  17,  90, 250, 121, 139,  85, 218, 195,  75, 225,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    21, 101, 194, 246,  37,   3,  45,  35,  47,  19,  18,  29,  60, 251,  71, 111,
    69,  39,  92,  48,  58,   3, 127, 170,  37,  95, 157, 166,  32,   0, 194, 200,
   100, 234, 136,  30,  43, 205, 221,  17,  30, 220,  74,  60,  13, 163, 232, 141,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     4,  59, 111,  95, 228, 229,  44, 131, 145,  72, 220, 102, 242, 179, 117,  30,
   105, 160, 246, 235, 179, 208,  86, 214,  70,  93,  80, 212,  16, 133,  67, 236,
   217,  86, 225,  15, 161, 100,  13, 253, 155, 192,   3,  12, 194,  85, 141,  40,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    15, 137, 145, 210, 161, 173, 102,  46, 123, 111,  88, 171, 120, 121,  71, 241,
   250,  96, 127, 206,  18, 221, 225, 113, 188,  23, 144,  59,   1,  32, 145, 182,
    87, 225,  83,  51, 225,  23,   1, 237, 207,  91,  99, 186,  42,  86,  18,  71]

#guard matchesControl
  (join192 0x7355d25caf6e7f2f0cb2812ca0e513bd026ed09dda65b17
      0x7500fa31714e09ea0ded3a078b526bed3307f804d4b93b04,
    join192 0x2829ce3c021339ccb5caf3e187f6370e1e2a311dec9b753
      0x63117063ab2015603ff52c3d3b98f19c2f65575e99e8b78c)
  ((join192 0xa9490b6d21a3d316a37a7974f57d4b2304310ae7ca2cd4b
        0x91cc211d1e80a6288e352a77a10bb3dfb7b7923618d6bfa6,
      join192 0x450f80463d32a6b6fead06d4ec3e74b16e3fb225039d90a
        0x603924c72e33881a7f71a7f76e8c0c21437e0b7674e2bd1b),
    (join192 0x10626bf330b27b6f0943179fac73f07702aa736c4df83e84
        0x7f225007964e4eec93079085453beddb98ef408a6db093bc,
      join192 0x7295e2484cff58b09f0825e194f3dc4c6e58d551d30bed9
        0x533911d28e7e5bcadee40e53ab9bd0888b41d893161b8d7b),
    (join192 0x1632c3154cbf354148d0bb028bf28bd467db723af6648807
        0x393214f85a3aadc59f22db3c5740bfee5f40cdb017a33ad2,
      join192 0xbf0b404984009fb196b61c16a851ed8c63efb7ac316f727
        0x2711d525e0099f083f7a53a9ec14999c387db96843294828))
  ((join192 0x15554675627e54d7d08a83c91c5e40b4d04aa5ac688ae330
        0x9b5869fab28ccff63441dc489ca075fddc2a5bd21134a701,
      join192 0xa86c7456daec0d85eae1c54a10067e7cdfc448fae7ffc9c
        0xe1ca7e677f4234babc4a4ed72fe1d5401f2bcf766aee54f7),
    (join192 0x4ebc74d30bc445bc23f1925beca4466e44cd6a5df44512d
        0xeb71cf48233452c9bff329453c0c5af2e0c5dffc10c459d6,
      join192 0x3117285bb27adaeb2c98d061d97774e146d6cecff1d600a
        0x47890678e1b18e0c83b10562029f7f19455d1390f16ae77a),
    (join192 0x76170bb0e43b7d68e712655d17d1244c705a913da7d6af6
        0x5859414b0a1cfebd3f11c60069ce06ff492c7712ecc7bbd4,
      join192 0xf893d6ee3fc6c558f9b146dd75f7ea39cf8ba0a10090916
        0xfd13dcf70d70452d9e17bcc52d939d619158dfa4da96ffa0))
  ((join192 0xcd0cef15002d5416fad8e2f78b20d6e5716a839ba87b3bf
        0x99241c3ee728098a4d7c33d3e2ed412925d2fa0b38ca1232,
      join192 0x16d7c66661da0025f6d2026d3bab60e61e2bc6952407db50
        0x60e398d32f54d7e5be97482c62d1ac78befa2e4ea5eb53cf),
    (join192 0x115595833538c93b8ea5f7de386809bc6f8915f8b40988dd
        0xae6a4eae25d711c9e27f93b896c9f69138fb215d8b5cc564,
      join192 0x117024359986b3b20e4601638c2f1043ea07abc9d12250a1
        0xb2ec840afdb2a6c2803d99a8c1373936398bbc384db6beb4),
    (join192 0xb21b79e76218ebb77eef8d65c163b5d40b1ce38fe1a68dd
        0xebb8adcee89732216962e97d3cfe69329a7ce7f28ef37d04,
      join192 0x12dfa697f7bea2b253658e88ad820ed1256a6dc5eab8e27a
        0x8cb8e728b40cd6ac34913b2d74d1fc280eb5e6a6c59c33a5))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     0, 231, 244,  86, 138, 130, 180, 183, 220,  31,  20, 198, 170, 160,  85, 237,
   245,  21,   2,  49, 156, 114,  60,  77, 194, 104, 140, 127, 229, 148,  76,  33,
    63,  81,   3,  40,   8,  35, 150,  81,  87,  52, 182,  97,  44,  78, 123, 183,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    18, 107, 133,  94, 158, 105, 177, 246, 145, 248,  22, 228, 138, 198, 151, 118,
   100, 210,  77, 153, 248, 114,  72, 104, 161, 132,  24, 100, 105, 221, 253,  70,
    23,  54, 126, 148,  82, 125,  75, 116, 252, 134,  65,  52, 131, 175, 179,  91,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    12, 174, 173,  15, 215, 182,  23, 108,   1,  67, 104,  51, 199, 157,  48,  92,
   120, 190,  48, 125, 165, 246, 175, 108,  19,  60,  71,  49,  29, 239, 111, 241,
   224, 186, 191,  87, 160, 251,  85,  57, 252, 231, 238,  18,  64, 123,  10,  66,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    20, 152, 170, 220, 247, 174,  43,  52,  82,  67, 226, 129, 174,   7, 109, 246,
   222, 132,  69,  93, 118, 106, 182, 252, 218, 173, 113, 250, 182,  10, 187,  46,
   139, 152,  10,  68,   0,  67, 205,  48,  93, 176, 157,  40,  60, 137,  94,  61]

#guard matchesControl
  (join192 0x8d4a0997b9d52fecf99427abb721f0fa779479963315fe2
      0x1c6445250de7183e3f63bfdf86570da8929489e421d4ee95,
    join192 0x16cb4ccad91ec95aab070f22043916cd6a59c4ca94097f7f
      0x510043d48515526dc8eaaea27e586f09151ae613688d5a89)
  ((join192 0x19a63013857f74e0a232d80ef57e644f33be1b299d508ea2
        0x4cc50e7547c9d3f5fb2196724e9015f8da501f0fea34e30b,
      join192 0xdd87f16ec9acf8c8364108527e5daa584010799a07b7f08
        0x4eb49bfcfdd8bc1b6f25b23785743f6bc5bc75a4f3562214),
    (join192 0x13b87a0f4d1f8783a237530d7e6157e6fa56f667f780e16a
        0x5ee8d5a76ca34b7d6acf9e7491e0e03dd5c8467ff02675f6,
      join192 0xcb86ba492202717d84039efa452a5cbb14a0851cd245a35
        0xf72d8db54dc101a2b5864c846f66c6cc294c3b41bd52f1bf),
    (join192 0x721a2fa458a4b45fcb3d7847f374ed4704b676771a825b1
        0x15f0b90b38fc133bccf11278183599a859f235c6cb74262b,
      join192 0xb7b22848371c02fa63b942108f48ba9818e297f0102cc
        0xccb8ade943f6a34239bbc0be174a755e4374b6b6f2e24de8))
  ((join192 0x167695db51fc3de748f5e3af02b66d232269dc0962411404
        0x38f356e40ad96f773554aaefe324f3753b9d73382b0712c3,
      join192 0xfff52d0badf748084c3cb41a384dec3ac1f09a2a7058183
        0xc7852e54fabf263cde13b1c5f385570182a85b804f19239e),
    (join192 0x1001cd025e8eae7e0d18f988dd80147e33a3f7a62a228ef9
        0x83916e4740a9863eb0eac6e9e593d756a5bbf031491519af,
      join192 0x454ed17716e637aa2941046b48a3586c410a599ead51ef0
        0x7becc8c637e550a7b89dc82873651b946643b87bd7a94a34),
    (join192 0x17b442f8534b1def3fec0ffd89f3b29c32b807a1b60d7875
        0xb8d57ce4158d113dcbefea07aad062e3fb8307a290dc2cb0,
      join192 0x2c4dbd7499846bc16b8ab70d3c8a29d41d8c75f52618aa2
        0x09d20f3f4b4adf5372cee2b88067fc09decfefc184d17d1e))
  ((join192 0x131336e59c6f95136cc7c4d904c5bf9e0f7f844bb1ecbccd
        0xe2e0a4e4525724acbf254c1cfc076a4828ebb8588b1d6343,
      join192 0x1dac5f8832ce64ae5d2756eb9cefeddca282e488a53f849
        0xe55203f8d65e841594e9a3c60f26a155abb102d7fb92d93d),
    (join192 0x1477b33963519efd615f5bd6627fb858b2e3ae40199629f3
        0x9c823a0e17e49072d56d01f1d79b89d5ee780cc59ca90378,
      join192 0x811152a568c75f6fcd1d86e6051a58ce41ece71273be418
        0x59d7b1d2b8c3d08e5e7d3888a5fc71a99f07ab5eba21e08b),
    (join192 0x2bb212ce2a86e47da07b04ba06898a73cf1f729c3883729
        0x9ecae3b0f861aa739cc83d67f619f0249b3c77654f61c404,
      join192 0x10641797cb7ab2f02e17a722a5e1a23ff56c90a567cd5280
        0xf595819377d56819a00d8b16a0ea1e8533d479e0ec323ede))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    12,  90, 231,  35, 190,   0, 230, 195, 240, 239, 225, 132, 253, 192, 112,  43,
   100,  88, 143, 231, 125, 218,  21,  42, 177,  48, 153, 163, 186, 205,  56, 118,
   118, 127, 167, 187, 173, 109, 111, 217,  11,  54,  66, 233,   2, 178,   8, 249,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    18, 200, 192,  92,  29,  95, 199, 191, 168,  71, 244, 215, 216,  30,  41,  78,
   102, 185, 167, 139, 201, 149,  57, 144, 195,  88, 148,  94,  31,   4,  46, 237,
   175, 206,  96, 139, 103, 253, 211, 171,  12, 178, 230, 226,  99, 185, 177, 173,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     4, 231, 125, 219,  62, 222,  65, 181, 236,  67, 150, 183,  66,  29, 217,  22,
   239, 198, 138,  53, 138,  13, 116,  37, 189, 221,  37,  53,  71, 242, 251,  72,
    48,  82,  35,  88,  73,  24,  39,  38,  93, 252,  91, 204,  25,  40, 165, 105,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    17, 198,  36, 197, 109, 190,  21,  77, 117, 157,   2,  30, 236,  96, 250, 179,
   216, 184,  82,  57,  90, 137, 222,  73, 126,  72,  80,  67, 102, 254, 237, 212,
   102,  45,   2,  58, 244,  71, 214, 105,  38, 162, 128, 118, 129,  61, 214,  70]

#guard matchesControl
  (join192 0x138879a9559e24cecee8697b8b4ad32cced053138ab913b9
      0x9872772dc753a2967ed50aabc907937aefb2439ba06cc50c,
    join192 0xa1ae7999ea9bab1dcc9ef8887a6cb6e8f1e22566015428d
      0x220b7eec90ffa70ad1f624018a9ad11e78d588bd3617f9f2)
  ((join192 0x9e48b8ba4256f08cfde872c1e9447551bc9d04dbc86ab6b
        0x97276548eca4eb6cd4b8a331a8719bdb0064f02db611cbdd,
      join192 0x18ce03d8a5485e3f2e7e3fb4b70f7f1fce84163e2d8b6af9
        0x6e7ece10e7f7e5ffea4cc19b91b5a6fccd0cee6d07898ca2),
    (join192 0x12e9b8c9574274c61d8f594c19da0b2684e8f9cb49b7fa96
        0x14b34875e0862cb23b633a1a82f17575fa130941f3245092,
      join192 0xd9d670f5d36c8533982e2d8db3249dd09b863b6fb991b8a
        0x46ea8ae92ab41147aec8c424d96a29bf863ea86f31b9361a),
    (join192 0x5923a5efd69d1d22258c120bbcbc3d05371664f5268022e
        0xd5a7428033b6704138a017d7c037c49bbf1adb5d84184511,
      join192 0x189ebcefebbcfec7bc767f1a4591c3532b8aa33c6361ab7
        0x6ece6e87a504b26e4f21b755ac4d5a3952db01efacce24a7))
  ((join192 0xc0e2b29e638ea26359d584a859fd9762ab71f798153af9c
        0x44924702235054115129e4cd550ade1d76b254316edacc9e,
      join192 0x10c6503f271742f892e0a2084508d194d9e43d4ed2180aa5
        0x959cbbf3d546b28525b6b9014e36dda3edc0292655d716e7),
    (join192 0x17c06e8fb5bb6ae4b39aec06f0261516e0b087875892117f
        0x56dec516d311000732a337af959367235886d75a93d95aa4,
      join192 0xaf552909ad2c7e8cde4e06b5f2a4402d3942d0f967bcf03
        0x6dc471c55c24544e864c97e23a05f336d40fa685e343fe4b),
    (join192 0x420e2ee2810fb7c0a633b513c69a0415353d640381eff87
        0xfa3e3f3959e28183281b5d0d5c8041a194e15e6c7e63e875,
      join192 0x9a42066a9df66f9f6aca2a0523b2141317d3d1edc3716bc
        0x6b1647846469b7feedb33f8e5f5c55102c2da26402ba6af1))
  ((join192 0x85b084ff89a7a519702aad1ead812eebc6e8c0b681544f2
        0xe065fc7afbb484faf03fd9165c58fd5d3fda6c070cd44b14,
      join192 0x55f6fd796af83f1e3fbe1286a4091613399b2dc03d5493d
        0xb037af6061c02b6ea73c0ce9da9205bb8bb7ebc94561245c),
    (join192 0x5c6d5af5791a74f8b77234be09f6673a29c764254a93c40
        0x8344d6f039691f079e5750292256b10862c24bda83ca37dc,
      join192 0x93ca47887c9b834a09886ca6b2427280812adef5d22ea71
        0xf51991d594a67ffa7cc0b3d4060f9f347eaefd7a2f2e9cdc),
    (join192 0x13b23f572fef307f3a5346ec1ada94f6222777464f224a86
        0xa510598f303d6bae5213bcafe7ac3d6ff5bb8109b4a56ad2,
      join192 0x913287ed4c84c90839c8a2d93cd685f279ed75263866cf8
        0x1d0a2fd6f81c1633dd18ba340dfbd6ebecd1fa7b1d100bf2))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    16, 142, 213, 159, 217, 250, 227, 129, 171, 253,  29, 107, 206,  47, 210, 250,
    34,   9, 144, 240, 248,  55, 250,  48, 224, 242, 121,  20, 237, 110,  20,  84,
   219,  13,  30, 233,  87, 178,  25, 246,  29, 166, 255, 139, 224, 214,  68,  31,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     2, 150,  35, 142, 168,  44, 109,  74, 219,  60, 131, 142, 227, 203,  35,  70,
     4, 156, 144, 185, 109,  96,  45, 123, 177, 180, 105, 185,   5, 201,  34, 139,
   226,  92,  98, 123, 255, 238, 135,  45, 239, 119,  61,  91,  42,  46, 181, 125,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     3,  63, 144, 246,   5, 122, 173, 172, 174, 121,  99, 176, 160, 179, 121, 221,
    70, 117,  12,  28, 148, 166,  53, 124, 153, 182,  95,  99, 183, 158,  50,  31,
   245,  15, 227,   5,  51,  48, 145,  28,  86, 182, 206, 234,   8, 254, 230,  86,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    21,  54,   6, 196,  23, 229, 159, 179,  49, 183, 174, 107, 206,  79, 191, 124,
    81, 144, 195,  60, 233,  64,  43,  94, 190,  43, 112, 228,  79, 202,  97,  79,
    63,  19, 130, 163,  98,  94, 213,  73,  56,  67, 208, 176, 166,  82, 252,  63]

#guard matchesControl
  (join192 0x16ce9bde53570b69b50aa33a30e4023a26e3b393e0fcd716
      0x07b97ec3c7e3f0c91d1544ee9ca873cfaf0a63ac04692d6a,
    join192 0x13004bc47b23e05e1e4d876339f2834dec0e392157d4478f
      0x8a606480b760b9d58cc55e6cca489194ac02c01b160a11b1)
  ((join192 0x1777bb3f168918fd028eea5d44f460311f34ba7141359e47
        0x91611ff0ba954b36fea1ecd0bf7b6e632e1a3fe24c49e511,
      join192 0x14121f119233713a8877992f2184e7ebeeb8579a73f97de6
        0x7a02d58e368f9e23e6f617bd443a1673732d26f00db6c8fc),
    (join192 0x165c1688246d58ec661a918929a96b5e0521105183173beb
        0x30bef77bc2932688ef09f49a4b3f7bfcff8c8b9edefdd277,
      join192 0x545e363a815477711b005c6fdff4ffc4b42b4e84a12bbdc
        0x89929f27e2e84fc516b9abc8b0c06268ff8fa795e10e26de),
    (join192 0x136f33cfaee40f5fa746f2c5508690e902159d31a477ae62
        0x124592cc331c138388f4663967750ad229cee2bbd01ad2d9,
      join192 0x7e40c7318087491be328c6e4226c8a5635f84e84e7efbf3
        0x6916c60b1b71cc27bb8209936fd8f1427dd8acfa484ca82b))
  ((join192 0x340e0287e1232a84e495822934d3a5b91d06ff140d00fad
        0x42b0119840879b62eefbd5a5c657c39b231166f7c3e1e556,
      join192 0x7d779f40339273331bbc136eef26d7a9f3d6380dee26dfe
        0x1efe4abd13096e70d94b072be76d925fba9cc5c577631ec0),
    (join192 0x9dd84769788b9a0526fb18eb2a76a87f47b3407b50b9e6f
        0xc580efab85d56c39ed98508ab3e9b3a309cb93f4a9479b29,
      join192 0xee3ae1e32b2732caac74b80e068dc8021c9224932ddc364
        0xcc82c0c54f902f1e657542594c1f5872d8a0f5879cc756e7),
    (join192 0xca2649d98f3aeecc22c49daa5767a4d56614ee42273d203
        0x0af9d7842d6f2e3bc0cde546da7b3fc246167c3e0665ee5f,
      join192 0x1187210cb9c1241340028f7c7e9a31e99c0931d671fcbe7e
        0x1cd6446687427668d0699a27a9761eaf01acd5549ebd7a5e))
  ((1, 0),
    (1, 0),
    (0, 0))
  (List.replicate 256 0)

#guard matchesControl
  (join192 0x18c16fe362b7dbdfa102e42bdfd3e2f4e6191d479437a59d
      0xb4eb716986bf08ee1f42634db66bde97d6c16bbfd342b3b8,
    join192 0xe37812ce1b146d998d5f92bdd5ada2a31bfd63dfe18311a
      0xa91637b5f279dd045763166aa1615e46a50d8d8f475f184e)
  ((join192 0x7845042ed74c5efc8b098744b21ea703e015b7ed852a07a
        0xbe5a10eca8990fc7717cb200e98dd45cc6a59bd4b9e3527e,
      join192 0x8855a09094cd9b584f6085f73f855d66e4d21f92785bd11
        0x14eb6ede16d078194b3a1cce9f17ae8ffc5d4e471e88a341),
    (join192 0xb58f38981c56b0ed934d9c529a083e3b3247fc2b17273f1
        0xe9474a44b16a06ff7c96f8fbeb4611f2d99a9e654dff5aab,
      join192 0x4b9f5e2fcb4006a7c867dd70a85f3887cb7b1e4e8d3dca4
        0xc284addb23f3ca3bd83a3ba1d13089579e5abfd101a2ca9d),
    (join192 0x178dbc4ebeb55bc5e8aed0eeaec4d504ddbc55854e14c04c
        0xfd038f477d175f907431f86c35d67b02ca5197b07936b79e,
      join192 0xce62a9eb58deac1b036ab803617c4ffdff1bcfdb215c0d7
        0xceb571d64b36d0faebe708dd8a5aeb6a58cf87262f30bc56))
  ((join192 0xfe335723b5c56196913061de0b819eea6d23643218bbedf
        0xbd687c46a1e53be87486f79b17b7e1bafa9a999a0d289e4f,
      join192 0xb8161164862aa05a7a757e66d9f3e42b256f1edc43d1f3b
        0xa730c726ea1eff67ba287239ebadd8f788ec2e681d53ddad),
    (join192 0x77ea192fae1291349d58157c9a513d1774b7919f89e400f
        0x179df832a8e0f46be3f8f5867bc4f78d46ddf881e7c23030,
      join192 0x6846e41e091a3d05ec944b4ffff98fbfe7edce374f0c570
        0xd73da736862d71166b0df12786403498e1432412e4d69527),
    (join192 0x73813ea80f9a190a4460869d3d8b78863aeb8dc9a3da568
        0x13e0846e4160e722287d167d77884f851e74ab7c10fa13e3,
      join192 0xb6374315e80d9c219bd7414cfa4516fc8eee8d024709d6d
        0xa7aeed4b060147f401bf45e91a4ba78bb3c308a784808980))
  ((join192 0xfcbeee2e311cf3f5b51d05d17a3921fa5e4b235b2ab6d82
        0x0d88d0362fafe93f8508a997fd3308861cc3929fd60265d8,
      join192 0xed0c400919c2857009c410d1e730569b30c363b8d60fd0c
        0x99411addfbc118e0de80d5d5f2231b835b1969748b139e03),
    (join192 0xa846e174caf0321b666ff476f99fb5328baaddd6c5a2a27
        0xe02dd850c3579877f273bbb8ea11183e366e0db5f10f2d89,
      join192 0xc35a6f3d3dac326b85f749f18ef107ac21e70cf8a09fe2b
        0x4b2dc17bc1f17d91a9c0841267ef6bdfcd68680befdd80fa),
    (join192 0x76dbf3151011f9fd151be8f235462658c0c64df4524c0cf
        0x4fde41b34c0f272a20aa9247002cd9fa54d8125f51270fb2,
      join192 0x6afd0b21ed9af7b28ec5c3363d0df2ebd9f53e4afed6e6b
        0x149fd241b51e3cb2b6f9e9942e4e0d80a16a00b81cc6845b))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     3, 138, 243,   0, 239,  52, 199, 117, 154, 108, 170, 164, 230, 147,  99, 202,
   254, 237,  33, 138,  31,  32, 126, 147, 178, 199,  13, 145, 161,  38,  61,  55,
    93, 103,  48, 189, 107, 101,   9, 220, 172,  59, 165, 181, 103, 232,  91, 243,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    13, 167,  91, 230,  15, 182, 170,  14, 158,  49,  67, 228,  12,  66, 121, 110,
   223,  21, 104,  92, 175, 224,  39, 154, 253,  42, 103, 195, 223, 241, 200,  35,
    65, 241, 126, 255, 212,   2, 228, 241, 175,  36,  14, 169,  15,  75, 101, 155,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    25, 177,  72, 203, 223,  22,  60, 240, 137,  79,  41, 102,  13,  46, 123, 251,
    43, 104, 227, 125,  84, 204, 131, 253,  78, 110,  98, 192,  32, 234, 164, 135,
     9,  48,  46, 248, 231,  70, 115, 108,  14,  25,  52,  44, 193, 206,  61, 244,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     4, 146, 244, 254, 215,  65, 176, 115, 229, 168,  37, 128, 247, 198,  99, 249,
   183, 158,   3, 107, 112, 171,  62,  81,  22,  35,  89, 206, 196, 231, 124, 120,
     8, 111, 232, 121, 182,  92, 167, 164, 125,  52,  55,  76, 131,  21, 172,  94]

#guard matchesControl
  (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa,
    join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
      0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa)
  ((join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffffe3713,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9fefffffffe1773),
    (join192 0x1b5f528b04c0bc4e2dbb1ec67caadc659c4127a79f0f26c
        0x555d48c4e5aff0f0fe4b85d4e78bea1247186e0a08fc845d,
      join192 0x16175abad7821bbd4ee2ab1429d2dda01adc5347f2411e60
        0xadb386192d7dbf0c32f1e0394ac1717be84925513192911d),
    (join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabfffeb153ffffb9feffffffff97eb,
      0x960))
  ((join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a790520c0a39d3a5f79701e2ed080a5c06aa8e39,
      join192 0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063f
        0xcd104635a790520c0a392b6b42ee15c70906a944b2aa8e39),
    (join192 0xb0200866c6a874d6a5c63e4562291c66efc2a3278522d54
        0x5c5b1e54897017ba55053a9e4a75c5753aa173dca845f883,
      join192 0x2586c1102d4a1ea4c518518a4a6e715e7f42c99947a12e9
        0x5c0da72aa7257cf44d0391790bd4d2599c75a23a010801a5),
    (0x5e46f6333ec7d0cb7528000000,
      join192 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf
        0x6730d2a0f6b0f6241eabd4d75cec16d4d1a7725d47ffaaab))
  ((join192 0x137aed72a22c1da06821c41f2744f7371b5215255eb107a3
        0x9abb0fca555da31b360611e59a4808a9c6f569805ff2dea5,
      join192 0x2a3110eab49700e70354236482ec84a33ba4c5981f08d8c
        0x46f99ee5640d457ec7d2b272fbd4d026582845b914d0f615),
    (join192 0x15bc993cdf1f58c9a4e1b12e6816d287c081631f12502c78
        0xd972310a3e4674a34dc122f9d5bfb6a1a37e3b45ccdf06c4,
      join192 0x4701f7f5333ada595f93f400b31f8c598a4b2125605a537
        0x8d1ae1ae0b449e4eb1fa2851fcac40fa811c423ec14da3bb),
    (join192 0x123f64114c6edfe084b2763f31ecbeeecd6dc6ef84a29ede
        0xfa1e845eeff33c0a05be10585b5624bda32dbc1a802a196c,
      join192 0x75a22128d48beb7bed110d91cd065bfa591c358c782ff61
        0x2fad342a084d7246031679f1e8aaa3f5cde32869faf70c41))
  [  0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
     9, 191,  27, 133, 125, 140,  21, 243,  23, 246,  73, 172, 207, 167,   2,  62,
   242,  28, 252,   3,   5, 153,  54, 184,  59,  72, 125, 180, 118, 255, 157,  47,
   230,  76,  97,  71,  20,  10,  95,  10,  67, 107, 135,  95,  81, 255, 223,   7,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    11, 177,  14,   9, 189, 242,  54, 203,  41,  81, 189, 123, 204,   4,  78,  27,
   154, 107, 181, 253,  75,  32,  25, 220, 194,  15, 253, 232,  81, 213,  45,  79,
    13,  26,  50,  56,  42, 249, 215, 218,  44,  91, 162, 126,  15,  28, 105, 230,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    13, 212,  22, 169,  39, 171,  28,  21,  73,  10, 183,  83, 201, 115, 253,  55,
   115, 135, 177,  46, 252, 190, 107, 237,  43, 247, 104, 185, 220, 149, 160, 202,
     4, 209, 168, 240, 243,  13, 188,   7, 138,  35,  80, 161, 248,  35, 207, 211,
     0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
    23,  21, 101, 206,  79, 205,   4, 123,  53, 234, 107, 206, 228, 239, 111, 219,
   254, 200, 204, 115, 183, 172, 219,  58,  30, 201, 122, 119, 110,  19, 172, 223,
   239, 252,  33, 237, 102,  72, 227, 240, 238, 197,  61, 219, 108,  32, 251,  97]


-- Retain the complete zero-scale isogeny triple before test normalization.

#guard rawZeroScale ((1, 1),
    (1, 1),
    (0, 0))

#guard rawZeroScale ((2, 3),
    (5, 7),
    (0, 0))

#guard rawZeroScale ((0, 0),
    (0, 0),
    (0, 0))

/-- Map a canonical field pair to G2 and clear the effective cofactor once. -/
def mapFp2ToG2CanonicalRef (input : Fp2 (PrimeFieldRef STFSpec.Field.Bls12381.q)) :
    Proj (Fp2 (PrimeFieldRef STFSpec.Field.Bls12381.q)) :=
  mapFp2ToG2Ref input

end STFSpec.Curve.Internal.BlsG2MapReference
