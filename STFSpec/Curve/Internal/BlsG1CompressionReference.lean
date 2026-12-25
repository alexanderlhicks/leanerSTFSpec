/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes
import STFSpec.Curve.CompressError
import STFSpec.Curve.Internal.BlsMapConstants
import STFSpec.Curve.Point
import STFSpec.Field.Moduli
import STFSpec.Field.ReferencePower

/-!
# Private BLS12-381 compressed G1 reference

Decode an exact 48-byte word and validate a finite subgroup key over the
natural-reference field.

Library `EthCurve`.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` (R9).
-/

namespace STFSpec.Curve.Internal.BlsG1CompressionReference

open STFSpec.Base STFSpec.Field

/-- The BLS12-381 base-field modulus, with its decided lower bound and no square-root
exponent hint. -/
private local instance : FieldModulus Bls12381.q := ⟨by decide, none⟩
/-- Canonical natural-reference residues modulo the BLS12-381 base-field prime. -/
private abbrev Fq := PrimeFieldRef Bls12381.q
/-- Numerals in `Fq` reduce through `PrimeFieldRef.ofNat`. -/
private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩

/-- Decode flags and recover the ordinate selected by its upper-half bit.
py-ecc 8.0.0 `bls/point_compression.py:43–55,80–117`. -/
private def decompress (bytes : FixedBytes 48) : Except CompressError (Proj Fq) := do
  let word := bytes.toNat
  unless word.testBit 383 do throw .noCFlag
  let x := word % 2 ^ 381
  let atInfinity := x == 0
  unless word.testBit 382 == atInfinity do throw .badInfinity
  let aFlag := word.testBit 381
  if atInfinity then
    if aFlag then throw .badInfinity else pure Proj.infinity
  else
    if x ≥ Bls12381.q then throw .xNotCanonical else
      let x : Fq := PrimeFieldRef.ofNat x
      let rhs := x ^ (3 : Nat) + 4
      let y := rhs ^ ((Bls12381.q + 1) / 4)
      if y ^ (2 : Nat) ≠ rhs then throw .notOnCurve else
        let y := if (2 * y.toNat) / Bls12381.q == aFlag.toNat then y else -y
        pure ⟨x, y, 1⟩

/-- The BLS12-381 G1 curve `y² = x³ + 4` over `Fq`. -/
private def curve : Weierstrass Fq := ⟨0, 4⟩

/-- Admit a successfully decoded finite subgroup point.
py-ecc 8.0.0 `bls/ciphersuites.py:113–125` and `bls/g2_primitives.py:34–35,54–56`. -/
private def keyValidate (bytes : FixedBytes 48) : Bool :=
  match decompress bytes with
  | .error _ => false
  | .ok point => !point.isInfinity && point.inSubgroup curve Bls12381.r

/-- `keyValidate` accepts exactly a successfully decoded point that is finite and in the
order-`r` subgroup. -/
private theorem keyValidate_iff (bytes : FixedBytes 48) :
    keyValidate bytes = true ↔ ∃ point, decompress bytes = .ok point ∧
      point.isInfinity = false ∧ point.inSubgroup curve Bls12381.r = true := by
  cases h : decompress bytes with
  | error =>
    rw [keyValidate, h]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨point, decoded, _, _⟩
      cases decoded
  | ok selected =>
    rw [keyValidate, h]
    constructor
    · intro valid
      have fields := Bool.and_eq_true_iff.mp valid
      exact ⟨selected, rfl, (Bool.not_eq_true' _).mp fields.1, fields.2⟩
    · rintro ⟨point, decoded, finite, inSubgroup⟩
      cases decoded
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.not_eq_true' _).mpr finite, inSubgroup⟩

/-! ### Owner-private controls -/

open BlsMapConstants (join192)

/-- Control helper: the 48-byte word `firstByte * 256 ^ 47 + tail`. `firstByte` supplies the
three flag bits, and a payload below `2 ^ 381` fills the low 381 bits. -/
private def controlWire (firstByte tail : Nat) : FixedBytes 48 :=
  FixedBytes.ofNat (firstByte * 256 ^ (47 : Nat) + tail)

/-- Control helper: decoding fails with `expected` and the key is rejected. -/
private def matchesError (bytes : FixedBytes 48) (expected : CompressError) : Bool :=
  let same := match decompress bytes, expected with
    | .error .noCFlag, .noCFlag | .error .badInfinity, .badInfinity
    | .error .xNotCanonical, .xNotCanonical | .error .notOnCurve, .notOnCurve => true
    | _, _ => false
  same && !keyValidate bytes

/-- Control helper: decoding returns the projective triple `expected` and key validation
returns `validKey`. -/
private def matchesPoint (bytes : FixedBytes 48) (expected : Nat × Nat × Nat)
    (validKey : Bool) : Bool :=
  match decompress bytes with
  | .error _ => false
  | .ok point =>
    (point.x.toNat, point.y.toNat, point.z.toNat) == expected && keyValidate bytes == validKey

-- All flag triples at zero and nonzero payloads.
#guard ([0x00, 0x20, 0x40, 0x60] : List Nat).all fun byte ↦
  matchesError (controlWire byte 0) .noCFlag && matchesError (controlWire byte 1) .noCFlag
#guard ([0x80, 0xa0, 0xe0] : List Nat).all fun byte ↦
  matchesError (controlWire byte 0) .badInfinity
#guard ([0xc0, 0xe0] : List Nat).all fun byte ↦
  matchesError (controlWire byte 1) .badInfinity
#guard ([0x80, 0xa0] : List Nat).all fun byte ↦
  matchesError (controlWire byte 1) .notOnCurve
#guard matchesPoint (controlWire 0xc0 0) (1, 1, 0) false

-- The two sign cases at x = 4 decode to finite points outside the key subgroup.
#guard matchesPoint (controlWire 0x80 4)
  (4, join192 0xa989badd40d6212b33cffc3f3763e9bc760f988c9926b26
      0xda9dd85e928483446346b8ed00e1de5d5ea93e354abe706c, 1) false
#guard matchesPoint (controlWire 0xa0 4)
  (4, join192 0xf68763c6572848797dea7f24fd56e3b9d1651fc29f2a798
      0x8c92fa42642c72dfbb654711b07221a25b55c1cab5413a3f, 1) false

-- At q - 1 decoding reaches the square check. At q and above it stops earlier.
#guard matchesError (controlWire 0x80 (Bls12381.q - 1)) .notOnCurve
#guard matchesError (controlWire 0x80 Bls12381.q) .xNotCanonical
#guard matchesError (controlWire 0x80 (Bls12381.q + 1)) .xNotCanonical
#guard matchesError (controlWire 0x80 (2 ^ 381 - 1)) .xNotCanonical
#guard matchesError (controlWire 0xc0 Bls12381.q) .badInfinity

-- The generator and its double yield valid keys with either ordinate bit.
#guard
  let x := join192 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905
    0xa14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
  matchesPoint (controlWire 0x80 x)
    (x, join192 0x8b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af6
      0x00db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1, 1) true &&
  matchesPoint (controlWire 0xa0 x)
    (x, join192 0x114d1d6855d545a8aa7d76c8cf2e21f267816aef1db507c9
      0x6655b9d5caac42364e6f38ba0ecb751bad54dcd6b939c2ca, 1) true
#guard
  let x := join192 0x572cbea904d67468808c8eb50a9450c9721db3091280125
    0x43902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e
  matchesPoint (controlWire 0x80 x)
    (x, join192 0x396745d8db972f7281e0142cbae1e9f41bd0cb96d142e5d
      0x6ff5199ed9511eb9d2552629e43d42e3ff7877e6868b0d83, 1) true &&
  matchesPoint (controlWire 0xa0 x)
    (x, join192 0x166a9d8cabc673a322fda673779d8e3822ba3ecb8670e461
      0xf73bb9021d5fd76a4c56d9d4cd16bd1bba86881979749d28, 1) true

end STFSpec.Curve.Internal.BlsG1CompressionReference
