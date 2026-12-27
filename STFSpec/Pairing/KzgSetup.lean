/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes
import STFSpec.Base.IntegerBytes
import STFSpec.Curve.Point
import STFSpec.Field.Moduli
import STFSpec.Field.Quadratic
import STFSpec.Field.Reference

namespace STFSpec.Pairing.Kzg

/-- The canonical compressed 96-byte G2 setup point. Pinned EELS
`src/ethereum/crypto/kzg.py:62`. -/
def setupG2Monomial1Bytes : ByteArray :=
  ⟨#[
    0xb5, 0xbf, 0xd7, 0xdd, 0x8c, 0xde, 0xb1, 0x28, 0x84, 0x3b, 0xc2, 0x87,
    0x23, 0x0a, 0xf3, 0x89, 0x26, 0x18, 0x70, 0x75, 0xcb, 0xfb, 0xef, 0xa8,
    0x10, 0x09, 0xa2, 0xce, 0x61, 0x5a, 0xc5, 0x3d, 0x29, 0x14, 0xe5, 0x87,
    0x0c, 0xb4, 0x52, 0xd2, 0xaf, 0xaa, 0xab, 0x24, 0xf3, 0x49, 0x9f, 0x72,
    0x18, 0x5c, 0xbf, 0xee, 0x53, 0x49, 0x27, 0x14, 0x73, 0x44, 0x29, 0xb7,
    0xb3, 0x86, 0x08, 0xe2, 0x39, 0x26, 0xc9, 0x11, 0xcc, 0xec, 0xea, 0xc9,
    0xa3, 0x68, 0x51, 0x47, 0x7b, 0xa4, 0xc6, 0x0b, 0x08, 0x70, 0x41, 0xde,
    0x62, 0x10, 0x00, 0xed, 0xc9, 0x8e, 0xda, 0xda, 0x20, 0xc1, 0xde, 0xf2]⟩

open STFSpec.Base STFSpec.Curve STFSpec.Field

/-- The BLS12-381 base field modulus, with no square-root exponent. -/
private local instance : FieldModulus Bls12381.q := ⟨by decide, none⟩
/-- The reference BLS12-381 base field. -/
private abbrev Fq := PrimeFieldRef Bls12381.q
/-- The quadratic extension uses `i ^ 2 = -1`. -/
private local instance : QuadNonResidue Fq := ⟨-PrimeFieldRef.one⟩
/-- The reference quadratic extension field of the G2 coordinates. -/
private abbrev Fq2 := Fp2 Fq

/-- A numeral is the real element with that residue and zero imaginary coefficient. -/
private noncomputable local instance (n : Nat) : OfNat Fq2 n :=
  ⟨⟨PrimeFieldRef.ofNat n, PrimeFieldRef.zero⟩⟩
/-- Addition in the quadratic extension. -/
private noncomputable local instance : Add Fq2 := ⟨Fp2.add⟩
/-- Subtraction in the quadratic extension. -/
private noncomputable local instance : Sub Fq2 := ⟨Fp2.sub⟩
/-- Multiplication in the quadratic extension. -/
private noncomputable local instance : Mul Fq2 := ⟨Fp2.mul⟩

/-- Two extension elements are equal exactly when both coefficients are equal. -/
private theorem coefficients_eq (a b : Fq2) : a = b ↔ a.c0 = b.c0 ∧ a.c1 = b.c1 := by
  cases a
  cases b
  simp

/-- Decide equality coefficient by coefficient. -/
private noncomputable local instance : DecidableEq Fq2 := fun a b ↦
  decidable_of_iff (a.c0 = b.c0 ∧ a.c1 = b.c1) (coefficients_eq a b).symm

/-- The BLS12-381 G2 twist `y ^ 2 = x ^ 3 + 4 * (1 + i)`. -/
private noncomputable def g2Curve : Weierstrass Fq2 :=
  ⟨0, ⟨PrimeFieldRef.ofNat 4, PrimeFieldRef.ofNat 4⟩⟩

/-- The base field element of a canonical value below `Bls12381.q`. -/
private def canonicalCoefficient (value : Nat) (fits : value < Bls12381.q) : Fq :=
  (PrimeFieldRef.ofNat? value).get (by simp [PrimeFieldRef.ofNat?, fits])

/-- The pinned setup point in reference coordinates, with each real coefficient first.
EELS `src/ethereum/crypto/kzg.py:62,164` at the pin. -/
private def tauReference : Proj Fq2 where
  x :=
    ⟨canonicalCoefficient
       0x185cbfee53492714734429b7b38608e23926c911cceceac9a36851477ba4c60b087041de621000edc98edada20c1def2
       (by decide),
     canonicalCoefficient
       0x15bfd7dd8cdeb128843bc287230af38926187075cbfbefa81009a2ce615ac53d2914e5870cb452d2afaaab24f3499f72
       (by decide)⟩
  y :=
    ⟨canonicalCoefficient
       0x14353bdb96b626dd7d5ee8599d1fca2131569490e28de18e82451a496a9c9794ce26d105941f383ee689bfbbb832a99
       (by decide),
     canonicalCoefficient
       0x1666c54b0a32529503432fcae0181b4bef79de09fc63671fda5ed1ba9bfa07899495346f3d7ac9cd23048ef30d0a154f
       (by decide)⟩
  z := ⟨canonicalCoefficient 1 (by decide), canonicalCoefficient 0 (by decide)⟩

/-- The setup bytes as `Bytes`. -/
private noncomputable def setupWire : Bytes := Bytes.ofByteArray setupG2Monomial1Bytes
/-- The first 48 setup bytes as a big-endian integer. -/
private noncomputable def setupFirst : Nat := Uint.ofBeBytes (setupWire.extract 0 48)
/-- The last 48 setup bytes as a big-endian integer. -/
private noncomputable def setupSecond : Nat := Uint.ofBeBytes (setupWire.extract 48 96)

/-- The compression sign of an ordinate: `2 * c / q` for its imaginary coefficient `c`,
or for its real coefficient when the imaginary one is zero. For canonical coefficients
it is 1 exactly when `c > (q - 1) / 2`. py-ecc 8.0.0
`bls/point_compression.py:165,219–222`. -/
private noncomputable def ordinateSign (value : Fq2) : Nat :=
  let imaginary := value.c1.toNat
  let leading := if imaginary = 0 then value.c0.toNat else imaginary
  leading * 2 / Bls12381.q

/-- Recompress `tauReference` as `compress_G2` does. The first 48-byte word holds the
imaginary x coefficient, the sign at bit 381 and the compression flag at bit 383. The
second holds the real x coefficient. py-ecc 8.0.0 `bls/point_compression.py:145–172`. -/
private noncomputable def recompressedTau : Bytes :=
  let first := tauReference.x.c1.toNat + ordinateSign tauReference.y * 2 ^ 381 + 2 ^ 383
  (FixedBytes.ofNat first : FixedBytes 48).toBytes ++
    (FixedBytes.ofNat tauReference.x.c0.toNat : FixedBytes 48).toBytes

/-- Fixed checks of `tauReference` against the setup bytes and the steps of `decompress_G2`,
together with the curve and order conditions of `tauReference`. The decoder checks the
curve but not the order. With ordinate uniqueness, which remains open, the checks identify
the decoded point. py-ecc 8.0.0 `bls/point_compression.py:175–226`, reached through
`signature_to_G2` (`bls/g2_primitives.py:43–46`) at EELS `src/ethereum/crypto/kzg.py:164`. -/
private structure FixedSetupCertificate : Prop where
  /-- The setup wire has 96 bytes. -/
  width : setupWire.size = 96
  /-- The second word is the real x coefficient. -/
  realLimb : setupSecond = tauReference.x.c0.toNat
  /-- The first word below bit 381 is the imaginary x coefficient. -/
  imaginaryLimb : setupFirst % 2 ^ 381 = tauReference.x.c1.toNat
  /-- The compression flag at bit 383 is set. -/
  compressed : setupFirst.testBit 383 = true
  /-- The infinity flag at bit 382 is clear. -/
  infinityFlag : setupFirst.testBit 382 = false
  /-- The second word is nonzero, so the py-ecc infinity test fails. -/
  nonzeroSecondWord : setupSecond ≠ 0
  /-- The sign flag at bit 381 is set exactly when the ordinate's sign is 1. -/
  sign : setupFirst.testBit 381 = decide (ordinateSign tauReference.y = 1)
  /-- The negated ordinate has the other sign, so the flag selects one ordinate. -/
  oppositeSign : ordinateSign (Fp2.neg tauReference.y) ≠ ordinateSign tauReference.y
  /-- The projective z coordinate is `(1, 0)`. -/
  unitZ : tauReference.z = (1 : Fq2)
  /-- The coordinates satisfy the affine G2 twist equation. -/
  ordinateEquation : tauReference.y * tauReference.y =
    tauReference.x * tauReference.x * tauReference.x + g2Curve.b
  /-- The point is not infinity. -/
  finite : tauReference.isInfinity = false
  /-- The point satisfies the projective curve predicate. -/
  onCurve : tauReference.isOnCurve g2Curve = true
  /-- Multiplication by `Bls12381.r` gives infinity. -/
  order : tauReference.inSubgroup g2Curve Bls12381.r = true
  /-- Recompressing the point gives the setup wire exactly. -/
  recompression : recompressedTau = setupWire

/-- Double-and-add multiplication of `point` by `scalar`, with at most `fuel` halvings.
Structural recursion on the fuel lets the kernel reduce the fixed scalar product. -/
private noncomputable def mulNatWithFuel : Nat → Nat → Proj Fq2 → Proj Fq2
  | 0, _, _ => Proj.infinity
  | fuel + 1, scalar, point =>
    if scalar = 0 then Proj.infinity else
    if scalar = 1 then point else
      let half := mulNatWithFuel fuel (scalar / 2) (Proj.double g2Curve point)
      if scalar % 2 = 0 then half else Proj.add g2Curve half point

/-- If `scalar < 2 ^ fuel`, the fuelled product equals `Proj.mulNat`. -/
private theorem mulNatWithFuel_eq (fuel scalar : Nat) (point : Proj Fq2)
    (fits : scalar < 2 ^ fuel) :
    mulNatWithFuel fuel scalar point = point.mulNat g2Curve scalar := by
  induction fuel generalizing scalar point with
  | zero =>
    have scalarZero : scalar = 0 := by simpa using fits
    subst scalar
    rw [mulNatWithFuel, Proj.mulNat_eq, ite_eq_left rfl]
  | succ fuel ih =>
    rw [mulNatWithFuel, Proj.mulNat_eq]
    have halfFits : scalar / 2 < 2 ^ fuel := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa only [Nat.pow_succ] using fits
    rw [ih (scalar / 2) (Proj.double g2Curve point) halfFits]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Multiplying `tauReference` by the subgroup order `Bls12381.r` gives infinity. -/
private theorem tauReference_subgroup : tauReference.inSubgroup g2Curve Bls12381.r = true := by
  have fits : Bls12381.r < 2 ^ 255 := by decide
  rw [Proj.inSubgroup, ← mulNatWithFuel_eq 255 Bls12381.r tauReference fits]
  decide

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
/-- `tauReference` meets every check of `FixedSetupCertificate`. -/
private theorem tauReference_certificate : FixedSetupCertificate where
  width := by decide
  realLimb := by decide
  imaginaryLimb := by decide
  compressed := by decide
  infinityFlag := by decide
  nonzeroSecondWord := by decide
  sign := by decide
  oppositeSign := by decide
  unitZ := by decide
  ordinateEquation := by decide
  finite := by decide
  onCurve := by decide
  order := tauReference_subgroup
  recompression := by
    apply Bytes.ext
    decide

-- Execute the fixed reference and compare all six coefficients in source order.
#guard
  let point := tauReference
  #[point.x.c0.toNat, point.x.c1.toNat, point.y.c0.toNat, point.y.c1.toNat,
    point.z.c0.toNat, point.z.c1.toNat] ==
    #[
      0x185cbfee53492714734429b7b38608e23926c911cceceac9a36851477ba4c60b087041de621000edc98edada20c1def2,
      0x15bfd7dd8cdeb128843bc287230af38926187075cbfbefa81009a2ce615ac53d2914e5870cb452d2afaaab24f3499f72,
      0x14353bdb96b626dd7d5ee8599d1fca2131569490e28de18e82451a496a9c9794ce26d105941f383ee689bfbbb832a99,
      0x1666c54b0a32529503432fcae0181b4bef79de09fc63671fda5ed1ba9bfa07899495346f3d7ac9cd23048ef30d0a154f,
      0x1,
      0x0]

end STFSpec.Pairing.Kzg
