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

private noncomputable local instance : FieldModulus Bls12381.q := ⟨by decide, none⟩
private abbrev Fq := PrimeFieldRef Bls12381.q
private noncomputable local instance : QuadNonResidue Fq := ⟨-PrimeFieldRef.one⟩
private abbrev Fq2 := Fp2 Fq

private noncomputable local instance (n : Nat) : OfNat Fq2 n :=
  ⟨⟨PrimeFieldRef.ofNat n, PrimeFieldRef.zero⟩⟩
private noncomputable local instance : Add Fq2 := ⟨Fp2.add⟩
private noncomputable local instance : Sub Fq2 := ⟨Fp2.sub⟩
private noncomputable local instance : Mul Fq2 := ⟨Fp2.mul⟩

private theorem coefficients_eq (a b : Fq2) : a = b ↔ a.c0 = b.c0 ∧ a.c1 = b.c1 := by
  cases a
  cases b
  simp

private noncomputable local instance : DecidableEq Fq2 := fun a b =>
  decidable_of_iff (a.c0 = b.c0 ∧ a.c1 = b.c1) (coefficients_eq a b).symm

private noncomputable def g2Curve : Weierstrass Fq2 :=
  ⟨0, ⟨PrimeFieldRef.ofNat 4, PrimeFieldRef.ofNat 4⟩⟩

private noncomputable def canonicalCoefficient (value : Nat) (fits : value < Bls12381.q) : Fq :=
  (PrimeFieldRef.ofNat? value).get (by simp [PrimeFieldRef.ofNat?, fits])

/-- The pinned setup point in reference coordinates, with each real coefficient first.
EELS `src/ethereum/crypto/kzg.py:62,164` at the pin. -/
private noncomputable def tauReference : Proj Fq2 where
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

private noncomputable def setupWire : Bytes := Bytes.ofByteArray setupG2Monomial1Bytes
private noncomputable def setupFirst : Nat := Uint.ofBeBytes (setupWire.extract 0 48)
private noncomputable def setupSecond : Nat := Uint.ofBeBytes (setupWire.extract 48 96)

private noncomputable def ordinateSign (value : Fq2) : Nat :=
  let imaginary := value.c1.toNat
  let leading := if imaginary = 0 then value.c0.toNat else imaginary
  leading * 2 / Bls12381.q

private noncomputable def recompressedTau : Bytes :=
  let first := tauReference.x.c1.toNat + ordinateSign tauReference.y * 2 ^ 381 + 2 ^ 383
  (FixedBytes.ofNat first : FixedBytes 48).toBytes ++
    (FixedBytes.ofNat tauReference.x.c0.toNat : FixedBytes 48).toBytes

private structure FixedSetupCertificate : Prop where
  width : setupWire.size = 96
  realLimb : setupSecond = tauReference.x.c0.toNat
  imaginaryLimb : setupFirst % 2 ^ 381 = tauReference.x.c1.toNat
  compressed : setupFirst.testBit 383 = true
  infinityFlag : setupFirst.testBit 382 = false
  nonzeroSecondWord : setupSecond ≠ 0
  sign : setupFirst.testBit 381 = decide (ordinateSign tauReference.y = 1)
  oppositeSign : ordinateSign (Fp2.neg tauReference.y) ≠ ordinateSign tauReference.y
  unitZ : tauReference.z = (1 : Fq2)
  ordinateEquation : tauReference.y * tauReference.y =
    tauReference.x * tauReference.x * tauReference.x + g2Curve.b
  finite : tauReference.isInfinity = false
  onCurve : tauReference.isOnCurve g2Curve = true
  order : tauReference.inSubgroup g2Curve Bls12381.r = true
  recompression : recompressedTau = setupWire

/-- Use structural recursion for kernel reduction of the fixed scalar product. -/
private noncomputable def mulNatWithFuel : Nat → Nat → Proj Fq2 → Proj Fq2
  | 0, _, _ => Proj.infinity
  | fuel + 1, scalar, point =>
    if scalar = 0 then Proj.infinity else
    if scalar = 1 then point else
      let half := mulNatWithFuel fuel (scalar / 2) (Proj.double g2Curve point)
      if scalar % 2 = 0 then half else Proj.add g2Curve half point

private theorem mulNatWithFuel_eq (fuel scalar : Nat) (point : Proj Fq2)
    (fits : scalar < 2 ^ fuel) : mulNatWithFuel fuel scalar point = point.mulNat g2Curve scalar := by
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
private theorem tauReference_subgroup : tauReference.inSubgroup g2Curve Bls12381.r = true := by
  have fits : Bls12381.r < 2 ^ 255 := by decide
  rw [Proj.inSubgroup, ← mulNatWithFuel_eq 255 Bls12381.r tauReference fits]
  decide

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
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

end STFSpec.Pairing.Kzg
