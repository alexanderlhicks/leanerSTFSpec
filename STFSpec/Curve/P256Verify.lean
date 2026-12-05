/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes
import STFSpec.Base.U256
import STFSpec.Curve.Point
import STFSpec.Curve.SignatureError
import STFSpec.Field.Moduli
import STFSpec.Field.ReferenceInverse

/-!
# Direct P-256 verification

Interpret the raw key coordinates in the base field after the literal curve
check, then verify the signature against the pre-hashed digest.
Library `EthCurve`.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` R3 and R11 (Q128).
-/

namespace STFSpec.Curve.P256

open STFSpec.Base STFSpec.Field

private local instance : FieldModulus Field.P256.p where
  one_lt := by decide
  sqrtExp? := none

private local instance : FieldModulus Field.P256.n where
  one_lt := by decide
  sqrtExp? := none

private abbrev Fq := PrimeFieldRef Field.P256.p
private abbrev Fn := PrimeFieldRef Field.P256.n

private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩

private def coefficientA : Nat := Field.P256.p - 3
private def coefficientB : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

private def parameters : Weierstrass Fq :=
  ⟨PrimeFieldRef.ofNat coefficientA, PrimeFieldRef.ofNat coefficientB⟩

private def generator : Proj Fq :=
  Proj.ofAffine (.point
    (PrimeFieldRef.ofNat 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296)
    (PrimeFieldRef.ofNat 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5))

/-- Evaluate the source curve equation on the two words (R3).
EELS `src/ethereum/crypto/elliptic_curve.py:154–169` at the pin. -/
def isOnCurve (x y : U256) : Bool :=
  let x := x.toNat
  let y := y.toNat
  let p := Field.P256.p
  decide (y * y % p = (x * x * x % p + coefficientA * x % p + coefficientB) % p)

private def scalarInRange (word : U256) : Bool :=
  decide (0 < word.toNat ∧ word.toNat < Field.P256.n)

private def verificationPoint (key : Proj Fq) (r s : U256) (msgHash : Hash32) : Proj Fq :=
  let inverse := PrimeFieldRef.inv0 (PrimeFieldRef.ofNat s.toNat : Fn)
  let e : Fn := PrimeFieldRef.ofNat msgHash.toNat
  let signature : Fn := PrimeFieldRef.ofNat r.toNat
  let u := (e * inverse).toNat
  let v := (signature * inverse).toNat
  Proj.add parameters (Proj.mulNat parameters generator u) (Proj.mulNat parameters key v)

/-- Verify the pre-hashed digest after the ordered raw key and scalar checks
(R11/Q128). EELS `src/ethereum/crypto/elliptic_curve.py:93–131` at the pin. -/
def verify (r s x y : U256) (msgHash : Hash32) : Except SignatureError Unit :=
  if !isOnCurve x y then .error .notOnCurve
  else
    let key : Proj Fq :=
      Proj.ofAffine (.point (PrimeFieldRef.ofNat x.toNat) (PrimeFieldRef.ofNat y.toNat))
    if !(scalarInRange r && scalarInRange s) then .error .invalid
    else
      match (verificationPoint key r s msgHash).toAffine PrimeFieldRef.inv0 with
      | .infinity => .error .invalid
      | .point x _ => if x.toNat % Field.P256.n = r.toNat then .ok () else .error .invalid

private theorem rejectedKey (r s x y : U256) (msgHash : Hash32) (offCurve : isOnCurve x y = false) :
    verify r s x y msgHash = .error .notOnCurve := by
  simp [verify, offCurve]

private theorem rejectedScalars (r s x y : U256) (msgHash : Hash32)
    (onCurve : isOnCurve x y = true) (badScalars : (scalarInRange r && scalarInRange s) = false) :
    verify r s x y msgHash = .error .invalid := by
  simp [verify, onCurve, badScalars]

end STFSpec.Curve.P256
