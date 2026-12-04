/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes
import STFSpec.Base.U256
import STFSpec.Curve.Point
import STFSpec.Curve.SignatureError
import STFSpec.Field.Moduli
import STFSpec.Field.ReferenceInverse
import STFSpec.Field.ReferencePower
import STFSpec.Field.ReferenceSign

/-!
# secp256k1 public-key recovery

Recover the unprefixed affine public key using the pinned signature checks and
the reference residue and projective operations.

Library `EthCurve`.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` R10.
-/

namespace STFSpec.Curve.Secp256k1

open STFSpec.Base STFSpec.Field

private local instance : FieldModulus Field.Secp256k1.p where
  one_lt := by decide
  sqrtExp? := some ((Field.Secp256k1.p + 1) / 4)

private local instance : FieldModulus Field.Secp256k1.n where
  one_lt := by decide
  sqrtExp? := none

private abbrev Fq := PrimeFieldRef Field.Secp256k1.p
private abbrev Fn := PrimeFieldRef Field.Secp256k1.n

private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩

private def curve : Weierstrass Fq := ⟨0, 7⟩

private def generator : Proj Fq :=
  Proj.ofAffine (.point
    (PrimeFieldRef.ofNat 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798)
    (PrimeFieldRef.ofNat 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8))

private def scalarInRange (word : U256) : Bool :=
  decide (0 < word.toNat ∧ word.toNat < Field.Secp256k1.n)

private def ordinateSquared (x : Fq) : Fq := x * x * x + 7

private def eulerPass (squared : Fq) : Bool :=
  decide (PrimeFieldRef.pow squared ((Field.Secp256k1.p - 1) / 2) = 1)

private def ordinate (squared : Fq) (odd : Bool) : Fq :=
  let root := PrimeFieldRef.pow squared ((Field.Secp256k1.p + 1) / 4)
  if PrimeFieldRef.sgn0 root = odd then root else -root

private def recoveredPoint (ephemeral : Proj Fq) (r s : U256) (msgHash : Hash32) : Proj Fq :=
  let rInverse := PrimeFieldRef.inv0 (PrimeFieldRef.ofNat r.toNat : Fn)
  let message : Fn := PrimeFieldRef.ofNat msgHash.toNat
  let signature : Fn := PrimeFieldRef.ofNat s.toNat
  let u1 := (-message * rInverse).toNat
  let u2 := (signature * rInverse).toNat
  Proj.add curve (Proj.mulNat curve ephemeral u2) (Proj.mulNat curve generator u1)

private def encodeKey (x y : Fq) : Bytes64 :=
  FixedBytes.ofNat (x.toNat * 2 ^ 256 + y.toNat)

set_option exponentiation.threshold 512 in
private theorem encodeKey_toNat (x y : Fq) :
    (encodeKey x y).toNat = x.toNat * 2 ^ 256 + y.toNat := by
  apply FixedBytes.toNat_ofNat_of_lt
  have xFits := Nat.lt_trans (PrimeFieldRef.toNat_lt x) (by decide : Field.Secp256k1.p < 2 ^ 256)
  have yFits := Nat.lt_trans (PrimeFieldRef.toNat_lt y) (by decide : Field.Secp256k1.p < 2 ^ 256)
  change x.toNat * 2 ^ 256 + y.toNat < 2 ^ 512
  omega

/-- Recover the unprefixed `X‖Y` key from the two scalars, parity and message digest.
Apply the Euler check before the scalar range checks. EELS
`src/ethereum/crypto/elliptic_curve.py:26–76` at the pin. -/
def recover (r s : U256) (v : Bool) (msgHash : Hash32) : Except SignatureError Bytes64 :=
  let x : Fq := PrimeFieldRef.ofNat r.toNat
  let squared := ordinateSquared x
  if !eulerPass squared then .error .notOnCurve
  else if !(scalarInRange r && scalarInRange s) then .error .malformed
  else
    let ephemeral := Proj.ofAffine (.point x (ordinate squared v))
    match (recoveredPoint ephemeral r s msgHash).toAffine PrimeFieldRef.inv0 with
    | .infinity => .error .recoveredInfinity
    | .point px py => .ok (encodeKey px py)

private theorem ordinateSquared_toNat (r : Nat) :
    (ordinateSquared (PrimeFieldRef.ofNat r)).toNat = (r ^ 3 + 7) % Field.Secp256k1.p := by
  let x : Fq := PrimeFieldRef.ofNat r
  change (PrimeFieldRef.add (PrimeFieldRef.mul (PrimeFieldRef.mul x x) x) (PrimeFieldRef.ofNat 7)).toNat = _
  simp only [x, PrimeFieldRef.toNat_add, PrimeFieldRef.toNat_mul, PrimeFieldRef.toNat_ofNat,
    Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem eulerPass_eq (r : U256) :
    eulerPass (ordinateSquared (PrimeFieldRef.ofNat r.toNat)) = decide
      (((r.toNat ^ 3 % Field.Secp256k1.p + 7) ^ ((Field.Secp256k1.p - 1) / 2) % Field.Secp256k1.p) = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eulerPass, decide_eq_true_eq]
  have reduced :
      (PrimeFieldRef.pow (ordinateSquared (PrimeFieldRef.ofNat r.toNat)) ((Field.Secp256k1.p - 1) / 2)).toNat =
        (r.toNat ^ 3 % Field.Secp256k1.p + 7) ^ ((Field.Secp256k1.p - 1) / 2) % Field.Secp256k1.p := by
    rw [PrimeFieldRef.toNat_pow, ordinateSquared_toNat,
      ← Nat.mod_add_mod (r.toNat ^ 3) Field.Secp256k1.p 7, ← Nat.pow_mod]
  constructor
  · intro equal
    rw [← reduced, equal]
    exact PrimeFieldRef.toNat_one
  · intro equal
    apply PrimeFieldRef.ext
    rw [reduced, equal]
    exact PrimeFieldRef.toNat_one.symm

private theorem sourcePolynomial_fits (r : U256) :
    r.toNat ^ 3 % Field.Secp256k1.p + 7 < 2 ^ 256 := by
  have canonical := Nat.mod_lt (r.toNat ^ 3) (by decide : 0 < Field.Secp256k1.p)
  have room : Field.Secp256k1.p + 7 ≤ 2 ^ 256 := by decide
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right canonical 7) room

private theorem pow_mul_pow (x : Fq) (a b : Nat) :
    PrimeFieldRef.pow x a * PrimeFieldRef.pow x b = PrimeFieldRef.pow x (a + b) := by
  apply PrimeFieldRef.ext
  change (PrimeFieldRef.mul (PrimeFieldRef.pow x a) (PrimeFieldRef.pow x b)).toNat = _
  simp only [PrimeFieldRef.toNat_mul, PrimeFieldRef.toNat_pow, Nat.pow_add, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem pow_one (x : Fq) : PrimeFieldRef.pow x 1 = x := by
  apply PrimeFieldRef.ext
  rw [PrimeFieldRef.toNat_pow, Nat.pow_one, Nat.mod_eq_of_lt x.toNat_lt]

private theorem one_mul (x : Fq) : (1 : Fq) * x = x := by
  apply PrimeFieldRef.ext
  change (PrimeFieldRef.mul PrimeFieldRef.one x).toNat = _
  rw [PrimeFieldRef.toNat_mul, PrimeFieldRef.toNat_one, Nat.one_mul, Nat.mod_eq_of_lt x.toNat_lt]

private theorem initialRoot_squares (squared : Fq) (accepted : eulerPass squared = true) :
    let root := PrimeFieldRef.pow squared ((Field.Secp256k1.p + 1) / 4)
    root * root = squared := by
  let rootExponent := (Field.Secp256k1.p + 1) / 4
  let eulerExponent := (Field.Secp256k1.p - 1) / 2
  have exponent : rootExponent + rootExponent = eulerExponent + 1 := by decide
  have euler : PrimeFieldRef.pow squared eulerExponent = 1 := of_decide_eq_true accepted
  change PrimeFieldRef.pow squared rootExponent * PrimeFieldRef.pow squared rootExponent = squared
  rw [pow_mul_pow, exponent, ← pow_mul_pow, euler, pow_one, one_mul]

private theorem complementSquare (p a : Nat) (bounded : a ≤ p) :
    ((p - a) * (p - a)) % p = (a * a) % p := by
  let b := p - a
  have sum : a + b = p := Nat.add_sub_of_le bounded
  have squares : b * b + p * a = a * a + p * b := by
    calc
      b * b + p * a = b * b + (a + b) * a := by rw [sum]
      _ = b * b + (a * a + b * a) := by rw [Nat.add_mul]
      _ = a * a + (a * b + b * b) := by rw [Nat.mul_comm b a]; ac_rfl
      _ = a * a + (a + b) * b := by rw [Nat.add_mul]
      _ = a * a + p * b := by rw [sum]
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun i : Nat => i % p) squares

private theorem negatedSquare (root : Fq) : (-root) * (-root) = root * root := by
  apply PrimeFieldRef.ext
  change (PrimeFieldRef.mul (PrimeFieldRef.neg root) (PrimeFieldRef.neg root)).toNat =
    (PrimeFieldRef.mul root root).toNat
  simp only [PrimeFieldRef.toNat_mul, PrimeFieldRef.toNat_neg, Nat.mod_mul_mod, Nat.mul_mod_mod]
  exact complementSquare Field.Secp256k1.p root.toNat (Nat.le_of_lt root.toNat_lt)

private theorem initialRoot_nonzero (squared : Fq) (accepted : eulerPass squared = true) :
    let root := PrimeFieldRef.pow squared ((Field.Secp256k1.p + 1) / 4)
    root.toNat ≠ 0 := by
  let root := PrimeFieldRef.pow squared ((Field.Secp256k1.p + 1) / 4)
  change root.toNat ≠ 0
  intro vanished
  have square := congrArg PrimeFieldRef.toNat (initialRoot_squares squared accepted)
  change (PrimeFieldRef.mul root root).toNat = _ at square
  rw [PrimeFieldRef.toNat_mul, vanished, Nat.zero_mul, Nat.zero_mod] at square
  have euler := congrArg PrimeFieldRef.toNat (of_decide_eq_true accepted)
  change (PrimeFieldRef.pow squared ((Field.Secp256k1.p - 1) / 2)).toNat =
    (PrimeFieldRef.one : Fq).toNat at euler
  rw [PrimeFieldRef.toNat_pow, ← square, Nat.zero_pow (by decide), Nat.zero_mod, PrimeFieldRef.toNat_one] at euler
  contradiction

private theorem complementParity (root : Fq) (nonzero : root.toNat ≠ 0) :
    PrimeFieldRef.sgn0 (-root) = !PrimeFieldRef.sgn0 root := by
  have bounded := root.toNat_lt
  have complementLt : Field.Secp256k1.p - root.toNat < Field.Secp256k1.p := by omega
  have modulusOdd : Field.Secp256k1.p % 2 = 1 := by decide
  have negated : (-root).toNat = Field.Secp256k1.p - root.toNat :=
    Nat.mod_eq_of_lt complementLt
  simp only [PrimeFieldRef.sgn0_eq, negated]
  by_cases isOdd : root.toNat % 2 = 1
  · have complementEven : (Field.Secp256k1.p - root.toNat) % 2 ≠ 1 := by omega
    simp [isOdd, complementEven]
  · have complementOdd : (Field.Secp256k1.p - root.toNat) % 2 = 1 := by omega
    simp [isOdd, complementOdd]

private theorem ordinate_spec (squared : Fq) (odd : Bool) (accepted : eulerPass squared = true) :
    ordinate squared odd * ordinate squared odd = squared ∧
      PrimeFieldRef.sgn0 (ordinate squared odd) = odd := by
  let root := PrimeFieldRef.pow squared ((Field.Secp256k1.p + 1) / 4)
  change (if PrimeFieldRef.sgn0 root = odd then root else -root) *
    (if PrimeFieldRef.sgn0 root = odd then root else -root) = squared ∧
      PrimeFieldRef.sgn0 (if PrimeFieldRef.sgn0 root = odd then root else -root) = odd
  by_cases selected : PrimeFieldRef.sgn0 root = odd
  · simp only [selected, ite_true]
    exact ⟨initialRoot_squares squared accepted, trivial⟩
  · simp only [selected, ite_false]
    rw [negatedSquare, complementParity root (initialRoot_nonzero squared accepted)]
    exact ⟨initialRoot_squares squared accepted, by cases odd <;> cases sign : PrimeFieldRef.sgn0 root <;> simp_all⟩

end STFSpec.Curve.Secp256k1
