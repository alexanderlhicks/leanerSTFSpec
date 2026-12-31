/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve.Point
import STFSpec.Field.BnFlatProduct
import STFSpec.Field.Moduli
import STFSpec.Field.Quadratic
import STFSpec.Field.Reference

/-
# Private BN254 reference predicate

Library `EthPairing`. Accumulate the Miller line numerators and denominators
with the Field flat product. Apply the full reference exponent to each
accumulator, then compare their complete coefficient vectors.

Spec guidance: `STFSpec/informal/modules/EthPairing.md` §§2–4 and 7.
-/

namespace STFSpec.Pairing.Bn254

open STFSpec.Curve STFSpec.Field

private local instance : FieldModulus Bn254.q := ⟨by decide, none⟩
/-- The BN254 base field reference. -/
private abbrev Fq := PrimeFieldRef Bn254.q
private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩
private local instance : QuadNonResidue Fq := ⟨-1⟩
/-- The quadratic extension of `Fq` with non-residue −1. -/
private abbrev Fq2 := Fp2 Fq

private local instance (n : Nat) : OfNat Fq2 n := ⟨⟨PrimeFieldRef.ofNat n, 0⟩⟩

/-- Quadratic elements are equal exactly when both coordinates are equal. -/
private theorem pairCoordinates (a b : Fq2) : a = b ↔ a.c0 = b.c0 ∧ a.c1 = b.c1 := by
  cases a
  cases b
  simp

private local instance : DecidableEq Fq2 := fun a b ↦
  decidable_of_iff (a.c0 = b.c0 ∧ a.c1 = b.c1) (pairCoordinates a b).symm

/-- A flat degree-12 BN254 element as twelve natural coefficients in ascending degree order. -/
private abbrev Fq12 := Vector Nat 12

/-- Build a flat degree-12 element from coefficient values, reducing each modulo `Bn254.q`. -/
private def flat (coeff : Nat → Nat) : Fq12 :=
  Vector.ofFn fun i ↦ coeff i.val % Bn254.q

/-- The coefficient of a flat element at a degree, or zero beyond degree 11. -/
private def flatCoeff (value : Fq12) (degree : Nat) : Nat :=
  (value.toArray[degree]?).getD 0

/-- The flat multiplicative identity. -/
private def flatOne : Fq12 := flat fun i ↦ if i = 0 then 1 else 0

/-- Coefficientwise subtraction modulo `Bn254.q`. -/
private def flatSub (a b : Fq12) : Fq12 :=
  flat fun i ↦ flatCoeff a i + Bn254.q - flatCoeff b i

/-- Multiply every coefficient by a natural factor modulo `Bn254.q`. -/
private def flatScale (factor : Nat) (a : Fq12) : Fq12 :=
  flat fun i ↦ factor * flatCoeff a i

/-- Multiply flat elements with the shared EthField reference product. -/
private def flatMul (a b : Fq12) : Fq12 :=
  STFSpec.Field.Internal.bn254FlatMul a b

/-- Whether every coefficient of a flat element is zero. -/
private def flatZero (value : Fq12) : Bool := value.toArray.all (· == 0)

/-- The signed loop digits after the leading one, in descending order. The initial twist accounts
for the leading digit. -/
private def signedDigits : List Int :=
  [1, 0, 1, 0, 0, -1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 1,
   1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1,
   1, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0,
   0, 1, 0, 0, -1, 1, 0, 0, -1, 0, 1, 0, 1, 0, 0, 0]

/-- Square-and-multiply power with explicit fuel. Exhausted fuel returns the identity. -/
private def flatPowerFuel : Nat → Fq12 → Nat → Fq12
  | 0, _, _ => flatOne
  | fuel + 1, value, scalar =>
    if scalar = 0 then flatOne
    else
      let half := flatPowerFuel fuel value (scalar / 2)
      let square := flatMul half half
      if scalar % 2 = 0 then square else flatMul square value

/-- Coefficientwise addition modulo `Bn254.q`. -/
private def flatAdd (a b : Fq12) : Fq12 :=
  flat fun i ↦ flatCoeff a i + flatCoeff b i

private local instance (n : Nat) : OfNat Fq12 n := ⟨flat fun i ↦ if i = 0 then n else 0⟩
private local instance : Add Fq12 := ⟨flatAdd⟩
private local instance : Sub Fq12 := ⟨flatSub⟩
private local instance : Mul Fq12 := ⟨flatMul⟩
private local instance : Neg Fq12 := ⟨flatSub 0⟩

/-- The curve `y² = x³ + 3` over the flat degree-12 field. -/
private def g12Curve : Weierstrass Fq12 := ⟨0, 3⟩

/-- Embed one quadratic coordinate `(a, b)` as `a − 9b` at `shift` and `b` six degrees higher. -/
private def twistCoordinate (value : Fq2) (shift : Nat) : Fq12 :=
  let difference := (value.c0 - 9 * value.c1).toNat
  flat fun i ↦ if i = shift then difference else if i = shift + 6 then value.c1.toNat else 0

/-- Twist a G2 point into the degree-12 field, as `twist` in py-ecc. -/
private def twistG2 (point : Proj Fq2) : Proj Fq12 :=
  ⟨twistCoordinate point.x 2, twistCoordinate point.y 3, twistCoordinate point.z 0⟩

/-- Embed a G1 point into the degree-12 field, as `cast_point_to_fq12` in py-ecc. -/
private def injectG1 (point : Proj Fq) : Proj Fq12 :=
  let embed (value : Fq) := flat fun i ↦ if i = 0 then value.toNat else 0
  ⟨embed point.x, embed point.y, embed point.z⟩

/-- Raise a flat element to a natural power with enough fuel for every bit of the scalar. -/
private def flatPower (value : Fq12) (scalar : Nat) : Fq12 :=
  flatPowerFuel (scalar.log2 + 1) value scalar

/-- Raise each projective coordinate to the `Bn254.q` power. -/
private def frobeniusPoint (point : Proj Fq12) : Proj Fq12 :=
  ⟨flatPower point.x Bn254.q, flatPower point.y Bn254.q, flatPower point.z Bn254.q⟩

/-- The numerator and denominator of `linefunc` at `target` for the line through `left` and
`right`: a secant, a tangent or a vertical line. -/
private def lineFraction (left right target : Proj Fq12) : Fq12 × Fq12 :=
  let rise := flatSub (flatMul right.y left.z) (flatMul left.y right.z)
  let run := flatSub (flatMul right.x left.z) (flatMul left.x right.z)
  let dx := flatSub (flatMul target.x left.z) (flatMul left.x target.z)
  let dy := flatSub (flatMul target.y left.z) (flatMul left.y target.z)
  let scale := flatMul target.z left.z
  let evaluate := fun numerator denominator ↦
    (flatSub (flatMul numerator dx) (flatMul denominator dy), flatMul denominator scale)
  if !flatZero run then evaluate rise run
  else if flatZero rise then
    evaluate (flatScale 3 (flatMul left.x left.x)) (flatScale 2 (flatMul left.y left.z))
  else (dx, scale)

/-- The unreduced Miller loop fraction for finite points, as `miller_loop` in py-ecc. -/
private def finiteFraction (q : Proj Fq2) (p : Proj Fq) : Fq12 × Fq12 := Id.run do
  let target := injectG1 p
  let twist := twistG2 q
  let mut running := twist
  let mut numerator := flatOne
  let mut denominator := flatOne
  for digit in signedDigits do
    let tangent := lineFraction running running target
    numerator := flatMul (flatMul numerator numerator) tangent.1
    denominator := flatMul (flatMul denominator denominator) tangent.2
    running := running.double g12Curve
    if digit ≠ 0 then
      let step := if digit = 1 then twist else twist.neg
      let line := lineFraction running step target
      numerator := flatMul numerator line.1
      denominator := flatMul denominator line.2
      running := Proj.add g12Curve running step
  let q1 := frobeniusPoint twist
  let negativeQ2 := (frobeniusPoint q1).neg
  let line1 := lineFraction running q1 target
  running := Proj.add g12Curve running q1
  let line2 := lineFraction running negativeQ2 target
  return (flatMul (flatMul numerator line1.1) line2.1,
    flatMul (flatMul denominator line1.2) line2.2)

/-- The Miller fraction of one pair. An infinite point in either position gives `(1, 1)`. -/
private def millerFraction (pair : Proj Fq × Proj Fq2) : Fq12 × Fq12 :=
  if pair.1.isInfinity || pair.2.isInfinity then (flatOne, flatOne)
  else finiteFraction pair.2 pair.1

/-- The final exponent `(q¹² − 1) / r`. -/
private def finalExponent : Nat := (Bn254.q ^ 12 - 1) / Bn254.r

/-- Compare both final powers of a fraction. A zero denominator gives `none` and a zero numerator
gives `some false`. -/
private def checkFraction (numerator denominator : Fq12) : Option Bool :=
  if flatZero denominator then none
  else if flatZero numerator then some false
  else
    let nPower := flatPower numerator finalExponent
    let dPower := flatPower denominator finalExponent
    some (nPower.toArray == dPower.toArray)

/-- The fuel used by `flatPower` exceeds the bit length of the scalar. -/
private theorem flatPower_fuel_fits (scalar : Nat) : scalar < 2 ^ (scalar.log2 + 1) :=
  Nat.lt_log2_self

/-- A zero denominator makes the fraction check return `none`. -/
private theorem checkFraction_zero_denominator (numerator denominator : Fq12)
    (zero : flatZero denominator = true) : checkFraction numerator denominator = none := by
  simp only [checkFraction, zero, ite_true]

/-- A zero numerator over a nonzero denominator makes the fraction check return `some false`. -/
private theorem checkFraction_zero_numerator (numerator denominator : Fq12)
    (denominatorNonzero : flatZero denominator = false)
    (numeratorZero : flatZero numerator = true) :
    checkFraction numerator denominator = some false := by
  simp only [checkFraction, denominatorNonzero, numeratorZero, Bool.false_eq_true, ite_false,
    ite_true]

/-- A G1 and G2 input pair. -/
private abbrev Pair := Proj Fq × Proj Fq2
/-- An accumulated numerator and denominator. -/
private abbrev Product := Fq12 × Fq12

/-- The empty product `(1, 1)`. -/
private def one : Product := (flatOne, flatOne)

/-- Multiply one pair's Miller fraction into the accumulated product. -/
private def accumulate (prior : Product) (pair : Pair) : Product :=
  let (numerator, denominator) := millerFraction pair
  (flatMul prior.1 numerator, flatMul prior.2 denominator)

/-- Whether the accumulated fraction has final power one. -/
private def equalsOne (product : Product) : Bool :=
  checkFraction product.1 product.2 == some true

/-- The pairing product check over an ordered list of pairs. -/
private def pairingCheck (pairs : List Pair) : Bool :=
  equalsOne (pairs.foldl accumulate one)

#guard pairingCheck []

#guard
  let zero := (PrimeFieldRef.zero : Fq)
  let one := (PrimeFieldRef.one : Fq)
  let infinityG1 : Proj Fq := ⟨zero, one, zero⟩
  let infinityG2 : Proj Fq2 := ⟨⟨zero, zero⟩, ⟨one, zero⟩, ⟨zero, zero⟩⟩
  pairingCheck [(infinityG1, infinityG2)]

/-- Control helper: the G1 generator. -/
private def finiteControlG1 : Proj Fq := ⟨1, 2, 1⟩

/-- Control helper: the G2 point used by the EEST `ecpairing` cases below. -/
private def finiteControlG2 : Proj Fq2 :=
  ⟨⟨10857046999023057135944570762232829481370756359578518086990519993285655852781,
     11559732032986387107991004021392285783925812861821192530917403151452391805634⟩,
   ⟨8495653923123431417604973247489272438418190587263600148770280649306958101930,
     4082367875863433681332203403145435568316851327593401208105741076214120093531⟩,
   1⟩

-- EEST `ecpairing/fail.json`, `one_pair`.
#guard !finiteControlG1.isInfinity && !finiteControlG2.isInfinity &&
  (pairingCheck [(finiteControlG1, finiteControlG2)] == false)

-- EEST `ecpairing/valid.json`, `two_pairs_negated_g1`.
#guard
  let opposite := finiteControlG1.neg
  !opposite.isInfinity &&
    pairingCheck [(finiteControlG1, finiteControlG2), (opposite, finiteControlG2)]

end STFSpec.Pairing.Bn254
