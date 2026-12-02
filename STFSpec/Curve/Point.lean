/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

/-!
# Raw curve data and projective operations

Library `EthCurve`. The curve coefficients and point coordinates retain their
supplied values. Spec guidance `STFSpec/informal/modules/EthCurve.md` §§3, 5 and 7.
-/

namespace STFSpec.Curve

/-- Supplied short-Weierstrass coefficients. -/
structure Weierstrass (F : Type) where
  a : F
  b : F

/-- An affine point payload or the explicit infinity variant. -/
inductive Affine (F : Type) where
  | infinity
  | point (x y : F)

/-- Supplied homogeneous projective coordinates. -/
structure Proj (F : Type) where
  x : F
  y : F
  z : F

namespace Proj

/-- The canonical homogeneous infinity representative `(1, 1, 0)`.
See py_ecc `optimized_bn128/optimized_curve.py:54–56` and
`optimized_bls12_381/optimized_curve.py:62–64`. -/
def infinity {F : Type} [OfNat F 0] [OfNat F 1] : Proj F := ⟨1, 1, 0⟩

/-- Embed an affine point at unit `z` and map affine infinity to `infinity`. -/
def ofAffine {F : Type} [OfNat F 0] [OfNat F 1] : Affine F → Proj F
  | .infinity => infinity
  | .point x y => ⟨x, y, 1⟩

/-- Negate `y`, retaining the supplied `x` and `z` on every raw triple.
See py_ecc `optimized_bn128/optimized_curve.py:158–160` and
`optimized_bls12_381/optimized_curve.py:166–168`. -/
def neg {F : Type} [Neg F] (point : Proj F) : Proj F :=
  { point with y := -point.y }

/-- Every homogeneous triple with zero `z` represents infinity.
See py_ecc `optimized_bn128/optimized_curve.py:60–61` and
`optimized_bls12_381/optimized_curve.py:68–69`. -/
def isInfinity {F : Type} [OfNat F 0] [DecidableEq F] (point : Proj F) : Bool :=
  decide (point.z = 0)

/-- The infinity test observes just the supplied third coordinate. -/
theorem isInfinity_iff {F : Type} [OfNat F 0] [DecidableEq F] (point : Proj F) :
    point.isInfinity = true ↔ point.z = 0 := by
  simp [isInfinity]

/-- Accept infinity first, then test the general homogeneous curve equation.
The `a = 0` cases correspond to py_ecc `optimized_bn128/optimized_curve.py:65–69`
and `optimized_bls12_381/optimized_curve.py:73–77`. -/
def isOnCurve {F : Type} [OfNat F 0] [DecidableEq F] [Add F] [Mul F]
    (curve : Weierstrass F) (point : Proj F) : Bool :=
  if point.isInfinity then true else
    let x := point.x
    let y := point.y
    let z := point.z
    let zSquared := z * z
    decide (y * y * z = x * x * x + curve.a * x * zSquared + curve.b * (zSquared * z))

/-- Both predicate branches follow the exact equation over the supplied operations. -/
theorem isOnCurve_eq {F : Type} [OfNat F 0] [DecidableEq F] [Add F] [Mul F]
    (curve : Weierstrass F) (point : Proj F) :
    isOnCurve curve point = if point.z = 0 then true else
      decide (point.y * point.y * point.z = point.x * point.x * point.x +
        curve.a * point.x * (point.z * point.z) + curve.b * (point.z * point.z * point.z)) := by
  by_cases zero : point.z = 0 <;> simp [isOnCurve, isInfinity, zero]

/-- Double a raw homogeneous triple with the supplied coefficient `a` (Q122).
At `a = 0` on the intended fields, this gives the full py_ecc result from
`optimized_bn128/optimized_curve.py:79–91` and
`optimized_bls12_381/optimized_curve.py:87–99`. -/
def double {F : Type} [OfNat F 2] [OfNat F 3] [OfNat F 4] [OfNat F 8]
    [Add F] [Sub F] [Mul F] (curve : Weierstrass F) (point : Proj F) : Proj F :=
  let w := 3 * point.x * point.x + curve.a * (point.z * point.z)
  let s := point.y * point.z
  let b := point.x * point.y * s
  let h := w * w - 8 * b
  let ss := s * s
  ⟨2 * h * s, w * (4 * b - h) - 8 * point.y * point.y * ss, 8 * s * ss⟩

/-- The result retains the formula's complete coordinates, including when `z` is zero. -/
theorem double_eq {F : Type} [OfNat F 2] [OfNat F 3] [OfNat F 4] [OfNat F 8]
    [Add F] [Sub F] [Mul F] (curve : Weierstrass F) (point : Proj F) :
    Proj.double curve point =
      let w := 3 * point.x * point.x + curve.a * (point.z * point.z)
      let s := point.y * point.z
      let b := point.x * point.y * s
      let h := w * w - 8 * b
      let ss := s * s
      ⟨2 * h * s, w * (4 * b - h) - 8 * point.y * point.y * ss, 8 * s * ss⟩ := rfl

/-- Add raw homogeneous points with the ordered Q123 branches.
A zero third coordinate selects an original operand. Finite equality doubles
the left input. See py-ecc `optimized_bn128/optimized_curve.py:95–121`
and `optimized_bls12_381/optimized_curve.py:103–129`. -/
def add {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (left right : Proj F) : Proj F :=
  if right.z = 0 then left else
  if left.z = 0 then right else
    let u1 := right.y * left.z
    let u2 := left.y * right.z
    let v1 := right.x * left.z
    let v2 := left.x * right.z
    if v1 = v2 then
      if u1 = u2 then Proj.double curve left else Proj.infinity
    else
      let u := u1 - u2
      let v := v1 - v2
      let vSquared := v * v
      let t := vSquared * v2
      let vCubed := v * vSquared
      let w := left.z * right.z
      let a := u * u * w - vCubed - 2 * t
      ⟨v * a, u * (t - a) - vCubed * u2, vCubed * w⟩

/-- The complete raw addition equation retains the selected representative. -/
theorem add_eq {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (left right : Proj F) :
    Proj.add curve left right =
      if right.z = 0 then left else
      if left.z = 0 then right else
        let u1 := right.y * left.z
        let u2 := left.y * right.z
        let v1 := right.x * left.z
        let v2 := left.x * right.z
        if v1 = v2 then
          if u1 = u2 then Proj.double curve left else Proj.infinity
        else
          let u := u1 - u2
          let v := v1 - v2
          let vSquared := v * v
          let t := vSquared * v2
          let vCubed := v * vSquared
          let w := left.z * right.z
          let a := u * u * w - vCubed - 2 * t
          ⟨v * a, u * (t - a) - vCubed * u2, vCubed * w⟩ := rfl

/-- Multiply by a natural scalar using the raw projective recurrence in Q127.
Pinned py-ecc `optimized_bn128/optimized_curve.py:125–135` and
`optimized_bls12_381/optimized_curve.py:133–143`. -/
def mulNat {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (point : Proj F) (scalar : Nat) : Proj F :=
  if scalar = 0 then Proj.infinity else
  if scalar = 1 then point else
    let half := mulNat curve (Proj.double curve point) (scalar / 2)
    if scalar % 2 = 0 then half else Proj.add curve half point
termination_by scalar
decreasing_by omega

/-- The complete recurrence preserves the supplied triple at scalar one. -/
theorem mulNat_eq {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (point : Proj F) (scalar : Nat) :
    Proj.mulNat curve point scalar =
      if scalar = 0 then Proj.infinity else
      if scalar = 1 then point else
        let half := Proj.mulNat curve (Proj.double curve point) (scalar / 2)
        if scalar % 2 = 0 then half else Proj.add curve half point := by
  rw [mulNat]

/-- Test whether multiplication by the supplied natural order yields infinity.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:227–230`
and `bls12_381/__init__.py:335,517`. -/
def inSubgroup {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (order : Nat) (point : Proj F) : Bool :=
  Proj.isInfinity (Proj.mulNat curve point order)

/-- Interpret zero `z` as affine infinity. On a finite triple, use
one supplied inverse for both coordinate products (Q124). -/
def toAffine {F : Type} [OfNat F 0] [DecidableEq F] [Mul F]
    (inv0 : F → F) (point : Proj F) : Affine F :=
  if point.isInfinity then .infinity else
    let iz := inv0 point.z
    .point (point.x * iz) (point.y * iz)

/-- Project normalized coordinates, with the zero pair at infinity (Q124).
See py-ecc `optimized_bn128/optimized_curve.py:146–150` and
`optimized_bls12_381/optimized_curve.py:154–158`. -/
def toXY {F : Type} [OfNat F 0] [DecidableEq F] [Mul F]
    (inv0 : F → F) (point : Proj F) : F × F :=
  match toAffine inv0 point with
  | .infinity => (0, 0)
  | .point x y => (x, y)

/-- The complete affine result follows from the raw third coordinate. -/
theorem toAffine_eq {F : Type} [OfNat F 0] [DecidableEq F] [Mul F]
    (inv0 : F → F) (point : Proj F) :
    Proj.toAffine inv0 point =
      if point.z = 0 then .infinity else
        let iz := inv0 point.z
        .point (point.x * iz) (point.y * iz) := by
  simp only [toAffine, isInfinity_iff]

/-- The coordinate pair is the complete projection of the affine result. -/
theorem toXY_eq {F : Type} [OfNat F 0] [DecidableEq F] [Mul F]
    (inv0 : F → F) (point : Proj F) :
    Proj.toXY inv0 point =
      match Proj.toAffine inv0 point with
      | .infinity => (0, 0)
      | .point x y => (x, y) := rfl

end Proj

end STFSpec.Curve
