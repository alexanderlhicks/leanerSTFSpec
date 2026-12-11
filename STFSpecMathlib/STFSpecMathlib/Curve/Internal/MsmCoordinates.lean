/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import STFSpec.Curve.Point
import STFSpecMathlib.Curve.Model
import STFSpecMathlib.Field

/-!
# Coordinate models for BLS12-381 MSM

Internal proof support for EthCurveMathlib. Transport the existing
core field, projective operations and affine normalization.

Library `EthCurveMathlib`.
Spec guidance: `STFSpec/informal/modules/EthCurveMathlib.md`.
-/

namespace STFSpecMathlib.Internal.MsmTransport

namespace Prime

open STFSpec.Field

variable {p : Nat} [FieldModulus p]

private local instance : NeZero p := ⟨by have bound := FieldModulus.one_lt (p := p); omega⟩

/-- Map a reference prime-field element to its residue in `ZMod p`. -/
def transport (x : PrimeFieldRef p) : ZMod p := x.toNat

private def reverseTransport (z : ZMod p) : PrimeFieldRef p := PrimeFieldRef.ofNat z.val

private theorem transport_val (x : PrimeFieldRef p) : (transport x).val = x.toNat := by
  rw [transport, ZMod.val_natCast, Nat.mod_eq_of_lt x.toNat_lt]

/-- Distinct reference elements have distinct residues. -/
theorem transport_injective : Function.Injective (transport (p := p)) := by
  intro x y same
  apply PrimeFieldRef.ext
  exact (transport_val x).symm.trans ((congrArg ZMod.val same).trans (transport_val y))

/-- `transport` sends `PrimeFieldRef.ofNat n` to the cast of `n`. -/
theorem transport_ofNat (n : Nat) :
    transport (PrimeFieldRef.ofNat (p := p) n) = (n : ZMod p) := by
  rw [transport, PrimeFieldRef.toNat_ofNat, ZMod.natCast_mod]

private theorem reverse_left (x : PrimeFieldRef p) : reverseTransport (transport x) = x := by
  apply PrimeFieldRef.ext
  rw [reverseTransport, PrimeFieldRef.toNat_ofNat, transport_val, Nat.mod_eq_of_lt x.toNat_lt]

private theorem reverse_right (z : ZMod p) : transport (reverseTransport z) = z := by
  rw [reverseTransport, transport_ofNat, ZMod.natCast_zmod_val]

private def residueEquiv : PrimeFieldRef p ≃ ZMod p where
  toFun := transport
  invFun := reverseTransport
  left_inv := reverse_left
  right_inv := reverse_right

private local instance (n : Nat) : OfNat (PrimeFieldRef p) n := ⟨PrimeFieldRef.ofNat n⟩

/-- `transport` sends a numeric literal to the cast of the same natural. -/
theorem transport_literal (n : Nat) :
    transport (OfNat.ofNat n : PrimeFieldRef p) = (n : ZMod p) :=
  transport_ofNat n

/-- `transport` preserves zero. -/
theorem transport_zero : transport (0 : PrimeFieldRef p) = 0 := by
  simpa only [Nat.cast_zero] using transport_literal (p := p) 0

/-- `transport` preserves one. -/
theorem transport_one : transport (1 : PrimeFieldRef p) = 1 := by
  simpa only [Nat.cast_one] using transport_literal (p := p) 1

private theorem transport_eq_zero (x : PrimeFieldRef p) : transport x = 0 ↔ x = 0 := by
  rw [← transport_zero (p := p)]
  exact ⟨fun eq => transport_injective (p := p) eq, fun eq => congrArg transport eq⟩

/-- `transport` preserves addition. -/
theorem transport_add (a b : PrimeFieldRef p) :
    transport (a + b) = transport a + transport b := by
  change transport (PrimeFieldRef.add a b) = _
  simp only [transport, PrimeFieldRef.toNat_add, ZMod.natCast_mod, Nat.cast_add]

/-- `transport` preserves multiplication. -/
theorem transport_mul (a b : PrimeFieldRef p) :
    transport (a * b) = transport a * transport b := by
  change transport (PrimeFieldRef.mul a b) = _
  simp only [transport, PrimeFieldRef.toNat_mul, ZMod.natCast_mod, Nat.cast_mul]

/-- `transport` preserves subtraction. -/
theorem transport_sub (a b : PrimeFieldRef p) :
    transport (a - b) = transport a - transport b := by
  change transport (PrimeFieldRef.sub a b) = _
  have smaller := b.toNat_lt
  have subOk : b.toNat ≤ a.toNat + p := by omega
  simp only [transport, PrimeFieldRef.toNat_sub, ZMod.natCast_mod, Nat.cast_sub subOk,
    Nat.cast_add, ZMod.natCast_self, add_zero]

/-- For a prime modulus, `transport` sends `inv0` to the field inverse, with zero to zero. -/
theorem transport_inv0 [hp : Fact p.Prime] (x : PrimeFieldRef p) :
    transport (PrimeFieldRef.inv0 x) = (transport x)⁻¹ := by
  by_cases zero : x = 0
  · subst x
    change transport (PrimeFieldRef.inv0 (PrimeFieldRef.zero : PrimeFieldRef p)) = _
    rw [PrimeFieldRef.inv0_zero]
    change transport (0 : PrimeFieldRef p) = (transport (0 : PrimeFieldRef p))⁻¹
    rw [transport_zero, inv_zero]
  · have natNonzero : x.toNat ≠ 0 := by
      intro eq
      exact zero (PrimeFieldRef.ext (eq.trans (PrimeFieldRef.toNat_zero (p := p)).symm))
    have coprime : Nat.gcd x.toNat p = 1 :=
      (Nat.coprime_of_lt_prime natNonzero x.toNat_lt hp.out).symm
    have mulEq := congrArg (transport (p := p)) (PrimeFieldRef.mul_inv0_of_gcd_one x coprime)
    change transport (x * PrimeFieldRef.inv0 x) = transport (1 : PrimeFieldRef p) at mulEq
    rw [transport_mul, transport_one] at mulEq
    have targetNonzero : transport x ≠ 0 := fun h => zero ((transport_eq_zero x).mp h)
    exact mul_left_cancel₀ targetNonzero (mulEq.trans (mul_inv_cancel₀ targetNonzero).symm)

open STFSpec.Curve

private def mapProj (x : Proj (PrimeFieldRef p)) : Proj (ZMod p) :=
  ⟨transport x.x,transport x.y,transport x.z⟩

private def mapAffine : Affine (PrimeFieldRef p) → Affine (ZMod p)
  | .infinity => .infinity
  | .point x y => .point (transport x) (transport y)

private theorem mapAffine_injective : Function.Injective (mapAffine (p := p)) := by
  intro a b same
  cases a <;> cases b <;> simp only [mapAffine] at same
  · rfl
  · cases same
  · cases same
  · obtain ⟨sameX,sameY⟩ := Affine.point.inj same
    rw [transport_injective (p := p) sameX,transport_injective (p := p) sameY]

private theorem toAffine_transport [Fact p.Prime] (x : Proj (PrimeFieldRef p)) :
    mapAffine (x.toAffine PrimeFieldRef.inv0) = (mapProj x).toAffine (fun z => z⁻¹) := by
  rw [Proj.toAffine_eq, Proj.toAffine_eq]
  by_cases zero : x.z = 0
  · simp [mapProj, transport_eq_zero, zero, mapAffine]
  · simp [mapProj, transport_eq_zero, zero, mapAffine, transport_mul, transport_inv0]

/-- Two raw points have equal normal forms exactly when their residue images do. -/
theorem normalized_eq_iff [Fact p.Prime] (a b : Proj (PrimeFieldRef p)) :
    a.toAffine PrimeFieldRef.inv0 = b.toAffine PrimeFieldRef.inv0 ↔
      (mapProj a).toAffine (fun z => z⁻¹) = (mapProj b).toAffine (fun z => z⁻¹) := by
  rw [← toAffine_transport, ← toAffine_transport]
  exact ⟨fun h => congrArg mapAffine h, fun h => mapAffine_injective h⟩

section Controls

private local instance : FieldModulus 15 := ⟨by decide, none⟩
private local instance : FieldModulus 17 := ⟨by decide, some 0⟩

#guard (transport ((3 : PrimeFieldRef 15) - 7)).val == 11
#guard (transport ((7 : PrimeFieldRef 15) + 10)).val == 2
#guard (transport ((7 : PrimeFieldRef 15) * 10)).val == 10
#guard (transport (PrimeFieldRef.ofNat (p := 15) 31)).val == 1
#guard (transport (PrimeFieldRef.inv0 (3 : PrimeFieldRef 17))).val == 6
#guard (transport (PrimeFieldRef.inv0 (0 : PrimeFieldRef 17))).val == 0
#guard match (mapProj (⟨2,3,4⟩ : Proj (PrimeFieldRef 17))).toAffine (fun z => z⁻¹) with
  | .point x y => x.val == 9 && y.val == 5
  | .infinity => false
#guard match (mapProj (⟨11,7,0⟩ : Proj (PrimeFieldRef 17))).toAffine (fun z => z⁻¹) with
  | .point .. => false
  | .infinity => true

end Controls


end Prime

namespace Quadratic

open STFSpec.Curve STFSpec.Field

private local instance : Fact Bls12381.q.Prime := ⟨Bls12381.q_prime⟩

private abbrev K := ZMod Bls12381.q

private local instance : Fact (¬ IsSquare (-1 : K)) := ⟨by
  intro square
  have h := (ZMod.exists_sq_eq_neg_one_iff (p := Bls12381.q)).mp square
  exact h (by decide)⟩

private abbrev T := QuadraticAlgebra K (-1) 0

private theorem target_field : Nonempty (Field T) := ⟨inferInstance⟩

private theorem norm_formula (z : T) : z.norm = z.re*z.re + z.im*z.im := by
  simp [QuadraticAlgebra.norm_def]

/-- The inverse in the quadratic extension, written with the norm `re² + im²`. -/
theorem inv_formula (z : T) :
    z⁻¹ = (⟨z.re*(z.re*z.re+z.im*z.im)⁻¹, -z.im*(z.re*z.re+z.im*z.im)⁻¹⟩ : T) := by
  ext <;> simp [QuadraticAlgebra.inv_def,norm_formula,mul_comm]

private theorem norm_zero_iff (z : T) : z.re*z.re + z.im*z.im = 0 ↔ z = 0 := by
  rw [← norm_formula,QuadraticAlgebra.norm_eq_zero_iff_eq_zero]

/-- The BLS12-381 G2 twist `y² = x³ + 4(1 + i)` over the quadratic extension. -/
def twist : Weierstrass T := ⟨0,⟨4,4⟩⟩

/-- The twist is nonsingular. -/
theorem twist_discriminant : (toMathlib twist).Δ ≠ 0 := by
  have coefficient : (⟨4,4⟩ : T) ≠ 0 := by decide
  have factor : (-432 : T) ≠ 0 := by decide
  have disc : (toMathlib twist).Δ = (-432 : T) * (⟨4,4⟩ : T)^2 := by
    simp only [toMathlib,twist,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [disc]
  exact mul_ne_zero factor (pow_ne_zero _ coefficient)


end Quadratic

namespace Projective

open STFSpec.Curve

variable {R S : Type}
variable [OfNat R 0] [OfNat R 1] [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 8]
variable [OfNat S 0] [OfNat S 1] [OfNat S 2] [OfNat S 3] [OfNat S 4] [OfNat S 8]
variable [Add R] [Sub R] [Mul R] [Add S] [Sub S] [Mul S]

/-- An injective coordinate map that preserves the literals and operations of the point
formulas. -/
structure Compat (f : R → S) : Prop where
  injective : Function.Injective f
  zero : f 0 = 0
  one : f 1 = 1
  two : f 2 = 2
  three : f 3 = 3
  four : f 4 = 4
  eight : f 8 = 8
  add : ∀ a b, f (a+b) = f a+f b
  sub : ∀ a b, f (a-b) = f a-f b
  mul : ∀ a b, f (a*b) = f a*f b

/-- Apply a coordinate map to each projective coordinate. -/
def mapPoint (f : R → S) (p : Proj R) : Proj S := ⟨f p.x,f p.y,f p.z⟩
/-- Apply a coordinate map to both curve coefficients. -/
def mapCurve (f : R → S) (curve : Weierstrass R) : Weierstrass S := ⟨f curve.a,f curve.b⟩

/-- A compatible map sends canonical infinity to canonical infinity. -/
theorem map_infinity (f : R → S) (h : Compat f) :
    mapPoint f Proj.infinity = Proj.infinity := by simp only [mapPoint,Proj.infinity,h.zero,h.one]

private theorem map_double (f : R → S) (h : Compat f) (curve : Weierstrass R) (p : Proj R) :
    mapPoint f (Proj.double curve p) = Proj.double (mapCurve f curve) (mapPoint f p) := by
  simp only [Proj.double_eq,mapPoint,mapCurve,h.add,h.sub,h.mul,h.two,h.three,h.four,h.eight]

variable [DecidableEq R] [DecidableEq S]

/-- A compatible map commutes with raw projective addition. -/
theorem map_add (f : R → S) (h : Compat f) (curve : Weierstrass R) (l r : Proj R) :
    mapPoint f (Proj.add curve l r) =
      Proj.add (mapCurve f curve) (mapPoint f l) (mapPoint f r) := by
  have rz : f r.z = 0 ↔ r.z = 0 := by rw [← h.zero,h.injective.eq_iff]
  have lz : f l.z = 0 ↔ l.z = 0 := by rw [← h.zero,h.injective.eq_iff]
  have xe : f r.x * f l.z = f l.x * f r.z ↔ r.x * l.z = l.x * r.z := by
    rw [← h.mul r.x l.z,← h.mul l.x r.z,h.injective.eq_iff]
  have ye : f r.y * f l.z = f l.y * f r.z ↔ r.y * l.z = l.y * r.z := by
    rw [← h.mul r.y l.z,← h.mul l.y r.z,h.injective.eq_iff]
  by_cases r0 : r.z = 0
  · simp only [Proj.add_eq,mapPoint,r0,h.zero,ite_true]
  by_cases l0 : l.z = 0
  · simp only [Proj.add_eq,mapPoint,rz,r0,l0,h.zero,ite_false,ite_true]
  by_cases ex : r.x * l.z = l.x * r.z
  · by_cases ey : r.y * l.z = l.y * r.z
    · have hDouble := map_double f h curve l
      simp only [Proj.add_eq,mapPoint,rz,lz,xe,ye,r0,l0,ex,ey,ite_false,ite_true]
      exact hDouble
    · simp only [Proj.add_eq,mapPoint,rz,lz,xe,ye,r0,l0,ex,ey,ite_false,ite_true,Proj.infinity,
        h.zero,h.one]
  · simp only [Proj.add_eq,mapPoint,mapCurve,rz,lz,xe,r0,l0,ex,ite_false,h.sub,h.mul,h.two]

/-- A compatible map keeps the on-curve test result. -/
theorem map_onCurve (f : R → S) (h : Compat f) (curve : Weierstrass R) (p : Proj R) :
    Proj.isOnCurve (mapCurve f curve) (mapPoint f p) = Proj.isOnCurve curve p := by
  have ze : f p.z = 0 ↔ p.z = 0 := by rw [← h.zero,h.injective.eq_iff]
  have equation : f p.y * f p.y * f p.z =
      f p.x * f p.x * f p.x + f curve.a * f p.x * (f p.z * f p.z) +
        f curve.b * (f p.z * f p.z * f p.z) ↔
    p.y * p.y * p.z = p.x * p.x * p.x + curve.a * p.x * (p.z * p.z) +
      curve.b * (p.z * p.z * p.z) := by
    rw [← h.injective.eq_iff]
    simp only [h.add,h.mul]
  simp only [Proj.isOnCurve_eq,mapPoint,mapCurve,ze,equation]


/-- A compatible map commutes with raw natural scalar multiplication. -/
theorem map_scalar (f : R → S) (h : Compat f) (curve : Weierstrass R) (p : Proj R) (n : Nat) :
    mapPoint f (Proj.mulNat curve p n) = Proj.mulNat (mapCurve f curve) (mapPoint f p) n := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    rw [Proj.mulNat_eq curve p n,Proj.mulNat_eq (mapCurve f curve) (mapPoint f p) n]
    by_cases zero : n = 0
    · simp [zero,map_infinity f h]
    by_cases one : n = 1
    · simp [one]
    simp only [ite_eq_right zero,ite_eq_right one]
    have smaller : n/2 < n := by omega
    have half := ih (n/2) smaller (Proj.double curve p)
    rw [map_double f h] at half
    by_cases even : n % 2 = 0
    · simp only [ite_eq_left even]
      exact half
    · simp only [ite_eq_right even,map_add f h,half]

/-- A compatible map keeps the raw subgroup test result. -/
theorem map_subgroup (f : R → S) (h : Compat f) (curve : Weierstrass R) (p : Proj R) (n : Nat) :
    Proj.inSubgroup (mapCurve f curve) n (mapPoint f p) = Proj.inSubgroup curve n p := by
  unfold Proj.inSubgroup
  rw [← map_scalar f h]
  simp only [Proj.isInfinity,mapPoint,← h.zero,h.injective.eq_iff]


end Projective

namespace G2

open STFSpec.Curve STFSpec.Field


private local instance : Fact Bls12381.q.Prime := ⟨Bls12381.q_prime⟩

private abbrev K := ZMod Bls12381.q

private local instance : Fact (¬ IsSquare (-1 : K)) := ⟨by
  intro square
  have h := (ZMod.exists_sq_eq_neg_one_iff (p := Bls12381.q)).mp square
  exact h (by decide)⟩

private abbrev T := QuadraticAlgebra K (-1) 0

private local instance : FieldModulus Bls12381.q where
  one_lt := by decide
  sqrtExp? := none

private abbrev Fq := PrimeFieldRef Bls12381.q
private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩
private local instance : QuadNonResidue Fq := ⟨-1⟩
private abbrev Fq2 := Fp2 Fq
private local instance (n : Nat) : OfNat Fq2 n := ⟨⟨PrimeFieldRef.ofNat n,0⟩⟩
private local instance : Add Fq2 := ⟨Fp2.add⟩
private local instance : Sub Fq2 := ⟨Fp2.sub⟩
private local instance : Mul Fq2 := ⟨Fp2.mul⟩
private theorem rawEq (a b : Fq2) : a = b ↔ a.c0 = b.c0 ∧ a.c1 = b.c1 := by cases a; cases b; simp
private local instance : DecidableEq Fq2 := fun a b =>
  decidable_of_iff (a.c0=b.c0 ∧ a.c1=b.c1) (rawEq a b).symm

private def invFq2 (value : Fq2) : Fq2 :=
  let denominator := value.c0 * value.c0 + value.c1 * value.c1
  let inverse := PrimeFieldRef.inv0 denominator
  ⟨value.c0 * inverse, (-value.c1) * inverse⟩

private def coef (a : Fq) : K := (Prime.transport) a
/-- Map a reference `Fp2` element to the Mathlib quadratic extension, coefficient by
coefficient. -/
def map (a : Fq2) : T := ⟨coef a.c0,coef a.c1⟩

private theorem coef_neg (a : Fq) : coef (-a) = -coef a := by
  have cut : a.toNat ≤ Bls12381.q := Nat.le_of_lt a.toNat_lt
  change ((PrimeFieldRef.neg a).toNat : K) = -(a.toNat : K)
  simp only [PrimeFieldRef.toNat_neg,ZMod.natCast_mod,Nat.cast_sub cut,ZMod.natCast_self,zero_sub]

private theorem map_inj : Function.Injective map := by
  intro a b same
  apply (rawEq _ _).mpr
  exact ⟨(Prime.transport_injective) (congrArg QuadraticAlgebra.re same),
    (Prime.transport_injective) (congrArg QuadraticAlgebra.im same)⟩

private theorem map_lit (n : Nat) : map (OfNat.ofNat n : Fq2) = (n : T) := by
  apply QuadraticAlgebra.ext
  · change coef (PrimeFieldRef.ofNat n) = _
    rw [QuadraticAlgebra.re_natCast]
    exact (Prime.transport_ofNat) n
  · change coef (0 : Fq) = _
    rw [QuadraticAlgebra.im_natCast]
    exact (Prime.transport_zero)

private theorem map_add (a b : Fq2) : map (a+b) = map a + map b := by
  apply QuadraticAlgebra.ext
  · change coef (a.c0+b.c0) = coef a.c0 + coef b.c0
    exact (Prime.transport_add) _ _
  · change coef (a.c1+b.c1) = coef a.c1 + coef b.c1
    exact (Prime.transport_add) _ _

private theorem map_sub (a b : Fq2) : map (a-b) = map a - map b := by
  apply QuadraticAlgebra.ext
  · change coef (a.c0-b.c0) = coef a.c0 - coef b.c0
    exact (Prime.transport_sub) _ _
  · change coef (a.c1-b.c1) = coef a.c1 - coef b.c1
    exact (Prime.transport_sub) _ _

private theorem coef_add (a b : Fq) : coef (a+b) = coef a + coef b := (Prime.transport_add) a b
private theorem coef_mul (a b : Fq) : coef (a*b) = coef a * coef b := (Prime.transport_mul) a b
private theorem coef_inv (a : Fq) : coef (PrimeFieldRef.inv0 a) = (coef a)⁻¹ :=
  (Prime.transport_inv0) a
private theorem coef_one : coef (1 : Fq) = 1 := (Prime.transport_one)

private theorem map_mul (a b : Fq2) : map (a*b) = map a * map b := by
  apply QuadraticAlgebra.ext
  · change coef (a.c0*b.c0+(-1)*(a.c1*b.c1)) = coef a.c0*coef b.c0 + (-1)*coef a.c1*coef b.c1
    simp only [coef_add,coef_mul,coef_neg,coef_one,mul_assoc]
  · change coef (a.c0*b.c1+a.c1*b.c0) =
      coef a.c0*coef b.c1+coef a.c1*coef b.c0+0*coef a.c1*coef b.c1
    simp only [coef_add,coef_mul,zero_mul,add_zero]

private theorem map_zero : map (0:Fq2) = 0 := by simpa using map_lit 0

/-- The `Fp2` coordinate map is compatible with the point formulas. -/
theorem compat : (Projective.Compat) map :=
  (Projective.Compat.mk) map_inj map_zero (by simpa using map_lit 1) (by simpa using map_lit 2)
    (by simpa using map_lit 3) (by simpa using map_lit 4) (by simpa using map_lit 8)
    map_add map_sub map_mul

private theorem map_inv (a : Fq2) : map ((invFq2) a) = (map a)⁻¹ := by
  rw [Quadratic.inv_formula]
  apply QuadraticAlgebra.ext
  · change coef (a.c0 * PrimeFieldRef.inv0 (a.c0*a.c0+a.c1*a.c1)) =
      coef a.c0 * (coef a.c0*coef a.c0+coef a.c1*coef a.c1)⁻¹
    simp only [coef_mul,coef_add,coef_inv]
  · change coef ((-a.c1) * PrimeFieldRef.inv0 (a.c0*a.c0+a.c1*a.c1)) =
      (-coef a.c1) * (coef a.c0*coef a.c0+coef a.c1*coef a.c1)⁻¹
    simp only [coef_mul,coef_add,coef_inv,coef_neg]

private def mapAff : Affine Fq2 → Affine T
  | .infinity => .infinity
  | .point x y => .point (map x) (map y)

/-- The `Fp2` coordinate map commutes with affine normalization. -/
theorem map_normalized (p : Proj Fq2) :
    mapAff (Proj.toAffine (invFq2) p) =
      Proj.toAffine (fun z => z⁻¹) ((Projective.mapPoint) map p) := by
  have zero : map p.z = 0 ↔ p.z = 0 := by rw [← map_zero,map_inj.eq_iff]
  rw [Proj.toAffine_eq,Proj.toAffine_eq]
  change mapAff (if p.z = 0 then .infinity else .point (p.x*(invFq2) p.z) (p.y*(invFq2) p.z)) =
    if map p.z = 0 then .infinity else .point (map p.x*(map p.z)⁻¹) (map p.y*(map p.z)⁻¹)
  by_cases atInf : p.z = 0
  · simp [atInf,mapAff,map_zero]
  · simp [zero,atInf,mapAff,map_mul,map_inv]

/-- Distinct affine `Fp2` points have distinct images. -/
theorem mapAff_inj : Function.Injective mapAff := by
  intro a b same
  cases a <;> cases b <;> simp [mapAff,map_inj.eq_iff] at same ⊢
  exact same


end G2

end STFSpecMathlib.Internal.MsmTransport
