/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Precompiles.BlsAdd
import STFSpecMathlib.Curve.Internal.MsmCoordinates
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination

/-!
# Paid G1 subgroup agreement

On the curve, the beta image agrees with the negative BLS parameter squared
multiple exactly when the subgroup order kills the point. Interpret the
projective cross products through the affine model. A certified generator
and a curve cardinality bound suffice, without counting all curve points.
This proof does not give a new raw-point operation.

Library `EthPrecompilesMathlib`.
Spec guidance: `STFSpec/informal/modules/EthPrecompilesMathlib.md`.
-/

namespace STFSpec.Curve.Proj

variable {F : Type} [Field F] [DecidableEq F]

private abbrev observeGroup {curve : Weierstrass F} :
    (toMathlib curve).toAffine.Point → Affine F :=
  Internal.affineCoordinates curve

omit [DecidableEq F] in
private theorem observeGroup_injective (curve : Weierstrass F) :
    Function.Injective (observeGroup (curve := curve)) := by
  intro a b same
  cases a <;> cases b <;> simp_all [observeGroup, Internal.affineCoordinates]

private theorem observeGroup_toPoint (point : Proj F) (curve : Weierstrass F)
    (disc : (toMathlib curve).Δ ≠ 0) (valid : isOnCurve curve point = true) :
    observeGroup (point.toPoint curve disc valid) = point.toAffine Inv.inv :=
  Internal.affineCoordinates_toPoint curve disc point valid

private theorem observation_mulNat_valid (curve : Weierstrass F)
    (disc : (toMathlib curve).Δ ≠ 0) (p : Proj F) (valid : isOnCurve curve p = true)
    (n : Nat) : Proj.isOnCurve curve (Proj.mulNat curve p n) = true :=
  (Internal.msmObservation curve disc).2.1 p valid n

end STFSpec.Curve.Proj

namespace STFSpecMathlib.Internal.BlsG1Subgroup.Generator
open STFSpec.Curve STFSpec.Field

set_option maxRecDepth 8192

private local instance : FieldModulus Bls12381.q where
  one_lt := by decide
  sqrtExp? := none
private abbrev Fq := PrimeFieldRef Bls12381.q
private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩

private def curve : Weierstrass Fq := ⟨0,4⟩
/-- Join two 192-bit halves of a coordinate. -/
private def join192 (high low : Nat) : Nat := high * 2 ^ 192 + low
/-- The affine x-coordinate of the standard G1 generator. -/
private def gxNat : Nat := join192 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905
  0xa14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
/-- The affine y-coordinate of the standard G1 generator. -/
private def gyNat : Nat := join192 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af6
  0x00db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1
private def generator : Proj Fq :=
  ⟨PrimeFieldRef.ofNat gxNat, PrimeFieldRef.ofNat gyNat, 1⟩
private def absX : Nat := 0xd201000000010000
private def beta : Fq :=
  0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe

private theorem generator_onCurve : Proj.isOnCurve curve generator = true := by decide
private theorem generator_z : generator.z ≠ 0 := by decide
private theorem beta_order : beta * beta * beta = 1 ∧ beta ≠ 1 := by decide

private def fuelMul : Nat → Proj Fq → Nat → Proj Fq
  | 0, _, _ => Proj.infinity
  | fuel + 1, p, n =>
    if n = 0 then Proj.infinity else
    if n = 1 then p else
      let half := fuelMul fuel (Proj.double curve p) (n/2)
      if n % 2 = 0 then half else Proj.add curve half p

private theorem fuelMul_eq (fuel : Nat) (point : Proj Fq) (n : Nat) (covered : n < 2 ^ fuel) :
    fuelMul fuel point n = Proj.mulNat curve point n := by
  induction fuel generalizing point n with
  | zero =>
    have zero : n = 0 := by simpa using covered
    subst n
    rw [fuelMul,Proj.mulNat_eq]
    rfl
  | succ fuel ih =>
    rw [fuelMul,Proj.mulNat_eq]
    by_cases zero : n = 0
    · simp [zero]
    · by_cases one : n = 1
      · simp [one]
      · rw [ite_eq_right zero,ite_eq_right one,ite_eq_right zero,ite_eq_right one,ih]
        rw [Nat.pow_succ] at covered
        omega

private theorem generator_order_annihilates :
    (Proj.mulNat curve generator Bls12381.r).z = 0 := by
  rw [← fuelMul_eq 256 generator Bls12381.r (by decide)]
  decide

private def generatorEigenpoint := (Proj.mulNat curve generator (absX^2)).neg

private theorem generator_eigen_cross :
    generatorEigenpoint.z ≠ 0 ∧
      (beta * generator.x) * generatorEigenpoint.z = generatorEigenpoint.x ∧
      generator.y * generatorEigenpoint.z = generatorEigenpoint.y := by
  unfold generatorEigenpoint
  rw [← fuelMul_eq 128 generator (absX^2) (by decide)]
  decide

end STFSpecMathlib.Internal.BlsG1Subgroup.Generator

namespace STFSpecMathlib.Internal.BlsG1Subgroup.Coordinates
open STFSpec.Curve

private def same {F : Type} [OfNat F 0] [DecidableEq F] [Mul F] (p q : Proj F) : Bool :=
  if p.z = 0 then decide (q.z = 0)
  else if q.z = 0 then false
  else decide (p.x*q.z=q.x*p.z ∧ p.y*q.z=q.y*p.z)

private theorem ratio_eq {F : Type} [Field F] (a b c d : F) (nzB : b ≠ 0) (nzD : d ≠ 0) :
    a * b⁻¹ = c * d⁻¹ ↔ a*d=c*b := by
  simp only [← div_eq_mul_inv]
  exact div_eq_div_iff nzB nzD

private theorem complete {F : Type} [Field F] [DecidableEq F] (p q : Proj F) :
    same p q = true ↔ p.toAffine Inv.inv = q.toAffine Inv.inv := by
  by_cases pInf : p.z=0 <;> by_cases qInf : q.z=0
  · simp [same,Proj.toAffine_eq,pInf,qInf]
  · simp [same,Proj.toAffine_eq,pInf,qInf]
  · simp [same,Proj.toAffine_eq,pInf,qInf]
  · simp [same,Proj.toAffine_eq,pInf,qInf,ratio_eq _ _ _ _ pInf qInf]

private theorem map_same {R F : Type} [OfNat R 0] [DecidableEq R] [Mul R]
    [OfNat F 0] [DecidableEq F] [Mul F] (f : R → F) (inj : Function.Injective f)
    (mapZero : f 0 = 0) (mapMul : ∀ a b, f (a*b) = f a * f b) (p q : Proj R) :
    same (⟨f p.x,f p.y,f p.z⟩ : Proj F) ⟨f q.x,f q.y,f q.z⟩ = same p q := by
  have pZero : f p.z = 0 ↔ p.z=0 := by rw [← mapZero,inj.eq_iff]
  have qZero : f q.z = 0 ↔ q.z=0 := by rw [← mapZero,inj.eq_iff]
  have pair (a b c d : R) : f a * f b = f c * f d ↔ a*b=c*d := by rw [← mapMul,← mapMul,inj.eq_iff]
  simp only [same,pZero,qZero,pair]

end STFSpecMathlib.Internal.BlsG1Subgroup.Coordinates

namespace STFSpecMathlib.Internal.BlsG1Subgroup.FiniteGroup

private def x : Nat := 0xd201000000010000
private def r : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
private def q : Nat := STFSpec.Field.Bls12381.q

private theorem scalar_split : r + x^2 = (x^2)*(x^2) + 1 := by decide
private theorem small_curve_bound : 2*q+1 < r*r := by decide

private theorem sound_of_cyclotomic {A : Type} [AddCommGroup A] (phi : A →+ A) (point : A)
    (cyclotomic : phi (phi point) + phi point + point = 0)
    (selected : phi point = -((x^2) • point)) : r • point = 0 := by
  have second : phi (phi point) = ((x^2)*(x^2)) • point := by
    calc
      phi (phi point) = phi (-((x^2) • point)) := congrArg phi selected
      _ = -((x^2) • phi point) := by rw [map_neg,map_nsmul]
      _ = -((x^2) • -((x^2) • point)) := by rw [selected]
      _ = ((x^2)*(x^2)) • point := by rw [neg_nsmul,neg_neg,← mul_nsmul]
  rw [second, selected] at cyclotomic
  calc
    r • point = ((r + x^2) • point) - (x^2) • point := by rw [add_nsmul,add_sub_cancel_right]
    _ = ((((x^2)*(x^2)) + 1) • point) - (x^2) • point := by rw [scalar_split]
    _ = ((x^2)*(x^2)) • point + -((x^2) • point) + point := by
      rw [add_nsmul,one_nsmul,sub_eq_add_neg,add_right_comm]
    _ = 0 := cyclotomic

private theorem torsion_generated_of_card_lt {A : Type} [AddCommGroup A] [Finite A]
    (prime : Nat.Prime r) (point gen : A) (card : Nat.card A < r*r)
    (genOrder : addOrderOf gen = r) (torsion : r • point = 0) :
    point ∈ AddSubgroup.zmultiples gen := by
  let H := AddSubgroup.zmultiples gen
  let : Fintype A := Fintype.ofFinite A
  have cardH : Nat.card H = r := by
    change Nat.card (AddSubgroup.zmultiples gen) = r
    rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples, genOrder]
  have product := H.card_mul_index
  rw [cardH,H.index_eq_card] at product
  have cardQ : Nat.card (A ⧸ H) < r := by
    have bound : r * Nat.card (A ⧸ H) < r*r := product ▸ card
    exact Nat.lt_of_mul_lt_mul_left bound
  let project := QuotientAddGroup.mk' H
  have killsR : r • project point = 0 := by
    rw [← map_nsmul,torsion,map_zero]
  have divides := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killsR
  have one : addOrderOf (project point) = 1 := by
    rcases (Nat.dvd_prime prime).mp divides with one | full
    · exact one
    · have h : r ≤ Nat.card (A ⧸ H) := by
        have multiple := addOrderOf_dvd_natCard (project point)
        rw [full] at multiple
        exact Nat.le_of_dvd Nat.card_pos multiple
      exact (Nat.not_le_of_lt cardQ h).elim
  have zero : project point = 0 := by
    have killed : addOrderOf (project point) • project point = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
    simpa only [one,one_nsmul] using killed
  exact (QuotientAddGroup.eq_zero_iff point).mp zero

private theorem subgroup_exact_of_curve_bound {A : Type} [AddCommGroup A] [Finite A]
    (phi : A →+ A) (point gen : A) (prime : Nat.Prime r)
    (card : Nat.card A ≤ 2*q+1) (genOrder : addOrderOf gen = r)
    (cyclotomic : phi (phi point) + phi point + point = 0)
    (genImage : phi gen = -((x^2) • gen)) :
    (phi point = -((x^2) • point)) ↔ r • point = 0 := by
  refine ⟨sound_of_cyclotomic phi point cyclotomic, ?_⟩
  intro torsion
  have member := torsion_generated_of_card_lt prime point gen
    (Nat.lt_of_le_of_lt card small_curve_bound) genOrder torsion
  obtain ⟨z,zEq⟩ := AddSubgroup.mem_zmultiples_iff.mp member
  rw [← zEq, map_zsmul, genImage]
  simp only [← natCast_zsmul, zsmul_neg]
  exact congrArg Neg.neg (zsmul_comm gen (↑(x^2) : ℤ) z)

end STFSpecMathlib.Internal.BlsG1Subgroup.FiniteGroup

namespace STFSpecMathlib.Internal.BlsG1Subgroup.Cardinality

open STFSpec.Curve STFSpec.Field

variable {F : Type} [Field F]

private noncomputable def chosenRoot (b x : F) : F := by
  classical
  exact if h : ∃ y : F, y ^ 2 = x ^ 3 + b then Classical.choose h else 0

private theorem chosenRoot_eq (b x : F) (h : ∃ y : F, y ^ 2 = x ^ 3 + b) :
    chosenRoot b x ^ 2 = x ^ 3 + b := by
  classical
  unfold chosenRoot
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private noncomputable def tag (b x y : F) : Bool := by
  classical
  exact if y = chosenRoot b x then true else false

private theorem eq_of_tag {b x y y' : F} (hy : y ^ 2 = x ^ 3 + b)
    (hy' : y' ^ 2 = x ^ 3 + b) (same : tag b x y = tag b x y') : y = y' := by
  have rootEq := chosenRoot_eq b x ⟨y, hy⟩
  have choices := sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans rootEq.symm)
  have choices' := sq_eq_sq_iff_eq_or_eq_neg.mp (hy'.trans rootEq.symm)
  by_cases a : y = chosenRoot b x
  · by_cases s : y' = chosenRoot b x
    · exact a.trans s.symm
    · simp [tag, a, s] at same
  · by_cases s : y' = chosenRoot b x
    · simp [tag, a, s] at same
    · exact (choices.resolve_left a).trans (choices'.resolve_left s).symm

private noncomputable def key {W : WeierstrassCurve.Affine F} (b : F)
    (p : W.Point) : Option (F × Bool) :=
  match p with
  | .zero => none
  | .some x y _ => some (x, tag b x y)

private theorem key_injective {W : WeierstrassCurve.Affine F} (b : F)
    (equation : ∀ {x y}, W.Nonsingular x y → y ^ 2 = x ^ 3 + b) :
    Function.Injective (key (W := W) b) := by
  intro p q eq
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | some x y h => simp [key] at eq
  | some x y h =>
    cases q with
    | zero => simp [key] at eq
    | some x' y' h' =>
      change some (x, tag b x y) = some (x', tag b x' y') at eq
      have k := Option.some.inj eq
      have xx := congrArg Prod.fst k
      dsimp only at xx
      subst x'
      have yy := eq_of_tag (equation h) (equation h') (congrArg Prod.snd k)
      subst y'
      rfl

private theorem shortEquation (b : F) {x y : F}
    (h : (toMathlib (⟨0, b⟩ : Weierstrass F)).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + b := by
  simpa [toMathlib, WeierstrassCurve.toAffine] using
    ((toMathlib (⟨0, b⟩ : Weierstrass F)).toAffine.equation_iff x y).mp h.1

private theorem point_finite [Finite F] (b : F) :
    Finite (toMathlib (⟨0, b⟩ : Weierstrass F)).toAffine.Point :=
  Finite.of_injective _ (key_injective b (shortEquation b))

private theorem point_card_bound [Finite F] (b : F) :
    Nat.card (toMathlib (⟨0, b⟩ : Weierstrass F)).toAffine.Point ≤ 2 * Nat.card F + 1 := by
  have bound := Nat.card_le_card_of_injective _ (key_injective b (shortEquation b))
  have boolCard : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Finite.card_option, Nat.card_prod, boolCard, Nat.mul_comm] at bound
  exact bound

private local instance : Fact Bls12381.q.Prime := ⟨Bls12381.q_prime⟩

private theorem blsG1_finite :
    Finite (toMathlib (⟨0, 4⟩ : Weierstrass (ZMod Bls12381.q))).toAffine.Point :=
  point_finite 4

private theorem blsG1_card_bound :
    Nat.card (toMathlib (⟨0, 4⟩ : Weierstrass (ZMod Bls12381.q))).toAffine.Point ≤
      2 * Bls12381.q + 1 := by
  simpa only [Nat.card_zmod] using point_card_bound (4 : ZMod Bls12381.q)

end STFSpecMathlib.Internal.BlsG1Subgroup.Cardinality

namespace STFSpecMathlib.Internal.BlsG1Subgroup.Endomorphism
open WeierstrassCurve Affine

variable {F : Type} [Field F]

private def curve (b : F) : WeierstrassCurve.Affine F := ⟨0,0,0,0,b⟩

private theorem equation (b x y : F) : (curve b).Equation x y ↔ y^2 = x^3+b := by
  simp [Affine.equation_iff,curve]

private theorem negY (b x y : F) : (curve b).negY x y = -y := by simp [Affine.negY,curve]
private theorem addX (b x y l : F) : (curve b).addX x y l = l^2-x-y := by simp [Affine.addX,curve]
private theorem addY (b x y Y l : F) : (curve b).addY x y Y l = -(l*(l^2-x-y-x)+Y) := by
  simp only [Affine.addY,Affine.negAddY,negY,addX]

private theorem scaledNonsingular (b β x y : F) (cube : β^3=1) (disc : (curve b).Δ ≠ 0)
    (valid : (curve b).Nonsingular x y) : (curve b).Nonsingular (β*x) y := by
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero disc,equation,mul_pow,cube,one_mul]
  exact (equation b x y).mp valid.1

private def act (b β : F) (cube : β^3=1) (disc : (curve b).Δ ≠ 0) :
    (curve b).Point → (curve b).Point
  | .zero => .zero
  | .some x y valid => .some (β*x) y (scaledNonsingular b β x y cube disc valid)

private theorem notOpposite (b y : F) (valid : (curve b).Nonsingular 0 y) : y ≠ -y := by
  have h := ((curve b).nonsingular_iff 0 y).mp valid
  simpa [curve] using h.2

variable [DecidableEq F]

private theorem cyclotomic (b β : F) (cube : β^3=1)
    (sum : β^2+β+1=0) (βone : β≠1) (disc : (curve b).Δ ≠ 0)
    (P : (curve b).Point) :
    act b β cube disc (act b β cube disc P) + act b β cube disc P + P = 0 := by
  cases P with
  | zero => rfl
  | some x y valid =>
    simp only [act]
    have distinct (nz : x ≠ 0) : β*(β*x) ≠ β*x := by
      have nzβ : β≠0 := by intro z; simp [z] at cube
      intro h
      exact βone (mul_right_cancel₀ (mul_ne_zero nzβ nz) (by simpa using h))
    have slope : (curve b).slope (β*(β*x)) (β*x) y y = 0 := by
      by_cases zero : x=0
      · subst x
        simp [curve,Affine.slope]
      · rw [Affine.slope_of_X_ne (distinct zero),sub_self,zero_div]
    have noOpposite : ¬(β*(β*x) = β*x ∧ y = (curve b).negY (β*x) y) := by
      intro h
      by_cases zx : x=0
      · subst x
        exact notOpposite b y valid (by simpa only [negY] using h.2)
      · exact distinct zx h.1
    rw [Point.add_some noOpposite]
    have sameX : (curve b).addX (β*(β*x)) (β*x) 0 = x := by
      rw [addX]
      linear_combination -x * sum
    have sameY : (curve b).addY (β*(β*x)) (β*x) y 0 = (curve b).negY x y := by
      rw [addY,negY]
      ring
    apply Point.add_of_Y_eq
    · rw [slope,sameX]
    · rw [slope,sameY]

private theorem slope_scale (b β x₁ x₂ y₁ y₂ : F) (cube : β^3=1) :
    (curve b).slope (β*x₁) (β*x₂) y₁ y₂ = β^2 * (curve b).slope x₁ x₂ y₁ y₂ := by
  have nzβ : β ≠ 0 := by intro z; simp [z] at cube
  by_cases same : x₁=x₂
  · subst x₂
    by_cases opposite : y₁ = -y₂
    · have h₁ : y₁ = (curve b).negY x₁ y₂ := by simpa only [negY] using opposite
      have h₂ : y₁ = (curve b).negY (β*x₁) y₂ := by simpa only [negY] using opposite
      rw [Affine.slope_of_Y_eq rfl h₂, Affine.slope_of_Y_eq rfl h₁, mul_zero]
    · have h₁ : y₁ ≠ (curve b).negY x₁ y₂ := by simpa only [negY] using opposite
      have h₂ : y₁ ≠ (curve b).negY (β*x₁) y₂ := by simpa only [negY] using opposite
      rw [Affine.slope_of_Y_ne rfl h₂, Affine.slope_of_Y_ne rfl h₁, negY, negY]
      simp only [curve,zero_mul,mul_zero,add_zero,sub_zero]
      rw [← mul_div_assoc]
      congr 1
      ring
  · have other : β*x₁ ≠ β*x₂ := by
      intro h
      exact same (mul_left_cancel₀ nzβ h)
    rw [Affine.slope_of_X_ne other,Affine.slope_of_X_ne same,← mul_sub]
    have denom := sub_ne_zero.mpr same
    have check : β^2*β=1 := by rw [← pow_succ,cube]
    rw [← mul_div_assoc]
    apply (div_eq_div_iff (mul_ne_zero nzβ denom) denom).mpr
    calc
      (y₁-y₂)*(x₁-x₂) = (β^2*β)*((y₁-y₂)*(x₁-x₂)) := by rw [check,one_mul]
      _ = (β^2*(y₁-y₂))*(β*(x₁-x₂)) := by ring

private theorem sum_x_scale (b β x₁ x₂ y₁ y₂ : F) (cube : β^3=1) :
    (curve b).addX (β*x₁) (β*x₂) ((curve b).slope (β*x₁) (β*x₂) y₁ y₂) =
      β * (curve b).addX x₁ x₂ ((curve b).slope x₁ x₂ y₁ y₂) := by
  rw [addX,addX,slope_scale b β _ _ _ _ cube,mul_pow,← pow_mul]
  norm_num only [Nat.reduceMul]
  have fourth : β^4=β := by rw [pow_succ,cube,one_mul]
  rw [fourth]
  ring

private theorem sum_y_scale (b β x₁ x₂ y₁ y₂ : F) (cube : β^3=1) :
    (curve b).addY (β*x₁) (β*x₂) y₁ ((curve b).slope (β*x₁) (β*x₂) y₁ y₂) =
      (curve b).addY x₁ x₂ y₁ ((curve b).slope x₁ x₂ y₁ y₂) := by
  simp only [Affine.addY,negY,Affine.negAddY]
  rw [sum_x_scale b β _ _ _ _ cube, slope_scale b β _ _ _ _ cube,← mul_sub]
  have check : β^2*β=1 := by rw [← pow_succ,cube]
  congr 2
  calc
    β^2 * (curve b).slope x₁ x₂ y₁ y₂ *
        (β * ((curve b).addX x₁ x₂ ((curve b).slope x₁ x₂ y₁ y₂) - x₁)) =
      (β^2*β) * ((curve b).slope x₁ x₂ y₁ y₂ *
        ((curve b).addX x₁ x₂ ((curve b).slope x₁ x₂ y₁ y₂) - x₁)) := by ring
    _ = _ := by rw [check,one_mul]

private theorem act_add (b β : F) (cube : β^3=1) (disc : (curve b).Δ ≠ 0)
    (P Q : (curve b).Point) :
    act b β cube disc (P+Q) = act b β cube disc P + act b β cube disc Q := by
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have nzβ : β ≠ 0 := by intro z; simp [z] at cube
      have sameX : β*x₁=β*x₂ ↔ x₁=x₂ := ⟨mul_left_cancel₀ nzβ,congrArg (β*·)⟩
      have same : (β*x₁=β*x₂ ∧ y₁=(curve b).negY (β*x₂) y₂) ↔
          (x₁=x₂ ∧ y₁=(curve b).negY x₂ y₂) := by simp only [sameX,negY]
      by_cases opposite : x₁=x₂ ∧ y₁=(curve b).negY x₂ y₂
      · have given := same.mpr opposite
        simp only [Point.add_of_Y_eq opposite.1 opposite.2,act,Point.add_of_Y_eq given.1 given.2]
        rfl
      · rw [Point.add_some opposite]
        simp only [act,Point.add_some (mt same.mp opposite),Point.some.injEq]
        exact ⟨(sum_x_scale b β x₁ x₂ y₁ y₂ cube).symm,(sum_y_scale b β x₁ x₂ y₁ y₂ cube).symm⟩

private def endomorphism (b β : F) (cube : β^3=1) (disc : (curve b).Δ ≠ 0) :
    (curve b).Point →+ (curve b).Point where
  toFun := act b β cube disc
  map_zero' := rfl
  map_add' := act_add b β cube disc

end STFSpecMathlib.Internal.BlsG1Subgroup.Endomorphism

namespace STFSpecMathlib.Internal.BlsG1Subgroup.Criterion

open STFSpec.Curve STFSpec.Field

private local instance : Fact Bls12381.q.Prime := ⟨Bls12381.q_prime⟩

private abbrev Fq := ZMod Bls12381.q
private def model : WeierstrassCurve.Affine Fq :=
  (toMathlib (⟨0, 4⟩ : Weierstrass Fq)).toAffine
private abbrev A := model.Point

private def beta : Fq :=
  0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe
private def absX : Nat := 0xd201000000010000
private def gx : Fq := (Generator.gxNat : Fq)
private def gy : Fq := (Generator.gyNat : Fq)

private theorem betaCube : beta ^ 3 = 1 := by decide
private theorem betaSum : beta ^ 2 + beta + 1 = 0 := by decide
private theorem betaNeOne : beta ≠ 1 := by decide

private theorem disc : model.Δ ≠ 0 := by
  have modLarge : 6912 < Bls12381.q := by decide
  have val6912 : (6912 : Fq).val = 6912 := ZMod.val_natCast_of_lt modLarge
  have nz : (6912 : Fq) ≠ 0 := by
    intro zero
    rw [zero, ZMod.val_zero] at val6912
    exact (by decide : (0 : Nat) ≠ 6912) val6912
  have spec : model.Δ = -(6912 : Fq) := by
    norm_num [model, toMathlib, WeierstrassCurve.toAffine, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [spec]
  exact neg_ne_zero.mpr nz

private theorem genValid : model.Nonsingular gx gy := by
  change (Endomorphism.curve (4 : Fq)).Nonsingular gx gy
  have disc' : (Endomorphism.curve (4 : Fq)).Δ ≠ 0 := disc
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero disc',
    Endomorphism.equation]
  decide

private def generator : A := .some gx gy genValid

private def phi : A →+ A :=
  Endomorphism.endomorphism (4 : Fq) beta betaCube disc

private theorem phiCyclotomic (point : A) : phi (phi point) + phi point + point = 0 :=
  Endomorphism.cyclotomic (4 : Fq) beta betaCube betaSum betaNeOne disc point

private theorem subgroup_sound (point : A) (selected : phi point = -(absX ^ 2 • point)) :
    Bls12381.r • point = 0 :=
  FiniteGroup.sound_of_cyclotomic phi point (phiCyclotomic point) selected

private theorem subgroup_exact (point : A)
    (generatorImage : phi generator = -(absX ^ 2 • generator))
    (generatorOrder : addOrderOf generator = Bls12381.r) :
    (phi point = -(absX ^ 2 • point)) ↔ Bls12381.r • point = 0 := by
  let : Finite A := Cardinality.blsG1_finite
  exact FiniteGroup.subgroup_exact_of_curve_bound phi point generator
    Bls12381.r_prime Cardinality.blsG1_card_bound generatorOrder
    (phiCyclotomic point) generatorImage

end STFSpecMathlib.Internal.BlsG1Subgroup.Criterion

namespace STFSpecMathlib.Internal.BlsG1Subgroup.Criterion

open STFSpec.Curve STFSpec.Field STFSpecMathlib.Internal.MsmTransport

private local instance : Fact Bls12381.q.Prime := ⟨Bls12381.q_prime⟩
private local instance : FieldModulus Bls12381.q where
  one_lt := by decide
  sqrtExp? := none

private abbrev R := PrimeFieldRef Bls12381.q
private local instance (n : Nat) : OfNat R n := ⟨PrimeFieldRef.ofNat n⟩

private def liftZ : R → Fq := Prime.transport

private theorem liftLiteral (n : Nat) :
    liftZ (PrimeFieldRef.ofNat n) = (n : Fq) :=
  Prime.transport_ofNat n

private theorem liftCompat : Projective.Compat liftZ :=
  ⟨Prime.transport_injective, Prime.transport_zero, Prime.transport_one,
    by
      change liftZ (PrimeFieldRef.ofNat 2) = _
      exact liftLiteral 2,
    by
      change liftZ (PrimeFieldRef.ofNat 3) = _
      exact liftLiteral 3,
    by
      change liftZ (PrimeFieldRef.ofNat 4) = _
      exact liftLiteral 4,
    by
      change liftZ (PrimeFieldRef.ofNat 8) = _
      exact liftLiteral 8,
    Prime.transport_add, Prime.transport_sub, Prime.transport_mul⟩

private def zCurve : Weierstrass Fq := ⟨0,4⟩
private def zGen : Proj Fq := ⟨gx,gy,1⟩

private theorem zDisc : (toMathlib zCurve).Δ ≠ 0 := disc

private theorem liftedCurve : Projective.mapCurve liftZ Generator.curve = zCurve := by
  change Weierstrass.mk (liftZ 0) (liftZ 4) = zCurve
  rw [liftCompat.zero, liftCompat.four]
  rfl

private theorem liftedGen : Projective.mapPoint liftZ Generator.generator = zGen := by
  unfold Projective.mapPoint Generator.generator zGen
  dsimp only
  rw [liftCompat.one]
  congr 1

private theorem zGenValid : Proj.isOnCurve zCurve zGen = true := by
  rw [← liftedCurve, ← liftedGen, Projective.map_onCurve liftZ liftCompat]
  exact Generator.generator_onCurve

private theorem groupGenerator : zGen.toPoint zCurve zDisc zGenValid = generator := by
  apply Proj.observeGroup_injective zCurve
  rw [Proj.observeGroup_toPoint zGen zCurve zDisc zGenValid]
  simp [zGen, Proj.toAffine_eq, generator, Proj.observeGroup, Proj.Internal.affineCoordinates]

private theorem generator_annihilated : Bls12381.r • generator = 0 := by
  have rawChecked : Proj.inSubgroup Generator.curve Bls12381.r Generator.generator = true :=
    (Proj.isInfinity_iff _).mpr Generator.generator_order_annihilates
  have checked : Proj.inSubgroup zCurve Bls12381.r zGen = true := by
    rw [← liftedCurve, ← liftedGen, Projective.map_subgroup liftZ liftCompat]
    exact rawChecked
  have killed := (Proj.inSubgroup_iff zCurve zDisc zGen zGenValid Bls12381.r).mp checked
  rwa [groupGenerator] at killed

private theorem generator_order : addOrderOf generator = Bls12381.r := by
  let : Fact Bls12381.r.Prime := ⟨Bls12381.r_prime⟩
  apply addOrderOf_eq_prime generator_annihilated
  intro eq
  change (WeierstrassCurve.Affine.Point.some gx gy genValid : A) = .zero at eq
  cases eq

private theorem liftNeg (a : R) : liftZ (-a) = -liftZ a := by
  have subZero : 0 - a = -a := by
    change PrimeFieldRef.ofNat
        ((PrimeFieldRef.zero (p := Bls12381.q)).toNat + Bls12381.q - a.toNat) =
      PrimeFieldRef.ofNat (Bls12381.q - a.toNat)
    rw [PrimeFieldRef.toNat_zero, zero_add]
  rw [← subZero, liftCompat.sub, liftCompat.zero, zero_sub]

private theorem liftedNeg (p : Proj R) :
    Projective.mapPoint liftZ p.neg = (Projective.mapPoint liftZ p).neg := by
  simp only [Projective.mapPoint, Proj.neg, liftNeg]

private theorem raw_mul_one (a : R) : a * 1 = a := by
  apply liftCompat.injective
  rw [liftCompat.mul, liftCompat.one, mul_one]

private def rawPhiGen : Proj R :=
  ⟨Generator.beta * Generator.generator.x,
    Generator.generator.y, 1⟩

private def zPhiGen : Proj Fq := ⟨beta * gx, gy, 1⟩

private def zScalar : Proj Fq := Proj.mulNat zCurve zGen (absX ^ 2)

private theorem liftedPhiGen : Projective.mapPoint liftZ rawPhiGen = zPhiGen := by
  have liftBeta : liftZ Generator.beta = beta := by
    exact liftLiteral
      0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe
  have liftX : liftZ Generator.generator.x = gx := congrArg Proj.x liftedGen
  have liftY : liftZ Generator.generator.y = gy := congrArg Proj.y liftedGen
  change Proj.mk (liftZ (Generator.beta * Generator.generator.x))
    (liftZ Generator.generator.y) (liftZ 1) = zPhiGen
  rw [liftCompat.mul, liftBeta, liftX, liftY, liftCompat.one]
  rfl

private theorem liftedEigenpoint :
    Projective.mapPoint liftZ Generator.generatorEigenpoint = zScalar.neg := by
  rw [Generator.generatorEigenpoint, liftedNeg,
    Projective.map_scalar liftZ liftCompat, liftedCurve, liftedGen]
  rfl

private theorem rawCross :
    Coordinates.same rawPhiGen Generator.generatorEigenpoint = true := by
  obtain ⟨nz, xEq, yEq⟩ := Generator.generator_eigen_cross
  have oneNe : (1 : R) ≠ 0 := by decide
  simp only [Coordinates.same, rawPhiGen, ite_eq_right oneNe, ite_eq_right nz,
    raw_mul_one, decide_eq_true_eq]
  exact ⟨xEq, yEq⟩

private theorem imageObservation : zPhiGen.toAffine Inv.inv = zScalar.neg.toAffine Inv.inv := by
  have mapped := Coordinates.map_same liftZ liftCompat.injective liftCompat.zero
    liftCompat.mul rawPhiGen Generator.generatorEigenpoint
  change Coordinates.same (Projective.mapPoint liftZ rawPhiGen)
    (Projective.mapPoint liftZ Generator.generatorEigenpoint) = _ at mapped
  rw [liftedPhiGen, liftedEigenpoint, rawCross] at mapped
  exact (Coordinates.complete zPhiGen zScalar.neg).mp mapped

private theorem generator_eigenvalue : phi generator = -(absX ^ 2 • generator) := by
  have scalarValid := Proj.observation_mulNat_valid zCurve zDisc zGen zGenValid (absX ^ 2)
  have scalarLaw := Proj.toPoint_mulNat zCurve zDisc zGen zGenValid (absX ^ 2)
  have negLaw := Proj.toPoint_neg zScalar zCurve zDisc scalarValid
  apply Proj.observeGroup_injective zCurve
  have phiObs :
      Proj.observeGroup (curve := zCurve) (phi generator) = zPhiGen.toAffine Inv.inv := by
    change (.point (beta * gx) gy : Affine Fq) = zPhiGen.toAffine Inv.inv
    simp [zPhiGen, Proj.toAffine_eq]
  have scalarGroup : zScalar.toPoint zCurve zDisc scalarValid = (absX ^ 2) • generator :=
    scalarLaw.trans (congrArg (fun p : A => (absX ^ 2) • p) groupGenerator)
  calc
    Proj.observeGroup (curve := zCurve) (phi generator) = zPhiGen.toAffine Inv.inv := phiObs
    _ = zScalar.neg.toAffine Inv.inv := imageObservation
    _ = Proj.observeGroup (zScalar.neg.toPoint zCurve zDisc _) :=
      (Proj.observeGroup_toPoint zScalar.neg zCurve zDisc _).symm
    _ = Proj.observeGroup (curve := zCurve) (-(absX ^ 2 • generator)) :=
      congrArg (Proj.observeGroup (curve := zCurve)) (negLaw.trans (congrArg Neg.neg scalarGroup))

private theorem subgroup_exact_certified (point : A) :
    (phi point = -(absX ^ 2 • point)) ↔ Bls12381.r • point = 0 :=
  subgroup_exact point generator_eigenvalue generator_order

end STFSpecMathlib.Internal.BlsG1Subgroup.Criterion

namespace STFSpecMathlib.Internal.BlsG1Subgroup.Criterion

open STFSpec.Curve STFSpec.Field STFSpecMathlib.Internal.MsmTransport

private local instance : Fact Bls12381.q.Prime := ⟨Bls12381.q_prime⟩
private local instance : FieldModulus Bls12381.q where
  one_lt := by decide
  sqrtExp? := none
private local instance (n : Nat) : OfNat R n := ⟨PrimeFieldRef.ofNat n⟩

private def g1EigenTest (p : Proj R) : Bool :=
  Coordinates.same
    ⟨Generator.beta * p.x, p.y, p.z⟩
    (Proj.mulNat Generator.curve p (absX ^ 2)).neg

private def modelScaleX (p : Proj Fq) : Proj Fq :=
  ⟨beta * p.x, p.y, p.z⟩

private def affineScaleX : Affine Fq → Affine Fq
  | .infinity => .infinity
  | .point x y => .point (beta * x) y

private theorem scaleX_observe (p : A) :
    Proj.observeGroup (curve := zCurve) (phi p) =
      affineScaleX (Proj.observeGroup (curve := zCurve) p) := by
  cases p <;> rfl

private theorem scaleX_toAffine (p : Proj Fq) :
    (modelScaleX p).toAffine Inv.inv = affineScaleX (p.toAffine Inv.inv) := by
  by_cases z : p.z = 0
  · simp [modelScaleX, Proj.toAffine_eq, z, affineScaleX]
  · simp [modelScaleX, Proj.toAffine_eq, z, affineScaleX, mul_assoc]

private theorem modelEigen_iff (p : Proj Fq) (valid : Proj.isOnCurve zCurve p = true) :
    Coordinates.same (modelScaleX p)
      (Proj.mulNat zCurve p (absX ^ 2)).neg = true ↔
      Bls12381.r • p.toPoint zCurve zDisc valid = 0 := by
  let k := absX ^ 2
  let q := Proj.mulNat zCurve p k
  let g : A := p.toPoint zCurve zDisc valid
  have qValid : Proj.isOnCurve zCurve q = true :=
    Proj.observation_mulNat_valid zCurve zDisc p valid k
  have qNegValid : Proj.isOnCurve zCurve q.neg = true := by
    simpa [Proj.isOnCurve_eq, Proj.neg] using qValid
  have groupNeg := Proj.toPoint_neg q zCurve zDisc qValid
  have groupMul : q.toPoint zCurve zDisc qValid = k • g :=
    Proj.toPoint_mulNat zCurve zDisc p valid k
  let obs : A → Affine Fq := Proj.observeGroup (curve := zCurve)
  have observed : obs g = p.toAffine Inv.inv :=
    Proj.observeGroup_toPoint p zCurve zDisc valid
  have left : (modelScaleX p).toAffine Inv.inv =
      obs (phi g) := (scaleX_toAffine p).trans
        ((congrArg affineScaleX observed.symm).trans (scaleX_observe g).symm)
  have right : q.neg.toAffine Inv.inv = obs (-(k • g)) := calc
    _ = obs (q.neg.toPoint zCurve zDisc qNegValid) :=
      (Proj.observeGroup_toPoint q.neg zCurve zDisc qNegValid).symm
    _ = obs (-q.toPoint zCurve zDisc qValid) := congrArg obs groupNeg
    _ = _ := congrArg obs (congrArg Neg.neg groupMul)
  change Coordinates.same (modelScaleX p) q.neg = true ↔ _
  rw [Coordinates.complete, left, right]
  have observationEq : obs (phi g) = obs (-(k • g)) ↔ phi g = -(k • g) :=
    (Proj.observeGroup_injective zCurve).eq_iff
  exact observationEq.trans (subgroup_exact_certified g)

private theorem g1EigenTest_true_iff (p : Proj R)
    (valid : Proj.isOnCurve Generator.curve p = true) :
    g1EigenTest p = true ↔ Proj.inSubgroup Generator.curve Bls12381.r p = true := by
  let v := Projective.mapPoint liftZ p
  let rawScaled : Proj R := ⟨Generator.beta * p.x, p.y, p.z⟩
  let rawNeg := (Proj.mulNat Generator.curve p (absX ^ 2)).neg
  have liftBeta : liftZ Generator.beta = beta :=
    liftLiteral 0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe
  have scale : Projective.mapPoint liftZ rawScaled = modelScaleX v := by
    simp [rawScaled, v, modelScaleX, Projective.mapPoint, liftCompat.mul, liftBeta]
  have negMul : Projective.mapPoint liftZ rawNeg = (Proj.mulNat zCurve v (absX ^ 2)).neg := by
    simp only [rawNeg, liftedNeg, Projective.map_scalar liftZ liftCompat, liftedCurve, v]
  have check := Coordinates.map_same liftZ liftCompat.injective liftCompat.zero
    liftCompat.mul rawScaled rawNeg
  change Coordinates.same (Projective.mapPoint liftZ rawScaled)
    (Projective.mapPoint liftZ rawNeg) = g1EigenTest p at check
  have vValid : Proj.isOnCurve zCurve v = true := by
    dsimp only [v]
    rw [← liftedCurve, Projective.map_onCurve liftZ liftCompat]
    exact valid
  rw [scale, negMul] at check
  have transported : Proj.inSubgroup zCurve Bls12381.r v =
      Proj.inSubgroup Generator.curve Bls12381.r p := by
    dsimp only [v]
    rw [← liftedCurve, Projective.map_subgroup liftZ liftCompat]
  rw [← check, modelEigen_iff v vValid,
    ← Proj.inSubgroup_iff zCurve zDisc v vValid Bls12381.r, transported]

private theorem g1EigenTest_eq (p : Proj R)
    (valid : Proj.isOnCurve Generator.curve p = true) :
    g1EigenTest p = Proj.inSubgroup Generator.curve Bls12381.r p := by
  simpa using g1EigenTest_true_iff p valid

private def smallOrder : Proj R := ⟨0, 2, 1⟩

#guard Proj.isOnCurve Generator.curve smallOrder
#guard !(g1EigenTest smallOrder)
#guard !(Proj.inSubgroup Generator.curve Bls12381.r smallOrder)
#guard g1EigenTest Generator.generator
#guard g1EigenTest ⟨0, 0, 0⟩

end STFSpecMathlib.Internal.BlsG1Subgroup.Criterion

namespace STFSpecMathlib.Internal.BlsG1Subgroup

open STFSpec.Curve STFSpec.Field STFSpec.Precompiles

private local instance : Fact Bls12381.q.Prime := ⟨Bls12381.q_prime⟩
private local instance : FieldModulus Bls12381.q where
  one_lt := by decide
  sqrtExp? := none
private local instance (n : Nat) : OfNat Criterion.R n := ⟨PrimeFieldRef.ofNat n⟩

/-- On every on-curve BLS12-381 G1 point, the endomorphism subgroup test of the paid G1 MSM
decoder equals the order-multiplication test `Proj.inSubgroup`. -/
theorem agrees : Msm.Internal.G1SubgroupAgreement := by
  intro p valid
  exact Criterion.g1EigenTest_eq p valid

end STFSpecMathlib.Internal.BlsG1Subgroup
