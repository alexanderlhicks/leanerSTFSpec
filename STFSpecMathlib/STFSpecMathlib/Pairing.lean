/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/
import Mathlib.Init
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.Basic
import STFSpec.Pairing
import STFSpecMathlib.Curve

/-!
# STFSpecMathlib.Pairing

Conditional convention independence and the algebraic equation for an honest KZG opening.

Library `EthPairingMathlib`.
Spec guidance: `STFSpec/informal/modules/EthPairingMathlib.md`.

-/

namespace STFSpecMathlib.Pairing

/-- Additive bilinearity of `e` in each source argument, with multiplicative values. -/
private structure Bilinear {G H T : Type} [AddMonoid G] [AddMonoid H] [Group T]
    (e : G → H → T) : Prop where
  left_add : ∀ a b c, e (a + b) c = e a c * e b c
  right_add : ∀ a b c, e a (b + c) = e a b * e a c

private theorem Bilinear.left_zero {G H T : Type} [AddMonoid G] [AddMonoid H] [Group T]
    {e : G → H → T} (laws : Bilinear e) (b : H) : e 0 b = 1 := by
  apply mul_left_cancel (a := e 0 b)
  rw [← laws.left_add, zero_add, mul_one]

private theorem Bilinear.right_zero {G H T : Type} [AddMonoid G] [AddMonoid H] [Group T]
    {e : G → H → T} (laws : Bilinear e) (a : G) : e a 0 = 1 := by
  apply mul_left_cancel (a := e a 0)
  rw [← laws.right_add, zero_add, mul_one]

private theorem Bilinear.left_nsmul {G H T : Type} [AddMonoid G] [AddMonoid H] [Group T]
    {e : G → H → T} (laws : Bilinear e) (a : G) (b : H) (n : Nat) :
    e (n • a) b = e a b ^ n := by
  induction n with
  | zero => simp [laws.left_zero b]
  | succ n ih => rw [succ_nsmul, laws.left_add, ih, pow_succ]

private theorem Bilinear.right_nsmul {G H T : Type} [AddMonoid G] [AddMonoid H] [Group T]
    {e : G → H → T} (laws : Bilinear e) (a : G) (b : H) (n : Nat) :
    e a (n • b) = e a b ^ n := by
  induction n with
  | zero => simp [laws.right_zero a]
  | succ n ih => rw [succ_nsmul, laws.right_add, ih, pow_succ]

/-- A nonidentity `r`-th root of unity has order `r` when `r` is prime. -/
private theorem root_order {F : Type} [CommMonoid F] {r : Nat} (prime : Nat.Prime r)
    (value : rootsOfUnity r F) (nontrivial : value ≠ 1) : orderOf value = r := by
  have raised : value ^ r = 1 :=
    Subtype.ext (by simpa using (mem_rootsOfUnity r (value : Fˣ)).mp value.prop)
  have divides := orderOf_dvd_iff_pow_eq_one.mpr raised
  exact ((Nat.dvd_prime prime).mp divides).resolve_left (fun one ↦
    nontrivial (orderOf_eq_one_iff.mp one))

/-- The ordered product of `e` over the listed pairs. -/
private def pairingProduct {G H T : Type} [Monoid T] (e : G → H → T) (pairs : List (G × H)) : T :=
  (pairs.map (fun pair ↦ e pair.1 pair.2)).prod

private theorem pairing_products_common_power {G H T T' : Type}
    [AddMonoid G] [AddMonoid H] [Group T] [Group T']
    {e : G → H → T} {other : G → H → T'} (law : Bilinear e) (otherLaw : Bilinear other)
    (g₁ : G) (g₂ : H) (pairs : List (G × H))
    (coordinates : ∀ pair ∈ pairs, ∃ i j : Nat, pair.1 = i • g₁ ∧ pair.2 = j • g₂) :
    ∃ power : Nat, pairingProduct e pairs = e g₁ g₂ ^ power ∧
      pairingProduct other pairs = other g₁ g₂ ^ power := by
  induction pairs with
  | nil => exact ⟨0, by simp [pairingProduct], by simp [pairingProduct]⟩
  | cons pair tail ih =>
    obtain ⟨i, j, first, second⟩ := coordinates pair List.mem_cons_self
    obtain ⟨power, one, two⟩ := ih (fun q member ↦ coordinates q (List.mem_cons_of_mem _ member))
    refine ⟨j * i + power, ?_, ?_⟩
    · simp only [pairingProduct, List.map_cons, List.prod_cons, first, second, law.left_nsmul,
        law.right_nsmul, pow_add, pow_mul]
      exact congrArg ((e g₁ g₂ ^ j) ^ i * ·) one
    · simp only [pairingProduct, List.map_cons, List.prod_cons, first, second, otherLaw.left_nsmul,
        otherLaw.right_nsmul, pow_add, pow_mul]
      exact congrArg ((other g₁ g₂ ^ j) ^ i * ·) two

/-- The field value of a root of unity, through `Fˣ`. -/
private def rootValue {F : Type} [CommMonoid F] {r : Nat} (value : rootsOfUnity r F) : F :=
  value.val.val

private theorem rootValue_injective {F : Type} [CommMonoid F] {r : Nat} :
    Function.Injective (rootValue (F := F) (r := r)) :=
  rootsOfUnity.coe_injective

private theorem observed_pairing_product {G H F : Type} [CommMonoid F] {r : Nat}
    (e : G → H → rootsOfUnity r F) (pairs : List (G × H)) :
    pairingProduct (fun a b ↦ rootValue (e a b)) pairs = rootValue (pairingProduct e pairs) := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih =>
    change rootValue (e pair.1 pair.2) * pairingProduct (fun a b ↦ rootValue (e a b)) tail =
      rootValue (e pair.1 pair.2 * pairingProduct e tail)
    rw [ih]
    rfl

private theorem observed_pairing_product_eq_one {G H F : Type} [CommMonoid F] {r : Nat}
    (e : G → H → rootsOfUnity r F) (pairs : List (G × H)) :
    pairingProduct (fun a b ↦ rootValue (e a b)) pairs = 1 ↔ pairingProduct e pairs = 1 := by
  rw [observed_pairing_product]
  change rootValue (pairingProduct e pairs) = rootValue (1 : rootsOfUnity r F) ↔ _
  exact rootValue_injective.eq_iff

/-- Two bilinear maps into the `r`-th roots of unity give the same observed product-to-one test.
The premises are a prime `r`, a nonidentity value of each map at `(g₁, g₂)`, and natural scalar
coordinates of every listed pair with respect to `g₁` and `g₂`. -/
private theorem check_independent {G H F F' : Type} {r : Nat}
    [AddMonoid G] [AddMonoid H] [CommMonoid F] [CommMonoid F']
    {e : G → H → rootsOfUnity r F} {other : G → H → rootsOfUnity r F'}
    (law : Bilinear e) (otherLaw : Bilinear other) (g₁ : G) (g₂ : H) (pairs : List (G × H))
    (prime : Nat.Prime r) (nontrivial : e g₁ g₂ ≠ 1) (otherNontrivial : other g₁ g₂ ≠ 1)
    (coordinates : ∀ pair ∈ pairs, ∃ i j : Nat, pair.1 = i • g₁ ∧ pair.2 = j • g₂) :
    pairingProduct (fun a b ↦ rootValue (e a b)) pairs = 1 ↔
      pairingProduct (fun a b ↦ rootValue (other a b)) pairs = 1 := by
  rw [observed_pairing_product_eq_one, observed_pairing_product_eq_one]
  obtain ⟨power, one, two⟩ := pairing_products_common_power law otherLaw g₁ g₂ pairs coordinates
  rw [one, two, ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one,
    root_order prime _ nontrivial, root_order prime _ otherNontrivial]

/-- The KZG opening quotient: `p` divided by the monic `X − C z`. -/
private noncomputable def openingQuotient {R : Type} [CommRing R]
    (p : Polynomial R) (z : R) : Polynomial R :=
  p /ₘ (Polynomial.X - Polynomial.C z)

private theorem opening_quotient_eval {R : Type} [CommRing R] (p : Polynomial R) (z tau : R) :
    p.eval tau - p.eval z = (tau - z) * (openingQuotient p z).eval tau := by
  have remainder := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C z)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at remainder
  have evaluated := congrArg (Polynomial.eval tau) remainder
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X] at evaluated
  change p.eval tau - p.eval z = (tau - z) * (p /ₘ (Polynomial.X - Polynomial.C z)).eval tau
  rw [← evaluated, add_comm, add_sub_cancel_right]

private theorem opening_quotient_natDegree_le {R : Type} [CommRing R]
    (p : Polynomial R) (z : R) : (openingQuotient p z).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_natDegree
    (Polynomial.degree_divByMonic_le p (Polynomial.X - Polynomial.C z))

/-- The commitment to `p` as the coefficient sum over the supplied G1 powers. -/
private noncomputable def commitFromPowers {R G : Type} [CommRing R] [AddCommGroup G]
    [Module R G] (powers : Nat → G) (p : Polynomial R) : G :=
  ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • powers i

private theorem commit_from_powers_eq_eval {R G : Type} [CommRing R] [AddCommGroup G]
    [Module R G] (powers : Nat → G) (p : Polynomial R) (tau : R) (g₁ : G)
    (powersMatch : ∀ i < p.natDegree + 1, powers i = tau ^ i • g₁) :
    commitFromPowers powers p = p.eval tau • g₁ := by
  rw [commitFromPowers, Polynomial.eval_eq_sum_range, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i reached
  rw [powersMatch i (Finset.mem_range.mp reached), mul_smul]

private theorem Bilinear.zmod_scalar_balances {G H T : Type} {r : Nat}
    [NeZero r] [AddCommGroup G] [Module (ZMod r) G] [AddCommGroup H] [Module (ZMod r) H]
    [Group T] {e : G → H → T} (laws : Bilinear e) (s : ZMod r) (a : G) (b : H) :
    e (s • a) b = e a (s • b) := by
  calc
    e (s • a) b = e ((s.val : ZMod r) • a) b := by rw [ZMod.natCast_zmod_val]
    _ = e a b ^ s.val := by rw [Nat.cast_smul_eq_nsmul, laws.left_nsmul]
    _ = e a ((s.val : ZMod r) • b) := by rw [Nat.cast_smul_eq_nsmul, laws.right_nsmul]
    _ = e a (s • b) := by rw [ZMod.natCast_zmod_val]

private theorem Bilinear.right_neg {G H T : Type}
    [AddMonoid G] [AddGroup H] [Group T] {e : G → H → T}
    (laws : Bilinear e) (a : G) (b : H) : e a (-b) = (e a b)⁻¹ := by
  apply mul_left_cancel (a := e a b)
  rw [← laws.right_add, add_neg_cancel, laws.right_zero, mul_inv_cancel]

/-- An honest KZG opening gives an observed two-pair product of one.
The premises are bilinearity of `e` over `ZMod r` modules with `r ≠ 0`, `setupG₂ = tau • g₂`,
and G1 powers equal to `tau ^ i • g₁` for every `i ≤ p.natDegree`. -/
private theorem honest_opening_product {r : Nat} [NeZero r] {G H F : Type}
    [AddCommGroup G] [Module (ZMod r) G] [AddCommGroup H] [Module (ZMod r) H]
    [CommMonoid F] {e : G → H → rootsOfUnity r F} (laws : Bilinear e)
    (g₁ : G) (g₂ setupG₂ : H) (p : Polynomial (ZMod r)) (z tau : ZMod r)
    (powers : Nat → G) (setup : setupG₂ = tau • g₂)
    (powersMatch : ∀ i < p.natDegree + 1, powers i = tau ^ i • g₁) :
    pairingProduct (fun a b ↦ rootValue (e a b)) [
      (commitFromPowers powers p - p.eval z • g₁, -g₂),
      (commitFromPowers powers (openingQuotient p z), setupG₂ - z • g₂)] = 1 := by
  have commitment := commit_from_powers_eq_eval powers p tau g₁ powersMatch
  have opening : commitFromPowers powers (openingQuotient p z) =
      (openingQuotient p z).eval tau • g₁ := by
    apply commit_from_powers_eq_eval
    intro i reached
    exact powersMatch i
      (lt_of_lt_of_le reached (Nat.succ_le_succ (opening_quotient_natDegree_le p z)))
  have equation : e (commitFromPowers powers p - p.eval z • g₁) g₂ =
      e (commitFromPowers powers (openingQuotient p z)) (setupG₂ - z • g₂) := by
    rw [setup, commitment, opening, ← sub_smul, ← sub_smul, opening_quotient_eval, mul_smul]
    exact laws.zmod_scalar_balances _ _ _
  apply (observed_pairing_product_eq_one e _).mpr
  simp only [pairingProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [laws.right_neg, ← equation, inv_mul_cancel]

end STFSpecMathlib.Pairing
