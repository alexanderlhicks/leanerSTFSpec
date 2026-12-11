/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve.Internal.MsmKernel
import STFSpecMathlib.Curve.Internal.MsmCoordinates

/-!
# Affine agreement of both paid BLS12-381 MSM folds

The Array kernel and the source-shaped first-product fold agree after
normalization on admitted points, for every positive window width.
This proof observes complete affine points, not raw representatives.

Library `EthCurveMathlib`.
Spec guidance: `STFSpec/informal/modules/EthCurveMathlib.md`.
-/

namespace STFSpec.Curve.Internal.MsmMathlibObserver
open STFSpec.Base STFSpec.Curve.Proj

variable {F : Type} [Field F] [DecidableEq F]

/-- A raw projective point that passes the on-curve test of `curve`. -/
abbrev Valid (curve : Weierstrass F) := {p : Proj F // isOnCurve curve p = true}

/-- Interpret an on-curve raw point as a point of the Mathlib affine group. -/
def interpret (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0) (p : Valid curve) :
    (toMathlib curve).toAffine.Point := p.val.toPoint curve disc p.property

section Paid

private def paidStep {R : Type} [Add R] (scale : Nat → R → R)
    (acc : Option R) (pair : R × Nat) : Option R :=
  let term := scale pair.2 pair.1
  some (match acc with | none => term | some total => total + term)

private theorem paidView {R G : Type} [Add R] [AddCommMonoid G]
    (observe : R → G) (scale : Nat → R → R)
    (obsAdd : ∀ a b, observe (a + b) = observe a + observe b)
    (obsScale : ∀ n p, observe (scale n p) = n • observe p)
    (words : List (U256 × R)) (acc : Option R) :
    (((words.map fun (word,p) => (p,word.toNat)).foldl (paidStep scale) acc).map observe).getD 0 =
      (acc.map observe).getD 0 +
        words.foldr (fun (word,p) tail => word.toNat • observe p + tail) 0 := by
  induction words generalizing acc with
  | nil => simp
  | cons pair words ih =>
    rcases pair with ⟨word,p⟩
    simp only [List.map_cons,List.foldl_cons,List.foldr_cons]
    rw [ih]
    cases acc <;> simp [paidStep,obsAdd,obsScale,add_assoc]

private theorem paidErase {R S : Type} [Add R] [Add S]
    (erase : S → R) (scale : Nat → R → R) (scaleS : Nat → S → S)
    (mapAdd : ∀ a b, erase (a + b) = erase a + erase b)
    (mapScale : ∀ n p, erase (scaleS n p) = scale n (erase p))
    (words : List (U256 × S)) (acc : Option S) :
    ((words.map fun (word,p) => (p,word.toNat)).foldl (paidStep scaleS) acc).map erase =
      (words.map fun (word,p) => (erase p,word.toNat)).foldl (paidStep scale) (acc.map erase) := by
  induction words generalizing acc with
  | nil => rfl
  | cons pair words ih =>
    rcases pair with ⟨word,p⟩
    simp only [List.map_cons,List.foldl_cons]
    rw [ih]
    cases acc <;> simp [paidStep,mapAdd,mapScale]


/-- Compare the raw kernel with a reached result of the paid left fold. -/
theorem normalizePaid_eq_of_transport {R A : Type} [Zero R] [Add R]
    (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0)
    (P : R → Prop) (scale : Nat → R → R)
    (validZero : P 0) (validAdd : ∀ p q, P p → P q → P (p + q))
    (validScale : ∀ n p, P p → P (scale n p))
    (validImage : {p : R // P p} → Valid curve)
    (normalize : R → A) (coordinates : A → Affine F)
    (coordinateInjective : Function.Injective coordinates)
    (imageZero : interpret curve disc (validImage ⟨0,validZero⟩) = 0)
    (imageAdd : ∀ p q : {p : R // P p},
      interpret curve disc
          (validImage ⟨p.val + q.val,validAdd p.val q.val p.property q.property⟩) =
        interpret curve disc (validImage p) + interpret curve disc (validImage q))
    (imageScale : ∀ (n : Nat) (p : {p : R // P p}),
      interpret curve disc (validImage ⟨scale n p.val,validScale n p.val p.property⟩) =
        n • interpret curve disc (validImage p))
    (coordinatesOf : ∀ p, coordinates (normalize p.val) = (validImage p).val.toAffine Inv.inv)
    (bits : Nat) (positive : 0 < bits) (pairs : List (U256 × {p : R // P p})) (result : R)
    (reached : (pairs.map fun (word,p) => (p.val,word.toNat)).foldl
      (fun acc (p,word) => some (match acc with
        | none => scale word p
        | some total => total + scale word p))
      none = some result) :
    normalize (MsmKernel.evaluate bits positive (pairs.map fun (word,p) => (word,p.val))) =
      normalize result := by
  let S := {p : R // P p}
  let : Zero S := ⟨⟨0,validZero⟩⟩
  let : Add S := ⟨fun p q => ⟨p.val + q.val,validAdd p.val q.val p.property q.property⟩⟩
  let scaleS : Nat → S → S := fun n p => ⟨scale n p.val,validScale n p.val p.property⟩
  let erase : S → R := Subtype.val
  let image := interpret curve disc ∘ validImage
  have fast : erase (MsmKernel.evaluate bits positive pairs) =
      MsmKernel.evaluate bits positive (pairs.map fun (word,p) => (word,erase p)) :=
    MsmKernel.evaluate_map erase rfl (fun _ _ => rfl) bits positive pairs
  have exactOptional :=
    (paidErase erase scale scaleS (fun _ _ => rfl) (fun _ _ => rfl) pairs none).trans reached
  have imageFast : image (MsmKernel.evaluate bits positive pairs) =
      pairs.foldr (fun (word,p) tail => word.toNat • image p + tail) 0 :=
    MsmKernel.evaluate_observed_eq image imageZero imageAdd add_assoc add_comm zero_add
      (fun (k : Nat) p => k • p) zero_nsmul (fun n p => by rw [succ_nsmul,add_comm])
      bits positive pairs
  have imageSlow := paidView image scaleS imageAdd imageScale pairs none
  cases verified : (pairs.map fun (word,p) => (p,word.toNat)).foldl (paidStep scaleS) none with
  | none => rw [verified] at exactOptional; contradiction
  | some slow =>
    rw [verified] at exactOptional imageSlow
    have same : erase slow = result := Option.some.inj exactOptional
    simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,zero_add]
      at imageSlow
    rw [← fast,← same]
    apply coordinateInjective
    simp only [erase,coordinatesOf]
    let p := validImage (MsmKernel.evaluate bits positive pairs)
    let q := validImage slow
    exact (Proj.Internal.msmObservation curve disc).2.2.2 p.val q.val p.property q.property
      (imageFast.trans imageSlow.symm)


end Paid

end STFSpec.Curve.Internal.MsmMathlibObserver

namespace STFSpecMathlib.Internal.MsmConcretePaid
open STFSpec.Base STFSpec.Curve STFSpec.Field
open STFSpecMathlib.Internal.MsmTransport
open STFSpec.Curve.Internal

private local instance : FieldModulus Bls12381.q := ⟨by decide,none⟩
private local instance : Fact Bls12381.q.Prime := ⟨Bls12381.q_prime⟩
private abbrev Fq := PrimeFieldRef Bls12381.q
private abbrev F := ZMod Bls12381.q
private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩
private def g1Curve : Weierstrass Fq := ⟨0,4⟩
private def g1Model : Weierstrass F := ⟨0,4⟩
private abbrev phi : Fq → F := Prime.transport

private theorem g1Compat : Projective.Compat phi :=
  ⟨Prime.transport_injective,Prime.transport_zero,Prime.transport_one,
    by simpa using Prime.transport_literal 2,by simpa using Prime.transport_literal 3,
    by simpa using Prime.transport_literal 4,by simpa using Prime.transport_literal 8,
    Prime.transport_add,Prime.transport_sub,Prime.transport_mul⟩

private theorem g1Matches : Projective.mapCurve phi g1Curve = g1Model := by
  change Weierstrass.mk (phi 0) (phi 4) = g1Model
  have four : phi 4 = 4 := by simpa using Prime.transport_literal 4
  have zero : phi (0 : Fq) = 0 := Prime.transport_zero
  rw [zero,four]
  rfl

private theorem g1Disc : (toMathlib g1Model).Δ ≠ 0 := by
  have val6912 : (6912 : F).val = 6912 := ZMod.val_natCast_of_lt (by decide)
  have nz : (6912 : F) ≠ 0 := by
    intro zero
    rw [zero, ZMod.val_zero] at val6912
    exact (by decide : (0 : Nat) ≠ 6912) val6912
  have spec : (toMathlib g1Model).Δ = -(6912 : F) := by
    norm_num [g1Model,toMathlib,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  rw [spec]
  exact neg_ne_zero.mpr nz

private local instance : Fact (¬ IsSquare (-1 : F)) := ⟨by
  intro square
  have h := (ZMod.exists_sq_eq_neg_one_iff (p := Bls12381.q)).mp square
  exact h (by decide)⟩

private local instance : QuadNonResidue Fq := ⟨-1⟩
private abbrev Fq2 := Fp2 Fq
private abbrev T := QuadraticAlgebra F (-1) 0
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

private def g2Curve : Weierstrass Fq2 := ⟨0,⟨4,4⟩⟩
private abbrev psi : Fq2 → T := G2.map
private theorem g2Compat : Projective.Compat psi := G2.compat

private theorem g2Matches : Projective.mapCurve psi g2Curve = Quadratic.twist := by
  change Weierstrass.mk (psi 0) (psi ⟨4,4⟩) = Quadratic.twist
  have zero : psi 0 = 0 := g2Compat.zero
  have four : psi ⟨4,4⟩ = (⟨4,4⟩ : T) := by
    apply QuadraticAlgebra.ext <;> change Prime.transport (PrimeFieldRef.ofNat 4) = (4 : F)
    all_goals exact Prime.transport_ofNat 4
  rw [zero,four]
  rfl

private def paidStep {R : Type} [Add R] (scale : Nat → R → R) (acc : Option R)
    (pair : R × Nat) : Option R :=
  some (match acc with | none => scale pair.2 pair.1 | some total => total + scale pair.2 pair.1)

private theorem paidMapped {R S : Type} [Add R] [Add S] (f : R → S) (scale : Nat → R → R)
    (scale' : Nat → S → S) (mapAdd : ∀ a b, f (a+b) = f a+f b)
    (mapScale : ∀ n p, f (scale n p) = scale' n (f p)) (words : List (R × Nat)) (acc : Option R) :
    (words.foldl (paidStep scale) acc).map f =
      (words.map fun (p,n) => (f p,n)).foldl (paidStep scale') (acc.map f) := by
  induction words generalizing acc with
  | nil => rfl
  | cons pair pairs ih =>
    rcases pair with ⟨p,n⟩
    simp only [List.map_cons,List.foldl_cons,ih]
    cases acc <;> simp [paidStep,mapAdd,mapScale]

private theorem normalizePaidVia {R A F : Type} [Zero R] [Add R] [Field F] [DecidableEq F]
    (curve : Weierstrass F) (disc : (toMathlib curve).Δ ≠ 0)
    (f : R → Proj F) (scale : Nat → R → R) (normalize : R → A)
    (mapZero : f 0 = Proj.infinity) (mapAdd : ∀ a b, f (a + b) = Proj.add curve (f a) (f b))
    (mapScale : ∀ n p, f (scale n p) = Proj.mulNat curve (f p) n)
    (normalizeFrom : ∀ a b, (f a).toAffine Inv.inv = (f b).toAffine Inv.inv →
      normalize a = normalize b)
    (P : R → Prop) (preserves : ∀ p, P p → (f p).isOnCurve curve = true)
    (bits : Nat) (positive : 0 < bits) (pairs : List (U256 × {p : R // P p})) (result : R)
    (reached : (pairs.map fun (word,p) => (p.val,word.toNat)).foldl
      (paidStep scale) none = some result) :
    normalize (MsmKernel.evaluate bits positive (pairs.map fun (word,p) => (word,p.val))) =
      normalize result := by
  let : Zero (Proj F) := ⟨Proj.infinity⟩
  let : Add (Proj F) := ⟨Proj.add curve⟩
  let checked : List (U256 × MsmMathlibObserver.Valid curve) := pairs.map fun (word,p) =>
    (word, ⟨f p.val,preserves p.val p.property⟩)
  have wordsExact : (checked.map fun (word,p) => (word,p.val)) =
      (pairs.map fun (word,p) => (word,p.val)).map fun (word,p) => (word,f p) := by
    change (pairs.map _).map _ = (pairs.map _).map _
    rw [List.map_map,List.map_map]
    rfl
  have mapped := paidMapped f scale (fun n p => Proj.mulNat curve p n) mapAdd mapScale
    (pairs.map fun (word,p) => (p.val,word.toNat)) none
  have reachedTarget : (checked.map fun (word,p) => (p.val,word.toNat)).foldl
      (paidStep (fun n p => Proj.mulNat curve p n)) none = some (f result) := by
    have inputExact : (checked.map fun (word,p) => (p.val,word.toNat)) =
        (pairs.map fun (word,p) => (p.val,word.toNat)).map (fun (p,n) => (f p,n)) := by
      change (pairs.map _).map _ = (pairs.map _).map _
      rw [List.map_map,List.map_map]
      rfl
    rw [inputExact]
    simp only [Option.map_none] at mapped
    rw [← mapped,reached]
    rfl
  apply normalizeFrom
  rw [MsmKernel.evaluate_map f mapZero mapAdd bits positive,← wordsExact]
  have obs := Proj.Internal.msmObservation curve disc
  have validZero : Proj.isOnCurve curve (Proj.infinity : Proj F) = true := by
    simp only [Proj.isOnCurve_eq,Proj.infinity,ite_true]
  refine MsmMathlibObserver.normalizePaid_eq_of_transport curve disc
    (fun (p : Proj F) => p.isOnCurve curve = true) (fun n p => Proj.mulNat curve p n) validZero
    obs.1 (fun n p hp => obs.2.1 p hp n) id (fun p => p.toAffine Inv.inv) id
    Function.injective_id (obs.2.2.1 validZero) ?_ ?_ (fun _ => rfl) bits positive checked
    (f result) reachedTarget
  · intro l r
    exact Proj.toPoint_add curve disc l.val r.val l.property r.property
  · intro n p
    exact Proj.toPoint_mulNat curve disc p.val p.property n

/-- For BLS12-381 G1, the kernel and a reached paid fold have the same affine point. -/
theorem g1PaidNormalized (bits : Nat) (positive : 0 < bits)
    (pairs : List (U256 × {p : Proj Fq // p.isOnCurve g1Curve = true})) (result : Proj Fq)
    (reached : (pairs.map fun (word,p) => (p.val,word.toNat)).foldl
      (fun acc (p,word) => some (match acc with
        | none => Proj.mulNat g1Curve p word
        | some total => Proj.add g1Curve total (Proj.mulNat g1Curve p word))) none = some result) :
    (@MsmKernel.evaluate (Proj Fq) ⟨Proj.add g1Curve⟩ ⟨Proj.infinity⟩ bits positive
      (pairs.map fun (word,p) => (word,p.val))).toAffine PrimeFieldRef.inv0 =
      result.toAffine PrimeFieldRef.inv0 := by
  refine @normalizePaidVia (Proj Fq) (Affine Fq) F ⟨Proj.infinity⟩ ⟨Proj.add g1Curve⟩ _ _
    g1Model g1Disc (Projective.mapPoint phi) (fun n p => Proj.mulNat g1Curve p n)
    (fun p => p.toAffine PrimeFieldRef.inv0) (Projective.map_infinity phi g1Compat) ?_ ?_ ?_
    (fun p => p.isOnCurve g1Curve = true) ?_ bits positive pairs result ?_
  · intro l r
    change Projective.mapPoint phi (Proj.add g1Curve l r) = _
    have moved := Projective.map_add phi g1Compat g1Curve l r
    rw [g1Matches] at moved
    exact moved
  · intro n p
    simpa only [g1Matches] using Projective.map_scalar phi g1Compat g1Curve p n
  · intro l r eq
    exact (Prime.normalized_eq_iff l r).mpr eq
  · intro p valid
    have moved := Projective.map_onCurve phi g1Compat g1Curve p
    rw [g1Matches] at moved
    exact moved.trans valid

  · have stepEq : @paidStep (Proj Fq) ⟨Proj.add g1Curve⟩ (fun n p => Proj.mulNat g1Curve p n) =
        (fun acc (p,word) => some (match acc with
          | none => Proj.mulNat g1Curve p word
          | some total => Proj.add g1Curve total (Proj.mulNat g1Curve p word))) := by
      funext acc pair
      rcases pair with ⟨p,word⟩
      cases acc <;> rfl
    rwa [stepEq]

/-- For BLS12-381 G2, the kernel and a reached paid fold have the same affine point. -/
theorem g2PaidNormalized (bits : Nat) (positive : 0 < bits)
    (pairs : List (U256 × {p : Proj Fq2 // p.isOnCurve g2Curve = true})) (result : Proj Fq2)
    (reached : (pairs.map fun (word,p) => (p.val,word.toNat)).foldl
      (fun acc (p,word) => some (match acc with
        | none => Proj.mulNat g2Curve p word
        | some total => Proj.add g2Curve total (Proj.mulNat g2Curve p word))) none = some result) :
    (@MsmKernel.evaluate (Proj Fq2) ⟨Proj.add g2Curve⟩ ⟨Proj.infinity⟩ bits positive
      (pairs.map fun (word,p) => (word,p.val))).toAffine invFq2 = result.toAffine invFq2 := by
  refine @normalizePaidVia (Proj Fq2) (Affine Fq2) T ⟨Proj.infinity⟩ ⟨Proj.add g2Curve⟩ _ _
    Quadratic.twist Quadratic.twist_discriminant (Projective.mapPoint psi)
    (fun n p => Proj.mulNat g2Curve p n)
    (fun p => p.toAffine invFq2) (Projective.map_infinity psi g2Compat) ?_ ?_ ?_
    (fun p => p.isOnCurve g2Curve = true) ?_ bits positive pairs result ?_
  · intro l r
    change Projective.mapPoint psi (Proj.add g2Curve l r) = _
    have moved := Projective.map_add psi g2Compat g2Curve l r
    rw [g2Matches] at moved
    exact moved
  · intro n p
    simpa only [g2Matches] using Projective.map_scalar psi g2Compat g2Curve p n
  · intro l r eq
    exact G2.mapAff_inj ((G2.map_normalized l).trans (eq.trans (G2.map_normalized r).symm))
  · intro p valid
    have moved := Projective.map_onCurve psi g2Compat g2Curve p
    rw [g2Matches] at moved
    exact moved.trans valid
  · have stepEq : @paidStep (Proj Fq2) ⟨Proj.add g2Curve⟩ (fun n p => Proj.mulNat g2Curve p n) =
        (fun acc (p,word) => some (match acc with
          | none => Proj.mulNat g2Curve p word
          | some total => Proj.add g2Curve total (Proj.mulNat g2Curve p word))) := by
      funext acc pair
      rcases pair with ⟨p,word⟩
      cases acc <;> rfl
    rwa [stepEq]

end STFSpecMathlib.Internal.MsmConcretePaid
