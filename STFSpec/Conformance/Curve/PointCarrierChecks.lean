/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve

/-!
# Raw curve data checks

Check the arbitrary fields and affine variants through the Curve facade.
Spec guidance `STFSpec/informal/modules/EthCurve.md` §§4 and 7.
-/

namespace STFSpec.Conformance.Curve

open STFSpec.Curve

private def weierstrassCtor : (F : Type) → F → F → Weierstrass F :=
  @Weierstrass.mk

private def projectiveCtor : (F : Type) → F → F → F → Proj F :=
  @Proj.mk

private def affineInfinity : (F : Type) → Affine F :=
  @Affine.infinity

private def affinePoint : (F : Type) → F → F → Affine F :=
  @Affine.point

private theorem weierstrassFields {F : Type} (a b : F) :
    (Weierstrass.mk a b).a = a ∧ (Weierstrass.mk a b).b = b :=
  ⟨rfl, rfl⟩

private theorem weierstrassRebuild {F : Type} (w : Weierstrass F) :
    Weierstrass.mk w.a w.b = w := by
  cases w
  rfl

private theorem projectiveFields {F : Type} (x y z : F) :
    (Proj.mk x y z).x = x ∧ (Proj.mk x y z).y = y ∧ (Proj.mk x y z).z = z :=
  ⟨rfl, rfl, rfl⟩

private theorem projectiveRebuild {F : Type} (point : Proj F) :
    Proj.mk point.x point.y point.z = point := by
  cases point
  rfl

private def affineView {F : Type} : Affine F → Option (F × F)
  | .infinity => none
  | .point x y => some (x, y)

private theorem affineFields {F : Type} (x y : F) :
    affineView (Affine.point x y) = some (x, y) := rfl

private theorem affineInfinityView (F : Type) :
    affineView (Affine.infinity : Affine F) = none := rfl

private theorem affinePointInjective {F : Type} {x y x' y' : F}
    (h : Affine.point x y = Affine.point x' y') : x = x' ∧ y = y' := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem affineVariants {F : Type} (x y : F) :
    Affine.infinity ≠ Affine.point x y := by
  intro h
  cases h

private theorem rawTriplesDiffer {F : Type} (x y x' y' z : F) (h : x ≠ x') :
    Proj.mk x y z ≠ Proj.mk x' y' z := by
  intro heq
  exact h (congrArg Proj.x heq)

#guard
  let value := Weierstrass.mk (false, 0) (true, 23)
  (value.a, value.b) == ((false, 0), (true, 23))

#guard affineView (Affine.point (7 : Nat) 11) == some (7, 11)
#guard affineView (Affine.infinity : Affine Nat) == none

private def coordinates {F : Type} (point : Proj F) : F × F × F :=
  (point.x, point.y, point.z)

#guard coordinates (Proj.mk (2 : Nat) 5 17) == (2, 5, 17)
#guard coordinates (Proj.mk (1 : Nat) 1 0) == (1, 1, 0)
#guard coordinates (Proj.mk (0 : Nat) 0 0) == (0, 0, 0)
#guard coordinates (Proj.mk (23 : Nat) 29 0) == (23, 29, 0)
#guard coordinates (Proj.mk (2, 3) (5, 7) (0, 0)) == ((2, 3), (5, 7), (0, 0))

private def infinitySignature : ∀ F : Type, OfNat F 0 → OfNat F 1 → Proj F :=
  @Proj.infinity

private def ofAffineSignature : ∀ F : Type, OfNat F 0 → OfNat F 1 → Affine F → Proj F :=
  @Proj.ofAffine

private def negSignature : ∀ F : Type, Neg F → Proj F → Proj F :=
  @Proj.neg

private theorem infinity_eq {F : Type} [OfNat F 0] [OfNat F 1] :
    (Proj.infinity : Proj F) = ⟨1, 1, 0⟩ := rfl

private theorem ofAffine_infinity {F : Type} [OfNat F 0] [OfNat F 1] :
    Proj.ofAffine (Affine.infinity : Affine F) = Proj.infinity := rfl

private theorem ofAffine_point {F : Type} [OfNat F 0] [OfNat F 1] (x y : F) :
    Proj.ofAffine (.point x y) = ⟨x, y, 1⟩ := rfl

private theorem neg_eq {F : Type} [Neg F] (point : Proj F) :
    point.neg = ⟨point.x, -point.y, point.z⟩ := rfl

#guard coordinates (Proj.infinity : Proj Int) == (1, 1, 0)
#guard coordinates (Proj.ofAffine (Affine.infinity : Affine Int)) == (1, 1, 0)
#guard coordinates (Proj.ofAffine (Affine.point (7 : Int) (-9))) == (7, -9, 1)
#guard coordinates (Proj.mk (7 : Int) (-9) 4).neg == (7, 9, 4)
#guard coordinates (Proj.infinity : Proj Int).neg == (1, -1, 0)
#guard coordinates (Proj.mk (7 : Int) 9 0).neg == (7, -9, 0)
#guard coordinates (Proj.mk (0 : Int) 0 0).neg == (0, 0, 0)

end STFSpec.Conformance.Curve
