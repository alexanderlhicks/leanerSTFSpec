/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import Std
import STFSpec.Base.U256

/-!
# Internal bounded multi-scalar multiplication kernel

Library `EthCurve`. The Pippenger bucket evaluator takes full U256 scalars and
uses positive-width windows. Its private rounds cover all 256 bits. The two
ordinary observations transfer the evaluator to a model without assuming
associativity of the executable representation. This is an internal provider
for EthCurve §6, not a curve-specific or precompile entry.
-/

namespace STFSpec.Curve.Internal.MsmKernel

open STFSpec.Base

variable {G : Type} [Add G] [Zero G]

private structure AdditiveLaws (G : Type) [Add G] [Zero G] where
  assoc : ∀ a b c : G, (a + b) + c = a + (b + c)
  comm : ∀ a b : G, a + b = b + a
  zeroAdd : ∀ a : G, 0 + a = a
  addZero : ∀ a : G, a + 0 = a

private theorem interchange (laws : AdditiveLaws G) (a b c d : G) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + ((b + c) + d) := by simp only [laws.assoc]
    _ = a + ((c + b) + d) := by rw [laws.comm b c]
    _ = (a + c) + (b + d) := by simp only [laws.assoc]

private def scale : Nat → G → G
  | 0, _ => 0
  | n + 1, p => p + scale n p

private theorem scale_add (laws : AdditiveLaws G) (n : Nat) (p q : G) :
    scale n (p + q) = scale n p + scale n q := by
  induction n with
  | zero => simp [scale,laws.zeroAdd]
  | succ n ih =>
    simp only [scale,ih]
    exact interchange laws p q (scale n p) (scale n q)

private def total : List G → G
  | [] => 0
  | p :: ps => p + total ps

private def weighted (start : Nat) : List G → G
  | [] => 0
  | p :: ps => scale start p + weighted (start+1) ps

private def run : List G → G × G
  | [] => (0,0)
  | p :: ps =>
    let (tail,totalWeight) := run ps
    let running := p + tail
    (running,running + totalWeight)

private theorem weighted_shift (laws : AdditiveLaws G) (ps : List G) (start : Nat) :
    weighted (start+1) ps = total ps + weighted start ps := by
  induction ps generalizing start with
  | nil => simp [weighted,total,laws.zeroAdd]
  | cons p ps ih =>
    simp only [weighted,total,scale]
    rw [ih (start+1)]
    exact interchange laws p (scale start p) (total ps) (weighted (start+1) ps)

private theorem run_correct (laws : AdditiveLaws G) (ps : List G) :
    (run ps).1 = total ps ∧ (run ps).2 = weighted 1 ps := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨left,right⟩:=ih
    cases e : run ps with
    | mk x y =>
      obtain ⟨rfl,rfl⟩ : x = total ps ∧ y = weighted 1 ps := by
        rw [e] at left right
        exact ⟨left,right⟩
      constructor
      · simp only [run,e,total]
      · simp only [run,e,weighted]
        rw [weighted_shift laws ps 1]
        simp only [scale,laws.addZero,laws.assoc]


private def bump (p : G) : List G → Nat → List G
  | [],_ => []
  | q :: ps,0 => (q+p) :: ps
  | q :: ps,n+1 => q :: bump p ps n

omit [Zero G] in
private theorem bump_length (p : G) (ps : List G) (idx : Nat) :
    (bump p ps idx).length = ps.length := by
  induction ps generalizing idx with
  | nil => rfl
  | cons q ps ih => cases idx <;> simp [bump,ih]

private theorem weighted_bump (laws : AdditiveLaws G) (p : G) (ps : List G) (start idx : Nat)
    (fits : idx < ps.length) :
    weighted start (bump p ps idx) = weighted start ps + scale (start+idx) p := by
  induction ps generalizing start idx with
  | nil => simp at fits
  | cons q ps ih =>
    cases idx with
    | zero =>
      simp only [bump,weighted,Nat.add_zero,scale_add laws,laws.assoc]
      rw [laws.comm (scale start p) (weighted (start+1) ps)]
    | succ idx =>
      have small : idx < ps.length := by simp at fits; omega
      simp only [bump,weighted]
      rw [ih (start+1) idx small, show start+1+idx = start+(idx+1) by omega]
      simp only [laws.assoc]

private def place (ps : List G) (p : G) : Nat → List G
  | 0 => ps
  | idx+1 => bump p ps idx

omit [Zero G] in
private theorem place_length (ps : List G) (p : G) (digit : Nat) :
    (place ps p digit).length = ps.length := by cases digit <;> simp [place,bump_length]

private theorem weighted_place (laws : AdditiveLaws G) (ps : List G) (p : G) (digit : Nat)
    (fits : digit ≤ ps.length) :
    weighted 1 (place ps p digit) = weighted 1 ps + scale digit p := by
  cases digit with
  | zero => simp [place,scale,laws.addZero]
  | succ idx =>
    have small : idx < ps.length := by omega
    simpa [place,Nat.one_add] using weighted_bump laws p ps 1 idx small

private def scatter (ps : List G) : List (Nat × G) → List G
  | [] => ps
  | (digit,p) :: rest => scatter (place ps p digit) rest

private def linear : List (Nat × G) → G
  | [] => 0
  | (digit,p) :: rest => scale digit p + linear rest

private theorem weighted_scatter (laws : AdditiveLaws G) (ps : List G) (pairs : List (Nat × G))
    (fits : ∀ a ∈ pairs, a.1 ≤ ps.length) :
    weighted 1 (scatter ps pairs) = weighted 1 ps + linear pairs := by
  induction pairs generalizing ps with
  | nil => simp [scatter,linear,laws.addZero]
  | cons pair pairs ih =>
    rcases pair with ⟨digit,p⟩
    simp only [scatter,linear]
    rw [ih (place ps p digit)
      (by intro a member; rw [place_length]; exact fits a (List.mem_cons_of_mem _ member))]
    rw [weighted_place laws ps p digit (fits (digit,p) (List.mem_cons_self))]
    exact laws.assoc _ _ _

private theorem scale_zero (laws : AdditiveLaws G) (n : Nat) : scale n (0:G) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scale,ih,laws.zeroAdd]

private theorem weighted_zero (laws : AdditiveLaws G) (width start : Nat) :
    weighted start (List.replicate width (0:G)) = 0 := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih => simp [List.replicate_succ,weighted,ih,scale_zero laws,laws.zeroAdd]

private theorem bucket_window_correct (laws : AdditiveLaws G) (width : Nat)
    (pairs : List (Nat × G))
    (fits : ∀ a ∈ pairs, a.1 ≤ width) :
    (run (scatter (List.replicate width (0:G)) pairs)).2 = linear pairs := by
  rw [(run_correct laws _).2,
    weighted_scatter laws _ pairs (by simpa using fits),weighted_zero laws,laws.zeroAdd]

#guard ((run (scatter (List.replicate 4 (0:Nat))
    [(4,17),(0,99),(2,9),(2,7),(1,3)])).2 : Nat) == 103
#guard ((run (scatter [] [(0,13),(0,19)])).2 : Nat) == 0


private theorem scale_plus (laws : AdditiveLaws G) (a b : Nat) (p : G) :
    scale (a+b) p = scale a p + scale b p := by
  induction a with
  | zero => simp [scale,laws.zeroAdd]
  | succ a ih => simp only [Nat.succ_add,scale,ih,laws.assoc]

private theorem scale_times (laws : AdditiveLaws G) (a b : Nat) (p : G) :
    scale (a*b) p = scale a (scale b p) := by
  induction a with
  | zero => simp only [Nat.zero_mul,scale]
  | succ a ih =>
    rw [Nat.succ_mul,scale_plus laws,ih,laws.comm]
    rfl

private def plane (base index : Nat) (ps : List (Nat × G)) : List (Nat × G) :=
  ps.map fun (scalar,p) => (scalar / base^index % base,p)

private def clipped (modulus : Nat) (ps : List (Nat × G)) : List (Nat × G) :=
  ps.map fun (scalar,p) => (scalar % modulus,p)

private def windows (base : Nat) : Nat → List (Nat × G) → G
  | 0,_ => 0
  | count + 1, ps =>
    let buckets := scatter (List.replicate (base-1) (0:G)) (plane base count ps)
    windows base count ps + scale (base^count) (run buckets).2

omit [Add G] [Zero G] in
private theorem plane_fits (base index : Nat) (ps : List (Nat × G)) (positive : 0 < base) :
    ∀ a ∈ plane base index ps, a.1 ≤ base-1 := by
  intro a member
  rcases List.mem_map.mp member with ⟨entry,_,rfl⟩
  have w := Nat.mod_lt (entry.1 / base ^ index) positive
  dsimp only
  omega

private theorem clipped_one (laws : AdditiveLaws G) (ps : List (Nat × G)) :
    linear (clipped 1 ps) = 0 := by
  induction ps with
  | nil => rfl
  | cons pair ps ih =>
    rcases pair with ⟨scalar,p⟩
    change scale (scalar%1) p + linear (clipped 1 ps) = 0
    rw [Nat.mod_one,ih]
    simp only [scale,laws.zeroAdd]

private theorem join_plane (laws : AdditiveLaws G) (base count : Nat) (ps : List (Nat × G)) :
    linear (clipped (base^count) ps) + scale (base^count) (linear (plane base count ps)) =
      linear (clipped (base^(count+1)) ps) := by
  induction ps with
  | nil => simp [clipped,plane,linear,scale_zero laws,laws.zeroAdd]
  | cons head ps ih =>
    rcases head with ⟨scalar,p⟩
    let dig := scalar / base^count % base
    let lo := scalar % base^count
    have nat := Nat.mod_pow_succ (x := scalar) (b := base) (k := count)
    change (scale lo p + linear (clipped (base^count) ps)) +
      scale (base^count) (scale dig p + linear (plane base count ps)) =
        scale (scalar % base^(count+1)) p + linear (clipped (base^(count+1)) ps)
    rw [scale_add laws,← scale_times laws,interchange laws,← scale_plus laws,ih,nat]

private theorem windows_clip (laws : AdditiveLaws G) (base count : Nat) (ps : List (Nat × G))
    (positive : 0 < base) :
    windows base count ps = linear (clipped (base^count) ps) := by
  induction count with
  | zero => exact (clipped_one laws ps).symm
  | succ count ih =>
    change windows base count ps +
      scale (base^count) (run (scatter (List.replicate (base-1) 0) (plane base count ps))).2 = _
    rw [ih,bucket_window_correct laws (base-1) (plane base count ps)
      (plane_fits base count ps positive)]
    exact join_plane laws base count ps

omit [Add G] [Zero G] in
private theorem clipped_exact (modulus : Nat) (ps : List (Nat × G))
    (fits : ∀ a ∈ ps, a.1 < modulus) : clipped modulus ps = ps := by
  induction ps with
  | nil => rfl
  | cons pair ps ih =>
    rcases pair with ⟨scalar,p⟩
    have h := Nat.mod_eq_of_lt (fits (scalar,p) List.mem_cons_self)
    change (scalar%modulus,p) :: clipped modulus ps = (scalar,p) :: ps
    rw [h,ih (by intro a member; exact fits a (List.mem_cons_of_mem _ member))]

private theorem windows_exact (laws : AdditiveLaws G) (base count : Nat) (ps : List (Nat × G))
    (positive : 0 < base) (fits : ∀ a ∈ ps, a.1 < base^count) :
    windows base count ps = linear ps := by
  rw [windows_clip laws base count ps positive,clipped_exact _ _ fits]

#guard windows 4 3 [(50,2),(11,5)] == (155:Nat)
#guard windows 4 2 [(50,2),(11,5)] == (59:Nat)
#guard windows 1 4 [(12,5)] == (0:Nat)


private def bumpArray (p : G) (xs : Array G) (idx : Nat) : Array G :=
  if h : idx < xs.size then xs.set idx (xs[idx]+p) else xs

omit [Zero G] in
private theorem bump_set (p : G) (xs : List G) (idx : Nat) (fits : idx < xs.length) :
    bump p xs idx = xs.set idx (xs[idx]+p) := by
  induction xs generalizing idx with
  | nil => simp at fits
  | cons q xs ih =>
    cases idx with
    | zero => rfl
    | succ idx =>
      have small : idx < xs.length := by simpa using fits
      simpa only [bump,List.set_cons_succ,List.getElem_cons_succ] using
        congrArg (List.cons q) (ih idx small)

omit [Zero G] in
private theorem bump_over (p : G) (xs : List G) (idx : Nat) (outside : xs.length ≤ idx) :
    bump p xs idx = xs := by
  induction xs generalizing idx with
  | nil => cases idx <;> rfl
  | cons q xs ih =>
    cases idx with
    | zero => simp at outside
    | succ idx =>
      have atMost : xs.length ≤ idx := by simpa using outside
      simp only [bump,ih idx atMost]

omit [Zero G] in
private theorem bumpArray_eq (p : G) (xs : Array G) (idx : Nat) :
    (bumpArray p xs idx).toList = bump p xs.toList idx := by
  by_cases fits : idx < xs.size
  · have fitsList : idx < xs.toList.length := by simpa using fits
    rw [bumpArray,dite_eq_left fits,Array.toList_set,bump_set p xs.toList idx fitsList,
      Array.getElem_toList]
  · have outside : xs.toList.length ≤ idx := by simpa using Nat.le_of_not_gt fits
    rw [bumpArray,dite_eq_right fits,bump_over p xs.toList idx outside]

private def placeArray (xs : Array G) (p : G) : Nat → Array G
  | 0 => xs
  | idx+1 => bumpArray p xs idx

omit [Zero G] in
private theorem placeArray_eq (xs : Array G) (p : G) (digit : Nat) :
    (placeArray xs p digit).toList = place xs.toList p digit := by
  cases digit with
  | zero => rfl
  | succ idx => exact bumpArray_eq p xs idx

private def scatterArray (xs : Array G) : List (Nat × G) → Array G
  | [] => xs
  | (digit,p) :: rest => scatterArray (placeArray xs p digit) rest

omit [Zero G] in
private theorem scatterArray_eq (xs : Array G) (pairs : List (Nat × G)) :
    (scatterArray xs pairs).toList = scatter xs.toList pairs := by
  induction pairs generalizing xs with
  | nil => rfl
  | cons pair pairs ih =>
    rcases pair with ⟨digit,p⟩
    simp only [scatterArray,scatter,ih,placeArray_eq]

private def scanStep (p : G) (prior : G × G) : G × G :=
  let value := p + prior.1
  (value,value + prior.2)

private def scanArray (xs : Array G) : G × G := xs.foldr scanStep (0,0)

private theorem scan_list (xs : List G) : xs.foldr scanStep (0,0) = run xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldr_cons,ih,scanStep,run]

private theorem scanArray_eq (xs : Array G) : scanArray xs = run xs.toList := by
  rw [scanArray,← Array.foldr_toList,scan_list]

private def arrayWindow (width : Nat) (pairs : List (Nat × G)) : G :=
  (scanArray (scatterArray (Array.replicate width 0) pairs)).2

private theorem arrayWindow_correct (laws : AdditiveLaws G) (width : Nat) (pairs : List (Nat × G))
    (fits : ∀ a ∈ pairs, a.1 ≤ width) : arrayWindow width pairs = linear pairs := by
  rw [arrayWindow,scanArray_eq,scatterArray_eq,Array.toList_replicate]
  exact bucket_window_correct laws width pairs fits

#guard arrayWindow 4 [(4,17),(0,99),(2,9),(2,7),(1,3)] == (103:Nat)
#guard arrayWindow 2 [(1,3),(3,999),(2,4)] == (11:Nat)


private def doublePow : Nat → G → G
  | 0,p => p
  | bits+1,p =>
    let scaled := doublePow bits p
    scaled + scaled

private theorem doublePow_eq (laws : AdditiveLaws G) (bits : Nat) (p : G) :
    doublePow bits p = scale (2^bits) p := by
  induction bits with
  | zero => simp [doublePow,Nat.pow_zero,scale,laws.addZero]
  | succ bits ih =>
    rw [Nat.pow_succ,Nat.mul_two,scale_plus laws]
    simp only [doublePow,ih]

private def shift (base : Nat) (ps : List (Nat × G)) : List (Nat × G) :=
  ps.map fun (scalar,p) => (scalar/base,p)

private def horner (bits : Nat) : Nat → List (Nat × G) → G
  | 0,_ => 0
  | count + 1, ps =>
    let base := 2^bits
    let upper := horner bits count (shift base ps)
    doublePow bits upper + arrayWindow (base-1) (plane base 0 ps)

private theorem join_low_plane (laws : AdditiveLaws G) (base count : Nat) (ps : List (Nat × G)) :
    scale base (linear (clipped (base^count) (shift base ps))) + linear (plane base 0 ps) =
      linear (clipped (base^(count+1)) ps) := by
  induction ps with
  | nil => simp [clipped,plane,shift,linear,scale_zero laws,laws.zeroAdd]
  | cons head ps ih =>
    rcases head with ⟨scalar,p⟩
    let high := scalar / base % base^count
    let low := scalar % base
    have nat : base*high+low = scalar % base^(count+1) := by
      rw [Nat.pow_succ,Nat.mul_comm (base^count) base,Nat.mod_mul]
      exact Nat.add_comm _ _
    have step : scale base (scale high p + linear (clipped (base^count) (shift base ps))) +
        (scale low p + linear (plane base 0 ps)) =
        scale (scalar % base^(count+1)) p + linear (clipped (base^(count+1)) ps) := by
      rw [scale_add laws,← scale_times laws,interchange laws,← scale_plus laws,nat,ih]
    simpa [clipped,shift,plane,linear,high,low] using step

private theorem horner_clip (laws : AdditiveLaws G) (bits count : Nat) (ps : List (Nat × G)) :
    horner bits count ps = linear (clipped ((2^bits)^count) ps) := by
  induction count generalizing ps with
  | zero => exact (clipped_one laws ps).symm
  | succ count ih =>
    have basePositive : 0 < (2:Nat)^bits := Nat.pow_pos (by decide)
    simp only [horner,doublePow_eq laws,ih]
    rw [arrayWindow_correct laws _ _ (plane_fits (2^bits) 0 ps basePositive)]
    exact join_low_plane laws (2^bits) count ps

private theorem horner_exact (laws : AdditiveLaws G) (bits count : Nat) (ps : List (Nat × G))
    (fits : ∀ a ∈ ps, a.1 < (2^bits)^count) : horner bits count ps = linear ps := by
  rw [horner_clip laws bits count ps,clipped_exact _ _ fits]

#guard horner 2 3 [(50,2),(11,5)] == (155:Nat)
#guard horner 2 2 [(50,2),(11,5)] == (59:Nat)
#guard horner 0 4 [(12,5)] == (0:Nat)
#guard horner 8 32 [(2^256-1,2),(2^254+99,3),(0,99)] == (2*(2^256-1)+3*(2^254+99) : Nat)


section Transport

variable {R : Type} [Add R] [Zero R]

private structure Hom (f : R → G) : Prop where
  zero : f 0 = 0
  add : ∀ a b, f (a+b) = f a+f b

private def obsPairs (f : R → G) (ps : List (Nat × R)) : List (Nat × G) :=
  ps.map fun (scalar,p) => (scalar,f p)

private theorem bump_obs (f : R → G) (h : Hom f) (p : R) (ps : List R) (idx : Nat) :
    (bump p ps idx).map f = bump (f p) (ps.map f) idx := by
  induction ps generalizing idx with
  | nil => cases idx <;> rfl
  | cons q ps ih => cases idx <;> simp [bump,h.add,ih]

private theorem place_obs (f : R → G) (h : Hom f) (p : R) (ps : List R) (idx : Nat) :
    (place ps p idx).map f = place (ps.map f) (f p) idx := by
  cases idx with
  | zero => rfl
  | succ idx => exact bump_obs f h p ps idx

private theorem scatter_obs (f : R → G) (h : Hom f) (ps : List R) (pairs : List (Nat × R)) :
    (scatter ps pairs).map f = scatter (ps.map f) (obsPairs f pairs) := by
  induction pairs generalizing ps with
  | nil => rfl
  | cons pair pairs ih =>
    rcases pair with ⟨digit,p⟩
    simp only [scatter,obsPairs,List.map_cons,ih,place_obs f h]

private theorem run_obs (f : R → G) (h : Hom f) (ps : List R) :
    f (run ps).1 = (run (ps.map f)).1 ∧ f (run ps).2 = (run (ps.map f)).2 := by
  induction ps with
  | nil => exact ⟨h.zero,h.zero⟩
  | cons p ps ih =>
    cases e : run ps with
    | mk x y =>
      cases d : run (ps.map f) with
      | mk u v =>
        rw [e,d] at ih
        simp only [run,List.map_cons,e,d,h.add,ih.1,ih.2, and_self]

private theorem arrayWindow_obs (f : R → G) (h : Hom f) (width : Nat) (pairs : List (Nat × R)) :
    f (arrayWindow width pairs) = arrayWindow width (obsPairs f pairs) := by
  simp only [arrayWindow,scanArray_eq,scatterArray_eq,Array.toList_replicate]
  have observed := (run_obs f h (scatter (List.replicate width 0) pairs)).2
  simpa only [scatter_obs f h,List.map_replicate,h.zero] using observed

omit [Add G] [Zero G] [Add R] [Zero R] in
private theorem shift_obs (f : R → G) (base : Nat) (ps : List (Nat × R)) :
    obsPairs f (shift base ps) = shift base (obsPairs f ps) := by
  induction ps with
  | nil => rfl
  | cons pair ps ih =>
    cases pair
    simp only [obsPairs,shift,List.map_cons] at ih ⊢
    rw [ih]

omit [Add G] [Zero G] [Add R] [Zero R] in
private theorem plane_obs (f : R → G) (base index : Nat) (ps : List (Nat × R)) :
    obsPairs f (plane base index ps) = plane base index (obsPairs f ps) := by
  induction ps with
  | nil => rfl
  | cons pair ps ih =>
    cases pair
    simp only [obsPairs,plane,List.map_cons] at ih ⊢
    rw [ih]

private theorem doublePow_obs (f : R → G) (h : Hom f) (bits : Nat) (p : R) :
    f (doublePow bits p) = doublePow bits (f p) := by
  induction bits with
  | zero => rfl
  | succ bits ih => simp only [doublePow,h.add,ih]

private theorem horner_obs (f : R → G) (h : Hom f) (bits count : Nat) (ps : List (Nat × R)) :
    f (horner bits count ps) = horner bits count (obsPairs f ps) := by
  induction count generalizing ps with
  | zero => exact h.zero
  | succ count ih =>
    simp only [horner,h.add,doublePow_obs f h,ih,arrayWindow_obs f h,shift_obs,plane_obs]

private theorem horner_model (f : R → G) (h : Hom f) (laws : AdditiveLaws G)
    (bits count : Nat) (ps : List (Nat × R)) (fits : ∀ a ∈ ps, a.1 < (2^bits)^count) :
    f (horner bits count ps) = linear (obsPairs f ps) := by
  rw [horner_obs f h bits count ps,horner_exact laws bits count (obsPairs f ps)]
  intro a member
  rcases List.mem_map.mp member with ⟨pair,belongs,rfl⟩
  exact fits pair belongs


end Transport

section BoundedScalars

variable {R : Type}

private def fullWindows (bits : Nat) : Nat := (256 + bits - 1) / bits

private theorem fullWindows_covers (bits : Nat) (positive : 0 < bits) :
    2 ^ 256 ≤ (2 ^ bits) ^ (fullWindows bits) := by
  have covers : 256 ≤ bits * fullWindows bits := by
    unfold fullWindows
    have divmod := Nat.mod_add_div (256 + bits - 1) bits
    have rem := Nat.mod_lt (256 + bits - 1) positive
    omega
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) covers

private def words (ps : List (U256 × R)) : List (Nat × R) :=
  ps.map fun (word,p) => (word.toNat,p)

/-- Evaluate full words with enough rounds for every U256 scalar. -/
def evaluate [Add R] [Zero R] (bits : Nat) (_positive : 0 < bits) (ps : List (U256 × R)) : R :=
  horner bits (fullWindows bits) (words ps)

/-- Transport the exact bounded evaluation along a map that preserves zero and addition. -/
theorem evaluate_map {R G : Type} [Add R] [Zero R] [Add G] [Zero G]
    (f : R → G) (mapZero : f 0 = 0) (mapAdd : ∀ a b, f (a + b) = f a + f b)
    (bits : Nat) (positive : 0 < bits) (ps : List (U256 × R)) :
    f (evaluate bits positive ps) =
      evaluate bits positive (ps.map (fun (word,p) => (word,f p))) := by
  change f (horner bits (fullWindows bits) (words ps)) =
    horner bits (fullWindows bits) (words (ps.map (fun (word,p) => (word,f p))))
  rw [horner_obs f ⟨mapZero,mapAdd⟩]
  simp only [obsPairs,words,List.map_map,Function.comp_def]

private theorem scale_model (multiply : Nat → G → G)
    (mulZero : ∀ p : G, multiply 0 p = 0)
    (mulSucc : ∀ n p, multiply (n+1) p = p + multiply n p)
    (n : Nat) (p : G) : scale n p = multiply n p := by
  induction n with
  | zero => exact (mulZero p).symm
  | succ n ih => simp only [scale,mulSucc,ih]

private theorem linear_model (f : R → G) (multiply : Nat → G → G)
    (mulZero : ∀ p : G, multiply 0 p = 0)
    (mulSucc : ∀ n p, multiply (n+1) p = p + multiply n p) (ps : List (U256 × R)) :
    linear (obsPairs f (words ps)) =
      (ps.foldr (fun (word,p) sum => multiply word.toNat (f p) + sum) 0) := by
  induction ps with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨word,p⟩
    change scale word.toNat (f p) + linear (obsPairs f (words rest)) = _
    rw [scale_model multiply mulZero mulSucc,ih]
    rfl

/-- Observe the bounded evaluation as the full scalar sum in an additive model. -/
theorem evaluate_observed_eq [Add R] [Zero R] (f : R → G) (mapZero : f 0 = 0)
    (mapAdd : ∀ a b, f (a + b) = f a + f b)
    (assoc : ∀ a b c : G, (a + b) + c = a + (b + c))
    (comm : ∀ a b : G, a + b = b + a)
    (zeroAdd : ∀ p : G, 0 + p = p)
    (multiply : Nat → G → G) (mulZero : ∀ p : G, multiply 0 p = 0)
    (mulSucc : ∀ n p, multiply (n+1) p = p + multiply n p)
    (bits : Nat) (positive : 0 < bits) (ps : List (U256 × R)) :
    f (evaluate bits positive ps) =
      ps.foldr (fun (word,p) sum => multiply word.toNat (f p) + sum) 0 := by
  let laws : AdditiveLaws G := ⟨assoc,comm,zeroAdd,fun p => (comm p 0).trans (zeroAdd p)⟩
  have fits : ∀ pair ∈ words ps, pair.1 < (2 ^ bits) ^ fullWindows bits := by
    intro pair member
    rcases List.mem_map.mp member with ⟨⟨word,p⟩,_,rfl⟩
    exact Nat.lt_of_lt_of_le word.toNat_lt (fullWindows_covers bits positive)
  exact (horner_model f ⟨mapZero,mapAdd⟩ laws bits (fullWindows bits) (words ps) fits).trans
    (linear_model f multiply mulZero mulSucc ps)

#guard evaluate 2 (by decide) [(U256.max,2), (U256.ofNat 7,3)] == (2 * (2^256-1) + 21 : Nat)
#guard evaluate 6 (by decide) [(U256.ofNat (2^255),3), (U256.zero,99)] == (3 * 2^255 : Nat)
#guard evaluate 1 (by decide) ([] : List (U256 × Nat)) == 0


end BoundedScalars

end STFSpec.Curve.Internal.MsmKernel
