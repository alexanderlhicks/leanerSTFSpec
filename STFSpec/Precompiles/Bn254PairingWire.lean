/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import Init.Data.List.FinRange
import STFSpec.Base.IntegerBytes
import STFSpec.Curve.Point
import STFSpec.Field.Moduli
import STFSpec.Field.Quadratic
import STFSpec.Field.ReferenceDecode
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.GasMeter
import STFSpec.Vm.Core.Precompile

/-!
# BN254 pairing wire and charge

Library `EthPrecompiles`. Charge for the raw input, check its width, and expose
its packed point pairs and the final Boolean result word. The private pair loop
uses supplied point and pairing operations in the pinned source order.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§2.3 and 3–7.
-/

namespace STFSpec.Precompiles.Bn254PairingWire

open STFSpec.Base STFSpec.Vm.Core

private abbrev Admitted := { bytes : Bytes // bytes.size % 192 = 0 }
private abbrev WireField (width : Nat) := { bytes : Bytes // bytes.size = width }

private structure PairFields where
  g1 : WireField 64
  g2 : WireField 128

private def quote (base perPoint length : Nat) : Nat := perPoint * (length / 192) + base

/-- Charge the floor pair count before rejecting an incomplete pair.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:206–219`. -/
private def prepareWithPrices (base perPoint : Nat) (data : Bytes) (entry : GasMeter) :
    Except ExceptionalHalt (GasMeter × Admitted) :=
  match chargeGas entry (quote base perPoint data.size) with
  | .error problem => .error problem
  | .ok charged =>
    if width : data.size % 192 = 0 then .ok (charged, ⟨data, width⟩)
    else .error .outOfGas

private def prepare (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    Except ExceptionalHalt (GasMeter × Admitted) :=
  prepareWithPrices cfg.costs.precompileEcPairingBase cfg.costs.precompileEcPairingPerPoint data entry

private theorem prepareDenied (base perPoint : Nat) (data : Bytes) (entry : GasMeter)
    (short : entry.gasLeft < quote base perPoint data.size) :
    prepareWithPrices base perPoint data entry = .error .outOfGas := by
  simp only [prepareWithPrices, (chargeGas_eq_error_iff _ _ _).2 ⟨short, rfl⟩]

private theorem preparePaidWrongWidth (base perPoint : Nat) (data : Bytes) (entry : GasMeter)
    (enough : quote base perPoint data.size ≤ entry.gasLeft) (wrong : data.size % 192 ≠ 0) :
    prepareWithPrices base perPoint data entry = .error .outOfGas := by
  simp only [prepareWithPrices, chargeGas_of_le _ _ enough, dite_eq_right wrong]

private theorem preparePaid (base perPoint : Nat) (data : Bytes) (entry : GasMeter)
    (enough : quote base perPoint data.size ≤ entry.gasLeft) (width : data.size % 192 = 0) :
    prepareWithPrices base perPoint data entry =
      .ok ({ entry with gasLeft := entry.gasLeft - quote base perPoint data.size }, ⟨data, width⟩) := by
  simp only [prepareWithPrices, chargeGas_of_le _ _ enough, dite_eq_left width]

/-- Each admitted pair consists of the original 64-byte G1 window and 128-byte G2 window.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:220–224`. -/
private def pairFields (input : Admitted) (index : Fin (input.val.size / 192)) : PairFields :=
  let start := 192 * index.val
  have complete : start + 192 ≤ input.val.size := by
    have bound := Nat.mul_div_le input.val.size 192
    have indexBound := index.isLt
    dsimp only [start]
    omega
  { g1 := ⟨input.val.extract start (start + 64), by
      rw [Bytes.size_extract, Nat.min_eq_left (by omega : start + 64 ≤ input.val.size)]
      omega⟩
    g2 := ⟨input.val.extract (start + 64) (start + 192), by
      rw [Bytes.size_extract, Nat.min_eq_left complete]
      omega⟩ }

private theorem pairFields_toList (input : Admitted) (index : Fin (input.val.size / 192)) :
    let fields := pairFields input index
    let start := 192 * index.val
    fields.g1.val.toList = (input.val.toList.drop start).take 64 ∧
      fields.g2.val.toList = (input.val.toList.drop (start + 64)).take 128 := by
  simp only [pairFields, Bytes.toList_extract, Nat.add_sub_cancel_left,
    Nat.add_sub_add_left, Nat.reduceSub, and_self]

/-- The Boolean pairing result as a 32-byte big-endian word.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:234–237`. -/
private def pairingOutput (accepted : Bool) : Bytes := (U256.ofNat accepted.toNat).toBeBytes32.toBytes

private theorem pairingOutput_size (accepted : Bool) : (pairingOutput accepted).size = 32 :=
  FixedBytes.size_toBytes _

private theorem pairingOutput_toList (accepted : Bool) : (pairingOutput accepted).toList =
    List.replicate 31 0 ++ [UInt8.ofNat accepted.toNat] := by
  cases accepted <;> decide

/-! ## BN254 G2 reference decoder -/

open STFSpec.Curve STFSpec.Field

private local instance : FieldModulus Bn254.q where
  one_lt := by decide
  sqrtExp? := none

private abbrev Fq := PrimeFieldRef Bn254.q

private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩

private local instance : QuadNonResidue Fq where
  beta := -1

private abbrev Fq2 := Fp2 Fq
private abbrev G2 := Proj Fq2

private local instance (n : Nat) : OfNat Fq2 n := ⟨⟨PrimeFieldRef.ofNat n, 0⟩⟩
private local instance : Add Fq2 := ⟨Fp2.add⟩
private local instance : Sub Fq2 := ⟨Fp2.sub⟩
private local instance : Mul Fq2 := ⟨Fp2.mul⟩

private theorem fq2Ext (a b : Fq2) : a = b ↔ a.c0 = b.c0 ∧ a.c1 = b.c1 := by
  cases a
  cases b
  simp

private local instance : DecidableEq Fq2 := fun a b ↦
  decidable_of_iff (a.c0 = b.c0 ∧ a.c1 = b.c1) (fq2Ext a b).symm

/-- The twist coefficient in real, imaginary order.
Pinned py-ecc `optimized_bn128/optimized_curve.py:28–31`. -/
private def g2Twist : Weierstrass Fq2 :=
  ⟨0, ⟨19485874751759354771024239261021720505790618469301721065564631296452457478373,
        266929791119991161246907387137283842545076965332900288569378510910307636690⟩⟩

private theorem g2Twist_coefficient : g2Twist.b * (⟨9, 1⟩ : Fq2) = 3 := by decide

/-- Test the decoded point at the G2 subgroup stage.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:229–230`. -/
private def g2InSubgroup (point : G2) : Bool :=
  point.inSubgroup g2Twist Bn254.r

private theorem g2InSubgroup_eq (point : G2) :
    g2InSubgroup point = (Proj.mulNat g2Twist point Bn254.r).isInfinity :=
  rfl

private def coordinateWord {width : Nat} (data : WireField width) (start : Nat) : Bytes :=
  data.val.extract start (start + 32)

private theorem coordinateWord_bytes {width : Nat} (data : WireField width) (start : Nat) :
    (coordinateWord data start).toList = (data.val.toList.drop start).take 32 := by
  simp [coordinateWord, Bytes.toList_extract]

private theorem coordinateWord_size {width : Nat} (data : WireField width) (start : Nat) (fits : start + 32 ≤ width) :
    (coordinateWord data start).size = 32 := by
  rw [coordinateWord, Bytes.size_extract, data.property, Nat.min_eq_left fits, Nat.add_sub_cancel_left]

private def readCoordinate {width : Nat} (data : WireField width) (start : Nat) : Option Fq :=
  PrimeFieldRef.ofBytesBE? (coordinateWord data start).toByteArray

private theorem readCoordinate_eq_some_iff {width : Nat} (data : WireField width) (start : Nat) (coordinate : Fq) :
    readCoordinate data start = some coordinate ↔
      Uint.ofBeBytes (coordinateWord data start) < Bn254.q ∧
      coordinate.toNat = Uint.ofBeBytes (coordinateWord data start) := by
  simp only [readCoordinate, PrimeFieldRef.ofBytesBE?_eq_some_iff, Bytes.ofByteArray_toByteArray]

private abbrev G1 := Proj Fq

private def g1Curve : Weierstrass Fq := ⟨0, 3⟩

private def wireG1Point (x y : Fq) : G1 :=
  ⟨x, y, if x = 0 ∧ y = 0 then 0 else 1⟩

private def g1Candidate (data : WireField 64) : Option G1 := do
  let x ← readCoordinate data 0
  let y ← readCoordinate data 32
  pure (wireG1Point x y)

/-- Read the two canonical G1 coordinates from the admitted pair field.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:40–83,223`. -/
private def bytesToG1 (data : WireField 64) : Except ExceptionalHalt G1 :=
  match g1Candidate data with
  | none => .error .invalidParameter
  | some point =>
    if point.isOnCurve g1Curve then .ok point else .error .invalidParameter

private theorem bytesToG1_eq_ok_iff (data : WireField 64) (point : G1) :
    bytesToG1 data = .ok point ↔
      g1Candidate data = some point ∧ Proj.isOnCurve g1Curve point = true := by
  cases candidate : g1Candidate data with
  | none =>
    rw [bytesToG1, candidate]
    constructor
    · intro same
      cases same
    · rintro ⟨same, _⟩
      cases same
  | some decoded =>
    rw [bytesToG1, candidate]
    change (if Proj.isOnCurve g1Curve decoded then (.ok decoded : Except ExceptionalHalt G1)
      else .error .invalidParameter) = .ok point ↔ _
    constructor
    · intro same
      by_cases valid : Proj.isOnCurve g1Curve decoded = true
      · rw [ite_eq_left valid] at same
        have equal : decoded = point := Except.ok.inj same
        exact ⟨congrArg some equal, equal ▸ valid⟩
      · rw [ite_eq_right valid] at same
        cases same
    · rintro ⟨equal, valid⟩
      have same := Option.some.inj equal
      cases same
      rw [ite_eq_left valid]

/-- Test the decoded point at the G1 subgroup stage.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:227–228`. -/
private def g1InSubgroup (point : G1) : Bool :=
  point.inSubgroup g1Curve Bn254.r

private theorem g1InSubgroup_eq (point : G1) :
    g1InSubgroup point = (Proj.mulNat g1Curve point Bn254.r).isInfinity :=
  rfl

private def wireG2Point (xIm xRe yIm yRe : Fq) : G2 :=
  let x : Fq2 := ⟨xRe, xIm⟩
  let y : Fq2 := ⟨yRe, yIm⟩
  ⟨x, y, if x = 0 ∧ y = 0 then 0 else 1⟩

private theorem wireG2Point_coordinates (xIm xRe yIm yRe : Fq) :
    let p := wireG2Point xIm xRe yIm yRe
    p.x.c0 = xRe ∧ p.x.c1 = xIm ∧ p.y.c0 = yRe ∧ p.y.c1 = yIm ∧
      p.z = (if p.x = 0 ∧ p.y = 0 then 0 else 1) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  by_cases zero : (⟨xRe, xIm⟩ : Fq2) = 0 ∧ (⟨yRe, yIm⟩ : Fq2) = 0 <;>
    simp only [wireG2Point, zero]

private theorem wireG2Point_allZero : wireG2Point 0 0 0 0 = (⟨0, 0, 0⟩ : G2) := rfl

private def g2Candidate (data : WireField 128) : Option G2 := do
  let xIm ← readCoordinate data 0
  let xRe ← readCoordinate data 32
  let yIm ← readCoordinate data 64
  let yRe ← readCoordinate data 96
  pure (wireG2Point xIm xRe yIm yRe)

private theorem g2Candidate_eq_some_iff (data : WireField 128) (point : G2) :
    g2Candidate data = some point ↔ ∃ xIm xRe yIm yRe : Fq,
      readCoordinate data 0 = some xIm ∧ readCoordinate data 32 = some xRe ∧
      readCoordinate data 64 = some yIm ∧ readCoordinate data 96 = some yRe ∧
      wireG2Point xIm xRe yIm yRe = point := by
  simp only [g2Candidate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨xIm, h0, xRe, h1, yIm, h2, yRe, h3, hp⟩
    exact ⟨xIm, xRe, yIm, yRe, h0, h1, h2, h3, hp⟩
  · rintro ⟨xIm, xRe, yIm, yRe, h0, h1, h2, h3, hp⟩
    exact ⟨xIm, h0, xRe, h1, yIm, h2, yRe, h3, hp⟩

/-- Read four canonical coefficients, then admit exactly the points on the twist.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:86–137`. -/
private def bytesToG2 (data : WireField 128) : Except ExceptionalHalt G2 :=
  match g2Candidate data with
  | none => .error .invalidParameter
  | some point =>
    if Proj.isOnCurve g2Twist point then .ok point else .error .invalidParameter

private theorem bytesToG2_eq_ok_iff (data : WireField 128) (point : G2) :
    bytesToG2 data = .ok point ↔
      g2Candidate data = some point ∧ Proj.isOnCurve g2Twist point = true := by
  cases candidate : g2Candidate data with
  | none =>
    rw [bytesToG2, candidate]
    constructor
    · intro same
      cases same
    · rintro ⟨same, _⟩
      cases same
  | some decoded =>
    rw [bytesToG2, candidate]
    change (if Proj.isOnCurve g2Twist decoded then (.ok decoded : Except ExceptionalHalt G2)
      else .error .invalidParameter) = .ok point ↔ _
    constructor
    · intro same
      by_cases valid : Proj.isOnCurve g2Twist decoded = true
      · rw [ite_eq_left valid] at same
        have equal : decoded = point := Except.ok.inj same
        exact ⟨congrArg some equal, equal ▸ valid⟩
      · rw [ite_eq_right valid] at same
        cases same
    · rintro ⟨equal, valid⟩
      have same := Option.some.inj equal
      cases same
      rw [ite_eq_left valid]

private theorem bytesToG2_eq_error_iff (data : WireField 128) :
    bytesToG2 data = .error .invalidParameter ↔
      g2Candidate data = none ∨
      ∃ point, g2Candidate data = some point ∧ Proj.isOnCurve g2Twist point = false := by
  cases candidate : g2Candidate data with
  | none =>
    rw [bytesToG2, candidate]
    exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | some point =>
    rw [bytesToG2, candidate]
    change (if Proj.isOnCurve g2Twist point then (.ok point : Except ExceptionalHalt G2)
      else .error .invalidParameter) = .error .invalidParameter ↔ _
    constructor
    · intro rejected
      cases valid : Proj.isOnCurve g2Twist point with
      | false => exact Or.inr ⟨point, rfl, valid⟩
      | true =>
        rw [valid] at rejected
        cases rejected
    · rintro (missing | ⟨decoded, equal, invalid⟩)
      · cases missing
      · have same := Option.some.inj equal
        cases same
        rw [invalid] <;> rfl

private theorem bytesToG2_read_graph (data : WireField 128) (point : G2) :
    bytesToG2 data = .ok point ↔
      (∃ xIm xRe yIm yRe : Fq,
        (Uint.ofBeBytes (coordinateWord data 0) < Bn254.q ∧
          xIm.toNat = Uint.ofBeBytes (coordinateWord data 0)) ∧
        (Uint.ofBeBytes (coordinateWord data 32) < Bn254.q ∧
          xRe.toNat = Uint.ofBeBytes (coordinateWord data 32)) ∧
        (Uint.ofBeBytes (coordinateWord data 64) < Bn254.q ∧
          yIm.toNat = Uint.ofBeBytes (coordinateWord data 64)) ∧
        (Uint.ofBeBytes (coordinateWord data 96) < Bn254.q ∧
          yRe.toNat = Uint.ofBeBytes (coordinateWord data 96)) ∧
        wireG2Point xIm xRe yIm yRe = point) ∧ Proj.isOnCurve g2Twist point = true := by
  rw [bytesToG2_eq_ok_iff, g2Candidate_eq_some_iff]
  constructor
  · rintro ⟨⟨xIm, xRe, yIm, yRe, h0, h1, h2, h3, equal⟩, valid⟩
    exact ⟨⟨xIm, xRe, yIm, yRe, (readCoordinate_eq_some_iff _ _ _).1 h0,
      (readCoordinate_eq_some_iff _ _ _).1 h1, (readCoordinate_eq_some_iff _ _ _).1 h2,
      (readCoordinate_eq_some_iff _ _ _).1 h3, equal⟩, valid⟩
  · rintro ⟨⟨xIm, xRe, yIm, yRe, h0, h1, h2, h3, equal⟩, valid⟩
    exact ⟨⟨xIm, xRe, yIm, yRe, (readCoordinate_eq_some_iff _ _ _).2 h0,
      (readCoordinate_eq_some_iff _ _ _).2 h1, (readCoordinate_eq_some_iff _ _ _).2 h2,
      (readCoordinate_eq_some_iff _ _ _).2 h3, equal⟩, valid⟩

/-! ## Ordered pairing fold -/

private abbrev count (input : Admitted) := input.val.size / 192

private structure Providers (ε P Q Product : Type) where
  decodeG1 : WireField 64 → Except ε P
  decodeG2 : WireField 128 → Except ε Q
  subgroupG1 : P → Bool
  subgroupG2 : Q → Bool
  one : Product
  accumulate : Product → Q → P → Product
  equalsOne : Product → Bool

private inductive Stage where
  | g1
  | g2
  | subgroupG1
  | subgroupG2
  | pairing

private local instance : DecidableEq Stage := fun left right ↦ by
  cases left <;> cases right
  all_goals first | exact isTrue rfl | exact isFalse (fun same ↦ nomatch same)

private abbrev Visit := Nat × Stage
private abbrev Read (α : Type) := Except ExceptionalHalt α
private abbrev Checked (α : Type) := Read α × List Visit

/-- Decode G1 and G2, check both subgroups, then multiply the pair contribution.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:220–232`. -/
private def step {ε P Q Product : Type} (p : Providers ε P Q Product) (product : Product)
    (pair : PairFields) : Read Product :=
  match p.decodeG1 pair.g1 with
  | .error _ => .error .outOfGas
  | .ok point₁ =>
    match p.decodeG2 pair.g2 with
    | .error _ => .error .outOfGas
    | .ok point₂ =>
      if p.subgroupG1 point₁ then
        if p.subgroupG2 point₂ then .ok (p.accumulate product point₂ point₁)
        else .error .outOfGas
      else .error .outOfGas

private def observedStep {ε P Q Product : Type} (p : Providers ε P Q Product) (product : Product)
    (pair : PairFields) (i : Nat) : Checked Product :=
  match p.decodeG1 pair.g1 with
  | .error _ => (.error .outOfGas, [(i, .g1)])
  | .ok point₁ =>
    match p.decodeG2 pair.g2 with
    | .error _ => (.error .outOfGas, [(i, .g1), (i, .g2)])
    | .ok point₂ =>
      if p.subgroupG1 point₁ then
        if p.subgroupG2 point₂ then
          (.ok (p.accumulate product point₂ point₁),
            [(i, .g1), (i, .g2), (i, .subgroupG1), (i, .subgroupG2), (i, .pairing)])
        else (.error .outOfGas, [(i, .g1), (i, .g2), (i, .subgroupG1), (i, .subgroupG2)])
      else (.error .outOfGas, [(i, .g1), (i, .g2), (i, .subgroupG1)])

private theorem stepErases {ε P Q Product : Type} (p : Providers ε P Q Product) (product : Product)
    (pair : PairFields) (i : Nat) : (observedStep p product pair i).1 = step p product pair := by
  cases first : p.decodeG1 pair.g1 with
  | error problem => simp only [observedStep, step, first]
  | ok point₁ =>
    cases second : p.decodeG2 pair.g2 with
    | error problem => simp only [observedStep, step, first, second]
    | ok point₂ =>
      simp only [observedStep, step, first, second]
      cases p.subgroupG1 point₁ with
      | false => rfl
      | true => cases p.subgroupG2 point₂ <;> rfl

private def observedFold {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted) :
    List (Fin (count input)) → Product → Checked Product
  | [], init => (.ok init, [])
  | i :: later, init =>
    match observedStep p init (pairFields input i) i.val with
    | (.error failure, reached) => (.error failure, reached)
    | (.ok next, reached) =>
      let (reply, rest) := observedFold p input later next
      (reply, reached ++ rest)

private theorem observedFoldErases {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted)
    (indices : List (Fin (count input))) (init : Product) :
    (observedFold p input indices init).1 = indices.foldlM (fun product i ↦ step p product (pairFields input i)) init := by
  induction indices generalizing init with
  | nil => rfl
  | cons i later ih =>
    simp only [observedFold, List.foldlM_cons, ← stepErases p init (pairFields input i) i.val]
    generalize observedStep p init (pairFields input i) i.val = observed
    obtain ⟨error | product, events⟩ := observed
    · rfl
    · exact ih product

private theorem observedFoldAppend {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted)
    (prior later : List (Fin (count input))) (init : Product) :
    observedFold p input (prior ++ later) init =
      match observedFold p input prior init with
      | (.error failure, atFailure) => (.error failure, atFailure)
      | (.ok product, reached) =>
        let (reply, rest) := observedFold p input later product
        (reply, reached ++ rest) := by
  induction prior generalizing init with
  | nil =>
    simp only [List.nil_append, observedFold]
  | cons i prior ih =>
    simp only [List.cons_append, observedFold]
    generalize observedStep p init (pairFields input i) i.val = observed
    obtain ⟨error | product, reached⟩ := observed
    · rfl
    · dsimp only
      rw [ih product]
      cases observedFold p input prior product with
      | mk reply priorTrace =>
        cases reply with
        | error failure => rfl
        | ok value =>
          cases observedFold p input later value
          simp only [List.append_assoc]

private theorem firstPairFailure {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted)
    (prior later : List (Fin (count input))) (i : Fin (count input)) (init product : Product)
    (failure : ExceptionalHalt) (earlierEvents events : List Visit)
    (reached : observedFold p input prior init = (.ok product, earlierEvents))
    (failed : observedStep p product (pairFields input i) i.val = (.error failure, events)) :
    observedFold p input (prior ++ i :: later) init = (.error failure, earlierEvents ++ events) := by
  rw [observedFoldAppend, reached]
  simp only [observedFold, failed]

private def foldPairs {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted) : Read Product :=
  Fin.foldlM (count input) (fun product i ↦ step p product (pairFields input i)) p.one

private theorem foldPairsModel {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted) :
    (observedFold p input (List.finRange (count input)) p.one).1 = foldPairs p input := by
  rw [foldPairs, Fin.foldlM_eq_foldlM_finRange]
  exact observedFoldErases p input _ _

private def complete {Product : Type} (paid : GasMeter) (isOne : Product → Bool) :
    Read Product → PrecompileResult
  | .error failure => .halt failure
  | .ok product => .ok paid (pairingOutput (isOne product))

private def route {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  match prepare cfg data entry with
  | .error failure => .halt failure
  | .ok (paid, input) =>
    if count input = 0 then .ok paid (pairingOutput true)
    else complete paid p.equalsOne (foldPairs p input)

private def observedRoute {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (data : Bytes) (entry : GasMeter) : PrecompileResult × List Visit :=
  match prepare cfg data entry with
  | .error failure => (.halt failure, [])
  | .ok (paid, input) =>
    if count input = 0 then (.ok paid (pairingOutput true), [])
    else
      let (reply, visits) := observedFold p input (List.finRange (count input)) p.one
      (complete paid p.equalsOne reply, visits)

private theorem routeRefinesOrdered {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (data : Bytes) (entry : GasMeter) : (observedRoute p cfg data entry).1 = route p cfg data entry := by
  cases admitted : prepare cfg data entry with
  | error failure => simp only [observedRoute, route, admitted]
  | ok returned =>
    obtain ⟨paid, input⟩ := returned
    simp only [observedRoute, route, admitted]
    split
    · rfl
    · change complete paid p.equalsOne (observedFold p input (List.finRange (count input)) p.one).1 = _
      rw [foldPairsModel]

private theorem quoteEmpty (base perPoint : Nat) :
    quote base perPoint Bytes.empty.size = base := by
  change perPoint * 0 + base = base
  simp only [Nat.mul_zero, Nat.zero_add]

private theorem routeEmpty {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (entry : GasMeter) (paid : cfg.costs.precompileEcPairingBase ≤ entry.gasLeft) :
    observedRoute p cfg Bytes.empty entry =
      (.ok { entry with gasLeft := entry.gasLeft - cfg.costs.precompileEcPairingBase } (pairingOutput true), []) := by
  let price := quote cfg.costs.precompileEcPairingBase cfg.costs.precompileEcPairingPerPoint Bytes.empty.size
  have enough : price ≤ entry.gasLeft := by simpa only [price, quoteEmpty] using paid
  let admissible : Admitted := ⟨Bytes.empty, by decide⟩
  have admitted : prepare cfg Bytes.empty entry =
      .ok ({ entry with gasLeft := entry.gasLeft - price }, admissible) :=
    preparePaid _ _ _ _ enough (by decide)
  have zero : count admissible = 0 := by
    change Bytes.empty.size / 192 = 0
    rw [Bytes.size_empty, Nat.zero_div]
  simp only [observedRoute, admitted, zero, ite_true, price, quoteEmpty]

/-- Successful preparation preserves every meter field except execution gas,
which does not increase. -/
private theorem paymentMeter (cfg : VmConfig) (data : Bytes) (entry paid : GasMeter)
    (input : Admitted) (output : Bytes)
    (reached : prepare cfg data entry = .ok (paid, input)) :
    MeterOk entry (.ok paid output) := by
  let base := cfg.costs.precompileEcPairingBase
  let perPoint := cfg.costs.precompileEcPairingPerPoint
  let price := quote base perPoint data.size
  change prepareWithPrices base perPoint data entry = _ at reached
  by_cases enough : price ≤ entry.gasLeft
  · by_cases width : data.size % 192 = 0
    · have signed := preparePaid base perPoint data entry enough width
      have meter : {entry with gasLeft := entry.gasLeft - price} = paid :=
        (Prod.mk.inj (Except.ok.inj (signed.symm.trans reached))).1
      rw [← meter]
      exact ⟨Nat.sub_le _ _, by cases entry <;> rfl⟩
    · rw [preparePaidWrongWidth base perPoint data entry enough width] at reached
      cases reached
  · rw [prepareDenied base perPoint data entry (Nat.lt_of_not_ge enough)] at reached
    cases reached

/-- Every route result satisfies `MeterOk` for the entry meter, for any supplied providers. -/
private theorem routeMeterOk {ε P Q Product : Type} (providers : Providers ε P Q Product)
    (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    MeterOk entry (route providers cfg data entry) := by
  rw [route]
  generalize prepared : prepare cfg data entry = admission
  cases admission with
  | error halt => exact True.intro
  | ok pairPaid =>
    obtain ⟨paid, input⟩ := pairPaid
    change MeterOk entry (if count input = 0 then
      .ok paid (pairingOutput true)
      else complete paid providers.equalsOne (foldPairs providers input))
    by_cases empty : count input = 0
    · rw [ite_eq_left empty]
      exact paymentMeter cfg data entry paid input _ prepared
    · rw [ite_eq_right empty, complete.eq_def]
      cases foldPairs providers input with
      | error failure => exact True.intro
      | ok product => exact paymentMeter cfg data entry paid input _ prepared

/-- The raw route result paired with its `MeterOk` proof for the entry meter. -/
private def certifiedPairingResult {ε P Q Product : Type}
    (providers : Providers ε P Q Product) (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    {result : PrecompileResult // MeterOk entry result} :=
  ⟨route providers cfg data entry, routeMeterOk providers cfg data entry⟩

/-- The selected action projects its certified pure result in any monad. -/
private def certifiedPairingAction {m : Type → Type} [Monad m] {ε P Q Product : Type}
    (providers : Providers ε P Q Product) (cfg : VmConfig) : PrecompileFn m :=
  fun data entry ↦ Subtype.val <$> (pure (certifiedPairingResult providers cfg data entry) : m _)

/-- The exact projected action factors through the shared meter predicate. -/
private theorem certifiedPairingSatisfies {m : Type → Type} [Monad m] {ε P Q Product : Type}
    (providers : Providers ε P Q Product) (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    SatisfiesM (MeterOk entry) (certifiedPairingAction (m := m) providers cfg data entry) :=
  ⟨pure (certifiedPairingResult providers cfg data entry), rfl⟩

/-- In a lawful monad the action is `pure` of the raw route result. -/
private theorem certifiedPairingAction_eq_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    {ε P Q Product : Type} (providers : Providers ε P Q Product) (cfg : VmConfig)
    (data : Bytes) (entry : GasMeter) :
    certifiedPairingAction (m := m) providers cfg data entry =
      pure (route providers cfg data entry) := by
  simp only [certifiedPairingAction, map_pure, certifiedPairingResult]

/-! ## Controls -/

private def entry (gas : Nat) : GasMeter := ⟨gas, 13, 17, -19, 23, 29⟩

private def isOutOfGas (base perPoint length gas : Nat) : Bool :=
  match prepareWithPrices base perPoint (Bytes.generate length (fun _ ↦ 0)) (entry gas) with
  | .error .outOfGas => true
  | _ => false

#guard [0, 1, 191, 192, 193, 383, 384, 385].map (quote 45000 34000) ==
  [45000, 45000, 45000, 79000, 79000, 79000, 113000, 113000]
#guard isOutOfGas 45000 34000 0 44999
#guard isOutOfGas 45000 34000 191 45001
#guard isOutOfGas 45000 34000 192 78999
#guard isOutOfGas 45000 34000 193 78999
#guard isOutOfGas 45000 34000 193 79003
#guard isOutOfGas 45000 34000 383 79003
#guard isOutOfGas 45000 34000 385 113004
#guard isOutOfGas 7 11 193 17
#guard isOutOfGas 7 11 193 19

private def hasPaidMeter (meter : GasMeter) (gas : Nat) : Bool :=
  meter.gasLeft == gas && meter.stateGasLeft == 13 && meter.stateGasBaseline == 17 &&
    meter.refundCounter == -19 && meter.stateGasSpilled == 23 && meter.stateGasCommittedSpill == 29

#guard
  match prepareWithPrices 45000 34000 Bytes.empty (entry 45000) with
  | .error _ => false
  | .ok (meter, input) => hasPaidMeter meter 0 && input.val.size == 0 &&
      (pairingOutput true).toList == List.replicate 31 0 ++ [1]

#guard
  let bytes := Bytes.generate 192 (fun _ ↦ 0)
  match prepareWithPrices 7 11 bytes (entry 19) with
  | .error _ => false
  | .ok (meter, input) => hasPaidMeter meter 1 && input.val.toList == bytes.toList

private def sentinel : Bytes :=
  Bytes.generate 192 UInt8.ofNat ++ Bytes.generate 192 (fun i ↦ UInt8.ofNat (255 - i))

private theorem sentinel_size : sentinel.size = 384 := by
  simp only [sentinel, Bytes.size_append, Bytes.size_generate]

#guard
  let input : Admitted := ⟨sentinel, by rw [sentinel_size] <;> decide⟩
  let first := pairFields input ⟨0, by change 0 < sentinel.size / 192; rw [sentinel_size] <;> decide⟩
  let second := pairFields input ⟨1, by change 1 < sentinel.size / 192; rw [sentinel_size] <;> decide⟩
  first.g1.val.toList == (List.range' 0 64).map UInt8.ofNat &&
    first.g2.val.toList == (List.range' 64 128).map UInt8.ofNat &&
    second.g1.val.toList == (List.range' 0 64).map (fun i ↦ UInt8.ofNat (255 - i)) &&
    second.g2.val.toList == (List.range' 64 128).map (fun i ↦ UInt8.ofNat (255 - i))

#guard (pairingOutput false).toList == List.replicate 32 0

private def testPoint (rejectSecond : Bool) : Providers Unit UInt8 UInt8 (List (UInt8 × UInt8)) where
  decodeG1 field := .ok (field.val.toList.headD 0)
  decodeG2 field :=
    let byte := field.val.toList.headD 0
    if rejectSecond && byte == 191 then .error () else .ok byte
  subgroupG1 := fun _ ↦ true
  subgroupG2 := fun _ ↦ true
  one := []
  accumulate points q p := points ++ [(p, q)]
  equalsOne := fun _ ↦ true

#guard
  let input : Admitted := ⟨sentinel, by rw [sentinel_size] <;> decide⟩
  match foldPairs (testPoint false) input with
  | .ok points => points == [(0, 64), (255, 191)]
  | .error _ => false

#guard
  let input : Admitted := ⟨sentinel, by rw [sentinel_size] <;> decide⟩
  let (result, visits) := observedFold (testPoint true) input (List.finRange (count input)) []
  match result with
  | .error .outOfGas => decide (visits =
      [(0, .g1), (0, .g2), (0, .subgroupG1), (0, .subgroupG2), (0, .pairing), (1, .g1), (1, .g2)])
  | _ => false


private def testCoordinate (value : Nat) : Bytes :=
  (U256.ofNat value).toBeBytes32.toBytes

private def g1TestWire (x y : Nat) : WireField 64 :=
  ⟨testCoordinate x ++ testCoordinate y, by
    simp only [testCoordinate, Bytes.size_append, FixedBytes.size_toBytes]⟩

private def g2TestWire (xIm xRe yIm yRe : Nat) : WireField 128 :=
  ⟨testCoordinate xIm ++ testCoordinate xRe ++ testCoordinate yIm ++ testCoordinate yRe, by
    simp only [testCoordinate, Bytes.size_append, FixedBytes.size_toBytes]⟩

private def g1TestAccepts (wire : WireField 64) (coordinates : List Nat) : Bool :=
  match bytesToG1 wire with
  | .error _ => false
  | .ok point =>
    [point.x.toNat, point.y.toNat, point.z.toNat] == coordinates && g1InSubgroup point

private def g1TestRejects (wire : WireField 64) : Bool :=
  match bytesToG1 wire with
  | .error .invalidParameter => true
  | _ => false

#guard g1TestAccepts (g1TestWire 0 0) [0, 0, 0]
#guard g1TestAccepts (g1TestWire 1 2) [1, 2, 1]
#guard g1TestRejects (g1TestWire Bn254.q 2)
#guard g1TestRejects (g1TestWire 1 Bn254.q)
#guard g1TestRejects (g1TestWire 2 1)

private def g2TestCoordinates (point : G2) : List Nat :=
  [point.x.c0.toNat, point.x.c1.toNat, point.y.c0.toNat, point.y.c1.toNat,
    point.z.c0.toNat, point.z.c1.toNat]

private def g2TestReads (wire : WireField 128) (coordinates : List Nat) : Bool :=
  match bytesToG2 wire with
  | .error _ => false
  | .ok point => g2TestCoordinates point == coordinates

private def g2TestFieldRejects (wire : WireField 128) : Bool :=
  match g2Candidate wire, bytesToG2 wire with
  | none, .error .invalidParameter => true
  | _, _ => false

private def g2TestCurveRejects (wire : WireField 128) : Bool :=
  match g2Candidate wire, bytesToG2 wire with
  | some point, .error .invalidParameter => !Proj.isOnCurve g2Twist point
  | _, _ => false

/- EELS `tests/byzantium/eip197_ec_pairing/spec.py:48–57` at the pin. -/
private def g2TestGenerator : WireField 128 :=
  g2TestWire 0x198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c2
    0x1800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed
    0x090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b
    0x12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa

private def g2TestGeneratorCoordinates : List Nat :=
  [0x1800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed,
    0x198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c2,
    0x12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa,
    0x090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b, 1, 0]

#guard g2TestReads (g2TestWire 0 0 0 0) [0, 0, 0, 0, 0, 0]
#guard g2TestReads g2TestGenerator g2TestGeneratorCoordinates

#guard g2TestFieldRejects (g2TestWire Bn254.q 0 0 0)
#guard g2TestFieldRejects (g2TestWire 0 Bn254.q 0 0)
#guard g2TestFieldRejects (g2TestWire 0 0 Bn254.q 0)
#guard g2TestFieldRejects (g2TestWire 0 0 0 Bn254.q)
#guard g2TestCurveRejects (g2TestWire (Bn254.q - 1) 0 0 0)
#guard g2TestCurveRejects (g2TestWire
  0x1800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed
  0x198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c2
  0x090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b
  0x12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa)

/- This point from `test_ecpairing_fuzzed.py:2946–2952` passes the curve test
   and fails the subsequent subgroup test. -/
private def g2TestOutsideSubgroup : WireField 128 :=
  g2TestWire 0xff0a69a42c284614e3d7de26b3f9b2f3c71ff6 0
    0x1e2c7f9d6a525b6af5dad683c5e6408661da29780860c3209b2dddcad5a88795
    0x033123665850406fc2428227bbb3509fc71c911cf41623de1605cd3e0a281b90

#guard g2TestReads g2TestOutsideSubgroup
  [0, 0xff0a69a42c284614e3d7de26b3f9b2f3c71ff6,
   0x033123665850406fc2428227bbb3509fc71c911cf41623de1605cd3e0a281b90,
   0x1e2c7f9d6a525b6af5dad683c5e6408661da29780860c3209b2dddcad5a88795, 1, 0]

private def pointTestProviders : Providers ExceptionalHalt G1 G2 (List (List Nat)) where
  decodeG1 := bytesToG1
  decodeG2 := bytesToG2
  subgroupG1 := g1InSubgroup
  subgroupG2 := g2InSubgroup
  one := []
  accumulate points point _ := points ++ [g2TestCoordinates point]
  equalsOne := fun _ ↦ true

private def testPairs (p : WireField 64) (q : WireField 128)
    (nextP : WireField 64) (nextQ : WireField 128) : Admitted :=
  ⟨p.val ++ q.val ++ nextP.val ++ nextQ.val, by
    simp only [Bytes.size_append, p.property, q.property, nextP.property, nextQ.property]⟩

private def g2TestPairs (first second : WireField 128) : Admitted :=
  let infinity := g1TestWire 0 0
  testPairs infinity first infinity second

#guard
  let input := g2TestPairs (g2TestWire 0 0 0 0) g2TestGenerator
  match foldPairs pointTestProviders input with
  | .ok points => points == [[0, 0, 0, 0, 0, 0], g2TestGeneratorCoordinates]
  | .error _ => false

#guard
  let input := g2TestPairs g2TestGenerator (g2TestWire Bn254.q 0 0 0)
  let (result, visits) := observedFold pointTestProviders input (List.finRange (count input)) []
  match result with
  | .error .outOfGas => decide (visits =
      [(0, .g1), (0, .g2), (0, .subgroupG1), (0, .subgroupG2), (0, .pairing), (1, .g1), (1, .g2)])
  | _ => false

#guard
  let input := g2TestPairs g2TestGenerator g2TestOutsideSubgroup
  let (result, visits) := observedFold pointTestProviders input (List.finRange (count input)) []
  match result with
  | .error .outOfGas => decide (visits =
      [(0, .g1), (0, .g2), (0, .subgroupG1), (0, .subgroupG2), (0, .pairing),
       (1, .g1), (1, .g2), (1, .subgroupG1), (1, .subgroupG2)])
  | _ => false

#guard
  let input := testPairs (g1TestWire 1 2) g2TestGenerator (g1TestWire Bn254.q 2) g2TestGenerator
  let (result, visits) := observedFold pointTestProviders input (List.finRange (count input)) []
  match result with
  | .error .outOfGas => decide (visits =
      [(0, .g1), (0, .g2), (0, .subgroupG1), (0, .subgroupG2), (0, .pairing), (1, .g1)])
  | _ => false

end STFSpec.Precompiles.Bn254PairingWire
