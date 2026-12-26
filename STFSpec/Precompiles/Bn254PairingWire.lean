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

/-- Packed input bytes whose size is a whole number of 192-byte pairs. -/
private abbrev Admitted := { bytes : Bytes // bytes.size % 192 = 0 }
/-- Packed bytes whose size is exactly `width`. -/
private abbrev WireField (width : Nat) := { bytes : Bytes // bytes.size = width }

/-- The packed G1 and G2 windows of one pair, at widths 64 and 128. -/
private structure PairFields where
  g1 : WireField 64
  g2 : WireField 128

/-- The execution charge for `length` input bytes: `perPoint` for each complete 192-byte
pair, plus `base`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:209–215`. -/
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

/-- `prepareWithPrices` at the configured `precompileEcPairingBase` and
`precompileEcPairingPerPoint` prices. -/
private def prepare (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    Except ExceptionalHalt (GasMeter × Admitted) :=
  prepareWithPrices cfg.costs.precompileEcPairingBase cfg.costs.precompileEcPairingPerPoint
    data entry

/-- Gas below the quote halts with `.outOfGas` at any input width. -/
private theorem prepareDenied (base perPoint : Nat) (data : Bytes) (entry : GasMeter)
    (short : entry.gasLeft < quote base perPoint data.size) :
    prepareWithPrices base perPoint data entry = .error .outOfGas := by
  simp only [prepareWithPrices, (chargeGas_eq_error_iff _ _ _).2 ⟨short, rfl⟩]

/-- With the quote paid, a width that is not a multiple of 192 halts with `.outOfGas`. -/
private theorem preparePaidWrongWidth (base perPoint : Nat) (data : Bytes) (entry : GasMeter)
    (enough : quote base perPoint data.size ≤ entry.gasLeft) (wrong : data.size % 192 ≠ 0) :
    prepareWithPrices base perPoint data entry = .error .outOfGas := by
  simp only [prepareWithPrices, chargeGas_of_le _ _ enough, dite_eq_right wrong]

/-- With the quote paid and a width that is a multiple of 192, the result is the entry meter
with only `gasLeft` debited by the quote, together with the original bytes. -/
private theorem preparePaid (base perPoint : Nat) (data : Bytes) (entry : GasMeter)
    (enough : quote base perPoint data.size ≤ entry.gasLeft) (width : data.size % 192 = 0) :
    prepareWithPrices base perPoint data entry =
      .ok ({ entry with gasLeft := entry.gasLeft - quote base perPoint data.size },
        ⟨data, width⟩) := by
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

/-- The G1 window holds the 64 bytes from `192 * index`, and the G2 window holds the next
128 bytes. -/
private theorem pairFields_toList (input : Admitted) (index : Fin (input.val.size / 192)) :
    let fields := pairFields input index
    let start := 192 * index.val
    fields.g1.val.toList = (input.val.toList.drop start).take 64 ∧
      fields.g2.val.toList = (input.val.toList.drop (start + 64)).take 128 := by
  simp only [pairFields, Bytes.toList_extract, Nat.add_sub_cancel_left,
    Nat.add_sub_add_left, Nat.reduceSub, and_self]

/-- The Boolean pairing result as a 32-byte big-endian word.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:234–237`. -/
private def pairingOutput (accepted : Bool) : Bytes :=
  (U256.ofNat accepted.toNat).toBeBytes32.toBytes

/-- The result word has 32 bytes. -/
private theorem pairingOutput_size (accepted : Bool) : (pairingOutput accepted).size = 32 :=
  FixedBytes.size_toBytes _

/-- The result word is 31 zero bytes followed by `accepted.toNat` as one byte. -/
private theorem pairingOutput_toList (accepted : Bool) : (pairingOutput accepted).toList =
    List.replicate 31 0 ++ [UInt8.ofNat accepted.toNat] := by
  cases accepted <;> decide

/-! ## BN254 G2 reference decoder -/

open STFSpec.Curve STFSpec.Field

/-- The BN254 base modulus with no square-root exponent. -/
private local instance : FieldModulus Bn254.q where
  one_lt := by decide
  sqrtExp? := none

/-- The BN254 base field as the canonical residue reference. -/
private abbrev Fq := PrimeFieldRef Bn254.q

/-- A numeral in `Fq` is its residue modulo `Bn254.q`. -/
private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩

/-- The quadratic extension adjoins `i` with `i * i = -1`, as the py-ecc `FQ2` modulus does. -/
private local instance : QuadNonResidue Fq where
  beta := -1

/-- The BN254 quadratic field, stored as real and imaginary coefficients. -/
private abbrev Fq2 := Fp2 Fq
/-- A homogeneous point over the BN254 quadratic field. -/
private abbrev G2 := Proj Fq2

/-- A numeral in `Fq2` is its residue as the real coefficient, with zero imaginary part. -/
private local instance (n : Nat) : OfNat Fq2 n := ⟨⟨PrimeFieldRef.ofNat n, 0⟩⟩
/-- Addition in `Fq2` adds the coefficients pairwise. -/
private local instance : Add Fq2 := ⟨Fp2.add⟩
/-- Subtraction in `Fq2` subtracts the coefficients pairwise. -/
private local instance : Sub Fq2 := ⟨Fp2.sub⟩
/-- Multiplication in `Fq2` uses the direct quadratic formula with `beta = -1`. -/
private local instance : Mul Fq2 := ⟨Fp2.mul⟩

/-- Two `Fq2` values are equal exactly when both coefficients agree. -/
private theorem fq2Ext (a b : Fq2) : a = b ↔ a.c0 = b.c0 ∧ a.c1 = b.c1 := by
  cases a
  cases b
  simp

/-- Decide `Fq2` equality by comparing both coefficients. -/
private local instance : DecidableEq Fq2 := fun a b ↦
  decidable_of_iff (a.c0 = b.c0 ∧ a.c1 = b.c1) (fq2Ext a b).symm

/-- The twist coefficient in real, imaginary order.
Pinned py-ecc `optimized_bn128/optimized_curve.py:28–31`. -/
private def g2Twist : Weierstrass Fq2 :=
  ⟨0, ⟨19485874751759354771024239261021720505790618469301721065564631296452457478373,
        266929791119991161246907387137283842545076965332900288569378510910307636690⟩⟩

/-- The twist coefficient times `9 + i` is `3`, the defining equation of py-ecc `b2`. -/
private theorem g2Twist_coefficient : g2Twist.b * (⟨9, 1⟩ : Fq2) = 3 := by decide

/-- Test the decoded point at the G2 subgroup stage.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:229–230`. -/
private def g2InSubgroup (point : G2) : Bool :=
  point.inSubgroup g2Twist Bn254.r

/-- The subgroup test multiplies by the group order on the twist and tests infinity. -/
private theorem g2InSubgroup_eq (point : G2) :
    g2InSubgroup point = (Proj.mulNat g2Twist point Bn254.r).isInfinity :=
  rfl

/-- The 32-byte coordinate word that starts at `start` in a packed point field. -/
private def coordinateWord {width : Nat} (data : WireField width) (start : Nat) : Bytes :=
  data.val.extract start (start + 32)

/-- The coordinate word lists the 32 field bytes from `start`, or fewer past the end. -/
private theorem coordinateWord_bytes {width : Nat} (data : WireField width) (start : Nat) :
    (coordinateWord data start).toList = (data.val.toList.drop start).take 32 := by
  simp [coordinateWord, Bytes.toList_extract]

/-- A coordinate word that fits inside the field has exactly 32 bytes. -/
private theorem coordinateWord_size {width : Nat} (data : WireField width) (start : Nat)
    (fits : start + 32 ≤ width) :
    (coordinateWord data start).size = 32 := by
  rw [coordinateWord, Bytes.size_extract, data.property, Nat.min_eq_left fits,
    Nat.add_sub_cancel_left]

/-- Decode the big-endian coordinate word, which must be below `Bn254.q`. -/
private def readCoordinate {width : Nat} (data : WireField width) (start : Nat) : Option Fq :=
  PrimeFieldRef.ofBytesBE? (coordinateWord data start).toByteArray

/-- A coordinate decodes exactly when its word is below `Bn254.q`, and keeps that value. -/
private theorem readCoordinate_eq_some_iff {width : Nat} (data : WireField width) (start : Nat)
    (coordinate : Fq) :
    readCoordinate data start = some coordinate ↔
      Uint.ofBeBytes (coordinateWord data start) < Bn254.q ∧
      coordinate.toNat = Uint.ofBeBytes (coordinateWord data start) := by
  simp only [readCoordinate, PrimeFieldRef.ofBytesBE?_eq_some_iff, Bytes.ofByteArray_toByteArray]

/-- Homogeneous G1 points over the BN254 reference prime field. -/
private abbrev G1 := Proj Fq

/-- The BN254 G1 curve `y² = x³ + 3`. -/
private def g1Curve : Weierstrass Fq := ⟨0, 3⟩

/-- The homogeneous triple for two wire coordinates, with `z = 0` exactly when both are zero.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:73–77`. -/
private def wireG1Point (x y : Fq) : G1 :=
  ⟨x, y, if x = 0 ∧ y = 0 then 0 else 1⟩

/-- Read `x` then `y` from the packed 64-byte field and build the triple before the curve test.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:63–77`. -/
private def g1Candidate (data : WireField 64) : Option G1 := do
  let x ← readCoordinate data 0
  let y ← readCoordinate data 32
  pure (wireG1Point x y)

/-- Read the two canonical G1 coordinates from the admitted pair field.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:40–83,223`.
The ECADD and ECMUL entries keep a separate private decoder for the same source function
in `STFSpec/Precompiles/Bn254G1.lean`, which also checks the raw width. -/
private def bytesToG1 (data : WireField 64) : Except ExceptionalHalt G1 :=
  match g1Candidate data with
  | none => .error .invalidParameter
  | some point =>
    if point.isOnCurve g1Curve then .ok point else .error .invalidParameter

/-- The reader succeeds exactly with a decoded candidate that passes the curve test. -/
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

/-- The G1 subgroup test is the infinity test after multiplication by `Bn254.r`. -/
private theorem g1InSubgroup_eq (point : G1) :
    g1InSubgroup point = (Proj.mulNat g1Curve point Bn254.r).isInfinity :=
  rfl

/-- Build the homogeneous triple from the four coefficients in wire order. The third
coordinate is zero when both `x` and `y` are zero and one otherwise.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:124–131`. -/
private def wireG2Point (xIm xRe yIm yRe : Fq) : G2 :=
  let x : Fq2 := ⟨xRe, xIm⟩
  let y : Fq2 := ⟨yRe, yIm⟩
  ⟨x, y, if x = 0 ∧ y = 0 then 0 else 1⟩

/-- The triple stores each real and imaginary coefficient in place, and its third
coordinate is zero exactly for zero `x` and `y`. -/
private theorem wireG2Point_coordinates (xIm xRe yIm yRe : Fq) :
    let p := wireG2Point xIm xRe yIm yRe
    p.x.c0 = xRe ∧ p.x.c1 = xIm ∧ p.y.c0 = yRe ∧ p.y.c1 = yIm ∧
      p.z = (if p.x = 0 ∧ p.y = 0 then 0 else 1) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  by_cases zero : (⟨xRe, xIm⟩ : Fq2) = 0 ∧ (⟨yRe, yIm⟩ : Fq2) = 0 <;>
    simp only [wireG2Point, zero]

/-- Four zero words give the all-zero triple. -/
private theorem wireG2Point_allZero : wireG2Point 0 0 0 0 = (⟨0, 0, 0⟩ : G2) := rfl

/-- Read the four coefficient words in order, rejecting any word at or above `Bn254.q`,
and build the triple before the curve test.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:109–131`. -/
private def g2Candidate (data : WireField 128) : Option G2 := do
  let xIm ← readCoordinate data 0
  let xRe ← readCoordinate data 32
  let yIm ← readCoordinate data 64
  let yRe ← readCoordinate data 96
  pure (wireG2Point xIm xRe yIm yRe)

/-- A candidate exists exactly when all four reads succeed, and it is their triple. -/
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

/-- The reader returns a point exactly when the candidate is that point on the twist. -/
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

/-- The reader rejects with `.invalidParameter` exactly when some word is out of range or
the candidate is off the twist. -/
private theorem bytesToG2_eq_error_iff (data : WireField 128) :
    bytesToG2 data = .error .invalidParameter ↔
      g2Candidate data = none ∨
      ∃ point, g2Candidate data = some point ∧ Proj.isOnCurve g2Twist point = false := by
  cases candidate : g2Candidate data with
  | none =>
    rw [bytesToG2, candidate]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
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

/-- The reader returns a point exactly when all four words are below `Bn254.q`, the
coefficients equal their big-endian values, the triple is that point and it lies on the
twist. -/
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

/-- The number of complete 192-byte pairs in an admitted input. -/
private abbrev count (input : Admitted) := input.val.size / 192

/-- The supplied operations of the pair loop. They are the G1 and G2 point readers, the two
subgroup predicates, the accumulator identity, the multiplication by one pair contribution and
the final identity predicate. -/
private structure Providers (ε P Q Product : Type) where
  decodeG1 : WireField 64 → Except ε P
  decodeG2 : WireField 128 → Except ε Q
  subgroupG1 : P → Bool
  subgroupG2 : Q → Bool
  one : Product
  accumulate : Product → Q → P → Product
  equalsOne : Product → Bool

/-- One stage of a pair check. The constructors follow the order in which the pinned source
reaches the stages. -/
private inductive Stage where
  | g1
  | g2
  | subgroupG1
  | subgroupG2
  | pairing

/-- Decidable equality on stages, so that the controls can compare visited prefixes. -/
private local instance : DecidableEq Stage := fun left right ↦ by
  cases left <;> cases right
  all_goals first | exact isTrue rfl | exact isFalse (fun same ↦ nomatch same)

/-- A visited stage together with the index of its pair. -/
private abbrev Visit := Nat × Stage

/-- A pair-loop result: a value or an exceptional halt. -/
private abbrev Read (α : Type) := Except ExceptionalHalt α

/-- A pair-loop result together with the visited stages in order. -/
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

/-- `step` for pair index `i` that also records the stages it reaches. A failure records the
failed stage last, and a success records all five stages. -/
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

/-- Without its visited stages, `observedStep` is `step`. -/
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

/-- Run `observedStep` over the given pair indices from `init`. The fold stops at the first
failure and concatenates the stages that each reached pair visits. -/
private def observedFold {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted) :
    List (Fin (count input)) → Product → Checked Product
  | [], init => (.ok init, [])
  | i :: later, init =>
    match observedStep p init (pairFields input i) i.val with
    | (.error failure, reached) => (.error failure, reached)
    | (.ok next, reached) =>
      let (reply, rest) := observedFold p input later next
      (reply, reached ++ rest)

/-- Without its visited stages, `observedFold` is the monadic left fold of `step` over the same
indices. -/
private theorem observedFoldErases {ε P Q Product : Type} (p : Providers ε P Q Product)
    (input : Admitted) (indices : List (Fin (count input))) (init : Product) :
    (observedFold p input indices init).1 =
      indices.foldlM (fun product i ↦ step p product (pairFields input i)) init := by
  induction indices generalizing init with
  | nil => rfl
  | cons i later ih =>
    simp only [observedFold, List.foldlM_cons, ← stepErases p init (pairFields input i) i.val]
    generalize observedStep p init (pairFields input i) i.val = observed
    obtain ⟨error | product, events⟩ := observed
    · rfl
    · exact ih product

/-- The fold over `prior ++ later` folds `prior` first. A failure in `prior` is the result.
Otherwise the fold continues over `later` from the reached product and appends its stages. -/
private theorem observedFoldAppend {ε P Q Product : Type} (p : Providers ε P Q Product)
    (input : Admitted) (prior later : List (Fin (count input))) (init : Product) :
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

/-- Suppose that the fold over `prior` reaches `product` and that pair `i` then fails. Then the
fold over `prior ++ i :: later` returns that failure. Its visited stages are those of `prior`
followed by those of pair `i`, and no pair of `later` is visited. -/
private theorem firstPairFailure {ε P Q Product : Type} (p : Providers ε P Q Product)
    (input : Admitted) (prior later : List (Fin (count input))) (i : Fin (count input))
    (init product : Product) (failure : ExceptionalHalt) (earlierEvents events : List Visit)
    (reached : observedFold p input prior init = (.ok product, earlierEvents))
    (failed : observedStep p product (pairFields input i) i.val = (.error failure, events)) :
    observedFold p input (prior ++ i :: later) init =
      (.error failure, earlierEvents ++ events) := by
  rw [observedFoldAppend, reached]
  simp only [observedFold, failed]

/-- Check every admitted pair in index order, starting from the accumulator identity. -/
private def foldPairs {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted) :
    Read Product :=
  Fin.foldlM (count input) (fun product i ↦ step p product (pairFields input i)) p.one

/-- Without its visited stages, the observed fold over all pair indices is `foldPairs`. -/
private theorem foldPairsModel {ε P Q Product : Type} (p : Providers ε P Q Product)
    (input : Admitted) :
    (observedFold p input (List.finRange (count input)) p.one).1 = foldPairs p input := by
  rw [foldPairs, Fin.foldlM_eq_foldlM_finRange]
  exact observedFoldErases p input _ _

/-- Map a pair-loop result to a precompile result. A halt passes through. A product gives the
paid meter and the Boolean word of `isOne`. -/
private def complete {Product : Type} (paid : GasMeter) (isOne : Product → Bool) :
    Read Product → PrecompileResult
  | .error failure => .halt failure
  | .ok product => .ok paid (pairingOutput (isOne product))

/-- The pairing check with supplied providers. Charge for and admit the input. With no pairs,
return the paid one word. Otherwise fold every pair and encode whether the product is one.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:206–237`. -/
private def route {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  match prepare cfg data entry with
  | .error failure => .halt failure
  | .ok (paid, input) =>
    if count input = 0 then .ok paid (pairingOutput true)
    else complete paid p.equalsOne (foldPairs p input)

/-- `route` that also returns the stages that the pair fold visits. A rejected input and an
input with no pairs visit no stage. -/
private def observedRoute {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (data : Bytes) (entry : GasMeter) : PrecompileResult × List Visit :=
  match prepare cfg data entry with
  | .error failure => (.halt failure, [])
  | .ok (paid, input) =>
    if count input = 0 then (.ok paid (pairingOutput true), [])
    else
      let (reply, visits) := observedFold p input (List.finRange (count input)) p.one
      (complete paid p.equalsOne reply, visits)

/-- Without its visited stages, `observedRoute` is `route`. -/
private theorem routeRefinesOrdered {ε P Q Product : Type} (p : Providers ε P Q Product)
    (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    (observedRoute p cfg data entry).1 = route p cfg data entry := by
  cases admitted : prepare cfg data entry with
  | error failure => simp only [observedRoute, route, admitted]
  | ok returned =>
    obtain ⟨paid, input⟩ := returned
    simp only [observedRoute, route, admitted]
    split
    · rfl
    · change complete paid p.equalsOne
          (observedFold p input (List.finRange (count input)) p.one).1 = _
      rw [foldPairsModel]

/-- The quote for an empty input is the base price. -/
private theorem quoteEmpty (base perPoint : Nat) :
    quote base perPoint Bytes.empty.size = base := by
  change perPoint * 0 + base = base
  simp only [Nat.mul_zero, Nat.zero_add]

/-- For any providers and at least the base price, the empty input returns the one word. It
debits only the base price from the meter and visits no stage. -/
private theorem routeEmpty {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (entry : GasMeter) (paid : cfg.costs.precompileEcPairingBase ≤ entry.gasLeft) :
    observedRoute p cfg Bytes.empty entry =
      (.ok { entry with gasLeft := entry.gasLeft - cfg.costs.precompileEcPairingBase }
        (pairingOutput true), []) := by
  let price :=
    quote cfg.costs.precompileEcPairingBase cfg.costs.precompileEcPairingPerPoint Bytes.empty.size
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

/-- Control helper: a meter with `gas` execution gas and distinct values in the other five
fields. -/
private def entry (gas : Nat) : GasMeter := ⟨gas, 13, 17, -19, 23, 29⟩

/-- Control helper: whether `prepareWithPrices` halts with `.outOfGas` on `length` zero bytes
from `entry gas`. -/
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

/-- Control helper: whether `meter` has `gas` execution gas left and the other five fields of
`entry`. -/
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

/-- Control helper: two pairs of marker bytes, 0 up to 191 in the first pair, then 255 down
to 64. -/
private def sentinel : Bytes :=
  Bytes.generate 192 UInt8.ofNat ++ Bytes.generate 192 (fun i ↦ UInt8.ofNat (255 - i))

/-- Control helper: the sentinel has 384 bytes, two whole pairs. -/
private theorem sentinel_size : sentinel.size = 384 := by
  simp only [sentinel, Bytes.size_append, Bytes.size_generate]

#guard
  let input : Admitted := ⟨sentinel, by rw [sentinel_size] <;> decide⟩
  let first := pairFields input
    ⟨0, by change 0 < sentinel.size / 192; rw [sentinel_size] <;> decide⟩
  let second := pairFields input
    ⟨1, by change 1 < sentinel.size / 192; rw [sentinel_size] <;> decide⟩
  first.g1.val.toList == (List.range' 0 64).map UInt8.ofNat &&
    first.g2.val.toList == (List.range' 64 128).map UInt8.ofNat &&
    second.g1.val.toList == (List.range' 0 64).map (fun i ↦ UInt8.ofNat (255 - i)) &&
    second.g2.val.toList == (List.range' 64 128).map (fun i ↦ UInt8.ofNat (255 - i))

#guard (pairingOutput false).toList == List.replicate 32 0

/-- Control helper: test providers whose readers return the first byte of each field and whose
accumulator lists each pair as its G1 and G2 bytes. With `rejectSecond`, the G2 reader rejects a
field that starts with 191. -/
private def testPoint (rejectSecond : Bool) :
    Providers Unit UInt8 UInt8 (List (UInt8 × UInt8)) where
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

/-- Control helper: the 32-byte big-endian word of a test coordinate, reduced modulo 2²⁵⁶. -/
private def testCoordinate (value : Nat) : Bytes :=
  (U256.ofNat value).toBeBytes32.toBytes

/-- Control helper: the packed 64-byte G1 field with words `x` and `y`. -/
private def g1TestWire (x y : Nat) : WireField 64 :=
  ⟨testCoordinate x ++ testCoordinate y, by
    simp only [testCoordinate, Bytes.size_append, FixedBytes.size_toBytes]⟩

/-- Control helper: a packed G2 field of four 32-byte big-endian words in wire order. -/
private def g2TestWire (xIm xRe yIm yRe : Nat) : WireField 128 :=
  ⟨testCoordinate xIm ++ testCoordinate xRe ++ testCoordinate yIm ++ testCoordinate yRe, by
    simp only [testCoordinate, Bytes.size_append, FixedBytes.size_toBytes]⟩

/-- Control helper: whether the reader accepts `wire` with the expected triple and the point
passes the subgroup test. -/
private def g1TestAccepts (wire : WireField 64) (coordinates : List Nat) : Bool :=
  match bytesToG1 wire with
  | .error _ => false
  | .ok point =>
    [point.x.toNat, point.y.toNat, point.z.toNat] == coordinates && g1InSubgroup point

/-- Control helper: whether the reader rejects `wire` with `.invalidParameter`. -/
private def g1TestRejects (wire : WireField 64) : Bool :=
  match bytesToG1 wire with
  | .error .invalidParameter => true
  | _ => false

#guard g1TestAccepts (g1TestWire 0 0) [0, 0, 0]
#guard g1TestAccepts (g1TestWire 1 2) [1, 2, 1]
#guard g1TestRejects (g1TestWire Bn254.q 2)
#guard g1TestRejects (g1TestWire 1 Bn254.q)
#guard g1TestRejects (g1TestWire 2 1)

/-- Control helper: the six coefficients of a triple, each real before imaginary, in `x`, `y`, `z`
order. -/
private def g2TestCoordinates (point : G2) : List Nat :=
  [point.x.c0.toNat, point.x.c1.toNat, point.y.c0.toNat, point.y.c1.toNat,
    point.z.c0.toNat, point.z.c1.toNat]

/-- Control helper: whether the reader accepts the field and returns exactly the given
coefficients. -/
private def g2TestReads (wire : WireField 128) (coordinates : List Nat) : Bool :=
  match bytesToG2 wire with
  | .error _ => false
  | .ok point => g2TestCoordinates point == coordinates

/-- Control helper: whether some word is out of range and the reader rejects with
`.invalidParameter`. -/
private def g2TestFieldRejects (wire : WireField 128) : Bool :=
  match g2Candidate wire, bytesToG2 wire with
  | none, .error .invalidParameter => true
  | _, _ => false

/-- Control helper: whether all four words are canonical, the candidate is off the twist and
the reader rejects with `.invalidParameter`. -/
private def g2TestCurveRejects (wire : WireField 128) : Bool :=
  match g2Candidate wire, bytesToG2 wire with
  | some point, .error .invalidParameter => !Proj.isOnCurve g2Twist point
  | _, _ => false

/-- Control helper: the G2 generator wire from EELS
`tests/byzantium/eip197_ec_pairing/spec.py:49–58` at the pin. -/
private def g2TestGenerator : WireField 128 :=
  g2TestWire 0x198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c2
    0x1800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed
    0x090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b
    0x12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa

/-- Control helper: the generator coefficients in `g2TestCoordinates` order. -/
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

/-- Control helper: a point from EELS
`tests/byzantium/eip197_ec_pairing/test_ecpairing_fuzzed.py:2946–2952` at the pin. It passes the
curve test and fails the later subgroup test. -/
private def g2TestOutsideSubgroup : WireField 128 :=
  g2TestWire 0xff0a69a42c284614e3d7de26b3f9b2f3c71ff6 0
    0x1e2c7f9d6a525b6af5dad683c5e6408661da29780860c3209b2dddcad5a88795
    0x033123665850406fc2428227bbb3509fc71c911cf41623de1605cd3e0a281b90

#guard g2TestReads g2TestOutsideSubgroup
  [0, 0xff0a69a42c284614e3d7de26b3f9b2f3c71ff6,
   0x033123665850406fc2428227bbb3509fc71c911cf41623de1605cd3e0a281b90,
   0x1e2c7f9d6a525b6af5dad683c5e6408661da29780860c3209b2dddcad5a88795, 1, 0]

/-- Control helper: concrete point readers and subgroup tests, with an accumulator that records
each G2 triple. -/
private def pointTestProviders : Providers ExceptionalHalt G1 G2 (List (List Nat)) where
  decodeG1 := bytesToG1
  decodeG2 := bytesToG2
  subgroupG1 := g1InSubgroup
  subgroupG2 := g2InSubgroup
  one := []
  accumulate points point _ := points ++ [g2TestCoordinates point]
  equalsOne := fun _ ↦ true

/-- Control helper: two consecutive pairs built from the given G1 and G2 fields. -/
private def testPairs (p : WireField 64) (q : WireField 128)
    (nextP : WireField 64) (nextQ : WireField 128) : Admitted :=
  ⟨p.val ++ q.val ++ nextP.val ++ nextQ.val, by
    simp only [Bytes.size_append, p.property, q.property, nextP.property, nextQ.property]⟩

/-- Control helper: two packed pairs with zero G1 fields and the given G2 fields. -/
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
