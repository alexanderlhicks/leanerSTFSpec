/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Curve.Internal.BlsG1MapReference
import STFSpec.Curve.Internal.BlsG2MapReference
import STFSpec.Curve.Internal.MsmKernel
import STFSpec.Curve.Point
import STFSpec.Field.Moduli
import STFSpec.Field.Quadratic
import STFSpec.Field.ReferenceEncode
import STFSpec.Field.ReferenceInverse
import STFSpec.Hash.KeccakQuery
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.Precompile

/-!
# Standalone BLS12-381 entries and private map staging

Library `EthPrecompiles`. This module holds the G1ADD, G2ADD, G1MSM and
G2MSM entries. Each entry admits and charges its input before visiting
the points in order. The private map stage reuses the field decoders and
point encoders without installing either map entry. The private pairing stage
checks and charges the wire, then visits the admitted points in order.

Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§2–7.
-/

namespace STFSpec.Precompiles

open STFSpec.Base STFSpec.Curve STFSpec.Field STFSpec.Hash STFSpec.Vm.Core

private local instance : FieldModulus Bls12381.q where
  one_lt := by decide
  sqrtExp? := none

private abbrev Fq := PrimeFieldRef Bls12381.q

private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩

private local instance : QuadNonResidue Fq where
  beta := -1

private abbrev Fq2 := Fp2 Fq

private local instance (n : Nat) : OfNat Fq2 n := ⟨⟨PrimeFieldRef.ofNat n, 0⟩⟩
private local instance : Add Fq2 := ⟨Fp2.add⟩
private local instance : Sub Fq2 := ⟨Fp2.sub⟩
private local instance : Mul Fq2 := ⟨Fp2.mul⟩

private theorem fq2_eq_iff (a b : Fq2) : a = b ↔ a.c0 = b.c0 ∧ a.c1 = b.c1 := by
  cases a
  cases b
  simp

private local instance : DecidableEq Fq2 := fun a b ↦
  decidable_of_iff (a.c0 = b.c0 ∧ a.c1 = b.c1) (fq2_eq_iff a b).symm

private def invFq2 (value : Fq2) : Fq2 :=
  let denominator := value.c0 * value.c0 + value.c1 * value.c1
  let inverse := PrimeFieldRef.inv0 denominator
  ⟨value.c0 * inverse, (-value.c1) * inverse⟩

private def g1Curve : Weierstrass Fq := ⟨0, 4⟩
private def g2Curve : Weierstrass Fq2 := ⟨0, ⟨4, 4⟩⟩

private def bytesToFq (input : Bytes) : Except ExceptionalHalt Fq :=
  if input.size = 64 then
    match PrimeFieldRef.ofBytesBE? input.toByteArray with
    | some value => .ok value
    | none => .error .invalidParameter
  else .error .invalidParameter

private def bytesToFq2 (input : Bytes) : Except ExceptionalHalt Fq2 := do
  if input.size ≠ 128 then throw .invalidParameter
  let real ← bytesToFq (input.extract 0 64)
  let imaginary ← bytesToFq (input.extract 64 128)
  pure ⟨real, imaginary⟩

private def bytesToPoint {F : Type} [OfNat F 0] [OfNat F 1] [DecidableEq F] [Add F] [Mul F]
    (width : Nat) (curve : Weierstrass F) (decode : Bytes → Except ExceptionalHalt F)
    (input : Bytes) : Except ExceptionalHalt (Proj F) := do
  if input.size ≠ 2 * width then throw .invalidParameter
  let x ← decode (input.extract 0 width)
  let y ← decode (input.extract width (2 * width))
  let point : Proj F := ⟨x, y, if x = 0 ∧ y = 0 then 0 else 1⟩
  if Proj.isOnCurve curve point then pure point else throw .invalidParameter

private def bytesToG1 : Bytes → Except ExceptionalHalt (Proj Fq) :=
  bytesToPoint 64 g1Curve bytesToFq

private def bytesToG2 : Bytes → Except ExceptionalHalt (Proj Fq2) :=
  bytesToPoint 128 g2Curve bytesToFq2

private theorem coordinateWidth (value : Fq) : value.toNat < 256 ^ 64 :=
  Nat.lt_trans value.toNat_lt (by decide : Bls12381.q < 256 ^ 64)

private def fqToBytes (value : Fq) : Bytes :=
  Bytes.ofByteArray (PrimeFieldRef.toBytesBE 64 value (coordinateWidth value))

private def fq2ToBytes (value : Fq2) : Bytes := fqToBytes value.c0 ++ fqToBytes value.c1

private def g1ToBytes (point : Proj Fq) : Bytes :=
  let (x, y) := Proj.toXY PrimeFieldRef.inv0 point
  fqToBytes x ++ fqToBytes y

private def g2ToBytes (point : Proj Fq2) : Bytes :=
  let (x, y) := Proj.toXY invFq2 point
  fq2ToBytes x ++ fq2ToBytes y

private theorem fqToBytes_eq (value : Fq) :
    fqToBytes value = (Uint.toBeBytes value.toNat).leftPadZero 64 := by
  rw [fqToBytes, PrimeFieldRef.toBytesBE_eq, Bytes.ofByteArray_toByteArray]

private theorem fqToBytes_size (value : Fq) : (fqToBytes value).size = 64 := by
  rw [fqToBytes, Bytes.size_ofByteArray, PrimeFieldRef.size_toBytesBE]

private theorem g1ToBytes_size (point : Proj Fq) : (g1ToBytes point).size = 128 := by
  simp only [g1ToBytes, Bytes.size_append, fqToBytes_size]

private theorem g2ToBytes_size (point : Proj Fq2) : (g2ToBytes point).size = 256 := by
  simp only [g2ToBytes, fq2ToBytes, Bytes.size_append, fqToBytes_size]

private def addEntry {m : Type → Type} [Monad m] {F : Type}
    (pointWidth price : Nat) (decode : Bytes → Except ExceptionalHalt (Proj F))
    (add : Proj F → Proj F → Proj F) (encode : Proj F → Bytes) : PrecompileFn m :=
  fun input meter ↦
    if input.size ≠ 2 * pointWidth then pure (.halt .invalidParameter)
    else
      match chargeGas meter price with
      | .error fault => pure (.halt fault)
      | .ok paid =>
        match decode (input.extractPadded 0 pointWidth) with
        | .error fault => pure (.halt fault)
        | .ok left =>
          match decode (input.extractPadded pointWidth pointWidth) with
          | .error fault => pure (.halt fault)
          | .ok right => pure (.ok paid (encode (add left right)))

/-- Add two 128-byte G1 points after admitting the input length and charging.
Pinned EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:39–67`. -/
def bls12G1Add {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m :=
  addEntry 128 cfg.costs.precompileBlsG1Add bytesToG1 (Proj.add g1Curve) g1ToBytes

/-- Add two 256-byte G2 points after admitting the input length and charging.
Pinned EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:40–68`. -/
def bls12G2Add {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m :=
  addEntry 256 cfg.costs.precompileBlsG2Add bytesToG2 (Proj.add g2Curve) g2ToBytes

private theorem wrongLength {m : Type → Type} [Monad m] {F : Type} (pointWidth price : Nat)
    (decode : Bytes → Except ExceptionalHalt (Proj F)) (add : Proj F → Proj F → Proj F)
    (encode : Proj F → Bytes) (input : Bytes) (meter : GasMeter) (wrong : input.size ≠ 2 * pointWidth) :
    addEntry (m := m) pointWidth price decode add encode input meter = pure (.halt .invalidParameter) := by
  rw [addEntry, ite_eq_left wrong]

private theorem denied {m : Type → Type} [Monad m] {F : Type} (pointWidth price : Nat)
    (decode : Bytes → Except ExceptionalHalt (Proj F)) (add : Proj F → Proj F → Proj F)
    (encode : Proj F → Bytes) (input : Bytes) (meter : GasMeter) (size : input.size = 2 * pointWidth)
    (short : meter.gasLeft < price) :
    addEntry (m := m) pointWidth price decode add encode input meter = pure (.halt .outOfGas) := by
  simp only [addEntry, size, ne_eq, not_true_eq_false, ite_false,
    (chargeGas_eq_error_iff _ _ _).2 ⟨short, rfl⟩]

private theorem paidLeftRejected {m : Type → Type} [Monad m] {F : Type} (width price : Nat)
    (decode : Bytes → Except ExceptionalHalt (Proj F)) (add : Proj F → Proj F → Proj F)
    (encode : Proj F → Bytes) (input : Bytes) (meter : GasMeter)
    (size : input.size = 2 * width) (affordable : price ≤ meter.gasLeft)
    (first : decode (input.extractPadded 0 width) = .error .invalidParameter) :
    addEntry (m := m) width price decode add encode input meter = pure (.halt .invalidParameter) := by
  simp only [addEntry, size, ne_eq, not_true_eq_false, ite_false, chargeGas_of_le _ _ affordable, first]

private theorem paidRightRejected {m : Type → Type} [Monad m] {F : Type} (width price : Nat)
    (decode : Bytes → Except ExceptionalHalt (Proj F)) (add : Proj F → Proj F → Proj F)
    (encode : Proj F → Bytes) (input : Bytes) (meter : GasMeter) (left : Proj F)
    (size : input.size = 2 * width) (affordable : price ≤ meter.gasLeft)
    (first : decode (input.extractPadded 0 width) = .ok left)
    (second : decode (input.extractPadded width width) = .error .invalidParameter) :
    addEntry (m := m) width price decode add encode input meter = pure (.halt .invalidParameter) := by
  simp only [addEntry, size, ne_eq, not_true_eq_false, ite_false, chargeGas_of_le _ _ affordable, first, second]

private theorem paid {m : Type → Type} [Monad m] {F : Type} (width price : Nat)
    (decode : Bytes → Except ExceptionalHalt (Proj F)) (add : Proj F → Proj F → Proj F)
    (encode : Proj F → Bytes) (input : Bytes) (meter : GasMeter) (left right : Proj F)
    (size : input.size = 2 * width) (affordable : price ≤ meter.gasLeft)
    (first : decode (input.extractPadded 0 width) = .ok left)
    (second : decode (input.extractPadded width width) = .ok right) :
    addEntry (m := m) width price decode add encode input meter =
      pure (.ok { meter with gasLeft := meter.gasLeft - price } (encode (add left right))) := by
  simp only [addEntry, size, ne_eq, not_true_eq_false, ite_false, chargeGas_of_le _ _ affordable,
    first, second]


namespace Msm

/- The ordered Q136 admission consults only the selected curve, then charges once.
The paid witness bounds each extract. The arithmetic strategy is not selected here. -/

private structure Pairs (width size : Nat) where
  count : Nat
  positive : 0 < count
  exactSize : width * count = size

private def admitPairs (width size : Nat) : Option (Pairs width size) :=
  if allowed : size ≠ 0 ∧ size % width = 0 then
    let count := size / width
    have exactSize : width * count = size := by
      have split := Nat.mod_add_div size width
      simpa only [allowed.2, Nat.zero_add] using split
    have positive : 0 < count := by
      by_cases h : count = 0
      · rw [h, Nat.mul_zero] at exactSize
        exact False.elim (allowed.1 exactSize.symm)
      · exact Nat.pos_of_ne_zero h
    some ⟨count,positive,exactSize⟩
  else none

private theorem pairs_rejected (width size : Nat) (wrong : size = 0 ∨ size % width ≠ 0) :
    admitPairs width size = none := by
  unfold admitPairs
  split
  · rename_i fits
    rcases wrong with zero | ragged
    · exact (fits.1 zero).elim
    · exact (ragged fits.2).elim
  · rfl

private theorem pairs_admit (width size : Nat) (fits : size ≠ 0 ∧ size % width = 0) :
    ∃ k, admitPairs width size = some k ∧ k.count = size / width := by
  simp only [admitPairs, dite_eq_left fits]
  exact ⟨_,rfl,rfl⟩

private def discount (table : Array Nat) (fallback count : Nat)
    (ready : 128 ≤ table.size) (positive : 0 < count) : Nat :=
  if small : count ≤ 128 then
    table[count - 1]'(by omega)
  else fallback

private def gasQuote (table : Array Nat) (fallback mul multiplier count : Nat)
    (ready : 128 ≤ table.size) (_divisor : 0 < multiplier) (positive : 0 < count) : Nat :=
  count * mul * discount table fallback count ready positive / multiplier

private theorem gasQuote_atIndex (table : Array Nat) (fallback mul multiplier count : Nat)
    (ready : 128 ≤ table.size) (divisor : 0 < multiplier) (positive : 0 < count)
    (small : count ≤ 128) :
    gasQuote table fallback mul multiplier count ready divisor positive =
      count * mul * table[count - 1]'(by omega) / multiplier := by
  simp only [gasQuote, discount, dite_eq_left small]

private theorem gasQuote_fallback (table : Array Nat) (fallback mul multiplier count : Nat)
    (ready : 128 ≤ table.size) (divisor : 0 < multiplier) (positive : 0 < count)
    (large : 128 < count) :
    gasQuote table fallback mul multiplier count ready divisor positive =
      count * mul * fallback / multiplier := by
  simp only [gasQuote, discount, dite_eq_right (Nat.not_le_of_lt large)]

private def beforeDecode (width : Nat) (table : Array Nat) (fallback mul multiplier : Nat)
    (ready : 128 ≤ table.size) (divisor : 0 < multiplier)
    (data : Bytes) (entry : GasMeter) :
    Except ExceptionalHalt (Pairs width data.size × GasMeter) :=
  match admitPairs width data.size with
  | none => .error .invalidParameter
  | some k =>
    (chargeGas entry (gasQuote table fallback mul multiplier k.count ready divisor k.positive)).map
      (fun paid => (k,paid))

private theorem beforeDecode_rejected (width : Nat) (table : Array Nat)
    (fallback mul multiplier : Nat)
    (ready : 128 ≤ table.size) (divisor : 0 < multiplier) (data : Bytes) (entry : GasMeter)
    (wrong : data.size = 0 ∨ data.size % width ≠ 0) :
    beforeDecode width table fallback mul multiplier ready divisor data entry =
      .error .invalidParameter := by
  simp only [beforeDecode, pairs_rejected width data.size wrong]

private theorem beforeDecode_paid (width : Nat) (table : Array Nat) (fallback mul multiplier : Nat)
    (ready : 128 ≤ table.size) (divisor : 0 < multiplier) (data : Bytes) (entry : GasMeter)
    (k : Pairs width data.size) (admitted : admitPairs width data.size = some k)
    (affordable : gasQuote table fallback mul multiplier k.count ready divisor k.positive ≤
      entry.gasLeft) :
    beforeDecode width table fallback mul multiplier ready divisor data entry =
      .ok (k,{ entry with
        gasLeft := entry.gasLeft -
          gasQuote table fallback mul multiplier k.count ready divisor k.positive }) := by
  simp only [beforeDecode, admitted, chargeGas_of_le _ _ affordable, Except.map]

private theorem beforeDecode_denied (width : Nat) (table : Array Nat)
    (fallback mul multiplier : Nat)
    (ready : 128 ≤ table.size) (divisor : 0 < multiplier) (data : Bytes) (entry : GasMeter)
    (k : Pairs width data.size) (admitted : admitPairs width data.size = some k)
    (short : entry.gasLeft <
      gasQuote table fallback mul multiplier k.count ready divisor k.positive) :
    beforeDecode width table fallback mul multiplier ready divisor data entry =
      .error .outOfGas := by
  simp only [beforeDecode, admitted, (chargeGas_eq_error_iff _ _ _).mpr ⟨short,rfl⟩, Except.map]

private def g1Admission (cfg : VmConfig) (ready : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisor : 0 < cfg.costs.blsMultiplier) (data : Bytes) (entry : GasMeter) :
    Except ExceptionalHalt (Pairs 160 data.size × GasMeter) :=
  beforeDecode 160 cfg.costs.blsG1KDiscount cfg.costs.blsG1MaxDiscount cfg.costs.precompileBlsG1Mul
    cfg.costs.blsMultiplier ready divisor data entry

private def g2Admission (cfg : VmConfig) (ready : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisor : 0 < cfg.costs.blsMultiplier) (data : Bytes) (entry : GasMeter) :
    Except ExceptionalHalt (Pairs 288 data.size × GasMeter) :=
  beforeDecode 288 cfg.costs.blsG2KDiscount cfg.costs.blsG2MaxDiscount cfg.costs.precompileBlsG2Mul
    cfg.costs.blsMultiplier ready divisor data entry

private inductive PairFault where
  | length
  | point
  | subgroup

private def pairScalar (pointWidth : Nat) (input : Bytes) : Nat :=
  Uint.ofBeBytes (input.extract pointWidth (pointWidth + 32))

private def decodePair {F : Type} (pointWidth : Nat)
    (pointDecode : Bytes → Except ExceptionalHalt (Proj F))
    (inSubgroup : Proj F → Bool) (input : Bytes) : Except PairFault (Proj F × Nat) :=
  if input.size = pointWidth + 32 then
    match pointDecode (input.extract 0 pointWidth) with
    | .error _ => .error .point
    | .ok point =>
      if inSubgroup point then .ok (point, pairScalar pointWidth input)
      else .error .subgroup
  else .error .length

private def decodeG1Pair : Bytes → Except PairFault (Proj Fq × Nat) :=
  decodePair 128 bytesToG1 (Proj.inSubgroup g1Curve Bls12381.r)

private def decodeG2Pair : Bytes → Except PairFault (Proj Fq2 × Nat) :=
  decodePair 256 bytesToG2 (Proj.inSubgroup g2Curve Bls12381.r)

private theorem pairWrongLength {F : Type} (pointWidth : Nat) (input : Bytes)
    (pointDecode : Bytes → Except ExceptionalHalt (Proj F)) (inSubgroup : Proj F → Bool)
    (wrong : input.size ≠ pointWidth + 32) :
    decodePair pointWidth pointDecode inSubgroup input = .error .length := by
  simp only [decodePair, wrong, ite_false]

private theorem pairPointRejected {F : Type} (pointWidth : Nat) (input : Bytes)
    (pointDecode : Bytes → Except ExceptionalHalt (Proj F)) (inSubgroup : Proj F → Bool)
    (rightLength : input.size = pointWidth + 32) (halt : ExceptionalHalt)
    (pointRejected : pointDecode (input.extract 0 pointWidth) = .error halt) :
    decodePair pointWidth pointDecode inSubgroup input = .error .point := by
  simp only [decodePair, rightLength, ite_true, pointRejected]

private theorem pairSubgroupRejected {F : Type} (pointWidth : Nat) (input : Bytes)
    (pointDecode : Bytes → Except ExceptionalHalt (Proj F)) (inSubgroup : Proj F → Bool)
    (rightLength : input.size = pointWidth + 32) (point : Proj F)
    (pointAccepted : pointDecode (input.extract 0 pointWidth) = .ok point)
    (badSubgroup : inSubgroup point = false) :
    decodePair pointWidth pointDecode inSubgroup input = .error .subgroup := by
  simp only [decodePair, rightLength, ite_true, pointAccepted, badSubgroup, Bool.false_eq_true,
    ite_false]

private theorem pairSuccess {F : Type} (pointWidth : Nat) (input : Bytes)
    (pointDecode : Bytes → Except ExceptionalHalt (Proj F)) (inSubgroup : Proj F → Bool)
    (rightLength : input.size = pointWidth + 32) (point : Proj F)
    (pointAccepted : pointDecode (input.extract 0 pointWidth) = .ok point)
    (goodSubgroup : inSubgroup point = true) :
    decodePair pointWidth pointDecode inSubgroup input =
      .ok (point, Uint.ofBeBytes (input.extract pointWidth (pointWidth + 32))) := by
  simp only [decodePair, rightLength, ite_true, pointAccepted, goodSubgroup, pairScalar]

private theorem scalarSliceSize (pointWidth : Nat) (input : Bytes)
    (rightLength : input.size = pointWidth + 32) :
    (input.extract pointWidth (pointWidth + 32)).size = 32 := by
  rw [Bytes.size_extract, rightLength, Nat.min_self]
  omega

private theorem pairScalar_lt (pointWidth : Nat) (input : Bytes)
    (rightLength : input.size = pointWidth + 32) : pairScalar pointWidth input < 2 ^ 256 := by
  unfold pairScalar
  have bound := Uint.ofBeBytes_lt (input.extract pointWidth (pointWidth + 32))
  rwa [scalarSliceSize pointWidth input rightLength] at bound

universe u v w

private abbrev IndexedError (ε : Type u) := Nat × ε

private def readList {ε : Type u} {α : Type v} (read : Nat → Except ε α)
    (start : Nat) (count : Nat) : Except (IndexedError ε) (List α) :=
  match count with
  | 0 => .ok []
  | count + 1 =>
    match read start with
    | .error problem => .error (start, problem)
    | .ok pair => (readList read (start + 1) count).map (pair :: ·)

private def readIndexed {ε : Type u} {α : Type v} (read : Nat → Except ε α) (index : Nat) :
    Except (IndexedError ε) α :=
  match read index with
  | .error problem => .error (index, problem)
  | .ok pair => .ok pair

private theorem readList_eq_mapM {ε : Type u} {α : Type v} (read : Nat → Except ε α)
    (start count : Nat) :
    readList read start count = (List.range' start count).mapM (readIndexed read) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ, List.mapM_cons]
    cases h : read start with
    | error fault => simp [readList, readIndexed, h, bind, Except.bind]
    | ok pair =>
      simp only [readList, readIndexed, h, ih]
      cases (List.range' (start + 1) count).mapM (readIndexed read) <;>
        simp [Except.map, bind, Except.bind, pure, Except.pure]

private def interleaved {ε : Type u} {α : Type v} {σ : Type w}
    (read : Nat → Except ε α) (consume : σ → α → σ)
    (start count : Nat) (acc : σ) : Except (IndexedError ε) σ :=
  match count with
  | 0 => .ok acc
  | count + 1 =>
    match read start with
    | .error problem => .error (start, problem)
    | .ok pair => interleaved read consume (start + 1) count (consume acc pair)

private theorem interleaved_eq_list {ε : Type u} {α : Type v} {σ : Type w}
    (read : Nat → Except ε α) (consume : σ → α → σ) (start count : Nat) (acc : σ) :
    interleaved read consume start count acc =
      (readList read start count).map (List.foldl consume acc) := by
  induction count generalizing start acc with
  | zero => rfl
  | succ count ih =>
    cases h : read start with
    | error problem => simp [interleaved, readList, h, Except.map]
    | ok pair =>
      simp only [interleaved, readList, h, ih]
      cases readList read (start + 1) count <;> rfl

private def sourceStep {P : Type v} (product : P → Nat → P) (add : P → P → P)
    (acc : Option P) (pair : P × Nat) : Option P :=
  let term := product pair.1 pair.2
  some (match acc with | none => term | some total => add total term)

private abbrev Paid (width : Nat) (data : Bytes) := Pairs width data.size × GasMeter

private def pairCount {w s : Nat} (p : Pairs w s) : Nat := Pairs.count p

private theorem pairPositive {w s : Nat} (p : Pairs w s) : 0 < pairCount p :=
  Pairs.positive p

private theorem pairSize {w s : Nat} (p : Pairs w s) : w * pairCount p = s :=
  Pairs.exactSize p

private def window (data : Bytes) (width index : Nat) : Bytes :=
  data.extract (index * width) ((index + 1) * width)

private theorem paidWindowSize {width : Nat} {data : Bytes}
    (pairs : Pairs width data.size) (index : Nat) (inRange : index < (pairCount pairs)) :
    (window data width index).size = width := by
  have bound : (index + 1) * width ≤ data.size := calc
    _ ≤ (pairCount pairs) * width := Nat.mul_le_mul_right width (by omega)
    _ = _ := (Nat.mul_comm (pairCount pairs) width).trans (pairSize pairs)
  rw [window, Bytes.size_extract, Nat.min_eq_left bound, Nat.add_mul, Nat.one_mul]
  exact Nat.add_sub_cancel_left _ _

private def foldPaid {P : Type} (decode : Bytes → Except PairFault (P × Nat))
    (product : P → Nat → P) (add : P → P → P) (data : Bytes) (width count : Nat) :
    Except (Nat × PairFault) (Option P) :=
  interleaved (fun i => decode (window data width i))
    (sourceStep product add) 0 count none

private theorem readList_firstError {E A : Type} (read : Nat → Except E A)
    (start count offset : Nat) (fault : E) (inside : offset < count)
    (prior : ∀ i, i < offset → ∃ pair, read (start + i) = .ok pair)
    (failed : read (start + offset) = .error fault) :
    readList read start count = .error (start + offset,fault) := by
  induction offset generalizing start count with
  | zero =>
    cases count with
    | zero => omega
    | succ remaining =>
      have first : read start = .error fault := by simpa only [Nat.add_zero] using failed
      simp only [readList,first,Nat.add_zero]
  | succ offset ih =>
    cases count with
    | zero => omega
    | succ remaining =>
      obtain ⟨pair, first⟩ := prior 0 (by omega)
      have goodHead : read start = .ok pair := by simpa only [Nat.add_zero] using first
      have priorTail : ∀ i, i < offset → ∃ p, read (start + 1 + i) = .ok p := by
        intro i hi
        obtain ⟨p,hp⟩ := prior (i+1) (by omega)
        exact ⟨p,by simpa only [show start + 1 + i = start + (i + 1) by omega] using hp⟩
      have finalIndex : start + 1 + offset = start + (offset+1) := by omega
      simp only [readList,goodHead]
      rw [ih (start+1) remaining (by omega) priorTail (by simpa only [finalIndex] using failed)]
      rw [finalIndex]
      rfl

private theorem foldPaid_firstError {P : Type} (decode : Bytes → Except PairFault (P × Nat))
    (product : P → Nat → P) (add : P → P → P) (data : Bytes) (width count index : Nat)
    (fault : PairFault) (inRange : index < count)
    (prior : ∀ i, i < index → ∃ pair, decode (window data width i) = .ok pair)
    (failed : decode (window data width index) = .error fault) :
    foldPaid decode product add data width count = .error (index,fault) := by
  rw [foldPaid,interleaved_eq_list]
  have first := readList_firstError (fun i => decode (window data width i))
    0 count index fault inRange
    (by simpa only [Nat.zero_add] using prior) (by simpa only [Nat.zero_add] using failed)
  rw [first,Nat.zero_add]
  rfl

private theorem foldNonempty {P : Type} (read : Nat → Except PairFault (P × Nat))
    (product : P → Nat → P) (add : P → P → P)
    (start count : Nat) (acc result : Option P)
    (nonempty : 0 < count ∨ acc.isSome = true)
    (ran : interleaved read (sourceStep product add) start count acc =
      .ok result) :
    result.isSome = true := by
  induction count generalizing start acc with
  | zero =>
    have same : acc = result := Except.ok.inj ran
    rw [← same]
    exact nonempty.resolve_left (by omega)
  | succ remaining ih =>
    cases seen : read start with
    | error err =>
      simp only [interleaved.eq_2, seen] at ran
      cases ran
    | ok pair =>
      simp only [interleaved.eq_2, seen] at ran
      exact ih (start+1) (sourceStep product add acc pair) (.inr rfl) ran

private def finishPaid {P : Type} {width : Nat} (data : Bytes) (pairs : Pairs width data.size)
    (paid : GasMeter) (decode : Bytes → Except PairFault (P × Nat))
    (product : P → Nat → P) (add : P → P → P) (encode : P → Bytes) : PrecompileResult :=
  match ran : foldPaid decode product add data width (pairCount pairs) with
  | .error _ => .halt .invalidParameter
  | .ok point =>
    .ok paid (encode (point.get (foldNonempty _ product add 0 (pairCount pairs) none point
      (.inl (pairPositive pairs)) ran)))

private theorem finishPaid_rejected {P : Type} {width : Nat} (data : Bytes)
    (pairs : Pairs width data.size)
    (paid : GasMeter) (decode : Bytes → Except PairFault (P × Nat))
    (product : P → Nat → P) (add : P → P → P) (encode : P → Bytes)
    (index : Nat) (problem : PairFault)
    (failed : foldPaid decode product add data width (pairCount pairs) = .error (index,problem)) :
    finishPaid data pairs paid decode product add encode = .halt .invalidParameter := by
  unfold finishPaid
  split
  · rfl
  · rename_i result ran
    have impossible := ran.symm.trans failed
    cases impossible

private theorem finishPaid_success {P : Type} {width : Nat} (data : Bytes)
    (pairs : Pairs width data.size)
    (paid : GasMeter) (decode : Bytes → Except PairFault (P × Nat))
    (product : P → Nat → P) (add : P → P → P) (encode : P → Bytes)
    (point : P)
    (computed : foldPaid decode product add data width (pairCount pairs) = .ok (some point)) :
    finishPaid data pairs paid decode product add encode = .ok paid (encode point) := by
  unfold finishPaid
  split
  · rename_i error ran
    have impossible := ran.symm.trans computed
    cases impossible
  · rename_i result ran
    have same := Except.ok.inj (ran.symm.trans computed)
    subst result
    rfl

private def entryResult {P : Type} {width : Nat} (data : Bytes)
    (before : Except ExceptionalHalt (Paid width data))
    (decode : Bytes → Except PairFault (P × Nat))
    (product : P → Nat → P) (add : P → P → P) (encode : P → Bytes) : PrecompileResult :=
  match before with
  | .error halt => .halt halt
  | .ok (pairs,paid) => finishPaid data pairs paid decode product add encode

private def g1Result (cfg : VmConfig) (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) (data : Bytes) (entry : GasMeter) :
    PrecompileResult :=
  entryResult data (g1Admission cfg discountReady divisorReady data entry)
    decodeG1Pair (Proj.mulNat g1Curve) (Proj.add g1Curve) g1ToBytes

private def g2Result (cfg : VmConfig) (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) (data : Bytes) (entry : GasMeter) :
    PrecompileResult :=
  entryResult data (g2Admission cfg discountReady divisorReady data entry)
    decodeG2Pair (Proj.mulNat g2Curve) (Proj.add g2Curve) g2ToBytes

private def ExecutionOnly (entry paid : GasMeter) : Prop :=
  paid.gasLeft ≤ entry.gasLeft ∧ {paid with gasLeft := entry.gasLeft} = entry

private theorem beforeDecode_meter (width : Nat) (table : Array Nat)
    (fallback mul multiplier : Nat)
    (ready : 128 ≤ table.size) (divisor : 0 < multiplier) (data : Bytes) (entry paid : GasMeter)
    (pairs : Pairs width data.size)
    (ran : beforeDecode width table fallback mul multiplier ready divisor data entry =
      .ok (pairs,paid)) : ExecutionOnly entry paid := by
  cases known : admitPairs width data.size with
  | none =>
    have malformed : beforeDecode width table fallback mul multiplier ready divisor data entry =
        .error .invalidParameter := by
      change (match admitPairs width data.size with
        | none => Except.error ExceptionalHalt.invalidParameter
        | some k => (chargeGas entry (gasQuote table fallback mul multiplier
            (pairCount k) ready divisor (pairPositive k))).map (fun p => (k,p))) = _
      rw [known]
    rw [malformed] at ran
    cases ran
  | some found =>
    let quote := gasQuote table fallback mul multiplier
      (pairCount found) ready divisor (pairPositive found)
    by_cases enough : quote ≤ entry.gasLeft
    · have observed := beforeDecode_paid width table fallback mul multiplier ready divisor data
        entry found known enough
      have same := (Prod.mk.inj (Except.ok.inj (ran.symm.trans observed))).2
      rw [same]
      exact ⟨Nat.sub_le _ _,rfl⟩
    · have observed := beforeDecode_denied width table fallback mul multiplier ready divisor data
        entry found known (Nat.lt_of_not_ge enough)
      rw [observed] at ran
      cases ran

private theorem entryResult_meter {P : Type} {width : Nat} (data : Bytes)
    (before : Except ExceptionalHalt (Paid width data)) (entry : GasMeter)
    (decode : Bytes → Except PairFault (P × Nat))
    (product : P → Nat → P) (add : P → P → P) (encode : P → Bytes)
    (good : ∀ pairs paid, before = .ok (pairs,paid) → ExecutionOnly entry paid) :
    MeterOk entry (entryResult data before decode product add encode) := by
  cases before with
  | error halt => exact True.intro
  | ok pair =>
    obtain ⟨pairs,paid⟩ := pair
    change MeterOk entry (finishPaid data pairs paid decode product add encode)
    unfold finishPaid
    split
    · exact True.intro
    · exact good pairs paid rfl

private theorem g1_meter (cfg : VmConfig) (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) (data : Bytes) (entry : GasMeter) :
    MeterOk entry (g1Result cfg discountReady divisorReady data entry) := by
  unfold g1Result
  exact entryResult_meter _ _ _ _ _ _ _
    (fun pairs paid ran => beforeDecode_meter _ _ _ _ _ _ _ _ _ paid pairs ran)

private theorem g2_meter (cfg : VmConfig) (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) (data : Bytes) (entry : GasMeter) :
    MeterOk entry (g2Result cfg discountReady divisorReady data entry) := by
  unfold g2Result
  exact entryResult_meter _ _ _ _ _ _ _
    (fun pairs paid ran => beforeDecode_meter _ _ _ _ _ _ _ _ _ paid pairs ran)

private abbrev G1Admitted := {p : Proj Fq // Proj.isOnCurve g1Curve p = true}
private abbrev G2Admitted := {p : Proj Fq2 // Proj.isOnCurve g2Curve p = true}

private theorem bytesToPointAccepted {F : Type}
    [OfNat F 0] [OfNat F 1] [DecidableEq F] [Add F] [Mul F]
    (width : Nat) (curve : Weierstrass F) (decode : Bytes → Except ExceptionalHalt F)
    (input : Bytes) (point : Proj F)
    (accepted : bytesToPoint width curve decode input = .ok point) :
    Proj.isOnCurve curve point = true := by
  by_cases shape : input.size = 2 * width
  · have step : (do
        let x ← decode (input.extract 0 width)
        let y ← decode (input.extract width (2*width))
        let p : Proj F := ⟨x,y,if x = 0 ∧ y = 0 then 0 else 1⟩
        if Proj.isOnCurve curve p then pure p else throw ExceptionalHalt.invalidParameter) =
        .ok point := by
      change (do
        if input.size ≠ 2 * width then throw ExceptionalHalt.invalidParameter
        let x ← decode (input.extract 0 width)
        let y ← decode (input.extract width (2*width))
        let p : Proj F := ⟨x,y,if x = 0 ∧ y = 0 then 0 else 1⟩
        if Proj.isOnCurve curve p then pure p else throw ExceptionalHalt.invalidParameter) =
        .ok point at accepted
      simpa only [shape, ne_eq, not_true_eq_false, ite_false] using accepted
    cases hx : decode (input.extract 0 width) with
    | error err =>
      rw [hx] at step
      have impossible : Except.error err = Except.ok point := step
      cases impossible
    | ok x =>
      rw [hx] at step
      change (do
        let y ← decode (input.extract width (2*width))
        let p : Proj F := ⟨x,y,if x = 0 ∧ y = 0 then 0 else 1⟩
        if Proj.isOnCurve curve p then pure p else throw ExceptionalHalt.invalidParameter) =
        .ok point at step
      cases hy : decode (input.extract width (2*width)) with
      | error err =>
        rw [hy] at step
        have impossible : Except.error err = Except.ok point := step
        cases impossible
      | ok y =>
        rw [hy] at step
        let p : Proj F := ⟨x,y,if x = 0 ∧ y = 0 then 0 else 1⟩
        change (if Proj.isOnCurve curve p then Except.ok p
          else Except.error ExceptionalHalt.invalidParameter) =
          .ok point at step
        split at step
        · rename_i h
          rw [← Except.ok.inj step]
          exact h
        · cases step
  · change (do
      if input.size ≠ 2 * width then throw ExceptionalHalt.invalidParameter
      let x ← decode (input.extract 0 width)
      let y ← decode (input.extract width (2*width))
      let p : Proj F := ⟨x,y,if x = 0 ∧ y = 0 then 0 else 1⟩
      if Proj.isOnCurve curve p then pure p else throw ExceptionalHalt.invalidParameter) =
      .ok point at accepted
    rw [ite_eq_left shape] at accepted
    have impossible : Except.error ExceptionalHalt.invalidParameter = Except.ok point := accepted
    cases impossible

private theorem acceptedShape {F : Type} (pointWidth : Nat) (input : Bytes)
    (decode : Bytes → Except ExceptionalHalt (Proj F)) (subgroup : Proj F → Bool)
    (point : Proj F) (n : Nat)
    (accepted : decodePair pointWidth decode subgroup input = .ok (point,n)) :
    input.size = pointWidth + 32 ∧ decode (input.extract 0 pointWidth) = .ok point ∧
      subgroup point = true ∧ n = pairScalar pointWidth input ∧ n < 2 ^ 256 := by
  by_cases width : input.size = pointWidth + 32
  · cases h : decode (input.extract 0 pointWidth) with
    | error err =>
      have bad := pairPointRejected pointWidth input decode subgroup width err h
      rw [bad] at accepted
      cases accepted
    | ok q =>
      cases good : subgroup q with
      | false =>
        have bad := pairSubgroupRejected pointWidth input decode subgroup width q h good
        rw [bad] at accepted
        cases accepted
      | true =>
        have out := pairSuccess pointWidth input decode subgroup width q h good
        have same := Prod.mk.inj (Except.ok.inj (accepted.symm.trans out))
        have scalar : n = pairScalar pointWidth input := same.2
        refine ⟨width, ?_, ?_, scalar, ?_⟩
        · rw [same.1]
        · rw [same.1]
          exact good
        · rw [scalar]
          exact pairScalar_lt pointWidth input width
  · have bad := pairWrongLength pointWidth input decode subgroup width
    rw [bad] at accepted
    cases accepted

private theorem g1Facts (data : Bytes) (p : Proj Fq) (n : Nat)
    (accepted : decodeG1Pair data = .ok (p,n)) :
    Proj.isOnCurve g1Curve p = true ∧ n < 2^256 := by
  have reached := acceptedShape 128 data bytesToG1
    (Proj.inSubgroup g1Curve Bls12381.r) p n accepted
  exact ⟨bytesToPointAccepted 64 g1Curve bytesToFq _ _ reached.2.1, reached.2.2.2.2⟩

private theorem g2Facts (data : Bytes) (p : Proj Fq2) (n : Nat)
    (accepted : decodeG2Pair data = .ok (p,n)) :
    Proj.isOnCurve g2Curve p = true ∧ n < 2^256 := by
  have reached := acceptedShape 256 data bytesToG2
    (Proj.inSubgroup g2Curve Bls12381.r) p n accepted
  exact ⟨bytesToPointAccepted 128 g2Curve bytesToFq2 _ _ reached.2.1, reached.2.2.2.2⟩

private def certify {P : Type} (legal : P → Prop)
    (read : Bytes → Except PairFault (P × Nat))
    (facts : ∀ data p n, read data = .ok (p,n) → legal p ∧ n < 2^256)
    (data : Bytes) : Except PairFault (U256 × {p : P // legal p}) :=
  match got : read data with
  | .error problem => .error problem
  | .ok (p,n) => .ok (U256.ofNat n,⟨p,(facts data p n got).1⟩)

private def eraseWord {P : Type} {legal : P → Prop} (pair : U256 × {p : P // legal p}) : P × Nat :=
  (pair.2.val,pair.1.toNat)

private theorem certify_erases {P : Type} (legal : P → Prop)
    (read : Bytes → Except PairFault (P × Nat))
    (facts : ∀ data p n, read data = .ok (p,n) → legal p ∧ n < 2^256)
    (data : Bytes) : (certify legal read facts data).map eraseWord = read data := by
  unfold certify
  split
  · next problem observed => exact observed.symm
  · next p n observed =>
    have fits := (facts data p n observed).2
    have exactScalar := U256.toNat_ofNat_of_lt fits
    change Except.ok (p,(U256.ofNat n).toNat) = read data
    rw [exactScalar, observed]

private def wordG1 : Bytes → Except PairFault (U256 × G1Admitted) :=
  certify _ decodeG1Pair g1Facts

private def wordG2 : Bytes → Except PairFault (U256 × G2Admitted) :=
  certify _ decodeG2Pair g2Facts

private theorem wordG1_erases (data : Bytes) : (wordG1 data).map eraseWord = decodeG1Pair data :=
  certify_erases _ _ g1Facts data

private theorem wordG2_erases (data : Bytes) : (wordG2 data).map eraseWord = decodeG2Pair data :=
  certify_erases _ _ g2Facts data

private theorem wordG1_exact (data : Bytes) (p : Proj Fq) (n : Nat)
    (accepted : decodeG1Pair data = .ok (p,n)) :
    ∃ a : G1Admitted, a.val = p ∧ wordG1 data = .ok (U256.ofNat n,a) ∧
      (U256.ofNat n).toNat = n := by
  refine ⟨⟨p,(g1Facts data p n accepted).1⟩,rfl,?_,
    U256.toNat_ofNat_of_lt (g1Facts data p n accepted).2⟩
  unfold wordG1 certify
  split
  · rename_i problem saw
    have contra := saw.symm.trans accepted
    cases contra
  · rename_i q k saw
    obtain ⟨eqP,eqN⟩ := Prod.mk.inj (Except.ok.inj (saw.symm.trans accepted))
    subst q
    subst k
    rfl

private theorem wordG2_exact (data : Bytes) (p : Proj Fq2) (n : Nat)
    (accepted : decodeG2Pair data = .ok (p,n)) :
    ∃ a : G2Admitted, a.val = p ∧ wordG2 data = .ok (U256.ofNat n,a) ∧
      (U256.ofNat n).toNat = n := by
  refine ⟨⟨p,(g2Facts data p n accepted).1⟩,rfl,?_,
    U256.toNat_ofNat_of_lt (g2Facts data p n accepted).2⟩
  unfold wordG2 certify
  split
  · rename_i problem saw
    have contra := saw.symm.trans accepted
    cases contra
  · rename_i q k saw
    obtain ⟨eqP,eqN⟩ := Prod.mk.inj (Except.ok.inj (saw.symm.trans accepted))
    subst q
    subst k
    rfl

private theorem readList_erasure {ε A B : Type} (strip : A → B)
    (certified : Nat → Except ε A) (raw : Nat → Except ε B)
    (exact : ∀ i, (certified i).map strip = raw i) (start count : Nat) :
    (readList certified start count).map (List.map strip) =
      readList raw start count := by
  induction count generalizing start with
  | zero => rfl
  | succ rem ih =>
    rw [readList.eq_2, readList.eq_2, ← exact start]
    cases first : certified start with
    | error err => rfl
    | ok pair =>
      change ((readList certified (start+1) rem).map (pair :: ·)).map (List.map strip) =
        (readList raw (start+1) rem).map (strip pair :: ·)
      rw [← ih]
      cases (readList certified (start+1) rem) <;> rfl

private def paidWordsG1 (data : Bytes) (pairs : Pairs 160 data.size) :
    Except (Nat × PairFault) (List (U256 × G1Admitted)) :=
  readList (fun i => wordG1 (window data 160 i)) 0 (pairCount pairs)

private def paidWordsG2 (data : Bytes) (pairs : Pairs 288 data.size) :
    Except (Nat × PairFault) (List (U256 × G2Admitted)) :=
  readList (fun i => wordG2 (window data 288 i)) 0 (pairCount pairs)

private theorem paidWordsG1_erases (data : Bytes) (pairs : Pairs 160 data.size) :
    (paidWordsG1 data pairs).map (List.map eraseWord) =
      readList (fun i => decodeG1Pair (window data 160 i))
        0 (pairCount pairs) :=
  readList_erasure _ _ _ (fun i => wordG1_erases (window data 160 i)) _ _

private theorem paidWordsG2_erases (data : Bytes) (pairs : Pairs 288 data.size) :
    (paidWordsG2 data pairs).map (List.map eraseWord) =
      readList (fun i => decodeG2Pair (window data 288 i))
        0 (pairCount pairs) :=
  readList_erasure _ _ _ (fun i => wordG2_erases (window data 288 i)) _ _

private theorem foldPaid_erases {P : Type} {legal : P → Prop}
    (raw : Bytes → Except PairFault (P × Nat))
    (certified : Bytes → Except PairFault (U256 × {p : P // legal p}))
    (exact : ∀ data, (certified data).map eraseWord = raw data)
    (data : Bytes) (width count : Nat) (product : P → Nat → P) (add : P → P → P) :
    foldPaid raw product add data width count =
      (readList (fun i => certified (window data width i)) 0 count).map
        (fun list => (list.map eraseWord).foldl (sourceStep product add) none) := by
  change interleaved (fun i => raw (window data width i))
    (sourceStep product add) 0 count none = _
  rw [interleaved_eq_list]
  rw [← readList_erasure _ _ _ (fun i => exact (window data width i))]
  cases readList (fun i => certified (window data width i)) 0 count <;> rfl

private theorem g1PaidFold (data : Bytes) (pairs : Pairs 160 data.size) :
    foldPaid decodeG1Pair (Proj.mulNat g1Curve) (Proj.add g1Curve)
      data 160 (pairCount pairs) =
      (paidWordsG1 data pairs).map (fun xs =>
        (xs.map eraseWord).foldl (sourceStep (Proj.mulNat g1Curve) (Proj.add g1Curve)) none) :=
  foldPaid_erases _ _ wordG1_erases _ _ _ _ _

private theorem g2PaidFold (data : Bytes) (pairs : Pairs 288 data.size) :
    foldPaid decodeG2Pair (Proj.mulNat g2Curve) (Proj.add g2Curve)
      data 288 (pairCount pairs) =
      (paidWordsG2 data pairs).map (fun xs =>
        (xs.map eraseWord).foldl (sourceStep (Proj.mulNat g2Curve) (Proj.add g2Curve)) none) :=
  foldPaid_erases _ _ wordG2_erases _ _ _ _ _

private theorem exactError {E A B : Type} (raw : Except E A) (f : A → B) (e : E) :
    raw.map f = .error e ↔ raw = .error e := by
  cases raw <;> simp [Except.map]

private theorem g1PaidReject (data : Bytes) (pairs : Pairs 160 data.size)
    (fault : Nat × PairFault) :
    paidWordsG1 data pairs = .error fault ↔
      foldPaid decodeG1Pair (Proj.mulNat g1Curve) (Proj.add g1Curve)
        data 160 (pairCount pairs) = .error fault := by
  rw [g1PaidFold, exactError]

private theorem g2PaidReject (data : Bytes) (pairs : Pairs 288 data.size)
    (fault : Nat × PairFault) :
    paidWordsG2 data pairs = .error fault ↔
      foldPaid decodeG2Pair (Proj.mulNat g2Curve) (Proj.add g2Curve)
        data 288 (pairCount pairs) = .error fault := by
  rw [g2PaidFold, exactError]

private theorem g1FinishFirstError (data : Bytes) (pairs : Pairs 160 data.size)
    (paid : GasMeter) (fault : Nat × PairFault) (seen : paidWordsG1 data pairs = .error fault) :
    finishPaid data pairs paid decodeG1Pair (Proj.mulNat g1Curve) (Proj.add g1Curve) g1ToBytes =
      .halt .invalidParameter :=
  finishPaid_rejected data pairs paid decodeG1Pair (Proj.mulNat g1Curve) (Proj.add g1Curve)
    g1ToBytes fault.1 fault.2 ((g1PaidReject data pairs fault).mp seen)

private theorem g2FinishFirstError (data : Bytes) (pairs : Pairs 288 data.size)
    (paid : GasMeter) (fault : Nat × PairFault) (seen : paidWordsG2 data pairs = .error fault) :
    finishPaid data pairs paid decodeG2Pair (Proj.mulNat g2Curve) (Proj.add g2Curve) g2ToBytes =
      .halt .invalidParameter :=
  finishPaid_rejected data pairs paid decodeG2Pair (Proj.mulNat g2Curve) (Proj.add g2Curve)
    g2ToBytes fault.1 fault.2 ((g2PaidReject data pairs fault).mp seen)


/- The reference branch does not collect twice. The fast branch uses the same
   paid certificate and returns the first nominal decoder rejection unchanged. -/
private abbrev WindowWidth := {bits : Nat // 0 < bits}

private def g1KernelInput (words : List (U256 × G1Admitted)) : List (U256 × Proj Fq) :=
  words.map (fun (word,point) => (word,point.val))

private def g2KernelInput (words : List (U256 × G2Admitted)) : List (U256 × Proj Fq2) :=
  words.map (fun (word,point) => (word,point.val))

private def g1FastPoint (bits : Nat) (positive : 0 < bits)
    (words : List (U256 × G1Admitted)) : Proj Fq :=
  letI : Add (Proj Fq) := ⟨Proj.add g1Curve⟩
  letI : Zero (Proj Fq) := ⟨Proj.infinity⟩
  STFSpec.Curve.Internal.MsmKernel.evaluate bits positive (g1KernelInput words)

private def g2FastPoint (bits : Nat) (positive : 0 < bits)
    (words : List (U256 × G2Admitted)) : Proj Fq2 :=
  letI : Add (Proj Fq2) := ⟨Proj.add g2Curve⟩
  letI : Zero (Proj Fq2) := ⟨Proj.infinity⟩
  STFSpec.Curve.Internal.MsmKernel.evaluate bits positive (g2KernelInput words)

private def g1FastBytes (width : WindowWidth) (words : List (U256 × G1Admitted)) : Bytes :=
  g1ToBytes (g1FastPoint width.val width.property words)

private def g2FastBytes (width : WindowWidth) (words : List (U256 × G2Admitted)) : Bytes :=
  g2ToBytes (g2FastPoint width.val width.property words)

private def g1FinishReference (data : Bytes) (pairs : Pairs 160 data.size) (paid : GasMeter) :
    PrecompileResult :=
  finishPaid data pairs paid decodeG1Pair (Proj.mulNat g1Curve) (Proj.add g1Curve) g1ToBytes

private def g2FinishReference (data : Bytes) (pairs : Pairs 288 data.size) (paid : GasMeter) :
    PrecompileResult :=
  finishPaid data pairs paid decodeG2Pair (Proj.mulNat g2Curve) (Proj.add g2Curve) g2ToBytes

private def selectedPaid {P W : Type} (count : P → Nat) (choose : Nat → Option WindowWidth)
    (reference : P → GasMeter → PrecompileResult) (read : P → Except (Nat × PairFault) W)
    (emit : WindowWidth → W → Bytes) (pairs : P) (paid : GasMeter) : PrecompileResult :=
  match choose (count pairs) with
  | none => reference pairs paid
  | some width =>
    match read pairs with
    | .error _ => .halt .invalidParameter
    | .ok words => .ok paid (emit width words)

private def runReference {P : Type} (before : Except ExceptionalHalt (P × GasMeter))
    (reference : P → GasMeter → PrecompileResult) : PrecompileResult :=
  match before with
  | .error halt => .halt halt
  | .ok (pairs,paid) => reference pairs paid

private def runSelected {P W : Type} (before : Except ExceptionalHalt (P × GasMeter))
    (count : P → Nat) (choose : Nat → Option WindowWidth)
    (reference : P → GasMeter → PrecompileResult) (read : P → Except (Nat × PairFault) W)
    (emit : WindowWidth → W → Bytes) : PrecompileResult :=
  runReference before (selectedPaid count choose reference read emit)

private theorem alwaysReference {P W : Type} (before : Except ExceptionalHalt (P × GasMeter))
    (count : P → Nat)
    (reference : P → GasMeter → PrecompileResult) (read : P → Except (Nat × PairFault) W)
    (emit : WindowWidth → W → Bytes) :
    runSelected before count (fun _ => none) reference read emit =
      runReference before reference := by
  cases before <;> rfl

private theorem selected_eq_reference {P W : Type} (before : Except ExceptionalHalt (P × GasMeter))
    (count : P → Nat) (choose : Nat → Option WindowWidth)
    (reference : P → GasMeter → PrecompileResult) (read : P → Except (Nat × PairFault) W)
    (emit : WindowWidth → W → Bytes)
    (rejected : ∀ pairs paid fault, read pairs = .error fault →
      reference pairs paid = .halt .invalidParameter)
    (supplied : ∀ pairs paid width words, read pairs = .ok words →
      reference pairs paid = .ok paid (emit width words)) :
    runSelected before count choose reference read emit = runReference before reference := by
  cases before with
  | error _ => rfl
  | ok pairPaid =>
    obtain ⟨pairs,paid⟩ := pairPaid
    change selectedPaid count choose reference read emit pairs paid = reference pairs paid
    unfold selectedPaid
    cases decision : choose (count pairs) with
    | none => rfl
    | some width =>
      cases seen : read pairs with
      | error fault => exact (rejected pairs paid fault seen).symm
      | ok words => exact (supplied pairs paid width words seen).symm

private def g1Selected (choose : Nat → Option WindowWidth) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  runSelected (g1Admission cfg discountReady divisorReady data entry) pairCount choose
    (g1FinishReference data) (paidWordsG1 data) g1FastBytes

private def g2Selected (choose : Nat → Option WindowWidth) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  runSelected (g2Admission cfg discountReady divisorReady data entry) pairCount choose
    (g2FinishReference data) (paidWordsG2 data) g2FastBytes

private theorem g1AdmittedReference (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) :
    runReference (g1Admission cfg discountReady divisorReady data entry) (g1FinishReference data) =
      g1Result cfg discountReady divisorReady data entry := by
  unfold g1Result
  cases g1Admission cfg discountReady divisorReady data entry with
  | error _ => rfl
  | ok pairPaid => cases pairPaid; rfl

private theorem g2AdmittedReference (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) :
    runReference (g2Admission cfg discountReady divisorReady data entry) (g2FinishReference data) =
      g2Result cfg discountReady divisorReady data entry := by
  unfold g2Result
  cases g2Admission cfg discountReady divisorReady data entry with
  | error _ => rfl
  | ok pairPaid => cases pairPaid; rfl

private theorem g1AlwaysReference (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) :
    g1Selected (fun _ => none) cfg discountReady divisorReady data entry =
      g1Result cfg discountReady divisorReady data entry :=
  (alwaysReference (g1Admission cfg discountReady divisorReady data entry) pairCount
      (g1FinishReference data) (paidWordsG1 data) g1FastBytes).trans
    (g1AdmittedReference cfg discountReady divisorReady data entry)

private theorem g2AlwaysReference (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) :
    g2Selected (fun _ => none) cfg discountReady divisorReady data entry =
      g2Result cfg discountReady divisorReady data entry :=
  (alwaysReference (g2Admission cfg discountReady divisorReady data entry) pairCount
      (g2FinishReference data) (paidWordsG2 data) g2FastBytes).trans
    (g2AdmittedReference cfg discountReady divisorReady data entry)

private theorem g1Selected_eq_reference (choose : Nat → Option WindowWidth) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter)
    (supplied : ∀ pairs paid width words, paidWordsG1 data pairs = .ok words →
      g1FinishReference data pairs paid = .ok paid (g1FastBytes width words)) :
    g1Selected choose cfg discountReady divisorReady data entry =
      g1Result cfg discountReady divisorReady data entry :=
  (selected_eq_reference (g1Admission cfg discountReady divisorReady data entry) pairCount choose
      (g1FinishReference data) (paidWordsG1 data) g1FastBytes (g1FinishFirstError data)
      supplied).trans
    (g1AdmittedReference cfg discountReady divisorReady data entry)

private theorem g2Selected_eq_reference (choose : Nat → Option WindowWidth) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter)
    (supplied : ∀ pairs paid width words, paidWordsG2 data pairs = .ok words →
      g2FinishReference data pairs paid = .ok paid (g2FastBytes width words)) :
    g2Selected choose cfg discountReady divisorReady data entry =
      g2Result cfg discountReady divisorReady data entry :=
  (selected_eq_reference (g2Admission cfg discountReady divisorReady data entry) pairCount choose
      (g2FinishReference data) (paidWordsG2 data) g2FastBytes (g2FinishFirstError data)
      supplied).trans
    (g2AdmittedReference cfg discountReady divisorReady data entry)

namespace Internal

private theorem reachedSourceStep {P : Type} {legal : P → Prop}
    (product : P → Nat → P) (add : P → P → P) (words : List (U256 × {p : P // legal p}))
    {result : P}
    (reached : (words.map eraseWord).foldl (sourceStep product add) none = some result)
    {erase : U256 × {p : P // legal p} → P × Nat} {step : Option P → P × Nat → Option P}
    (erasure : ∀ word p, erase (word,p) = eraseWord (word,p))
    (action : ∀ acc p word, step acc (p,word) = sourceStep product add acc (p,word)) :
    (words.map erase).foldl step none = some result := by
  have sameErasure : erase = eraseWord := by
    funext pair
    cases pair with | mk word p => exact erasure word p
  have sameAction : step = sourceStep product add := by
    funext acc pair
    cases pair with | mk p word => exact action acc p word
  simpa only [sameErasure, sameAction] using reached

/-- The selected kernel and a reached paid fold agree on the complete affine point. -/
def G1NormalizedAgreement : Prop :=
  ∀ (bits : Nat) (positive : 0 < bits) (words : List (U256 × G1Admitted)) (result : Proj Fq),
    (words.map fun (word,p) => (p.val,word.toNat)).foldl
      (fun acc (p,word) => some (match acc with
        | none => Proj.mulNat g1Curve p word
        | some total => Proj.add g1Curve total (Proj.mulNat g1Curve p word))) none = some result →
    Proj.toAffine PrimeFieldRef.inv0 (g1FastPoint bits positive words) =
      Proj.toAffine PrimeFieldRef.inv0 result

/-- The complete G1 MSM result. A width from `choose` on the pair count selects the
bucket kernel, and `none` keeps the reference fold. -/
abbrev g1SelectedResult (choose : Nat → Option {bits : Nat // 0 < bits}) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  g1Selected choose cfg discountReady divisorReady data entry

/-- The complete G1 MSM result of the source-shaped first-product fold. -/
abbrev g1ReferenceResult (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  g1Result cfg discountReady divisorReady data entry

/-- If the kernel agrees with each reached paid fold after normalization, every width
choice gives the reference G1 result. -/
theorem g1SelectedResult_eq_reference (supplied : G1NormalizedAgreement)
    (choose : Nat → Option {bits : Nat // 0 < bits}) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) :
    g1SelectedResult choose cfg discountReady divisorReady data entry =
      g1ReferenceResult cfg discountReady divisorReady data entry := by
  apply g1Selected_eq_reference
  intro pairs paid width words read
  have folded : foldPaid decodeG1Pair (Proj.mulNat g1Curve) (Proj.add g1Curve)
      data 160 (pairCount pairs) =
        .ok ((words.map eraseWord).foldl
          (sourceStep (Proj.mulNat g1Curve) (Proj.add g1Curve)) none) := by
    rw [g1PaidFold, read]
    rfl
  cases reached : (words.map eraseWord).foldl
      (sourceStep (Proj.mulNat g1Curve) (Proj.add g1Curve)) none with
  | none =>
    rw [reached] at folded
    exact False.elim (Bool.noConfusion
      (foldNonempty _ _ _ 0 _ none none (.inl (pairPositive pairs)) folded))
  | some result =>
    rw [reached] at folded
    have normal := supplied width.val width.property words result
      (reachedSourceStep (Proj.mulNat g1Curve) (Proj.add g1Curve) words reached (fun _ _ => rfl)
        (fun acc _ _ => by cases acc <;> rfl))
    have reference := finishPaid_success data pairs paid decodeG1Pair (Proj.mulNat g1Curve)
      (Proj.add g1Curve) g1ToBytes result folded
    simpa only [g1FinishReference, g1FastBytes, g1ToBytes, Proj.toXY_eq, normal] using reference

/-- The selected kernel and a reached paid fold agree on the complete affine point. -/
def G2NormalizedAgreement : Prop :=
  ∀ (bits : Nat) (positive : 0 < bits) (words : List (U256 × G2Admitted)) (result : Proj Fq2),
    (words.map fun (word,p) => (p.val,word.toNat)).foldl
      (fun acc (p,word) => some (match acc with
        | none => Proj.mulNat g2Curve p word
        | some total => Proj.add g2Curve total (Proj.mulNat g2Curve p word))) none = some result →
    Proj.toAffine invFq2 (g2FastPoint bits positive words) = Proj.toAffine invFq2 result

/-- The complete G2 MSM result. A width from `choose` on the pair count selects the
bucket kernel, and `none` keeps the reference fold. -/
abbrev g2SelectedResult (choose : Nat → Option {bits : Nat // 0 < bits}) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  g2Selected choose cfg discountReady divisorReady data entry

/-- The complete G2 MSM result of the source-shaped first-product fold. -/
abbrev g2ReferenceResult (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  g2Result cfg discountReady divisorReady data entry

/-- If the kernel agrees with each reached paid fold after normalization, every width
choice gives the reference G2 result. -/
theorem g2SelectedResult_eq_reference (supplied : G2NormalizedAgreement)
    (choose : Nat → Option {bits : Nat // 0 < bits}) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier)
    (data : Bytes) (entry : GasMeter) :
    g2SelectedResult choose cfg discountReady divisorReady data entry =
      g2ReferenceResult cfg discountReady divisorReady data entry := by
  apply g2Selected_eq_reference
  intro pairs paid width words read
  have folded : foldPaid decodeG2Pair (Proj.mulNat g2Curve) (Proj.add g2Curve)
      data 288 (pairCount pairs) =
        .ok ((words.map eraseWord).foldl
          (sourceStep (Proj.mulNat g2Curve) (Proj.add g2Curve)) none) := by
    rw [g2PaidFold, read]
    rfl
  cases reached : (words.map eraseWord).foldl
      (sourceStep (Proj.mulNat g2Curve) (Proj.add g2Curve)) none with
  | none =>
    rw [reached] at folded
    exact False.elim (Bool.noConfusion
      (foldNonempty _ _ _ 0 _ none none (.inl (pairPositive pairs)) folded))
  | some result =>
    rw [reached] at folded
    have normal := supplied width.val width.property words result
      (reachedSourceStep (Proj.mulNat g2Curve) (Proj.add g2Curve) words reached (fun _ _ => rfl)
        (fun acc _ _ => by cases acc <;> rfl))
    have reference := finishPaid_success data pairs paid decodeG2Pair (Proj.mulNat g2Curve)
      (Proj.add g2Curve) g2ToBytes result folded
    simpa only [g2FinishReference, g2FastBytes, g2ToBytes, Proj.toXY_eq, normal] using reference

/-- The nontrivial cube root used in the paid G1 subgroup comparison. -/
private def g1Beta : Fq :=
  0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe

private def g1AbsX : Nat := 0xd201000000010000

-- Compare the two affine coordinates without normalizing either point.
private def sameG1Point (p q : Proj Fq) : Bool :=
  if p.z = 0 then decide (q.z = 0)
  else if q.z = 0 then false
  else decide (p.x * q.z = q.x * p.z ∧ p.y * q.z = q.y * p.z)

private def g1FastSubgroup (p : Proj Fq) : Bool :=
  sameG1Point ⟨g1Beta * p.x, p.y, p.z⟩ (Proj.mulNat g1Curve p (g1AbsX ^ 2)).neg

/-- The premise of the paid G1 decoder after curve admission. On every on-curve point, the
endomorphism comparison of the beta image with the negative multiple by the square of the BLS
parameter equals the order-multiplication test `Proj.inSubgroup`. -/
def G1SubgroupAgreement : Prop :=
  ∀ p : Proj Fq, Proj.isOnCurve g1Curve p = true →
    g1FastSubgroup p = Proj.inSubgroup g1Curve Bls12381.r p

private def g1FastDecode : Bytes → Except PairFault (Proj Fq × Nat) :=
  decodePair 128 bytesToG1 g1FastSubgroup

private theorem g1FastDecode_eq (exact : G1SubgroupAgreement) : g1FastDecode = decodeG1Pair := by
  funext data
  unfold g1FastDecode decodeG1Pair decodePair
  split
  · cases h : bytesToG1 (data.extract 0 128) with
    | error err => rfl
    | ok p =>
      have valid := bytesToPointAccepted 64 g1Curve bytesToFq _ _ h
      dsimp only
      rw [exact p valid]
  · rfl

private theorem g1FastDecodeFacts (data : Bytes) (p : Proj Fq) (n : Nat)
    (accepted : g1FastDecode data = .ok (p, n)) :
    Proj.isOnCurve g1Curve p = true ∧ n < 2^256 := by
  have reached := acceptedShape 128 data bytesToG1 g1FastSubgroup p n accepted
  exact ⟨bytesToPointAccepted 64 g1Curve bytesToFq _ _ reached.2.1, reached.2.2.2.2⟩

private def g1FastWord : Bytes → Except PairFault (U256 × G1Admitted) :=
  certify _ g1FastDecode g1FastDecodeFacts

private theorem certify_congr {P : Type} (legal : P → Prop)
    (a b : Bytes → Except PairFault (P × Nat))
    (factsA : ∀ data p n, a data = .ok (p, n) → legal p ∧ n < 2^256)
    (factsB : ∀ data p n, b data = .ok (p, n) → legal p ∧ n < 2^256)
    (eq : a = b) : certify legal a factsA = certify legal b factsB := by
  subst b
  rfl

private theorem g1FastWord_eq (exact : G1SubgroupAgreement) : g1FastWord = wordG1 :=
  certify_congr _ _ _ _ _ (g1FastDecode_eq exact)

private def g1FastPaidWords (data : Bytes) (pairs : Pairs 160 data.size) :
    Except (Nat × PairFault) (List (U256 × G1Admitted)) :=
  readList (fun i => g1FastWord (window data 160 i)) 0 (pairCount pairs)

private theorem g1FastPaidWords_eq (exact : G1SubgroupAgreement) (data : Bytes) :
    g1FastPaidWords data = paidWordsG1 data := by
  unfold g1FastPaidWords paidWordsG1
  rw [g1FastWord_eq exact]

private def g1FastFinish (data : Bytes) (pairs : Pairs 160 data.size) (paid : GasMeter) :
    PrecompileResult :=
  finishPaid data pairs paid g1FastDecode (Proj.mulNat g1Curve) (Proj.add g1Curve) g1ToBytes

private theorem g1FastFinish_eq (exact : G1SubgroupAgreement) (data : Bytes) :
    g1FastFinish data = g1FinishReference data := by
  funext pairs paid
  unfold g1FastFinish g1FinishReference
  rw [g1FastDecode_eq exact]

private def g1AcceleratedResult (choose : Nat → Option WindowWidth) (cfg : VmConfig)
    (ready : 128 ≤ cfg.costs.blsG1KDiscount.size) (positive : 0 < cfg.costs.blsMultiplier)
    (input : Bytes) (entry : GasMeter) : PrecompileResult :=
  runSelected (g1Admission cfg ready positive input entry) pairCount choose
    (g1FastFinish input) (g1FastPaidWords input) g1FastBytes

private theorem g1AcceleratedResult_eq_selected (exact : G1SubgroupAgreement)
    (choose : Nat → Option WindowWidth) (cfg : VmConfig)
    (ready : 128 ≤ cfg.costs.blsG1KDiscount.size) (positive : 0 < cfg.costs.blsMultiplier)
    (input : Bytes) (entry : GasMeter) :
    g1AcceleratedResult choose cfg ready positive input entry =
      g1SelectedResult choose cfg ready positive input entry := by
  unfold g1AcceleratedResult g1SelectedResult g1Selected
  rw [g1FastFinish_eq exact input, g1FastPaidWords_eq exact input]

end Internal

end Msm


private def msmWindow (count : Nat) : Option {bits : Nat // 0 < bits} :=
  if count ≤ 1 then none
  else if count ≤ 8 then some ⟨2, by decide⟩
  else if count ≤ 64 then some ⟨4, by decide⟩
  else some ⟨6, by decide⟩

/-- Admit and pay for a BLS12-381 G1 MSM before decoding its pairs. After curve admission, each
paid pair uses the endomorphism subgroup comparison of `Msm.Internal.G1SubgroupAgreement`.
Pinned EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:70–118`. -/
def bls12G1Msm {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) : PrecompileFn m :=
  fun input entry =>
    pure (Msm.Internal.g1AcceleratedResult msmWindow cfg discountReady divisorReady input entry)

/-- Admit and pay for a BLS12-381 G2 MSM before decoding its pairs.
Pinned EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:71–119`. -/
def bls12G2Msm {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) : PrecompileFn m :=
  fun input entry =>
    pure (Msm.Internal.g2SelectedResult msmWindow cfg discountReady divisorReady input entry)

namespace Msm.Internal

/-- Lift the complete G1 wire law through `pure` with the selected internal width. The premises
are the G1 subgroup agreement of the paid decoder and the normalized kernel agreement. -/
theorem g1Standalone_eq_reference {m : Type → Type} [Monad m] [KeccakQuery m]
    (subgroup : G1SubgroupAgreement) (agreement : G1NormalizedAgreement) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) :
    bls12G1Msm (m := m) cfg discountReady divisorReady =
      fun input entry => pure (g1ReferenceResult cfg discountReady divisorReady input entry) := by
  funext input entry
  exact congrArg (fun result : PrecompileResult => (pure result : m PrecompileResult))
    ((g1AcceleratedResult_eq_selected subgroup msmWindow cfg discountReady divisorReady
        input entry).trans
      (g1SelectedResult_eq_reference agreement msmWindow cfg discountReady divisorReady
        input entry))

/-- Lift the complete G2 wire law through `pure` with the selected internal width. -/
theorem g2Standalone_eq_reference {m : Type → Type} [Monad m] [KeccakQuery m]
    (agreement : G2NormalizedAgreement) (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) :
    bls12G2Msm (m := m) cfg discountReady divisorReady =
      fun input entry => pure (g2ReferenceResult cfg discountReady divisorReady input entry) := by
  funext input entry
  exact congrArg (fun result : PrecompileResult => (pure result : m PrecompileResult))
    (g2SelectedResult_eq_reference agreement msmWindow cfg discountReady divisorReady input entry)

private theorem samePriceStage (width : Nat) (table otherTable : Array Nat)
    (fallback otherFallback mul otherMul divisor otherDivisor : Nat)
    (ready : 128 ≤ table.size) (otherReady : 128 ≤ otherTable.size)
    (positive : 0 < divisor) (otherPositive : 0 < otherDivisor)
    (sameTable : table = otherTable) (sameFallback : fallback = otherFallback)
    (sameMul : mul = otherMul) (sameDivisor : divisor = otherDivisor)
    (input : Bytes) (entry : GasMeter) :
    beforeDecode width table fallback mul divisor ready positive input entry =
      beforeDecode width otherTable otherFallback otherMul otherDivisor otherReady otherPositive
        input entry := by
  subst otherTable
  subst otherFallback
  subst otherMul
  subst otherDivisor
  rfl

private theorem g1Standalone_priceCongr {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg other : VmConfig) (ready : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (otherReady : 128 ≤ other.costs.blsG1KDiscount.size)
    (positive : 0 < cfg.costs.blsMultiplier) (otherPositive : 0 < other.costs.blsMultiplier)
    (sameTable : cfg.costs.blsG1KDiscount = other.costs.blsG1KDiscount)
    (sameFallback : cfg.costs.blsG1MaxDiscount = other.costs.blsG1MaxDiscount)
    (sameMul : cfg.costs.precompileBlsG1Mul = other.costs.precompileBlsG1Mul)
    (sameDivisor : cfg.costs.blsMultiplier = other.costs.blsMultiplier) :
    bls12G1Msm (m := m) cfg ready positive =
      bls12G1Msm (m := m) other otherReady otherPositive := by
  funext input entry
  have stage : g1Admission cfg ready positive input entry =
      g1Admission other otherReady otherPositive input entry :=
    samePriceStage 160 _ _ _ _ _ _ _ _ ready otherReady positive otherPositive
      sameTable sameFallback sameMul sameDivisor input entry
  simp only [bls12G1Msm, g1AcceleratedResult, stage]

private theorem g2Standalone_priceCongr {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg other : VmConfig) (ready : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (otherReady : 128 ≤ other.costs.blsG2KDiscount.size)
    (positive : 0 < cfg.costs.blsMultiplier) (otherPositive : 0 < other.costs.blsMultiplier)
    (sameTable : cfg.costs.blsG2KDiscount = other.costs.blsG2KDiscount)
    (sameFallback : cfg.costs.blsG2MaxDiscount = other.costs.blsG2MaxDiscount)
    (sameMul : cfg.costs.precompileBlsG2Mul = other.costs.precompileBlsG2Mul)
    (sameDivisor : cfg.costs.blsMultiplier = other.costs.blsMultiplier) :
    bls12G2Msm (m := m) cfg ready positive =
      bls12G2Msm (m := m) other otherReady otherPositive := by
  funext input entry
  have stage : g2Admission cfg ready positive input entry =
      g2Admission other otherReady otherPositive input entry :=
    samePriceStage 288 _ _ _ _ _ _ _ _ ready otherReady positive otherPositive
      sameTable sameFallback sameMul sameDivisor input entry
  simp only [bls12G2Msm, g2SelectedResult, g2Selected, stage]

end Msm.Internal

/-! ### Private map staging -/

private def mapEntryResult {P : Type} (width price : Nat)
    (decode : Bytes → Except ExceptionalHalt P) (finish : P → Bytes)
    (input : Bytes) (entry : GasMeter) : PrecompileResult :=
  if input.size ≠ width then .halt .invalidParameter
  else
    match chargeGas entry price with
    | .error fault => .halt fault
    | .ok paid =>
      match decode input with
      | .error fault => .halt fault
      | .ok value => .ok paid (finish value)

private theorem mapEntryResult_wrongLength {P : Type} (width price : Nat)
    (decode : Bytes → Except ExceptionalHalt P) (finish : P → Bytes)
    (input : Bytes) (entry : GasMeter) (wrong : input.size ≠ width) :
    mapEntryResult width price decode finish input entry = .halt .invalidParameter := by
  rw [mapEntryResult, ite_eq_left wrong]

private theorem mapEntryResult_unaffordable {P : Type} (width price : Nat)
    (decode : Bytes → Except ExceptionalHalt P) (finish : P → Bytes)
    (input : Bytes) (entry : GasMeter) (lengthOk : input.size = width)
    (short : entry.gasLeft < price) :
    mapEntryResult width price decode finish input entry = .halt .outOfGas := by
  rw [mapEntryResult, ite_eq_right (fun wrong ↦ wrong lengthOk),
    (chargeGas_eq_error_iff _ _ _).2 ⟨short, rfl⟩]

private theorem mapEntryResult_rejected {P : Type} (width price : Nat)
    (decode : Bytes → Except ExceptionalHalt P) (finish : P → Bytes)
    (input : Bytes) (entry : GasMeter) (lengthOk : input.size = width)
    (affordable : price ≤ entry.gasLeft) (fault : ExceptionalHalt)
    (decoded : decode input = .error fault) :
    mapEntryResult width price decode finish input entry = .halt fault := by
  rw [mapEntryResult, ite_eq_right (fun wrong ↦ wrong lengthOk),
    chargeGas_of_le _ _ affordable, decoded]

private theorem mapEntryResult_success {P : Type} (width price : Nat)
    (decode : Bytes → Except ExceptionalHalt P) (finish : P → Bytes)
    (input : Bytes) (entry : GasMeter) (lengthOk : input.size = width)
    (affordable : price ≤ entry.gasLeft) (value : P) (decoded : decode input = .ok value) :
    mapEntryResult width price decode finish input entry =
      .ok { entry with gasLeft := entry.gasLeft - price } (finish value) := by
  rw [mapEntryResult, ite_eq_right (fun wrong ↦ wrong lengthOk),
    chargeGas_of_le _ _ affordable, decoded]

private theorem mapEntryResult_meter {P : Type} (width price : Nat)
    (decode : Bytes → Except ExceptionalHalt P) (finish : P → Bytes)
    (input : Bytes) (entry : GasMeter) :
    MeterOk entry (mapEntryResult width price decode finish input entry) := by
  unfold mapEntryResult
  split
  · trivial
  · by_cases affordable : price ≤ entry.gasLeft
    · cases decode input with
      | error fault => simp [chargeGas_of_le _ _ affordable, MeterOk]
      | ok v => simp [chargeGas_of_le _ _ affordable, MeterOk]
    · simp [MeterOk,
        (chargeGas_eq_error_iff entry price .outOfGas).2 ⟨Nat.lt_of_not_ge affordable, rfl⟩]

/-- Stage the G1 field decode, payment and normalized output around a supplied
cleared map. EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:136–149`. -/
private def mapG1Result (cfg : VmConfig) (mapCleared : Fq → Proj Fq) (input : Bytes)
    (entry : GasMeter) : PrecompileResult :=
  mapEntryResult 64 cfg.costs.precompileBlsG1Map bytesToFq (fun x ↦ g1ToBytes (mapCleared x))
    input entry

/-- Stage the G2 field-pair decode, payment and normalized output around a supplied
cleared map. EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:137–151`. -/
private def mapG2Result (cfg : VmConfig) (mapCleared : Fq2 → Proj Fq2) (input : Bytes)
    (entry : GasMeter) : PrecompileResult :=
  mapEntryResult 128 cfg.costs.precompileBlsG2Map bytesToFq2 (fun x ↦ g2ToBytes (mapCleared x))
    input entry

private theorem mapG1Result_eq (cfg : VmConfig) (mapCleared : Fq → Proj Fq)
    (input : Bytes) (entry : GasMeter) :
    mapG1Result cfg mapCleared input entry =
      mapEntryResult 64 cfg.costs.precompileBlsG1Map bytesToFq
        (fun value ↦ g1ToBytes (mapCleared value)) input entry := rfl

private theorem mapG2Result_eq (cfg : VmConfig) (mapCleared : Fq2 → Proj Fq2)
    (input : Bytes) (entry : GasMeter) :
    mapG2Result cfg mapCleared input entry =
      mapEntryResult 128 cfg.costs.precompileBlsG2Map bytesToFq2
        (fun value ↦ g2ToBytes (mapCleared value)) input entry := rfl

private theorem mapEntryResult_satisfies {m : Type → Type} [Monad m] [LawfulMonad m]
    {P : Type} (width price : Nat) (decode : Bytes → Except ExceptionalHalt P)
    (finish : P → Bytes) (input : Bytes) (entry : GasMeter) :
    SatisfiesM (m := m) (MeterOk entry)
      (pure (mapEntryResult width price decode finish input entry)) := by
  exact ⟨pure ⟨_, mapEntryResult_meter width price decode finish input entry⟩,
    map_pure _ _⟩

/-- The EthCurve canonical G1 map with one effective cofactor multiplication. -/
private abbrev clearedG1 := STFSpec.Curve.Internal.BlsG1MapReference.mapFpToG1CanonicalRef

/-- The G1 map action. It runs the private map stage on the input and meter and returns the
result in the monad. It makes no Keccak query. -/
private def bls12MapFpToG1Action {m : Type → Type} [Monad m]
    (cfg : VmConfig) : PrecompileFn m :=
  fun input meter ↦ pure (mapG1Result cfg clearedG1 input meter)

/-- Admit and pay for a BLS12-381 field element before mapping it to G1.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:136–149`. -/
def bls12MapFpToG1 {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : VmConfig) : PrecompileFn m :=
  bls12MapFpToG1Action cfg

/-- The G1 map entry is the 64-byte map stage at the configured G1 map price, with the
canonical field decoder and the normalized encoding of the cleared point. -/
private theorem bls12MapFpToG1_eq {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (input : Bytes) (meter : GasMeter) :
    bls12MapFpToG1 (m := m) cfg input meter =
      pure (mapEntryResult 64 cfg.costs.precompileBlsG1Map bytesToFq
        (fun value ↦ g1ToBytes (clearedG1 value)) input meter) := rfl

/-- Every result of the G1 map entry satisfies `MeterOk` for the entry meter under a lawful
monad. -/
private theorem bls12MapFpToG1_meter {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (cfg : VmConfig) (input : Bytes) (meter : GasMeter) :
    SatisfiesM (MeterOk meter) (bls12MapFpToG1 (m := m) cfg input meter) :=
  mapEntryResult_satisfies 64 cfg.costs.precompileBlsG1Map bytesToFq
    (fun value ↦ g1ToBytes (clearedG1 value)) input meter

/-- An input whose width is not 64 bytes halts with `invalidParameter` before payment.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:137–138`. -/
private theorem bls12MapFpToG1_wrongWidth (cfg : VmConfig) (input : Bytes) (meter : GasMeter)
    (wrong : input.size ≠ 64) :
    bls12MapFpToG1 (m := Id) cfg input meter = .halt .invalidParameter :=
  mapEntryResult_wrongLength 64 cfg.costs.precompileBlsG1Map bytesToFq
    (fun value ↦ g1ToBytes (clearedG1 value)) input meter wrong

/-- A 64-byte input with less gas left than the configured price halts with `outOfGas`
before decoding. EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:141`. -/
private theorem bls12MapFpToG1_unpaid (cfg : VmConfig) (input : Bytes) (meter : GasMeter)
    (width : input.size = 64) (insufficient : meter.gasLeft < cfg.costs.precompileBlsG1Map) :
    bls12MapFpToG1 (m := Id) cfg input meter = .halt .outOfGas :=
  mapEntryResult_unaffordable 64 cfg.costs.precompileBlsG1Map bytesToFq
    (fun value ↦ g1ToBytes (clearedG1 value)) input meter width insufficient

/-- A paid 64-byte input whose field decode fails with `fault` halts with `fault`.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:144–146`. -/
private theorem bls12MapFpToG1_rejected (cfg : VmConfig) (input : Bytes) (meter : GasMeter)
    (width : input.size = 64) (affordable : cfg.costs.precompileBlsG1Map ≤ meter.gasLeft)
    (fault : ExceptionalHalt) (rejected : bytesToFq input = .error fault) :
    bls12MapFpToG1 (m := Id) cfg input meter = .halt fault :=
  mapEntryResult_rejected 64 cfg.costs.precompileBlsG1Map bytesToFq
    (fun value ↦ g1ToBytes (clearedG1 value)) input meter width affordable fault rejected

/-- A paid 64-byte input that decodes to `value` debits the configured price from `gasLeft`
only and returns the normalized bytes of the cleared map of `value`.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:141–149`. -/
private theorem bls12MapFpToG1_success (cfg : VmConfig) (input : Bytes) (meter : GasMeter)
    (width : input.size = 64) (affordable : cfg.costs.precompileBlsG1Map ≤ meter.gasLeft)
    (value : Fq) (admitted : bytesToFq input = .ok value) :
    bls12MapFpToG1 (m := Id) cfg input meter =
      .ok { meter with gasLeft := meter.gasLeft - cfg.costs.precompileBlsG1Map }
        (g1ToBytes (clearedG1 value)) :=
  mapEntryResult_success 64 cfg.costs.precompileBlsG1Map bytesToFq
    (fun point ↦ g1ToBytes (clearedG1 point)) input meter width affordable value admitted

/-- A successful G1 map output has 128 bytes. -/
private theorem bls12MapFpToG1_successWidth (value : Fq) :
    (g1ToBytes (clearedG1 value)).size = 128 := g1ToBytes_size _

/-- The EthCurve canonical G2 map with one effective cofactor multiplication. -/
private abbrev clearedG2 := STFSpec.Curve.Internal.BlsG2MapReference.mapFp2ToG2CanonicalRef

/-- The G2 map action. It runs the private map stage on the input and meter and returns the
result in the monad. It makes no Keccak query. -/
private def bls12MapFp2ToG2Action {m : Type → Type} [Monad m]
    (cfg : VmConfig) : PrecompileFn m :=
  fun input meter ↦ pure (mapG2Result cfg clearedG2 input meter)

/-- Admit and pay for a BLS12-381 field pair before mapping it to G2.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:137–151`. -/
def bls12MapFp2ToG2 {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : VmConfig) : PrecompileFn m :=
  bls12MapFp2ToG2Action cfg

/-- The G2 map entry is the 128-byte map stage at the configured G2 map price, with the
ordered field-pair decoder and the normalized encoding of the cleared point. -/
private theorem bls12MapFp2ToG2_eq {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (input : Bytes) (meter : GasMeter) :
    bls12MapFp2ToG2 (m := m) cfg input meter =
      pure (mapEntryResult 128 cfg.costs.precompileBlsG2Map bytesToFq2
        (fun value ↦ g2ToBytes (clearedG2 value)) input meter) := rfl

/-- Every result of the G2 map entry satisfies `MeterOk` for the entry meter under a lawful
monad. -/
private theorem bls12MapFp2ToG2_meter {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m]
    (cfg : VmConfig) (input : Bytes) (meter : GasMeter) :
    SatisfiesM (MeterOk meter) (bls12MapFp2ToG2 (m := m) cfg input meter) :=
  mapEntryResult_satisfies 128 cfg.costs.precompileBlsG2Map bytesToFq2
    (fun value ↦ g2ToBytes (clearedG2 value)) input meter

/-- An input whose width is not 128 bytes halts with `invalidParameter` before payment.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:138–139`. -/
private theorem bls12MapFp2ToG2_wrongWidth (cfg : VmConfig) (input : Bytes) (meter : GasMeter)
    (wrong : input.size ≠ 128) :
    bls12MapFp2ToG2 (m := Id) cfg input meter = .halt .invalidParameter :=
  mapEntryResult_wrongLength 128 cfg.costs.precompileBlsG2Map bytesToFq2
    (fun value ↦ g2ToBytes (clearedG2 value)) input meter wrong

/-- A 128-byte input with less gas left than the configured price halts with `outOfGas`
before decoding. EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:142`. -/
private theorem bls12MapFp2ToG2_unpaid (cfg : VmConfig) (input : Bytes) (meter : GasMeter)
    (width : input.size = 128) (insufficient : meter.gasLeft < cfg.costs.precompileBlsG2Map) :
    bls12MapFp2ToG2 (m := Id) cfg input meter = .halt .outOfGas :=
  mapEntryResult_unaffordable 128 cfg.costs.precompileBlsG2Map bytesToFq2
    (fun value ↦ g2ToBytes (clearedG2 value)) input meter width insufficient

/-- A paid 128-byte input whose field-pair decode fails with `fault` halts with `fault`.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:145`. -/
private theorem bls12MapFp2ToG2_rejected (cfg : VmConfig) (input : Bytes) (meter : GasMeter)
    (width : input.size = 128) (affordable : cfg.costs.precompileBlsG2Map ≤ meter.gasLeft)
    (fault : ExceptionalHalt) (rejected : bytesToFq2 input = .error fault) :
    bls12MapFp2ToG2 (m := Id) cfg input meter = .halt fault :=
  mapEntryResult_rejected 128 cfg.costs.precompileBlsG2Map bytesToFq2
    (fun value ↦ g2ToBytes (clearedG2 value)) input meter width affordable fault rejected

/-- A paid 128-byte input that decodes to `value` debits the configured price from `gasLeft`
only and returns the normalized bytes of the cleared map of `value`.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:142–151`. -/
private theorem bls12MapFp2ToG2_success (cfg : VmConfig) (input : Bytes) (meter : GasMeter)
    (width : input.size = 128) (affordable : cfg.costs.precompileBlsG2Map ≤ meter.gasLeft)
    (value : Fq2) (admitted : bytesToFq2 input = .ok value) :
    bls12MapFp2ToG2 (m := Id) cfg input meter =
      .ok { meter with gasLeft := meter.gasLeft - cfg.costs.precompileBlsG2Map }
        (g2ToBytes (clearedG2 value)) :=
  mapEntryResult_success 128 cfg.costs.precompileBlsG2Map bytesToFq2
    (fun point ↦ g2ToBytes (clearedG2 point)) input meter width affordable value admitted

/-- A successful G2 map output has 256 bytes. -/
private theorem bls12MapFp2ToG2_successWidth (value : Fq2) :
    (g2ToBytes (clearedG2 value)).size = 256 :=
  g2ToBytes_size _

section MapControls

private def mapWord (v : Nat) : Bytes := (Uint.toBeBytes v).leftPadZero 64

private def mapControlMeter (gas : Nat) : GasMeter := ⟨gas, 37, 61, -11, 6, 3⟩

private def isMapInvalidParameter : PrecompileResult → Bool
  | .halt .invalidParameter => true
  | _ => false

private def isMapOutOfGas : PrecompileResult → Bool
  | .halt .outOfGas => true
  | _ => false

private def matchesMapSuccess (gas : Nat) (bytes : Bytes) : PrecompileResult → Bool
  | .ok meter output =>
    (meter.gasLeft, meter.stateGasLeft, meter.stateGasBaseline, meter.refundCounter,
      meter.stateGasSpilled, meter.stateGasCommittedSpill) == (gas, 37, 61, -11, 6, 3) &&
    output.toList == bytes.toList
  | .halt _ => false

-- Pure unequal marker coordinates check that the reused owner codec normalizes
-- and encodes the supplied complete result. They are not actual BLS maps.
private def mapG1Marker (f : Fq) : Proj Fq := ⟨2 * f, 6, 2⟩

private def mapG2Marker (f : Fq2) : Proj Fq2 :=
  ⟨⟨2 * f.c0, 2 * f.c1⟩, ⟨6, 8⟩, ⟨2, 0⟩⟩

private def mapG1Control (price : Nat) :=
  mapEntryResult 64 price bytesToFq (fun x ↦ g1ToBytes (mapG1Marker x))

private def mapG2Control (price : Nat) :=
  mapEntryResult 128 price bytesToFq2 (fun x ↦ g2ToBytes (mapG2Marker x))

#guard isMapInvalidParameter (mapG1Control 5500 Bytes.empty (mapControlMeter 0))
#guard isMapInvalidParameter (mapG1Control 5500 (mapWord 5 ++ mapWord 7) (mapControlMeter 5500))
#guard isMapOutOfGas (mapG1Control 5500 (mapWord Bls12381.q) (mapControlMeter 5499))
#guard isMapInvalidParameter (mapG1Control 5500 (mapWord Bls12381.q) (mapControlMeter 5500))
#guard matchesMapSuccess 0 (mapWord (Bls12381.q - 1) ++ mapWord 3)
  (mapG1Control 5500 (mapWord (Bls12381.q - 1)) (mapControlMeter 5500))
#guard matchesMapSuccess 1 (mapWord 5 ++ mapWord 3)
  (mapG1Control 7 (mapWord 5) (mapControlMeter 8))
#guard isMapInvalidParameter (mapG2Control 23800 (mapWord 5) (mapControlMeter 0))
#guard isMapInvalidParameter
  (mapG2Control 23800 (mapWord 5 ++ mapWord 7 ++ mapWord 3) (mapControlMeter 23800))
#guard isMapOutOfGas (mapG2Control 23800 (mapWord 5 ++ mapWord Bls12381.q) (mapControlMeter 23799))
#guard isMapInvalidParameter
  (mapG2Control 23800 (mapWord 5 ++ mapWord Bls12381.q) (mapControlMeter 23800))
#guard isMapInvalidParameter
  (mapG2Control 23800 (mapWord Bls12381.q ++ mapWord 5) (mapControlMeter 23800))
#guard isMapInvalidParameter
  (mapG2Control 23800 (mapWord Bls12381.q ++ mapWord Bls12381.q) (mapControlMeter 23800))
#guard matchesMapSuccess 0 (mapWord 5 ++ mapWord 7 ++ mapWord 3 ++ mapWord 4)
  (mapG2Control 23800 (mapWord 5 ++ mapWord 7) (mapControlMeter 23800))
#guard matchesMapSuccess 0 (mapWord 7 ++ mapWord 5 ++ mapWord 3 ++ mapWord 4)
  (mapG2Control 0 (mapWord 7 ++ mapWord 5) (mapControlMeter 0))
#guard matchesMapSuccess 0 (mapWord 0 ++ mapWord 0 ++ mapWord 0 ++ mapWord 0)
  (mapEntryResult 128 0 bytesToFq2 (fun value ↦ g2ToBytes ⟨value, 1, 0⟩)
    (mapWord 5 ++ mapWord 7) (mapControlMeter 0))

end MapControls

section PairingWire

/-- An admissible pairing input width is nonzero and a multiple of 384 bytes.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_pairing.py:41–42`. -/
private def pairingWidth (n : Nat) : Prop := n ≠ 0 ∧ n % 384 = 0

/-- Admissibility of a pairing width is decided by its two conjuncts. -/
private instance (n : Nat) : Decidable (pairingWidth n) :=
  inferInstanceAs (Decidable (n ≠ 0 ∧ n % 384 = 0))

/-- Pairing input bytes with an admissible width. -/
private abbrev PairingInput := {data : Bytes // pairingWidth data.size}

/-- The pairing price `perPair · (length / 384) + base` for an input of `length` bytes.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_pairing.py:45–46`. -/
private def pairingQuote (base perPair length : Nat) : Nat := perPair * (length / 384) + base

/-- Admit and charge a pairing input. A width that is not admissible halts with
`invalidParameter` before payment. Otherwise the quote is charged to `gasLeft`. A failed charge
halts with `outOfGas`, and a paid charge returns the admitted input with the paid meter.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_pairing.py:40–47`. -/
private def preparePairing (base perPair : Nat) (data : Bytes) (entry : GasMeter) :
    Except ExceptionalHalt (PairingInput × GasMeter) :=
  if width : pairingWidth data.size then
    (chargeGas entry (pairingQuote base perPair data.size)).map fun paid ↦ (⟨data, width⟩, paid)
  else
    .error .invalidParameter

/-- Decode the pair at `slot`. The worker decodes the 128-byte G1 slice and checks its subgroup,
then decodes the 256-byte G2 slice and checks its subgroup. A failed subgroup check halts with
`invalidParameter`, and a decoder failure keeps its own halt.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_pairing.py:52–63`. -/
private def pairingPoints (data : PairingInput) (slot : Fin (data.val.size / 384)) :
    Except ExceptionalHalt (Proj Fq × Proj Fq2) := do
  let offset := slot.val * 384
  let g1 ← bytesToG1 (data.val.extract offset (offset + 128))
  if !(Proj.inSubgroup g1Curve Bls12381.r g1) then throw .invalidParameter
  let g2 ← bytesToG2 (data.val.extract (offset + 128) (offset + 384))
  if !(Proj.inSubgroup g2Curve Bls12381.r g2) then throw .invalidParameter
  pure (g1, g2)

/-- Fold `step` from `initial` over the admitted pairs in wire order. The first pair that
`pairingPoints` rejects halts the fold with that halt. -/
private def pairingProduct {R : Type} (initial : R) (step : R → Proj Fq → Proj Fq2 → R)
    (data : PairingInput) : Except ExceptionalHalt R :=
  visit 0 initial
where
  /-- Fold the pairs from position `slot` onward into `acc`. -/
  visit (slot : Nat) (acc : R) : Except ExceptionalHalt R := do
    if next : slot < data.val.size / 384 then
      let (g1, g2) ← pairingPoints data ⟨slot, next⟩
      visit (slot + 1) (step acc g1 g2)
    else
      pure acc
  termination_by data.val.size / 384 - slot

/-- The 32-byte big-endian word of a Boolean, `0³¹‖01` for `true` and `0³²` for `false`.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_pairing.py:67–70`. -/
private def pairingBoolBytes (result : Bool) : Bytes :=
  (U256.ofNat result.toNat).toBeBytes32.toBytes

/-- The pairing wire stage at explicit tariffs. It admits and charges the input and folds `step`
over the decoded pairs from `initial`. On success it returns the paid meter with the Boolean
word of `isOne` on the fold result. The caller supplies the pairing product.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_pairing.py:40–70`. -/
private def pairingWireWith {R : Type} (initial : R) (step : R → Proj Fq → Proj Fq2 → R)
    (isOne : R → Bool) (base perPair : Nat) (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  match preparePairing base perPair data entry with
  | .error problem => .halt problem
  | .ok (admitted, paid) =>
    match pairingProduct initial step admitted with
    | .error problem => .halt problem
    | .ok value => .ok paid (pairingBoolBytes (isOne value))

/-- The pairing wire stage at the configured `blsPairingBase` and `blsPairingPerPair` tariffs. -/
private def pairingWireConfigured {R : Type} (cfg : VmConfig) (initial : R)
    (step : R → Proj Fq → Proj Fq2 → R) (isOne : R → Bool)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  pairingWireWith initial step isOne cfg.costs.blsPairingBase cfg.costs.blsPairingPerPair
    data entry

/-- Two configurations with equal BLS pairing tariffs give the same configured wire stage. -/
private theorem pairingWireConfigured_prices {R : Type} (first second : VmConfig)
    (initial : R) (step : R → Proj Fq → Proj Fq2 → R) (isOne : R → Bool)
    (data : Bytes) (entry : GasMeter)
    (base : first.costs.blsPairingBase = second.costs.blsPairingBase)
    (perPair : first.costs.blsPairingPerPair = second.costs.blsPairingPerPair) :
    pairingWireConfigured first initial step isOne data entry =
      pairingWireConfigured second initial step isOne data entry := by
  simp only [pairingWireConfigured, base, perPair]

/-- An input whose width is not admissible halts with `invalidParameter` before payment.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_pairing.py:41–42`. -/
private theorem preparePairing_wrongWidth (base perPair : Nat) (data : Bytes) (entry : GasMeter)
    (wrong : ¬ pairingWidth data.size) :
    preparePairing base perPair data entry = .error .invalidParameter := by
  simp [preparePairing, wrong]

/-- An admissible input whose charge succeeds gives the admitted input and the charged meter. -/
private theorem preparePairing_paid (base perPair : Nat) (data : Bytes) (entry paid : GasMeter)
    (width : pairingWidth data.size)
    (charged : chargeGas entry (pairingQuote base perPair data.size) = .ok paid) :
    preparePairing base perPair data entry = .ok (⟨data, width⟩, paid) := by
  simp [preparePairing, width, charged, Except.map]

/-- An admissible input whose charge fails with `outOfGas` halts with `outOfGas`.
EELS `vm/precompiled_contracts/bls12_381/bls12_381_pairing.py:47`. -/
private theorem preparePairing_denied (base perPair : Nat) (data : Bytes) (entry : GasMeter)
    (width : pairingWidth data.size)
    (charged : chargeGas entry (pairingQuote base perPair data.size) = .error .outOfGas) :
    preparePairing base perPair data entry = .error .outOfGas := by
  simp [preparePairing, width, charged, Except.map]

set_option maxRecDepth 4096 in
/-- At every pair position the G1 slice has 128 bytes and the G2 slice has 256 bytes. -/
private theorem pairingSlicesSize (data : PairingInput) (slot : Fin (data.val.size / 384)) :
    let offset := slot.val * 384
    (data.val.extract offset (offset + 128)).size = 128 ∧
      (data.val.extract (offset + 128) (offset + 384)).size = 256 := by
  have within : slot.val * 384 + 384 ≤ data.val.size := by
    have := slot.isLt
    omega
  simp only [Bytes.size_extract, Nat.min_eq_left within,
    Nat.min_eq_left (show slot.val * 384 + 128 ≤ data.val.size by omega)]
  omega

/-- The Boolean word has 32 bytes. -/
private theorem pairingBoolBytes_size (result : Bool) : (pairingBoolBytes result).size = 32 :=
  FixedBytes.size_toBytes _

/-- A successful charge of `cost` gives `MeterOk` for any output returned with the charged
meter. -/
private theorem pairingPaidMeterOk (entry paid : GasMeter) (cost : Nat) (output : Bytes)
    (charged : chargeGas entry cost = .ok paid) : MeterOk entry (.ok paid output) := by
  unfold chargeGas at charged
  split at charged
  · contradiction
  · cases charged
    exact ⟨Nat.sub_le _ _, rfl⟩

/-- Every result of the pairing wire stage satisfies `MeterOk` for the entry meter. -/
private theorem pairingWireMeterOk {R : Type} (initial : R)
    (step : R → Proj Fq → Proj Fq2 → R) (isOne : R → Bool)
    (base perPair : Nat) (data : Bytes) (entry : GasMeter) :
    MeterOk entry (pairingWireWith initial step isOne base perPair data entry) := by
  by_cases width : pairingWidth data.size
  · cases paid : chargeGas entry (pairingQuote base perPair data.size) with
    | error problem =>
      simp [pairingWireWith, preparePairing, width, paid, Except.map, MeterOk]
    | ok meter =>
      rw [pairingWireWith, preparePairing_paid _ _ _ _ _ width paid]
      change MeterOk entry (match pairingProduct initial step ⟨data, width⟩ with
        | .error problem => .halt problem
        | .ok value => .ok meter (pairingBoolBytes (isOne value)))
      cases pairingProduct initial step ⟨data, width⟩ with
      | error problem => trivial
      | ok value => exact pairingPaidMeterOk _ _ _ _ paid
  · rw [pairingWireWith, preparePairing_wrongWidth _ _ _ _ width]
    trivial

/-- The configured pairing wire result with the meter certificate for its entry. -/
private def certifiedBlsPairingResult {R : Type} (cfg : VmConfig) (initial : R)
    (step : R → Proj Fq → Proj Fq2 → R) (isOne : R → Bool) (data : Bytes) (entry : GasMeter) :
    {result : PrecompileResult // MeterOk entry result} :=
  ⟨pairingWireConfigured cfg initial step isOne data entry,
    pairingWireMeterOk initial step isOne cfg.costs.blsPairingBase cfg.costs.blsPairingPerPair
      data entry⟩

/-- Use the configured pairing wire result as a certified precompile action. -/
private def certifiedBlsPairingAction {m : Type → Type} [Monad m] {R : Type} (cfg : VmConfig)
    (initial : R) (step : R → Proj Fq → Proj Fq2 → R) (isOne : R → Bool) : PrecompileFn m :=
  fun data entry ↦
    Subtype.val <$> (pure (certifiedBlsPairingResult cfg initial step isOne data entry) : m _)

/-- The action factors through the shared meter predicate for every supplied monad. -/
private theorem certifiedBlsPairingSatisfies {m : Type → Type} [Monad m] {R : Type}
    (cfg : VmConfig) (initial : R) (step : R → Proj Fq → Proj Fq2 → R) (isOne : R → Bool)
    (data : Bytes) (entry : GasMeter) :
    SatisfiesM (MeterOk entry)
      (certifiedBlsPairingAction (m := m) cfg initial step isOne data entry) :=
  ⟨pure (certifiedBlsPairingResult cfg initial step isOne data entry), rfl⟩

/-- In a lawful monad the action returns the exact configured result. -/
private theorem certifiedBlsPairingAction_eq_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Type} (cfg : VmConfig) (initial : R) (step : R → Proj Fq → Proj Fq2 → R)
    (isOne : R → Bool) (data : Bytes) (entry : GasMeter) :
    certifiedBlsPairingAction (m := m) cfg initial step isOne data entry =
      pure (pairingWireConfigured cfg initial step isOne data entry) := by
  simp only [certifiedBlsPairingAction, map_pure, certifiedBlsPairingResult]

/-- A guard meter with `gas` execution gas and distinct marker values in the other five
fields. -/
private def pairingTestEntry (gas : Nat) : GasMeter := ⟨gas, 13, 17, -19, 23, 29⟩

/-- A guard input of `length` bytes whose first byte is `first` and whose other bytes are
zero. -/
private def pairingTestBytes (length : Nat) (first : UInt8 := 0) : Bytes :=
  Bytes.ofList (if length = 0 then [] else first :: List.replicate (length - 1) 0)

/-- A guard fold that counts the visited pairs. -/
private def pairingCount (count : Nat) (_ : Proj Fq) (_ : Proj Fq2) : Nat := count + 1

/-- Run the wire stage at the EELS base 37700 and per-pair price 32600 with the counting fold.
The word is one when the fold visits exactly `expectedCount` pairs. -/
private def pairingTest (expectedCount gas length : Nat) (first : UInt8 := 0) : PrecompileResult :=
  pairingWireWith 0 pairingCount (· == expectedCount) 37700 32600
    (pairingTestBytes length first) (pairingTestEntry gas)

/-- Whether a result succeeds with `remaining` gas left, the other five guard meter fields
unchanged and the 32-byte word of `word`. -/
private def pairingObservesPaid (result : PrecompileResult) (remaining : Nat)
    (word : Bool) : Bool :=
  match result with
  | .ok actual output =>
    actual.gasLeft == remaining && actual.stateGasLeft == 13 &&
      actual.stateGasBaseline == 17 && actual.refundCounter == -19 &&
      actual.stateGasSpilled == 23 && actual.stateGasCommittedSpill == 29 &&
      output.toByteArray ==
        (ByteArray.mk ((List.replicate 31 (0 : UInt8) ++ [if word then 1 else 0]).toArray))
  | .halt _ => false

#guard pairingTest 0 0 0 matches .halt .invalidParameter
#guard pairingTest 0 0 383 matches .halt .invalidParameter
#guard pairingTest 1 70299 384 255 matches .halt .outOfGas
#guard pairingTest 1 70300 384 255 matches .halt .invalidParameter
#guard pairingObservesPaid (pairingTest 1 70309 384) 9 true
#guard pairingObservesPaid (pairingTest 0 70309 384) 9 false
#guard pairingObservesPaid (pairingTest 2 102907 768) 7 true

#print axioms preparePairing_wrongWidth
#print axioms preparePairing_paid
#print axioms preparePairing_denied
#print axioms pairingSlicesSize
#print axioms pairingWireMeterOk

end PairingWire

end STFSpec.Precompiles
