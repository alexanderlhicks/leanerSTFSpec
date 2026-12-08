/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Curve.Point
import STFSpec.Field.Moduli
import STFSpec.Field.Quadratic
import STFSpec.Field.ReferenceEncode
import STFSpec.Field.ReferenceInverse
import STFSpec.Hash.KeccakQuery
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.Precompile

/-!
# BLS12-381 addition precompiles

Library `EthPrecompiles`. The direct entries check the input length,
charge, and decode the two points in order. See EthPrecompiles §§2–7.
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

end STFSpec.Precompiles
