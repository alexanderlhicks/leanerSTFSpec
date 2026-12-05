/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Curve.Point
import STFSpec.Field.Moduli
import STFSpec.Field.ReferenceEncode
import STFSpec.Field.ReferenceInverse
import STFSpec.Hash.KeccakQuery
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.Precompile

/-!
# BN254 addition and multiplication precompiles

Library `EthPrecompiles`. The direct entries charge before reading their
padded input windows and return two normalized 32-byte coordinates.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§2–7.
-/

namespace STFSpec.Precompiles

open STFSpec.Base STFSpec.Curve STFSpec.Field STFSpec.Hash STFSpec.Vm.Core

private local instance : FieldModulus Bn254.q where
  one_lt := by decide
  sqrtExp? := none

private abbrev Fq := PrimeFieldRef Bn254.q
private abbrev G1 := Proj Fq

private local instance (n : Nat) : OfNat Fq n := ⟨PrimeFieldRef.ofNat n⟩

private def curve : Weierstrass Fq := ⟨0, 3⟩

private def point (x y : Fq) : G1 := ⟨x, y, if x = 0 ∧ y = 0 then 0 else 1⟩

private def bytesToG1 (data : Bytes) : Except ExceptionalHalt G1 :=
  if data.size ≠ 64 then .error .invalidParameter
  else
    match PrimeFieldRef.ofBytesBE? (data.extract 0 32).toByteArray with
    | none => .error .invalidParameter
    | some x =>
      match PrimeFieldRef.ofBytesBE? (data.extract 32 64).toByteArray with
      | none => .error .invalidParameter
      | some y =>
        let result := point x y
        if Proj.isOnCurve curve result then .ok result else .error .invalidParameter

private theorem coordinateWidth (a : Fq) : a.toNat < 256 ^ 32 :=
  Nat.lt_trans a.toNat_lt (by decide : Bn254.q < 256 ^ 32)

private def fieldBytes (a : Fq) : Bytes :=
  Bytes.ofByteArray (PrimeFieldRef.toBytesBE 32 a (coordinateWidth a))

private def g1ToBytes (a : G1) : Bytes :=
  let (x, y) := Proj.toXY PrimeFieldRef.inv0 a
  fieldBytes x ++ fieldBytes y

private def addPayload (input : Bytes) : Except ExceptionalHalt G1 := do
  let left ← bytesToG1 (input.extractPadded 0 64)
  let right ← bytesToG1 (input.extractPadded 64 64)
  pure (Proj.add curve left right)

private def mulPayload (input : Bytes) : Except ExceptionalHalt G1 := do
  let base ← bytesToG1 (input.extractPadded 0 64)
  let scalar := Uint.ofBeBytes (input.extractPadded 64 32)
  pure (Proj.mulNat curve base scalar)

private def g1Precompile {m : Type → Type} [Monad m] (price : Nat)
    (operation : Bytes → Except ExceptionalHalt G1) : PrecompileFn m :=
  fun input meter ↦
    match chargeGas meter price with
    | .error fault => pure (.halt fault)
    | .ok paid =>
      match operation input with
      | .error _ => pure (.halt .outOfGas)
      | .ok result => pure (.ok paid (g1ToBytes result))

/-- Charge the ECADD price, decode the left and right points in order and return their sum.
Pinned EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:140–165`. -/
def altBn128Add {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m :=
  g1Precompile cfg.costs.precompileEcAdd addPayload

/-- Charge the ECMUL price, decode the point and multiply by the complete padded scalar.
Pinned EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:168–193`. -/
def altBn128Mul {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m :=
  g1Precompile cfg.costs.precompileEcMul mulPayload

private theorem fieldBytes_eq (a : Fq) : fieldBytes a = (Uint.toBeBytes a.toNat).leftPadZero 32 := by
  rw [fieldBytes, PrimeFieldRef.toBytesBE_eq, Bytes.ofByteArray_toByteArray]

private theorem fieldBytes_size (a : Fq) : (fieldBytes a).size = 32 := by
  rw [fieldBytes, Bytes.size_ofByteArray, PrimeFieldRef.size_toBytesBE]

private theorem g1ToBytes_eq (a : G1) :
    g1ToBytes a =
      let (x, y) := Proj.toXY PrimeFieldRef.inv0 a
      (Uint.toBeBytes x.toNat).leftPadZero 32 ++ (Uint.toBeBytes y.toNat).leftPadZero 32 := by
  simp only [g1ToBytes, fieldBytes_eq]

private theorem g1ToBytes_size (a : G1) : (g1ToBytes a).size = 64 := by
  simp only [g1ToBytes, Bytes.size_append, fieldBytes_size]

private theorem wrongWidth (input : Bytes) (different : input.size ≠ 64) :
    bytesToG1 input = .error .invalidParameter := by
  rw [bytesToG1, ite_eq_left different]

private theorem decodedValid (input : Bytes) (p : G1) (decoded : bytesToG1 input = .ok p) :
    Proj.isOnCurve curve p = true := by
  by_cases different : input.size ≠ 64
  · rw [wrongWidth input different] at decoded
    cases decoded
  rw [bytesToG1, ite_eq_right different] at decoded
  cases hx : PrimeFieldRef.ofBytesBE? (p := Bn254.q) (input.extract 0 32).toByteArray with
  | none =>
    rw [hx] at decoded
    cases decoded
  | some x =>
    rw [hx] at decoded
    cases hy : PrimeFieldRef.ofBytesBE? (p := Bn254.q) (input.extract 32 64).toByteArray with
    | none =>
      rw [hy] at decoded
      cases decoded
    | some y =>
      rw [hy] at decoded
      change (if Proj.isOnCurve curve (point x y) = true then
        (Except.ok (point x y) : Except ExceptionalHalt G1) else Except.error .invalidParameter) =
          Except.ok p at decoded
      by_cases admitted : Proj.isOnCurve curve (point x y) = true
      · rw [ite_eq_left admitted] at decoded
        cases decoded
        exact admitted
      · rw [ite_eq_right admitted] at decoded
        cases decoded

private theorem denied {m : Type → Type} [Monad m] (price : Nat)
    (operation : Bytes → Except ExceptionalHalt G1) (input : Bytes) (meter : GasMeter)
    (short : meter.gasLeft < price) :
    g1Precompile (m := m) price operation input meter = pure (.halt .outOfGas) := by
  rw [g1Precompile, (chargeGas_eq_error_iff _ _ _).2 ⟨short, rfl⟩]

private theorem paidMalformed {m : Type → Type} [Monad m] (price : Nat)
    (operation : Bytes → Except ExceptionalHalt G1) (input : Bytes) (meter : GasMeter)
    (affordable : price ≤ meter.gasLeft) (malformed : operation input = .error .invalidParameter) :
    g1Precompile (m := m) price operation input meter = pure (.halt .outOfGas) := by
  rw [g1Precompile, chargeGas_of_le _ _ affordable, malformed]

private theorem paid {m : Type → Type} [Monad m] (price : Nat)
    (operation : Bytes → Except ExceptionalHalt G1) (input : Bytes) (meter : GasMeter)
    (result : G1) (affordable : price ≤ meter.gasLeft) (accepted : operation input = .ok result) :
    g1Precompile (m := m) price operation input meter =
      pure (.ok { meter with gasLeft := meter.gasLeft - price } (g1ToBytes result)) := by
  rw [g1Precompile, chargeGas_of_le _ _ affordable, accepted]

end STFSpec.Precompiles
