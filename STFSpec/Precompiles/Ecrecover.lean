/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Curve.Secp256k1Recovery
import STFSpec.Field.Moduli
import STFSpec.Hash.KeccakQuery
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.Precompile

/-!
# ECRECOVER precompile

Library `EthPrecompiles`. Charge execution gas, read four padded words and
recover the raw public key before querying Keccak.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §2.3.
-/

namespace STFSpec.Precompiles

open STFSpec.Base STFSpec.Hash STFSpec.Vm.Core

private def readWord (data : Bytes) (offset : Nat) : U256 :=
  U256.ofNat (Uint.ofBeBytes (data.extractPadded offset 32))

private def recoverKey (data : Bytes) : Option Bytes64 := do
  let digest ← Hash32.ofBytes? (data.extractPadded 0 32)
  let v := readWord data 32
  let r := readWord data 64
  let s := readWord data 96
  if v.toNat ≠ 27 ∧ v.toNat ≠ 28 then none
  else if r.toNat = 0 ∨ STFSpec.Field.Secp256k1.n ≤ r.toNat then none
  else if s.toNat = 0 ∨ STFSpec.Field.Secp256k1.n ≤ s.toNat then none
  else (STFSpec.Curve.Secp256k1.recover r s (v.toNat == 28) digest).toOption

private def outputAddress (digest : Hash32) : Bytes := (digest.toBytes.extract 12 32).leftPadZero 32

/-- Charge the configured ECRECOVER price and return the padded address on recovery.
Pinned EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/ecrecover.py:26–64`. -/
def ecrecover {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m :=
  fun input meter =>
    match chargeGas meter cfg.costs.precompileEcrecover with
    | .error fault => pure (.halt fault)
    | .ok paid =>
      match recoverKey input with
      | none => pure (.ok paid Bytes.empty)
      | some key => do
        let digest ← KeccakQuery.keccak key.toBytes.toByteArray
        pure (.ok paid (outputAddress digest))

private theorem denied {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) (input : Bytes)
    (meter : GasMeter) (unaffordable : meter.gasLeft < cfg.costs.precompileEcrecover) :
    ecrecover (m := m) cfg input meter = pure (.halt .outOfGas) := by
  delta ecrecover
  rw [(chargeGas_eq_error_iff _ _ _).mpr ⟨unaffordable, rfl⟩]

private theorem paidRejected {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (input : Bytes) (meter : GasMeter) (affordable : cfg.costs.precompileEcrecover ≤ meter.gasLeft)
    (failure : recoverKey input = none) :
    ecrecover (m := m) cfg input meter =
      pure (.ok { meter with gasLeft := meter.gasLeft - cfg.costs.precompileEcrecover } Bytes.empty) := by
  delta ecrecover
  rw [chargeGas_of_le _ _ affordable, failure]

private theorem paidRecovered {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (input : Bytes) (meter : GasMeter) (affordable : cfg.costs.precompileEcrecover ≤ meter.gasLeft)
    (key : Bytes64) (recovery : recoverKey input = some key) :
    ecrecover (m := m) cfg input meter = (do
      let digest ← KeccakQuery.keccak key.toBytes.toByteArray
      pure (.ok { meter with gasLeft := meter.gasLeft - cfg.costs.precompileEcrecover } (outputAddress digest))) := by
  delta ecrecover
  rw [chargeGas_of_le _ _ affordable, recovery]

private theorem digestWidth (input : Bytes) :
    ∃ digest, Hash32.ofBytes? (input.extractPadded 0 32) = some digest := by
  cases h : Hash32.ofBytes? (input.extractPadded 0 32) with
  | none => exact ((Hash32.ofBytes?_eq_none_iff.mp h) (Bytes.size_extractPadded _ _ _)).elim
  | some digest => exact ⟨digest, rfl⟩

private theorem wordReads (input : Bytes) (offset : Nat) :
    U256.ofBeBytes? (input.extractPadded offset 32) = some (readWord input offset) := by
  let word := input.extractPadded offset 32
  have width : word.size = 32 := Bytes.size_extractPadded input offset 32
  have fits := Uint.ofBeBytes_lt word
  rw [width] at fits
  apply (U256.ofBeBytes?_eq_some_iff word (readWord input offset)).mpr
  exact ⟨Nat.le_of_eq width, U256.toNat_ofNat_of_lt fits⟩

private theorem outputSize (digest : Hash32) : (outputAddress digest).size = 32 := by
  rw [outputAddress, Bytes.size_leftPadZero, Bytes.size_extract, Hash32.size_toBytes]
  decide

private theorem outputBytes (digest : Hash32) : (outputAddress digest).toList =
    List.replicate 12 0 ++ (digest.toBytes.toList.drop 12).take 20 := by
  rw [outputAddress, Bytes.toList_leftPadZero, Bytes.size_extract, Hash32.size_toBytes, Bytes.toList_extract]
  rfl

private theorem meterAfterCharge (input charged : GasMeter) (gas : Nat) (output : Bytes)
    (payment : chargeGas input gas = .ok charged) : MeterOk input (.ok charged output) := by
  by_cases short : input.gasLeft < gas
  · have denial : chargeGas input gas = .error .outOfGas :=
      (chargeGas_eq_error_iff input gas .outOfGas).mpr ⟨short, rfl⟩
    rw [denial] at payment
    contradiction
  · rw [chargeGas_of_le input gas (Nat.le_of_not_gt short)] at payment
    cases payment
    exact ⟨Nat.sub_le _ _, by cases input <;> rfl⟩

private theorem certified {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (cfg : VmConfig) (input : Bytes) (meter : GasMeter) :
    SatisfiesM (MeterOk meter) (ecrecover (m := m) cfg input meter) := by
  cases payment : chargeGas meter cfg.costs.precompileEcrecover with
  | error fault =>
    refine ⟨pure ⟨.halt fault, trivial⟩, ?_⟩
    delta ecrecover
    simp [payment]
  | ok charged =>
    cases recovery : recoverKey input with
    | none =>
      refine ⟨pure ⟨.ok charged Bytes.empty, meterAfterCharge meter charged _ _ payment⟩, ?_⟩
      delta ecrecover
      simp [payment, recovery]
    | some key =>
      refine ⟨(do
        let digest ← KeccakQuery.keccak key.toBytes.toByteArray
        pure ⟨.ok charged (outputAddress digest), meterAfterCharge meter charged _ _ payment⟩), ?_⟩
      delta ecrecover
      simp [payment, recovery]

private theorem extractPadded_fromPrefix (input : Bytes) (start width prefixWidth : Nat)
    (within : start + width ≤ prefixWidth) :
    (input.extractPadded 0 prefixWidth).extractPadded start width = input.extractPadded start width := by
  apply Bytes.ext
  rw [Bytes.toList_extractPadded (input.extractPadded 0 prefixWidth) start width,
    Bytes.toList_extractPadded input start width]
  apply congrArg List.ofFn
  funext i
  have index : start + i.val < prefixWidth := by have _ := i.isLt; omega
  have byte : start + i.val < (input.extractPadded 0 prefixWidth).size := by
    rw [Bytes.size_extractPadded]
    exact index
  rw [List.getElem?_eq_getElem (by rw [Bytes.length_toList]; exact byte), Option.getD_some,
    Bytes.getElem_toList (input.extractPadded 0 prefixWidth) (start + i.val) byte,
    Bytes.getElem_extractPadded input 0 prefixWidth (start + i.val) index]
  simp only [Nat.zero_add]
  by_cases available : start + i.val < input.size
  · rw [dite_eq_left available, List.getElem?_eq_getElem (by rw [Bytes.length_toList]; exact available),
      Option.getD_some, Bytes.getElem_toList input (start + i.val) available]
  · rw [dite_eq_right available,
      List.getElem?_eq_none (by rw [Bytes.length_toList]; exact Nat.not_lt.mp available), Option.getD_none]

private theorem recoverKey_fromPrefix (input : Bytes) :
    recoverKey (input.extractPadded 0 128) = recoverKey input := by
  simp only [recoverKey, readWord, extractPadded_fromPrefix input 0 32 128 (by decide),
    extractPadded_fromPrefix input 32 32 128 (by decide),
    extractPadded_fromPrefix input 64 32 128 (by decide),
    extractPadded_fromPrefix input 96 32 128 (by decide)]
  rfl

private theorem dependsOnPaddedPrefix {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (input other : Bytes) (meter : GasMeter) (samePrefix : input.extractPadded 0 128 = other.extractPadded 0 128) :
    ecrecover (m := m) cfg input meter = ecrecover (m := m) cfg other meter := by
  have key : recoverKey input = recoverKey other := by
    rw [← recoverKey_fromPrefix input, samePrefix, recoverKey_fromPrefix]
  delta ecrecover
  rw [key]

private theorem ecrecoverCostCongruence {m : Type → Type} [Monad m] [KeccakQuery m]
    (first second : VmConfig) (input : Bytes) (meter : GasMeter)
    (same : first.costs.precompileEcrecover = second.costs.precompileEcrecover) :
    ecrecover (m := m) first input meter = ecrecover (m := m) second input meter := by
  delta ecrecover
  rw [same]

private theorem successOutputSize (cfg : VmConfig) (input output : Bytes) (initial final : GasMeter)
    (success : ecrecover (m := Id) cfg input initial = .ok final output) :
    output.size = 0 ∨ output.size = 32 := by
  by_cases affordable : cfg.costs.precompileEcrecover ≤ initial.gasLeft
  · cases recovered : recoverKey input with
    | none =>
      rw [paidRejected cfg input initial affordable recovered] at success
      cases success
      exact Or.inl Bytes.size_empty
    | some key =>
      rw [paidRecovered cfg input initial affordable key recovered] at success
      cases success
      exact Or.inr (outputSize _)
  · rw [denied cfg input initial (Nat.lt_of_not_ge affordable)] at success
    cases success

end STFSpec.Precompiles
