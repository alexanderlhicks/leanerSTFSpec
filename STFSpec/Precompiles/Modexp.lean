/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Field.ReferencePower
import STFSpec.Hash.KeccakQuery
import STFSpec.Precompiles.ModexpPricing
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.Memory
import STFSpec.Vm.Core.Precompile

/-!
# MODEXP

Library `EthPrecompiles`. Admit the three declared widths, charge the configured
quote, then compute the exact-width residue. See
`STFSpec/informal/modules/EthPrecompiles.md` §2.3.
-/

namespace STFSpec.Precompiles

open STFSpec.Base STFSpec.Field STFSpec.Hash STFSpec.Vm.Core

private def residue (base exponent modulus : Nat) (_positive : 0 < modulus) : Nat :=
  if greater : 1 < modulus then
    letI : FieldModulus modulus := ⟨greater, none⟩
    ((PrimeFieldRef.ofNat (p := modulus) base).pow exponent).toNat
  else 0

private theorem residue_eq (base exponent modulus : Nat) (positive : 0 < modulus) :
    residue base exponent modulus positive = base ^ exponent % modulus := by
  unfold residue
  split
  · rename_i greater
    letI : FieldModulus modulus := ⟨greater, none⟩
    change ((PrimeFieldRef.ofNat (p := modulus) base).pow exponent).toNat =
      base ^ exponent % modulus
    rw [PrimeFieldRef.toNat_pow, PrimeFieldRef.toNat_ofNat, ← Nat.pow_mod]
  · have one : modulus = 1 := by omega
    subst modulus
    exact (Nat.mod_one _).symm

private def readNat (data : Bytes) (start width : Nat) : Nat :=
  Uint.ofBeBytes (data.extractPadded start width)

private theorem readNat_bound (data : Bytes) (start width : Nat) :
    readNat data start width < 2 ^ (8 * width) := by
  unfold readNat
  have observed := Uint.ofBeBytes_lt (data.extractPadded start width)
  rwa [Bytes.size_extractPadded] at observed

private theorem readNat_eq_bufferRead (data : Bytes) (start width : Nat)
    (startFits : start < 2 ^ 256) (widthFits : width < 2 ^ 256) :
    readNat data start width =
      Uint.ofBeBytes (bufferRead data (U256.ofNat start) (U256.ofNat width)) := by
  rw [bufferRead_eq_extractPadded, U256.toNat_ofNat_of_lt startFits,
    U256.toNat_ofNat_of_lt widthFits]
  rfl

private structure Lengths where
  base : Nat
  exponent : Nat
  modulus : Nat

private def descriptor (data : Bytes) : Except ExceptionalHalt Lengths :=
  let baseWidth := readNat data 0 32
  if baseWidth > 1024 then .error (.precompileHalt "Mod-exp base length is too large")
  else
    let exponentWidth := readNat data 32 32
    if exponentWidth > 1024 then .error (.precompileHalt "Mod-exp exponent length is too large")
    else
      let modulusWidth := readNat data 64 32
      if modulusWidth > 1024 then .error (.precompileHalt "Mod-exp modulus length is too large")
      else .ok ⟨baseWidth, exponentWidth, modulusWidth⟩

private theorem descriptor_lengths (data : Bytes) (lengths : Lengths)
    (admitted : descriptor data = .ok lengths) :
    lengths.base ≤ 1024 ∧ lengths.exponent ≤ 1024 ∧ lengths.modulus ≤ 1024 := by
  by_cases baseTooLarge : 1024 < readNat data 0 32
  · simp [descriptor, baseTooLarge] at admitted
  by_cases exponentTooLarge : 1024 < readNat data 32 32
  · simp [descriptor, baseTooLarge, exponentTooLarge] at admitted
  by_cases modulusTooLarge : 1024 < readNat data 64 32
  · simp [descriptor, baseTooLarge, exponentTooLarge, modulusTooLarge] at admitted
  have named :
      (⟨readNat data 0 32, readNat data 32 32, readNat data 64 32⟩ : Lengths) = lengths := by
    simpa [descriptor, baseTooLarge, exponentTooLarge, modulusTooLarge] using admitted
  cases named
  exact ⟨Nat.le_of_not_gt baseTooLarge, Nat.le_of_not_gt exponentTooLarge,
    Nat.le_of_not_gt modulusTooLarge⟩

private theorem admitted_window_bound (data : Bytes) (lengths : Lengths)
    (admitted : descriptor data = .ok lengths) :
    96 + lengths.base + lengths.exponent + lengths.modulus < 2 ^ 256 := by
  obtain ⟨baseFits, exponentFits, modulusFits⟩ := descriptor_lengths data lengths admitted
  have finite : 96 + lengths.base + lengths.exponent + lengths.modulus ≤ 3168 := by omega
  exact Nat.lt_of_le_of_lt finite (by decide)

private def configuredGasCost (tariffs : ModexpGasCosts)
    (baseWidth modulusWidth exponentWidth exponentHead : Nat) : Nat :=
  let width := max baseWidth modulusWidth
  let complexity := if width ≤ tariffs.shortWidthLimit then tariffs.shortComplexity
    else tariffs.longComplexityFactor * ((width + 7) / 8)^2
  let iterations := max 1 (tariffs.exponentTailFactor * (exponentWidth - 32) + exponentHead.log2)
  max tariffs.minimum (complexity * iterations)

private theorem configuredGasCost_eq_pinned
    (baseWidth modulusWidth exponentWidth exponentHead : Nat) :
    configuredGasCost ⟨500, 32, 16, 2, 16⟩ baseWidth modulusWidth exponentWidth exponentHead =
      Modexp.gasCost baseWidth modulusWidth exponentWidth exponentHead := rfl

private theorem configuredGasCost_minimum (tariffs : ModexpGasCosts)
    (baseWidth modulusWidth exponentWidth exponentHead : Nat) :
    tariffs.minimum ≤
      configuredGasCost tariffs baseWidth modulusWidth exponentWidth exponentHead :=
  Nat.le_max_left _ _

private def quote (tariffs : ModexpGasCosts) (data : Bytes) (lengths : Lengths) : Nat :=
  let exponentStart := 96 + lengths.base
  let exponentHead := readNat data exponentStart (min 32 lengths.exponent)
  configuredGasCost tariffs lengths.base lengths.modulus lengths.exponent exponentHead

private def operation (data : Bytes) (lengths : Lengths) : Bytes :=
  if lengths.base = 0 ∧ lengths.modulus = 0 then Bytes.empty
  else
    let base := readNat data 96 lengths.base
    let exponentStart := 96 + lengths.base
    let exponent := readNat data exponentStart lengths.exponent
    let modulus := readNat data (exponentStart + lengths.exponent) lengths.modulus
    if positive : 0 < modulus then
      (Uint.toBeBytes (residue base exponent modulus positive)).leftPadZero lengths.modulus
    else
      Bytes.empty.leftPadZero lengths.modulus

private theorem operation_size (data : Bytes) (lengths : Lengths) :
    (operation data lengths).size = lengths.modulus := by
  unfold operation
  split
  next zero => simp [zero.2, Bytes.size_empty]
  next =>
    dsimp only
    split
    next positive =>
      rw [Bytes.size_leftPadZero, Nat.max_eq_right]
      apply (Uint.size_toBeBytes_le_iff _ _).mpr
      rw [residue_eq]
      exact Nat.lt_trans (Nat.mod_lt _ positive) (readNat_bound _ _ _)
    next =>
      rw [Bytes.size_leftPadZero, Bytes.size_empty, Nat.zero_max]

private theorem operation_nonzero_model (data : Bytes) (lengths : Lengths)
    (positive : 0 < readNat data (96 + lengths.base + lengths.exponent) lengths.modulus)
    (reached : ¬ (lengths.base = 0 ∧ lengths.modulus = 0)) :
    operation data lengths =
      (Uint.toBeBytes (readNat data 96 lengths.base ^
          readNat data (96 + lengths.base) lengths.exponent %
          readNat data (96 + lengths.base + lengths.exponent) lengths.modulus)).leftPadZero
        lengths.modulus := by
  rw [operation, ite_eq_right reached]
  dsimp only
  rw [dite_eq_left positive, residue_eq]

private def raw (tariffs : ModexpGasCosts) (data : Bytes) (meter : GasMeter) : PrecompileResult :=
  match descriptor data with
  | .error error => .halt error
  | .ok lengths =>
    match chargeGas meter (quote tariffs data lengths) with
    | .error error => .halt error
    | .ok paid => .ok paid (operation data lengths)

private theorem raw_rejected (tariffs : ModexpGasCosts) (data : Bytes) (meter : GasMeter)
    (error : ExceptionalHalt) (rejected : descriptor data = .error error) :
    raw tariffs data meter = .halt error := by
  simp [raw, rejected]

private theorem raw_denied (tariffs : ModexpGasCosts) (data : Bytes) (meter : GasMeter)
    (lengths : Lengths) (admitted : descriptor data = .ok lengths)
    (unaffordable : meter.gasLeft < quote tariffs data lengths) :
    raw tariffs data meter = .halt .outOfGas := by
  simp only [raw, admitted,
    (chargeGas_eq_error_iff meter (quote tariffs data lengths) .outOfGas).mpr
      ⟨unaffordable, rfl⟩]

private theorem raw_paid (tariffs : ModexpGasCosts) (data : Bytes) (meter : GasMeter)
    (lengths : Lengths) (admitted : descriptor data = .ok lengths)
    (affordable : quote tariffs data lengths ≤ meter.gasLeft) :
    raw tariffs data meter =
      .ok { meter with gasLeft := meter.gasLeft - quote tariffs data lengths }
        (operation data lengths) := by
  simp only [raw, admitted, chargeGas_of_le _ _ affordable]

private theorem raw_paid_width (tariffs : ModexpGasCosts) (data : Bytes) (meter : GasMeter)
    (lengths : Lengths) (admitted : descriptor data = .ok lengths)
    (affordable : quote tariffs data lengths ≤ meter.gasLeft) :
    ∃ paid output, raw tariffs data meter = .ok paid output ∧ output.size = lengths.modulus :=
  ⟨_, _, raw_paid tariffs data meter lengths admitted affordable, operation_size data lengths⟩

private theorem raw_meter (tariffs : ModexpGasCosts) (data : Bytes) (meter : GasMeter) :
    MeterOk meter (raw tariffs data meter) := by
  cases h : descriptor data with
  | error error =>
    rw [raw_rejected tariffs data meter error h]
    exact True.intro
  | ok lengths =>
    by_cases affordable : quote tariffs data lengths ≤ meter.gasLeft
    · rw [raw_paid tariffs data meter lengths h affordable]
      exact ⟨Nat.sub_le _ _, by cases meter <;> rfl⟩
    · rw [raw_denied tariffs data meter lengths h (Nat.lt_of_not_ge affordable)]
      exact True.intro

/-- Charge the configured MODEXP price after the ordered length checks.
On payment, return the declared modulus width in big-endian bytes.
Pinned EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/modexp.py:24–73`. -/
def modexp {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m :=
  fun data meter ↦ pure (raw cfg.costs.modexp data meter)

private theorem modexp_tariff_congr {m : Type → Type} [Monad m] [KeccakQuery m]
    (a b : VmConfig) (sameTariffs : a.costs.modexp = b.costs.modexp) :
    modexp (m := m) a = modexp b := by
  unfold modexp
  rw [sameTariffs]

private theorem modexp_meter {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (cfg : VmConfig) (data : Bytes) (meter : GasMeter) :
    SatisfiesM (MeterOk meter) (modexp (m := m) cfg data meter) := by
  refine
    ⟨pure ⟨raw cfg.costs.modexp data meter, raw_meter cfg.costs.modexp data meter⟩, ?_⟩
  rw [map_pure]
  rfl

end STFSpec.Precompiles
