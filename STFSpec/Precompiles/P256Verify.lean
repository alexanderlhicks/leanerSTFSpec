/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Curve.P256Verify
import STFSpec.Field.Moduli
import STFSpec.Hash.KeccakQuery
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.Precompile

/-!
# P256VERIFY precompile

Library `EthPrecompiles`. Charge before reading the five words and enforce
the Amsterdam admission checks before the direct P-256 verifier.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§2–7.
-/

namespace STFSpec.Precompiles

open STFSpec.Base STFSpec.Curve STFSpec.Hash STFSpec.Vm.Core

private def validScalar (scalar : U256) : Bool :=
  decide (0 < scalar.toNat ∧ scalar.toNat < Field.P256.n)

private def verifies (r s x y : U256) (digest : Hash32) : Bool :=
  if !validScalar r then false
  else if !validScalar s then false
  else if Field.P256.p ≤ x.toNat then false
  else if Field.P256.p ≤ y.toNat then false
  else if x = U256.zero ∧ y = U256.zero then false
  else if !P256.isOnCurve x y then false
  else
    match P256.verify r s x y digest with
    | .error _ => false
    | .ok () => true

private def verificationWord (data : Bytes) : Bytes := Id.run do
  if data.size ≠ 160 then return Bytes.empty
  let message := data.extract 0 32
  let r := data.extract 32 64
  let s := data.extract 64 96
  let x := data.extract 96 128
  let y := data.extract 128 160
  let some digest := Hash32.ofBytes? message | return Bytes.empty
  let some r := U256.ofBeBytes? r | return Bytes.empty
  let some s := U256.ofBeBytes? s | return Bytes.empty
  let some x := U256.ofBeBytes? x | return Bytes.empty
  let some y := U256.ofBeBytes? y | return Bytes.empty
  return if verifies r s x y digest then (FixedBytes.ofNat (n := 32) 1).toBytes else Bytes.empty

/-- Charge the selected P256VERIFY price before checking the input.
Pinned EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/p256verify.py:31–90`. -/
def p256verify {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m :=
  fun data meter ↦
    match chargeGas meter cfg.costs.precompileP256Verify with
    | .error fault => pure (.halt fault)
    | .ok paid => pure (.ok paid (verificationWord data))

private theorem incorrectLength (input : Bytes) (different : input.size ≠ 160) :
    verificationWord input = Bytes.empty := by
  simp [verificationWord, different]

private theorem sliceWidth (input : Bytes) (start : Nat) (stop : start + 32 ≤ input.size) :
    (input.extract start (start + 32)).size = 32 := by
  rw [Bytes.size_extract, Nat.min_eq_left stop, Nat.add_sub_cancel_left]

private theorem wordReads (input : Bytes) (start : Nat) (stop : start + 32 ≤ input.size) :
    U256.ofBeBytes? (input.extract start (start + 32)) =
      some (U256.ofNat (Uint.ofBeBytes (input.extract start (start + 32)))) := by
  simp [U256.ofBeBytes?, sliceWidth input start stop]

private theorem exactWidthDecodes (input : Bytes) (width : input.size = 160) :
    ∃ digest, Hash32.ofBytes? (input.extract 0 32) = some digest ∧
      verificationWord input =
        if verifies
          (U256.ofNat (Uint.ofBeBytes (input.extract 32 64)))
          (U256.ofNat (Uint.ofBeBytes (input.extract 64 96)))
          (U256.ofNat (Uint.ofBeBytes (input.extract 96 128)))
          (U256.ofNat (Uint.ofBeBytes (input.extract 128 160))) digest
        then (FixedBytes.ofNat (n := 32) 1).toBytes else Bytes.empty := by
  have digestWidth : (input.extract 0 32).size = 32 := sliceWidth input 0 (by rw [width]; decide)
  cases decoded : Hash32.ofBytes? (input.extract 0 32) with
  | none => exact ((Hash32.ofBytes?_eq_none_iff.mp decoded) digestWidth).elim
  | some digest =>
    refine ⟨digest, rfl, ?_⟩
    have r := wordReads input 32 (by rw [width]; decide)
    have s := wordReads input 64 (by rw [width]; decide)
    have x := wordReads input 96 (by rw [width]; decide)
    have y := wordReads input 128 (by rw [width]; decide)
    change U256.ofBeBytes? (input.extract 32 64) = _ at r
    change U256.ofBeBytes? (input.extract 64 96) = _ at s
    change U256.ofBeBytes? (input.extract 96 128) = _ at x
    change U256.ofBeBytes? (input.extract 128 160) = _ at y
    simp only [verificationWord, width, ne_self_iff_false, ite_false, decoded, r, s, x, y]
    rfl

private theorem verifies_iff (r s x y : U256) (digest : Hash32) :
    verifies r s x y digest = true ↔
      (0 < r.toNat ∧ r.toNat < Field.P256.n) ∧
      (0 < s.toNat ∧ s.toNat < Field.P256.n) ∧
      x.toNat < Field.P256.p ∧ y.toNat < Field.P256.p ∧
      ¬ (x = U256.zero ∧ y = U256.zero) ∧
      P256.isOnCurve x y = true ∧ P256.verify r s x y digest = .ok () := by
  by_cases hr : 0 < r.toNat ∧ r.toNat < Field.P256.n
  case neg => simp [verifies, validScalar, hr]
  by_cases hs : 0 < s.toNat ∧ s.toNat < Field.P256.n
  case neg => simp [verifies, validScalar, hr, hs]
  by_cases hx : x.toNat < Field.P256.p
  case neg => simp [verifies, validScalar, hr, hs, hx, Nat.le_of_not_gt hx]
  have nx := Nat.not_le_of_lt hx
  by_cases hy : y.toNat < Field.P256.p
  case neg => simp [verifies, validScalar, hr, hs, hx, nx, hy, Nat.le_of_not_gt hy]
  have ny := Nat.not_le_of_lt hy
  by_cases hzero : x = U256.zero ∧ y = U256.zero
  · simp [verifies, validScalar, hr, hs, hzero]
  · cases hcurve : P256.isOnCurve x y <;>
      cases hresult : P256.verify r s x y digest <;>
      simp [verifies, validScalar, hr, hs, hx, nx, hy, ny, hzero, hcurve, hresult]

private theorem verificationWord_range (input : Bytes) :
    verificationWord input = Bytes.empty ∨
    verificationWord input = (FixedBytes.ofNat (n := 32) 1).toBytes := by
  by_cases h : input.size = 160
  · obtain ⟨_, _, output⟩ := exactWidthDecodes input h
    rw [output]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl (incorrectLength input h)

private theorem selectedCharge {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (input : Bytes) (meter : GasMeter) :
    p256verify (m := m) cfg input meter =
      if meter.gasLeft < cfg.costs.precompileP256Verify then pure (.halt .outOfGas)
      else pure (.ok { meter with gasLeft := meter.gasLeft - cfg.costs.precompileP256Verify }
        (verificationWord input)) := by
  by_cases h : meter.gasLeft < cfg.costs.precompileP256Verify <;>
    simp [p256verify, chargeGas, h]

private theorem paidMalformedLength (cfg : VmConfig) (input : Bytes) (meter : GasMeter)
    (affordable : cfg.costs.precompileP256Verify ≤ meter.gasLeft) (wrongLength : input.size ≠ 160) :
    p256verify (m := Id) cfg input meter =
      .ok { meter with gasLeft := meter.gasLeft - cfg.costs.precompileP256Verify } Bytes.empty := by
  simp [selectedCharge, Nat.not_lt_of_ge affordable, incorrectLength input wrongLength, pure, Pure.pure]

private theorem certifiedPrecompile {m : Type → Type} [Monad m] [LawfulMonad m] [KeccakQuery m]
    (cfg : VmConfig) (input : Bytes) (meter : GasMeter) :
    SatisfiesM (MeterOk meter) (p256verify (m := m) cfg input meter) := by
  rw [selectedCharge]
  split
  · exact ⟨pure ⟨.halt .outOfGas, trivial⟩, by simp⟩
  · have law : MeterOk meter
        (.ok { meter with gasLeft := meter.gasLeft - cfg.costs.precompileP256Verify }
          (verificationWord input)) := ⟨Nat.sub_le _ _, by cases meter <;> rfl⟩
    exact ⟨pure ⟨_, law⟩, by simp⟩

end STFSpec.Precompiles
