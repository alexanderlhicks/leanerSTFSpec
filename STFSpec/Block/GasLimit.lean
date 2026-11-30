/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Core.GasCosts

/-!
# Header gas limit

Library `EthBlock`. Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§5 and 7.
-/

namespace STFSpec.Block

open STFSpec.Vm.Core (GasCosts)

/-- Check the strict parent-relative bounds and the inclusive configured minimum.
EELS `src/ethereum/forks/amsterdam/fork.py:1118–1155` at `59c1473d`. -/
def checkGasLimit (costs : GasCosts) (gasLimit parentGasLimit : Nat)
    (positive : 0 < costs.limitAdjustmentFactor) : Bool :=
  let _ := positive
  let delta := parentGasLimit / costs.limitAdjustmentFactor
  if gasLimit ≥ parentGasLimit + delta then false
  else if gasLimit ≤ parentGasLimit - delta then false
  else if gasLimit < costs.limitMinimum then false
  else true

private theorem checkGasLimit_eq_decide (costs : GasCosts) (gasLimit parentGasLimit : Nat)
    (positive : 0 < costs.limitAdjustmentFactor) :
    checkGasLimit costs gasLimit parentGasLimit positive =
      decide (parentGasLimit - parentGasLimit / costs.limitAdjustmentFactor < gasLimit ∧
        gasLimit < parentGasLimit + parentGasLimit / costs.limitAdjustmentFactor ∧
        costs.limitMinimum ≤ gasLimit) := by
  by_cases upper : gasLimit < parentGasLimit + parentGasLimit / costs.limitAdjustmentFactor
  · by_cases lower : parentGasLimit - parentGasLimit / costs.limitAdjustmentFactor < gasLimit
    · by_cases minimum : costs.limitMinimum ≤ gasLimit
      · simp [checkGasLimit, upper, lower, minimum,
          Nat.not_le.mpr upper, Nat.not_le.mpr lower, Nat.not_lt.mpr minimum]
      · simp [checkGasLimit, upper, lower, minimum,
          Nat.not_le.mpr upper, Nat.not_le.mpr lower, Nat.not_le.mp minimum]
    · simp [checkGasLimit, lower, Nat.not_le.mpr upper, Nat.not_lt.mp lower]
  · simp [checkGasLimit, upper, Nat.not_lt.mp upper]

private theorem checkGasLimit_congr (first second : GasCosts) (gasLimit parentGasLimit : Nat)
    (positive : 0 < first.limitAdjustmentFactor) (otherPositive : 0 < second.limitAdjustmentFactor)
    (sameFactor : first.limitAdjustmentFactor = second.limitAdjustmentFactor)
    (sameMinimum : first.limitMinimum = second.limitMinimum) :
    checkGasLimit first gasLimit parentGasLimit positive =
      checkGasLimit second gasLimit parentGasLimit otherPositive := by
  simp only [checkGasLimit, sameFactor, sameMinimum]

end STFSpec.Block
