/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockError
import STFSpec.Block.BlockParams
import STFSpec.Block.GasLimit

/-!
# Base-fee calculation

Library `EthBlock`. Calculate the selected fee on the reached division domain.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.6, 5 and 7 (Q114).
-/

namespace STFSpec.Block

open STFSpec.Vm.Core (GasCosts)

private def feeChange (parentFee difference target denominator : Nat) : Nat :=
  parentFee * difference / target / denominator

/-- Calculate the header base fee after checking the child gas limit.
EELS `src/ethereum/forks/amsterdam/fork.py:361–421`. -/
def calculateBaseFeePerGas
    (costs : GasCosts) (params : BlockParams) (gasLimit parentLimit parentUsage parentFee : Nat)
    (elasticityPositive : 0 < params.elasticityMultiplier)
    (factorPositive : 0 < costs.limitAdjustmentFactor)
    (aboveTargetPositive :
      checkGasLimit costs gasLimit parentLimit factorPositive = true →
        parentLimit / params.elasticityMultiplier < parentUsage →
        0 < parentLimit / params.elasticityMultiplier)
    (unequalDenominatorPositive :
      checkGasLimit costs gasLimit parentLimit factorPositive = true →
        parentUsage ≠ parentLimit / params.elasticityMultiplier →
        0 < params.baseFeeMaxChangeDenominator) : Except BlockError Nat :=
  let _ := elasticityPositive
  let _ := aboveTargetPositive
  let _ := unequalDenominatorPositive
  let target := parentLimit / params.elasticityMultiplier
  if !checkGasLimit costs gasLimit parentLimit factorPositive then .error (.header .gasLimit)
  else if parentUsage = target then .ok parentFee
  else if target < parentUsage then
    let change := feeChange parentFee (parentUsage - target) target params.baseFeeMaxChangeDenominator
    .ok (parentFee + max change 1)
  else
    let change := feeChange parentFee (target - parentUsage) target params.baseFeeMaxChangeDenominator
    .ok (parentFee - change)

private theorem calculateBaseFeePerGas_eq
    (costs : GasCosts) (params : BlockParams) (gasLimit parentLimit parentUsage parentFee : Nat)
    (elasticityPositive : 0 < params.elasticityMultiplier)
    (factorPositive : 0 < costs.limitAdjustmentFactor)
    (aboveTargetPositive :
      checkGasLimit costs gasLimit parentLimit factorPositive = true →
        parentLimit / params.elasticityMultiplier < parentUsage →
        0 < parentLimit / params.elasticityMultiplier)
    (unequalDenominatorPositive :
      checkGasLimit costs gasLimit parentLimit factorPositive = true →
        parentUsage ≠ parentLimit / params.elasticityMultiplier →
        0 < params.baseFeeMaxChangeDenominator) :
    calculateBaseFeePerGas costs params gasLimit parentLimit parentUsage parentFee
      elasticityPositive factorPositive aboveTargetPositive unequalDenominatorPositive =
      let target := parentLimit / params.elasticityMultiplier
      if !checkGasLimit costs gasLimit parentLimit factorPositive then .error (.header .gasLimit)
      else if parentUsage = target then .ok parentFee
      else if target < parentUsage then
        let change := parentFee * (parentUsage - target) / target / params.baseFeeMaxChangeDenominator
        .ok (parentFee + max change 1)
      else
        let change := parentFee * (target - parentUsage) / target / params.baseFeeMaxChangeDenominator
        .ok (parentFee - change) := rfl

private theorem decreaseFits (parentFee target parentUsage denominator : Nat)
    (below : parentUsage < target) :
    feeChange parentFee (target - parentUsage) target denominator ≤ parentFee / denominator ∧
      parentFee / denominator ≤ parentFee := by
  have multiplied := Nat.mul_le_mul_left parentFee (Nat.sub_le target parentUsage)
  have quotient : parentFee * (target - parentUsage) / target ≤ parentFee * target / target :=
    Nat.div_le_div_right multiplied
  rw [Nat.mul_div_cancel _ (Nat.zero_lt_of_lt below)] at quotient
  exact ⟨Nat.div_le_div_right quotient, Nat.div_le_self _ _⟩

private theorem agreesOnSelectedFields (first second : GasCosts) (p q : BlockParams)
    (gasLimit parentLimit parentUsage parentFee : Nat)
    (positiveP : 0 < p.elasticityMultiplier) (positiveQ : 0 < q.elasticityMultiplier)
    (positiveFirst : 0 < first.limitAdjustmentFactor)
    (positiveSecond : 0 < second.limitAdjustmentFactor)
    (targetP : checkGasLimit first gasLimit parentLimit positiveFirst = true →
      parentLimit / p.elasticityMultiplier < parentUsage → 0 < parentLimit / p.elasticityMultiplier)
    (targetQ : checkGasLimit second gasLimit parentLimit positiveSecond = true →
      parentLimit / q.elasticityMultiplier < parentUsage → 0 < parentLimit / q.elasticityMultiplier)
    (denomP : checkGasLimit first gasLimit parentLimit positiveFirst = true →
      parentUsage ≠ parentLimit / p.elasticityMultiplier → 0 < p.baseFeeMaxChangeDenominator)
    (denomQ : checkGasLimit second gasLimit parentLimit positiveSecond = true →
      parentUsage ≠ parentLimit / q.elasticityMultiplier → 0 < q.baseFeeMaxChangeDenominator)
    (factor : first.limitAdjustmentFactor = second.limitAdjustmentFactor)
    (minimum : first.limitMinimum = second.limitMinimum)
    (elasticity : p.elasticityMultiplier = q.elasticityMultiplier)
    (denominator : p.baseFeeMaxChangeDenominator = q.baseFeeMaxChangeDenominator) :
    calculateBaseFeePerGas first p gasLimit parentLimit parentUsage parentFee
      positiveP positiveFirst targetP denomP =
    calculateBaseFeePerGas second q gasLimit parentLimit parentUsage parentFee
      positiveQ positiveSecond targetQ denomQ := by
  simp only [calculateBaseFeePerGas_eq, checkGasLimit, factor, minimum, elasticity, denominator]

end STFSpec.Block
