/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Fork.Amsterdam

/-!
# Base-fee calculation controls

Library `EthConformance`. Compare complete results through the Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4 (Q114).
-/

namespace STFSpec.Conformance.Block.BaseFeeControls

open STFSpec.Block STFSpec.Vm.Core

private def observe : Except BlockError Nat → String × Nat
  | .ok fee => ("ok", fee)
  | .error (.header .gasLimit) => ("InvalidBlock", 0)
  | .error _ => ("unexpected error", 0)

private def costs := STFSpec.Fork.Amsterdam.gasCosts
private def params := STFSpec.Fork.Amsterdam.blockParams
private def zeroDenominator : BlockParams := { params with baseFeeMaxChangeDenominator := 0 }
private def narrowCosts : GasCosts := { costs with limitAdjustmentFactor := 1, limitMinimum := 0 }
private def repriced : BlockParams :=
  { params with elasticityMultiplier := 3, baseFeeMaxChangeDenominator := 4 }

#guard observe (calculateBaseFeePerGas costs params 10000 10000 5000 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1000)
#guard observe (calculateBaseFeePerGas costs params 10000 10001 5000 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1000)
#guard observe (calculateBaseFeePerGas costs params 10000 10000 5001 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1001)
#guard observe (calculateBaseFeePerGas costs params 10000 10000 10000 0
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1)
#guard observe (calculateBaseFeePerGas costs params 10000 10000 10000 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1125)
#guard observe (calculateBaseFeePerGas costs params 10000 10000 4999 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1000)
#guard observe (calculateBaseFeePerGas costs params 10000 10000 0 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 875)
#guard observe (calculateBaseFeePerGas costs params 10000 10000 0 (2^260)
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 7 * 2^257)
#guard observe (calculateBaseFeePerGas costs zeroDenominator 10009 10000 10000 1000
  (by decide) (by decide) (by decide) (by decide)) == ("InvalidBlock", 0)
#guard observe (calculateBaseFeePerGas costs params 9991 10000 1000 1000
  (by decide) (by decide) (by decide) (by decide)) == ("InvalidBlock", 0)
#guard observe (calculateBaseFeePerGas costs params 4999 5000 2500 1000
  (by decide) (by decide) (by decide) (by decide)) == ("InvalidBlock", 0)
#guard observe (calculateBaseFeePerGas costs params 5000 5000 2500 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1000)
#guard observe (calculateBaseFeePerGas costs zeroDenominator 10000 10000 5000 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1000)
#guard observe (calculateBaseFeePerGas costs zeroDenominator 1 1 1 1000
  (by decide) (by decide) (by decide) (by decide)) == ("InvalidBlock", 0)
#guard observe (calculateBaseFeePerGas narrowCosts zeroDenominator 1 1 0 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1000)
#guard observe (calculateBaseFeePerGas costs repriced 10000 10000 6666 1000
  (by decide) (by decide) (by decide) (by decide)) == ("ok", 1250)

end STFSpec.Conformance.Block.BaseFeeControls
