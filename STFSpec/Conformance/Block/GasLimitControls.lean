/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Fork.Amsterdam

/-!
# Header gas-limit controls

Library `EthConformance`. Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4.
-/

namespace STFSpec.Conformance

open STFSpec.Block STFSpec.Fork
open STFSpec.Vm.Core (GasCosts)

private def smallSchedule : GasCosts :=
  { Amsterdam.gasCosts with limitAdjustmentFactor := 3, limitMinimum := 0 }

private def factorOne : GasCosts :=
  { Amsterdam.gasCosts with limitAdjustmentFactor := 1, limitMinimum := 0 }

private def largeSchedule : GasCosts :=
  { Amsterdam.gasCosts with limitAdjustmentFactor := 7, limitMinimum := 0 }

private def largeParent : Nat := 2 ^ 170 + 17

private def largeDelta : Nat := 213796810946692084034367609814496258875382132001063

#guard checkGasLimit Amsterdam.gasCosts 32800 32768 (by decide) == false
#guard checkGasLimit Amsterdam.gasCosts 32799 32768 (by decide) == true
#guard checkGasLimit Amsterdam.gasCosts 32736 32768 (by decide) == false
#guard checkGasLimit Amsterdam.gasCosts 32737 32768 (by decide) == true
#guard checkGasLimit Amsterdam.gasCosts 5000 5000 (by decide) == true
#guard checkGasLimit Amsterdam.gasCosts 4999 5000 (by decide) == false
#guard checkGasLimit { Amsterdam.gasCosts with limitMinimum := 5001 } 5000 5000
  (by decide) == false

#guard checkGasLimit smallSchedule 0 0 (by decide) == false
#guard checkGasLimit smallSchedule 2 2 (by decide) == false
#guard checkGasLimit smallSchedule 3 3 (by decide) == true
#guard checkGasLimit smallSchedule 6 5 (by decide) == false
#guard checkGasLimit factorOne 46 23 (by decide) == false
#guard checkGasLimit factorOne 0 23 (by decide) == false
#guard checkGasLimit factorOne 1 23 (by decide) == true

#guard checkGasLimit largeSchedule largeParent largeParent (by decide) == true
#guard checkGasLimit largeSchedule (largeParent + largeDelta) largeParent (by decide) == false
#guard checkGasLimit largeSchedule (largeParent + largeDelta - 1) largeParent (by decide) == true
#guard checkGasLimit largeSchedule (largeParent - largeDelta) largeParent (by decide) == false
#guard checkGasLimit largeSchedule (largeParent - largeDelta + 1) largeParent (by decide) == true

end STFSpec.Conformance
