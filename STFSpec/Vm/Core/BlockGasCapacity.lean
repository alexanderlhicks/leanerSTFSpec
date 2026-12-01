/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Core.BlockGas
import STFSpec.Vm.Core.Environments
import STFSpec.Vm.Core.GasCosts

/-!
# Block gas capacity

Library `EthVmCore`. The caller certifies the three remaining-budget subtractions.
Spec guidance in `STFSpec/informal/modules/EthVmCore.md` §§2.5/5/7 (Q110).
-/

namespace STFSpec.Vm.Core
open STFSpec.Base

/-- The three ordinary capacity rejections in source order.
EELS `src/ethereum/forks/amsterdam/vm/gas.py:1081–1088`. -/
inductive CapacityError where
  | executionLimit
  | stateLimit
  | blobLimit

/-- Check the capped execution request, full state request and full blob request
against their remaining budgets. EELS `src/ethereum/forks/amsterdam/vm/gas.py:1038–1088`. -/
def checkBlockGasCapacity (costs : GasCosts) (blobMaximum : U64)
    (env : BlockEnvironment) (c : BlockGasCounters) (txGas : Nat) (txBlobGas : U64)
    (executionFits : c.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : c.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : c.blobGasUsed.toNat ≤ blobMaximum.toNat) : Except CapacityError Unit :=
  let _ := executionFits
  let _ := stateFits
  let _ := blobFits
  let executionAvailable := env.blockGasLimit - c.blockGasUsed
  let stateAvailable := env.blockGasLimit - c.blockStateGasUsed
  let blobAvailable := blobMaximum.toNat - c.blobGasUsed.toNat
  if executionAvailable < min costs.txMaxGasLimit txGas then .error .executionLimit
  else if stateAvailable < txGas then .error .stateLimit
  else if blobAvailable < txBlobGas.toNat then .error .blobLimit
  else .ok ()

/-- The complete ordered result on the three certified subtraction domains (Q110). -/
theorem checkBlockGasCapacity_eq (costs : GasCosts) (blobMaximum : U64)
    (env : BlockEnvironment) (c : BlockGasCounters) (txGas : Nat) (txBlobGas : U64)
    (executionFits : c.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : c.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : c.blobGasUsed.toNat ≤ blobMaximum.toNat) :
  checkBlockGasCapacity costs blobMaximum env c txGas txBlobGas
      executionFits stateFits blobFits =
    let executionAvailable := env.blockGasLimit - c.blockGasUsed
    let stateAvailable := env.blockGasLimit - c.blockStateGasUsed
    let blobAvailable := blobMaximum.toNat - c.blobGasUsed.toNat
    if executionAvailable < min costs.txMaxGasLimit txGas then .error .executionLimit
    else if stateAvailable < txGas then .error .stateLimit
    else if blobAvailable < txBlobGas.toNat then .error .blobLimit
    else .ok () := rfl

end STFSpec.Vm.Core
