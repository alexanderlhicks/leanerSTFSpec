/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.U256
import STFSpec.State.AccountEmptiness
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.GasMeter
import STFSpec.Vm.Core.StateLift

/-!
# Top-level value-transfer charge

Library `EthVmRunner`. Charge state gas for reviving the current recipient.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§2.2, 5 and 7.
-/

namespace STFSpec.Vm.Runner

open STFSpec.Base STFSpec.State STFSpec.Vm.Core

/-- Read current recipient liveness only for nonzero value. Charge state gas on a dead account.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:119–130`. -/
def chargeValueTransferToNonAliveAccount {m : Type → Type} [Monad m]
    (cfg : VmConfig) (meter : GasMeter) (recipient : Address) (value : U256) :
    VmM m (Except ExceptionalHalt GasMeter) := do
  if 0 < value.toNat then
    let alive ← liftState (isAccountAlive recipient)
    if alive then return .ok meter
    let price := cfg.stateCosts.bytesPerNewAccount * cfg.stateCosts.costPerStateByte
    return chargeStateGas meter price
  else
    return .ok meter

end STFSpec.Vm.Runner
