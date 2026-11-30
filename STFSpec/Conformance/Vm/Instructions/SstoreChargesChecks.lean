/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Instructions
import STFSpec.Fork.Amsterdam

/-!
# SSTORE charge checks

Library `EthConformance`. Whole Q102 charge observations through the Instructions
facade, with the pinned Amsterdam configuration and independently varied fields.
Spec guidance: `STFSpec/informal/modules/EthVmInstructions.md` §4.
-/

namespace STFSpec.Conformance.Vm.Instructions.SstoreChargesChecks

open STFSpec.Base STFSpec.Vm.Core STFSpec.Vm.Instructions

private def amsterdam := STFSpec.Fork.Amsterdam.vmConfig

private def seeded : VmConfig :=
  { amsterdam with costs.zero := 7 }

private def zeroStorage : VmConfig :=
  { seeded with stateCosts.costPerStateByte := 0 }

private def highSeed : VmConfig :=
  { seeded with costs.zero := 3321 }

private def signedRefund : VmConfig :=
  { seeded with costs.refundStorageClear := -137 }

private def check (cfg : VmConfig) (original current new : Nat) (cold : Bool)
    (execution state : Nat) (refund : Int) (credit : Option Nat) : Bool :=
  let found := sstoreCharges cfg (U256.ofNat original) (U256.ofNat current) (U256.ofNat new) cold
  (found.execution, found.state, found.refundDelta, found.stateCredit) ==
    (execution, state, refund, credit)

#guard check amsterdam 0 0 17 true 12100 97920 0 none
#guard check amsterdam 17 17 0 false 10100 0 11616 none
#guard check amsterdam 17 0 29 false 100 0 (-11616) none
#guard check amsterdam 17 0 17 true 2100 0 (-1616) none
#guard check amsterdam 0 17 0 false 100 0 10000 (some 97920)
#guard check zeroStorage 0 17 0 true 2107 0 10000 (some 0)
#guard check signedRefund 17 17 0 true 12107 0 (-137) none
#guard check signedRefund 17 0 29 true 2107 0 137 none
#guard check seeded 17 0 0 true 2107 0 0 none
#guard check seeded 0 0 0 false 107 0 0 none
#guard check seeded 0 17 29 true 2107 0 0 none
#guard check highSeed 0 0 3 false 13421 97920 0 none
#guard check seeded (2 ^ 256 - 1) (2 ^ 256 - 1) (2 ^ 256 - 1) false 107 0 0 none

end STFSpec.Conformance.Vm.Instructions.SstoreChargesChecks
