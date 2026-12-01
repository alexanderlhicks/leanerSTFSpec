/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Core
import STFSpec.Fork.Amsterdam

/-!
# Block gas-capacity controls

Library `EthConformance`. Check all ordered results through the Core facade.
Spec guidance in `STFSpec/informal/modules/EthVmCore.md` §4 (Q110).
-/

namespace STFSpec.Conformance.Vm.Core.BlockGasCapacityControls
open STFSpec.Base STFSpec.Vm.Core

private def env (limit : Nat) : BlockEnvironment :=
  ⟨U64.ofNat 11, limit, #[], Address.ofNat 13, 2 ^ 280 + 17, 19, U256.ofNat 23,
    FixedBytes.ofNat 29, U64.ofNat 31, Hash32.ofBytes32 (FixedBytes.ofNat 37), U64.ofNat 41⟩

private def costsFor (cap : Nat) : GasCosts :=
  { STFSpec.Fork.Amsterdam.gasCosts with txMaxGasLimit := cap }

private def observe : Except CapacityError Unit → Nat
  | .ok () => 0
  | .error .executionLimit => 1
  | .error .stateLimit => 2
  | .error .blobLimit => 3

private def check (costs : GasCosts) (blobMaximum : U64) (limit execution state : Nat)
    (blobUsed : U64) (txGas : Nat) (txBlobGas : U64) : Option Nat :=
  let counters : BlockGasCounters := ⟨execution, state, blobUsed⟩
  if hExecution : execution ≤ limit then
    if hState : state ≤ limit then
      if hBlob : blobUsed.toNat ≤ blobMaximum.toNat then
        some (observe (checkBlockGasCapacity costs blobMaximum (env limit) counters txGas txBlobGas
          hExecution hState hBlob))
      else none
    else none
  else none

private theorem onlyCap (costs other : GasCosts) (blobMaximum : U64)
    (environment : BlockEnvironment) (c : BlockGasCounters) (txGas : Nat) (txBlobGas : U64)
    (executionFits : c.blockGasUsed ≤ environment.blockGasLimit)
    (stateFits : c.blockStateGasUsed ≤ environment.blockGasLimit)
    (blobFits : c.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (same : costs.txMaxGasLimit = other.txMaxGasLimit) :
    checkBlockGasCapacity costs blobMaximum environment c txGas txBlobGas
        executionFits stateFits blobFits =
      checkBlockGasCapacity other blobMaximum environment c txGas txBlobGas
        executionFits stateFits blobFits := by
  simp only [checkBlockGasCapacity_eq, same]

#guard check (costsFor 0) U64.zero 0 0 0 U64.zero 0 U64.zero == some 0
#guard check (costsFor 2) (U64.ofNat 3) 10 8 7 (U64.ofNat 1) 3 (U64.ofNat 2) == some 0
#guard check (costsFor 2) (U64.ofNat 3) 10 9 7 (U64.ofNat 1) 3 (U64.ofNat 2) == some 1
#guard check (costsFor 2) (U64.ofNat 3) 10 8 8 (U64.ofNat 1) 3 (U64.ofNat 2) == some 2
#guard check (costsFor 2) (U64.ofNat 3) 10 8 7 (U64.ofNat 1) 3 (U64.ofNat 3) == some 3
#guard check (costsFor 2) (U64.ofNat 3) 10 9 8 (U64.ofNat 1) 3 (U64.ofNat 3) == some 1
#guard check (costsFor 2) (U64.ofNat 3) 10 8 8 (U64.ofNat 1) 3 (U64.ofNat 3) == some 2
#guard check (costsFor 0) U64.max 10 10 8 U64.max 2 U64.zero == some 0
#guard check (costsFor 0) U64.max 10 10 8 U64.max 2 (U64.ofNat 1) == some 3
#guard check (costsFor (2 ^ 280 + 7)) U64.max (2 ^ 290 + 11) (2 ^ 290 - 2 ^ 280 + 4)
  (2 ^ 290 - 2 ^ 280 + 4) U64.zero (2 ^ 280 + 7) U64.max == some 0

private def changedPolicy : GasCosts := { costsFor 2 with
  zero := 127
  perBlob := U64.max
  blobScheduleMax := U64.max
  blobTargetGasPerBlock := U64.zero
  txMaxTotalGasLimit := 0 }

#guard check changedPolicy (U64.ofNat 3) 10 8 7 (U64.ofNat 1) 3 (U64.ofNat 2) == some 0
#guard check changedPolicy (U64.ofNat 3) 10 8 7 (U64.ofNat 1) 3 (U64.ofNat 3) == some 3

end STFSpec.Conformance.Vm.Core.BlockGasCapacityControls
