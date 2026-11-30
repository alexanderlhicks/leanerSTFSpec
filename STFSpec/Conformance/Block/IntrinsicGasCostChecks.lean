/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Intrinsic gas cost clients

Library `EthConformance`. Construction, projections and reconstruction through
the public Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–7.
-/

open STFSpec.Block

private def constructorType : Nat → Nat → IntrinsicGasCost := IntrinsicGasCost.mk

private def executionType : IntrinsicGasCost → Nat := IntrinsicGasCost.execution

private def calldataFloorType : IntrinsicGasCost → Nat := IntrinsicGasCost.calldataFloor

private def observe (cost : IntrinsicGasCost) : Nat × Nat :=
  (cost.execution, cost.calldataFloor)

private theorem observe_mk (execution calldataFloor : Nat) :
    observe (IntrinsicGasCost.mk execution calldataFloor) = (execution, calldataFloor) := rfl

private theorem reconstruct (cost : IntrinsicGasCost) :
    IntrinsicGasCost.mk cost.execution cost.calldataFloor = cost := rfl

#guard observe (IntrinsicGasCost.mk 17 43) == (17, 43)
#guard observe (IntrinsicGasCost.mk 0 0) == (0, 0)
#guard observe (IntrinsicGasCost.mk 0 (2 ^ 300 + 7)) == (0, 2 ^ 300 + 7)
#guard observe (IntrinsicGasCost.mk (2 ^ 400 + 11) 0) == (2 ^ 400 + 11, 0)
