/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Precompiles.BlsAdd
import STFSpecMathlib.Curve.Internal.MsmPaid
import STFSpecMathlib.Precompiles.BlsMsm.Internal.G1Subgroup

/-!
# BLS12-381 MSM standalone agreement

The complete executable results agree with the source-shaped reference folds.
The equation retains payment, first paid rejection and each returned byte.

Library `EthPrecompilesMathlib`.
Spec guidance: `STFSpec/informal/modules/EthPrecompilesMathlib.md`.
-/

namespace STFSpecMathlib.Internal.MsmEntries

open STFSpec.Base STFSpec.Hash STFSpec.Precompiles STFSpec.Vm.Core
open STFSpec.Precompiles.Msm.Internal

private theorem g1Agreement : G1NormalizedAgreement := by
  intro bits positive words result reached
  exact MsmConcretePaid.g1PaidNormalized bits positive words result reached

private theorem g2Agreement : G2NormalizedAgreement := by
  intro bits positive words result reached
  exact MsmConcretePaid.g2PaidNormalized bits positive words result reached

/-- Complete G1 standalone wire equality, with no arithmetic premise on callers. -/
theorem bls12G1Msm_eq_reference {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : VmConfig) (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) :
    bls12G1Msm (m := m) cfg discountReady divisorReady =
      fun input entry => pure (g1ReferenceResult cfg discountReady divisorReady input entry) :=
  g1Standalone_eq_reference STFSpecMathlib.Internal.BlsG1Subgroup.agrees
    g1Agreement cfg discountReady divisorReady

/-- Complete G2 standalone wire equality, with no arithmetic premise on callers. -/
theorem bls12G2Msm_eq_reference {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : VmConfig) (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) :
    bls12G2Msm (m := m) cfg discountReady divisorReady =
      fun input entry => pure (g2ReferenceResult cfg discountReady divisorReady input entry) :=
  g2Standalone_eq_reference g2Agreement cfg discountReady divisorReady

end STFSpecMathlib.Internal.MsmEntries
