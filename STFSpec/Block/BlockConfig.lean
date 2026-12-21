/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockParams
import STFSpec.Block.SystemAddrs
import STFSpec.Block.TxParams
import STFSpec.Vm.Runner.Environment

/-!
# Block configuration

Library `EthBlock`. Retain the supplied configuration and construct the
runner environment with the same table and configured system address.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–7.
-/

namespace STFSpec.Block

open STFSpec.Vm.Core STFSpec.Vm.Runner

/-- Caller-supplied wire tags for the five execution request groups. -/
structure RequestTags where
  /-- Tag of the deposit request group. -/
  deposit : UInt8
  /-- Tag of the withdrawal request group. -/
  withdrawal : UInt8
  /-- Tag of the consolidation request group. -/
  consolidation : UInt8
  /-- Tag of the builder deposit request group. -/
  builderDeposit : UInt8
  /-- Tag of the builder exit request group. -/
  builderExit : UInt8

/-- Caller-supplied block policy, costs and certified precompile table. -/
structure BlockConfig (m : Type → Type) [Monad m] where
  /-- Complete execution gas schedule. -/
  gas : GasCosts
  /-- Complete state gas schedule. -/
  stateGas : StateGasCosts
  /-- Raw block parameters. -/
  block : BlockParams
  /-- Raw transaction parameters. -/
  tx : TxParams
  /-- Supplied system addresses and budgets. -/
  system : SystemAddrs
  /-- First topic of a deposit event under the supplied configuration. -/
  depositEventSignatureHash : Base.Hash32
  /-- Original table with its lookup-domain and meter certificates. -/
  precompiles : PrecompileTable m
  /-- Complete VM limits. -/
  limits : VmLimits
  /-- Supplied tag for each execution request group. -/
  requestTags : RequestTags

/-- Construct the F8/Q83 runner environment from the supplied fields. -/
def BlockConfig.runnerEnv {m : Type → Type} [Monad m] (cfg : BlockConfig m) : RunnerEnv m where
  precompiles := cfg.precompiles
  vm := ⟨cfg.gas, cfg.stateGas, cfg.limits⟩
  systemAddress := cfg.system.systemAddress

end STFSpec.Block
