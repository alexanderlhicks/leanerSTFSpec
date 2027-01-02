/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Runner.Budget
import STFSpec.Vm.Runner.Checked
import STFSpec.Vm.Runner.RunChecked
import STFSpec.Vm.Runner.Environment
import STFSpec.Vm.Runner.ExecKind
import STFSpec.Vm.Runner.Output
import STFSpec.Vm.Runner.TopOutput
import STFSpec.Vm.Runner.RunPrecompile
import STFSpec.Vm.Runner.RunCertifiedPrecompile
import STFSpec.Vm.Runner.Settlement
import STFSpec.Vm.Runner.MessageEntry
import STFSpec.Vm.Runner.MessageDispatch
import STFSpec.Vm.Runner.ChargeValueTransfer
import STFSpec.Vm.Runner.RecoverAuthority
import STFSpec.Vm.Runner.ValidateAuthorization
import STFSpec.Vm.Runner.SetDelegation
import STFSpec.Vm.Runner.CreateEvm
import STFSpec.Vm.Runner.TopPreparation

/-!
# STFSpec.Vm.Runner

The recursive call executor: the frame loop, child execution, named resume operations, and termination.

Library `EthVmRunner`. Its allowed dependencies are listed in `scripts/boundaries.toml`
(see `STFSpec/informal/ARCHITECTURE.md` §3). The facade exports budget and entry-kind
vocabulary, raw `RunnerEnv`, output records, child outcome conversion, checked control
carriers, the F14 VM adapter, internal precompile, non-top settlement and
message-entry helpers, the top-level value-transfer charge, authorization
recovery, validation, delegation and top-level frame preparation. It also
exports the internal checked top-level preparation and post-dispatch output projection.
The raw frame entry runs the complete recursive scheduler with supplied fuel.
The checked top-level entry uses the complete scheduler with a supplied budget policy.
The configured block caller and fuel guarantees remain open.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md`.
-/
