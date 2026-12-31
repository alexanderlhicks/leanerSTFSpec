/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Core.GasMeter

/-!
# Selectable per-frame budget vocabulary

Library `EthVmRunner`. Pure mathematical policies over the existing complete `GasMeter`.
B11 selects `phiBudget` for the configured Amsterdam caller. The checked runner
takes its policy from the caller. The measure uses the existing EELS gas fields.
Fuel adequacy (REVIEW G6) remains unproved.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§3/5/7.
-/

namespace STFSpec.Vm.Runner

open STFSpec.Vm.Core

/-- A pure policy on every finite raw meter, with no well-formedness premise. -/
abbrev BudgetPolicy := GasMeter → Nat

/-- The configured Amsterdam policy from B11. Reserve one unit beyond the entry potential.
Fuel adequacy (REVIEW G6) remains unproved. -/
def phiBudget : BudgetPolicy := fun m ↦ m.phi + 1

/-- A selectable constant policy, including zero, independent of the complete meter. -/
def constBudget (n : Nat) : BudgetPolicy := fun _ ↦ n

end STFSpec.Vm.Runner
