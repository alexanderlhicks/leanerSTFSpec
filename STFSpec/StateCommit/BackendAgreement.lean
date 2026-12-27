/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.ModelsLookups
import STFSpec.State.Structural
import STFSpec.StateCommit.CodeAgreement
import STFSpec.StateCommit.MathStateRoot

/-!
# State backend agreement

Library `EthStateCommit`. State the concrete Id provider contract used by both
state backends. Spec guidance: `STFSpec/informal/modules/EthStateCommit.md`
§§5 and 7 (SC8, SC9 and Q57).
-/

namespace STFSpec.StateCommit

open STFSpec.Base STFSpec.Hash STFSpec.State

/-- The hash constants of the concrete `Id` interpretation. -/
private abbrev constsId : HashConsts := Id.run (HashConsts.query (m := Id))

/-- A successful provider root on a well-formed diff equals the concrete
mathematical post-state root. EELS `src/ethereum/state_mpt.py:82–120`. -/
def ModelsRoot (ps : PreState Id) (σ : MathState) : Prop :=
  ∀ d r, BlockDiff.WF σ d → ps.stateRoot d = .ok r →
    r = Id.run (mathStateRoot (m := Id) constsId (σ.apply d))

/-- The state invariant and concrete provider agreement for lookups, code and roots. -/
def Models (ps : PreState Id) (σ : MathState) : Prop :=
  MathState.WF σ ∧ CodeAuthentic σ ∧
    ModelsLookups constsId ps σ ∧ ModelsCode ps ∧ ModelsRoot ps σ

end STFSpec.StateCommit
