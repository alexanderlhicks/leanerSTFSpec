/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Header
import STFSpec.Commit.NodeDB
import STFSpec.StateWitness.CodeDB
import STFSpec.Stateless.ExecutionWitness

/-!
# Stateless guest composition

Library `EthStateless`. The witness preparation stage builds the two databases
for the selected parent and carries the caller's hash constants.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` R5.
Reference: `src/ethereum/forks/amsterdam/stateless.py:282–286` at the pin.
-/

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block STFSpec.Commit STFSpec.Hash STFSpec.StateWitness

private structure PreparedWitness where
  nodes : NodeDB
  stateRoot : Root
  codes : CodeDB
  consts : HashConsts

private def prepareWitness {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (witness : ExecutionWitness) (parent : ParentHeader) : m PreparedWitness := do
  let nodes ← NodeDB.build witness.state
  let stateRoot := parent.stateRoot
  let codes ← CodeDB.build witness.codes
  pure ⟨nodes, stateRoot, codes, consts⟩

private theorem prepareWitness_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (witness : ExecutionWitness) (parent : ParentHeader) :
    prepareWitness (m := m) consts witness parent = (do
      let nodes ← NodeDB.build witness.state
      let stateRoot := parent.stateRoot
      let codes ← CodeDB.build witness.codes
      pure ⟨nodes, stateRoot, codes, consts⟩) := rfl

end STFSpec.Stateless
