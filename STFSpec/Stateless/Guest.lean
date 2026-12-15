/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.ChainContext
import STFSpec.Block.Header
import STFSpec.Commit.NodeDB
import STFSpec.StateWitness.CodeDB
import STFSpec.Stateless.ExecutionWitness
import STFSpec.Stateless.GuestOutcome

/-!
# Stateless guest composition

Library `EthStateless`. The witness preparation stage builds the two databases
for the selected parent and carries the caller's hash constants. The private
post-validation stage selects the last header and acquires that record.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` R5.
Reference: `src/ethereum/forks/amsterdam/stateless.py:282–286` at the pin.
-/

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block STFSpec.Commit STFSpec.Hash STFSpec.StateWitness

/-- The prepared witness for the selected parent: the node database, the parent state root,
the code database and the caller's hash constants. -/
private structure PreparedWitness where
  nodes : NodeDB
  stateRoot : Root
  codes : CodeDB
  consts : HashConsts

/-- Build the node database from the trie-node preimages in `witness.state`, project the parent
state root, then build the code database from `witness.codes`. This is the order in which EELS
evaluates the `WitnessState` arguments. Keep the caller's hash constants. Decode no trie.
EELS `src/ethereum/forks/amsterdam/stateless.py:282–286` and
`src/ethereum/forks/amsterdam/witness_state.py:28–35` at the pin. -/
private def prepareWitness {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (witness : ExecutionWitness) (parent : ParentHeader) :
    m PreparedWitness := do
  let nodes ← NodeDB.build witness.state
  let stateRoot := parent.stateRoot
  let codes ← CodeDB.build witness.codes
  pure ⟨nodes, stateRoot, codes, consts⟩

/-- `prepareWitness` is the ordered action that builds the node database, projects the parent
state root, builds the code database and returns them with the caller's hash constants. The
equation holds by `rfl`. -/
private theorem prepareWitness_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (witness : ExecutionWitness) (parent : ParentHeader) :
    prepareWitness (m := m) consts witness parent = (do
      let nodes ← NodeDB.build witness.state
      let stateRoot := parent.stateRoot
      let codes ← CodeDB.build witness.codes
      pure ⟨nodes, stateRoot, codes, consts⟩) := rfl

private def prepareAfterHeaders {m : Type → Type} [Monad m] [KeccakQuery m]
    (checked : Except HeaderError (Array ParentHeader × Array Hash32))
    (chainId : U64) (witness : ExecutionWitness) :
    m (Except StatelessError (ChainContext × PreparedWitness)) :=
  match checked with
  | .error problem => pure (.error (.headers problem))
  | .ok (headers, hashes) =>
    match headers.back? with
    | none => pure (.error .missingParentHeader)
    | some parent => do
      let context : ChainContext := ⟨chainId, hashes, parent⟩
      let consts ← HashConsts.query
      let prepared ← prepareWitness consts witness parent
      pure (.ok (context, prepared))

private theorem prepareAfterHeaders_error {m : Type → Type} [Monad m] [KeccakQuery m]
    (problem : HeaderError) (chainId : U64) (witness : ExecutionWitness) :
    prepareAfterHeaders (m := m) (.error problem) chainId witness =
      pure (.error (.headers problem)) := rfl

private theorem prepareAfterHeaders_noParent {m : Type → Type} [Monad m] [KeccakQuery m]
    (headers : Array ParentHeader) (hashes : Array Hash32) (empty : headers.back? = none)
    (chainId : U64) (witness : ExecutionWitness) :
    prepareAfterHeaders (m := m) (.ok (headers, hashes)) chainId witness =
      pure (.error .missingParentHeader) := by
  simp only [prepareAfterHeaders, empty]

private theorem prepareAfterHeaders_parent {m : Type → Type} [Monad m] [KeccakQuery m]
    (headers : Array ParentHeader) (hashes : Array Hash32) (parent : ParentHeader)
    (selected : headers.back? = some parent) (chainId : U64) (witness : ExecutionWitness) :
    prepareAfterHeaders (m := m) (.ok (headers, hashes)) chainId witness = (do
      let consts ← HashConsts.query
      let prepared ← prepareWitness consts witness parent
      pure (.ok (⟨chainId, hashes, parent⟩, prepared))) := by
  simp only [prepareAfterHeaders, selected]

end STFSpec.Stateless
