/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.ChainContext
import STFSpec.Block.Header
import STFSpec.Codec.SszRoot
import STFSpec.Commit.NodeDB
import STFSpec.StateWitness.CodeDB
import STFSpec.Stateless.ExecutionWitness
import STFSpec.Stateless.GuestOutcome
import STFSpec.Stateless.HeaderChain
import STFSpec.Stateless.InputDecode

/-!
# Stateless guest composition

Library `EthStateless`. The private byte entry admits the input, computes its
request root and validates the witness headers. For a selected parent it acquires
the hash constants and prepares the witness databases.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` R3–R5.
-/

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Hash STFSpec.StateWitness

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

/-- Continue after the R4 header check. A header error is returned without queries. An empty
header array rejects with `missingParentHeader` without queries. Otherwise the last header is
the parent. The stage builds the chain context, acquires the hash constants once (F20) and
then prepares the witness for that parent. The constant acquisition has no EELS step. EELS
`src/ethereum/forks/amsterdam/stateless.py:274–286` at the pin. -/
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

/-- A header error is returned as `.headers` without queries. -/
private theorem prepareAfterHeaders_error {m : Type → Type} [Monad m] [KeccakQuery m]
    (problem : HeaderError) (chainId : U64) (witness : ExecutionWitness) :
    prepareAfterHeaders (m := m) (.error problem) chainId witness =
      pure (.error (.headers problem)) := rfl

/-- If the header array has no last element, the stage rejects with `missingParentHeader`
without queries. -/
private theorem prepareAfterHeaders_noParent {m : Type → Type} [Monad m] [KeccakQuery m]
    (headers : Array ParentHeader) (hashes : Array Hash32) (empty : headers.back? = none)
    (chainId : U64) (witness : ExecutionWitness) :
    prepareAfterHeaders (m := m) (.ok (headers, hashes)) chainId witness =
      pure (.error .missingParentHeader) := by
  simp only [prepareAfterHeaders, empty]

/-- If the last header is `parent`, the stage acquires the hash constants once, then prepares
the witness for `parent` and returns the chain context of `chainId`, `hashes` and `parent`. -/
private theorem prepareAfterHeaders_parent {m : Type → Type} [Monad m] [KeccakQuery m]
    (headers : Array ParentHeader) (hashes : Array Hash32) (parent : ParentHeader)
    (selected : headers.back? = some parent) (chainId : U64) (witness : ExecutionWitness) :
    prepareAfterHeaders (m := m) (.ok (headers, hashes)) chainId witness = (do
      let consts ← HashConsts.query
      let prepared ← prepareWitness consts witness parent
      pure (.ok (⟨chainId, hashes, parent⟩, prepared))) := by
  simp only [prepareAfterHeaders, selected]

/-- Validate the witness headers, then prepare the context and databases for the
selected parent. EELS `src/ethereum/forks/amsterdam/stateless.py:273–286`
at the pin. -/
private def prepareWitnessContext {m : Type → Type} [Monad m] [KeccakQuery m]
    (chainId : U64) (witness : ExecutionWitness) :
    m (Except StatelessError (ChainContext × PreparedWitness)) := do
  let checked ← validateHeaders witness.headers
  prepareAfterHeaders checked chainId witness

/-- `prepareWitnessContext` binds header validation once and passes its result to
`prepareAfterHeaders`. -/
private theorem prepareWitnessContext_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (chainId : U64) (witness : ExecutionWitness) :
    prepareWitnessContext (m := m) chainId witness = (do
      let checked ← validateHeaders witness.headers
      prepareAfterHeaders checked chainId witness) := rfl

/-- If header validation is `pure (.error problem)`, `prepareWitnessContext` returns
`problem` as a header error. EELS `src/ethereum/forks/amsterdam/stateless.py:273`. -/
private theorem prepareWitnessContext_rejected {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (chainId : U64) (witness : ExecutionWitness) (problem : HeaderError)
    (validated : validateHeaders (m := m) witness.headers = pure (.error problem)) :
    prepareWitnessContext (m := m) chainId witness = pure (.error (.headers problem)) := by
  simp only [prepareWitnessContext, validated, pure_bind, prepareAfterHeaders_error]

/-- If header validation is `pure (.ok (#[], #[]))`, `prepareWitnessContext` returns
`missingParentHeader`. EELS `src/ethereum/forks/amsterdam/stateless.py:274`. -/
private theorem prepareWitnessContext_missingParent {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (chainId : U64) (witness : ExecutionWitness)
    (validated : validateHeaders (m := m) witness.headers = pure (.ok (#[], #[]))) :
    prepareWitnessContext (m := m) chainId witness = pure (.error .missingParentHeader) := by
  simp only [prepareWitnessContext, validated, pure_bind]
  exact prepareAfterHeaders_noParent #[] #[] rfl chainId witness

/-- If header validation is `pure (.ok (headers, hashes))` and the last of `headers` is
`parent`, `prepareWitnessContext` acquires the hash constants, builds the node database and
then the code database. It returns the chain context of `chainId`, `hashes` and `parent`
with the witness at `parent.stateRoot`. The constant acquisition has no EELS step. EELS
`src/ethereum/forks/amsterdam/stateless.py:274–286`. -/
private theorem prepareWitnessContext_selected {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (chainId : U64) (witness : ExecutionWitness)
    (headers : Array ParentHeader) (hashes : Array Hash32) (parent : ParentHeader)
    (validated : validateHeaders (m := m) witness.headers = pure (.ok (headers, hashes)))
    (selected : headers.back? = some parent) :
    prepareWitnessContext (m := m) chainId witness = (do
      let consts ← HashConsts.query
      let nodes ← NodeDB.build witness.state
      let codes ← CodeDB.build witness.codes
      pure (.ok (⟨chainId, hashes, parent⟩, ⟨nodes, parent.stateRoot, codes, consts⟩))) := by
  simp only [prepareWitnessContext, validated, pure_bind,
    prepareAfterHeaders_parent headers hashes parent selected, prepareWitness_eq, bind_assoc]


/-- The request and witness context carried from byte admission to payload validation. -/
private structure PreparedGuestInput where
  root : Hash32
  request : NewPayloadRequest
  context : ChainContext
  witness : PreparedWitness

/-- Admit the input and root its request before preparing the witness context. Retain the
reached root, input chain ID and exact error on witness rejection.
EELS `src/ethereum/forks/amsterdam/stateless_guest.py:26–38,53–64` and
`src/ethereum/forks/amsterdam/stateless.py:210–216,261–286,293–302` at the pin. -/
private def prepareGuestInput {m : Type → Type} [Monad m] [KeccakQuery m]
    (wire : ByteArray) : m (Except GuestOutcome PreparedGuestInput) :=
  match decodeAdmittedInput wire with
  | .error problem => pure (.error (.decodeFailed problem))
  | .ok ⟨input, rootable⟩ => do
    let schema := NewPayloadRequest.instSszSchema
    let root := Hash32.ofBytes32
      (Ssz.hashTreeRoot schema.type (schema.toValue input.newPayloadRequest) rootable)
    match ← prepareWitnessContext input.chainId input.witness with
    | .error problem => pure (.error (.invalid root input.chainId problem))
    | .ok (context, witness) => pure (.ok ⟨root, input.newPayloadRequest, context, witness⟩)

/-- The byte entry roots the admitted request and binds the maintained witness action once.
Its rejection and success branches carry the fields reached by that action. -/
private theorem prepareGuestInput_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (wire : ByteArray) : prepareGuestInput (m := m) wire =
      (match decodeAdmittedInput wire with
      | .error problem => pure (.error (.decodeFailed problem))
      | .ok ⟨input, rootable⟩ => do
        let schema := NewPayloadRequest.instSszSchema
        let root := Hash32.ofBytes32
          (Ssz.hashTreeRoot schema.type (schema.toValue input.newPayloadRequest) rootable)
        match ← prepareWitnessContext input.chainId input.witness with
        | .error problem => pure (.error (.invalid root input.chainId problem))
        | .ok (context, witness) =>
          pure (.ok ⟨root, input.newPayloadRequest, context, witness⟩)) := rfl

/-- A raw decode error reaches the same byte-entry error before the witness action. -/
private theorem prepareGuestInput_decodeFailed {m : Type → Type} [Monad m] [KeccakQuery m]
    (wire : ByteArray) (problem : DecodeError)
    (rejected : deserializeStatelessInput wire = .error problem) :
    prepareGuestInput (m := m) wire = pure (.error (.decodeFailed problem)) := by
  have projected := decodeAdmittedInput_project wire
  rw [rejected] at projected
  rw [prepareGuestInput_eq]
  cases admitted : decodeAdmittedInput wire with
  | error actual =>
    rw [admitted] at projected
    cases projected
    rfl
  | ok input =>
    rw [admitted] at projected
    contradiction

end STFSpec.Stateless
