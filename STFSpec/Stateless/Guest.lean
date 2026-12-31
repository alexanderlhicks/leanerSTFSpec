/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Block
import STFSpec.Block.ChainContext
import STFSpec.Block.Header
import STFSpec.Codec.SszRoot
import STFSpec.Commit.NodeDB
import STFSpec.State.PreState
import STFSpec.StateWitness.CodeDB
import STFSpec.Stateless.ExecutionWitness
import STFSpec.Stateless.GuestOutcome
import STFSpec.Stateless.HeaderChain
import STFSpec.Stateless.InputDecode

/-!
# Stateless guest composition

Library `EthStateless`. The private byte entry admits the input, computes its
request root and validates the witness headers. For a selected parent it acquires
the hash constants and prepares the witness databases. A private action classifies
the supplied payload reply and serializes the checked outcome.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` R1, R3–R5 and §7.
-/

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Hash STFSpec.StateWitness
open STFSpec.State (BlockDiff PreState)
open STFSpec.Vm.Runner (CheckedResult InternalError)

set_option autoImplicit false in
/-- Supplied operations for guest composition, with the request-root proof from input admission. -/
structure GuestLeaves (m : Type → Type) where
  decodeInput : ByteArray → Except DecodeError
    { input : StatelessInput //
      Ssz.Rootable NewPayloadRequest.instSszSchema.type
        (NewPayloadRequest.instSszSchema.toValue input.newPayloadRequest) }
  requestRoot (req : NewPayloadRequest) :
    Ssz.Rootable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue req) → Hash32
  validateHeaders : Array ByteArray → m (Except HeaderError (Array ParentHeader × Array Hash32))
  executePayload : HashConsts → NewPayloadRequest → PreState m → ChainContext →
    m (CheckedResult StatelessError (BlockDiff × Block))

/-- Each `GuestLeaves` field projects unchanged from the constructor. -/
private theorem guestLeaves_projections {m : Type → Type} (leaves : GuestLeaves m) :
    let copy := GuestLeaves.mk leaves.decodeInput leaves.requestRoot leaves.validateHeaders
      leaves.executePayload
    copy.decodeInput = leaves.decodeInput ∧ copy.requestRoot = leaves.requestRoot ∧
      copy.validateHeaders = leaves.validateHeaders ∧
        copy.executePayload = leaves.executePayload :=
  ⟨rfl, rfl, rfl, rfl⟩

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

/-- Validate the witness headers with the supplied check, then prepare the context and
databases for the selected parent. EELS `src/ethereum/forks/amsterdam/stateless.py:273–286`
at the pin. -/
private def prepareWitnessContextWith {m : Type → Type} [Monad m] [KeccakQuery m]
    (checkHeaders : Array ByteArray → m (Except HeaderError (Array ParentHeader × Array Hash32)))
    (chainId : U64) (witness : ExecutionWitness) :
    m (Except StatelessError (ChainContext × PreparedWitness)) := do
  let checked ← checkHeaders witness.headers
  prepareAfterHeaders checked chainId witness

/-- Validate the witness headers with `validateHeaders`, then prepare the context and
databases for the selected parent. EELS `src/ethereum/forks/amsterdam/stateless.py:273–286`
at the pin. -/
private def prepareWitnessContext {m : Type → Type} [Monad m] [KeccakQuery m]
    (chainId : U64) (witness : ExecutionWitness) :
    m (Except StatelessError (ChainContext × PreparedWitness)) :=
  prepareWitnessContextWith validateHeaders chainId witness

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
  simp only [prepareWitnessContext_eq, validated, pure_bind, prepareAfterHeaders_error]

/-- If header validation is `pure (.ok (#[], #[]))`, `prepareWitnessContext` returns
`missingParentHeader`. EELS `src/ethereum/forks/amsterdam/stateless.py:274`. -/
private theorem prepareWitnessContext_missingParent {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (chainId : U64) (witness : ExecutionWitness)
    (validated : validateHeaders (m := m) witness.headers = pure (.ok (#[], #[]))) :
    prepareWitnessContext (m := m) chainId witness = pure (.error .missingParentHeader) := by
  simp only [prepareWitnessContext_eq, validated, pure_bind]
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
  simp only [prepareWitnessContext_eq, validated, pure_bind,
    prepareAfterHeaders_parent headers hashes parent selected, prepareWitness_eq, bind_assoc]

/-- The request and witness context carried from byte admission to payload validation. -/
private structure PreparedGuestInput where
  root : Hash32
  request : NewPayloadRequest
  context : ChainContext
  witness : PreparedWitness

/-- Admit the input with the supplied decoder, root its request with the supplied hook and
prepare the witness context with the supplied header check. -/
private def prepareGuestInputWith {m : Type → Type} [Monad m] [KeccakQuery m]
    (decodeInput : ByteArray → Except DecodeError
      { input : StatelessInput //
        Ssz.Rootable NewPayloadRequest.instSszSchema.type
          (NewPayloadRequest.instSszSchema.toValue input.newPayloadRequest) })
    (requestRoot : (req : NewPayloadRequest) →
      Ssz.Rootable NewPayloadRequest.instSszSchema.type
        (NewPayloadRequest.instSszSchema.toValue req) → Hash32)
    (checkHeaders : Array ByteArray → m (Except HeaderError (Array ParentHeader × Array Hash32)))
    (wire : ByteArray) : m (Except GuestOutcome PreparedGuestInput) :=
  match decodeInput wire with
  | .error problem => pure (.error (.decodeFailed problem))
  | .ok ⟨input, rootable⟩ => do
    let root := requestRoot input.newPayloadRequest rootable
    match ← prepareWitnessContextWith checkHeaders input.chainId input.witness with
    | .error problem => pure (.error (.invalid root input.chainId problem))
    | .ok (context, witness) => pure (.ok ⟨root, input.newPayloadRequest, context, witness⟩)

/-- Admit the input, root its request and prepare the witness context with the
concrete operations. A witness rejection carries the reached root, input chain ID
and exact error.
EELS `src/ethereum/forks/amsterdam/stateless_guest.py:26–38,53–64` and
`src/ethereum/forks/amsterdam/stateless.py:210–216,261–286,293–302` at the pin. -/
private def prepareGuestInput {m : Type → Type} [Monad m] [KeccakQuery m]
    (wire : ByteArray) : m (Except GuestOutcome PreparedGuestInput) :=
  prepareGuestInputWith decodeAdmittedInput
    (fun request rootable ↦
      let schema := NewPayloadRequest.instSszSchema
      Hash32.ofBytes32 (Ssz.hashTreeRoot schema.type (schema.toValue request) rootable))
    validateHeaders wire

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

/-- A payload action on the prepared guest input. Its checked result is an internal error, a
typed `StatelessError` rejection or a success value of type `α`. -/
private abbrev ExecutePreparedGuest (m : Type → Type) (α : Type) :=
  PreparedGuestInput → m (CheckedResult StatelessError α)

/-- Classify the reply of the supplied payload action after the supplied preparation.
Keep internal errors in the F14 channel. EELS
`src/ethereum/forks/amsterdam/stateless.py:288–302` at the pin. -/
private def classifyGuestFrom {m : Type → Type} {α : Type} [Monad m]
    (prepare : m (Except GuestOutcome PreparedGuestInput)) (execute : ExecutePreparedGuest m α) :
    m (Except InternalError GuestOutcome) := do
  match ← prepare with
  | .error rejected => pure (.ok rejected)
  | .ok prepared =>
    return (← execute prepared).map fun
      | .error problem => .invalid prepared.root prepared.context.chainId problem
      | .ok _ => .valid prepared.root prepared.context.chainId

/-- Classify the supplied payload action after concrete guest preparation. -/
private def classifyGuestThrough {m : Type → Type} {α : Type} [Monad m] [KeccakQuery m]
    (execute : ExecutePreparedGuest m α) (wire : ByteArray) :
    m (Except InternalError GuestOutcome) :=
  classifyGuestFrom (prepareGuestInput wire) execute

/-- Run the supplied leaves and construct the selected provider in the reached payload branch. -/
private def classifyGuestWithProvider {m : Type → Type} [Monad m] [KeccakQuery m]
    (leaves : GuestLeaves m) (provider : PreparedWitness → PreState m) (wire : ByteArray) :
    m (Except InternalError GuestOutcome) :=
  classifyGuestFrom
    (prepareGuestInputWith leaves.decodeInput leaves.requestRoot leaves.validateHeaders wire)
    (fun prepared ↦ leaves.executePayload prepared.witness.consts prepared.request
      (provider prepared.witness) prepared.context)

/-- Serialize the classified guest outcome in the successful checked channel. EELS
`src/ethereum/forks/amsterdam/stateless_guest.py:53–64` at the pin. -/
private def runGuestCheckedThrough {m : Type → Type} {α : Type} [Monad m] [KeccakQuery m]
    (execute : ExecutePreparedGuest m α) (wire : ByteArray) : m (Except InternalError ByteArray) :=
  Except.map (fun outcome ↦ serializeStatelessOutput outcome.toResult) <$>
    classifyGuestThrough execute wire

/-- Preparation and the reached payload callback are bound once in order.
The checked result selects the internal error, typed rejection or success branch. -/
private theorem classifyGuestFrom_eq {m : Type → Type} {α : Type} [Monad m]
    (prepare : m (Except GuestOutcome PreparedGuestInput)) (execute : ExecutePreparedGuest m α) :
    classifyGuestFrom prepare execute = (do
      match ← prepare with
      | .error rejected => pure (.ok rejected)
      | .ok prepared =>
        match ← execute prepared with
        | .error internal => pure (.error internal)
        | .ok (.error problem) =>
          pure (.ok (.invalid prepared.root prepared.context.chainId problem))
        | .ok (.ok _) => pure (.ok (.valid prepared.root prepared.context.chainId))) := by
  unfold classifyGuestFrom
  congr 1
  funext reached
  cases reached with
  | error rejected => rfl
  | ok prepared =>
    dsimp only
    apply congrArg (fun next ↦ execute prepared >>= next)
    funext reply
    rcases reply with internal | ⟨problem | result⟩ <;> rfl

/-- The complete concrete action specializes the shared classification equation. -/
private theorem classifyGuestThrough_eq {m : Type → Type} {α : Type} [Monad m] [KeccakQuery m]
    (execute : ExecutePreparedGuest m α) (wire : ByteArray) :
    classifyGuestThrough execute wire = (do
      match ← prepareGuestInput wire with
      | .error rejected => pure (.ok rejected)
      | .ok prepared =>
        match ← execute prepared with
        | .error internal => pure (.error internal)
        | .ok (.error problem) =>
          pure (.ok (.invalid prepared.root prepared.context.chainId problem))
        | .ok (.ok _) => pure (.ok (.valid prepared.root prepared.context.chainId))) :=
  classifyGuestFrom_eq _ _

/-- A pure preparation rejection returns its complete outcome before the payload callback. -/
private theorem classifyGuestThrough_rejected {m : Type → Type} {α : Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (execute : ExecutePreparedGuest m α)
    (wire : ByteArray) (rejected : GuestOutcome)
    (reaches : prepareGuestInput (m := m) wire = pure (.error rejected)) :
    classifyGuestThrough execute wire = pure (.ok rejected) := by
  simp only [classifyGuestThrough_eq, reaches, pure_bind]

/-- A reached typed rejection retains the prepared root, chain ID and exact error. -/
private theorem classifyGuestThrough_typedRejected {m : Type → Type} {α : Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (execute : ExecutePreparedGuest m α)
    (wire : ByteArray) (prepared : PreparedGuestInput) (problem : StatelessError)
    (reaches : prepareGuestInput (m := m) wire = pure (.ok prepared))
    (replies : execute prepared = pure (.ok (.error problem))) :
    classifyGuestThrough execute wire =
      pure (.ok (.invalid prepared.root prepared.context.chainId problem)) := by
  simp only [classifyGuestThrough_eq, reaches, replies, pure_bind]

/-- The checked byte action maps exactly the successful classification through the serializer. -/
private theorem runGuestCheckedThrough_eq {m : Type → Type} {α : Type} [Monad m] [KeccakQuery m]
    (execute : ExecutePreparedGuest m α) (wire : ByteArray) :
    runGuestCheckedThrough execute wire =
      Except.map (fun outcome ↦ serializeStatelessOutput outcome.toResult) <$>
        classifyGuestThrough execute wire :=
  rfl

/-- A reached internal error returns its original diagnostic in the checked byte action. -/
private theorem runGuestCheckedThrough_internal {m : Type → Type} {α : Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (execute : ExecutePreparedGuest m α)
    (wire : ByteArray) (prepared : PreparedGuestInput) (internal : InternalError)
    (reaches : prepareGuestInput (m := m) wire = pure (.ok prepared))
    (replies : execute prepared = pure (.error internal)) :
    runGuestCheckedThrough execute wire = pure (.error internal) := by
  simp only [runGuestCheckedThrough_eq, classifyGuestThrough_eq, reaches, replies,
    pure_bind, map_pure, Except.map]

/-- The empty input reaches O1 and serializes the zero sentinel. -/
private theorem runGuestCheckedThrough_empty {m : Type → Type} {α : Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (execute : ExecutePreparedGuest m α) :
    runGuestCheckedThrough execute ByteArray.empty =
      pure (.ok (serializeStatelessOutput zeroSentinel)) := by
  rw [runGuestCheckedThrough_eq,
    classifyGuestThrough_rejected execute _ _
      (prepareGuestInput_decodeFailed _ .missingSchemaId rfl),
    map_pure]
  rfl

/-- Running a state-backed bind runs the continuation from the state that the head reaches. -/
private theorem guestStateRunBind {σ α β : Type} (head : StateM σ α) (next : α → StateM σ β)
    (start : σ) : (head >>= next).run start =
      let (reply, reached) := head.run start
      (next reply).run reached := rfl

/-- Lift a concrete `Id` action into `StateM` without touching the state. -/
private abbrev guestLiftId {σ α : Type} (action : Id α) : StateM σ α := pure (Id.run action)

/-- The `Id` lift commutes with bind. -/
private theorem guestLiftId_bind {σ α β : Type} (head : Id α) (next : α → Id β) :
    guestLiftId (σ := σ) (head >>= next) =
      guestLiftId head >>= fun value ↦ guestLiftId (next value) := rfl

/-- The lifted `Id` Keccak query is the `StateM` Keccak query. -/
private theorem guestLiftId_keccak {σ : Type} (wire : ByteArray) :
    guestLiftId (KeccakQuery.keccak (m := Id) wire) =
      KeccakQuery.keccak (m := StateM σ) wire := rfl

/-- The lifted `Id` reference node build is the `StateM` reference node build. -/
private theorem guestLiftId_nodeReference {σ : Type} (rows : List ByteArray) (db : NodeDB) :
    guestLiftId (NodeDB.buildReference (m := Id) rows db) =
      NodeDB.buildReference (m := StateM σ) rows db := by
  induction rows generalizing db with
  | nil => rfl
  | cons row rest ih =>
    simp only [NodeDB.buildReference_cons, guestLiftId_bind, guestLiftId_keccak, ih]

/-- The lifted `Id` node build is the `StateM` node build. -/
private theorem guestLiftId_nodeBuild {σ : Type} (rows : Array ByteArray) :
    guestLiftId (NodeDB.build (m := Id) rows) = NodeDB.build (m := StateM σ) rows := by
  simp only [NodeDB.build_eq_reference, guestLiftId_nodeReference]

/-- The lifted `Id` pure value is the `StateM` pure value. -/
private theorem guestLiftId_pure {σ α : Type} (value : α) :
    guestLiftId (σ := σ) (pure value) = pure value := rfl

/-- The `Id` lift commutes with map. -/
private theorem guestLiftId_map {σ α β : Type} (f : α → β) (action : Id α) :
    guestLiftId (σ := σ) (f <$> action) = f <$> guestLiftId action := rfl

/-- The lifted `Id` list traversal is the `StateM` traversal of the lifted steps. -/
private theorem guestLiftId_mapList {σ α β : Type} (f : α → Id β) (values : List α) :
    guestLiftId (σ := σ) (values.mapM f) = values.mapM (fun x ↦ guestLiftId (f x)) := by
  induction values with
  | nil => rfl
  | cons x rest ih => simp only [List.mapM_cons, guestLiftId_bind, ih, guestLiftId_pure]

/-- The lifted `Id` header hash pass is the `StateM` header hash pass. -/
private theorem guestLiftId_hashWires {σ : Type} (wires : Array ByteArray) :
    guestLiftId (σ := σ) (wires.mapM (KeccakQuery.keccak (m := Id))) =
      wires.mapM (KeccakQuery.keccak (m := StateM σ)) := by
  simp only [Array.mapM_eq_mapM_toList, guestLiftId_map, guestLiftId_mapList, guestLiftId_keccak]

/-- The lifted `Id` list fold is the `StateM` fold of the lifted steps. -/
private theorem guestLiftId_foldList {σ α β : Type} (f : α → β → Id α) (values : List β)
    (seed : α) :
    guestLiftId (σ := σ) (values.foldlM f seed) =
      values.foldlM (fun acc item ↦ guestLiftId (f acc item)) seed := by
  induction values generalizing seed with
  | nil => rfl
  | cons item rest ih => simp only [List.foldlM_cons, guestLiftId_bind, ih]

/-- The lifted `Id` code build is the `StateM` code build. -/
private theorem guestLiftId_codeBuild {σ : Type} (codes : Array ByteArray) :
    guestLiftId (σ := σ) (CodeDB.build (m := Id) codes) = CodeDB.build (m := StateM σ) codes := by
  simp only [CodeDB.build, ← Array.foldlM_toList, guestLiftId_foldList]
  rfl

/-- The concrete header check has the same result and leaves the outer state untouched. -/
private theorem guestLiftId_validateHeaders {σ : Type} (wires : Array ByteArray) :
    guestLiftId (σ := σ) (validateHeaders (m := Id) wires) =
      validateHeaders (m := StateM σ) wires := by
  by_cases tooMany : maxWitnessHeaders < wires.size
  · simp only [validateHeaders, ite_eq_left tooMany, guestLiftId_pure]
  · simp only [validateHeaders, ite_eq_right tooMany]
    split <;> simp only [*, guestLiftId_bind, guestLiftId_hashWires, guestLiftId_pure]

/-- The lifted `Id` witness preparation is the `StateM` witness preparation. -/
private theorem guestLiftId_witness {σ : Type} (consts : HashConsts)
    (witness : ExecutionWitness) (parent : ParentHeader) :
    guestLiftId (σ := σ) (prepareWitness consts witness parent) =
      prepareWitness (m := StateM σ) consts witness parent := by
  simp only [prepareWitness_eq, guestLiftId_bind, guestLiftId_pure, guestLiftId_codeBuild,
    guestLiftId_nodeBuild]

/-- The lifted `Id` preparation after the header check is the `StateM` preparation. -/
private theorem guestLiftId_afterHeaders {σ : Type}
    (checked : Except HeaderError (Array ParentHeader × Array Hash32))
    (chain : U64) (witness : ExecutionWitness) :
    guestLiftId (σ := σ) (prepareAfterHeaders checked chain witness) =
      prepareAfterHeaders (m := StateM σ) checked chain witness := by
  rcases checked with problem | ⟨headers, hashes⟩
  · simp only [prepareAfterHeaders_error, guestLiftId_pure]
  · cases selected : headers.back? with
    | none => simp only [prepareAfterHeaders_noParent headers hashes selected, guestLiftId_pure]
    | some parent =>
      simp only [prepareAfterHeaders_parent headers hashes parent selected, guestLiftId_bind,
        guestLiftId_pure, guestLiftId_witness]
      rfl

/-- The lifted `Id` witness context preparation is the `StateM` preparation. -/
private theorem guestLiftId_witnessContext {σ : Type} (chain : U64) (witness : ExecutionWitness) :
    guestLiftId (σ := σ) (prepareWitnessContext chain witness) =
      prepareWitnessContext (m := StateM σ) chain witness := by
  simp only [prepareWitnessContext_eq, guestLiftId_bind, guestLiftId_validateHeaders,
    guestLiftId_afterHeaders]

/-- The lifted `Id` guest preparation is the `StateM` guest preparation, so the state is
unchanged. -/
private theorem guestLiftId_prepareGuestInput {σ : Type} (wire : ByteArray) :
    guestLiftId (σ := σ) (prepareGuestInput wire) =
      prepareGuestInput (m := StateM σ) wire := by
  simp only [prepareGuestInput_eq]
  rcases decodeAdmittedInput wire with problem | ⟨input, valid⟩
  · simp only [guestLiftId_pure]
  · simp only [guestLiftId_bind, guestLiftId_witnessContext]
    congr 1
    funext reached
    rcases reached with problem | ⟨context, witness⟩ <;> rfl

/-- Run the checked byte action with the complete preparation result lifted from `Id`.
The supplied payload action still runs in the caller's state carrier. -/
private theorem runGuestCheckedThrough_liftPrepare {σ α : Type}
    (execute : ExecutePreparedGuest (StateM σ) α) (wire : ByteArray) :
    runGuestCheckedThrough execute wire =
      Except.map (fun outcome ↦ serializeStatelessOutput outcome.toResult) <$>
        classifyGuestFrom (pure (Id.run (prepareGuestInput (m := Id) wire))) execute := by
  rw [runGuestCheckedThrough_eq]
  unfold classifyGuestThrough
  rw [← guestLiftId_prepareGuestInput]

/-- Witness preparation in `StateM` retains the node table built at `Id`. -/
private theorem prepareWitness_nodes {σ : Type} (consts : HashConsts)
    (witness : ExecutionWitness) (parent : ParentHeader) (start reached : σ)
    (prepared : PreparedWitness)
    (seen : (prepareWitness (m := StateM σ) consts witness parent).run start =
      (prepared, reached)) :
    prepared.nodes = NodeDB.build (m := Id) witness.state := by
  rw [prepareWitness_eq, ← guestLiftId_nodeBuild] at seen
  simp only [guestLiftId, pure_bind, guestStateRunBind] at seen
  rcases read : (CodeDB.build (m := StateM σ) witness.codes).run start with ⟨codes, finish⟩
  rw [read] at seen
  exact (congrArg PreparedWitness.nodes (Prod.mk.inj seen).1).symm

/-- A successful witness context in `StateM` retains the node table built at `Id`. -/
private theorem prepareWitnessContext_nodes {σ : Type} (chainId : U64)
    (witness : ExecutionWitness) (start reached : σ) (ctx : ChainContext)
    (prepared : PreparedWitness)
    (seen : (prepareWitnessContext (m := StateM σ) chainId witness).run start =
      (.ok (ctx, prepared), reached)) :
    prepared.nodes = NodeDB.build (m := Id) witness.state := by
  rw [prepareWitnessContext_eq, guestStateRunBind] at seen
  rcases checked : (validateHeaders (m := StateM σ) witness.headers).run start with
    ⟨problem | pair, middle⟩
  · rw [checked] at seen
    change (prepareAfterHeaders (m := StateM σ) (.error problem) chainId witness).run middle =
      (.ok (ctx, prepared), reached) at seen
    rw [prepareAfterHeaders_error] at seen
    cases (Prod.mk.inj seen).1
  · rcases pair with ⟨headers, hashes⟩
    rw [checked] at seen
    change
      (prepareAfterHeaders (m := StateM σ) (.ok (headers, hashes)) chainId witness).run middle =
        (.ok (ctx, prepared), reached) at seen
    cases selected : headers.back? with
    | none =>
      rw [prepareAfterHeaders_noParent headers hashes selected chainId witness] at seen
      cases (Prod.mk.inj seen).1
    | some parent =>
      rw [prepareAfterHeaders_parent headers hashes parent selected chainId witness,
        guestStateRunBind] at seen
      rcases constants : (HashConsts.query (m := StateM σ)).run middle with
        ⟨consts, afterConstants⟩
      rw [constants] at seen
      change ((prepareWitness consts witness parent >>= _) :
        StateM σ (Except StatelessError (ChainContext × PreparedWitness))).run afterConstants =
        (.ok (ctx, prepared), reached) at seen
      rw [guestStateRunBind] at seen
      rcases successful : (prepareWitness (m := StateM σ) consts witness parent).run afterConstants
        with ⟨found, finish⟩
      rw [successful] at seen
      have equal := (Prod.mk.inj (Except.ok.inj (Prod.mk.inj seen).1)).2
      rw [← equal]
      exact prepareWitness_nodes consts witness parent afterConstants finish found successful

/-- Successful preparation retains the concrete node table built from the admitted witness. -/
private theorem prepareGuestInput_nodes {σ : Type} (wire : ByteArray)
    (ready : PreparedGuestInput) (start reached : σ)
    (seen : (prepareGuestInput (m := StateM σ) wire).run start = (.ok ready, reached)) :
    ∃ admitted : { input : StatelessInput // Ssz.Rootable NewPayloadRequest.instSszSchema.type
        (NewPayloadRequest.instSszSchema.toValue input.newPayloadRequest) },
      decodeAdmittedInput wire = .ok admitted ∧
        ready.witness.nodes = NodeDB.build (m := Id) admitted.val.witness.state := by
  rw [prepareGuestInput_eq] at seen
  cases decoded : decodeAdmittedInput wire with
  | error problem =>
    rw [decoded] at seen
    cases (Prod.mk.inj seen).1
  | ok admitted =>
    rcases admitted with ⟨input, domain⟩
    rw [decoded, guestStateRunBind] at seen
    rcases observed :
        (prepareWitnessContext (m := StateM σ) input.chainId input.witness).run start with
      ⟨problem | pair, finish⟩
    · rw [observed] at seen
      cases (Prod.mk.inj seen).1
    · rcases pair with ⟨ctx, prepared⟩
      rw [observed] at seen
      have sameReady := Except.ok.inj (Prod.mk.inj seen).1
      rw [← sameReady]
      refine ⟨⟨input, domain⟩, rfl, ?_⟩
      exact prepareWitnessContext_nodes input.chainId input.witness start finish ctx prepared
        observed

/-- The retained table has the authenticity property of the concrete node builder. -/
private theorem prepareGuestInput_nodes_authentic {σ : Type} (wire : ByteArray)
    (ready : PreparedGuestInput) (start reached : σ)
    (seen : (prepareGuestInput (m := StateM σ) wire).run start = (.ok ready, reached)) :
    NodeDB.Authentic keccak256 ready.witness.nodes := by
  obtain ⟨admitted, _, exactTable⟩ := prepareGuestInput_nodes wire ready start reached seen
  rw [exactTable]
  exact NodeDB.authentic_build_id admitted.val.witness.state

/-- Running a mapped state-backed action maps the reply and keeps the reached state. -/
private theorem guestStateRunMap {σ β γ : Type} (action : StateM σ β) (f : β → γ)
    (start : σ) : (f <$> action).run start =
      let (value, reached) := action.run start
      (f value, reached) := rfl

/-- An internal result records a reached prepared payload and its exact internal error
and final state. A preparation rejection remains in the serialized outcome channel. -/
private theorem runGuestCheckedThrough_internal_iff {σ α : Type} [KeccakQuery (StateM σ)]
    (execute : ExecutePreparedGuest (StateM σ) α) (wire : ByteArray)
    (start finish : σ) (problem : InternalError) :
    (runGuestCheckedThrough execute wire).run start = (.error problem, finish) ↔
      ∃ (ready : PreparedGuestInput) (middle : σ),
        ((prepareGuestInput wire : StateM σ (Except GuestOutcome PreparedGuestInput)).run
          start) = (.ok ready, middle) ∧
        (execute ready).run middle = (.error problem, finish) := by
  rw [runGuestCheckedThrough_eq, guestStateRunMap,
    classifyGuestThrough_eq, guestStateRunBind]
  constructor
  · intro completed
    rcases prepared : (prepareGuestInput wire :
        StateM σ (Except GuestOutcome PreparedGuestInput)).run start with
      ⟨rejected | ready, middle⟩
    · rw [prepared] at completed
      cases completed
    · rw [prepared] at completed
      dsimp only at completed
      rw [guestStateRunBind] at completed
      rcases executed : (execute ready).run middle with ⟨actual | (rejected | accepted), reached⟩
      · rw [executed] at completed
        change (Except.error actual, reached) = _ at completed
        cases completed
        exact ⟨ready, middle, rfl, executed⟩
      · rw [executed] at completed
        cases completed
      · rw [executed] at completed
        cases completed
  · rintro ⟨ready, middle, prepared, executed⟩
    rw [prepared]
    dsimp only
    rw [guestStateRunBind, executed]
    rfl

/-- If every prepared payload reached from this wire returns a typed result, the
checked entry returns serialized bytes at the state reached by its execution. -/
private theorem runGuestCheckedThrough_returnsBytes {σ α : Type} [KeccakQuery (StateM σ)]
    (execute : ExecutePreparedGuest (StateM σ) α) (wire : ByteArray) (start : σ)
    (available : ∀ (ready : PreparedGuestInput) (middle : σ),
      (prepareGuestInput wire : StateM σ (Except GuestOutcome PreparedGuestInput)).run
        start = (.ok ready, middle) →
      ∃ (reply : Except StatelessError α) (finish : σ),
        (execute ready).run middle = (.ok reply, finish)) :
    ∃ (bytes : ByteArray) (finish : σ),
      (runGuestCheckedThrough execute wire).run start = (.ok bytes, finish) := by
  rcases completed : (runGuestCheckedThrough execute wire).run start with ⟨problem | bytes, finish⟩
  · obtain ⟨ready, middle, prepared, executed⟩ :=
      (runGuestCheckedThrough_internal_iff execute wire start finish problem).mp completed
    obtain ⟨result, reached, available⟩ := available ready middle prepared
    have impossible := executed.symm.trans available
    cases impossible
  · exact ⟨bytes, finish, rfl⟩

/-- A reached preparation rejection has a false validation flag. -/
private theorem prepareGuestInput_reachedRejected {σ : Type} [KeccakQuery (StateM σ)]
    (wire : ByteArray) (start : σ) (rejected : GuestOutcome)
    (reaches : ((prepareGuestInput (m := StateM σ) wire).run start).1 = .error rejected) :
    rejected.toResult.successfulValidation = false := by
  rw [prepareGuestInput_eq] at reaches
  cases decoded : decodeAdmittedInput wire with
  | error problem =>
    rw [decoded] at reaches
    cases reaches
    rfl
  | ok admitted =>
    rcases admitted with ⟨input, rootable⟩
    rw [decoded] at reaches
    dsimp only at reaches
    rw [guestStateRunBind] at reaches
    rcases observed :
        (prepareWitnessContext (m := StateM σ) input.chainId input.witness).run start with
      ⟨problem | ⟨context, witness⟩, reached⟩
    · rw [observed] at reaches
      cases reaches
      rfl
    · rw [observed] at reaches
      cases reaches

/-- A serialized result with a true validation flag records successful preparation and payload
execution at the states reached by those actions. The full result contains the prepared root
and chain ID. -/
private theorem runGuestCheckedThrough_valid_iff {σ α : Type} [KeccakQuery (StateM σ)]
    (execute : ExecutePreparedGuest (StateM σ) α) (wire : ByteArray) (start finish : σ)
    (expected : StatelessValidationResult) (validated : expected.successfulValidation = true) :
    (runGuestCheckedThrough execute wire).run start =
        (.ok (serializeStatelessOutput expected), finish) ↔
      ∃ (prepared : PreparedGuestInput) (middle : σ) (accepted : α),
        (prepareGuestInput (m := StateM σ) wire).run start = (.ok prepared, middle) ∧
        (execute prepared).run middle = (.ok (.ok accepted), finish) ∧
        expected = (GuestOutcome.valid prepared.root prepared.context.chainId).toResult := by
  rw [runGuestCheckedThrough_eq, guestStateRunMap, classifyGuestThrough_eq, guestStateRunBind]
  constructor
  · intro observed
    rcases prepared : (prepareGuestInput (m := StateM σ) wire).run start with
      ⟨rejected | ready, middle⟩
    · rw [prepared] at observed
      change (Except.ok (serializeStatelessOutput rejected.toResult), middle) = _ at observed
      have agrees := serializeStatelessOutput_inj.mp (Except.ok.inj (Prod.mk.inj observed).1)
      have rejectedFlag :=
        prepareGuestInput_reachedRejected wire start rejected (congrArg Prod.fst prepared)
      rw [← agrees, rejectedFlag] at validated
      cases validated
    · rw [prepared] at observed
      dsimp only at observed
      rw [guestStateRunBind] at observed
      rcases executed : (execute ready).run middle with ⟨internal | (problem | accepted), reached⟩
      · rw [executed] at observed
        cases observed
      · rw [executed] at observed
        change (Except.ok (serializeStatelessOutput
          (GuestOutcome.invalid ready.root ready.context.chainId problem).toResult),
          reached) = _ at observed
        have agrees := serializeStatelessOutput_inj.mp (Except.ok.inj (Prod.mk.inj observed).1)
        have rejectedFlag : StatelessValidationResult.successfulValidation
            (GuestOutcome.invalid ready.root ready.context.chainId problem).toResult = false := rfl
        rw [← agrees, rejectedFlag] at validated
        cases validated
      · rw [executed] at observed
        change (Except.ok (serializeStatelessOutput
          (GuestOutcome.valid ready.root ready.context.chainId).toResult), reached) = _ at observed
        have reachedState := (Prod.mk.inj observed).2
        have agrees := serializeStatelessOutput_inj.mp (Except.ok.inj (Prod.mk.inj observed).1)
        exact ⟨ready, middle, accepted, rfl, executed.trans (congrArg _ reachedState), agrees.symm⟩
  · rintro ⟨ready, middle, accepted, prepared, executed, agrees⟩
    rw [prepared]
    dsimp only
    rw [guestStateRunBind, executed, agrees]
    rfl

/-- The SSZ schema of the new-payload request that the guest roots. -/
private abbrev guestRequestSchema := NewPayloadRequest.instSszSchema

/-- The hash tree root of the decoded new-payload request.
EELS `src/ethereum/forks/amsterdam/stateless.py:210–216`. -/
private def guestRequestRoot (input : StatelessInput)
    (rootable : Ssz.Rootable guestRequestSchema.type
      (guestRequestSchema.toValue input.newPayloadRequest)) : Hash32 :=
  Hash32.ofBytes32
    (Ssz.hashTreeRoot guestRequestSchema.type (guestRequestSchema.toValue input.newPayloadRequest)
      rootable)

/-- Successful preparation after header validation returns a context with the input chain ID. -/
private theorem afterHeadersChain {σ : Type} [KeccakQuery (StateM σ)]
    (headers : Except STFSpec.Stateless.HeaderError (Array ParentHeader × Array Hash32))
    (chain : U64) (witness : ExecutionWitness) (start finish : σ) (context : ChainContext)
    (prepared : PreparedWitness)
    (seen : ((prepareAfterHeaders headers chain witness :
        StateM σ (Except StatelessError (ChainContext × PreparedWitness))).run start) =
      (.ok (context, prepared), finish)) : context.chainId = chain := by
  rcases headers with reason | ⟨headers, hashes⟩
  · rw [prepareAfterHeaders_error] at seen
    cases seen
  · cases selected : headers.back? with
    | none =>
      rw [prepareAfterHeaders_noParent headers hashes selected] at seen
      cases seen
    | some parent =>
      rw [prepareAfterHeaders_parent headers hashes parent selected,
        guestStateRunBind] at seen
      generalize ((HashConsts.query : StateM σ HashConsts).run start) = acquired at seen
      rcases acquired with ⟨consts, middle⟩
      dsimp only at seen
      rw [guestStateRunBind] at seen
      generalize
        ((prepareWitness consts witness parent : StateM σ PreparedWitness).run middle) =
          answer at seen
      rcases answer with ⟨database, reached⟩
      cases seen
      rfl

/-- Successful witness-context preparation returns a context with the supplied chain ID. -/
private theorem witnessContextChain {σ : Type} [KeccakQuery (StateM σ)] (chain : U64)
    (witness : ExecutionWitness) (start finish : σ) (context : ChainContext)
    (prepared : PreparedWitness)
    (seen : ((prepareWitnessContext chain witness :
        StateM σ (Except StatelessError (ChainContext × PreparedWitness))).run start) =
      (.ok (context, prepared), finish)) : context.chainId = chain := by
  rw [prepareWitnessContext_eq, guestStateRunBind] at seen
  generalize ((validateHeaders (m := StateM σ) witness.headers).run start) = validated at seen
  rcases validated with ⟨checked, middle⟩
  exact afterHeadersChain checked chain witness middle finish context prepared seen

/-- After admission, a preparation rejection carries the request root and input chain ID, and a
successful preparation records both. -/
private theorem admittedPreparation {σ : Type} [KeccakQuery (StateM σ)] (wire : ByteArray)
    (start : σ) (input : StatelessInput)
    (rootable : Ssz.Rootable guestRequestSchema.type
      (guestRequestSchema.toValue input.newPayloadRequest))
    (decoded : decodeAdmittedInput wire = .ok ⟨input, rootable⟩) :
    match ((prepareGuestInput wire :
        StateM σ (Except GuestOutcome PreparedGuestInput)).run start).1 with
    | .error outcome =>
      ∃ problem, outcome = .invalid (guestRequestRoot input rootable) input.chainId problem
    | .ok ready =>
      PreparedGuestInput.root ready = guestRequestRoot input rootable ∧
      (PreparedGuestInput.context ready).chainId = input.chainId := by
  rw [prepareGuestInput_eq, decoded]
  dsimp only
  rw [guestStateRunBind]
  rcases observed : ((prepareWitnessContext input.chainId input.witness :
    StateM σ (Except StatelessError (ChainContext × PreparedWitness))).run start) with
      ⟨problem | ⟨context, witness⟩, reached⟩
  · exact ⟨problem, rfl⟩
  · exact ⟨rfl, witnessContextChain _ _ _ _ context witness observed⟩

/-- A raw decode failure returns the complete sentinel without running the payload callback. -/
private theorem runGuestCheckedThrough_decodeFailed {m : Type → Type} {α : Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (execute : ExecutePreparedGuest m α)
    (wire : ByteArray) (problem : DecodeError)
    (failed : deserializeStatelessInput wire = .error problem) :
    runGuestCheckedThrough execute wire = (pure (.ok (serializeStatelessOutput zeroSentinel)) :
      m (Except InternalError ByteArray)) := by
  rw [runGuestCheckedThrough_eq,
    classifyGuestThrough_rejected execute _ _
      (prepareGuestInput_decodeFailed wire problem failed), map_pure]
  rfl

/-- With an admitted wire, any completed checked reply contains the actual request root,
input chain and Amsterdam schema, whether validation succeeds or returns a typed error. -/
private theorem runGuestCheckedThrough_admittedFields {σ α : Type} [KeccakQuery (StateM σ)]
    (execute : ExecutePreparedGuest (StateM σ) α) (wire bytes : ByteArray)
    (start finish : σ) (input : StatelessInput)
    (rootable : Ssz.Rootable guestRequestSchema.type
      (guestRequestSchema.toValue input.newPayloadRequest))
    (decoded : decodeAdmittedInput wire = .ok ⟨input, rootable⟩)
    (completed : (runGuestCheckedThrough execute wire).run start = (.ok bytes, finish)) :
    ∃ successful : Bool, bytes = serializeStatelessOutput
      ⟨guestRequestRoot input rootable, successful, input.chainId, schemaId⟩ := by
  have fields := admittedPreparation wire start input rootable decoded
  rw [runGuestCheckedThrough_eq, guestStateRunMap,
    classifyGuestThrough_eq, guestStateRunBind] at completed
  rcases preparation : ((prepareGuestInput wire :
      StateM σ (Except GuestOutcome PreparedGuestInput)).run start) with
    ⟨rejected | ready, middle⟩
  · rw [preparation] at fields completed
    rcases fields with ⟨problem, rfl⟩
    exact ⟨false, (Except.ok.inj (Prod.mk.inj completed).1).symm⟩
  · rw [preparation] at fields completed
    rcases fields with ⟨root, chain⟩
    dsimp only at completed
    rw [guestStateRunBind] at completed
    rcases observed : (execute ready).run middle with ⟨internal | (rejected | accepted), reached⟩
    · rw [observed] at completed
      cases completed
    · rw [observed] at completed
      have result := (Except.ok.inj (Prod.mk.inj completed).1).symm
      exact ⟨false, by simpa only [GuestOutcome.toResult, root, chain] using result⟩
    · rw [observed] at completed
      have result := (Except.ok.inj (Prod.mk.inj completed).1).symm
      exact ⟨true, by simpa only [GuestOutcome.toResult, root, chain] using result⟩

/-- The maintained state-backed guest entry returns the zero sentinel exactly when its
raw wire decoder fails. The payload callback may return any checked result. -/
private theorem runGuestCheckedThrough_sentinel_iff {σ α : Type} [KeccakQuery (StateM σ)]
    (execute : ExecutePreparedGuest (StateM σ) α) (wire : ByteArray) (start : σ) :
    ((runGuestCheckedThrough execute wire).run start).1 =
      .ok (serializeStatelessOutput zeroSentinel) ↔
      ∃ problem, deserializeStatelessInput wire = .error problem := by
  constructor
  · intro sentinel
    cases decoded : decodeAdmittedInput wire with
    | error problem =>
      have projected := decodeAdmittedInput_project wire
      rw [decoded] at projected
      exact ⟨problem, projected.symm⟩
    | ok admitted =>
      rcases admitted with ⟨input, rootable⟩
      let run := (runGuestCheckedThrough execute wire).run start
      have completed : run = (.ok (serializeStatelessOutput zeroSentinel), run.2) :=
        Prod.ext sentinel rfl
      obtain ⟨successful, result⟩ :=
        runGuestCheckedThrough_admittedFields execute wire _ start run.2 input rootable decoded
          completed
      have same := serializeStatelessOutput_inj.mp result
      have schema := congrArg StatelessValidationResult.schemaId same
      have different : zeroSentinel.schemaId ≠ schemaId := by decide
      exact False.elim (different schema)
  · rintro ⟨problem, rejected⟩
    rw [runGuestCheckedThrough_decodeFailed execute wire problem rejected]
    rfl

/-- After admission, a preparation rejection carries the Amsterdam schema. -/
private theorem prepareGuestInput_id_rejectedSchema (wire : ByteArray) (input : StatelessInput)
    (rootable : Ssz.Rootable guestRequestSchema.type
      (guestRequestSchema.toValue input.newPayloadRequest))
    (admitted : decodeAdmittedInput wire = .ok ⟨input, rootable⟩) :
    match Id.run (prepareGuestInput (m := Id) wire) with
    | .error outcome => outcome.toResult.schemaId = schemaId
    | .ok _ => True := by
  rw [prepareGuestInput_eq, admitted]
  let result : Except GuestOutcome PreparedGuestInput :=
    match Id.run (prepareWitnessContext (m := Id) input.chainId input.witness) with
    | .error problem =>
      .error (.invalid (guestRequestRoot input rootable) input.chainId problem)
    | .ok (context, witness) =>
      .ok ⟨guestRequestRoot input rootable, input.newPayloadRequest, context, witness⟩
  change match result with
    | .error outcome => outcome.toResult.schemaId = schemaId
    | .ok _ => True
  dsimp only [result]
  cases Id.run (prepareWitnessContext (m := Id) input.chainId input.witness) with
  | error problem => rfl
  | ok pair =>
    cases pair
    trivial

/-- After admission, any outcome returned by the `Id` classification carries the Amsterdam
schema. -/
private theorem classifyGuestThrough_id_schema {α : Type}
    (execute : ExecutePreparedGuest Id α) (wire : ByteArray) (input : StatelessInput)
    (rootable : Ssz.Rootable guestRequestSchema.type
      (guestRequestSchema.toValue input.newPayloadRequest))
    (admitted : decodeAdmittedInput wire = .ok ⟨input, rootable⟩) (outcome : GuestOutcome)
    (classified : Id.run (classifyGuestThrough execute wire) = .ok outcome) :
    outcome.toResult.schemaId = schemaId := by
  have prepared := prepareGuestInput_id_rejectedSchema wire input rootable admitted
  rw [classifyGuestThrough_eq] at classified
  change ((match Id.run (prepareGuestInput (m := Id) wire) with
    | .error rejected => .ok rejected
    | .ok ready =>
      match Id.run (execute ready) with
      | .error fault => .error fault
      | .ok (.error problem) => .ok (.invalid ready.root ready.context.chainId problem)
      | .ok (.ok _) => .ok (.valid ready.root ready.context.chainId)) :
      Except InternalError GuestOutcome) = .ok outcome at classified
  cases reached : Id.run (prepareGuestInput (m := Id) wire) with
  | error rejected =>
    rw [reached] at prepared classified
    exact (Except.ok.inj classified) ▸ prepared
  | ok ready =>
    rw [reached] at classified
    dsimp only at classified
    rcases reply : Id.run (execute ready) with fault | (problem | success) <;>
      rw [reply] at classified <;> cases classified <;> rfl

/-- An `Id` checked byte reply is exactly the serialization of its returned outcome. -/
private theorem runGuestCheckedThrough_id_serialized {α : Type}
    (execute : ExecutePreparedGuest Id α) (wire bytes : ByteArray)
    (reply : Id.run (runGuestCheckedThrough execute wire) = .ok bytes) :
    ∃ outcome, Id.run (classifyGuestThrough execute wire) = .ok outcome ∧
      bytes = serializeStatelessOutput outcome.toResult := by
  change (Id.run (classifyGuestThrough execute wire)).map
    (fun outcome ↦ serializeStatelessOutput outcome.toResult) = .ok bytes at reply
  cases classified : Id.run (classifyGuestThrough execute wire) with
  | error fault =>
    rw [classified] at reply
    cases reply
  | ok outcome =>
    rw [classified] at reply
    exact ⟨outcome, rfl, (Except.ok.inj reply).symm⟩

/-- Every returned `Id` checked byte reply has the fixed output size. -/
private theorem runGuestCheckedThrough_id_size {α : Type}
    (execute : ExecutePreparedGuest Id α) (wire bytes : ByteArray)
    (reply : Id.run (runGuestCheckedThrough execute wire) = .ok bytes) : bytes.size = 43 := by
  obtain ⟨outcome, _, rfl⟩ := runGuestCheckedThrough_id_serialized execute wire bytes reply
  exact serializeStatelessOutput_size outcome.toResult

/-- The `Id` checked byte action returns the complete sentinel exactly on raw decode failure. -/
private theorem runGuestCheckedThrough_id_sentinel_iff {α : Type}
    (execute : ExecutePreparedGuest Id α) (wire : ByteArray) :
    Id.run (runGuestCheckedThrough execute wire) = .ok (serializeStatelessOutput zeroSentinel) ↔
      ∃ problem, deserializeStatelessInput wire = .error problem := by
  constructor
  · intro sentinel
    obtain ⟨outcome, classified, encoded⟩ := runGuestCheckedThrough_id_serialized _ _ _ sentinel
    cases decoded : decodeAdmittedInput wire with
    | error problem =>
      have projected := decodeAdmittedInput_project wire
      rw [decoded] at projected
      exact ⟨problem, projected.symm⟩
    | ok admitted =>
      rcases admitted with ⟨input, rootable⟩
      have classifiedSchema :=
        classifyGuestThrough_id_schema execute wire input rootable decoded outcome classified
      have sentinelSchema :=
        congrArg StatelessValidationResult.schemaId (serializeStatelessOutput_inj.mp encoded)
      have different : zeroSentinel.schemaId ≠ schemaId := by decide
      exact (different (sentinelSchema.trans classifiedSchema)).elim
  · rintro ⟨problem, rejected⟩
    exact congrArg Id.run (runGuestCheckedThrough_decodeFailed execute wire problem rejected)

section GuestProjectionControls

/-- The traced control monad. Its state lists the recorded events, newest first: `true` for a
hash query and `false` for a payload call. -/
private abbrev GuestEntryProbe := StateM (List Bool)

/-- Each hash query records `true` and returns the zero hash. -/
private local instance : KeccakQuery GuestEntryProbe where
  keccak _ := do
    modify (true :: ·)
    pure (Hash32.ofBytes32 (FixedBytes.ofNat 0))

/-- A payload action that records `false` and returns the internal error `fuelExhausted 91`.
The empty-wire control checks that the guest does not call it. -/
private def markUnexpectedExecution : ExecutePreparedGuest GuestEntryProbe Unit := fun _ ↦ do
  modify (false :: ·)
  pure (.error (.fuelExhausted 91))

#guard
  let (result, trace) := (runGuestCheckedThrough markUnexpectedExecution ByteArray.empty).run []
  match result with
  | .error _ => false
  | .ok bytes =>
    trace.isEmpty && bytes.size == 43 && bytes == serializeStatelessOutput zeroSentinel

end GuestProjectionControls

section WitnessPreparationControls

/-- The traced control monad. Its state lists the preimage of every hash query, newest first. -/
private abbrev WitnessPreparationProbe := StateM (List ByteArray)

/-- Each hash query records its preimage and returns its Keccak-256 hash. -/
private local instance : KeccakQuery WitnessPreparationProbe where
  keccak input := do
    modify (input :: ·)
    pure (keccak256 input)

/-- Control helper: the hash whose big-endian value is `value` modulo `2 ^ 256`. -/
private def preparationHash (value : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat value)

/-- Control helper: a BPO5 parent header with block number `number`, state root
`preparationHash number` and parent hash `parentHash`, which defaults to `preparationHash 0`.
Every other field is zero or empty. -/
private def preparationParent (number : Nat)
    (parentHash : Hash32 := preparationHash 0) : ParentHeader :=
  .bpo5
    { parentHash, ommersHash := preparationHash 0
      coinbase := Address.ofNat 0, stateRoot := preparationHash number
      transactionsRoot := preparationHash 0, receiptRoot := preparationHash 0
      bloom := FixedBytes.ofNat 0, difficulty := 0, number
      gasLimit := 0, gasUsed := 0, timestamp := U256.ofNat 0
      extraData := Bytes.ofList [], prevRandao := FixedBytes.ofNat 0, nonce := FixedBytes.ofNat 0
      baseFeePerGas := 0, withdrawalsRoot := preparationHash 0
      blobGasUsed := U64.ofNat 0, excessBlobGas := U64.ofNat 0
      parentBeaconBlockRoot := preparationHash 0, requestsHash := preparationHash 0 }

/-- Control helper: the truncated RLP item `0xb8`, a long-string prefix without its length byte. -/
private def truncatedNode : ByteArray := ⟨#[0xb8]⟩
/-- Control helper: the RLP list `0xc1 0x80` that holds one empty string. -/
private def nestedNode : ByteArray := ⟨#[0xc1, 0x80]⟩
/-- Control helper: the bytecode `PUSH1 1 STOP`. -/
private def preparationCode : ByteArray := ⟨#[0x60, 0x01, 0x00]⟩

/-- Control helper: a witness whose state repeats `truncatedNode` around `nestedNode` and whose
codes repeat `preparationCode` around the empty code. It has no headers. -/
private def preparationWitness : ExecutionWitness :=
  ⟨#[truncatedNode, nestedNode, truncatedNode],
   #[preparationCode, ByteArray.empty, preparationCode], #[]⟩

/-- Control helper: the four F20 constant preimages in the query order of `HashConsts.query`. -/
private def preparationConstants : List ByteArray :=
  [ByteArray.empty, ⟨#[0x80]⟩, ⟨#[0xc0]⟩, "Transfer(address,address,uint256)".toUTF8]

/-- The selected parent admits raw node bytes and records repeated preimage queries
before code construction. The returned databases retain each complete preimage. -/
private def selectedPreparationMatches : Bool :=
  let hashes := #[preparationHash 8, preparationHash 9]
  let (result, trace) :=
    (prepareAfterHeaders (m := WitnessPreparationProbe)
      (.ok (#[preparationParent 41, preparationParent 42], hashes))
      (U64.ofNat 17) preparationWitness).run []
  match result with
  | .error _ => false
  | .ok (context, prepared) =>
    let consts := prepared.consts
    let expected := preparationConstants ++ preparationWitness.state.toList ++
      preparationWitness.codes.toList
    let codeMatches := match prepared.codes.getCode consts (keccak256 preparationCode) with
      | .error _ => false
      | .ok code => code == preparationCode
    trace.reverse == expected &&
      context.chainId == U64.ofNat 17 && context.blockHashes == hashes &&
      context.parentHeader.number == 42 && prepared.stateRoot == preparationHash 42 &&
      [consts.emptyCodeHash, consts.emptyTrieRoot, consts.emptyOmmerHash, consts.transferTopic] ==
        preparationConstants.map keccak256 &&
      prepared.nodes.map.size == 2 &&
      prepared.nodes.map[keccak256 truncatedNode]? == some truncatedNode &&
      prepared.nodes.map[keccak256 nestedNode]? == some nestedNode &&
      prepared.codes.map.size == 2 && codeMatches &&
      prepared.codes.map[consts.emptyCodeHash]? == some ByteArray.empty

#guard selectedPreparationMatches

#guard
  match (prepareAfterHeaders (m := WitnessPreparationProbe) (.ok (#[], #[]))
      (U64.ofNat 17) preparationWitness).run [] with
  | (.error .missingParentHeader, []) => true
  | _ => false

/-- Control helper: the RLP encoding of `preparationParent 41`, the BPO5 header with
number 41 and parent hash `preparationHash 0`. -/
private def firstPreparationWire : ByteArray :=
  Rlp.encodeOf (preparationParent 41)

/-- Control helper: the RLP encoding of `preparationParent 42 (keccak256 firstPreparationWire)`,
the BPO5 header with number 42 whose parent hash is the hash of `firstPreparationWire`. -/
private def secondPreparationWire : ByteArray :=
  Rlp.encodeOf (preparationParent 42 (keccak256 firstPreparationWire))

#guard
  let headers := #[firstPreparationWire, secondPreparationWire]
  let witness := {preparationWitness with headers}
  let (result, trace) :=
    (prepareWitnessContext (m := WitnessPreparationProbe) (U64.ofNat 17) witness).run []
  match result with
  | .error _ => false
  | .ok (context, prepared) =>
    let expected :=
      headers.toList ++ preparationConstants ++ witness.state.toList ++ witness.codes.toList
    trace.reverse == expected && context.chainId == U64.ofNat 17 &&
      context.blockHashes == headers.map keccak256 && context.parentHeader.number == 42 &&
      prepared.stateRoot == preparationHash 42

#guard
  let headers := #[firstPreparationWire, Rlp.encodeOf (preparationParent 42)]
  let witness := {preparationWitness with headers}
  match (prepareWitnessContext (m := WitnessPreparationProbe) (U64.ofNat 17) witness).run [] with
  | (.error (.headers (.notContiguous index)), trace) =>
    index == 1 && trace.reverse == headers.toList
  | _ => false

#guard
  let headers := #[firstPreparationWire, Rlp.encodeOf (preparationParent 42), truncatedNode]
  let witness := {preparationWitness with headers}
  match (prepareWitnessContext (m := WitnessPreparationProbe) (U64.ofNat 17) witness).run [] with
  | (.error (.headers (.undecodable index _ _)), trace) => index == 2 && trace.isEmpty
  | _ => false

end WitnessPreparationControls

section AdmittedProjectionControls

/-- The traced control monad. Its state holds the hash query inputs and one `Bool` for each
payload call, both newest first. Each `Bool` records whether the prepared input matched the
expected fields. -/
private abbrev AdmittedProbe := StateM (List ByteArray × List Bool)

/-- Each hash query records its input and returns `keccak256` of it. -/
private local instance : KeccakQuery AdmittedProbe where
  keccak input := do
    modify fun (queries, payloads) ↦ (input :: queries, payloads)
    pure (keccak256 input)

/-- Control helper: pinned host bytes up to the start of the SSZ header list. Long zero fields use
`Array.replicate`. -/
private def admittedInputPrefix : ByteArray :=
  ByteArray.mk #[0x15, 0x01, 0x10, 0x00, 0x00, 0x00, 0x6f, 0x02, 0x00, 0x00, 0x08, 0x07, 0x06,
    0x05, 0x04, 0x03, 0x02, 0x01, 0x2c, 0x00, 0x00, 0x00, 0x4b, 0x02] ++
  ByteArray.mk (Array.replicate 34 0) ++
  ByteArray.mk #[0x4b, 0x02] ++
  ByteArray.mk (Array.replicate 406 0) ++
  ByteArray.mk #[0x2b] ++
  ByteArray.mk (Array.replicate 8 0) ++
  ByteArray.mk #[0x12, 0x7a] ++
  ByteArray.mk (Array.replicate 13 0) ++
  ByteArray.mk #[0x19, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x1c, 0x02, 0x00, 0x00, 0x07] ++
  ByteArray.mk (Array.replicate 63 0) ++
  ByteArray.mk #[0x1f, 0x02, 0x00, 0x00, 0x1f, 0x02] ++
  ByteArray.mk (Array.replicate 18 0) ++
  ByteArray.mk #[0x1f, 0x02, 0x00, 0x00, 0x11, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x11,
    0x00, 0x80, 0x14, 0x00, 0x00, 0x00, 0x14, 0x00, 0x00, 0x00, 0x14, 0x00, 0x00, 0x00, 0x14,
    0x00, 0x00, 0x00, 0x14, 0x00, 0x00, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x1c, 0x00, 0x00,
    0x00, 0x2e, 0x00, 0x00, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x0d, 0x00, 0x00, 0x00, 0x0f,
    0x00, 0x00, 0x00, 0xb8, 0xc1, 0x80, 0xb8, 0x0c, 0x00, 0x00, 0x00, 0x0f, 0x00, 0x00,
    0x00, 0x0f, 0x00, 0x00, 0x00, 0x60, 0x01, 0x00, 0x60, 0x01, 0x00]

/-- Control helper: `admittedInputPrefix` followed by an SSZ list of two headers. The first
header is `firstPreparationWire` and the second is `last`. The second offset keeps only its two
low bytes, which suffices for this short first header. -/
private def admittedInputWire (last : ByteArray) : ByteArray :=
  let first := firstPreparationWire
  let next := 8 + first.size
  let offsets := ByteArray.mk #[8, 0, 0, 0, UInt8.ofNat next, UInt8.ofNat (next / 256), 0, 0]
  admittedInputPrefix ++ offsets ++ first ++ last

/-- Control helper: the expected root of the new-payload request in every `admittedInputWire`. -/
private def admittedRoot : Hash32 :=
  Hash32.ofBytes32
    (FixedBytes.ofNat 0x71097900d1b71c9d6e1511d0668add7a418e4338e5e7761e95b412046f044531)

/-- Control helper: a state monad that records header wires and Keccak inputs, newest first. -/
private abbrev GuestPreparationHookProbe := StateM (List (Array ByteArray))

/-- Control helper: record each Keccak input before returning its digest. -/
private local instance : KeccakQuery GuestPreparationHookProbe where
  keccak input := do
    modify (#[input] :: ·)
    pure (keccak256 input)

/-- Control helper: record the header wires and return two fixed parents and hashes. -/
private def recordHeaders (wires : Array ByteArray) :
    GuestPreparationHookProbe (Except HeaderError (Array ParentHeader × Array Hash32)) := do
  modify (wires :: ·)
  pure (.ok (#[preparationParent 41, preparationParent 42],
    #[preparationHash 8, preparationHash 9]))

#guard
  let wire := ByteArray.mk #[0xA7]
  let prepare := prepareGuestInputWith
    (fun input ↦ .error (if input == wire then .unsupportedSchema 0xA701 else .missingSchemaId))
    (fun _ _ ↦ preparationHash 83) recordHeaders wire
  match prepare.run [] with
  | (.error (.decodeFailed (.unsupportedSchema id)), []) => id == 0xA701
  | _ => false

#guard
  let wire := ByteArray.mk #[0xA7]
  let decode := fun input ↦
    if input == wire then decodeAdmittedInput (admittedInputWire secondPreparationWire)
    else .error .missingSchemaId
  let rootHook := fun request rootable ↦
    let schema := NewPayloadRequest.instSszSchema
    let root := Hash32.ofBytes32 (Ssz.hashTreeRoot schema.type (schema.toValue request) rootable)
    if root == admittedRoot then preparationHash 83 else root
  match (prepareGuestInputWith decode rootHook recordHeaders wire).run [] with
  | (.ok prepared, observed) =>
    let queryInputs := preparationConstants ++ preparationWitness.state.toList ++
      preparationWitness.codes.toList
    let expected := #[firstPreparationWire, secondPreparationWire] ::
      queryInputs.map (fun query ↦ #[query])
    observed.reverse == expected && prepared.root == preparationHash 83 &&
      prepared.context.chainId == U64.ofNat 0x0102030405060708 &&
      prepared.context.blockHashes == #[preparationHash 8, preparationHash 9] &&
      prepared.context.parentHeader.number == 42 &&
      prepared.witness.stateRoot == preparationHash 42
  | _ => false

/-- Control helper: a provider whose code action records the call and identifies the
reached parent root. -/
private def hookProbeProvider (prepared : PreparedWitness) :
    PreState GuestPreparationHookProbe where
  getAccount? _ := pure (.ok none)
  getStorage _ _ := pure (.ok (U256.ofNat 0))
  getCode queried := do
    modify (#[ByteArray.mk #[0xA8]] :: ·)
    pure (.ok (prepared.stateRoot.toBytes.toByteArray ++ queried.toBytes.toByteArray))
  stateRoot _ := pure (.ok prepared.stateRoot)

/-- Control helper: leaves whose payload verifies the supplied input and uses the reached
provider. -/
private def classifierHookLeaves (reply : CheckedResult StatelessError (BlockDiff × Block)) :
    GuestLeaves GuestPreparationHookProbe where
  decodeInput wire :=
    if wire == ByteArray.mk #[0xA7] then
      decodeAdmittedInput (admittedInputWire secondPreparationWire)
    else .error .missingSchemaId
  requestRoot _ _ := preparationHash 83
  validateHeaders := recordHeaders
  executePayload consts request pre context := do
    let queried := preparationHash 84
    let expected := (preparationHash 42).toBytes.toByteArray ++ queried.toBytes.toByteArray
    let code ← pre.getCode queried
    let fromProvider := match code with
      | .error _ => false
      | .ok bytes => bytes == expected
    let correct := fromProvider && context.chainId == U64.ofNat 0x0102030405060708 &&
      context.parentHeader.number == 42 && consts.emptyCodeHash == keccak256 ByteArray.empty &&
      request.executionPayload.blockNumber == U64.ofNat 43
    modify (#[ByteArray.mk #[if correct then 0xA9 else 0xAA]] :: ·)
    pure reply

/-- Control helper: the expected trace of the header hook, F20 queries and database queries,
then the provider and payload. -/
private def classifierHookTrace : List (Array ByteArray) :=
  [#[firstPreparationWire, secondPreparationWire]] ++
  (preparationConstants ++ preparationWitness.state.toList ++ preparationWitness.codes.toList).map
    (fun query ↦ #[query]) ++ [#[ByteArray.mk #[0xA8]], #[ByteArray.mk #[0xA9]]]

#guard
  let leaves := classifierHookLeaves (.ok (.error (.payload .invalidBlockHash)))
  match (classifyGuestWithProvider leaves hookProbeProvider (ByteArray.mk #[0xA7])).run [] with
  | (.ok (.invalid root chain (.payload .invalidBlockHash)), trace) =>
    root == preparationHash 83 && chain == U64.ofNat 0x0102030405060708 &&
      trace.reverse == classifierHookTrace
  | _ => false

#guard
  let leaves := classifierHookLeaves (.error (.fuelExhausted 91))
  match (classifyGuestWithProvider leaves hookProbeProvider (ByteArray.mk #[0xA7])).run [] with
  | (.error (.fuelExhausted 91), trace) => trace.reverse == classifierHookTrace
  | _ => false

#guard
  let leaves := classifierHookLeaves (.error (.fuelExhausted 91))
  match (classifyGuestWithProvider leaves hookProbeProvider ByteArray.empty).run [] with
  | (.ok (.decodeFailed .missingSchemaId), []) => true
  | _ => false

/-- Control helper: the expected 43 output bytes. They hold `admittedRoot`, the validation byte
`passed`, the chain ID `0x0102030405060708` and the schema ID `0x1501`. Both integers are
little-endian. -/
private def admittedOutput (passed : UInt8) : ByteArray :=
  admittedRoot.toBytes.toByteArray ++ ByteArray.mk #[passed, 8, 7, 6, 5, 4, 3, 2, 1, 1, 0x15]

/-- Control helper: a payload action that returns `reply`. Before it returns, it records whether
the prepared input has `admittedRoot`, chain ID `0x0102030405060708`, parent number 42, the
hashes of both header wires, the parent state root, two node entries, two code entries, payload
block number 43 and extra data `0x110080`. -/
private def observeAdmitted (reply : CheckedResult StatelessError Unit) :
    ExecutePreparedGuest AdmittedProbe Unit :=
  fun prepared ↦ do
    let context := prepared.context
    let payload := prepared.request.executionPayload
    let contextMatches := prepared.root == admittedRoot &&
      context.chainId == U64.ofNat 0x0102030405060708 &&
      context.parentHeader.number == 42 &&
      context.blockHashes == #[keccak256 firstPreparationWire, keccak256 secondPreparationWire] &&
      prepared.witness.stateRoot == preparationHash 42 &&
      prepared.witness.nodes.map.size == 2 && prepared.witness.codes.map.size == 2 &&
      payload.blockNumber == U64.ofNat 43 && payload.extraData == ByteArray.mk #[0x11, 0, 0x80]
    modify fun (queries, payloads) ↦ (queries, contextMatches :: payloads)
    pure reply

/-- Control helper: the expected hash query inputs in order. They are both header wires, the four
F20 constant preimages, then every node preimage and every code preimage of `preparationWitness`,
repeats included. -/
private def admittedQueries : List ByteArray :=
  [firstPreparationWire, secondPreparationWire] ++ preparationConstants ++
    preparationWitness.state.toList ++ preparationWitness.codes.toList

#guard
  let wire := admittedInputWire secondPreparationWire
  let (result, (queries, calls)) :=
    (runGuestCheckedThrough (observeAdmitted (.ok (.ok ()))) wire).run ([], [])
  match result with
  | .error _ => false
  | .ok bytes =>
    sha256 wire ==
        FixedBytes.ofNat 0x966218dbc2f8c8265311e625355b1014a7e7bef152a5bd53ee4b31655fcfc905 &&
      bytes == admittedOutput 1 && queries.reverse == admittedQueries && calls == [true]

#guard
  let wire := admittedInputWire secondPreparationWire
  let reply : CheckedResult StatelessError Unit := .ok (.error (.payload .invalidBlockHash))
  let (result, (queries, calls)) :=
    (runGuestCheckedThrough (observeAdmitted reply) wire).run ([], [])
  match result with
  | .error _ => false
  | .ok bytes => bytes == admittedOutput 0 && queries.reverse == admittedQueries && calls == [true]

#guard
  let wire := admittedInputWire truncatedNode
  let (result, (queries, calls)) :=
    (runGuestCheckedThrough (observeAdmitted (.ok (.ok ()))) wire).run ([], [])
  match result with
  | .error _ => false
  | .ok bytes =>
    sha256 wire ==
        FixedBytes.ofNat 0x8ad704ee9c4afa0fc9b9769162f0a2b8ebb6bab2fc4e56ade14300af5304a932 &&
      bytes == admittedOutput 0 && queries.isEmpty && calls.isEmpty

#guard
  let wire := admittedInputWire secondPreparationWire
  let reply : CheckedResult StatelessError Unit := .error (.fuelExhausted 91)
  match (runGuestCheckedThrough (observeAdmitted reply) wire).run ([], []) with
  | (.error (.fuelExhausted 91), (queries, [true])) => queries.reverse == admittedQueries
  | _ => false

#guard
  let wire := ByteArray.mk #[0x15]
  let (result, (queries, calls)) :=
    (runGuestCheckedThrough (observeAdmitted (.ok (.ok ()))) wire).run ([], [])
  match result with
  | .error _ => false
  | .ok bytes => bytes.size == 43 && bytes.data.all (· == 0) && queries.isEmpty && calls.isEmpty

end AdmittedProjectionControls

end STFSpec.Stateless
