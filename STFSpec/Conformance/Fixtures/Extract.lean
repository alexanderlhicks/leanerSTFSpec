/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/
import Lean.Data.Json.Parser
import STFSpec.Conformance.Fixtures.Hex

/-!
# Guest record extraction

Internal projections for `EthConformance`, independent of the unimplemented full fixture
and guest types. Validity labels and debug witnesses are never used to compute bytes.
Spec guidance: `STFSpec/informal/modules/EthConformance.md`.
-/

namespace STFSpec.Conformance.Internal

private def object (location : String) (value : Lean.Json) :=
  value.getObj?.mapError fun _ ↦ FixtureError.expectedObject location

private def field (location : String) (value : Lean.Json) (name : String) :=
  value.getObjVal? name |>.mapError fun _ ↦ FixtureError.missingField location name

private def string (location : String) (value : Lean.Json) :=
  value.getStr?.mapError fun _ ↦ FixtureError.expectedString location

private def array (location : String) (value : Lean.Json) :=
  value.getArr?.mapError fun _ ↦ FixtureError.expectedArray location

/-- The fixture format selected by an archive-relative file label: its expected
`_info.fixture-format`, the container whose entries may carry guest records, and the
other format's container, whose presence is a conflicting shape. -/
private structure FixtureShape where
  name : String
  container : String
  other : String

private def fixtureShape (file : String) : Except FixtureError FixtureShape :=
  if file.startsWith "blockchain_tests/" then
    pure { name := "blockchain_test", container := "blocks", other := "engineNewPayloads" }
  else if file.startsWith "blockchain_tests_engine/" then
    pure { name := "blockchain_test_engine", container := "engineNewPayloads"
           other := "blocks" }
  else throw (.unsupportedFile file)

/-- Project one container entry: a `blocks[i]` block or an `engineNewPayloads[i]` payload.
An entry without either guest field is recordless; a lone field is an error. -/
private def entryRecord (container : String) (id : FixtureId) (value : Lean.Json) :
    Except FixtureError (Option GuestRecord) := do
  let location := s!"{id.file}:{id.testId}:{container}[{id.blockIndex}]"
  let fields ← object location value
  match fields.get? "statelessInputBytes", fields.get? "statelessOutputBytes" with
  | none, none => return none
  | some input, some expected =>
    let input ← decodeHex (location ++ ".statelessInputBytes")
      (← string (location ++ ".statelessInputBytes") input)
    let expected ← decodeHex (location ++ ".statelessOutputBytes")
      (← string (location ++ ".statelessOutputBytes") expected)
    if expected.size != 43 then
      throw (.outputLength (location ++ ".statelessOutputBytes") expected.size)
    return some { id, input, expected }
  | _, _ => throw (.unpairedGuestFields location)

/-- Project paired guest fields in test-id/entry-index order, from `blocks[]` in
`blockchain_tests/` files and from `engineNewPayloads[]` in `blockchain_tests_engine/`
files. The file label determines the format, so `FixtureId.blockIndex` is the entry's
zero-based position in that format's container. This is not the future
`parseBlockchainFile`/`parseEngineFile` API; only the format, metadata and relevant
container shapes are validated here. -/
def extractGuestRecords (file : String) (value : Lean.Json) :
    Except FixtureError (Array GuestRecord) := do
  let shape ← fixtureShape file
  let tests ← object file value
  let mut records := #[]
  for (testId, test) in tests.toArray do
    let location := file ++ ":" ++ testId
    let fields ← object location test
    let info ← field location test "_info"
    let _ ← object (location ++ "._info") info
    let infoHash ← string (location ++ "._info.hash")
      (← field (location ++ "._info") info "hash")
    let hashBytes ← decodeHex (location ++ "._info.hash") infoHash
    if hashBytes.size != 32 then
      throw (.infoHashLength (location ++ "._info.hash") hashBytes.size)
    let actualFormat ← string (location ++ "._info.fixture-format")
      (← field (location ++ "._info") info "fixture-format")
    if actualFormat != shape.name then
      throw (.fixtureFormat location shape.name actualFormat)
    if (fields.get? shape.other).isSome then throw (.conflictingShape location)
    let entries ← array (location ++ "." ++ shape.container)
      (← field location test shape.container)
    for h : index in [:entries.size] do
      let id : FixtureId := { file, testId, blockIndex := index, infoHash }
      if let some record ← entryRecord shape.container id entries[index] then
        records := records.push record
  return records

/-- Parse a JSON document with Lean's standard parser, then project its guest fields.
Archive authentication and duplicate JSON key rejection belong to the host tool. -/
def parseGuestRecords (file text : String) : Except FixtureError (Array GuestRecord) := do
  let value ← Lean.Json.parse text |>.mapError FixtureError.jsonSyntax
  extractGuestRecords file value

private theorem list_forIn'_preserves {α β : Type}
    (items : List α) (initial final : β)
    (action : (item : α) → item ∈ items → β → Except FixtureError (ForInStep β))
    (invariant : β → Prop) (start : invariant initial)
    (preserved : ∀ item member before next, invariant before →
      action item member before = .ok next → invariant next.value)
    (finished : forIn' items initial action = .ok final) : invariant final := by
  induction items generalizing initial with
  | nil =>
    simp only [List.forIn'_nil, pure, Except.pure, Except.ok.injEq] at finished
    exact finished ▸ start
  | cons item rest ih =>
    rw [List.forIn'_cons] at finished
    cases observed : action item (List.mem_cons_self ..) initial with
    | error err =>
      simp only [observed, bind, Except.bind] at finished
      contradiction
    | ok next =>
      have inv := preserved item (List.mem_cons_self ..) initial next start observed
      cases next with
      | done result =>
        simp only [observed, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at finished
        exact finished ▸ inv
      | yield result =>
        simp only [observed, bind, Except.bind] at finished
        exact ih result _ inv (fun a mem before next => preserved a (List.mem_cons_of_mem item mem) before next)
          finished

private theorem array_forIn_preserves {α β : Type}
    (items : Array α) (initial final : β)
    (action : α → β → Except FixtureError (ForInStep β))
    (invariant : β → Prop) (start : invariant initial)
    (preserved : ∀ item, item ∈ items → ∀ before next, invariant before →
      action item before = .ok next → invariant next.value)
    (finished : forIn items initial action = .ok final) : invariant final := by
  rcases items with ⟨items⟩
  simp only [List.forIn_toArray] at finished
  exact list_forIn'_preserves items initial final (fun item _ => action item) invariant start
    (fun item member => preserved item (List.mem_toArray.mpr member)) finished

private theorem range_forIn'_preserves {β : Type}
    (range : Std.Legacy.Range) (initial final : β)
    (action : (item : Nat) → item ∈ range → β → Except FixtureError (ForInStep β))
    (invariant : β → Prop) (start : invariant initial)
    (preserved : ∀ item member before next, invariant before →
      action item member before = .ok next → invariant next.value)
    (finished : forIn' range initial action = .ok final) : invariant final := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at finished
  exact list_forIn'_preserves _ initial final _ invariant start
    (fun item member => preserved item (Std.Legacy.Range.mem_of_mem_range' member)) finished

private theorem successful_bind {α β : Type} {first : Except FixtureError α}
    {rest : α → Except FixtureError β} {result : β} (returned : first >>= rest = .ok result) :
    ∃ value, first = .ok value ∧ rest value = .ok result := by
  cases first with
  | error err => contradiction
  | ok value => exact ⟨value, rfl, returned⟩

private theorem entryRecord_width {container : String} {id : FixtureId} {entry : Lean.Json}
    {record : GuestRecord} (emitted : entryRecord container id entry = .ok (some record)) :
    record.expected.size = 43 := by
  unfold entryRecord at emitted
  obtain ⟨fields, _, emitted⟩ := successful_bind emitted
  cases inputFound : fields.get? "statelessInputBytes" <;>
    cases expectedFound : fields.get? "statelessOutputBytes" <;>
    simp only [inputFound, expectedFound] at emitted
  all_goals first
    | change Except.ok none = .ok (some record) at emitted
      simp only [Except.ok.injEq, reduceCtorEq] at emitted
    | change Except.error _ = .ok (some record) at emitted
      contradiction
    | skip
  obtain ⟨_, _, emitted⟩ := successful_bind emitted
  obtain ⟨_, _, emitted⟩ := successful_bind emitted
  obtain ⟨_, _, emitted⟩ := successful_bind emitted
  obtain ⟨expected, _, emitted⟩ := successful_bind emitted
  split at emitted
  · change Except.error _ = .ok (some record) at emitted
    contradiction
  · rename_i length
    have same := Option.some.inj (Except.ok.inj emitted)
    subst record
    simpa using length

private def allExpectedWidth (records : Array GuestRecord) : Prop :=
  ∀ record ∈ records, record.expected.size = 43

private theorem extractGuestRecords_width {file : String} {value : Lean.Json}
    {records : Array GuestRecord} (returned : extractGuestRecords file value = .ok records) :
    allExpectedWidth records := by
  unfold extractGuestRecords at returned
  simp only [bind_pure] at returned
  cases shapeObserved : fixtureShape file with
  | error err =>
    simp only [shapeObserved, bind, Except.bind] at returned
    contradiction
  | ok shape =>
    cases testsObserved : object file value with
    | error err =>
      simp only [shapeObserved, testsObserved, bind, Except.bind] at returned
      contradiction
    | ok tests =>
      simp only [shapeObserved, testsObserved, bind, Except.bind] at returned
      refine array_forIn_preserves _ _ records _ allExpectedWidth (by simp [allExpectedWidth]) ?_ returned
      rintro ⟨testId, test⟩ _ prior step priorWidth found
      simp only [pure, Except.pure, throw] at found
      repeat first
        | contradiction
        | split at found
      simp only [Except.ok.injEq] at found
      subst step
      refine range_forIn'_preserves _ _ _ _ allExpectedWidth priorWidth ?_ (by assumption)
      intro index member before next beforeWidth observed
      repeat first
        | contradiction
        | split at observed
      all_goals
        simp only [Except.ok.injEq] at observed
        subst next
      all_goals first
        | exact beforeWidth
        | intro record member
          rcases Array.mem_push.mp member with member | rfl
          · exact beforeWidth record member
          · exact entryRecord_width (by assumption)

private theorem parseGuestRecords_width {file text : String} {records : Array GuestRecord}
    (returned : parseGuestRecords file text = .ok records) : allExpectedWidth records := by
  unfold parseGuestRecords at returned
  simp only [bind, Except.bind] at returned
  split at returned
  · contradiction
  · exact extractGuestRecords_width returned

private def pairedEntryBytes (container : String) (id : FixtureId) (entry : Lean.Json)
    (record : GuestRecord) : Prop :=
  let location := s!"{id.file}:{id.testId}:{container}[{id.blockIndex}]"
  ∃ (fields : Std.TreeMap.Raw String Lean.Json compare) (rawInput rawExpected : Lean.Json)
    (inputHex expectedHex : String),
    object location entry = .ok fields ∧
    fields.get? "statelessInputBytes" = some rawInput ∧
    fields.get? "statelessOutputBytes" = some rawExpected ∧
    string (location ++ ".statelessInputBytes") rawInput = .ok inputHex ∧
    string (location ++ ".statelessOutputBytes") rawExpected = .ok expectedHex ∧
    decodeHex (location ++ ".statelessInputBytes") inputHex = .ok record.input ∧
    decodeHex (location ++ ".statelessOutputBytes") expectedHex = .ok record.expected

private theorem entryRecord_projected {container : String} {id : FixtureId} {entry : Lean.Json}
    {record : GuestRecord} (emitted : entryRecord container id entry = .ok (some record)) :
    record.id = id ∧ pairedEntryBytes container id entry record := by
  unfold entryRecord at emitted
  obtain ⟨fields, entries, emitted⟩ := successful_bind emitted
  cases inputFound : fields.get? "statelessInputBytes" <;>
    cases expectedFound : fields.get? "statelessOutputBytes" <;>
    simp only [inputFound, expectedFound] at emitted
  all_goals first
    | change Except.ok none = .ok (some record) at emitted
      simp only [Except.ok.injEq, reduceCtorEq] at emitted
    | change Except.error _ = .ok (some record) at emitted
      contradiction
    | skip
  obtain ⟨inputHex, inputString, emitted⟩ := successful_bind emitted
  obtain ⟨input, inputBytes, emitted⟩ := successful_bind emitted
  obtain ⟨expectedHex, expectedString, emitted⟩ := successful_bind emitted
  obtain ⟨expected, expectedBytes, emitted⟩ := successful_bind emitted
  split at emitted
  · change Except.error _ = .ok (some record) at emitted
    contradiction
  · have same := Option.some.inj (Except.ok.inj emitted)
    subst record
    exact ⟨rfl, fields, _, _, inputHex, expectedHex, entries, inputFound, expectedFound,
      inputString, expectedString, inputBytes, expectedBytes⟩

private def recordSource (file : String) (value : Lean.Json) (record : GuestRecord) : Prop :=
  ∃ (shape : FixtureShape) (tests : Std.TreeMap.Raw String Lean.Json compare) (testId : String)
    (test info rawHash rawEntries : Lean.Json) (infoHash : String)
    (entries : Array Lean.Json) (index : Nat) (inBounds : index < entries.size),
    fixtureShape file = .ok shape ∧
    object file value = .ok tests ∧
    (testId, test) ∈ tests.toArray ∧
    field (file ++ ":" ++ testId) test "_info" = .ok info ∧
    field (file ++ ":" ++ testId ++ "._info") info "hash" = .ok rawHash ∧
    string (file ++ ":" ++ testId ++ "._info.hash") rawHash = .ok infoHash ∧
    field (file ++ ":" ++ testId) test shape.container = .ok rawEntries ∧
    array (file ++ ":" ++ testId ++ "." ++ shape.container) rawEntries = .ok entries ∧
    record.id = { file, testId, blockIndex := index, infoHash } ∧
    entryRecord shape.container record.id entries[index] = .ok (some record) ∧
    pairedEntryBytes shape.container record.id entries[index] record

private theorem extractGuestRecords_source {file : String} {value : Lean.Json}
    {records : Array GuestRecord} (returned : extractGuestRecords file value = .ok records) :
    ∀ record ∈ records, recordSource file value record := by
  unfold extractGuestRecords at returned
  simp only [bind_pure] at returned
  obtain ⟨shape, shapeObserved, returned⟩ := successful_bind returned
  obtain ⟨tests, testsObserved, returned⟩ := successful_bind returned
  let invariant := fun records : Array GuestRecord => ∀ record ∈ records, recordSource file value record
  refine array_forIn_preserves tests.toArray #[] records _ invariant (by simp [invariant]) ?_ returned
  rintro ⟨testId, test⟩ testMember prior step priorValid found
  obtain ⟨_, _, found⟩ := successful_bind found
  obtain ⟨info, infoObserved, found⟩ := successful_bind found
  obtain ⟨_, _, found⟩ := successful_bind found
  obtain ⟨rawHash, rawHashObserved, found⟩ := successful_bind found
  obtain ⟨infoHash, infoHashObserved, found⟩ := successful_bind found
  obtain ⟨_, _, found⟩ := successful_bind found
  split at found
  · change Except.error _ = .ok step at found
    contradiction
  obtain ⟨_, _, found⟩ := successful_bind found
  obtain ⟨_, _, found⟩ := successful_bind found
  split at found
  · change Except.error _ = .ok step at found
    contradiction
  split at found
  · change Except.error _ = .ok step at found
    contradiction
  obtain ⟨rawEntries, rawEntriesObserved, found⟩ := successful_bind found
  obtain ⟨entries, entriesObserved, found⟩ := successful_bind found
  obtain ⟨accumulated, accumulatedObserved, found⟩ := successful_bind found
  have equalStep : ForInStep.yield accumulated = step := Except.ok.inj found
  subst step
  refine range_forIn'_preserves ([:entries.size] : Std.Legacy.Range) prior accumulated _
    invariant priorValid ?_ accumulatedObserved
  intro index indexMember before after beforeValid observed
  obtain ⟨maybeRecord, projected, observed⟩ := successful_bind observed
  cases maybeRecord with
  | none =>
    have equalStep : ForInStep.yield before = after := Except.ok.inj observed
    exact equalStep ▸ beforeValid
  | some record =>
    have equalStep : ForInStep.yield (before.push record) = after := Except.ok.inj observed
    subst after
    intro memberRecord present
    rcases Array.mem_push.mp present with priorMember | rfl
    · exact beforeValid memberRecord priorMember
    · have inBounds : index < entries.size := indexMember.upper
      obtain ⟨idMatches, bytes⟩ := entryRecord_projected projected
      refine ⟨shape, tests, testId, test, info, rawHash, rawEntries, infoHash, entries, index,
        inBounds, shapeObserved, testsObserved, testMember, infoObserved, rawHashObserved,
        infoHashObserved, rawEntriesObserved, entriesObserved, idMatches, ?_⟩
      rw [idMatches]
      exact ⟨projected, bytes⟩

private theorem parseGuestRecords_source {file text : String} {records : Array GuestRecord}
    (returned : parseGuestRecords file text = .ok records) :
    ∃ value, Lean.Json.parse text = .ok value ∧
      ∀ record ∈ records, recordSource file value record := by
  unfold parseGuestRecords at returned
  cases parsed : Lean.Json.parse text with
  | error err =>
    simp only [parsed, Except.mapError, bind, Except.bind] at returned
    contradiction
  | ok value =>
    simp only [parsed, Except.mapError, bind, Except.bind] at returned
    exact ⟨value, rfl, extractGuestRecords_source returned⟩

end STFSpec.Conformance.Internal
