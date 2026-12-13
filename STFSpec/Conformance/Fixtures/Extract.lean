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

/-- Project paired guest fields in raw object-map traversal order and increasing
entry-index order within each test. The file label selects `blocks[]` in
`blockchain_tests/` files or `engineNewPayloads[]` in `blockchain_tests_engine/`
files. `FixtureId.blockIndex` is the entry's zero-based position in that
container. This is not the future `parseBlockchainFile`/`parseEngineFile` API.
Only the format, metadata and relevant container shapes are validated here. -/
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
        exact ih result _ inv
          (fun a mem before next ↦ preserved a (List.mem_cons_of_mem item mem) before next)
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
  exact list_forIn'_preserves items initial final (fun item _ ↦ action item) invariant start
    (fun item member ↦ preserved item (List.mem_toArray.mpr member)) finished

private theorem range_forIn'_preserves {β : Type}
    (range : Std.Legacy.Range) (initial final : β)
    (action : (item : Nat) → item ∈ range → β → Except FixtureError (ForInStep β))
    (invariant : β → Prop) (start : invariant initial)
    (preserved : ∀ item member before next, invariant before →
      action item member before = .ok next → invariant next.value)
    (finished : forIn' range initial action = .ok final) : invariant final := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at finished
  exact list_forIn'_preserves _ initial final _ invariant start
    (fun item member ↦ preserved item (Std.Legacy.Range.mem_of_mem_range' member)) finished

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

/-- Every record has a 43-byte expected output. -/
private def AllExpectedWidth (records : Array GuestRecord) : Prop :=
  ∀ record ∈ records, record.expected.size = 43

/-- Every record of a successful extraction has a 43-byte expected output. -/
private theorem extractGuestRecords_width {file : String} {value : Lean.Json}
    {records : Array GuestRecord} (returned : extractGuestRecords file value = .ok records) :
    AllExpectedWidth records := by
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
      refine array_forIn_preserves _ _ records _ AllExpectedWidth (by simp [AllExpectedWidth]) ?_
        returned
      rintro ⟨testId, test⟩ _ prior step priorWidth found
      simp only [pure, Except.pure, throw] at found
      repeat first
        | contradiction
        | split at found
      simp only [Except.ok.injEq] at found
      subst step
      refine range_forIn'_preserves _ _ _ _ AllExpectedWidth priorWidth ?_ (by assumption)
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

/-- Every record of a successful text parse has a 43-byte expected output. -/
private theorem parseGuestRecords_width {file text : String} {records : Array GuestRecord}
    (returned : parseGuestRecords file text = .ok records) : AllExpectedWidth records := by
  unfold parseGuestRecords at returned
  simp only [bind, Except.bind] at returned
  split at returned
  · contradiction
  · exact extractGuestRecords_width returned

/-- The entry is an object whose two guest strings decode to the record's exact input and
expected bytes. -/
private def PairedEntryBytes (container : String) (id : FixtureId) (entry : Lean.Json)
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
    record.id = id ∧ PairedEntryBytes container id entry record := by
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

/-- The record comes from a test row of the file's object map. Its identity carries the file
label, test ID, `_info.hash` and zero-based container index, and its bytes are the decoded
paired guest fields of that entry. -/
private def RecordSource (file : String) (value : Lean.Json) (record : GuestRecord) : Prop :=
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
    PairedEntryBytes shape.container record.id entries[index] record

/-- Every record of a successful extraction has a `RecordSource` witness. -/
private theorem extractGuestRecords_source {file : String} {value : Lean.Json}
    {records : Array GuestRecord} (returned : extractGuestRecords file value = .ok records) :
    ∀ record ∈ records, RecordSource file value record := by
  unfold extractGuestRecords at returned
  simp only [bind_pure] at returned
  obtain ⟨shape, shapeObserved, returned⟩ := successful_bind returned
  obtain ⟨tests, testsObserved, returned⟩ := successful_bind returned
  let invariant := fun records : Array GuestRecord ↦
    ∀ record ∈ records, RecordSource file value record
  refine array_forIn_preserves tests.toArray #[] records _ invariant (by simp [invariant]) ?_
    returned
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

/-- Every record of a successful text parse has a `RecordSource` witness in the JSON value
that `Lean.Json.parse` returns. -/
private theorem parseGuestRecords_source {file text : String} {records : Array GuestRecord}
    (returned : parseGuestRecords file text = .ok records) :
    ∃ value, Lean.Json.parse text = .ok value ∧
      ∀ record ∈ records, RecordSource file value record := by
  unfold parseGuestRecords at returned
  cases parsed : Lean.Json.parse text with
  | error err =>
    simp only [parsed, Except.mapError, bind, Except.bind] at returned
    contradiction
  | ok value =>
    simp only [parsed, Except.mapError, bind, Except.bind] at returned
    exact ⟨value, rfl, extractGuestRecords_source returned⟩

end STFSpec.Conformance.Internal

/-! ### Extraction completeness and traversal order -/

namespace STFSpec.Conformance.Internal

private theorem list_forIn'_visits {α β : Type}
    (items : List α) (initial final : β)
    (action : (item : α) → item ∈ items → β → Except FixtureError (ForInStep β))
    (wanted : α) (included : wanted ∈ items) (condition : β → Prop)
    (kept : ∀ item member before next,
      condition before → action item member before = .ok next → condition next.value)
    (wantedSets : ∀ member before next,
      action wanted member before = .ok next → condition next.value)
    (yielded : ∀ item member before done, action item member before ≠ .ok (.done done))
    (finished : forIn' items initial action = .ok final) : condition final := by
  induction items generalizing initial with
  | nil => cases included
  | cons item rest ih =>
    rw [List.forIn'_cons] at finished
    cases observed : action item (List.mem_cons_self ..) initial with
    | error err =>
      simp only [observed, bind, Except.bind] at finished
      contradiction
    | ok next =>
      cases next with
      | done result => exact (yielded item (List.mem_cons_self ..) initial result observed).elim
      | yield result =>
        simp only [observed, bind, Except.bind] at finished
        rcases List.mem_cons.mp included with this | later
        · subst wanted
          have set := wantedSets (List.mem_cons_self ..) initial (.yield result) observed
          exact list_forIn'_preserves rest result final _ condition set
            (fun remaining member before next old seen ↦
              kept remaining (List.mem_cons_of_mem item member) before next old seen) finished
        · exact ih result _ later
            (fun remaining member before next old seen ↦
              kept remaining (List.mem_cons_of_mem item member) before next old seen)
            (fun member before next seen ↦
              wantedSets (List.mem_cons_of_mem item member) before next seen)
            (fun remaining member before done ↦
              yielded remaining (List.mem_cons_of_mem item member) before done)
            finished

private theorem array_forIn_visits {α β : Type}
    (items : Array α) (initial final : β)
    (action : α → β → Except FixtureError (ForInStep β))
    (wanted : α) (included : wanted ∈ items) (condition : β → Prop)
    (kept : ∀ item, item ∈ items → ∀ before next,
      condition before → action item before = .ok next → condition next.value)
    (wantedSets : ∀ before next, action wanted before = .ok next → condition next.value)
    (yielded : ∀ item, item ∈ items → ∀ before done, action item before ≠ .ok (.done done))
    (finished : forIn items initial action = .ok final) : condition final := by
  rcases items with ⟨items⟩
  simp only [List.forIn_toArray] at finished
  exact list_forIn'_visits items initial final (fun item _ ↦ action item) wanted
    (List.mem_toArray.mp included) condition
    (fun item member ↦ kept item (List.mem_toArray.mpr member))
    (fun _ ↦ wantedSets) (fun item member ↦ yielded item (List.mem_toArray.mpr member)) finished

private theorem ascending_range_visits {β : Type}
    (limit : Nat) (initial final : β) (wanted : Nat) (inBounds : wanted < limit)
    (action : (index : Nat) → index ∈ ([:limit] : Std.Legacy.Range) → β →
      Except FixtureError (ForInStep β))
    (condition : β → Prop)
    (kept : ∀ index member before next,
      condition before → action index member before = .ok next → condition next.value)
    (wantedSets : ∀ member before next,
      action wanted member before = .ok next → condition next.value)
    (yielded : ∀ index member before done, action index member before ≠ .ok (.done done))
    (finished : forIn' ([:limit] : Std.Legacy.Range) initial action = .ok final) :
    condition final := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at finished
  refine list_forIn'_visits _ initial final _ wanted ?_ condition ?_ ?_ ?_ finished
  · simp [List.mem_range', inBounds]
  · intro index member before next old seen
    exact kept index (Std.Legacy.Range.mem_of_mem_range' member) before next old seen
  · intro member before next seen
    exact wantedSets (Std.Legacy.Range.mem_of_mem_range' member) before next seen
  · intro index member before done
    exact yielded index (Std.Legacy.Range.mem_of_mem_range' member) before done

/-- A successful extraction contains every record with a `RecordSource` witness. Together
with `extractGuestRecords_source`, the witness characterizes membership exactly. -/
private theorem extractGuestRecords_mem_of_source {file : String} {value : Lean.Json}
    {records : Array GuestRecord} {record : GuestRecord}
    (returned : extractGuestRecords file value = .ok records)
    (source : RecordSource file value record) :
    record ∈ records := by
  obtain ⟨shape, tests, testId, test, info, rawHash, rawEntries, infoHash, entries, index,
    inBounds, shapeOk, testsOk, member, infoOk, rawHashOk, hashOk, rawEntriesOk, entriesOk, idOk,
    projected, _⟩ := source
  unfold extractGuestRecords at returned
  simp only [bind_pure, shapeOk, testsOk] at returned
  let contains := fun rows : Array GuestRecord ↦ record ∈ rows
  refine array_forIn_visits tests.toArray #[] records _ (testId, test) member contains ?_ ?_ ?_
    returned
  · rintro ⟨otherId, otherTest⟩ _ prior step priorContains seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨readInfo, infoObserved, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨readHash, rawHashObserved, seen⟩ := successful_bind seen
    obtain ⟨seenHash, infoHashObserved, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    obtain ⟨readRawEntries, rawEntriesObserved, seen⟩ := successful_bind seen
    obtain ⟨readEntries, entriesObserved, seen⟩ := successful_bind seen
    obtain ⟨accumulated, accumulatedObserved, seen⟩ := successful_bind seen
    have endStep : ForInStep.yield accumulated = step := Except.ok.inj seen
    rw [← endStep]
    change contains accumulated
    refine range_forIn'_preserves ([:readEntries.size] : Std.Legacy.Range) prior accumulated _
      contains priorContains ?_ accumulatedObserved
    intro current _ before after old observed
    obtain ⟨maybe, _, observed⟩ := successful_bind observed
    cases maybe with
    | none =>
      have equalStep : ForInStep.yield before = after := Except.ok.inj observed
      exact equalStep ▸ old
    | some found =>
      have equalStep : ForInStep.yield (before.push found) = after := Except.ok.inj observed
      rw [← equalStep]
      exact Array.mem_push.mpr (.inl old)
  · intro prior step seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨readInfo, infoObserved, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨readHash, rawHashObserved, seen⟩ := successful_bind seen
    obtain ⟨seenHash, infoHashObserved, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    obtain ⟨readRawEntries, rawEntriesObserved, seen⟩ := successful_bind seen
    obtain ⟨readEntries, entriesObserved, seen⟩ := successful_bind seen
    obtain ⟨accumulated, accumulatedObserved, seen⟩ := successful_bind seen
    have endStep : ForInStep.yield accumulated = step := Except.ok.inj seen
    rw [← endStep]
    change contains accumulated
    rw [infoOk] at infoObserved
    obtain rfl := Except.ok.inj infoObserved
    rw [rawHashOk] at rawHashObserved
    obtain rfl := Except.ok.inj rawHashObserved
    rw [hashOk] at infoHashObserved
    have sameHash := Except.ok.inj infoHashObserved
    subst seenHash
    rw [rawEntriesOk] at rawEntriesObserved
    obtain rfl := Except.ok.inj rawEntriesObserved
    rw [entriesOk] at entriesObserved
    have sameEntries := Except.ok.inj entriesObserved
    subst readEntries
    refine ascending_range_visits entries.size prior accumulated index inBounds _ contains
      ?_ ?_ ?_ accumulatedObserved
    · intro current _ before after old observed
      obtain ⟨maybe, _, observed⟩ := successful_bind observed
      cases maybe with
      | none =>
        have equalStep : ForInStep.yield before = after := Except.ok.inj observed
        exact equalStep ▸ old
      | some found =>
        have equalStep : ForInStep.yield (before.push found) = after := Except.ok.inj observed
        rw [← equalStep]
        exact Array.mem_push.mpr (.inl old)
    · intro bound before after observed
      obtain ⟨maybe, decoded, observed⟩ := successful_bind observed
      have chosen : entryRecord shape.container
          { file, testId, blockIndex := index, infoHash } entries[index] = .ok (some record) := by
        simpa only [idOk] using projected
      rw [chosen] at decoded
      have same := Except.ok.inj decoded
      subst maybe
      have equalStep : ForInStep.yield (before.push record) = after := Except.ok.inj observed
      rw [← equalStep]
      exact Array.mem_push.mpr (.inr rfl)
    · intro _ _ _ _ observed
      obtain ⟨maybe, _, observed⟩ := successful_bind observed
      cases maybe <;> cases observed
  · rintro ⟨otherId, otherTest⟩ _ prior done seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨readInfo, infoObserved, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨readHash, rawHashObserved, seen⟩ := successful_bind seen
    obtain ⟨seenHash, infoHashObserved, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    obtain ⟨readRawEntries, rawEntriesObserved, seen⟩ := successful_bind seen
    obtain ⟨readEntries, entriesObserved, seen⟩ := successful_bind seen
    obtain ⟨accumulated, accumulatedObserved, seen⟩ := successful_bind seen
    cases seen

/-- A successful text parse contains every record with a `RecordSource` witness in the
parsed JSON value. -/
private theorem parseGuestRecords_mem_of_source {file text : String} {value : Lean.Json}
    {records : Array GuestRecord} {record : GuestRecord}
    (returned : parseGuestRecords file text = .ok records)
    (parsed : Lean.Json.parse text = .ok value) (source : RecordSource file value record) :
    record ∈ records := by
  unfold parseGuestRecords at returned
  rw [parsed] at returned
  exact extractGuestRecords_mem_of_source returned source

/-- The list of pieces pairs each item, in order, with one piece that `emits` allows. -/
private inductive Pieces {α β : Type} (emits : α → List β → Prop) :
    List α → List (List β) → Prop where
  | nil : Pieces emits [] []
  | cons {item : α} {items : List α} {piece : List β} {pieces : List (List β)} :
    emits item piece → Pieces emits items pieces → Pieces emits (item :: items) (piece :: pieces)

private theorem list_forIn'_pieces {α β : Type}
    (items : List α) (initial final : Array β)
    (action : (item : α) → item ∈ items → Array β → Except FixtureError (ForInStep (Array β)))
    (emits : α → List β → Prop)
    (advance : ∀ item member before next, action item member before = .ok next →
      ∃ (piece : List β) (after : Array β), emits item piece ∧
        next = .yield after ∧ after.toList = before.toList ++ piece)
    (finished : forIn' items initial action = .ok final) :
    ∃ pieces, Pieces emits items pieces ∧ final.toList = initial.toList ++ pieces.flatten := by
  induction items generalizing initial with
  | nil =>
    simp only [List.forIn'_nil, pure, Except.pure, Except.ok.injEq] at finished
    subst final
    exact ⟨[], .nil, by simp⟩
  | cons item rest ih =>
    rw [List.forIn'_cons] at finished
    cases observed : action item (List.mem_cons_self ..) initial with
    | error err =>
      simp only [observed, bind, Except.bind] at finished
      contradiction
    | ok next =>
      obtain ⟨piece, after, out, rfl, appended⟩ :=
        advance item (List.mem_cons_self ..) initial next observed
      simp only [observed, bind, Except.bind] at finished
      obtain ⟨restPieces, matching, last⟩ := ih after _
        (fun remaining member before result received ↦
          advance remaining (List.mem_cons_of_mem item member) before result received) finished
      refine ⟨piece :: restPieces, .cons out matching, ?_⟩
      rw [last, appended, List.flatten_cons, List.append_assoc]

private theorem array_forIn_pieces {α β : Type}
    (items : Array α) (initial final : Array β)
    (action : α → Array β → Except FixtureError (ForInStep (Array β)))
    (emits : α → List β → Prop)
    (advance : ∀ item, item ∈ items → ∀ before next, action item before = .ok next →
      ∃ (piece : List β) (after : Array β), emits item piece ∧
        next = .yield after ∧ after.toList = before.toList ++ piece)
    (finished : forIn items initial action = .ok final) :
    ∃ pieces, Pieces emits items.toList pieces ∧
      final.toList = initial.toList ++ pieces.flatten := by
  rcases items with ⟨items⟩
  simp only [List.forIn_toArray] at finished
  exact list_forIn'_pieces items initial final (fun item _ ↦ action item) emits
    (fun item member ↦ advance item (List.mem_toArray.mpr member)) finished

private theorem ascending_range_pieces {β : Type}
    (limit : Nat) (initial final : Array β)
    (action : (index : Nat) → index ∈ ([:limit] : Std.Legacy.Range) → Array β →
      Except FixtureError (ForInStep (Array β)))
    (emits : Nat → List β → Prop)
    (advance : ∀ item member before next, action item member before = .ok next →
      ∃ (piece : List β) (after : Array β), emits item piece ∧
        next = .yield after ∧ after.toList = before.toList ++ piece)
    (finished : forIn' ([:limit] : Std.Legacy.Range) initial action = .ok final) :
    ∃ pieces, Pieces emits (List.range limit) pieces ∧
      final.toList = initial.toList ++ pieces.flatten := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at finished
  obtain ⟨pieces, paired, same⟩ := list_forIn'_pieces _ initial final _ emits
    (fun item member ↦ advance item (Std.Legacy.Range.mem_of_mem_range' member)) finished
  exact ⟨pieces, by simpa [List.range_eq_range'] using paired, same⟩

/-- An entry emits no record, or one record at its own index. -/
private def EntryPiece (file testId infoHash : String) (index : Nat)
    (piece : List GuestRecord) : Prop :=
  piece = [] ∨
    ∃ record, piece = [record] ∧ record.id = { file, testId, blockIndex := index, infoHash }

private theorem entry_pieces_order (file testId infoHash : String)
    {indices : List Nat} {pieces : List (List GuestRecord)}
    (chunked : Pieces (EntryPiece file testId infoHash) indices pieces) :
    (pieces.flatten.map fun record ↦ record.id.blockIndex).Sublist indices ∧
      ∀ record ∈ pieces.flatten,
        record.id.file = file ∧ record.id.testId = testId ∧ record.id.infoHash = infoHash := by
  induction chunked with
  | nil => exact ⟨.slnil, by simp⟩
  | @cons index indices piece pieces emitted later ih =>
    rcases emitted with empty | ⟨record, singleton, id⟩
    · subst piece
      exact ⟨.cons index ih.1, ih.2⟩
    · subst piece
      simp only [List.flatten_cons, List.singleton_append, List.map_cons, id]
      refine ⟨.cons_cons index ih.1, ?_⟩
      intro candidate membership
      rcases List.mem_cons.mp membership with rfl | inRest
      · simp only [id, and_self]
      · exact ih.2 candidate inRest

/-- A test row emits records that carry its file, test ID and hash, at increasing indices of
its container. -/
private def TestPiece (file : String) (shape : FixtureShape)
    (test : String × Lean.Json) (piece : List GuestRecord) : Prop :=
  ∃ (info rawHash rawEntries : Lean.Json) (infoHash : String) (entries : Array Lean.Json),
    field (file ++ ":" ++ test.1) test.2 "_info" = .ok info ∧
    field (file ++ ":" ++ test.1 ++ "._info") info "hash" = .ok rawHash ∧
    string (file ++ ":" ++ test.1 ++ "._info.hash") rawHash = .ok infoHash ∧
    field (file ++ ":" ++ test.1) test.2 shape.container = .ok rawEntries ∧
    array (file ++ ":" ++ test.1 ++ "." ++ shape.container) rawEntries = .ok entries ∧
    (piece.map fun record ↦ record.id.blockIndex).Sublist (List.range entries.size) ∧
    ∀ record ∈ piece,
      record.id.file = file ∧ record.id.testId = test.1 ∧ record.id.infoHash = infoHash

/-- A successful extraction is the concatenation of one piece per row in the raw object map's
`toArray.toList` order. -/
private theorem extractGuestRecords_traversal {file : String} {value : Lean.Json}
    {records : Array GuestRecord} (returned : extractGuestRecords file value = .ok records) :
    ∃ (shape : FixtureShape) (tests : Std.TreeMap.Raw String Lean.Json compare)
        (pieces : List (List GuestRecord)),
      fixtureShape file = .ok shape ∧ object file value = .ok tests ∧
      Pieces (TestPiece file shape) tests.toArray.toList pieces ∧
      records.toList = pieces.flatten := by
  unfold extractGuestRecords at returned
  simp only [bind_pure] at returned
  obtain ⟨shape, shapeObserved, returned⟩ := successful_bind returned
  obtain ⟨tests, testsObserved, returned⟩ := successful_bind returned
  have chunks := array_forIn_pieces tests.toArray #[] records _ (TestPiece file shape) ?_ returned
  · obtain ⟨pieces, paired, output⟩ := chunks
    exact ⟨shape, tests, pieces, shapeObserved, testsObserved, paired, output⟩
  · rintro ⟨testId, test⟩ _ prior step seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨info, infoObserved, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨rawHash, rawHashObserved, seen⟩ := successful_bind seen
    obtain ⟨infoHash, infoHashObserved, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    obtain ⟨_, _, seen⟩ := successful_bind seen
    obtain ⟨_, _, seen⟩ := successful_bind seen
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    split at seen
    · change Except.error _ = .ok _ at seen
      contradiction
    obtain ⟨rawEntries, rawEntriesObserved, seen⟩ := successful_bind seen
    obtain ⟨entries, entriesObserved, seen⟩ := successful_bind seen
    obtain ⟨accumulated, accumulatedObserved, seen⟩ := successful_bind seen
    have result : step = ForInStep.yield accumulated := (Except.ok.inj seen).symm
    have inside := ascending_range_pieces entries.size prior accumulated _
      (EntryPiece file testId infoHash) ?_ accumulatedObserved
    · obtain ⟨pieces, paired, output⟩ := inside
      obtain ⟨indices, identities⟩ := entry_pieces_order file testId infoHash paired
      exact ⟨pieces.flatten, accumulated,
        ⟨info, rawHash, rawEntries, infoHash, entries, infoObserved, rawHashObserved,
          infoHashObserved, rawEntriesObserved, entriesObserved, indices, identities⟩, result,
          output⟩
    · intro index _ before after observed
      obtain ⟨maybe, projected, observed⟩ := successful_bind observed
      cases maybe with
      | none =>
        exact ⟨[], before, .inl rfl, (Except.ok.inj observed).symm, by simp⟩
      | some record =>
        exact ⟨[record], before.push record,
          .inr ⟨record, rfl, (entryRecord_projected projected).1⟩,
          (Except.ok.inj observed).symm, by simp⟩

/-- A successful text parse is the concatenation of one piece per row in the parsed raw
object map's `toArray.toList` order. -/
private theorem parseGuestRecords_traversal {file text : String} {records : Array GuestRecord}
    (returned : parseGuestRecords file text = .ok records) :
    ∃ (value : Lean.Json) (shape : FixtureShape) (tests : Std.TreeMap.Raw String Lean.Json compare)
        (pieces : List (List GuestRecord)),
      Lean.Json.parse text = .ok value ∧ fixtureShape file = .ok shape ∧
      object file value = .ok tests ∧
      Pieces (TestPiece file shape) tests.toArray.toList pieces ∧
      records.toList = pieces.flatten := by
  unfold parseGuestRecords at returned
  cases parsed : Lean.Json.parse text with
  | error err =>
    simp only [parsed, Except.mapError, bind, Except.bind] at returned
    contradiction
  | ok value =>
    simp only [parsed, Except.mapError, bind, Except.bind] at returned
    obtain ⟨shape, tests, pieces, format, objectRead, ordered, collapsed⟩ :=
      extractGuestRecords_traversal returned
    exact ⟨value, shape, tests, pieces, rfl, format, objectRead, ordered, collapsed⟩

end STFSpec.Conformance.Internal
