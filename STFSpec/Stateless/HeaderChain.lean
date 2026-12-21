/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.HeaderRlpDecode
import STFSpec.Codec.RlpDecodeOf
import STFSpec.Hash.KeccakQuery
import STFSpec.Stateless.GuestOutcome
import STFSpec.Stateless.WireLimits

/-!
# Witness header chain

Library `EthStateless`. Decode and hash the ordered witness headers, then check
adjacency. Spec guidance: `STFSpec/informal/modules/EthStateless.md` R4 and §7.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Hash

/-- Decode one witness header wire, trying the Amsterdam dictionary first and the BPO5
dictionary only after an Amsterdam RLP error. If both fail, return both errors in that order.
EELS `src/ethereum/forks/amsterdam/stateless.py:219–227` at the pin. -/
private def decodeHeader (wire : ByteArray) : Except (RlpError × RlpError) ParentHeader :=
  match @Rlp.decodeTo Header Header.rlpDecode wire with
  | .ok header => .ok (.amsterdam header)
  | .error first =>
    match @Rlp.decodeTo PrevHeader PrevHeader.rlpDecode wire with
    | .ok header => .ok (.bpo5 header)
    | .error second => .error (first, second)

/-- Decode every wire in order. The first failure at index `i` becomes
`HeaderError.undecodable i` with both decoder errors. EELS
`src/ethereum/forks/amsterdam/stateless.py:243–245` at the pin. -/
private def decodeWires (wires : Array ByteArray) : Except HeaderError (Array ParentHeader) :=
  wires.mapIdxM fun i wire ↦
    (decodeHeader wire).mapError fun (first, second) ↦ .undecodable i first second

/-- For `1 ≤ index`, scan `remaining` adjacent pairs from `index`. Return the first index whose
header's parent hash differs from the hash at the preceding index, or `none` if every scanned
pair links. Lookups compare as `Option` values, so a missing header or hash is a mismatch
unless both are missing. EELS `src/ethereum/forks/amsterdam/stateless.py:249–251` at the
pin. -/
private def firstMismatch (headers : Array ParentHeader) (hashes : Array Hash32) :
    Nat → Nat → Option Nat
  | _, 0 => none
  | index, remaining + 1 =>
    if headers[index]?.map ParentHeader.parentHash == hashes[index - 1]? then
      firstMismatch headers hashes (index + 1) remaining
    else some index

/-- Check adjacency over all decoded headers from index 1. Report the first broken link as
`HeaderError.notContiguous`, and otherwise return the headers with their hashes. -/
private def finishHeaders (headers : Array ParentHeader) (hashes : Array Hash32) :
    Except HeaderError (Array ParentHeader × Array Hash32) :=
  match firstMismatch headers hashes 1 (headers.size - 1) with
  | some index => .error (.notContiguous index)
  | none => .ok (headers, hashes)

/-- Validate the witness header chain. Check the count, decode all wires, then hash
every original wire before checking adjacency. EELS
`src/ethereum/forks/amsterdam/stateless.py:219–252` at the pin. -/
def validateHeaders {m : Type → Type} [Monad m] [KeccakQuery m] (wires : Array ByteArray) :
    m (Except HeaderError (Array ParentHeader × Array Hash32)) :=
  if maxWitnessHeaders < wires.size then pure (.error (.tooMany wires.size))
  else
    match decodeWires wires with
    | .error failure => pure (.error failure)
    | .ok headers => do
      let hashes ← wires.mapM KeccakQuery.keccak
      pure (finishHeaders headers hashes)

/-- An accepted Amsterdam decode is the result, and the BPO5 dictionary is not consulted. -/
private theorem decodeHeader_current (wire : ByteArray) (header : Header)
    (ready : @Rlp.decodeTo Header Header.rlpDecode wire = .ok header) :
    decodeHeader wire = .ok (.amsterdam header) := by
  simp [decodeHeader, ready]

/-- After an Amsterdam decode error, an accepted BPO5 decode is the result. -/
private theorem decodeHeader_previous (wire : ByteArray) (header : PrevHeader) (first : RlpError)
    (current : @Rlp.decodeTo Header Header.rlpDecode wire = .error first)
    (ready : @Rlp.decodeTo PrevHeader PrevHeader.rlpDecode wire = .ok header) :
    decodeHeader wire = .ok (.bpo5 header) := by
  simp [decodeHeader, current, ready]

/-- If both dictionaries reject the wire, the result keeps the Amsterdam error first. -/
private theorem decodeHeader_both_failed (wire : ByteArray) (first second : RlpError)
    (current : @Rlp.decodeTo Header Header.rlpDecode wire = .error first)
    (previous : @Rlp.decodeTo PrevHeader PrevHeader.rlpDecode wire = .error second) :
    decodeHeader wire = .error (first, second) := by
  simp [decodeHeader, current, previous]

/-- More than `maxWitnessHeaders` wires are rejected before any decode or query. -/
private theorem validateHeaders_count {m : Type → Type} [Monad m] [KeccakQuery m]
    (wires : Array ByteArray) (tooMany : maxWitnessHeaders < wires.size) :
    validateHeaders (m := m) wires = pure (.error (.tooMany wires.size)) := by
  simp [validateHeaders, tooMany]

/-- Within the count bound, a decode failure is returned before any Keccak query. -/
private theorem validateHeaders_decode_failed {m : Type → Type} [Monad m] [KeccakQuery m]
    (wires : Array ByteArray) (failure : HeaderError) (limit : wires.size ≤ maxWitnessHeaders)
    (failed : decodeWires wires = .error failure) :
    validateHeaders (m := m) wires = pure (.error failure) := by
  simp [validateHeaders, Nat.not_lt_of_ge limit, failed]

/-- Within the count bound and after a complete decode, the action hashes every original wire
in order and then checks adjacency. -/
private theorem validateHeaders_decode_succeeded {m : Type → Type} [Monad m] [KeccakQuery m]
    (wires : Array ByteArray) (headers : Array ParentHeader)
    (limit : wires.size ≤ maxWitnessHeaders) (accepted : decodeWires wires = .ok headers) :
    validateHeaders (m := m) wires = (do
      let hashes ← wires.mapM KeccakQuery.keccak
      pure (finishHeaders headers hashes)) := by
  simp [validateHeaders, Nat.not_lt_of_ge limit, accepted]

/-- Under a lawful monad, an empty witness header list is accepted with no query. -/
private theorem validateHeaders_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] :
    validateHeaders (m := m) #[] = pure (.ok (#[], #[])) := by
  have emptyDecode : decodeWires #[] = .ok #[] := rfl
  simp [validateHeaders, emptyDecode, finishHeaders, firstMismatch]

/-- The scan stops at an index whose link differs. -/
private theorem firstMismatch_stops (headers : Array ParentHeader) (hashes : Array Hash32)
    (index remaining : Nat)
    (different : (headers[index]?.map ParentHeader.parentHash == hashes[index - 1]?) = false) :
    firstMismatch headers hashes index (remaining + 1) = some index := by
  simp [firstMismatch, different]

/-- The scan moves past an index whose link holds. -/
private theorem firstMismatch_advances (headers : Array ParentHeader) (hashes : Array Hash32)
    (index remaining : Nat)
    (same : (headers[index]?.map ParentHeader.parentHash == hashes[index - 1]?) = true) :
    firstMismatch headers hashes index (remaining + 1) =
      firstMismatch headers hashes (index + 1) remaining := by
  simp [firstMismatch, same]

/-- A successful indexed `mapIdxM` loop returns one value per input after the values already
accumulated. -/
private theorem indexedDecodeLength {α β ε : Type} (f : Nat → α → Except ε β)
    (input : List α) (initial : Array β) (result : List β)
    (accepted : List.mapIdxM.go f input initial = .ok result) :
    result.length = input.length + initial.size := by
  induction input generalizing initial result with
  | nil =>
    have same : initial.toList = result := Except.ok.inj accepted
    rw [← same, Array.length_toList, List.length_nil, Nat.zero_add]
  | cons wire later ih =>
    have next : (do
        let value ← f initial.size wire
        List.mapIdxM.go f later (initial.push value)) = .ok result := accepted
    cases decoded : f initial.size wire with
    | error problem =>
      simp only [decoded, bind, Except.bind, reduceCtorEq] at next
    | ok value =>
      simp only [decoded, bind, Except.bind] at next
      rw [ih _ _ next, Array.size_push, List.length_cons]
      omega

/-- A successful `decodeWires` returns one header per wire. -/
private theorem decodedHeaderCount (wires : Array ByteArray) (headers : Array ParentHeader)
    (accepted : decodeWires wires = .ok headers) : headers.size = wires.size := by
  let decode : Nat → ByteArray → Except HeaderError ParentHeader := fun index wire ↦
    (decodeHeader wire).mapError fun (first, second) ↦ .undecodable index first second
  have listed :=
    congrArg (Array.toList <$> ·) (show wires.mapIdxM decode = .ok headers from accepted)
  rw [Array.toList_mapIdxM] at listed
  have length := indexedDecodeLength decode wires.toList #[] headers.toList listed
  simpa only [Array.length_toList, Array.size_empty, Nat.add_zero] using length

/-- The scan from `start` over `remaining` pairs finds no mismatch exactly when every scanned
link holds. -/
private theorem noMismatchRange (headers : Array ParentHeader) (hashes : Array Hash32)
    (start remaining : Nat) :
    firstMismatch headers hashes start remaining = none ↔
      ∀ offset, offset < remaining →
        (headers[start + offset]?.map ParentHeader.parentHash == hashes[start + offset - 1]?) =
          true := by
  induction remaining generalizing start with
  | zero => simp [firstMismatch]
  | succ remaining ih =>
    cases first : (headers[start]?.map ParentHeader.parentHash == hashes[start - 1]?)
    · constructor
      · intro no
        simp only [firstMismatch, first, Bool.false_eq_true, ite_false, reduceCtorEq] at no
      · intro all
        have zero := all 0 (Nat.zero_lt_succ _)
        simp only [Nat.add_zero, first, Bool.false_eq_true] at zero
    · rw [firstMismatch_advances headers hashes start remaining first, ih]
      constructor
      · intro later offset bound
        cases offset with
        | zero => simpa only [Nat.add_zero] using first
        | succ offset =>
          have next := later offset (Nat.lt_of_succ_lt_succ bound)
          have same : start + 1 + offset = start + (offset + 1) := by omega
          simpa only [same] using next
      · intro all offset bound
        have next := all (offset + 1) (Nat.succ_lt_succ bound)
        have same : start + (offset + 1) = start + 1 + offset := by omega
        simpa only [same] using next

/-- `finishHeaders` succeeds exactly with the given headers and hashes when every header after
the first names the hash at the preceding index as its parent. -/
private theorem finishHeaders_graph (headers : Array ParentHeader) (hashes : Array Hash32)
    (result : Array ParentHeader × Array Hash32) :
    finishHeaders headers hashes = .ok result ↔
      result = (headers, hashes) ∧ ∀ index, 0 < index → index < headers.size →
        headers[index]?.map ParentHeader.parentHash = hashes[index - 1]? := by
  have noMismatch :
      firstMismatch headers hashes 1 (headers.size - 1) = none ↔
        ∀ index, 0 < index → index < headers.size →
          headers[index]?.map ParentHeader.parentHash = hashes[index - 1]? := by
    rw [noMismatchRange]
    constructor
    · intro all index positive within
      obtain matched := all (index - 1) (by omega)
      have same : 1 + (index - 1) = index := by omega
      exact beq_iff_eq.mp (by simpa only [same] using matched)
    · intro all offset within
      exact beq_iff_eq.mpr (all (1 + offset) (by omega) (by omega))
  unfold finishHeaders
  cases found : firstMismatch headers hashes 1 (headers.size - 1) with
  | none =>
    constructor
    · intro accepted
      exact ⟨(Except.ok.inj accepted).symm, noMismatch.mp found⟩
    · rintro ⟨rfl, _⟩
      rfl
  | some index =>
    constructor
    · intro accepted
      cases accepted
    · rintro ⟨_, links⟩
      have impossible := noMismatch.mpr links
      rw [found] at impossible
      cases impossible

/-- At `Id`, `validateHeaders` accepts with `headers` and `hashes` exactly when the count is
within `maxWitnessHeaders`, every wire decodes to `headers`, `hashes` are the Keccak hashes of
the original wires and every adjacent link holds. -/
private theorem validateHeaders_id_graph (wires : Array ByteArray)
    (headers : Array ParentHeader) (hashes : Array Hash32) :
    validateHeaders (m := Id) wires = .ok (headers, hashes) ↔
      wires.size ≤ maxWitnessHeaders ∧ decodeWires wires = .ok headers ∧
      hashes = wires.map (KeccakQuery.keccak (m := Id)) ∧
      ∀ index, 0 < index → index < headers.size →
        headers[index]?.map ParentHeader.parentHash = hashes[index - 1]? := by
  by_cases count : wires.size ≤ maxWitnessHeaders
  · cases decoded : decodeWires wires with
    | error failure => simp [validateHeaders_decode_failed wires failure count decoded]
    | ok reached =>
      rw [validateHeaders_decode_succeeded wires reached count decoded]
      have hashAction : wires.mapM (KeccakQuery.keccak (m := Id)) =
          wires.map (KeccakQuery.keccak (m := Id)) := by
        apply Array.toList_inj.mp
        change Id.run (Array.toList <$> wires.mapM (KeccakQuery.keccak (m := Id))) = _
        rw [Array.toList_mapM]
        simpa only [Array.toList_map, Id.run] using
          (List.idRun_mapM (l := wires.toList) (f := KeccakQuery.keccak (m := Id)))
      change finishHeaders reached (wires.mapM (KeccakQuery.keccak (m := Id))) = _ ↔ _
      rw [hashAction, finishHeaders_graph]
      simp only [count, true_and, Except.ok.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, links⟩
        exact ⟨rfl, rfl, links⟩
      · rintro ⟨rfl, rfl, links⟩
        exact ⟨⟨rfl, rfl⟩, links⟩
  · simp [validateHeaders_count wires (Nat.lt_of_not_ge count), count]

/-- At `Id`, an accepted result has one header and one hash per wire. -/
private theorem validateHeaders_id_sizes (wires : Array ByteArray) (headers : Array ParentHeader)
    (hashes : Array Hash32) (validated : validateHeaders (m := Id) wires = .ok (headers, hashes)) :
    headers.size = wires.size ∧ hashes.size = wires.size := by
  obtain ⟨_, decoded, rfl, _⟩ := (validateHeaders_id_graph wires headers hashes).mp validated
  exact ⟨decodedHeaderCount wires headers decoded, Array.size_map⟩

end STFSpec.Stateless
