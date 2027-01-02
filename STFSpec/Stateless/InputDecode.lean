/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Stateless.InputSsz
import STFSpec.Stateless.SchemaIdentifiers
import STFSpec.Stateless.WireLimits
import Init.Data.List.FinRange
import STFSpec.Codec.SszEncode
import STFSpec.Codec.SszSchema
import STFSpec.Codec.SszModel
import STFSpec.Codec.SszCountRecoverable
import STFSpec.Codec.SszFixedSize
import STFSpec.Codec.SszRootable

/-!
# Stateless input decoding

Library `EthStateless`. The selected Amsterdam schema reads typed inputs and
preserves the outer schema diagnostics. Spec guidance: `EthStateless` §§2/3/5/7.
-/

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private def offsetAt (body : Bytes) (i : Nat) : Nat :=
  Uint.ofLeBytes (body.extract (4 * i) (4 * i + 4))

private def laterOffsets (body : Bytes) (headSize : Nat) : List Nat :=
  (List.range (headSize / 4 - 1)).map (fun i => offsetAt body (i + 1))

private def readSlices (body : Bytes) (start : Nat) : List Nat → Option (List Bytes)
  | [] => if start ≤ body.size then some [body.extract start body.size] else none
  | next :: remaining =>
      if start ≤ next then (readSlices body next remaining).map (body.extract start next :: ·)
      else none

private def collectExtents (size start : Nat) (remaining : List Nat)
    (reversed : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  match remaining with
  | [] =>
      if start ≤ size then some ((start, size) :: reversed).reverse else none
  | stop :: rest =>
      if start ≤ stop then collectExtents size stop rest ((start, stop) :: reversed)
      else none

private def sliceExtent (body : Bytes) (extent : Nat × Nat) : Bytes :=
  body.extract extent.1 extent.2

private def readSlicesTail (body : Bytes) (start : Nat) (remaining : List Nat) :
    Option (List Bytes) :=
  (collectExtents body.size start remaining []).map (List.map (sliceExtent body))

private theorem collectExtents_model (body : Bytes) (start : Nat) (remaining : List Nat)
    (reversed : List (Nat × Nat)) :
    (collectExtents body.size start remaining reversed).map (List.map (sliceExtent body)) =
      (readSlices body start remaining).map (fun parts => reversed.reverse.map (sliceExtent body) ++ parts) := by
  induction remaining generalizing start reversed with
  | nil =>
    by_cases h : start ≤ body.size
    · simp [collectExtents, readSlices, h, sliceExtent]
    · simp [collectExtents, readSlices, h]
  | cons stop rest ih =>
    by_cases h : start ≤ stop
    · simp only [collectExtents, readSlices, h, ite_true]
      rw [ih stop ((start, stop) :: reversed)]
      cases readSlices body stop rest <;>
        simp [sliceExtent, List.reverse_cons, List.map_append, List.append_assoc]
    · simp [collectExtents, readSlices, h]

private theorem readSlicesTail_eq (body : Bytes) (start : Nat) (remaining : List Nat) :
    readSlicesTail body start remaining = readSlices body start remaining := by
  rw [readSlicesTail, collectExtents_model]
  cases readSlices body start remaining <;> rfl

private def readFrame (body : Bytes) : Except SszError (List Bytes) :=
  if body.size = 0 then .ok []
  else
    let first := offsetAt body 0
    if first < 4 ∨ first % 4 ≠ 0 ∨ body.size < first then .error .offset
    else
      match readSlicesTail body first (laterOffsets body first) with
      | none => .error .offset
      | some pieces => .ok pieces

private abbrev payloadSchema := ExecutionPayload.instSszSchema

private def uintAt (body : Bytes) (start width : Nat) : Nat :=
  Uint.ofLeBytes (body.extract start (start + width))

private def readBytes (body : Bytes) (start width : Nat) : SszValue :=
  .bytes (body.extract start (start + width)).toByteArray

private def readUint (body : Bytes) (start width : Nat) : SszValue := .uint (uintAt body start width)

private structure PayloadTails where
  extraData : Bytes
  transactions : Bytes
  withdrawals : Bytes
  blockAccessList : Bytes

private def readTails (body : Bytes) : Option PayloadTails :=
  let e := uintAt body 436 4
  let t := uintAt body 504 4
  let w := uintAt body 508 4
  let a := uintAt body 528 4
  if 540 ≤ body.size ∧ e = 540 ∧ e ≤ t ∧ t ≤ w ∧ w ≤ a ∧ a ≤ body.size then
    some ⟨body.extract 540 t, body.extract t w, body.extract w a, body.extract a body.size⟩
  else none

private def withdrawalModel (body : Bytes) (start : Nat) : SszValue :=
  .container [readUint body start 8, readUint body (start + 8) 8, readBytes body (start + 16) 20,
    readUint body (start + 36) 8]

private def withdrawalModels (body : Bytes) : List SszValue :=
  (List.range (body.size / 44)).map (fun i => withdrawalModel body (44 * i))

private def payloadModel (body : Bytes) (tails : PayloadTails) (transactions : List Bytes)
    (withdrawals : List SszValue) : SszValue :=
  .container [readBytes body 0 32, readBytes body 32 20, readBytes body 52 32, readBytes body 84 32,
    readBytes body 116 256, readBytes body 372 32, readUint body 404 8, readUint body 412 8,
    readUint body 420 8, readUint body 428 8, .bytes tails.extraData.toByteArray,
    readUint body 440 32, readBytes body 472 32,
    .list (transactions.map (fun b => .bytes b.toByteArray)), .list withdrawals,
    readUint body 512 8, readUint body 520 8, .bytes tails.blockAccessList.toByteArray,
    readUint body 532 8]

private def readModel (body : Bytes) : Option SszValue := do
  let tails ← readTails body
  if tails.extraData.size ≤ maxExtraDataBytes ∧ tails.withdrawals.size % 44 = 0 then
    let transactions ← (readFrame tails.transactions).toOption
    pure (payloadModel body tails transactions (withdrawalModels tails.withdrawals))
  else none

private def readPayload (body : Bytes) : Option ExecutionPayload :=
  (readModel body).bind payloadSchema.ofValue?

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.InputFrame

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private def requestStart (body : Bytes) : Nat := Uint.ofLeBytes (body.extract 0 4)
private def witnessStart (body : Bytes) : Nat := Uint.ofLeBytes (body.extract 4 8)
private def chainId (body : Bytes) : Nat := Uint.ofLeBytes (body.extract 8 16)

private def readFrame (body : Bytes) : Except SszError (Bytes × Bytes × U64) :=
  if body.size < 16 then .error .length
  else if requestStart body ≠ 16 then .error .offset
  else if witnessStart body < 16 ∨ body.size < witnessStart body then .error .offset
  else .ok (body.extract 16 (witnessStart body), body.extract (witnessStart body) body.size,
    U64.ofNat (chainId body))

end STFSpec.Stateless.Decoder.InputFrame

namespace STFSpec.Stateless.Decoder.RequestFrame

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private def offset (body : Bytes) (position : Nat) : Nat :=
  Uint.ofLeBytes (body.extract position (position + 4))

private theorem fixedHash_isSome (bytes : Bytes) (width : bytes.size = 32) :
    (Hash32.ofBytes? bytes).isSome := by
  cases h : Hash32.ofBytes? bytes with
  | none => exact False.elim ((Hash32.ofBytes?_eq_none_iff.mp h) width)
  | some hash => rfl

private def fixedHash (bytes : Bytes) (width : bytes.size = 32) : Hash32 :=
  (Hash32.ofBytes? bytes).get (fixedHash_isSome bytes width)

private theorem fixedHashSlice_width (body : Bytes) (position : Nat)
    (bound : position + 32 ≤ body.size) : (body.extract position (position + 32)).size = 32 := by
  rw [Bytes.size_extract, Nat.min_eq_left bound]
  omega

private def hashChunks (body : Bytes) : List Hash32 :=
  (List.finRange (body.size / 32)).map fun i =>
    fixedHash (body.extract (32 * i.val) (32 * i.val + 32))
      (fixedHashSlice_width body (32 * i.val) (by have hi := i.isLt; omega))

private structure RequestSlices where
  payload : Bytes
  hashes : List Hash32
  parent : Hash32
  requests : Bytes

private def readFrame (body : Bytes) : Except SszError RequestSlices :=
  if head : 44 ≤ body.size then
    let startPayload := offset body 0
    let startHashes := offset body 4
    let startRequests := offset body 40
    if startPayload = 44 ∧ startPayload ≤ startHashes ∧
        startHashes ≤ startRequests ∧ startRequests ≤ body.size then
      let hashBody := body.extract startHashes startRequests
      if hashBody.size % 32 = 0 then
        .ok ⟨body.extract startPayload startHashes, hashChunks hashBody,
          fixedHash (body.extract 8 40) (fixedHashSlice_width body 8 (by omega)),
          body.extract startRequests body.size⟩
      else .error .length
    else .error .offset
  else .error .length

end STFSpec.Stateless.Decoder.RequestFrame

namespace STFSpec.Stateless.Decoder.ExecutionRequests

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private abbrev aggregate := ExecutionRequests.instSszSchema
private abbrev deposit := DepositRequest.instSszSchema.type
private abbrev withdrawal := WithdrawalRequest.instSszSchema.type
private abbrev consolidation := ConsolidationRequest.instSszSchema.type
private abbrev builderDeposit := BuilderDepositRequest.instSszSchema.type
private abbrev builderExit := BuilderExitRequest.instSszSchema.type

private def width (t : SszType) : Nat := t.fixedSize?.getD 0

private def byteNat (b : ByteArray) (i : Nat) : Nat :=
  (b[i]?.getD 0).toNat

private def word4 (b : ByteArray) (i : Nat) : Nat :=
  byteNat b i + 256 * byteNat b (i + 1) + 65536 * byteNat b (i + 2) +
    16777216 * byteNat b (i + 3)

private def word8 (b : ByteArray) (i : Nat) : Nat :=
  word4 b i + 4294967296 * word4 b (i + 4)

private structure Starts where
  deposits : Nat
  withdrawals : Nat
  consolidations : Nat
  builderDeposits : Nat
  builderExits : Nat

private def readStarts (b : ByteArray) : Starts :=
  ⟨word4 b 0, word4 b 4, word4 b 8, word4 b 12, word4 b 16⟩

private def ordered (b : ByteArray) (s : Starts) : Prop :=
  20 ≤ b.size ∧ s.deposits = 20 ∧
    s.deposits ≤ s.withdrawals ∧ s.withdrawals ≤ s.consolidations ∧
    s.consolidations ≤ s.builderDeposits ∧ s.builderDeposits ≤ s.builderExits ∧
    s.builderExits ≤ b.size

private def divisible (b : ByteArray) (s : Starts) : Prop :=
  (s.withdrawals - s.deposits) % width deposit = 0 ∧
  (s.consolidations - s.withdrawals) % width withdrawal = 0 ∧
  (s.builderDeposits - s.consolidations) % width consolidation = 0 ∧
  (s.builderExits - s.builderDeposits) % width builderDeposit = 0 ∧
  (b.size - s.builderExits) % width builderExit = 0

private def layoutFits (b : ByteArray) (s : Starts) : Prop := ordered b s ∧ divisible b s

private instance (b : ByteArray) (s : Starts) : Decidable (layoutFits b s) := by
  unfold layoutFits ordered divisible
  infer_instance

private def fieldsAt (b : ByteArray) : List SszType → Nat → Option (List SszValue)
  | [], _ => some []
  | .byteVector n :: fs, start => do
      let rest ← fieldsAt b fs (start + n)
      pure (.bytes (b.extract start (start + n)) :: rest)
  | .uint 8 :: fs, start => do
      let rest ← fieldsAt b fs (start + 8)
      pure (.uint (word8 b start) :: rest)
  | _, _ => none

private def itemsAt (b : ByteArray) (t : SszType) (start stop : Nat) : Option SszValue :=
  match t with
  | .container fs =>
      let itemWidth := width t
      let count := (stop - start) / itemWidth
      .list <$> (List.range count).mapM (fun i =>
        .container <$> fieldsAt b fs (start + itemWidth * i))
  | _ => none

private def valuesAt (b : ByteArray) (s : Starts) : Option SszValue := do
  let d ← itemsAt b deposit s.deposits s.withdrawals
  let w ← itemsAt b withdrawal s.withdrawals s.consolidations
  let c ← itemsAt b consolidation s.consolidations s.builderDeposits
  let bd ← itemsAt b builderDeposit s.builderDeposits s.builderExits
  let be ← itemsAt b builderExit s.builderExits b.size
  pure (.container [d, w, c, bd, be])

private def decode (b : ByteArray) : Option ExecutionRequests :=
  let s := readStarts b
  if layoutFits b s then (valuesAt b s).bind aggregate.ofValue?
  else none

end STFSpec.Stateless.Decoder.ExecutionRequests

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private structure WitnessLists where
  state : List Bytes
  codes : List Bytes
  headers : List Bytes

private def readWitnessLists (body : Bytes) : Except SszError WitnessLists := do
  if body.size < 12 then throw .length
  let stateStart := offsetAt body 0
  let codeStart := offsetAt body 1
  let headerStart := offsetAt body 2
  if stateStart ≠ 12 ∨ codeStart < stateStart ∨ headerStart < codeStart ∨ body.size < headerStart then
    throw .offset
  let state ← readFrame (body.extract stateStart codeStart)
  let codes ← readFrame (body.extract codeStart headerStart)
  let headers ← readFrame (body.extract headerStart body.size)
  pure ⟨state, codes, headers⟩

private def witnessOfLists (fields : WitnessLists) : ExecutionWitness :=
  ⟨(fields.state.map Bytes.toByteArray).toArray, (fields.codes.map Bytes.toByteArray).toArray,
    (fields.headers.map Bytes.toByteArray).toArray⟩

private def bounded (limit : Nat) (parts : List Bytes) : Bool :=
  parts.all (fun b => decide (b.size ≤ limit))

private def limitsHold (fields : WitnessLists) : Bool :=
  bounded maxBytesPerWitnessNode fields.state && bounded maxBytesPerCode fields.codes &&
    decide (fields.headers.length ≤ maxWitnessHeaders) && bounded maxBytesPerHeader fields.headers

private def decodeWitnessBody (body : Bytes) : Except SszError ExecutionWitness :=
  match readWitnessLists body with
  | .error error => .error error
  | .ok fields => if limitsHold fields then .ok (witnessOfLists fields) else .error .limit

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private def decodeRequest (body : Bytes) : Except SszError NewPayloadRequest := do
  let frame ← STFSpec.Stateless.Decoder.RequestFrame.readFrame body
  let some payload := STFSpec.Stateless.Decoder.VariableList.readPayload frame.payload | throw .shape
  let some requests := STFSpec.Stateless.Decoder.ExecutionRequests.decode frame.requests.toByteArray | throw .shape
  return ⟨payload, frame.hashes.toArray, frame.parent, requests⟩

private def decodeBody (body : Bytes) : Except SszError StatelessInput := do
  let (requestSlice, witnessSlice, chainId) ← STFSpec.Stateless.Decoder.InputFrame.readFrame body
  let request ← decodeRequest requestSlice
  let witness ← STFSpec.Stateless.Decoder.VariableList.decodeWitnessBody witnessSlice
  return ⟨request, witness, chainId⟩

end STFSpec.Stateless.Decoder

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Codec

/-- Diagnostic at the stateless input boundary (O1). -/
inductive DecodeError where
  /-- The complete schema identifier is missing. -/
  | missingSchemaId
  /-- The observed big-endian identifier is unsupported. -/
  | unsupportedSchema (id : UInt16)
  /-- The selected schema body fails SSZ decoding. -/
  | ssz (e : SszError)

private def readSchemaId (prefixBytes : Bytes) : UInt16 :=
  UInt16.ofNat (Uint.ofBeBytes prefixBytes)

private theorem readSchemaId_exact (prefixBytes : Bytes) (complete : prefixBytes.size = schemaIdSize) :
    (readSchemaId prefixBytes).toNat = Uint.ofBeBytes prefixBytes := by
  apply UInt16.toNat_ofNat_of_lt'
  have fit := Uint.ofBeBytes_lt prefixBytes
  rw [complete] at fit
  exact fit

/-- Deserialize a complete schema-prefixed stateless input. EELS
`src/ethereum/forks/amsterdam/stateless_guest.py:26–38`. -/
def deserializeStatelessInput (wire : ByteArray) : Except DecodeError StatelessInput := do
  let input := Bytes.ofByteArray wire
  if input.size < schemaIdSize then throw .missingSchemaId
  let id := readSchemaId (input.extract 0 schemaIdSize)
  if id != schemaId then throw (.unsupportedSchema id)
  (Decoder.decodeBody (input.extract schemaIdSize input.size)).mapError DecodeError.ssz

end STFSpec.Stateless

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace STFSpec.Stateless.Decoder.RequestFrame

open STFSpec.Base STFSpec.Codec

private theorem fixedHash_bytes (bytes : Bytes) (width : bytes.size = 32) :
    (fixedHash bytes width).toBytes = bytes :=
  (Hash32.ofBytes?_eq_some_iff.mp (Option.eq_some_of_isSome (fixedHash_isSome bytes width))).2

private theorem hashChunks_count (body : Bytes) :
    (hashChunks body).length = body.size / 32 := by
  simp [hashChunks]

private theorem hashChunks_bytes (body : Bytes) :
    (hashChunks body).map Hash32.toBytes =
      (List.finRange (body.size / 32)).map
        (fun i => body.extract (32 * i.val) (32 * i.val + 32)) := by
  simp only [hashChunks, List.map_map, Function.comp_def, fixedHash_bytes]

private theorem readFrame_exact (body : Bytes) (slices : RequestSlices) :
    let startPayload := offset body 0
    let startHashes := offset body 4
    let startRequests := offset body 40
    let hashBody := body.extract startHashes startRequests
    readFrame body = .ok slices ↔
      44 ≤ body.size ∧ startPayload = 44 ∧ startPayload ≤ startHashes ∧
      startHashes ≤ startRequests ∧ startRequests ≤ body.size ∧ hashBody.size % 32 = 0 ∧
      slices.payload = body.extract startPayload startHashes ∧ slices.hashes = hashChunks hashBody ∧
      slices.parent.toBytes = body.extract 8 40 ∧ slices.requests = body.extract startRequests body.size := by
  unfold readFrame
  dsimp only
  split
  · next head =>
    split
    · next positions =>
      rcases positions with ⟨first, hashes, requests, last⟩
      split
      · next alignment =>
        have newLower : 44 ≤ offset body 4 := first ▸ hashes
        simp only [head, first, newLower, requests, last, alignment, true_and, Except.ok.injEq]
        constructor
        · intro accepted
          subst slices
          exact ⟨rfl, rfl, fixedHash_bytes (body.extract 8 40) (fixedHashSlice_width body 8 (by omega)), rfl⟩
        · intro accepted
          cases slices with
          | mk payload observedHashes parent observedRequests =>
            obtain ⟨hp, hh, hr, hrequests⟩ := accepted
            simp only [RequestSlices.mk.injEq]
            exact ⟨hp.symm, hh.symm, Hash32.toBytes_inj.mp ((fixedHash_bytes _ _).trans hr.symm),
              hrequests.symm⟩
      · next alignment => simp [alignment]
    · next invalid =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, first, hashes, requests, last, _⟩
      exact invalid ⟨first, hashes, requests, last⟩
  · next head => simp [head]

end STFSpec.Stateless.Decoder.RequestFrame

namespace STFSpec.Stateless.Decoder.RequestModel

open STFSpec.Stateless STFSpec.Base STFSpec.Codec

private theorem bytes_ext {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

private def digits (n : Nat) : List UInt8 :=
  (List.range 8).map (fun i ↦ UInt8.ofNat ((n / 256 ^ i) % 256))

private theorem byte_supported {n : Nat} (x : FixedBytes n) :
    Ssz.Serializable (.byteVector n) (.bytes x.toBytes.toByteArray) :=
  (Ssz.serializable_iff _ _).mpr (by
    change x.toBytes.toByteArray.size = n
    rw [Bytes.size_toByteArray, FixedBytes.size_toBytes])

private theorem address_supported (x : Address) :
    Ssz.Serializable (.byteVector 20) (.bytes x.toBytes.toByteArray) :=
  (Ssz.serializable_iff _ _).mpr (by
    change x.toBytes.toByteArray.size = 20
    rw [Bytes.size_toByteArray, Address.size_toBytes])

private theorem uint_supported (x : U64) : Ssz.Serializable (.uint 8) (.uint x.toNat) :=
  (Ssz.serializable_iff _ _).mpr ⟨by omega, U64.toNat_lt x⟩

private theorem fixed_vector (n : Nat) : SszType.fixedSize? (.byteVector n) = some n :=
  SszType.fixedSize?_eq _

private theorem fixed_uint : SszType.fixedSize? (.uint 8) = some 8 := SszType.fixedSize?_eq _

private theorem uint_bytes (n : Nat) (h : Ssz.Serializable (.uint 8) (.uint n)) :
    Ssz.encode (.uint 8) (.uint n) h = (digits n).toByteArray := by
  apply bytes_ext
  simpa only [List.toList_data_toByteArray, digits] using Ssz.encode_eq (.uint 8) (.uint n) h

private theorem fixed_fold (ps : List (SszType × SszValue)) (lengths : List Nat)
    (state : Nat × List Nat)
    (hf : ∀ p ∈ ps, ∃ n, p.1.fixedSize? = some n) :
    (ps.zip lengths).foldl (fun (s : Nat × List Nat) q ↦
      match q.1.1.fixedSize? with
      | some _ => s
      | none => (s.1 + q.2, s.2 ++ [s.1])) state = state := by
  induction ps generalizing lengths state with
  | nil => rfl
  | cons p ps ih =>
    cases lengths with
    | nil => rfl
    | cons l ls =>
      obtain ⟨n, hn⟩ := hf p (by simp)
      simp only [List.zip_cons_cons, List.foldl_cons, hn]
      exact ih ls state (fun p hp ↦ hf p (by simp [hp]))

private theorem fixed_container_supported (fs : List SszType) (xs : List SszValue)
    (hl : fs.length = xs.length)
    (hs : ∀ p ∈ fs.zip xs, Ssz.Serializable p.1 p.2)
    (hf : ∀ f ∈ fs, ∃ n, f.fixedSize? = some n) :
    Ssz.Serializable (.container fs) (.container xs) := by
  apply (Ssz.serializable_iff (.container fs) (.container xs)).mpr
  refine ⟨hl, hs, ?_⟩
  have hfixed : ∀ p ∈ fs.zip xs, ∃ n, p.1.fixedSize? = some n :=
    fun p hp ↦ hf p.1 (List.of_mem_zip hp).1
  dsimp only
  change ∀ o ∈ (((fs.zip xs).zip _).foldl (fun (s : Nat × List Nat) q ↦
    match q.1.1.fixedSize? with
    | some _ => s
    | none => (s.1 + q.2, s.2 ++ [s.1])) (_, ([] : List Nat))).2, o < 2 ^ 32
  rw [fixed_fold (hf := hfixed)]
  simp only [List.not_mem_nil, false_implies, implies_true]

private theorem fixed_wire_fold (ps : List (SszType × SszValue)) (bs : List ByteArray)
    (state : Nat × List UInt8 × List UInt8) (hl : ps.length = bs.length)
    (hf : ∀ p ∈ ps, ∃ n, p.1.fixedSize? = some n) :
    let r := (ps.zip bs).foldl (fun (s : Nat × List UInt8 × List UInt8) q ↦
      match q.1.1.fixedSize? with
      | some _ => (s.1, s.2.1 ++ q.2.data.toList, s.2.2)
      | none => (s.1 + q.2.size, s.2.1 ++
        ((List.range 4).map (fun i ↦ UInt8.ofNat ((s.1 / 256 ^ i) % 256))), s.2.2 ++
        q.2.data.toList)) state
    r.2.1 ++ r.2.2 = state.2.1 ++ (bs.map (fun b ↦ b.data.toList)).flatten ++ state.2.2 := by
  induction ps generalizing bs state with
  | nil =>
    cases bs with
    | nil => simp
    | cons b bs => simp at hl
  | cons p ps ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      obtain ⟨n, hn⟩ := hf p (by simp)
      simp only [List.zip_cons_cons, List.foldl_cons, hn]
      rw [ih bs _ (by simpa using hl) (fun p hp ↦ hf p (by simp [hp]))]
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]

private theorem fixed_container_wire (fs : List SszType) (xs : List SszValue)
    (h : Ssz.Serializable (.container fs) (.container xs)) (bs : List ByteArray)
    (hb : (fs.zip xs).length = bs.length ∧ ∀ q ∈ (fs.zip xs).zip bs,
      ∀ hc : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 hc = q.2)
    (hf : ∀ f ∈ fs, ∃ n, f.fixedSize? = some n) :
    (Ssz.encode (.container fs) (.container xs) h).data.toList =
      (bs.map (fun b ↦ b.data.toList)).flatten := by
  have he := Ssz.encode_eq (.container fs) (.container xs) h bs hb
  have hfixed : ∀ p ∈ fs.zip xs, ∃ n, p.1.fixedSize? = some n :=
    fun p hp ↦ hf p.1 (List.of_mem_zip hp).1
  dsimp only at he
  change (Ssz.encode (.container fs) (.container xs) h).data.toList =
    (let r := ((fs.zip xs).zip bs).foldl
      (fun (s : Nat × List UInt8 × List UInt8) q ↦
        match q.1.1.fixedSize? with
        | some _ => (s.1, s.2.1 ++ q.2.data.toList, s.2.2)
        | none => (s.1 + q.2.size, s.2.1 ++
          ((List.range 4).map (fun i ↦ UInt8.ofNat ((s.1 / 256 ^ i) % 256))), s.2.2 ++
          q.2.data.toList))
      (_, [], [])
    r.2.1 ++ r.2.2) at he
  rw [fixed_wire_fold (hl := hb.1) (hf := hfixed)] at he
  simpa only [List.nil_append, List.append_nil] using he

namespace DepositRequest

private abbrev schema : SszSchema DepositRequest := STFSpec.Stateless.DepositRequest.instSszSchema

private theorem fields_fixed : ∀ f ∈ ([.byteVector 48, .byteVector 32, .uint 8, .byteVector 96,
  .uint 8] : List SszType),
    ∃ n, f.fixedSize? = some n := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨48, fixed_vector 48⟩
  · exact ⟨32, fixed_vector 32⟩
  · exact ⟨8, fixed_uint⟩
  · exact ⟨96, fixed_vector 96⟩
  · exact ⟨8, fixed_uint⟩

private theorem supported (a : DepositRequest) :
    Ssz.Serializable schema.type (schema.toValue a) := by
  dsimp only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.DepositRequest.instSszSchema]
  apply fixed_container_supported
  · rfl
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, false_implies, implies_true, and_true]
    exact ⟨byte_supported a.pubkey, byte_supported a.withdrawalCredentials,
      uint_supported a.amount, byte_supported a.signature, uint_supported a.index⟩
  · exact fields_fixed

private theorem whole_wire (a : DepositRequest) :
    (SszSchema.encodeBytes (s := schema) a (supported a)).data.toList =
      a.pubkey.toBytes.toList ++ a.withdrawalCredentials.toBytes.toList ++
        digits a.amount.toNat ++ a.signature.toBytes.toList ++ digits a.index.toNat := by
  rw [SszSchema.encodeBytes_eq (s := schema)]
  let bs := [a.pubkey.toBytes.toByteArray, a.withdrawalCredentials.toBytes.toByteArray,
    (digits a.amount.toNat).toByteArray, a.signature.toBytes.toByteArray,
    (digits a.index.toNat).toByteArray]
  have hb : ∀ q ∈ ([.byteVector 48, .byteVector 32, .uint 8, .byteVector 96,
    .uint 8] : List SszType).zip
      [(.bytes a.pubkey.toBytes.toByteArray : SszValue),
        .bytes a.withdrawalCredentials.toBytes.toByteArray, .uint a.amount.toNat,
        .bytes a.signature.toBytes.toByteArray, .uint a.index.toNat] |>.zip bs,
      ∀ h : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 h = q.2 := by
    simp only [bs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, forall_eq_or_imp, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 48) (.bytes a.pubkey.toBytes.toByteArray) h)
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 32)
        (.bytes a.withdrawalCredentials.toBytes.toByteArray) h)
    · intro h
      exact uint_bytes a.amount.toNat h
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 96) (.bytes a.signature.toBytes.toByteArray) h)
    · intro h
      exact uint_bytes a.index.toNat h
  have he := fixed_container_wire
    [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96, .uint 8]
    [(.bytes a.pubkey.toBytes.toByteArray : SszValue),
      .bytes a.withdrawalCredentials.toBytes.toByteArray, .uint a.amount.toNat,
      .bytes a.signature.toBytes.toByteArray, .uint a.index.toNat]
    (supported a) bs ⟨rfl, hb⟩ fields_fixed
  simpa only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.DepositRequest.instSszSchema, bs, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.toList_data_toByteArray,
    Bytes.toList_toByteArray, List.nil_append, List.append_nil, List.append_assoc] using he

private theorem fixed_size : schema.type.fixedSize? = some 192 := by
  dsimp only [schema, SszSchema.type, STFSpec.Stateless.DepositRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _), SszType.fixedSize?_eq (.byteVector _),
    SszType.fixedSize?_eq (.uint _)]

private def wire (a : DepositRequest) : ByteArray :=
  (a.pubkey.toBytes.toList ++ a.withdrawalCredentials.toBytes.toList ++
        digits a.amount.toNat ++ a.signature.toBytes.toList ++ digits a.index.toNat).toByteArray

private theorem encoded (a : DepositRequest)
    (h : Ssz.Serializable schema.type (schema.toValue a)) :
    Ssz.encode schema.type (schema.toValue a) h = wire a := by
  apply bytes_ext
  have he := whole_wire a
  rw [SszSchema.encodeBytes_eq (s := schema)] at he
  simpa only [wire, List.toList_data_toByteArray] using he

end DepositRequest

namespace WithdrawalRequest

private abbrev schema : SszSchema WithdrawalRequest :=
  STFSpec.Stateless.WithdrawalRequest.instSszSchema

private theorem fields_fixed : ∀ f ∈ ([.byteVector 20, .byteVector 48, .uint 8] : List SszType),
    ∃ n, f.fixedSize? = some n := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨20, fixed_vector 20⟩
  · exact ⟨48, fixed_vector 48⟩
  · exact ⟨8, fixed_uint⟩

private theorem supported (a : WithdrawalRequest) :
    Ssz.Serializable schema.type (schema.toValue a) := by
  dsimp only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.WithdrawalRequest.instSszSchema]
  apply fixed_container_supported
  · rfl
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, false_implies, implies_true, and_true]
    exact ⟨address_supported a.sourceAddress, byte_supported a.validatorPubkey,
      uint_supported a.amount⟩
  · exact fields_fixed

private theorem whole_wire (a : WithdrawalRequest) :
    (SszSchema.encodeBytes (s := schema) a (supported a)).data.toList =
      a.sourceAddress.toBytes.toList ++ a.validatorPubkey.toBytes.toList ++
        digits a.amount.toNat := by
  rw [SszSchema.encodeBytes_eq (s := schema)]
  let bs := [a.sourceAddress.toBytes.toByteArray, a.validatorPubkey.toBytes.toByteArray,
    (digits a.amount.toNat).toByteArray]
  have hb : ∀ q ∈ ([.byteVector 20, .byteVector 48, .uint 8] : List SszType).zip
      [(.bytes a.sourceAddress.toBytes.toByteArray : SszValue),
        .bytes a.validatorPubkey.toBytes.toByteArray, .uint a.amount.toNat] |>.zip bs,
      ∀ h : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 h = q.2 := by
    simp only [bs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, forall_eq_or_imp, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 20)
        (.bytes a.sourceAddress.toBytes.toByteArray) h)
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 48)
        (.bytes a.validatorPubkey.toBytes.toByteArray) h)
    · intro h
      exact uint_bytes a.amount.toNat h
  have he := fixed_container_wire [.byteVector 20, .byteVector 48, .uint 8]
    [(.bytes a.sourceAddress.toBytes.toByteArray : SszValue),
      .bytes a.validatorPubkey.toBytes.toByteArray, .uint a.amount.toNat]
    (supported a) bs ⟨rfl, hb⟩ fields_fixed
  simpa only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.WithdrawalRequest.instSszSchema, bs, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.toList_data_toByteArray,
    Bytes.toList_toByteArray, List.nil_append, List.append_nil, List.append_assoc] using he

private theorem fixed_size : schema.type.fixedSize? = some 76 := by
  dsimp only [schema, SszSchema.type, STFSpec.Stateless.WithdrawalRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _), SszType.fixedSize?_eq (.byteVector _),
    SszType.fixedSize?_eq (.uint _)]

private def wire (a : WithdrawalRequest) : ByteArray :=
  (a.sourceAddress.toBytes.toList ++ a.validatorPubkey.toBytes.toList ++
        digits a.amount.toNat).toByteArray

private theorem encoded (a : WithdrawalRequest)
    (h : Ssz.Serializable schema.type (schema.toValue a)) :
    Ssz.encode schema.type (schema.toValue a) h = wire a := by
  apply bytes_ext
  have he := whole_wire a
  rw [SszSchema.encodeBytes_eq (s := schema)] at he
  simpa only [wire, List.toList_data_toByteArray] using he

end WithdrawalRequest

namespace ConsolidationRequest

private abbrev schema : SszSchema ConsolidationRequest :=
  STFSpec.Stateless.ConsolidationRequest.instSszSchema

private theorem fields_fixed : ∀ f ∈ ([.byteVector 20, .byteVector 48,
  .byteVector 48] : List SszType),
    ∃ n, f.fixedSize? = some n := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨20, fixed_vector 20⟩
  · exact ⟨48, fixed_vector 48⟩
  · exact ⟨48, fixed_vector 48⟩

private theorem supported (a : ConsolidationRequest) :
    Ssz.Serializable schema.type (schema.toValue a) := by
  dsimp only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.ConsolidationRequest.instSszSchema]
  apply fixed_container_supported
  · rfl
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, false_implies, implies_true, and_true]
    exact ⟨address_supported a.sourceAddress, byte_supported a.sourcePubkey,
      byte_supported a.targetPubkey⟩
  · exact fields_fixed

private theorem whole_wire (a : ConsolidationRequest) :
    (SszSchema.encodeBytes (s := schema) a (supported a)).data.toList =
      a.sourceAddress.toBytes.toList ++ a.sourcePubkey.toBytes.toList ++
        a.targetPubkey.toBytes.toList := by
  rw [SszSchema.encodeBytes_eq (s := schema)]
  let bs := [a.sourceAddress.toBytes.toByteArray, a.sourcePubkey.toBytes.toByteArray,
    a.targetPubkey.toBytes.toByteArray]
  have hb : ∀ q ∈ ([.byteVector 20, .byteVector 48, .byteVector 48] : List SszType).zip
      [(.bytes a.sourceAddress.toBytes.toByteArray : SszValue),
        .bytes a.sourcePubkey.toBytes.toByteArray,
        .bytes a.targetPubkey.toBytes.toByteArray] |>.zip bs,
      ∀ h : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 h = q.2 := by
    simp only [bs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, forall_eq_or_imp, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 20)
        (.bytes a.sourceAddress.toBytes.toByteArray) h)
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 48)
        (.bytes a.sourcePubkey.toBytes.toByteArray) h)
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 48)
        (.bytes a.targetPubkey.toBytes.toByteArray) h)
  have he := fixed_container_wire [.byteVector 20, .byteVector 48, .byteVector 48]
    [(.bytes a.sourceAddress.toBytes.toByteArray : SszValue),
      .bytes a.sourcePubkey.toBytes.toByteArray, .bytes a.targetPubkey.toBytes.toByteArray]
    (supported a) bs ⟨rfl, hb⟩ fields_fixed
  simpa only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.ConsolidationRequest.instSszSchema, bs, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.toList_data_toByteArray,
    Bytes.toList_toByteArray, List.nil_append, List.append_nil, List.append_assoc] using he

private theorem fixed_size : schema.type.fixedSize? = some 116 := by
  dsimp only [schema, SszSchema.type, STFSpec.Stateless.ConsolidationRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _), SszType.fixedSize?_eq (.byteVector _)]

private def wire (a : ConsolidationRequest) : ByteArray :=
  (a.sourceAddress.toBytes.toList ++ a.sourcePubkey.toBytes.toList ++
        a.targetPubkey.toBytes.toList).toByteArray

private theorem encoded (a : ConsolidationRequest)
    (h : Ssz.Serializable schema.type (schema.toValue a)) :
    Ssz.encode schema.type (schema.toValue a) h = wire a := by
  apply bytes_ext
  have he := whole_wire a
  rw [SszSchema.encodeBytes_eq (s := schema)] at he
  simpa only [wire, List.toList_data_toByteArray] using he

end ConsolidationRequest

namespace BuilderDepositRequest

private abbrev schema : SszSchema BuilderDepositRequest :=
  STFSpec.Stateless.BuilderDepositRequest.instSszSchema

private theorem fields_fixed : ∀ f ∈ ([.byteVector 48, .byteVector 32, .uint 8,
  .byteVector 96] : List SszType),
    ∃ n, f.fixedSize? = some n := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨48, fixed_vector 48⟩
  · exact ⟨32, fixed_vector 32⟩
  · exact ⟨8, fixed_uint⟩
  · exact ⟨96, fixed_vector 96⟩

private theorem supported (a : BuilderDepositRequest) :
    Ssz.Serializable schema.type (schema.toValue a) := by
  dsimp only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.BuilderDepositRequest.instSszSchema]
  apply fixed_container_supported
  · rfl
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, false_implies, implies_true, and_true]
    exact ⟨byte_supported a.pubkey, byte_supported a.withdrawalCredentials,
      uint_supported a.amount, byte_supported a.signature⟩
  · exact fields_fixed

private theorem whole_wire (a : BuilderDepositRequest) :
    (SszSchema.encodeBytes (s := schema) a (supported a)).data.toList =
      a.pubkey.toBytes.toList ++ a.withdrawalCredentials.toBytes.toList ++
        digits a.amount.toNat ++ a.signature.toBytes.toList := by
  rw [SszSchema.encodeBytes_eq (s := schema)]
  let bs := [a.pubkey.toBytes.toByteArray, a.withdrawalCredentials.toBytes.toByteArray,
    (digits a.amount.toNat).toByteArray, a.signature.toBytes.toByteArray]
  have hb : ∀ q ∈ ([.byteVector 48, .byteVector 32, .uint 8, .byteVector 96] : List SszType).zip
      [(.bytes a.pubkey.toBytes.toByteArray : SszValue),
        .bytes a.withdrawalCredentials.toBytes.toByteArray, .uint a.amount.toNat,
        .bytes a.signature.toBytes.toByteArray] |>.zip bs,
      ∀ h : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 h = q.2 := by
    simp only [bs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, forall_eq_or_imp, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 48) (.bytes a.pubkey.toBytes.toByteArray) h)
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 32)
        (.bytes a.withdrawalCredentials.toBytes.toByteArray) h)
    · intro h
      exact uint_bytes a.amount.toNat h
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 96) (.bytes a.signature.toBytes.toByteArray) h)
  have he := fixed_container_wire [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96]
    [(.bytes a.pubkey.toBytes.toByteArray : SszValue),
      .bytes a.withdrawalCredentials.toBytes.toByteArray, .uint a.amount.toNat,
      .bytes a.signature.toBytes.toByteArray]
    (supported a) bs ⟨rfl, hb⟩ fields_fixed
  simpa only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.BuilderDepositRequest.instSszSchema, bs, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.toList_data_toByteArray,
    Bytes.toList_toByteArray, List.nil_append, List.append_nil, List.append_assoc] using he

private theorem fixed_size : schema.type.fixedSize? = some 184 := by
  dsimp only [schema, SszSchema.type, STFSpec.Stateless.BuilderDepositRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _), SszType.fixedSize?_eq (.byteVector _),
    SszType.fixedSize?_eq (.uint _)]

private def wire (a : BuilderDepositRequest) : ByteArray :=
  (a.pubkey.toBytes.toList ++ a.withdrawalCredentials.toBytes.toList ++
        digits a.amount.toNat ++ a.signature.toBytes.toList).toByteArray

private theorem encoded (a : BuilderDepositRequest)
    (h : Ssz.Serializable schema.type (schema.toValue a)) :
    Ssz.encode schema.type (schema.toValue a) h = wire a := by
  apply bytes_ext
  have he := whole_wire a
  rw [SszSchema.encodeBytes_eq (s := schema)] at he
  simpa only [wire, List.toList_data_toByteArray] using he

end BuilderDepositRequest

namespace BuilderExitRequest

private abbrev schema : SszSchema BuilderExitRequest :=
  STFSpec.Stateless.BuilderExitRequest.instSszSchema

private theorem fields_fixed : ∀ f ∈ ([.byteVector 20, .byteVector 48] : List SszType),
    ∃ n, f.fixedSize? = some n := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨20, fixed_vector 20⟩
  · exact ⟨48, fixed_vector 48⟩

private theorem supported (a : BuilderExitRequest) :
    Ssz.Serializable schema.type (schema.toValue a) := by
  dsimp only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.BuilderExitRequest.instSszSchema]
  apply fixed_container_supported
  · rfl
  · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, false_implies, implies_true, and_true]
    exact ⟨address_supported a.sourceAddress, byte_supported a.pubkey⟩
  · exact fields_fixed

private theorem whole_wire (a : BuilderExitRequest) :
    (SszSchema.encodeBytes (s := schema) a (supported a)).data.toList =
      a.sourceAddress.toBytes.toList ++ a.pubkey.toBytes.toList := by
  rw [SszSchema.encodeBytes_eq (s := schema)]
  let bs := [a.sourceAddress.toBytes.toByteArray, a.pubkey.toBytes.toByteArray]
  have hb : ∀ q ∈ ([.byteVector 20, .byteVector 48] : List SszType).zip
      [(.bytes a.sourceAddress.toBytes.toByteArray : SszValue),
        .bytes a.pubkey.toBytes.toByteArray] |>.zip bs,
      ∀ h : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 h = q.2 := by
    simp only [bs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, forall_eq_or_imp, false_implies, implies_true, and_true]
    refine ⟨?_, ?_⟩
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 20)
        (.bytes a.sourceAddress.toBytes.toByteArray) h)
    · intro h
      exact bytes_ext (Ssz.encode_eq (.byteVector 48) (.bytes a.pubkey.toBytes.toByteArray) h)
  have he := fixed_container_wire [.byteVector 20, .byteVector 48]
    [(.bytes a.sourceAddress.toBytes.toByteArray : SszValue), .bytes a.pubkey.toBytes.toByteArray]
    (supported a) bs ⟨rfl, hb⟩ fields_fixed
  simpa only [schema, SszSchema.type, SszSchema.toValue,
    STFSpec.Stateless.BuilderExitRequest.instSszSchema, bs, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.toList_data_toByteArray,
    Bytes.toList_toByteArray, List.nil_append, List.append_nil, List.append_assoc] using he

private theorem fixed_size : schema.type.fixedSize? = some 68 := by
  dsimp only [schema, SszSchema.type, STFSpec.Stateless.BuilderExitRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _), SszType.fixedSize?_eq (.byteVector _)]

private def wire (a : BuilderExitRequest) : ByteArray :=
  (a.sourceAddress.toBytes.toList ++ a.pubkey.toBytes.toList).toByteArray

private theorem encoded (a : BuilderExitRequest)
    (h : Ssz.Serializable schema.type (schema.toValue a)) :
    Ssz.encode schema.type (schema.toValue a) h = wire a := by
  apply bytes_ext
  have he := whole_wire a
  rw [SszSchema.encodeBytes_eq (s := schema)] at he
  simpa only [wire, List.toList_data_toByteArray] using he

end BuilderExitRequest

private theorem fixed_list_supported {α : Type} (s : SszSchema α) (xs : List α)
    (hs : ∀ a, Ssz.Serializable s.type (s.toValue a))
    (hf : ∃ n, s.type.fixedSize? = some n) :
    Ssz.Serializable (.progressiveList s.type) (.list (xs.map s.toValue)) := by
  apply (Ssz.serializable_iff _ _).mpr
  constructor
  · intro v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    exact hs a
  · dsimp only
    change ∀ o ∈ (((xs.map s.toValue).map (fun v => (s.type, v))).zip _ |>.foldl
      (fun (st : Nat × List Nat) q => match q.1.1.fixedSize? with
        | some _ => st | none => (st.1 + q.2, st.2 ++ [st.1])) (_, ([] : List Nat))).2,
      o < 2 ^ 32
    rw [fixed_fold (hf := fun p hp => by
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hp
      subst p
      exact hf)]
    simp

private abbrev schema : SszSchema ExecutionRequests := ExecutionRequests.instSszSchema

private def starts (a : ExecutionRequests) : List Nat :=
  [20, 20 + 192 * a.deposits.size,
   20 + 192 * a.deposits.size + 76 * a.withdrawals.size,
   20 + 192 * a.deposits.size + 76 * a.withdrawals.size + 116 * a.consolidations.size,
   20 + 192 * a.deposits.size + 76 * a.withdrawals.size + 116 * a.consolidations.size +
     184 * a.builderDeposits.size]

private theorem supported (a : ExecutionRequests) (h : ∀ o ∈ starts a, o < 2 ^ 32) :
    Ssz.Serializable schema.type (schema.toValue a) := by
  change Ssz.Serializable (.progressiveContainer [true, true, true, true, true] [
    .progressiveList STFSpec.Stateless.DepositRequest.instSszSchema.type,
    .progressiveList STFSpec.Stateless.WithdrawalRequest.instSszSchema.type,
    .progressiveList STFSpec.Stateless.ConsolidationRequest.instSszSchema.type,
    .progressiveList STFSpec.Stateless.BuilderDepositRequest.instSszSchema.type,
    .progressiveList STFSpec.Stateless.BuilderExitRequest.instSszSchema.type]) (.container [
    .list (a.deposits.toList.map STFSpec.Stateless.DepositRequest.instSszSchema.toValue),
    .list (a.withdrawals.toList.map STFSpec.Stateless.WithdrawalRequest.instSszSchema.toValue),
    .list (a.consolidations.toList.map
      STFSpec.Stateless.ConsolidationRequest.instSszSchema.toValue),
    .list (a.builderDeposits.toList.map
      STFSpec.Stateless.BuilderDepositRequest.instSszSchema.toValue),
    .list (a.builderExits.toList.map STFSpec.Stateless.BuilderExitRequest.instSszSchema.toValue)])
  apply (Ssz.serializable_iff _ _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply fixed_list_supported STFSpec.Stateless.DepositRequest.instSszSchema a.deposits.toList
        DepositRequest.supported
      exact ⟨192, DepositRequest.fixed_size⟩
    · apply fixed_list_supported STFSpec.Stateless.WithdrawalRequest.instSszSchema
        a.withdrawals.toList WithdrawalRequest.supported
      exact ⟨76, WithdrawalRequest.fixed_size⟩
    · apply fixed_list_supported STFSpec.Stateless.ConsolidationRequest.instSszSchema
        a.consolidations.toList ConsolidationRequest.supported
      exact ⟨116, ConsolidationRequest.fixed_size⟩
    · apply fixed_list_supported STFSpec.Stateless.BuilderDepositRequest.instSszSchema
        a.builderDeposits.toList BuilderDepositRequest.supported
      exact ⟨184, BuilderDepositRequest.fixed_size⟩
    · apply fixed_list_supported STFSpec.Stateless.BuilderExitRequest.instSszSchema
        a.builderExits.toList BuilderExitRequest.supported
      exact ⟨68, BuilderExitRequest.fixed_size⟩
  · dsimp only
    simp only [SszType.fixedSize?_eq (.progressiveList _), Option.getD_none,
      List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.foldl_cons, List.foldl_nil,
      List.nil_append, List.append_assoc]
    simpa [starts, DepositRequest.fixed_size, WithdrawalRequest.fixed_size,
      ConsolidationRequest.fixed_size, BuilderDepositRequest.fixed_size,
      List.length_map, Array.length_toList] using h

private theorem zip_same {α : Type} (xs : List α) (a b : α)
    (h : (a, b) ∈ xs.zip xs) : a = b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with h | h
    · exact h.1.trans h.2.symm
    · exact ih h

private theorem fixed_list_wire {α : Type} (s : SszSchema α) (xs : List α)
    (wire : α → ByteArray) (hf : ∃ n, s.type.fixedSize? = some n)
    (hw : ∀ a (h : Ssz.Serializable s.type (s.toValue a)),
      Ssz.encode s.type (s.toValue a) h = wire a)
    (h : Ssz.Serializable (.progressiveList s.type) (.list (xs.map s.toValue))) :
    (Ssz.encode (.progressiveList s.type) (.list (xs.map s.toValue)) h).data.toList =
      ((xs.map wire).map (fun b => b.data.toList)).flatten := by
  have hb : ((xs.map s.toValue).map (fun v => (s.type, v))).length =
      (xs.map wire).length ∧
      ∀ q ∈ ((xs.map s.toValue).map (fun v => (s.type, v))).zip (xs.map wire),
        ∀ hc : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 hc = q.2 := by
    constructor
    · simp
    · intro q hq
      simp only [List.map_map, List.zip_map, List.mem_map] at hq
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
      have he : a = b := zip_same xs a b hab
      subst b
      exact hw a
  have he := Ssz.encode_eq (.progressiveList s.type) (.list (xs.map s.toValue)) h
    (xs.map wire) hb
  dsimp only at he
  change (Ssz.encode (.progressiveList s.type) (.list (xs.map s.toValue)) h).data.toList =
    (let r := (((xs.map s.toValue).map (fun v => (s.type, v))).zip (xs.map wire)).foldl
      (fun (st : Nat × List UInt8 × List UInt8) q => match q.1.1.fixedSize? with
        | some _ => (st.1, st.2.1 ++ q.2.data.toList, st.2.2)
        | none => (st.1 + q.2.size, st.2.1 ++
          ((List.range 4).map (fun i => UInt8.ofNat ((st.1 / 256 ^ i) % 256))),
          st.2.2 ++ q.2.data.toList)) (_, [], [])
    r.2.1 ++ r.2.2) at he
  rw [fixed_wire_fold (hl := hb.1) (hf := fun p hp => by
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hp
    subst p
    exact hf)] at he
  simpa only [List.nil_append, List.append_nil] using he

private theorem deposits_wire (xs : List DepositRequest)
    (h : Ssz.Serializable (.progressiveList STFSpec.Stateless.DepositRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.DepositRequest.instSszSchema.toValue))) :
    (Ssz.encode (.progressiveList STFSpec.Stateless.DepositRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.DepositRequest.instSszSchema.toValue)) h).data.toList =
      ((xs.map DepositRequest.wire).map (fun b => b.data.toList)).flatten :=
  fixed_list_wire STFSpec.Stateless.DepositRequest.instSszSchema xs DepositRequest.wire
    ⟨192, DepositRequest.fixed_size⟩ DepositRequest.encoded h

private theorem withdrawals_wire (xs : List WithdrawalRequest)
    (h : Ssz.Serializable (.progressiveList STFSpec.Stateless.WithdrawalRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.WithdrawalRequest.instSszSchema.toValue))) :
    (Ssz.encode (.progressiveList STFSpec.Stateless.WithdrawalRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.WithdrawalRequest.instSszSchema.toValue)) h).data.toList =
      ((xs.map WithdrawalRequest.wire).map (fun b => b.data.toList)).flatten :=
  fixed_list_wire STFSpec.Stateless.WithdrawalRequest.instSszSchema xs WithdrawalRequest.wire
    ⟨76, WithdrawalRequest.fixed_size⟩ WithdrawalRequest.encoded h

private theorem consolidations_wire (xs : List ConsolidationRequest)
    (h : Ssz.Serializable
      (.progressiveList STFSpec.Stateless.ConsolidationRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.ConsolidationRequest.instSszSchema.toValue))) :
    (Ssz.encode (.progressiveList STFSpec.Stateless.ConsolidationRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.ConsolidationRequest.instSszSchema.toValue))
      h).data.toList =
      ((xs.map ConsolidationRequest.wire).map (fun b => b.data.toList)).flatten :=
  fixed_list_wire STFSpec.Stateless.ConsolidationRequest.instSszSchema xs ConsolidationRequest.wire
    ⟨116, ConsolidationRequest.fixed_size⟩ ConsolidationRequest.encoded h

private theorem builderDeposits_wire (xs : List BuilderDepositRequest)
    (h : Ssz.Serializable
      (.progressiveList STFSpec.Stateless.BuilderDepositRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.BuilderDepositRequest.instSszSchema.toValue))) :
    (Ssz.encode (.progressiveList STFSpec.Stateless.BuilderDepositRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.BuilderDepositRequest.instSszSchema.toValue))
      h).data.toList =
      ((xs.map BuilderDepositRequest.wire).map (fun b => b.data.toList)).flatten :=
  fixed_list_wire STFSpec.Stateless.BuilderDepositRequest.instSszSchema xs
    BuilderDepositRequest.wire ⟨184, BuilderDepositRequest.fixed_size⟩
    BuilderDepositRequest.encoded h

private theorem builderExits_wire (xs : List BuilderExitRequest)
    (h : Ssz.Serializable
      (.progressiveList STFSpec.Stateless.BuilderExitRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.BuilderExitRequest.instSszSchema.toValue))) :
    (Ssz.encode (.progressiveList STFSpec.Stateless.BuilderExitRequest.instSszSchema.type)
      (.list (xs.map STFSpec.Stateless.BuilderExitRequest.instSszSchema.toValue)) h).data.toList =
      ((xs.map BuilderExitRequest.wire).map (fun b => b.data.toList)).flatten :=
  fixed_list_wire STFSpec.Stateless.BuilderExitRequest.instSszSchema xs BuilderExitRequest.wire
    ⟨68, BuilderExitRequest.fixed_size⟩ BuilderExitRequest.encoded h

private theorem whole_wire (a : ExecutionRequests) (h : ∀ o ∈ starts a, o < 2 ^ 32)
    (d w c b e : ByteArray)
    (hd : ∀ hc : Ssz.Serializable
      (.progressiveList STFSpec.Stateless.DepositRequest.instSszSchema.type)
      (.list (a.deposits.toList.map STFSpec.Stateless.DepositRequest.instSszSchema.toValue)),
      Ssz.encode (.progressiveList STFSpec.Stateless.DepositRequest.instSszSchema.type)
        (.list (a.deposits.toList.map
          STFSpec.Stateless.DepositRequest.instSszSchema.toValue)) hc = d)
    (hw : ∀ hc : Ssz.Serializable
      (.progressiveList STFSpec.Stateless.WithdrawalRequest.instSszSchema.type)
      (.list (a.withdrawals.toList.map STFSpec.Stateless.WithdrawalRequest.instSszSchema.toValue)),
      Ssz.encode (.progressiveList STFSpec.Stateless.WithdrawalRequest.instSszSchema.type)
        (.list (a.withdrawals.toList.map
          STFSpec.Stateless.WithdrawalRequest.instSszSchema.toValue)) hc = w)
    (hc : ∀ hc : Ssz.Serializable
      (.progressiveList STFSpec.Stateless.ConsolidationRequest.instSszSchema.type)
      (.list (a.consolidations.toList.map
        STFSpec.Stateless.ConsolidationRequest.instSszSchema.toValue)),
      Ssz.encode (.progressiveList STFSpec.Stateless.ConsolidationRequest.instSszSchema.type)
        (.list (a.consolidations.toList.map
          STFSpec.Stateless.ConsolidationRequest.instSszSchema.toValue)) hc = c)
    (hb : ∀ hc : Ssz.Serializable
      (.progressiveList STFSpec.Stateless.BuilderDepositRequest.instSszSchema.type)
      (.list (a.builderDeposits.toList.map
        STFSpec.Stateless.BuilderDepositRequest.instSszSchema.toValue)),
      Ssz.encode (.progressiveList STFSpec.Stateless.BuilderDepositRequest.instSszSchema.type)
        (.list (a.builderDeposits.toList.map
          STFSpec.Stateless.BuilderDepositRequest.instSszSchema.toValue)) hc = b)
    (he : ∀ hc : Ssz.Serializable
      (.progressiveList STFSpec.Stateless.BuilderExitRequest.instSszSchema.type)
      (.list (a.builderExits.toList.map
        STFSpec.Stateless.BuilderExitRequest.instSszSchema.toValue)),
      Ssz.encode (.progressiveList STFSpec.Stateless.BuilderExitRequest.instSszSchema.type)
        (.list (a.builderExits.toList.map
          STFSpec.Stateless.BuilderExitRequest.instSszSchema.toValue)) hc = e) :
    (SszSchema.encodeBytes a (supported a h)).data.toList =
      ((List.range 4).map (fun i => UInt8.ofNat ((20 / 256 ^ i) % 256))) ++
      ((List.range 4).map (fun i => UInt8.ofNat (((20 + d.size) / 256 ^ i) % 256))) ++
      ((List.range 4).map (fun i => UInt8.ofNat (((20 + d.size + w.size) / 256 ^ i) % 256))) ++
      ((List.range 4).map
        (fun i => UInt8.ofNat (((20 + d.size + w.size + c.size) / 256 ^ i) % 256))) ++
      ((List.range 4).map
        (fun i => UInt8.ofNat (((20 + d.size + w.size + c.size + b.size) / 256 ^ i) % 256))) ++
      d.data.toList ++ w.data.toList ++ c.data.toList ++ b.data.toList ++ e.data.toList := by
  let fs : List SszType := [.progressiveList STFSpec.Stateless.DepositRequest.instSszSchema.type,
    .progressiveList STFSpec.Stateless.WithdrawalRequest.instSszSchema.type,
    .progressiveList STFSpec.Stateless.ConsolidationRequest.instSszSchema.type,
    .progressiveList STFSpec.Stateless.BuilderDepositRequest.instSszSchema.type,
    .progressiveList STFSpec.Stateless.BuilderExitRequest.instSszSchema.type]
  let vs : List SszValue :=
    [.list (a.deposits.toList.map STFSpec.Stateless.DepositRequest.instSszSchema.toValue),
    .list (a.withdrawals.toList.map STFSpec.Stateless.WithdrawalRequest.instSszSchema.toValue),
    .list (a.consolidations.toList.map
      STFSpec.Stateless.ConsolidationRequest.instSszSchema.toValue),
    .list (a.builderDeposits.toList.map
      STFSpec.Stateless.BuilderDepositRequest.instSszSchema.toValue),
    .list (a.builderExits.toList.map STFSpec.Stateless.BuilderExitRequest.instSszSchema.toValue)]
  have cert : (fs.zip vs).length = [d, w, c, b, e].length ∧
      ∀ q ∈ (fs.zip vs).zip [d, w, c, b, e],
        ∀ hc : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 hc = q.2 := by
    constructor
    · rfl
    · simpa [fs, vs] using (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hd, hw, hc, hb, he⟩)
  have result := Ssz.encode_eq (.progressiveContainer [true, true, true, true, true] fs)
    (.container vs) (supported a h) [d, w, c, b, e] cert
  rw [SszSchema.encodeBytes_eq]
  change (Ssz.encode (.progressiveContainer [true, true, true, true, true] fs)
    (.container vs) (supported a h)).data.toList = _
  simpa [fs, vs, SszType.fixedSize?_eq (.progressiveList _), List.append_assoc] using result

end STFSpec.Stateless.Decoder.RequestModel

namespace STFSpec.Stateless.Decoder.RequestFrame

open STFSpec.Base STFSpec.Codec
open STFSpec.Stateless.Decoder.RequestModel

private theorem fixed_windows (body : Bytes) (width count : Nat) :
    ((List.range count).map
      (fun i => (body.extract (width * i) (width * i + width)).toList)).flatten =
      body.toList.take (width * count) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.mul_succ]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      Bytes.toList_extract, Nat.add_sub_cancel_left]
    exact (List.take_add (i := width * n) (j := width)).symm

private theorem finRange_vals (count : Nat) : (List.finRange count).map Fin.val = List.range count := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, List.getElem_finRange, List.getElem_range]
    rfl

private theorem aligned_hash_bytes (body : Bytes) (aligned : body.size % 32 = 0) :
    ((hashChunks body).map (fun h => h.toBytes.toList)).flatten = body.toList := by
  change (List.map (Bytes.toList ∘ Hash32.toBytes) (hashChunks body)).flatten = _
  rw [← List.map_map, hashChunks_bytes, List.map_map]
  have all := fixed_windows body 32 (body.size / 32)
  rw [← finRange_vals (body.size / 32), List.map_map] at all
  have length : 32 * (body.size / 32) = body.size := by omega
  rw [length, ← Bytes.length_toList, List.take_length] at all
  exact all

private abbrev hashSchema : SszSchema Hash32 :=
  ⟨.byteVector 32, [], fun _ => True, fun h => .bytes h.toBytes.toByteArray,
    fun v => match v with | .bytes b => Hash32.ofBytes? (Bytes.ofByteArray b) | _ => none⟩

private theorem hash_serializable (h : Hash32) : Ssz.Serializable hashSchema.type (hashSchema.toValue h) :=
  (Ssz.serializable_iff (.byteVector 32) (.bytes h.toBytes.toByteArray)).mpr
    ((Bytes.size_toByteArray _).trans (Hash32.size_toBytes h))

private theorem hash_wire (h : Hash32) (support : Ssz.Serializable hashSchema.type (hashSchema.toValue h)) :
    Ssz.encode hashSchema.type (hashSchema.toValue h) support = h.toBytes.toByteArray :=
  ByteArray.ext (Array.ext' (Ssz.encode_eq (.byteVector 32) (.bytes h.toBytes.toByteArray) support))

private theorem hash_slice_supported (body : Bytes) :
    Ssz.Serializable (.progressiveList (.byteVector 32))
      (.list ((hashChunks body).map (fun h => .bytes h.toBytes.toByteArray))) :=
  fixed_list_supported hashSchema (hashChunks body) hash_serializable ⟨32, rfl⟩

private theorem hash_slice_encode_exact (body : Bytes) (aligned : body.size % 32 = 0)
    (support : Ssz.Serializable (.progressiveList (.byteVector 32))
      (.list ((hashChunks body).map (fun h => .bytes h.toBytes.toByteArray)))) :
    Ssz.encode _ _ support = body.toByteArray := by
  have h := fixed_list_wire hashSchema (hashChunks body) (fun h => h.toBytes.toByteArray)
    ⟨32, rfl⟩ hash_wire support
  apply ByteArray.ext
  apply Array.ext'
  refine h.trans ?_
  rw [List.map_map]
  exact aligned_hash_bytes body aligned

end STFSpec.Stateless.Decoder.RequestFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace STFSpec.Stateless.Decoder.InputFrame

open STFSpec.Base STFSpec.Codec

private theorem witnessStart_lt (body : Bytes) : witnessStart body < 2 ^ 32 := by
  have h := Uint.ofLeBytes_lt (body.extract 4 8)
  have size : (body.extract 4 8).size ≤ 4 := by rw [Bytes.size_extract]; omega
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

private theorem chainId_lt (body : Bytes) : chainId body < 2 ^ 64 := by
  have h := Uint.ofLeBytes_lt (body.extract 8 16)
  have size : (body.extract 8 16).size ≤ 8 := by rw [Bytes.size_extract]; omega
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

private theorem readFrame_eq_ok_iff (body request witness : Bytes) (chain : U64) :
    readFrame body = .ok (request, witness, chain) ↔
      16 ≤ body.size ∧ requestStart body = 16 ∧
      16 ≤ witnessStart body ∧ witnessStart body ≤ body.size ∧
      request = body.extract 16 (witnessStart body) ∧
      witness = body.extract (witnessStart body) body.size ∧ chain.toNat = chainId body := by
  unfold readFrame
  split
  · next h => simp [show ¬ 16 ≤ body.size from by omega]
  · next hsize =>
    split
    · next h => simp [h]
    · next hrequest =>
      split
      · next h => simp only [reduceCtorEq, false_iff]; omega
      · next hwitness =>
        rw [not_or] at hwitness
        have hc := U64.toNat_ofNat_of_lt (chainId_lt body)
        have hs : 16 ≤ body.size := by omega
        have hr : requestStart body = 16 := Classical.not_not.mp hrequest
        have hw : 16 ≤ witnessStart body := by omega
        have he : witnessStart body ≤ body.size := by omega
        simp only [Except.ok.injEq, Prod.mk.injEq, hs, hr, hw, he, true_and]
        have chainEquality : chain.toNat = chainId body ↔ chain = U64.ofNat (chainId body) :=
          ⟨fun h => U64.toNat_inj.mp (h.trans hc.symm), fun h => (congrArg U64.toNat h).trans hc⟩
        rw [chainEquality]
        constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a.symm, b.symm, c.symm⟩

private theorem request_extent (body request witness : Bytes) (chain : U64)
    (accepted : readFrame body = .ok (request, witness, chain)) :
    16 + request.size = witnessStart body ∧ 16 + request.size < 2 ^ 32 := by
  have h := (readFrame_eq_ok_iff body request witness chain).mp accepted
  have size : 16 + request.size = witnessStart body := by
    rw [h.2.2.2.2.1, Bytes.size_extract, Nat.min_eq_left h.2.2.2.1]
    omega
  exact ⟨size, size ▸ witnessStart_lt body⟩

end STFSpec.Stateless.Decoder.InputFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace STFSpec.Stateless.Decoder.LittleEndian

open STFSpec.Base STFSpec.Codec

private theorem fixed_roundtrip (width : Nat) (bytes : Bytes) (sized : bytes.size = width) :
    (FixedBytes.ofLeNat (Uint.ofLeBytes bytes) : FixedBytes width).toBytes = bytes := by
  let rev := Bytes.ofList bytes.toList.reverse
  have revSize : rev.size = width := by
    simp [rev, Bytes.size_ofList, Bytes.length_toList, sized]
  obtain ⟨fixed, observed⟩ :
      ∃ fixed : FixedBytes width, FixedBytes.ofBytes? rev = some fixed := by
    cases checked : FixedBytes.ofBytes? (n := width) rev with
    | none => exact False.elim ((FixedBytes.ofBytes?_eq_none_iff.mp checked) revSize)
    | some fixed => exact ⟨fixed, rfl⟩
  have decoded := (FixedBytes.ofBytes?_eq_some_iff.mp observed).2
  have numeric : Uint.ofLeBytes bytes = fixed.toNat := by
    rw [Uint.ofLeBytes_eq_reverse]
    change Uint.ofBeBytes rev = fixed.toNat
    rw [← decoded, Uint.ofBeBytes_eq_fold, FixedBytes.toNat_eq_fold]
  rw [FixedBytes.toBytes_ofLeNat_eq_reverse, numeric, FixedBytes.ofNat_toNat, decoded]
  simp [rev, Bytes.toList_ofList, Bytes.ofList_toList]

private theorem little_endian_digits (width : Nat) (bytes : Bytes) (sized : bytes.size = width) :
    ((List.range width).map (fun i ↦ UInt8.ofNat ((Uint.ofLeBytes bytes / 256 ^ i) % 256))) =
      bytes.toList := by
  have bitDigits := congrArg Bytes.toList (fixed_roundtrip width bytes sized)
  rw [FixedBytes.toBytes_ofLeNat, Bytes.toList_generate] at bitDigits
  rw [← bitDigits]
  apply List.map_congr_left
  intro i _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  apply UInt8.toNat_inj.mp
  exact Nat.mod_mod _ _

private theorem encode_decoded_uint (width : Nat) (bytes : Bytes) (sized : bytes.size = width)
    (supported : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 ∨ width = 16 ∨ width = 32) :
    ∃ support : Ssz.Serializable (.uint width) (.uint (Uint.ofLeBytes bytes)),
      Ssz.encode (.uint width) (.uint (Uint.ofLeBytes bytes)) support = bytes.toByteArray := by
  have fit : Uint.ofLeBytes bytes < 2 ^ (8 * width) := sized ▸ Uint.ofLeBytes_lt bytes
  let support := (Ssz.serializable_iff (.uint width) (.uint (Uint.ofLeBytes bytes))).mpr ⟨supported, fit⟩
  refine ⟨support, ByteArray.ext ?_⟩
  apply Array.ext'
  have encoded : (Ssz.encode (.uint width) (.uint (Uint.ofLeBytes bytes)) support).data.toList =
      ((List.range width).map (fun i ↦ UInt8.ofNat ((Uint.ofLeBytes bytes / 256 ^ i) % 256))) :=
    Ssz.encode_eq _ _ support
  exact encoded.trans (little_endian_digits width bytes sized)

end STFSpec.Stateless.Decoder.LittleEndian

namespace STFSpec.Stateless.Decoder.InputModel

open STFSpec.Stateless STFSpec.Base STFSpec.Codec

private abbrev actual : SszSchema StatelessInput := StatelessInput.instSszSchema

private theorem head_slots :
    (match actual.type with
    | .container fs => fs.map (fun f ↦ f.fixedSize?.getD 4)
    | _ => []) = [4, 4, 8] := by decide

private theorem head_size : ([4, 4, 8] : List Nat).sum = 16 := by decide

private theorem emitted_starts (r w : Nat) :
    (([NewPayloadRequest.instSszSchema.type, ExecutionWitness.instSszSchema.type,
      .uint 8].zip [r, w, 8]).foldl
      (fun (s : Nat × List Nat) q ↦ match q.1.fixedSize? with
        | some _ => s
        | none => (s.1 + q.2, s.2 ++ [s.1])) (16, [])).2 = [16, 16 + r] := rfl

private theorem outer_start_bound (r : Nat) :
    (∀ o ∈ [16, 16 + r], o < 2 ^ 32) ↔ 16 + r < 2 ^ 32 := by
  constructor
  · intro h
    exact h (16 + r) (by simp)
  · intro h o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · decide
    · exact h

private theorem count_recovery (a : StatelessInput) :
    Ssz.CountRecoverable actual.type (actual.toValue a) := by
  dsimp only [actual, SszSchema.type, SszSchema.toValue, StatelessInput.instSszSchema,
    NewPayloadRequest.instSszSchema, ExecutionWitness.instSszSchema,
    ExecutionPayload.instSszSchema, ExecutionRequests.instSszSchema,
    DepositRequest.instSszSchema, WithdrawalRequest.instSszSchema,
    ConsolidationRequest.instSszSchema, BuilderDepositRequest.instSszSchema,
    BuilderExitRequest.instSszSchema]
  simp [Ssz.countRecoverable_iff (.container _) (.container _),
    Ssz.countRecoverable_iff (.progressiveContainer _ _) (.container _),
    Ssz.countRecoverable_iff (.progressiveList _) (.list _),
    Ssz.countRecoverable_iff (.list _ _) (.list _),
    Ssz.countRecoverable_iff (.uint _) (.uint _),
    Ssz.countRecoverable_iff (.byteVector _) (.bytes _),
    Ssz.countRecoverable_iff (.byteList _) (.bytes _),
    Ssz.countRecoverable_iff (.progressiveByteList) (.bytes _),
    SszType.fixedSize?_eq (.progressiveByteList), SszType.fixedSize?_eq (.byteList _),
    SszType.fixedSize?_eq (.container _),
    SszType.fixedSize?_eq (.uint _), SszType.fixedSize?_eq (.byteVector _)]

private noncomputable def logicalSize : SszType → SszValue → Nat := fun t v ↦
    SszValue.rec (motive_1 := fun _ ↦ SszType → Nat)
      (motive_2 := fun _ ↦ List (SszType → Nat))
      (fun _ t ↦ match t with | .uint w => w | _ => 0)
      (fun _ t ↦ match t with | .bool => 1 | _ => 0)
      (fun b t ↦ match t with
        | .byteVector _ | .byteList _ | .progressiveByteList => b.size
        | _ => 0)
      (fun xs lengths t ↦ match t with
        | .list e _ | .progressiveList e =>
          match SszType.fixedSize? e with
          | some w => w * xs.length
          | none => 4 * xs.length + (lengths.map (fun k ↦ k e)).sum
        | _ => 0)
      (fun _ lengths t ↦ match t with
        | .container fs | .progressiveContainer _ fs =>
          ((fs.zip lengths).map (fun (f, k) ↦
            match SszType.fixedSize? f with | some w => w | none => 4 + k f)).sum
        | _ => 0)
      [] (fun _ _ child rest ↦ child :: rest) v t

private noncomputable def logicalChildren (xs : List SszValue) : List (SszType → Nat) :=
  SszValue.rec_1 (motive_1 := fun _ ↦ SszType → Nat)
      (motive_2 := fun _ ↦ List (SszType → Nat))
      (fun _ t ↦ match t with | .uint w => w | _ => 0)
      (fun _ t ↦ match t with | .bool => 1 | _ => 0)
      (fun b t ↦ match t with
        | .byteVector _ | .byteList _ | .progressiveByteList => b.size
        | _ => 0)
      (fun xs lengths t ↦ match t with
        | .list e _ | .progressiveList e =>
          match SszType.fixedSize? e with
          | some w => w * xs.length
          | none => 4 * xs.length + (lengths.map (fun k ↦ k e)).sum
        | _ => 0)
      (fun _ lengths t ↦ match t with
        | .container fs | .progressiveContainer _ fs =>
          ((fs.zip lengths).map (fun (f, k) ↦
            match SszType.fixedSize? f with | some w => w | none => 4 + k f)).sum
        | _ => 0)
      [] (fun _ _ child rest ↦ child :: rest) xs

private theorem logicalChildren_eq (xs : List SszValue) :
    logicalChildren xs = xs.map (fun x t ↦ logicalSize t x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (fun t ↦ logicalSize t x) :: logicalChildren xs = _
    rw [ih]
    rfl

private theorem logicalSize_recurrence (t : SszType) (v : SszValue) :
  logicalSize t v = match t, v with
    | .uint w, .uint _ => w
    | .bool, .bool _ => 1
    | .byteVector _, .bytes b => b.size
    | .byteList _, .bytes b => b.size
    | .progressiveByteList, .bytes b => b.size
    | .list e _, .list xs | .progressiveList e, .list xs =>
      match SszType.fixedSize? e with
      | some w => w * xs.length
      | none => 4 * xs.length + (xs.map (fun x ↦ logicalSize e x)).sum
    | .container fs, .container xs | .progressiveContainer _ fs, .container xs =>
      ((fs.zip xs).map (fun (f, x) ↦
        match SszType.fixedSize? f with | some w => w | none => 4 + logicalSize f x)).sum
    | _, _ => 0 := by
  cases v with
  | uint n => cases t <;> rfl
  | bool b => cases t <;> rfl
  | bytes b => cases t <;> rfl
  | list xs =>
    cases t with
    | list e limit =>
      change (match SszType.fixedSize? e with
        | some w => w * xs.length
        | none => 4 * xs.length +
          ((logicalChildren xs).map (fun (k : SszType → Nat) ↦ k e)).sum) = _
      rw [logicalChildren_eq]
      simp only [List.map_map]
      rfl
    | progressiveList e =>
      change (match SszType.fixedSize? e with
        | some w => w * xs.length
        | none => 4 * xs.length +
          ((logicalChildren xs).map (fun (k : SszType → Nat) ↦ k e)).sum) = _
      rw [logicalChildren_eq]
      simp only [List.map_map]
      rfl
    | _ => rfl
  | container xs =>
    cases t with
    | container fs =>
      change (((fs.zip (logicalChildren xs)).map (fun (f, k) ↦
        match SszType.fixedSize? f with | some w => w | none => 4 + k f)).sum) = _
      rw [logicalChildren_eq, List.zip_map_right, List.map_map]
      rfl
    | progressiveContainer mask fs =>
      change (((fs.zip (logicalChildren xs)).map (fun (f, k) ↦
        match SszType.fixedSize? f with | some w => w | none => 4 + k f)).sum) = _
      rw [logicalChildren_eq, List.zip_map_right, List.map_map]
      rfl
    | _ => rfl

private def littleEndian (w n : Nat) : List UInt8 :=
  (List.range w).map (fun i ↦ UInt8.ofNat ((n / 256 ^ i) % 256))

private def layoutStep (s : Nat × List UInt8 × List UInt8)
    (q : (SszType × SszValue) × ByteArray) : Nat × List UInt8 × List UInt8 :=
  match q.1.1.fixedSize? with
  | some _ => (s.1, s.2.1 ++ q.2.data.toList, s.2.2)
  | none => (s.1 + q.2.size, s.2.1 ++ littleEndian 4 s.1,
      s.2.2 ++ q.2.data.toList)

private def layout (ps : List (SszType × SszValue)) (bs : List ByteArray) : List UInt8 :=
  let s := (ps.zip bs).foldl layoutStep
    ((ps.map (fun p ↦ p.1.fixedSize?.getD 4)).sum, [], [])
  s.2.1 ++ s.2.2

private def Certificate (ps : List (SszType × SszValue)) (bs : List ByteArray) : Prop :=
  ps.length = bs.length ∧ ∀ q ∈ ps.zip bs,
    ∀ hc : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 hc = q.2

private theorem layout_fold_length (qs : List ((SszType × SszValue) × ByteArray))
    (s : Nat × List UInt8 × List UInt8) :
    let r := qs.foldl layoutStep s
    r.2.1.length + r.2.2.length = s.2.1.length + s.2.2.length +
      (qs.map (fun q ↦ q.2.size + if q.1.1.fixedSize?.isSome then 0 else 4)).sum := by
  induction qs generalizing s with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    cases hf : q.1.1.fixedSize? <;>
      simp only [layoutStep, hf, List.length_append, littleEndian, List.length_map,
        List.length_range, Array.length_toList, ByteArray.size_data, Option.isSome,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega

private theorem layout_length (ps : List (SszType × SszValue)) (bs : List ByteArray) :
    (layout ps bs).length = ((ps.zip bs).map
      (fun q ↦ q.2.size + if q.1.1.fixedSize?.isSome then 0 else 4)).sum := by
  have h := layout_fold_length (ps.zip bs)
    ((ps.map (fun p ↦ p.1.fixedSize?.getD 4)).sum, [], [])
  simpa only [layout, List.length_append, List.length_nil, Nat.zero_add] using h

private def fixedFold (fs : List SszType) : Option Nat :=
  fs.foldr (fun f acc ↦ match f.fixedSize?, acc with
    | some n, some m => some (n + m)
    | _, _ => none) (some 0)

private theorem fixed_fields_size (fs : List SszType) (xs : List SszValue)
    (hlen : fs.length = xs.length) (n : Nat) (hf : fixedFold fs = some n) :
    ((fs.zip xs).map (fun (f, x) ↦
      match f.fixedSize? with | some w => w | none => 4 + logicalSize f x)).sum = n := by
  induction fs generalizing xs n with
  | nil =>
    cases xs with
    | nil => cases hf; rfl
    | cons x xs => simp at hlen
  | cons f fs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      change (match f.fixedSize?, fixedFold fs with
        | some n, some m => some (n + m)
        | _, _ => none) = some n at hf
      cases hw : f.fixedSize? <;> cases hm : fixedFold fs <;>
        simp only [hw, hm, reduceCtorEq, Option.some.injEq] at hf
      subst n
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hw]
      rw [ih xs (by simpa using hlen) _ hm]

private theorem logicalSize_fixed (t : SszType) (v : SszValue)
    (h : Ssz.Serializable t v) (n : Nat) (hn : t.fixedSize? = some n) :
    logicalSize t v = n := by
  have hs := (Ssz.serializable_iff t v).mp h
  rw [SszType.fixedSize?_eq t] at hn
  rw [logicalSize_recurrence]
  cases t <;> cases v <;> dsimp only at hs hn ⊢ <;>
    first | contradiction | skip
  all_goals first
    | cases hn; rfl
    | cases hn; exact hs
    | exact fixed_fields_size _ _ hs.1 n hn

private theorem child_certificate (ps : List (SszType × SszValue))
    (hs : ∀ p ∈ ps, Ssz.Serializable p.1 p.2) :
    ∃ bs, Certificate ps bs := by
  induction ps with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨bs, hb⟩ := ih (fun q hq ↦ hs q (List.mem_cons_of_mem p hq))
    refine ⟨Ssz.encode p.1 p.2 (hs p (by simp)) :: bs, ?_, ?_⟩
    · simp only [List.length_cons, hb.1]
    · intro q hq hc
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact hb.2 q hq hc

private theorem certified_layout_length (ps : List (SszType × SszValue))
    (bs : List ByteArray) (hc : Certificate ps bs)
    (hs : ∀ p ∈ ps, Ssz.Serializable p.1 p.2)
    (hi : ∀ p ∈ ps, ∀ h : Ssz.Serializable p.1 p.2,
      (Ssz.encode p.1 p.2 h).size = logicalSize p.1 p.2) :
    (layout ps bs).length = ((ps.map (fun p ↦
      match p.1.fixedSize? with | some w => w | none => 4 + logicalSize p.1 p.2))).sum := by
  rw [layout_length]
  induction ps generalizing bs with
  | nil => cases bs <;> simp_all [Certificate]
  | cons p ps ih =>
    cases bs with
    | nil => exact False.elim (by simpa [Certificate] using hc.1)
    | cons b bs =>
      have hp := hs p (by simp)
      have he := hc.2 (p, b) (by simp) hp
      dsimp only at he
      have hn : b.size = logicalSize p.1 p.2 := by
        rw [← he]
        exact hi p (by simp) hp
      have htail : Certificate ps bs := ⟨by simpa using hc.1,
        fun q hq h ↦ hc.2 q (by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hq) h⟩
      have ht := ih bs htail (fun q hq ↦ hs q (by simp [hq]))
        (fun q hq ↦ hi q (by simp [hq]))
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ht, hn]
      cases hf : p.1.fixedSize? with
      | none => simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]; omega
      | some w =>
        rw [logicalSize_fixed p.1 p.2 hp w hf]
        rfl

private theorem encoded_layout_size (t : SszType) (v : SszValue)
    (h : Ssz.Serializable t v) (ps : List (SszType × SszValue))
    (he : ∀ bs, Certificate ps bs → (Ssz.encode t v h).data.toList = layout ps bs)
    (hs : ∀ p ∈ ps, Ssz.Serializable p.1 p.2)
    (hi : ∀ p ∈ ps, ∀ hc : Ssz.Serializable p.1 p.2,
      (Ssz.encode p.1 p.2 hc).size = logicalSize p.1 p.2) :
    (Ssz.encode t v h).size = (ps.map (fun p ↦
      match p.1.fixedSize? with | some w => w | none => 4 + logicalSize p.1 p.2)).sum := by
  obtain ⟨bs, hc⟩ := child_certificate ps hs
  have hh := congrArg List.length (he bs hc)
  rw [certified_layout_length ps bs hc hs hi] at hh
  simpa only [Array.length_toList, ByteArray.size_data] using hh

private theorem values_size_sum (e : SszType) (xs : List SszValue) :
    ((xs.map (fun x ↦ (e, x))).map (fun p ↦
      match p.1.fixedSize? with | some w => w | none => 4 + logicalSize p.1 p.2)).sum =
    match e.fixedSize? with
    | some w => w * xs.length
    | none => 4 * xs.length + (xs.map (fun x ↦ logicalSize e x)).sum := by
  cases hf : e.fixedSize? <;> induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, hf,
      Nat.mul_add, Nat.mul_one] at ih ⊢
    rw [ih]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem encoded_values_size (t : SszType) (xs : List SszValue)
    (h : Ssz.Serializable t (.list xs)) (e : SszType)
    (he : ∀ bs, Certificate (xs.map (fun x ↦ (e, x))) bs →
      (Ssz.encode t (.list xs) h).data.toList = layout (xs.map (fun x ↦ (e, x))) bs)
    (hs : ∀ x ∈ xs, Ssz.Serializable e x)
    (ih : ∀ x ∈ xs, ∀ (t : SszType) (hc : Ssz.Serializable t x),
      (Ssz.encode t x hc).size = logicalSize t x) :
    (Ssz.encode t (.list xs) h).size =
      match e.fixedSize? with
      | some w => w * xs.length
      | none => 4 * xs.length + (xs.map (fun x ↦ logicalSize e x)).sum := by
  have hp : ∀ p ∈ xs.map (fun x ↦ (e, x)), Ssz.Serializable p.1 p.2 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact hs x hx
  have hi : ∀ p ∈ xs.map (fun x ↦ (e, x)), ∀ hc : Ssz.Serializable p.1 p.2,
      (Ssz.encode p.1 p.2 hc).size = logicalSize p.1 p.2 := by
    intro p hp hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact ih x hx e hc
  rw [encoded_layout_size _ _ h _ he hp hi, values_size_sum]

private theorem encode_size_model (v : SszValue) :
    ∀ (t : SszType) (h : Ssz.Serializable t v),
      (Ssz.encode t v h).size = logicalSize t v := by
  induction v using SszValue.rec
    (motive_2 := fun xs ↦ ∀ x ∈ xs, ∀ (t : SszType) (h : Ssz.Serializable t x),
      (Ssz.encode t x h).size = logicalSize t x) with
  | uint k =>
    intro t h
    have he := Ssz.encode_eq t (.uint k) h
    cases t <;> dsimp only at he
    all_goals first
      | contradiction
      | have hh := congrArg List.length he
        simpa only [logicalSize_recurrence, List.length_map, List.length_range,
          Array.length_toList, ByteArray.size_data, Nat.zero_add] using hh
  | bool b =>
    intro t h
    have he := Ssz.encode_eq t (.bool b) h
    cases t <;> dsimp only at he
    all_goals first
      | contradiction
      | have hh := congrArg List.length he
        simpa only [logicalSize_recurrence, List.length_cons, List.length_nil,
          Array.length_toList, ByteArray.size_data, Nat.zero_add] using hh
  | bytes b =>
    intro t h
    have he := Ssz.encode_eq t (.bytes b) h
    cases t <;> dsimp only at he
    all_goals first
      | contradiction
      | have hh := congrArg List.length he
        simpa only [logicalSize_recurrence, Array.length_toList, ByteArray.size_data,
          Nat.zero_add] using hh
  | list xs ih =>
    intro t h
    have he := Ssz.encode_eq t (.list xs) h
    have hs := (Ssz.serializable_iff t (.list xs)).mp h
    cases t with
    | list e limit =>
      rw [logicalSize_recurrence]
      exact encoded_values_size _ xs h e he hs.2.1 ih
    | progressiveList e =>
      rw [logicalSize_recurrence]
      exact encoded_values_size _ xs h e he hs.1 ih
    | _ => contradiction
  | container xs ih =>
    intro t h
    have he := Ssz.encode_eq t (.container xs) h
    have hs := (Ssz.serializable_iff t (.container xs)).mp h
    cases t <;> dsimp only at he hs
    all_goals first | contradiction | skip
    all_goals
      have hh := encoded_layout_size _ _ h _ he hs.2.1
        (fun p hp hc ↦ ih p.2 (List.of_mem_zip hp).2 p.1 hc)
      rw [hh, logicalSize_recurrence]
  | nil => contradiction
  | cons x xs hx hxs =>
    rename_i y hy t h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx t h
    · exact hxs y hy t h

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def transactionSize (transactions : Array ByteArray) : Nat :=
  4 * transactions.size + (transactions.toList.map ByteArray.size).sum

private def payloadSize (p : ExecutionPayload) : Nat :=
  540 + p.extraData.size + transactionSize p.transactions + 44 * p.withdrawals.size +
    p.blockAccessList.size

private def requestsSize (a : ExecutionRequests) : Nat :=
  20 + 192 * a.deposits.size + 76 * a.withdrawals.size + 116 * a.consolidations.size +
    184 * a.builderDeposits.size + 68 * a.builderExits.size

private def requestSize (q : NewPayloadRequest) : Nat :=
  44 + payloadSize q.executionPayload + 32 * q.versionedHashes.size +
    requestsSize q.executionRequests

private theorem withdrawal_fixed_size :
    STFSpec.Block.Withdrawal.instSszSchema.type.fixedSize? = some 44 := by
  dsimp only [SszSchema.type, STFSpec.Block.Withdrawal.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _),
    SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _)]

private theorem deposit_fixed_size : DepositRequest.instSszSchema.type.fixedSize? = some 192 := by
  dsimp only [SszSchema.type, DepositRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _),
    SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _)]

private theorem withdrawal_request_fixed_size :
    WithdrawalRequest.instSszSchema.type.fixedSize? = some 76 := by
  dsimp only [SszSchema.type, WithdrawalRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _),
    SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _)]

private theorem consolidation_fixed_size :
    ConsolidationRequest.instSszSchema.type.fixedSize? = some 116 := by
  dsimp only [SszSchema.type, ConsolidationRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _),
    SszType.fixedSize?_eq (.byteVector _)]

private theorem builder_deposit_fixed_size :
    BuilderDepositRequest.instSszSchema.type.fixedSize? = some 184 := by
  dsimp only [SszSchema.type, BuilderDepositRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _),
    SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _)]

private theorem builder_exit_fixed_size :
    BuilderExitRequest.instSszSchema.type.fixedSize? = some 68 := by
  dsimp only [SszSchema.type, BuilderExitRequest.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _),
    SszType.fixedSize?_eq (.byteVector _)]

private theorem payload_variable_size : ExecutionPayload.instSszSchema.type.fixedSize? = none := by
  dsimp only [SszSchema.type, ExecutionPayload.instSszSchema]
  simp [SszType.fixedSize?_eq (.progressiveContainer _ _),
    SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _),
    SszType.fixedSize?_eq (.byteList _), SszType.fixedSize?_eq (.progressiveList _),
    SszType.fixedSize?_eq .progressiveByteList]

private theorem requests_variable_size :
    ExecutionRequests.instSszSchema.type.fixedSize? = none := by
  dsimp only [SszSchema.type, ExecutionRequests.instSszSchema]
  simp [SszType.fixedSize?_eq (.progressiveContainer _ _),
    SszType.fixedSize?_eq (.progressiveList _)]

private theorem transactions_logical_size (transactions : Array ByteArray) :
    logicalSize (.progressiveList .progressiveByteList)
      (.list (transactions.toList.map SszValue.bytes)) = transactionSize transactions := by
  rw [logicalSize_recurrence]
  simp only [SszType.fixedSize?_eq .progressiveByteList, List.length_map,
    Array.length_toList, List.map_map, Function.comp_def,
    logicalSize_recurrence .progressiveByteList (.bytes _), transactionSize]

private theorem payload_logical_size (p : ExecutionPayload) :
    logicalSize ExecutionPayload.instSszSchema.type
      (ExecutionPayload.instSszSchema.toValue p) = payloadSize p := by
  change logicalSize (.progressiveContainer (List.replicate 19 true) [
    .byteVector 32, .byteVector 20, .byteVector 32, .byteVector 32,
    .byteVector 256, .byteVector 32, .uint 8, .uint 8, .uint 8, .uint 8,
    .byteList maxExtraDataBytes, .uint 32, .byteVector 32,
    .progressiveList .progressiveByteList,
    .progressiveList STFSpec.Block.Withdrawal.instSszSchema.type,
    .uint 8, .uint 8, .progressiveByteList, .uint 8]) (.container [
      .bytes p.parentHash.toBytes.toByteArray, .bytes p.feeRecipient.toBytes.toByteArray,
      .bytes p.stateRoot.toBytes.toByteArray, .bytes p.receiptsRoot.toBytes.toByteArray,
      .bytes p.logsBloom.toBytes.toByteArray, .bytes p.prevRandao.toBytes.toByteArray,
      .uint p.blockNumber.toNat, .uint p.gasLimit.toNat, .uint p.gasUsed.toNat,
      .uint p.timestamp.toNat, .bytes p.extraData, .uint p.baseFeePerGas.toNat,
      .bytes p.blockHash.toBytes.toByteArray,
      .list (p.transactions.toList.map SszValue.bytes),
      .list (p.withdrawals.toList.map STFSpec.Block.Withdrawal.instSszSchema.toValue),
      .uint p.blobGasUsed.toNat, .uint p.excessBlobGas.toNat, .bytes p.blockAccessList,
      .uint p.slotNumber.toNat]) = _
  rw [logicalSize_recurrence]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, SszType.fixedSize?_eq (.byteVector _),
    SszType.fixedSize?_eq (.uint _), SszType.fixedSize?_eq (.byteList _),
    SszType.fixedSize?_eq (.progressiveList _),
    SszType.fixedSize?_eq .progressiveByteList,
    logicalSize_recurrence (.byteList _) (.bytes _),
    logicalSize_recurrence .progressiveByteList (.bytes _),
    transactions_logical_size, logicalSize_recurrence
      (.progressiveList STFSpec.Block.Withdrawal.instSszSchema.type) (.list _),
    withdrawal_fixed_size, List.length_map, Array.length_toList, payloadSize]
  omega

private theorem requests_logical_size (a : ExecutionRequests) :
    logicalSize ExecutionRequests.instSszSchema.type
      (ExecutionRequests.instSszSchema.toValue a) = requestsSize a := by
  change logicalSize (.progressiveContainer [true, true, true, true, true] [
    .progressiveList DepositRequest.instSszSchema.type,
    .progressiveList WithdrawalRequest.instSszSchema.type,
    .progressiveList ConsolidationRequest.instSszSchema.type,
    .progressiveList BuilderDepositRequest.instSszSchema.type,
    .progressiveList BuilderExitRequest.instSszSchema.type]) (.container [
      .list (a.deposits.toList.map DepositRequest.instSszSchema.toValue),
      .list (a.withdrawals.toList.map WithdrawalRequest.instSszSchema.toValue),
      .list (a.consolidations.toList.map ConsolidationRequest.instSszSchema.toValue),
      .list (a.builderDeposits.toList.map BuilderDepositRequest.instSszSchema.toValue),
      .list (a.builderExits.toList.map BuilderExitRequest.instSszSchema.toValue)]) = _
  rw [logicalSize_recurrence]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, SszType.fixedSize?_eq (.progressiveList _),
    logicalSize_recurrence (.progressiveList _) (.list _), deposit_fixed_size,
    withdrawal_request_fixed_size, consolidation_fixed_size, builder_deposit_fixed_size,
    builder_exit_fixed_size, List.length_map, Array.length_toList, requestsSize]
  omega

private theorem request_logical_size (q : NewPayloadRequest) :
    logicalSize NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue q) = requestSize q := by
  change logicalSize (.container [ExecutionPayload.instSszSchema.type,
    .progressiveList (.byteVector 32), .byteVector 32, ExecutionRequests.instSszSchema.type])
    (.container [ExecutionPayload.instSszSchema.toValue q.executionPayload,
      .list (q.versionedHashes.toList.map (fun h ↦ .bytes h.toBytes.toByteArray)),
      .bytes q.parentBeaconBlockRoot.toBytes.toByteArray,
      ExecutionRequests.instSszSchema.toValue q.executionRequests]) = _
  rw [logicalSize_recurrence]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, payload_variable_size, requests_variable_size,
    SszType.fixedSize?_eq (.progressiveList _), SszType.fixedSize?_eq (.byteVector _),
    payload_logical_size, requests_logical_size,
    logicalSize_recurrence (.progressiveList _) (.list _),
    List.length_map, Array.length_toList, requestSize]
  omega

private theorem request_encoded_size (q : NewPayloadRequest)
    (h : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue q)) :
    (Ssz.encode _ _ h).size = requestSize q :=
  (encode_size_model _ _ h).trans (request_logical_size q)

private theorem input_request_serializable (a : StatelessInput)
    (h : Ssz.Serializable actual.type (actual.toValue a)) :
    Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest) := by
  have hs := ((Ssz.serializable_iff _ _).mp h).2.1
  exact hs (NewPayloadRequest.instSszSchema.type,
    NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest) (by simp)

private theorem input_request_logical_bound (a : StatelessInput)
    (h : Ssz.Serializable actual.type (actual.toValue a)) :
    16 + requestSize a.newPayloadRequest < 2 ^ 32 := by
  have hf := ((Ssz.serializable_iff _ _).mp h).2.2
  change ∀ o ∈ (([NewPayloadRequest.instSszSchema.type,
      ExecutionWitness.instSszSchema.type, .uint 8].zip
    [logicalSize NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest),
     logicalSize ExecutionWitness.instSszSchema.type
      (ExecutionWitness.instSszSchema.toValue a.witness), 8]).foldl
      (fun (s : Nat × List Nat) q ↦ match q.1.fixedSize? with
        | some _ => s
        | none => (s.1 + q.2, s.2 ++ [s.1]))
      (([NewPayloadRequest.instSszSchema.type, ExecutionWitness.instSszSchema.type,
        .uint 8].map (fun f ↦ f.fixedSize?.getD 4)).sum, [])).2, o < 2 ^ 32 at hf
  have hh : [NewPayloadRequest.instSszSchema.type, ExecutionWitness.instSszSchema.type,
      .uint 8].map (fun f ↦ f.fixedSize?.getD 4) = [4, 4, 8] := head_slots
  rw [hh, head_size, emitted_starts] at hf
  rw [request_logical_size] at hf
  exact (outer_start_bound _).mp hf

private theorem input_request_encoded_bound (a : StatelessInput)
    (h : Ssz.Serializable actual.type (actual.toValue a))
    (hr : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest)) :
    16 + (Ssz.encode _ _ hr).size < 2 ^ 32 := by
  rw [request_encoded_size a.newPayloadRequest hr]
  exact input_request_logical_bound a h

end STFSpec.Stateless.Decoder.InputModel

namespace STFSpec.Stateless.Decoder.InputModel

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.InputFrame STFSpec.Stateless.Decoder.LittleEndian

private def widthFour (n : Nat) : List UInt8 :=
  (List.range 4).map (fun i => UInt8.ofNat ((n / 256 ^ i) % 256))

private theorem frame_head (body : Bytes) (length : 16 ≤ body.size) :
    (widthFour (requestStart body) ++ widthFour (witnessStart body)) ++
        (body.extract 8 16).toList = body.toList.take 16 := by
  have slice0 : (body.extract 0 4).size = 4 := by
    rw [Bytes.size_extract, Nat.min_eq_left (by omega)]
  have slice4 : (body.extract 4 8).size = 4 := by
    rw [Bytes.size_extract, Nat.min_eq_left (by omega)]
  have a : widthFour (requestStart body) = (body.extract 0 4).toList :=
    little_endian_digits 4 _ slice0
  have b : widthFour (witnessStart body) = (body.extract 4 8).toList :=
    little_endian_digits 4 _ slice4
  rw [a, b]
  simp only [Bytes.toList_extract, List.drop_zero]
  have first : body.toList.take 4 ++ (body.toList.drop 4).take 4 = body.toList.take 8 :=
    (List.take_add (i := 4) (j := 4)).symm
  have rest : body.toList.take 8 ++ (body.toList.drop 8).take 8 = body.toList.take 16 :=
    (List.take_add (i := 8) (j := 8)).symm
  rw [first, rest]

private theorem frame_tail (body request witness : Bytes) (chain : U64)
    (accepted : readFrame body = .ok (request, witness, chain)) :
    request.toList ++ witness.toList = body.toList.drop 16 := by
  have frame := (readFrame_eq_ok_iff body request witness chain).mp accepted
  obtain ⟨_, _, lower, upper, rq, wi, _⟩ := frame
  rw [rq, wi, Bytes.toList_extract, Bytes.toList_extract]
  have last : ((body.toList.drop (witnessStart body)).take (body.size - witnessStart body)) =
      body.toList.drop (witnessStart body) :=
    List.take_of_length_le (by simp only [List.length_drop, Bytes.length_toList, Nat.le_refl])
  rw [last]
  have all := List.take_append_drop (witnessStart body - 16) (body.toList.drop 16)
  rwa [List.drop_drop, Nat.add_sub_of_le lower] at all

private theorem from_canonical_child_frames (body request witness : Bytes) (a : StatelessInput)
    (accepted : readFrame body = .ok (request, witness, a.chainId))
    (hr : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest))
    (requestBytes : Ssz.encode _ _ hr = request.toByteArray)
    (hw : Ssz.Serializable ExecutionWitness.instSszSchema.type
      (ExecutionWitness.instSszSchema.toValue a.witness))
    (witnessBytes : Ssz.encode _ _ hw = witness.toByteArray) :
    ∃ support : Ssz.Serializable actual.type (actual.toValue a),
      Ssz.CountRecoverable actual.type (actual.toValue a) ∧
        Ssz.encode _ _ support = body.toByteArray

 := by
  have frame := (readFrame_eq_ok_iff body request witness a.chainId).mp accepted
  obtain ⟨head, start, _, _, _, _, chain⟩ := frame
  obtain ⟨second, secondFit⟩ := request_extent body request witness a.chainId accepted
  have lengthKnown : logicalSize NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest) = request.size :=
    (encode_size_model _ _ hr).symm.trans (congrArg ByteArray.size requestBytes)
  have hc : Ssz.Serializable (.uint 8) (.uint a.chainId.toNat) :=
    (Ssz.serializable_iff _ _).mpr ⟨by decide, a.chainId.toNat_lt⟩
  have support : Ssz.Serializable actual.type (actual.toValue a) := by
    rw [Ssz.serializable_iff]
    refine ⟨rfl, ?_, ?_⟩
    · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
        forall_eq_or_imp]
      exact ⟨hr, hw, hc, by simp⟩
    · change ∀ o ∈ [16, 16 + logicalSize NewPayloadRequest.instSszSchema.type
        (NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest)], o < 2 ^ 32
      rw [lengthKnown]
      intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · decide
      · exact secondFit
  refine ⟨support, count_recovery a, ?_⟩
  let chainRaw := body.extract 8 16
  have chainSized : chainRaw.size = 8 := by
    change (body.extract 8 16).size = 8
    rw [Bytes.size_extract, Nat.min_eq_left head]
  have chainDigits : (Ssz.encode (.uint 8) (.uint a.chainId.toNat) hc).data.toList =
      ((List.range 8).map (fun i => UInt8.ofNat ((a.chainId.toNat / 256 ^ i) % 256))) :=
    Ssz.encode_eq _ _ hc
  have chainRestored : Ssz.encode _ _ hc = chainRaw.toByteArray := by
    apply ByteArray.ext
    apply Array.ext'
    rw [chainDigits, chain]
    exact little_endian_digits 8 chainRaw chainSized
  have allBytes := Ssz.encode_eq _ _ support
    [request.toByteArray, witness.toByteArray, chainRaw.toByteArray] (by
      refine ⟨rfl, ?_⟩
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
        forall_eq_or_imp]
      exact ⟨fun _ => requestBytes, fun _ => witnessBytes, fun _ => chainRestored, by simp⟩)
  change (Ssz.encode _ _ support).data.toList =
    ((widthFour 16 ++ widthFour (16 + request.size)) ++ chainRaw.toList) ++
      (request.toList ++ witness.toList) at allBytes
  rw [second, ← start, frame_head body head, frame_tail body request witness a.chainId accepted,
    List.take_append_drop] at allBytes
  exact ByteArray.ext (Array.ext' allBytes)

end STFSpec.Stateless.Decoder.InputModel

namespace STFSpec.Stateless.Decoder.RequestFrame

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.LittleEndian
open STFSpec.Stateless.Decoder.InputModel

private def word (n : Nat) : List UInt8 :=
  (List.range 4).map (fun i => UInt8.ofNat ((n / 256 ^ i) % 256))

private theorem offset_slice (body : Bytes) (atByte : Nat) (bound : atByte + 4 ≤ body.size) :
    word (offset body atByte) = (body.extract atByte (atByte + 4)).toList := by
  apply little_endian_digits 4
  rw [Bytes.size_extract, Nat.min_eq_left bound]
  omega

private theorem offset_range (body : Bytes) (atByte : Nat) : offset body atByte < 2 ^ 32 := by
  have length : (body.extract atByte (atByte + 4)).size ≤ 4 := by
    rw [Bytes.size_extract]
    omega
  exact Nat.lt_of_lt_of_le (Uint.ofLeBytes_lt _)
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem request_head (body : Bytes) (parent : Hash32) (length : 44 ≤ body.size)
    (parentBytes : parent.toBytes = body.extract 8 40) :
    ((word (offset body 0) ++ word (offset body 4)) ++ parent.toBytes.toList) ++
      word (offset body 40) = body.toList.take 44 := by
  rw [offset_slice body 0 (by omega), offset_slice body 4 (by omega),
    offset_slice body 40 (by omega), parentBytes]
  simp only [Bytes.toList_extract, List.drop_zero]
  have first : body.toList.take 4 ++ (body.toList.drop 4).take 4 = body.toList.take 8 :=
    (List.take_add (i := 4) (j := 4)).symm
  have middle : body.toList.take 8 ++ (body.toList.drop 8).take 32 = body.toList.take 40 :=
    (List.take_add (i := 8) (j := 32)).symm
  have last : body.toList.take 40 ++ (body.toList.drop 40).take 4 = body.toList.take 44 :=
    (List.take_add (i := 40) (j := 4)).symm
  rw [first, middle, last]

private theorem request_tail (body : Bytes) (p h r : Nat)
    (ordered : p ≤ h) (later : h ≤ r) :
    ((body.extract p h).toList ++ (body.extract h r).toList) ++
      (body.extract r body.size).toList = body.toList.drop p := by
  simp only [Bytes.toList_extract]
  have tail : ((body.toList.drop r).take (body.size - r)) = body.toList.drop r :=
    List.take_of_length_le (by simp only [List.length_drop, Bytes.length_toList, Nat.le_refl])
  rw [tail, List.append_assoc]
  have rest := List.take_append_drop (r - h) (body.toList.drop h)
  rw [List.drop_drop, Nat.add_sub_of_le later] at rest
  rw [rest]
  have all := List.take_append_drop (h - p) (body.toList.drop p)
  rwa [List.drop_drop, Nat.add_sub_of_le ordered] at all

private def assemble (slices : RequestSlices) (payload : ExecutionPayload) (requests : ExecutionRequests) :
    NewPayloadRequest := ⟨payload, slices.hashes.toArray, slices.parent, requests⟩

private theorem framed_request_canonical (body : Bytes) (slices : RequestSlices)
    (framed : readFrame body = .ok slices) (payload : ExecutionPayload) (requests : ExecutionRequests)
    (hp : Ssz.Serializable ExecutionPayload.instSszSchema.type
      (ExecutionPayload.instSszSchema.toValue payload))
    (payloadBytes : Ssz.encode _ _ hp = slices.payload.toByteArray)
    (hr : Ssz.Serializable ExecutionRequests.instSszSchema.type
      (ExecutionRequests.instSszSchema.toValue requests))
    (requestsBytes : Ssz.encode _ _ hr = slices.requests.toByteArray) :
    let a := assemble slices payload requests
    ∃ support : Ssz.Serializable NewPayloadRequest.instSszSchema.type (NewPayloadRequest.instSszSchema.toValue a),
      Ssz.encode _ _ support = body.toByteArray := by
  cases slices with
  | mk payloadWire hashes parent requestsWire =>
    dsimp only
    obtain ⟨head, first, beforeHashes, beforeRequests, endBound, aligned, eqPayload, eqHashes, parentBytes,
      eqRequests⟩ := (readFrame_exact body ⟨payloadWire, hashes, parent, requestsWire⟩).mp framed
    dsimp only at eqPayload eqHashes parentBytes eqRequests
    subst payloadWire hashes requestsWire
    let pWire := body.extract (offset body 0) (offset body 4)
    let hWire := body.extract (offset body 4) (offset body 40)
    let rWire := body.extract (offset body 40) body.size
    let hashValues := SszValue.list ((hashChunks hWire).map (fun h => .bytes h.toBytes.toByteArray))
    have hh : Ssz.Serializable (.progressiveList (.byteVector 32)) hashValues :=
      hash_slice_supported hWire
    have hashBytes : Ssz.encode _ _ hh = hWire.toByteArray :=
      hash_slice_encode_exact hWire aligned hh
    have hParent : Ssz.Serializable (.byteVector 32) (.bytes parent.toBytes.toByteArray) :=
      (Ssz.serializable_iff _ _).mpr ((Bytes.size_toByteArray _).trans (Hash32.size_toBytes parent))
    have parentRestored : Ssz.encode _ _ hParent = parent.toBytes.toByteArray :=
      ByteArray.ext (Array.ext' (Ssz.encode_eq _ _ hParent))
    have pSize : logicalSize ExecutionPayload.instSszSchema.type
        (ExecutionPayload.instSszSchema.toValue payload) = pWire.size :=
      (encode_size_model _ _ hp).symm.trans (congrArg ByteArray.size payloadBytes)
    have hSize : logicalSize (.progressiveList (.byteVector 32)) hashValues = hWire.size :=
      (encode_size_model _ _ hh).symm.trans (congrArg ByteArray.size hashBytes)
    have second : 44 + pWire.size = offset body 4 := by
      change 44 + (body.extract _ _).size = _
      rw [Bytes.size_extract, Nat.min_eq_left (Nat.le_trans beforeRequests endBound), first]
      omega
    have third : 44 + pWire.size + hWire.size = offset body 40 := by
      rw [second]
      change offset body 4 + (body.extract _ _).size = _
      rw [Bytes.size_extract, Nat.min_eq_left endBound]
      omega
    have support : Ssz.Serializable NewPayloadRequest.instSszSchema.type
        (NewPayloadRequest.instSszSchema.toValue
          (assemble ⟨pWire, hashChunks hWire, parent, rWire⟩ payload requests)) := by
      rw [Ssz.serializable_iff]
      refine ⟨rfl, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, forall_eq_or_imp]
        exact ⟨hp, hh, hParent, hr, by simp⟩
      · change ∀ o ∈ [44, 44 + logicalSize ExecutionPayload.instSszSchema.type
          (ExecutionPayload.instSszSchema.toValue payload),
          44 + logicalSize ExecutionPayload.instSszSchema.type
            (ExecutionPayload.instSszSchema.toValue payload) +
            logicalSize (.progressiveList (.byteVector 32)) hashValues], o < 2 ^ 32
        rw [pSize, hSize, third, second]
        intro o member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · decide
        · exact offset_range body 4
        · exact offset_range body 40
    refine ⟨support, ?_⟩
    have allBytes := Ssz.encode_eq _ _ support
      [pWire.toByteArray, hWire.toByteArray, parent.toBytes.toByteArray, rWire.toByteArray] (by
        refine ⟨rfl, ?_⟩
        simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, forall_eq_or_imp]
        exact ⟨fun _ => payloadBytes, fun _ => hashBytes, fun _ => parentRestored, fun _ => requestsBytes, by simp⟩)
    change (Ssz.encode _ _ support).data.toList =
      (((word 44 ++ word (44 + pWire.size)) ++ parent.toBytes.toList) ++
        word (44 + pWire.size + hWire.size)) ++
        ((pWire.toList ++ hWire.toList) ++ rWire.toList) at allBytes
    have tail : (pWire.toList ++ hWire.toList) ++ rWire.toList = body.toList.drop 44 := by
      have tail := request_tail body _ _ _ beforeHashes beforeRequests
      simpa only [pWire, hWire, rWire, first] using tail
    rw [third, second, ← first, request_head body parent head parentBytes,
      tail, List.take_append_drop] at allBytes
    exact ByteArray.ext (Array.ext' allBytes)

end STFSpec.Stateless.Decoder.RequestFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec

private def Fits (size start : Nat) : List Nat → Prop
  | [] => start ≤ size
  | next :: remaining => start ≤ next ∧ Fits size next remaining

private def slices (body : Bytes) (start : Nat) : List Nat → List Bytes
  | [] => [body.extract start body.size]
  | next :: remaining => body.extract start next :: slices body next remaining

private theorem readSlices_eq_some_iff (body : Bytes) (start : Nat) (offsets : List Nat)
    (result : List Bytes) :
    readSlices body start offsets = some result ↔
      Fits body.size start offsets ∧ result = slices body start offsets := by
  induction offsets generalizing start result with
  | nil =>
    by_cases h : start ≤ body.size <;> simp [readSlices, Fits, slices, h, eq_comm]
  | cons next remaining ih =>
    by_cases h : start ≤ next
    · simp only [readSlices, Fits, slices, h, ite_true, true_and, Option.map_eq_some_iff]
      constructor
      · rintro ⟨suffix, checked, rfl⟩
        obtain ⟨fit, rfl⟩ := (ih next suffix).mp checked
        exact ⟨fit, rfl⟩
      · rintro ⟨fit, rfl⟩
        exact ⟨slices body next remaining, (ih next _).mpr ⟨fit, rfl⟩, rfl⟩
    · simp [readSlices, Fits, h]

private theorem readFrame_eq_ok_iff (body : Bytes) (result : List Bytes) :
    let first := offsetAt body 0
    let later := laterOffsets body first
    readFrame body = .ok result ↔
      (body.size = 0 ∧ result = []) ∨
      (4 ≤ first ∧ first % 4 = 0 ∧ first ≤ body.size ∧
        Fits body.size first later ∧ result = slices body first later) := by
  unfold readFrame
  simp only [readSlicesTail_eq]
  split
  · next empty =>
    have outside : ¬ (4 ≤ offsetAt body 0 ∧ offsetAt body 0 ≤ body.size) := by omega
    simp only [empty, true_and, Except.ok.injEq]
    constructor
    · intro h
      exact Or.inl h.symm
    · rintro (h | ⟨lower, _, upper, _⟩)
      · exact h.symm
      · exact False.elim (outside ⟨lower, by simpa only [empty] using upper⟩)
  · next nonempty =>
    simp only [nonempty, false_and, false_or]
    split
    · next invalid =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨lower, aligned, upper, _⟩
      omega
    · next valid =>
      have lower : 4 ≤ offsetAt body 0 := by omega
      have aligned : offsetAt body 0 % 4 = 0 := by omega
      have upper : offsetAt body 0 ≤ body.size := by omega
      simp only [lower, aligned, upper, true_and]
      rw [← readSlices_eq_some_iff]
      cases readSlices body (offsetAt body 0) (laterOffsets body (offsetAt body 0)) <;> simp

private theorem slices_count (body : Bytes) (start : Nat) (offsets : List Nat) :
    (slices body start offsets).length = offsets.length + 1 := by
  induction offsets generalizing start with
  | nil => rfl
  | cons next rest ih => simp [slices, ih]

private theorem readFrame_count (body : Bytes) (result : List Bytes)
    (accepted : readFrame body = .ok result) :
    result.length = offsetAt body 0 / 4 := by
  rcases (readFrame_eq_ok_iff body result).mp accepted with ⟨empty, rfl⟩ | ⟨lower, _, _, _, rfl⟩
  · have size : (body.extract 0 (4 * 0 + 4)).size = 0 := by
      simp [Bytes.size_extract, empty]
    have offset := Uint.ofLeBytes_lt (body.extract 0 (4 * 0 + 4))
    simp only [size, Nat.mul_zero, Nat.pow_zero, Nat.lt_one_iff] at offset
    unfold offsetAt
    rw [offset]
    rfl
  · rw [slices_count]
    simp only [laterOffsets, List.length_map, List.length_range]
    omega

private theorem complete_offset_width (body : Bytes) (headSize i : Nat)
    (last : headSize ≤ body.size) (inside : i < headSize / 4) :
    (body.extract (4 * i) (4 * i + 4)).size = 4 := by
  have bound : 4 * i + 4 ≤ body.size := by omega
  rw [Bytes.size_extract, Nat.min_eq_left bound]
  omega

private theorem slices_concat (body : Bytes) (start : Nat) (offsets : List Nat)
    (fit : Fits body.size start offsets) :
    (slices body start offsets).flatMap Bytes.toList = body.toList.drop start := by
  induction offsets generalizing start with
  | nil =>
    simp only [slices, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bytes.toList_extract]
    exact List.take_of_length_le (by simp only [List.length_drop, Bytes.length_toList, Nat.le_refl])
  | cons next rest ih =>
    have ordered : start ≤ next := fit.1
    have split : ((body.toList.drop start).drop (next - start)) = body.toList.drop next := by
      rw [List.drop_drop, Nat.add_sub_of_le ordered]
    simp only [slices, List.flatMap_cons, Bytes.toList_extract]
    rw [ih next fit.2, ← split, List.take_append_drop]

private theorem readFrame_partition (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    parts.flatMap Bytes.toList = body.toList.drop (offsetAt body 0) := by
  rcases (readFrame_eq_ok_iff body parts).mp accepted with ⟨empty, rfl⟩ | ⟨_, _, _, fit, rfl⟩
  · have noBytes : body.toList = [] := List.length_eq_zero_iff.mp
      ((Bytes.length_toList body).trans empty)
    simp [noBytes]
  · exact slices_concat body _ _ fit

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec

private def tableOffsets (body : Bytes) : List Nat :=
  if body.size = 0 then []
  else offsetAt body 0 :: laterOffsets body (offsetAt body 0)

private def rebuiltStarts (cursor : Nat) : List Nat → List Nat
  | [] => []
  | size :: sizes => cursor :: rebuiltStarts (cursor + size) sizes

private theorem fits_start_le (bodySize start : Nat) (later : List Nat)
    (fit : Fits bodySize start later) : start ≤ bodySize := by
  induction later generalizing start with
  | nil => exact fit
  | cons next rest ih => exact Nat.le_trans fit.1 (ih next fit.2)

private theorem extract_exact_size (body : Bytes) (start stop : Nat)
    (upper : stop ≤ body.size) : (body.extract start stop).size = stop - start := by
  rw [Bytes.size_extract, Nat.min_eq_left upper]

private theorem slices_rebuild (body : Bytes) (start : Nat) (later : List Nat)
    (fit : Fits body.size start later) :
    rebuiltStarts start ((slices body start later).map Bytes.size) = start :: later := by
  induction later generalizing start with
  | nil => rfl
  | cons next rest ih =>
    have size := extract_exact_size body start next (fits_start_le body.size next rest fit.2)
    simp only [slices, List.map_cons, rebuiltStarts, size, Nat.add_sub_of_le fit.1]
    rw [ih next fit.2]

private theorem slices_sum (body : Bytes) (start : Nat) (later : List Nat)
    (fit : Fits body.size start later) :
    ((slices body start later).map Bytes.size).sum = body.size - start := by
  induction later generalizing start with
  | nil => simp only [slices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, extract_exact_size body start body.size (Nat.le_refl _)]
  | cons next rest ih =>
    have ordered : start ≤ next := fit.1
    have upper := fits_start_le body.size next rest fit.2
    simp only [slices, List.map_cons, List.sum_cons, extract_exact_size body start next upper,
      ih next fit.2]
    omega

private theorem offsetAt_lt (body : Bytes) (i : Nat) : offsetAt body i < 2 ^ 32 := by
  have size : (body.extract (4 * i) (4 * i + 4)).size ≤ 4 := by
    rw [Bytes.size_extract]
    have hi := Nat.min_le_left (4 * i + 4) body.size
    omega
  unfold offsetAt
  exact Nat.lt_of_lt_of_le (Uint.ofLeBytes_lt _)
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem tableOffsets_fit (body : Bytes) (start : Nat)
    (h : start ∈ tableOffsets body) : start < 2 ^ 32 := by
  unfold tableOffsets at h
  split at h
  · simp at h
  · rw [List.mem_cons] at h
    rcases h with same | later
    · simpa only [same] using offsetAt_lt body 0
    · rcases List.mem_map.mp later with ⟨index, _, rfl⟩
      exact offsetAt_lt body (index + 1)

private theorem accepted_emitted_starts (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    rebuiltStarts (4 * parts.length) (parts.map Bytes.size) = tableOffsets body := by
  rcases (readFrame_eq_ok_iff body parts).mp accepted with ⟨empty, rfl⟩ |
    ⟨lower, aligned, upper, fit, same⟩
  · simp [rebuiltStarts, tableOffsets, empty]
  · have head : 4 * parts.length = offsetAt body 0 := by
      rw [readFrame_count body parts accepted]
      omega
    have nonempty : body.size ≠ 0 := by omega
    rw [head, same, slices_rebuild body _ _ fit]
    simp [tableOffsets, nonempty]

private theorem accepted_emitted_starts_fit (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) (start : Nat)
    (emitted : start ∈ rebuiltStarts (4 * parts.length) (parts.map Bytes.size)) :
    start < 2 ^ 32 := by
  rw [accepted_emitted_starts body parts accepted] at emitted
  exact tableOffsets_fit body start emitted

private theorem accepted_wire_size (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    4 * parts.length + (parts.map Bytes.size).sum = body.size := by
  rcases (readFrame_eq_ok_iff body parts).mp accepted with ⟨empty, rfl⟩ |
    ⟨_, aligned, upper, fit, same⟩
  · simp [empty]
  · have head : 4 * parts.length = offsetAt body 0 := by
      rw [readFrame_count body parts accepted]
      omega
    rw [head, same, slices_sum body _ _ fit, Nat.add_sub_of_le upper]

private def appendStart (acc : Nat × List Nat) (size : Nat) : Nat × List Nat :=
  (acc.1 + size, acc.2 ++ [acc.1])

private theorem fold_rebuiltStarts (sizes : List Nat) (cursor : Nat) (previous : List Nat) :
    (sizes.foldl appendStart (cursor, previous)).2 = previous ++ rebuiltStarts cursor sizes := by
  induction sizes generalizing cursor previous with
  | nil => simp [rebuiltStarts]
  | cons size rest ih =>
    simp only [List.foldl_cons, appendStart, rebuiltStarts, ih, List.append_assoc,
      List.singleton_append]

private def rawByteValues (parts : List Bytes) : SszValue :=
  .list (parts.map fun part => .bytes part.toByteArray)

private def rawBytePairs (elem : SszType) (parts : List Bytes) : List (SszType × SszValue) :=
  parts.map fun part => (elem, .bytes part.toByteArray)

private def rawByteHead (elem : SszType) (parts : List Bytes) : Nat :=
  ((rawBytePairs elem parts).map (fun q => q.1.fixedSize?.getD 4)).sum

private theorem rawByteHead_eq (elem : SszType) (isVariable : elem.fixedSize? = none)
    (parts : List Bytes) : rawByteHead elem parts = 4 * parts.length := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
    simp only [rawByteHead, rawBytePairs, List.map_cons, List.sum_cons, isVariable,
      Option.getD_none, List.length_cons] at *
    omega

private def advanceVariable (acc : Nat × List Nat)
    (q : (SszType × SszValue) × Nat) : Nat × List Nat :=
  match q.1.1.fixedSize? with
  | some _ => acc
  | none => appendStart acc q.2

private theorem advanceVariable_eq :
    advanceVariable = (fun (acc : Nat × List Nat) (q : (SszType × SszValue) × Nat) =>
      match q.1.1.fixedSize? with
      | some _ => acc
      | none => (acc.1 + q.2, acc.2 ++ [acc.1])) := rfl

private theorem rawByteFold_eq (elem : SszType) (isVariable : elem.fixedSize? = none)
    (parts : List Bytes) (acc : Nat × List Nat) :
    (((rawBytePairs elem parts).zip (parts.map Bytes.size)).foldl advanceVariable acc) =
      (parts.map Bytes.size).foldl appendStart acc := by
  induction parts generalizing acc with
  | nil => rfl
  | cons part rest ih =>
    simp only [rawBytePairs, List.map_cons, List.zip_cons_cons, List.foldl_cons,
      advanceVariable, isVariable]
    exact ih _

private theorem admitted_rawByteStarts (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) (elem : SszType)
    (isVariable : elem.fixedSize? = none) (start : Nat)
    (emitted : start ∈ (((rawBytePairs elem parts).zip
      (parts.map Bytes.size)).foldl advanceVariable (rawByteHead elem parts, [])).2) :
    start < 2 ^ 32 := by
  rw [rawByteHead_eq elem isVariable, rawByteFold_eq elem isVariable, fold_rebuiltStarts,
    List.nil_append] at emitted
  exact accepted_emitted_starts_fit body parts accepted start emitted

private theorem byteList_member_supported (parts : List Bytes) (bound : Nat)
    (whereFits : ∀ part ∈ parts, part.size ≤ bound)
    (x : SszValue) (member : x ∈ parts.map (fun p => SszValue.bytes p.toByteArray)) :
    Ssz.Serializable (.byteList bound) x := by
  rcases List.mem_map.mp member with ⟨part, present, rfl⟩
  rw [Ssz.serializable_iff]
  exact whereFits part present

private theorem byteList_supported (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) (limit bound : Nat)
    (count : parts.length ≤ limit) (whereFits : ∀ part ∈ parts, part.size ≤ bound) :
    Ssz.Serializable (.list (.byteList bound) limit) (rawByteValues parts) := by
  rw [Ssz.serializable_iff]
  simp only [rawByteValues, List.map_map, Function.comp_def, List.length_map,
    Bytes.size_toByteArray]
  refine ⟨count, byteList_member_supported parts bound whereFits, ?_⟩
  intro start emitted
  apply admitted_rawByteStarts body parts accepted (.byteList bound)
    (by rw [SszType.fixedSize?_eq]) start
  simp only [rawByteHead, rawBytePairs, List.map_map, Function.comp_def, advanceVariable_eq]
  with_unfolding_all exact emitted

private theorem progressiveByteList_supported (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) (bound : Nat)
    (whereFits : ∀ part ∈ parts, part.size ≤ bound) :
    Ssz.Serializable (.progressiveList (.byteList bound)) (rawByteValues parts) := by
  rw [Ssz.serializable_iff]
  simp only [rawByteValues, List.map_map, Function.comp_def, Bytes.size_toByteArray]
  refine ⟨byteList_member_supported parts bound whereFits, ?_⟩
  intro start emitted
  apply admitted_rawByteStarts body parts accepted (.byteList bound)
    (by rw [SszType.fixedSize?_eq]) start
  simp only [rawByteHead, rawBytePairs, List.map_map, Function.comp_def, advanceVariable_eq]
  with_unfolding_all exact emitted

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec

private def word (n : Nat) : List UInt8 :=
  (List.range 4).map (fun i => UInt8.ofNat ((n / 256 ^ i) % 256))

private def appendVariableBytes (state : Nat × List UInt8 × List UInt8)
    (q : (SszType × SszValue) × ByteArray) : Nat × List UInt8 × List UInt8 :=
  match q.1.1.fixedSize? with
  | some _ => (state.1, state.2.1 ++ q.2.data.toList, state.2.2)
  | none => (state.1 + q.2.size, state.2.1 ++ word state.1, state.2.2 ++ q.2.data.toList)

private theorem appendVariableBytes_eq :
    appendVariableBytes = (fun (state : Nat × List UInt8 × List UInt8)
        (q : (SszType × SszValue) × ByteArray) =>
      match q.1.1.fixedSize? with
      | some _ => (state.1, state.2.1 ++ q.2.data.toList, state.2.2)
      | none => (state.1 + q.2.size, state.2.1 ++
          (List.range 4).map (fun i => UInt8.ofNat ((state.1 / 256 ^ i) % 256)),
          state.2.2 ++ q.2.data.toList)) := rfl

private theorem byteList_certificate (parts : List Bytes) (bound : Nat) :
    ∀ q ∈ (rawBytePairs (.byteList bound) parts).zip (parts.map Bytes.toByteArray),
      ∀ member : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 member = q.2 := by
  induction parts with
  | nil => simp [rawBytePairs]
  | cons part rest ih =>
    intro q membership support
    simp only [rawBytePairs, List.map_cons, List.zip_cons_cons, List.mem_cons] at membership
    rcases membership with rfl | inRest
    · exact ByteArray.ext (Array.toList_inj.mp (Ssz.encode_eq _ _ support))
    · exact ih q inRest support

private theorem byteList_layout (elem : SszType) (isVariable : elem.fixedSize? = none)
    (parts : List Bytes) (cursor : Nat) (head tail : List UInt8) :
    let layout := ((rawBytePairs elem parts).zip (parts.map Bytes.toByteArray)).foldl
      appendVariableBytes (cursor, head, tail)
    layout.2.1 ++ layout.2.2 =
      (head ++ (rebuiltStarts cursor (parts.map Bytes.size)).flatMap word) ++
        (tail ++ parts.flatMap Bytes.toList) := by
  induction parts generalizing cursor head tail with
  | nil => simp [rawBytePairs, rebuiltStarts]
  | cons part rest ih =>
    simp only [rawBytePairs, List.map_cons, List.zip_cons_cons, List.foldl_cons,
      appendVariableBytes, isVariable, Bytes.size_toByteArray, Bytes.toList_toByteArray,
      rebuiltStarts, List.flatMap_cons]
    simpa only [rawBytePairs, List.append_assoc] using
      ih (cursor + part.size) (head ++ word cursor) (tail ++ part.toList)

private theorem ordinaryByteList_encode (parts : List Bytes) (limit bound : Nat)
    (h : Ssz.Serializable (.list (.byteList bound) limit) (rawByteValues parts)) :
    (Ssz.encode _ _ h).data.toList =
      (rebuiltStarts (4 * parts.length) (parts.map Bytes.size)).flatMap word ++
        parts.flatMap Bytes.toList := by
  have isVariable : (SszType.byteList bound).fixedSize? = none := by rw [SszType.fixedSize?_eq]
  have equalLength :
      ((parts.map (fun p => SszValue.bytes p.toByteArray)).map
        (fun x => (SszType.byteList bound, x))).length = (parts.map Bytes.toByteArray).length := by
    simp only [List.length_map]
  have cert := byteList_certificate parts bound
  have wire := Ssz.encode_eq _ _ h (parts.map Bytes.toByteArray) ⟨equalLength, by
    simpa only [rawBytePairs, List.map_map, Function.comp_def] using cert⟩
  have layout := byteList_layout (.byteList bound) isVariable parts
    (rawByteHead (.byteList bound) parts) [] []
  dsimp only at layout
  conv at layout =>
    rhs
    rw [rawByteHead_eq _ isVariable, List.nil_append, List.nil_append]
  rw [wire]
  simp only [List.map_map, Function.comp_def]
  simp only [rawByteHead, rawBytePairs, List.map_map, Function.comp_def,
    appendVariableBytes_eq] at layout
  with_unfolding_all exact layout

private theorem progressiveByteList_encode (parts : List Bytes) (bound : Nat)
    (h : Ssz.Serializable (.progressiveList (.byteList bound)) (rawByteValues parts)) :
    (Ssz.encode _ _ h).data.toList =
      (rebuiltStarts (4 * parts.length) (parts.map Bytes.size)).flatMap word ++
        parts.flatMap Bytes.toList := by
  have isVariable : (SszType.byteList bound).fixedSize? = none := by rw [SszType.fixedSize?_eq]
  have equalLength :
      ((parts.map (fun p => SszValue.bytes p.toByteArray)).map
        (fun x => (SszType.byteList bound, x))).length = (parts.map Bytes.toByteArray).length := by
    simp only [List.length_map]
  have cert := byteList_certificate parts bound
  have wire := Ssz.encode_eq _ _ h (parts.map Bytes.toByteArray) ⟨equalLength, by
    simpa only [rawBytePairs, List.map_map, Function.comp_def] using cert⟩
  have layout := byteList_layout (.byteList bound) isVariable parts
    (rawByteHead (.byteList bound) parts) [] []
  dsimp only at layout
  conv at layout =>
    rhs
    rw [rawByteHead_eq _ isVariable, List.nil_append, List.nil_append]
  rw [wire]
  simp only [List.map_map, Function.comp_def]
  simp only [rawByteHead, rawBytePairs, List.map_map, Function.comp_def,
    appendVariableBytes_eq] at layout
  with_unfolding_all exact layout

private theorem starts_wire_size (parts : List Bytes) (cursor : Nat) :
    ((rebuiltStarts cursor (parts.map Bytes.size)).flatMap word).length = 4 * parts.length := by
  induction parts generalizing cursor with
  | nil => rfl
  | cons part rest ih =>
    simp only [List.map_cons, rebuiltStarts, List.flatMap_cons, List.length_append, word,
      List.length_map, List.length_range, List.length_cons]
    have tail := ih (cursor + part.size)
    omega

private theorem complete_layout_size (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    ((rebuiltStarts (4 * parts.length) (parts.map Bytes.size)).flatMap word ++
      parts.flatMap Bytes.toList).length = body.size := by
  rw [List.length_append, starts_wire_size, List.length_flatMap]
  simp only [Bytes.length_toList]
  exact accepted_wire_size body parts accepted

private theorem progressiveByteList_encode_size (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) (bound : Nat)
    (h : Ssz.Serializable (.progressiveList (.byteList bound)) (rawByteValues parts)) :
    (Ssz.encode _ _ h).size = body.size := by
  change (Ssz.encode _ _ h).data.size = _
  rw [← Array.length_toList, progressiveByteList_encode]
  exact complete_layout_size body parts accepted

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private theorem bounded_iff (limit : Nat) (parts : List Bytes) :
    bounded limit parts = true ↔ ∀ b ∈ parts.map Bytes.toByteArray, b.size ≤ limit := by
  simp only [bounded, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h b member
    have ⟨raw, inParts, equal⟩ := List.mem_map.mp member
    rw [← equal, Bytes.size_toByteArray]
    exact h raw inParts
  · intro h b member
    have inParts := h b.toByteArray (List.mem_map_of_mem member)
    exact (Bytes.size_toByteArray b) ▸ inParts

private theorem limitsHold_iff (fields : WitnessLists) :
    limitsHold fields = true ↔ ExecutionWitness.instSszSchema.valid (witnessOfLists fields) := by
  simp only [limitsHold, Bool.and_eq_true, decide_eq_true_eq, bounded_iff]
  change (((_ ∧ _) ∧ fields.headers.length ≤ maxWitnessHeaders) ∧ _) ↔ _
  dsimp only [ExecutionWitness.instSszSchema, SszSchema.valid, witnessOfLists]
  simp only [List.size_toArray, List.length_map, and_assoc]

private theorem decodeWitness_exact (body : Bytes) (witness : ExecutionWitness) :
    decodeWitnessBody body = .ok witness ↔
      ∃ fields, readWitnessLists body = .ok fields ∧
        ExecutionWitness.instSszSchema.valid (witnessOfLists fields) ∧ witness = witnessOfLists fields := by
  cases h : readWitnessLists body with
  | error error => simp [decodeWitnessBody, h]
  | ok fields =>
    simp only [decodeWitnessBody, h, Except.ok.injEq, exists_eq_left']
    by_cases valid : limitsHold fields = true
    · have hvalid := (limitsHold_iff fields).mp valid
      simp only [valid, ite_true, Except.ok.injEq, hvalid, true_and]
      exact eq_comm
    · have invalid : ¬ ExecutionWitness.instSszSchema.valid (witnessOfLists fields) :=
        fun hvalid => valid ((limitsHold_iff fields).mpr hvalid)
      simp [valid, invalid]

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private theorem readWitnessLists_layout (body : Bytes) (fields : WitnessLists) :
    let stateStart := offsetAt body 0
    let codeStart := offsetAt body 1
    let headerStart := offsetAt body 2
    readWitnessLists body = .ok fields ↔
      12 ≤ body.size ∧ stateStart = 12 ∧ stateStart ≤ codeStart ∧
      codeStart ≤ headerStart ∧ headerStart ≤ body.size ∧
      readFrame (body.extract stateStart codeStart) = .ok fields.state ∧
      readFrame (body.extract codeStart headerStart) = .ok fields.codes ∧
      readFrame (body.extract headerStart body.size) = .ok fields.headers := by
  dsimp only
  unfold readWitnessLists
  split
  · next short =>
    change Except.error SszError.length = .ok fields ↔ _
    simp [show ¬ 12 ≤ body.size from by omega]
  · next notShort =>
    have head : 12 ≤ body.size := by omega
    dsimp only
    split
    · next invalid =>
      simp only [head, true_and]
      constructor
      · intro impossible
        contradiction
      · rintro ⟨state, code, header, bound, _⟩
        omega
    · next valid =>
      have state : offsetAt body 0 = 12 := by omega
      have code : offsetAt body 0 ≤ offsetAt body 1 := by omega
      have header : offsetAt body 1 ≤ offsetAt body 2 := by omega
      have bound : offsetAt body 2 ≤ body.size := by omega
      have code' : 12 ≤ offsetAt body 1 := state ▸ code
      simp only [head, state, code', header, bound, true_and]
      cases fields with
      | mk stateBytes codeBytes headerBytes =>
        cases hs : readFrame (body.extract 12 (offsetAt body 1)) <;>
          cases hc : readFrame (body.extract (offsetAt body 1) (offsetAt body 2)) <;>
          cases hh : readFrame (body.extract (offsetAt body 2) body.size) <;>
          simp [bind, Except.bind, pure, Except.pure, WitnessLists.mk.injEq]

private theorem witness_slices_extents (body : Bytes) (fields : WitnessLists)
    (accepted : readWitnessLists body = .ok fields) :
    let first := offsetAt body 0
    let second := offsetAt body 1
    let third := offsetAt body 2
    let stateSize := (body.extract first second).size
    let codeSize := (body.extract second third).size
    let headerSize := (body.extract third body.size).size
    12 + stateSize = second ∧ 12 + stateSize + codeSize = third ∧
      12 + stateSize + codeSize + headerSize = body.size ∧
      second < 2 ^ 32 ∧ third < 2 ^ 32 := by
  obtain ⟨_, state, code, header, bound, _, _, _⟩ := (readWitnessLists_layout body fields).mp accepted
  dsimp only
  rw [Bytes.size_extract, Bytes.size_extract, Bytes.size_extract, Nat.min_self,
    Nat.min_eq_left (Nat.le_trans header bound), Nat.min_eq_left bound, state]
  exact ⟨by omega, by omega, by omega, offsetAt_lt body 1, offsetAt_lt body 2⟩

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.InputModel

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.VariableList

private theorem witness_value (fields : WitnessLists) :
    ExecutionWitness.instSszSchema.toValue (witnessOfLists fields) =
      .container [rawByteValues fields.state, rawByteValues fields.codes, rawByteValues fields.headers] := by
  simp only [SszSchema.toValue, witnessOfLists,
    rawByteValues, List.map_map, Function.comp_def]

private theorem decodedWitness_serializable (body : Bytes) (witness : ExecutionWitness)
    (accepted : decodeWitnessBody body = .ok witness) :
    Ssz.Serializable ExecutionWitness.instSszSchema.type
      (ExecutionWitness.instSszSchema.toValue witness) := by
  obtain ⟨fields, read, valid, rfl⟩ := (decodeWitness_exact body witness).mp accepted
  have limits := (limitsHold_iff fields).mpr valid
  simp only [limitsHold, Bool.and_eq_true, decide_eq_true_eq, bounded, List.all_eq_true] at limits
  rcases limits with ⟨⟨⟨stateLimit, codeLimit⟩, headerCount⟩, headerLimit⟩
  have layout := (readWitnessLists_layout body fields).mp read
  obtain ⟨_, _, _, _, _, stateFrame, codeFrame, headerFrame⟩ := layout
  let stateType := SszType.progressiveList (.byteList maxBytesPerWitnessNode)
  let codeType := SszType.progressiveList (.byteList maxBytesPerCode)
  let headerType := SszType.list (.byteList maxBytesPerHeader) maxWitnessHeaders
  have stateSupport : Ssz.Serializable stateType (rawByteValues fields.state) :=
    progressiveByteList_supported _ _ stateFrame _ stateLimit
  have codeSupport : Ssz.Serializable codeType (rawByteValues fields.codes) :=
    progressiveByteList_supported _ _ codeFrame _ codeLimit
  have headerSupport : Ssz.Serializable headerType (rawByteValues fields.headers) :=
    byteList_supported _ _ headerFrame _ _ headerCount headerLimit
  have stateSize : logicalSize stateType (rawByteValues fields.state) =
      (body.extract (offsetAt body 0) (offsetAt body 1)).size :=
    (encode_size_model _ _ stateSupport).symm.trans
      (progressiveByteList_encode_size _ _ stateFrame _ stateSupport)
  have codeSize : logicalSize codeType (rawByteValues fields.codes) =
      (body.extract (offsetAt body 1) (offsetAt body 2)).size :=
    (encode_size_model _ _ codeSupport).symm.trans
      (progressiveByteList_encode_size _ _ codeFrame _ codeSupport)
  rw [witness_value]
  change Ssz.Serializable (.container [stateType, codeType, headerType])
    (.container [rawByteValues fields.state, rawByteValues fields.codes, rawByteValues fields.headers])
  rw [Ssz.serializable_iff]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp]
    exact ⟨stateSupport, codeSupport, headerSupport, by simp⟩
  · change ∀ start ∈ [12, 12 + logicalSize stateType (rawByteValues fields.state),
      12 + logicalSize stateType (rawByteValues fields.state) +
        logicalSize codeType (rawByteValues fields.codes)], start < 2 ^ 32
    rw [stateSize, codeSize]
    obtain ⟨second, third, _, secondFit, thirdFit⟩ := witness_slices_extents body fields read
    rw [third, second]
    intro start member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · decide
    · exact secondFit
    · exact thirdFit

end STFSpec.Stateless.Decoder.InputModel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.LittleEndian

private theorem witness_head_bytes (body : Bytes) (head : 12 ≤ body.size) :
    (word (offsetAt body 0) ++ word (offsetAt body 1) ++ word (offsetAt body 2)) =
      body.toList.take 12 := by
  have one : word (offsetAt body 0) = (body.extract 0 4).toList :=
    little_endian_digits 4 _ (complete_offset_width body 12 0 head (by decide))
  have two : word (offsetAt body 1) = (body.extract 4 8).toList :=
    little_endian_digits 4 _ (complete_offset_width body 12 1 head (by decide))
  have three : word (offsetAt body 2) = (body.extract 8 12).toList :=
    little_endian_digits 4 _ (complete_offset_width body 12 2 head (by decide))
  rw [one, two, three]
  simp only [Bytes.toList_extract, List.drop_zero]
  have first : body.toList.take 4 ++ (body.toList.drop 4).take 4 = body.toList.take 8 :=
    (List.take_add (i := 4) (j := 4)).symm
  have second : body.toList.take 8 ++ (body.toList.drop 8).take 4 = body.toList.take 12 :=
    (List.take_add (i := 8) (j := 4)).symm
  rw [first, second]

private theorem witness_reencode_from_children (body : Bytes) (fields : WitnessLists)
    (accepted : readWitnessLists body = .ok fields)
    (hState : ∀ h : Ssz.Serializable (.progressiveList (.byteList maxBytesPerWitnessNode))
      (rawByteValues fields.state),
      Ssz.encode _ _ h = (body.extract (offsetAt body 0) (offsetAt body 1)).toByteArray)
    (hCode : ∀ h : Ssz.Serializable (.progressiveList (.byteList maxBytesPerCode))
      (rawByteValues fields.codes),
      Ssz.encode _ _ h = (body.extract (offsetAt body 1) (offsetAt body 2)).toByteArray)
    (hHeaders : ∀ h : Ssz.Serializable (.list (.byteList maxBytesPerHeader) maxWitnessHeaders)
      (rawByteValues fields.headers),
      Ssz.encode _ _ h = (body.extract (offsetAt body 2) body.size).toByteArray)
    (h : Ssz.Serializable (.container [.progressiveList (.byteList maxBytesPerWitnessNode),
      .progressiveList (.byteList maxBytesPerCode), .list (.byteList maxBytesPerHeader) maxWitnessHeaders])
      (.container [rawByteValues fields.state, rawByteValues fields.codes, rawByteValues fields.headers])) :
    Ssz.encode _ _ h = body.toByteArray := by
  let s := body.extract (offsetAt body 0) (offsetAt body 1)
  let c := body.extract (offsetAt body 1) (offsetAt body 2)
  let b := body.extract (offsetAt body 2) body.size
  obtain ⟨head, first, sc, cb, last, _, _, _⟩ := (readWitnessLists_layout body fields).mp accepted
  obtain ⟨second, third, _, _, _⟩ := witness_slices_extents body fields accepted
  have hf : Fits body.size (offsetAt body 0) [offsetAt body 1, offsetAt body 2] := ⟨sc, cb, last⟩
  have tail : s.toList ++ c.toList ++ b.toList = body.toList.drop 12 := by
    have parts := slices_concat body (offsetAt body 0) [offsetAt body 1, offsetAt body 2] hf
    simpa only [s, c, b, slices, List.flatMap_cons, List.flatMap_nil, List.append_nil, first, List.append_assoc]
      using parts
  have allBytes := Ssz.encode_eq _ _ h [s.toByteArray, c.toByteArray, b.toByteArray] (by
    refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp]
    exact ⟨hState, hCode, hHeaders, by simp⟩)
  change (Ssz.encode _ _ h).data.toList =
    ((word 12 ++ word (12 + s.size)) ++ word (12 + s.size + c.size)) ++
      ((s.toList ++ c.toList) ++ b.toList) at allBytes
  change 12 + s.size = offsetAt body 1 at second
  change 12 + s.size + c.size = offsetAt body 2 at third
  rw [third, second, ← first, witness_head_bytes body head, tail, List.take_append_drop] at allBytes
  exact ByteArray.ext (Array.ext' allBytes)

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec

private theorem accepted_head_extent (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    4 * parts.length = offsetAt body 0 := by
  rcases (readFrame_eq_ok_iff body parts).mp accepted with ⟨empty, rfl⟩ |
    ⟨_, aligned, _, _, _⟩
  · have size : (body.extract (4 * 0) (4 * 0 + 4)).size = 0 := by
      simp [Bytes.size_extract, empty]
    have offset := Uint.ofLeBytes_lt (body.extract (4 * 0) (4 * 0 + 4))
    simp only [size, Nat.mul_zero, Nat.pow_zero, Nat.lt_one_iff] at offset
    exact offset.symm
  · rw [readFrame_count body parts accepted]
    omega

private theorem accepted_table_indices (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    tableOffsets body = (List.range parts.length).map (offsetAt body) := by
  rcases (readFrame_eq_ok_iff body parts).mp accepted with ⟨empty, rfl⟩ |
    ⟨lower, _, upper, _, _⟩
  · simp [tableOffsets, empty]
  · have nonempty : body.size ≠ 0 := by omega
    rw [readFrame_count body parts accepted]
    have count : offsetAt body 0 / 4 = (offsetAt body 0 / 4 - 1) + 1 := by omega
    conv =>
      rhs
      rw [count]
    rw [tableOffsets, ite_eq_right nonempty, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

private theorem adjacent_offset_windows (body : Bytes) (start count : Nat) :
    ((List.range' start count).flatMap (fun i => (body.extract (4 * i) (4 * i + 4)).toList)) =
      (body.toList.drop (4 * start)).take (4 * count) := by
  induction count generalizing start with
  | zero => simp
  | succ count ih =>
    have wordSize : 4 * start + 4 - 4 * start = 4 := by omega
    have next : 4 * start + 4 = 4 * (start + 1) := by omega
    have total : 4 * (count + 1) = 4 + 4 * count := by omega
    rw [List.range'_succ, List.flatMap_cons, ih, Bytes.toList_extract, wordSize, total,
      List.take_add, List.drop_drop, next]

private theorem accepted_offset_head (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    (rebuiltStarts (4 * parts.length) (parts.map Bytes.size)).flatMap word =
      body.toList.take (4 * parts.length) := by
  have fit : 4 * parts.length ≤ body.size := by
    have total := accepted_wire_size body parts accepted
    omega
  rw [accepted_emitted_starts body parts accepted, accepted_table_indices body parts accepted,
    List.flatMap_map]
  calc
    _ = (List.range parts.length).flatMap
        (fun i => (body.extract (4 * i) (4 * i + 4)).toList) := by
      simp only [List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro i hi
      have inside : i < (4 * parts.length) / 4 := by
        have atIndex := List.mem_range.mp hi
        omega
      exact STFSpec.Stateless.Decoder.LittleEndian.little_endian_digits 4 _
        (complete_offset_width body (4 * parts.length) i fit inside)
    _ = _ := by
      rw [List.range_eq_range']
      simpa only [Nat.mul_zero, List.drop_zero] using adjacent_offset_windows body 0 parts.length

private theorem accepted_layout_bytes (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    (rebuiltStarts (4 * parts.length) (parts.map Bytes.size)).flatMap word ++
      parts.flatMap Bytes.toList = body.toList := by
  rw [accepted_offset_head body parts accepted, readFrame_partition body parts accepted,
    ← accepted_head_extent body parts accepted, List.take_append_drop]

private theorem ordinaryByteList_encode_exact (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) (limit bound : Nat)
    (h : Ssz.Serializable (.list (.byteList bound) limit) (rawByteValues parts)) :
    Ssz.encode _ _ h = body.toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ordinaryByteList_encode, Bytes.toList_toByteArray]
  exact accepted_layout_bytes body parts accepted

private theorem progressiveByteList_encode_exact (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) (bound : Nat)
    (h : Ssz.Serializable (.progressiveList (.byteList bound)) (rawByteValues parts)) :
    Ssz.encode _ _ h = body.toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [progressiveByteList_encode, Bytes.toList_toByteArray]
  exact accepted_layout_bytes body parts accepted

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.InputModel

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.VariableList

private theorem encode_congr_value (t : SszType) (v w : SszValue)
    (h : Ssz.Serializable t v) (hw : Ssz.Serializable t w) (same : v = w) :
    Ssz.encode t v h = Ssz.encode t w hw := by
  cases same
  rfl

private theorem witness_count_recoverable (witness : ExecutionWitness) :
    Ssz.CountRecoverable ExecutionWitness.instSszSchema.type
      (ExecutionWitness.instSszSchema.toValue witness) := by
  dsimp only [ExecutionWitness.instSszSchema, SszSchema.type, SszSchema.toValue]
  simp [Ssz.countRecoverable_iff (.container _) (.container _),
    Ssz.countRecoverable_iff (.progressiveList _) (.list _),
    Ssz.countRecoverable_iff (.list _ _) (.list _),
    Ssz.countRecoverable_iff (.byteList _) (.bytes _),
    SszType.fixedSize?_eq (.byteList _)]

private theorem decodedWitness_canonical (body : Bytes) (witness : ExecutionWitness)
    (accepted : decodeWitnessBody body = .ok witness) :
    ∃ support : Ssz.Serializable ExecutionWitness.instSszSchema.type
        (ExecutionWitness.instSszSchema.toValue witness),
      Ssz.CountRecoverable ExecutionWitness.instSszSchema.type
        (ExecutionWitness.instSszSchema.toValue witness) ∧
        Ssz.encode _ _ support = body.toByteArray := by
  have supported := decodedWitness_serializable body witness accepted
  refine ⟨supported, witness_count_recoverable witness, ?_⟩
  obtain ⟨fields, read, _, rfl⟩ := (decodeWitness_exact body witness).mp accepted
  obtain ⟨_, _, _, _, _, stateFrame, codeFrame, headerFrame⟩ :=
    (readWitnessLists_layout body fields).mp read
  have model := witness_value fields
  have structural : Ssz.Serializable ExecutionWitness.instSszSchema.type
      (.container [rawByteValues fields.state, rawByteValues fields.codes, rawByteValues fields.headers]) :=
    model ▸ supported
  have exactBytes := witness_reencode_from_children body fields read
    (fun h => progressiveByteList_encode_exact _ _ stateFrame _ h)
    (fun h => progressiveByteList_encode_exact _ _ codeFrame _ h)
    (fun h => ordinaryByteList_encode_exact _ _ headerFrame _ _ h) structural
  exact (encode_congr_value _ _ _ supported structural model).trans exactBytes

end STFSpec.Stateless.Decoder.InputModel

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private abbrev withdrawalSchema := STFSpec.Block.Withdrawal.instSszSchema

private theorem readTails_eq_some (body : Bytes) (tails : PayloadTails) :
    let e := uintAt body 436 4
    let t := uintAt body 504 4
    let w := uintAt body 508 4
    let a := uintAt body 528 4
    readTails body = some tails ↔
      (540 ≤ body.size ∧ e = 540 ∧ e ≤ t ∧ t ≤ w ∧ w ≤ a ∧ a ≤ body.size) ∧
      tails = ⟨body.extract 540 t, body.extract t w, body.extract w a, body.extract a body.size⟩ := by
  unfold readTails
  dsimp only
  split
  · next valid =>
    constructor
    · intro answer
      exact ⟨valid, (Option.some.inj answer).symm⟩
    · rintro ⟨_, agreement⟩
      rw [agreement]
  · next invalid =>
    constructor
    · intro impossible
      contradiction
    · intro agreement
      exact False.elim (invalid agreement.1)

private theorem readTails_partition (body : Bytes) (tails : PayloadTails)
    (framed : readTails body = some tails) :
    tails.extraData.toList ++ tails.transactions.toList ++
      tails.withdrawals.toList ++ tails.blockAccessList.toList = body.toList.drop 540 := by
  obtain ⟨bound, observed⟩ := (readTails_eq_some body tails).mp framed
  rw [observed]
  rcases bound with ⟨head, first, et, tw, wa, last⟩
  have ht : 540 ≤ uintAt body 504 4 := first ▸ et
  have fit : Fits body.size 540 [uintAt body 504 4, uintAt body 508 4, uintAt body 528 4] :=
    ⟨ht, tw, wa, last⟩
  simpa only [slices, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using
    slices_concat body 540 [uintAt body 504 4, uintAt body 508 4, uintAt body 528 4] fit

private theorem uintAt_bound (body : Bytes) (start width : Nat) (inside : start + width ≤ body.size) :
    uintAt body start width < 2 ^ (8 * width) := by
  have h := Uint.ofLeBytes_lt (body.extract start (start + width))
  simpa [uintAt, Bytes.size_extract, Nat.min_eq_left inside] using h

private theorem readUint_typed (body : Bytes) (start width : Nat) (inside : start + width ≤ body.size) :
    SszValue.WellTyped (.uint width) (readUint body start width) := by
  rw [readUint, SszValue.wellTyped_iff]
  exact uintAt_bound body start width inside

private theorem readBytes_typed (body : Bytes) (start width : Nat) (inside : start + width ≤ body.size) :
    SszValue.WellTyped (.byteVector width) (readBytes body start width) := by
  rw [readBytes, SszValue.wellTyped_iff]
  simp [Bytes.size_toByteArray, Bytes.size_extract, Nat.min_eq_left inside]

private theorem withdrawalModel_typed (body : Bytes) (start : Nat) (inside : start + 44 ≤ body.size) :
    SszValue.WellTyped withdrawalSchema.type (withdrawalModel body start) := by
  have h0 := readUint_typed body start 8 (by omega)
  have h1 := readUint_typed body (start + 8) 8 (by omega)
  have h2 := readBytes_typed body (start + 16) 20 (by omega)
  have h3 := readUint_typed body (start + 36) 8 (by omega)
  change SszValue.WellTyped (.container [.uint 8, .uint 8, .byteVector 20, .uint 8]) _
  rw [withdrawalModel, SszValue.wellTyped_iff]
  simp [h0, h1, h2, h3]

private theorem withdrawalModels_typed (body : Bytes) :
    ∀ x ∈ withdrawalModels body, SszValue.WellTyped withdrawalSchema.type x := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
  apply withdrawalModel_typed
  have hr := List.mem_range.mp hi
  omega

private theorem payloadModel_typed (body : Bytes) (tails : PayloadTails) (head : 540 ≤ body.size)
    (extra : tails.extraData.size ≤ maxExtraDataBytes) (transactions : List Bytes) :
    SszValue.WellTyped payloadSchema.type (payloadModel body tails transactions (withdrawalModels tails.withdrawals)) := by
  have hb (start width : Nat) (inside : start + width ≤ 540) :
      SszValue.WellTyped (.byteVector width) (readBytes body start width) :=
    readBytes_typed body start width (Nat.le_trans inside head)
  have hn (start width : Nat) (inside : start + width ≤ 540) :
      SszValue.WellTyped (.uint width) (readUint body start width) :=
    readUint_typed body start width (Nat.le_trans inside head)
  have hx : SszValue.WellTyped (.byteList maxExtraDataBytes) (.bytes tails.extraData.toByteArray) := by
    simpa [SszValue.wellTyped_iff, Bytes.size_toByteArray] using extra
  have hbAl : SszValue.WellTyped .progressiveByteList (.bytes tails.blockAccessList.toByteArray) := by
    rw [SszValue.wellTyped_iff]
    trivial
  have ht : SszValue.WellTyped (.progressiveList .progressiveByteList)
      (.list (transactions.map (fun b => .bytes b.toByteArray))) := by
    rw [SszValue.wellTyped_iff]
    intro x h
    rcases List.mem_map.mp h with ⟨b, _, rfl⟩
    rw [SszValue.wellTyped_iff]
    trivial
  have hw : SszValue.WellTyped (.progressiveList withdrawalSchema.type)
      (.list (withdrawalModels tails.withdrawals)) := by
    rw [SszValue.wellTyped_iff]
    exact withdrawalModels_typed _
  dsimp only [payloadSchema, SszSchema.type, ExecutionPayload.instSszSchema]
  rw [payloadModel, SszValue.wellTyped_iff]
  simpa [hb 0 32 (by decide), hb 32 20 (by decide), hb 52 32 (by decide), hb 84 32 (by decide),
    hb 116 256 (by decide), hb 372 32 (by decide), hn 404 8 (by decide), hn 412 8 (by decide),
    hn 420 8 (by decide), hn 428 8 (by decide), hx, hn 440 32 (by decide), hb 472 32 (by decide),
    ht, hw, hn 512 8 (by decide), hn 520 8 (by decide), hbAl, hn 532 8 (by decide)]

/-- A successful raw payload read has the head size, bounded extra data and payload model shape
of its framed tails. -/
private theorem readModel_shape (body : Bytes) (v : SszValue)
    (parsed : readModel body = some v) :
    ∃ tails : PayloadTails, ∃ transactions : List Bytes,
      540 ≤ body.size ∧ tails.extraData.size ≤ maxExtraDataBytes ∧
        v = payloadModel body tails transactions (withdrawalModels tails.withdrawals) := by
  unfold readModel at parsed
  simp only [bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨tails, framed, parsed⟩ := parsed
  split at parsed
  · next valid =>
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at parsed
    obtain ⟨transactions, _, model⟩ := parsed
    exact ⟨tails, transactions, ((readTails_eq_some body tails).mp framed).1.1, valid.1,
      model.symm⟩
  · contradiction

/-- A successful raw payload read is well typed for the payload schema. -/
private theorem readModel_typed (body : Bytes) (v : SszValue)
    (parsed : readModel body = some v) : SszValue.WellTyped payloadSchema.type v := by
  obtain ⟨tails, transactions, head, extra, rfl⟩ := readModel_shape body v parsed
  exact payloadModel_typed body tails head extra transactions

/-- An in-range fixed-width slice is the byte value of some fixed-width field. -/
private theorem readFixed_complete (body : Bytes) (start width : Nat)
    (inside : start + width ≤ body.size) :
    ∃ field : FixedBytes width, readBytes body start width = .bytes field.toBytes.toByteArray := by
  let bytes := body.extract start (start + width)
  have size : bytes.size = width := by
    rw [Bytes.size_extract, Nat.min_eq_left inside, Nat.add_sub_cancel_left]
  refine ⟨FixedBytes.ofLeNat (Uint.ofLeBytes bytes), ?_⟩
  change SszValue.bytes bytes.toByteArray = SszValue.bytes _
  rw [LittleEndian.fixed_roundtrip width bytes size]

/-- An in-range 20-byte slice is the byte value of some address. -/
private theorem readAddress_complete (body : Bytes) (start : Nat)
    (inside : start + 20 ≤ body.size) :
    ∃ address : Address, readBytes body start 20 = .bytes address.toBytes.toByteArray := by
  let bytes := body.extract start (start + 20)
  have size : bytes.size = 20 := by
    rw [Bytes.size_extract, Nat.min_eq_left inside, Nat.add_sub_cancel_left]
  have present : Address.ofBytes? bytes ≠ none := fun h ↦
    (Address.ofBytes?_eq_none_iff.mp h) size
  obtain ⟨address, value⟩ := Option.ne_none_iff_exists'.mp present
  refine ⟨address, ?_⟩
  change SszValue.bytes bytes.toByteArray = SszValue.bytes address.toBytes.toByteArray
  rw [(Address.ofBytes?_eq_some_iff.mp value).2]

/-- An in-range 8-byte little-endian integer survives the U64 conversion exactly. -/
private theorem readUint64_exact (body : Bytes) (start : Nat) (inside : start + 8 ≤ body.size) :
    (U64.ofNat (uintAt body start 8)).toNat = uintAt body start 8 :=
  U64.toNat_ofNat_of_lt (uintAt_bound body start 8 inside)

/-- An in-range 44-byte withdrawal model is the schema value of some withdrawal. -/
private theorem withdrawalModel_complete (body : Bytes) (start : Nat)
    (inside : start + 44 ≤ body.size) :
    ∃ withdrawal, withdrawalSchema.toValue withdrawal = withdrawalModel body start := by
  obtain ⟨address, addressBytes⟩ := readAddress_complete body (start + 16) (by omega)
  refine ⟨⟨U64.ofNat (uintAt body start 8), U64.ofNat (uintAt body (start + 8) 8),
    address, U64.ofNat (uintAt body (start + 36) 8)⟩, ?_⟩
  simp only [SszSchema.toValue, withdrawalModel, addressBytes, readUint,
    readUint64_exact body start (by omega),
    readUint64_exact body (start + 8) (by omega),
    readUint64_exact body (start + 36) (by omega)]

/-- Every list of withdrawal models is the schema value of some ordered withdrawal list. -/
private theorem withdrawalModels_complete (body : Bytes) :
    ∃ withdrawals : List Block.Withdrawal, withdrawals.map withdrawalSchema.toValue =
      withdrawalModels body := by
  suffices rebuild : ∀ models : List SszValue,
      (∀ model ∈ models, ∃ withdrawal, withdrawalSchema.toValue withdrawal = model) →
        ∃ withdrawals : List Block.Withdrawal, withdrawals.map withdrawalSchema.toValue = models by
    apply rebuild
    intro model member
    obtain ⟨i, present, rfl⟩ := List.mem_map.mp member
    have inside := List.mem_range.mp present
    exact withdrawalModel_complete body (44 * i) (by omega)
  intro models
  induction models with
  | nil => exact fun _ ↦ ⟨[], rfl⟩
  | cons model rest ih =>
    intro present
    obtain ⟨withdrawal, exactHead⟩ := present model List.mem_cons_self
    obtain ⟨withdrawals, exactTail⟩ := ih (fun v hv ↦ present v (List.mem_cons_of_mem _ hv))
    exact ⟨withdrawal :: withdrawals, by rw [List.map_cons, exactHead, exactTail]⟩

/-- A successful raw payload read gives one typed payload that the schema inverse and the payload
reader both return, and whose schema value is the complete raw model. -/
private theorem readPayload_complete (body : Bytes) (v : SszValue)
    (parsed : readModel body = some v) :
    ∃ payload, payloadSchema.ofValue? v = some payload ∧
      readPayload body = some payload ∧ payloadSchema.toValue payload = v := by
  obtain ⟨tails, transactions, head, extra, rfl⟩ := readModel_shape body v parsed
  obtain ⟨parent, parentBytes⟩ := readFixed_complete body 0 32 (by omega)
  obtain ⟨recipient, recipientBytes⟩ := readAddress_complete body 32 (by omega)
  obtain ⟨state, stateBytes⟩ := readFixed_complete body 52 32 (by omega)
  obtain ⟨receipts, receiptsBytes⟩ := readFixed_complete body 84 32 (by omega)
  obtain ⟨bloom, bloomBytes⟩ := readFixed_complete body 116 256 (by omega)
  obtain ⟨randao, randaoBytes⟩ := readFixed_complete body 372 32 (by omega)
  obtain ⟨blockHash, blockBytes⟩ := readFixed_complete body 472 32 (by omega)
  obtain ⟨withdrawals, withdrawalValues⟩ := withdrawalModels_complete tails.withdrawals
  let payload : ExecutionPayload := {
    parentHash := Hash32.ofBytes32 parent
    feeRecipient := recipient
    stateRoot := Hash32.ofBytes32 state
    receiptsRoot := Hash32.ofBytes32 receipts
    logsBloom := bloom
    prevRandao := randao
    blockNumber := U64.ofNat (uintAt body 404 8)
    gasLimit := U64.ofNat (uintAt body 412 8)
    gasUsed := U64.ofNat (uintAt body 420 8)
    timestamp := U64.ofNat (uintAt body 428 8)
    extraData := tails.extraData.toByteArray
    baseFeePerGas := U256.ofNat (uintAt body 440 32)
    blockHash := Hash32.ofBytes32 blockHash
    transactions := (transactions.map Bytes.toByteArray).toArray
    withdrawals := withdrawals.toArray
    blobGasUsed := U64.ofNat (uintAt body 512 8)
    excessBlobGas := U64.ofNat (uintAt body 520 8)
    blockAccessList := tails.blockAccessList.toByteArray
    slotNumber := U64.ofNat (uintAt body 532 8)
  }
  have model : payloadSchema.toValue payload =
      payloadModel body tails transactions (withdrawalModels tails.withdrawals) := by
    rw [payloadModel, ← withdrawalValues]
    simp only [SszSchema.toValue, payload,
      Hash32.toBytes_ofBytes32, parentBytes, recipientBytes, stateBytes,
      receiptsBytes, bloomBytes, randaoBytes, blockBytes, readUint,
      readUint64_exact body 404 (by omega), readUint64_exact body 412 (by omega),
      readUint64_exact body 420 (by omega), readUint64_exact body 428 (by omega),
      U256.toNat_ofNat_of_lt (uintAt_bound body 440 32 (by omega)),
      readUint64_exact body 512 (by omega), readUint64_exact body 520 (by omega),
      readUint64_exact body 532 (by omega), List.map_map,
      Function.comp_def]
  have valid : payloadSchema.valid payload := by
    change tails.extraData.toByteArray.size ≤ maxExtraDataBytes
    simpa only [Bytes.size_toByteArray] using extra
  have typed := (ExecutionPayload.ssz_ofValue_toValue payload valid).1
  rw [model] at typed
  refine ⟨payload, typed, ?_, model⟩
  rw [readPayload, parsed]
  exact typed

private theorem readPayload_valid (body : Bytes) (p : ExecutionPayload)
    (parsed : readPayload body = some p) :
    payloadSchema.valid p ∧ readModel body = some (payloadSchema.toValue p) := by
  obtain ⟨v, model, typed⟩ := Option.bind_eq_some_iff.mp parsed
  have h := ExecutionPayload.ssz_toValue_ofValue v p ⟨readModel_typed body v model, typed⟩
  exact ⟨h.1, h.2.symm ▸ model⟩

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Codec STFSpec.Stateless

private theorem actualPayload_countRecoverable (p : ExecutionPayload) :
    Ssz.CountRecoverable payloadSchema.type (payloadSchema.toValue p) := by
  dsimp only [payloadSchema, SszSchema.type, SszSchema.toValue, ExecutionPayload.instSszSchema,
    STFSpec.Block.Withdrawal.instSszSchema]
  simp [Ssz.countRecoverable_iff (.container _) (.container _),
    Ssz.countRecoverable_iff (.progressiveContainer _ _) (.container _),
    Ssz.countRecoverable_iff (.progressiveList _) (.list _),
    Ssz.countRecoverable_iff (.uint _) (.uint _),
    Ssz.countRecoverable_iff (.byteVector _) (.bytes _),
    Ssz.countRecoverable_iff (.byteList _) (.bytes _),
    Ssz.countRecoverable_iff (.progressiveByteList) (.bytes _),
    SszType.fixedSize?_eq (.progressiveByteList), SszType.fixedSize?_eq (.container _),
    SszType.fixedSize?_eq (.uint _), SszType.fixedSize?_eq (.byteVector _)]

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.LittleEndian
open STFSpec.Stateless.Decoder.InputModel

private def Encodes (t : SszType) (v : SszValue) (b : Bytes) : Prop :=
  ∃ h : Ssz.Serializable t v, Ssz.encode t v h = b.toByteArray

private theorem Encodes.support {t : SszType} {v : SszValue} {b : Bytes}
    (cert : Encodes t v b) : Ssz.Serializable t v := by
  obtain ⟨h, _⟩ := cert
  exact h

private theorem Encodes.exactBytes {t : SszType} {v : SszValue} {b : Bytes}
    (cert : Encodes t v b) (h : Ssz.Serializable t v) : Ssz.encode t v h = b.toByteArray := by
  obtain ⟨_, exactWire⟩ := cert
  exact exactWire

private theorem Encodes.modelSize {t : SszType} {v : SszValue} {b : Bytes}
    (cert : Encodes t v b) : logicalSize t v = b.size := by
  obtain ⟨h, result⟩ := cert
  have size := congrArg ByteArray.size result
  rw [encode_size_model, Bytes.size_toByteArray] at size
  exact size

private theorem rawListBytes_certificate (parts : List Bytes) :
    ∀ q ∈ (rawBytePairs .progressiveByteList parts).zip (parts.map Bytes.toByteArray),
      ∀ member : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 member = q.2 := by
  induction parts with
  | nil => simp [rawBytePairs]
  | cons part rest ih =>
    intro q membership support
    simp only [rawBytePairs, List.map_cons, List.zip_cons_cons, List.mem_cons] at membership
    rcases membership with rfl | inRest
    · exact ByteArray.ext (Array.toList_inj.mp (Ssz.encode_eq _ _ support))
    · exact ih q inRest support

private theorem rawProgressive_supported (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    Ssz.Serializable (.progressiveList .progressiveByteList) (rawByteValues parts) := by
  rw [Ssz.serializable_iff]
  simp only [rawByteValues, List.map_map, Function.comp_def, Bytes.size_toByteArray]
  constructor
  · intro x member
    obtain ⟨part, _, rfl⟩ := List.mem_map.mp member
    exact (Ssz.serializable_iff _ _).mpr trivial
  · intro start emitted
    apply admitted_rawByteStarts body parts accepted .progressiveByteList
      (by rw [SszType.fixedSize?_eq]) start
    simp only [rawByteHead, rawBytePairs, List.map_map, Function.comp_def, advanceVariable_eq]
    with_unfolding_all exact emitted

private theorem rawProgressive_encode (parts : List Bytes)
    (h : Ssz.Serializable (.progressiveList .progressiveByteList) (rawByteValues parts)) :
    (Ssz.encode _ _ h).data.toList =
      (rebuiltStarts (4 * parts.length) (parts.map Bytes.size)).flatMap word ++
        parts.flatMap Bytes.toList := by
  have isVariable : SszType.progressiveByteList.fixedSize? = none := by rw [SszType.fixedSize?_eq]
  have equalLength :
      ((parts.map (fun p => SszValue.bytes p.toByteArray)).map
        (fun x => (SszType.progressiveByteList, x))).length = (parts.map Bytes.toByteArray).length := by
    simp only [List.length_map]
  have cert := rawListBytes_certificate parts
  have wire := Ssz.encode_eq _ _ h (parts.map Bytes.toByteArray) ⟨equalLength, by
    simpa only [rawBytePairs, List.map_map, Function.comp_def] using cert⟩
  have layout := byteList_layout .progressiveByteList isVariable parts
    (rawByteHead .progressiveByteList parts) [] []
  dsimp only at layout
  conv at layout =>
    rhs
    rw [rawByteHead_eq _ isVariable, List.nil_append, List.nil_append]
  rw [wire]
  simp only [List.map_map, Function.comp_def]
  simp only [rawByteHead, rawBytePairs, List.map_map, Function.comp_def,
    appendVariableBytes_eq] at layout
  with_unfolding_all exact layout

private theorem rawProgressive_cert (body : Bytes) (parts : List Bytes)
    (accepted : readFrame body = .ok parts) :
    Encodes (.progressiveList .progressiveByteList) (rawByteValues parts) body := by
  have supported := rawProgressive_supported body parts accepted
  refine ⟨supported, ByteArray.ext ?_⟩
  apply Array.toList_inj.mp
  rw [rawProgressive_encode, Bytes.toList_toByteArray]
  exact accepted_layout_bytes body parts accepted

private def widthWindow (body : Bytes) (start width : Nat) : Bytes := body.extract start (start + width)

private theorem widthWindow_size (body : Bytes) (start width : Nat) (inside : start + width ≤ body.size) :
    (widthWindow body start width).size = width := by
  simp [widthWindow, Bytes.size_extract, Nat.min_eq_left inside]

private theorem vectorCert (body : Bytes) (start width : Nat) (inside : start + width ≤ body.size) :
    Encodes (.byteVector width) (readBytes body start width) (widthWindow body start width) := by
  have supported : Ssz.Serializable (.byteVector width) (readBytes body start width) := by
    rw [readBytes, Ssz.serializable_iff]
    exact widthWindow_size body start width inside
  exact ⟨supported, ByteArray.ext (Array.toList_inj.mp (Ssz.encode_eq _ _ supported))⟩

private theorem wordCert (body : Bytes) (start width : Nat) (inside : start + width ≤ body.size)
    (supported : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 ∨ width = 16 ∨ width = 32) :
    Encodes (.uint width) (readUint body start width) (widthWindow body start width) :=
  encode_decoded_uint width _ (widthWindow_size body start width inside) supported

private theorem byteListCert (body : Bytes) (limit : Nat) (bounds : body.size ≤ limit) :
    Encodes (.byteList limit) (.bytes body.toByteArray) body := by
  have supported := (Ssz.serializable_iff (.byteList limit) (.bytes body.toByteArray)).mpr bounds
  exact ⟨supported, ByteArray.ext (Array.toList_inj.mp (Ssz.encode_eq _ _ supported))⟩

private theorem progressiveBytesCert (body : Bytes) :
    Encodes .progressiveByteList (.bytes body.toByteArray) body := by
  have supported := (Ssz.serializable_iff .progressiveByteList (.bytes body.toByteArray)).mpr trivial
  exact ⟨supported, ByteArray.ext (Array.toList_inj.mp (Ssz.encode_eq _ _ supported))⟩

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private theorem adjacentWindows (body : Bytes) (start width next : Nat) :
    (widthWindow body start width).toList ++ (widthWindow body (start + width) next).toList =
      (widthWindow body start (width + next)).toList := by
  simp only [widthWindow, Bytes.toList_extract, Nat.add_sub_cancel_left]
  rw [List.take_add, List.drop_drop]

private theorem withdrawalCert (body : Bytes) (start : Nat) (inside : start + 44 ≤ body.size) :
    Encodes withdrawalSchema.type (withdrawalModel body start) (widthWindow body start 44) := by
  let c0 := wordCert body start 8 (by omega) (by decide)
  let c1 := wordCert body (start + 8) 8 (by omega) (by decide)
  let c2 := vectorCert body (start + 16) 20 (by omega)
  let c3 := wordCert body (start + 36) 8 (by omega) (by decide)
  have support : Ssz.Serializable withdrawalSchema.type (withdrawalModel body start) := by
    dsimp only [withdrawalSchema, SszSchema.type, STFSpec.Block.Withdrawal.instSszSchema, withdrawalModel]
    rw [Ssz.serializable_iff]
    refine ⟨rfl, ?_, ?_⟩
    · simp [c0.support, c1.support, c2.support, c3.support]
    · change ∀ x ∈ ([] : List Nat), x < 2 ^ 32
      simp
  let b0 := widthWindow body start 8
  let b1 := widthWindow body (start + 8) 8
  let b2 := widthWindow body (start + 16) 20
  let b3 := widthWindow body (start + 36) 8
  have law := Ssz.encode_eq _ _ support
  dsimp only [withdrawalSchema, SszSchema.type, STFSpec.Block.Withdrawal.instSszSchema, withdrawalModel] at law
  have exactWire := law [b0.toByteArray, b1.toByteArray, b2.toByteArray, b3.toByteArray] (by
    refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, false_implies, implies_true, and_true]
    exact ⟨c0.exactBytes, c1.exactBytes, c2.exactBytes, c3.exactBytes⟩)
  change (Ssz.encode _ _ support).data.toList =
    (((b0.toList ++ b1.toList) ++ b2.toList) ++ b3.toList) ++ [] at exactWire
  simp only [List.append_nil] at exactWire
  refine ⟨support, ByteArray.ext (Array.toList_inj.mp ?_)⟩
  rw [exactWire, Bytes.toList_toByteArray]
  dsimp only [b0, b1, b2, b3]
  rw [adjacentWindows body start 8 8, adjacentWindows body start 16 20,
    adjacentWindows body start 36 8]

private theorem withdrawalWidth : withdrawalSchema.type.fixedSize? = some 44 := by
  dsimp only [withdrawalSchema, SszSchema.type, STFSpec.Block.Withdrawal.instSszSchema]
  simp [SszType.fixedSize?_eq (.container _),
    SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _)]

private theorem fixedStarts_none (t : SszType) (w : Nat) (fixed : t.fixedSize? = some w)
    (xs : List SszValue) (ns : List Nat) (cursor : Nat) :
    (((xs.map (fun x => (t, x))).zip ns).foldl advanceVariable (cursor, [])).2 = [] := by
  induction xs generalizing ns with
  | nil => rfl
  | cons x xs ih =>
    cases ns with
    | nil => rfl
    | cons n rest =>
      simpa only [List.map_cons, List.zip_cons_cons, List.foldl_cons, advanceVariable, fixed] using ih rest

private theorem fixedLayout_bytes (t : SszType) (w : Nat) (fixed : t.fixedSize? = some w)
    (xs : List SszValue) (bs : List Bytes) (count : xs.length = bs.length)
    (cursor : Nat) (head tail : List UInt8) :
    let s := (((xs.map (fun x => (t, x))).zip (bs.map Bytes.toByteArray))).foldl
      appendVariableBytes (cursor, head, tail)
    s.2.1 ++ s.2.2 = (head ++ bs.flatMap Bytes.toList) ++ tail := by
  induction xs generalizing bs head with
  | nil => cases bs <;> simp_all
  | cons x xs ih =>
    cases bs with
    | nil => simp at count
    | cons b rest =>
      have count' : xs.length = rest.length := by simpa using count
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, List.flatMap_cons, appendVariableBytes,
        fixed, Bytes.toList_toByteArray]
      simpa only [List.append_assoc] using ih rest count' (head ++ b.toList)

private theorem repeatChunkBytes (body : Bytes) (i count : Nat) :
    ((List.range' i count).flatMap (fun j => (widthWindow body (44 * j) 44).toList)) =
      (body.toList.drop (44 * i)).take (44 * count) := by
  induction count generalizing i with
  | zero => simp
  | succ count ih =>
    have width : 44 * i + 44 - 44 * i = 44 := by omega
    have next : 44 * i + 44 = 44 * (i + 1) := by omega
    have combined : 44 * (count + 1) = 44 + 44 * count := by omega
    rw [List.range'_succ, List.flatMap_cons, ih, widthWindow, Bytes.toList_extract,
      width, combined, List.take_add, List.drop_drop, next]

private theorem withdrawalsCert (body : Bytes) (divisible : body.size % 44 = 0) :
    Encodes (.progressiveList withdrawalSchema.type) (.list (withdrawalModels body)) body := by
  let indices := List.range (body.size / 44)
  let models := withdrawalModels body
  let chunks := indices.map (fun i => widthWindow body (44 * i) 44)
  have certificates (i : Nat) (member : i ∈ indices) :
      Encodes withdrawalSchema.type (withdrawalModel body (44 * i)) (widthWindow body (44 * i) 44) := by
    apply withdrawalCert
    have bounded := List.mem_range.mp member
    omega
  have support : Ssz.Serializable (.progressiveList withdrawalSchema.type) (.list models) := by
    rw [Ssz.serializable_iff]
    constructor
    · intro x member
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
      exact (certificates i hi).support
    · intro start reached
      change start ∈ (((models.map (fun x => (withdrawalSchema.type, x))).zip _).foldl
        advanceVariable (_, [])).2 at reached
      rw [fixedStarts_none _ 44 withdrawalWidth] at reached
      cases reached
  have sizes : models.length = chunks.length := by simp [models, chunks, withdrawalModels, indices]
  have proof := Ssz.encode_eq _ _ support (chunks.map Bytes.toByteArray) (by
    refine ⟨by simpa only [List.length_map] using sizes, ?_⟩
    simp only [models, chunks, withdrawalModels, indices, List.map_map, List.zip_map', Function.comp_def]
    intro q membership h
    obtain ⟨i, found, rfl⟩ := List.mem_map.mp membership
    exact (certificates i found).exactBytes h)
  have layout := fixedLayout_bytes withdrawalSchema.type 44 withdrawalWidth models chunks sizes
    (((models.map (fun x => (withdrawalSchema.type, x))).map (fun q => q.1.fixedSize?.getD 4)).sum) [] []
  dsimp only at layout
  simp only [List.nil_append, List.append_nil, appendVariableBytes_eq] at layout
  have encoded : (Ssz.encode _ _ support).data.toList = chunks.flatMap Bytes.toList :=
    proof.trans (by with_unfolding_all exact layout)
  refine ⟨support, ByteArray.ext (Array.toList_inj.mp ?_)⟩
  rw [encoded, Bytes.toList_toByteArray]
  simp only [chunks, indices, List.flatMap_map, List.range_eq_range']
  rw [repeatChunkBytes, Nat.mul_zero, List.drop_zero]
  have complete : 44 * (body.size / 44) = body.size := by omega
  rw [complete, ← Bytes.length_toList, List.take_length]

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.LittleEndian
open STFSpec.Stateless.Decoder.InputModel

private abbrev FieldRow := SszType × SszValue × Bytes

private def payloadRows (body : Bytes) (tails : PayloadTails) (tx : List Bytes) : List FieldRow :=
  [(.byteVector 32, readBytes body 0 32, widthWindow body 0 32),
   (.byteVector 20, readBytes body 32 20, widthWindow body 32 20),
   (.byteVector 32, readBytes body 52 32, widthWindow body 52 32),
   (.byteVector 32, readBytes body 84 32, widthWindow body 84 32),
   (.byteVector 256, readBytes body 116 256, widthWindow body 116 256),
   (.byteVector 32, readBytes body 372 32, widthWindow body 372 32),
   (.uint 8, readUint body 404 8, widthWindow body 404 8),
   (.uint 8, readUint body 412 8, widthWindow body 412 8),
   (.uint 8, readUint body 420 8, widthWindow body 420 8),
   (.uint 8, readUint body 428 8, widthWindow body 428 8),
   (.byteList maxExtraDataBytes, .bytes tails.extraData.toByteArray, tails.extraData),
   (.uint 32, readUint body 440 32, widthWindow body 440 32),
   (.byteVector 32, readBytes body 472 32, widthWindow body 472 32),
   (.progressiveList .progressiveByteList, rawByteValues tx, tails.transactions),
   (.progressiveList withdrawalSchema.type, .list (withdrawalModels tails.withdrawals), tails.withdrawals),
   (.uint 8, readUint body 512 8, widthWindow body 512 8),
   (.uint 8, readUint body 520 8, widthWindow body 520 8),
   (.progressiveByteList, .bytes tails.blockAccessList.toByteArray, tails.blockAccessList),
   (.uint 8, readUint body 532 8, widthWindow body 532 8)]

private theorem payloadRows_certs (body : Bytes) (tails : PayloadTails) (tx : List Bytes)
    (head : 540 ≤ body.size) (extra : tails.extraData.size ≤ maxExtraDataBytes)
    (divisible : tails.withdrawals.size % 44 = 0) (framedTx : readFrame tails.transactions = .ok tx) :
    ∀ q ∈ payloadRows body tails tx, Encodes q.1 q.2.1 q.2.2 := by
  have vector (start width : Nat) (inside : start + width ≤ 540) :=
    vectorCert body start width (Nat.le_trans inside head)
  have number (start width : Nat) (inside : start + width ≤ 540)
      (kind : width = 8 ∨ width = 32) :=
    wordCert body start width (Nat.le_trans inside head) (by omega)
  simp only [payloadRows, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, false_implies, implies_true, and_true]
  exact ⟨vector 0 32 (by decide), vector 32 20 (by decide), vector 52 32 (by decide),
    vector 84 32 (by decide), vector 116 256 (by decide), vector 372 32 (by decide),
    number 404 8 (by decide) (by decide), number 412 8 (by decide) (by decide),
    number 420 8 (by decide) (by decide), number 428 8 (by decide) (by decide),
    byteListCert _ _ extra, number 440 32 (by decide) (by decide), vector 472 32 (by decide),
    rawProgressive_cert _ _ framedTx, withdrawalsCert _ divisible,
    number 512 8 (by decide) (by decide), number 520 8 (by decide) (by decide),
    progressiveBytesCert _, number 532 8 (by decide) (by decide)⟩

private theorem payloadOffsets (body : Bytes) (tails : PayloadTails) (read : readTails body = some tails) :
    540 = uintAt body 436 4 ∧
    540 + tails.extraData.size = uintAt body 504 4 ∧
    540 + tails.extraData.size + tails.transactions.size = uintAt body 508 4 ∧
    540 + tails.extraData.size + tails.transactions.size + tails.withdrawals.size = uintAt body 528 4 := by
  obtain ⟨⟨head, first, et, tw, wa, last⟩, observed⟩ := (readTails_eq_some body tails).mp read
  have ht : 540 ≤ uintAt body 504 4 := first ▸ et
  have extra := extract_exact_size body 540 (uintAt body 504 4) (by omega)
  have tx := extract_exact_size body (uintAt body 504 4) (uintAt body 508 4) (by omega)
  have wd := extract_exact_size body (uintAt body 508 4) (uintAt body 528 4) last
  rw [observed]
  constructor
  · exact first.symm
  · change 540 + (body.extract 540 (uintAt body 504 4)).size = uintAt body 504 4 ∧ _
    rw [extra]
    constructor
    · omega
    · change _ + (body.extract (uintAt body 504 4) (uintAt body 508 4)).size = _ ∧
        _ + (body.extract (uintAt body 504 4) (uintAt body 508 4)).size +
          (body.extract (uintAt body 508 4) (uintAt body 528 4)).size = _
      rw [tx, wd]
      omega

private def rowPairs (rows : List FieldRow) : List (SszType × SszValue) :=
  (rows.map (·.1)).zip (rows.map (·.2.1))

private def rowHeadSize (rows : List FieldRow) : Nat :=
  ((rowPairs rows).map (fun q => q.1.fixedSize?.getD 4)).sum

private def rowStarts (rows : List FieldRow) : List Nat :=
  (((rowPairs rows).zip (rows.map (·.2.2.size))).foldl advanceVariable (rowHeadSize rows, [])).2

private theorem progressiveSupportFromRows (mask : List Bool) (rows : List FieldRow)
    (certs : ∀ row ∈ rows, Encodes row.1 row.2.1 row.2.2)
    (fit : ∀ start ∈ rowStarts rows, start < 2 ^ 32) :
    Ssz.Serializable (.progressiveContainer mask (rows.map (·.1))) (.container (rows.map (·.2.1))) := by
  rw [Ssz.serializable_iff]
  refine ⟨by simp, ?_, ?_⟩
  · change ∀ q ∈ rowPairs rows, Ssz.Serializable q.1 q.2
    rw [rowPairs, List.zip_map']
    intro q membership
    obtain ⟨row, observed, rfl⟩ := List.mem_map.mp membership
    exact (certs row observed).support
  · have sizes : (rowPairs rows).map (fun q => logicalSize q.1 q.2) = rows.map (·.2.2.size) := by
      rw [rowPairs, List.zip_map', List.map_map]
      apply List.map_congr_left
      intro row observed
      exact (certs row observed).modelSize
    change ∀ start ∈ (((rowPairs rows).zip ((rowPairs rows).map (fun q => logicalSize q.1 q.2))).foldl
      advanceVariable (rowHeadSize rows, [])).2, start < 2 ^ 32
    rw [sizes]
    exact fit

set_option maxRecDepth 1024 in
private theorem payloadModel_support (body : Bytes) (tails : PayloadTails) (tx : List Bytes)
    (read : readTails body = some tails) (extra : tails.extraData.size ≤ maxExtraDataBytes)
    (divisible : tails.withdrawals.size % 44 = 0) (framedTx : readFrame tails.transactions = .ok tx) :
    Ssz.Serializable payloadSchema.type (payloadModel body tails tx (withdrawalModels tails.withdrawals)) := by
  let rows := payloadRows body tails tx
  have head := ((readTails_eq_some body tails).mp read).1.1
  have certs := payloadRows_certs body tails tx head extra divisible framedTx
  change Ssz.Serializable (.progressiveContainer (List.replicate 19 true) (rows.map (·.1)))
    (.container (rows.map (·.2.1)))
  apply progressiveSupportFromRows _ rows certs
  have starts : rowStarts rows = [540, 540 + tails.extraData.size, 540 + tails.extraData.size + tails.transactions.size,
      540 + tails.extraData.size + tails.transactions.size + tails.withdrawals.size] := by
    simp [rowStarts, rowHeadSize, rowPairs, rows, payloadRows, advanceVariable, appendStart,
      SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _),
      SszType.fixedSize?_eq (.byteList _), SszType.fixedSize?_eq (.progressiveList _),
      SszType.fixedSize?_eq .progressiveByteList]
  rw [starts]
  obtain ⟨_, h1, h2, h3⟩ := payloadOffsets body tails read
  rw [h3, h2, h1]
  intro start reaches
  simp only [List.mem_cons, List.not_mem_nil, or_false] at reaches
  rcases reaches with rfl | rfl | rfl | rfl
  · decide
  · exact uintAt_bound body 504 4 (by omega)
  · exact uintAt_bound body 508 4 (by omega)
  · exact uintAt_bound body 528 4 (by omega)

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.LittleEndian

private def widthWindows (body : Bytes) (start : Nat) : List Nat → List Bytes
  | [] => []
  | width :: widths => widthWindow body start width :: widthWindows body (start + width) widths

private theorem widthWindows_concat (body : Bytes) (start : Nat) (widths : List Nat) :
    (widthWindows body start widths).flatMap Bytes.toList = (widthWindow body start widths.sum).toList := by
  induction widths generalizing start with
  | nil => simp [widthWindows, widthWindow, Bytes.toList_extract]
  | cons width widths ih =>
    simp only [widthWindows, List.flatMap_cons, ih, List.sum_cons]
    exact adjacentWindows body start width widths.sum

private def payloadLayout (body : Bytes) (tails : PayloadTails) : List UInt8 :=
  let e := 540
  let t := e + tails.extraData.size
  let w := t + tails.transactions.size
  let a := w + tails.withdrawals.size
  (widthWindow body 0 32).toList ++ (widthWindow body 32 20).toList ++
    (widthWindow body 52 32).toList ++ (widthWindow body 84 32).toList ++
    (widthWindow body 116 256).toList ++ (widthWindow body 372 32).toList ++
    (widthWindow body 404 8).toList ++ (widthWindow body 412 8).toList ++
    (widthWindow body 420 8).toList ++ (widthWindow body 428 8).toList ++ word e ++
    (widthWindow body 440 32).toList ++ (widthWindow body 472 32).toList ++ word t ++ word w ++
    (widthWindow body 512 8).toList ++ (widthWindow body 520 8).toList ++ word a ++
    (widthWindow body 532 8).toList ++
      (tails.extraData.toList ++ tails.transactions.toList ++ tails.withdrawals.toList ++ tails.blockAccessList.toList)

private theorem payloadLayout_exact (body : Bytes) (tails : PayloadTails) (read : readTails body = some tails) :
    payloadLayout body tails = body.toList := by
  have headBound := ((readTails_eq_some body tails).mp read).1.1
  obtain ⟨h0, h1, h2, h3⟩ := payloadOffsets body tails read
  have digitWord (start : Nat) (inside : start + 4 ≤ 540) :
      word (uintAt body start 4) = (widthWindow body start 4).toList :=
    little_endian_digits 4 _ (widthWindow_size body start 4 (Nat.le_trans inside headBound))
  let widths := [32, 20, 32, 32, 256, 32, 8, 8, 8, 8, 4, 32, 32, 4, 4, 8, 8, 4, 8]
  calc
    payloadLayout body tails = (widthWindows body 0 widths).flatMap Bytes.toList ++
        (tails.extraData.toList ++ tails.transactions.toList ++ tails.withdrawals.toList ++ tails.blockAccessList.toList) := by
      unfold payloadLayout
      dsimp only
      rw [h3, h2, h1, h0, digitWord 436 (by decide), digitWord 504 (by decide),
        digitWord 508 (by decide), digitWord 528 (by decide)]
      simp [widths, widthWindows, List.append_assoc]
    _ = body.toList := by
      rw [widthWindows_concat, readTails_partition body tails read]
      change (body.extract 0 540).toList ++ body.toList.drop 540 = _
      rw [Bytes.toList_extract, List.drop_zero, Nat.sub_zero, List.take_append_drop]

private def rowLayout (rows : List FieldRow) : List UInt8 :=
  let state := ((rowPairs rows).zip (rows.map (fun q => q.2.2.toByteArray))).foldl appendVariableBytes
    (rowHeadSize rows, [], [])
  state.2.1 ++ state.2.2

private theorem progressiveLayoutFromRows (mask : List Bool) (rows : List FieldRow)
    (certs : ∀ row ∈ rows, Encodes row.1 row.2.1 row.2.2)
    (support : Ssz.Serializable (.progressiveContainer mask (rows.map (·.1))) (.container (rows.map (·.2.1)))) :
    (Ssz.encode _ _ support).data.toList = rowLayout rows := by
  have wire := Ssz.encode_eq _ _ support (rows.map (fun q => q.2.2.toByteArray)) (by
    refine ⟨by simp, ?_⟩
    rw [List.zip_map', List.zip_map']
    intro q membership h
    obtain ⟨row, observed, rfl⟩ := List.mem_map.mp membership
    exact (certs row observed).exactBytes h)
  exact wire

set_option maxRecDepth 1024 in
private theorem payloadModel_cert (body : Bytes) (tails : PayloadTails) (tx : List Bytes)
    (read : readTails body = some tails) (extra : tails.extraData.size ≤ maxExtraDataBytes)
    (divisible : tails.withdrawals.size % 44 = 0) (framedTx : readFrame tails.transactions = .ok tx) :
    Encodes payloadSchema.type (payloadModel body tails tx (withdrawalModels tails.withdrawals)) body := by
  let rows := payloadRows body tails tx
  have head := ((readTails_eq_some body tails).mp read).1.1
  have certs := payloadRows_certs body tails tx head extra divisible framedTx
  have support := payloadModel_support body tails tx read extra divisible framedTx
  change Ssz.Serializable (.progressiveContainer (List.replicate 19 true) (rows.map (·.1)))
    (.container (rows.map (·.2.1))) at support
  have wire := progressiveLayoutFromRows _ rows certs support
  have layout : rowLayout rows = payloadLayout body tails := by
    simp [rowLayout, rowHeadSize, rowPairs, rows, payloadRows, appendVariableBytes, payloadLayout,
      SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _),
      SszType.fixedSize?_eq (.byteList _), SszType.fixedSize?_eq (.progressiveList _),
      SszType.fixedSize?_eq .progressiveByteList, Bytes.size_toByteArray,
      Bytes.toList_toByteArray, List.append_assoc]
  refine ⟨support, ByteArray.ext (Array.toList_inj.mp ?_)⟩
  exact wire.trans (layout.trans (payloadLayout_exact body tails read))

private theorem readModel_cert (body : Bytes) (v : SszValue) (parsed : readModel body = some v) :
    Encodes payloadSchema.type v body := by
  unfold readModel at parsed
  simp only [bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨tails, framed, parsed⟩ := parsed
  split at parsed
  · next valid =>
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at parsed
    obtain ⟨transactions, reached, rfl⟩ := parsed
    have framedTx : readFrame tails.transactions = .ok transactions := by
      cases h : readFrame tails.transactions with
      | error error => simp [h, Except.toOption] at reached
      | ok values => simpa [h, Except.toOption] using reached
    exact payloadModel_cert body tails transactions framed valid.1 valid.2 framedTx
  · contradiction

private theorem decodedPayload_canonical (body : Bytes) (p : ExecutionPayload)
    (accepted : readPayload body = some p) :
    ∃ support : Ssz.Serializable payloadSchema.type (payloadSchema.toValue p),
      Ssz.CountRecoverable payloadSchema.type (payloadSchema.toValue p) ∧
        Ssz.encode _ _ support = body.toByteArray := by
  have model := (readPayload_valid body p accepted).2
  have cert := readModel_cert body (payloadSchema.toValue p) model
  exact ⟨cert.support, actualPayload_countRecoverable p, cert.exactBytes cert.support⟩

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.ExecutionRequests

open STFSpec.Stateless STFSpec.Codec

private theorem byteNat_lt (b : ByteArray) (i : Nat) : byteNat b i < 256 :=
  UInt8.toNat_lt_size (b[i]?.getD 0)

private theorem word4_lt (b : ByteArray) (i : Nat) : word4 b i < 2 ^ 32 := by
  have h0 := byteNat_lt b i
  have h1 := byteNat_lt b (i + 1)
  have h2 := byteNat_lt b (i + 2)
  have h3 := byteNat_lt b (i + 3)
  unfold word4
  omega

private theorem word8_lt (b : ByteArray) (i : Nat) : word8 b i < 2 ^ 64 := by
  have h0 := word4_lt b i
  have h1 := word4_lt b (i + 4)
  unfold word8
  omega

private def Starts.asList (s : Starts) : List Nat :=
  [s.deposits, s.withdrawals, s.consolidations, s.builderDeposits, s.builderExits]

private theorem decode_result (b : ByteArray) (a : ExecutionRequests) :
    decode b = some a ↔
      layoutFits b (readStarts b) ∧ ∃ v, valuesAt b (readStarts b) = some v ∧
        aggregate.ofValue? v = some a := by
  unfold decode
  dsimp only
  split
  · rename_i h
    cases valuesAt b (readStarts b) <;> simp [h]
  · rename_i h
    simp [h]

private theorem starts_fit (b : ByteArray) (s : Nat) (hs : s ∈ (readStarts b).asList) :
    s < 2 ^ 32 := by
  simp only [readStarts, Starts.asList, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> apply word4_lt

private theorem full_chunks (b : ByteArray) (s : Starts) (h : layoutFits b s) :
    ((s.withdrawals - s.deposits) / width deposit) * width deposit = s.withdrawals - s.deposits ∧
    ((s.consolidations - s.withdrawals) / width withdrawal) * width withdrawal =
      s.consolidations - s.withdrawals ∧
    ((s.builderDeposits - s.consolidations) / width consolidation) * width consolidation =
      s.builderDeposits - s.consolidations ∧
    ((s.builderExits - s.builderDeposits) / width builderDeposit) * width builderDeposit =
      s.builderExits - s.builderDeposits ∧
    ((b.size - s.builderExits) / width builderExit) * width builderExit = b.size - s.builderExits := by
  have exactDivision (n k : Nat) (modZero : n % k = 0) : (n / k) * k = n := by
    simpa [modZero, Nat.mul_comm] using Nat.mod_add_div n k
  exact ⟨exactDivision _ _ h.2.1, exactDivision _ _ h.2.2.1, exactDivision _ _ h.2.2.2.1,
    exactDivision _ _ h.2.2.2.2.1, exactDivision _ _ h.2.2.2.2.2⟩

private inductive ReadyFields : List SszType → Prop
  | nil : ReadyFields []
  | vector {n : Nat} {rest : List SszType} : ReadyFields rest → ReadyFields (.byteVector n :: rest)
  | uint64 {rest : List SszType} : ReadyFields rest → ReadyFields (.uint 8 :: rest)

private def fieldsWidth : List SszType → Nat
  | .byteVector n :: rest => n + fieldsWidth rest
  | .uint 8 :: rest => 8 + fieldsWidth rest
  | _ => 0

private theorem typed_cons {f : SszType} {fs : List SszType} {x : SszValue} {xs : List SszValue}
    (head : SszValue.WellTyped f x)
    (tail : SszValue.WellTyped (.container fs) (.container xs)) :
    SszValue.WellTyped (.container (f :: fs)) (.container (x :: xs)) := by
  have ht := (SszValue.wellTyped_iff _ _).mp tail
  apply (SszValue.wellTyped_iff _ _).mpr
  refine ⟨congrArg Nat.succ ht.1, ?_⟩
  intro p hp
  simp only [List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hin
  · exact head
  · exact ht.2 p hin

private theorem fieldsAt_typed (b : ByteArray) (fs : List SszType) (ready : ReadyFields fs)
    (start : Nat) (bounded : start + fieldsWidth fs ≤ b.size) :
    ∃ vs, fieldsAt b fs start = some vs ∧ SszValue.WellTyped (.container fs) (.container vs) := by
  induction ready generalizing start with
  | nil =>
      refine ⟨[], rfl, (SszValue.wellTyped_iff _ _).mpr ?_⟩
      simp
  | @vector n rest _ ih =>
      have h := bounded
      simp only [fieldsWidth, ← Nat.add_assoc] at h
      obtain ⟨vs, parsed, wt⟩ := ih (start + n) h
      refine ⟨.bytes (b.extract start (start + n)) :: vs, ?_, typed_cons ?_ wt⟩
      · simp [fieldsAt, parsed]
      · have hb : start + n ≤ b.size := by omega
        apply (SszValue.wellTyped_iff _ _).mpr
        simp [Nat.min_eq_left hb]
  | @uint64 rest _ ih =>
      have h := bounded
      simp only [fieldsWidth, ← Nat.add_assoc] at h
      obtain ⟨vs, parsed, wt⟩ := ih (start + 8) h
      refine ⟨.uint (word8 b start) :: vs, ?_, typed_cons ?_ wt⟩
      · simp [fieldsAt, parsed]
      · exact (SszValue.wellTyped_iff _ _).mpr (word8_lt b start)

private theorem mapM_preserves {α β : Type} (f : α → Option β) (xs : List α) (P : β → Prop)
    (ready : ∀ x ∈ xs, ∃ y, f x = some y ∧ P y) :
    ∃ ys, xs.mapM f = some ys ∧ ∀ y ∈ ys, P y := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x rest ih =>
      obtain ⟨y, hy, py⟩ := ready x (by simp)
      obtain ⟨ys, eq, typed⟩ := ih (fun z hz => ready z (List.mem_cons_of_mem x hz))
      refine ⟨y :: ys, ?_, ?_⟩
      · simp [List.mapM_cons, hy, eq]
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact py
        · exact typed w hw

private theorem itemsAt_typed (b : ByteArray) (fs : List SszType) (ready : ReadyFields fs)
    (extent : fieldsWidth fs = width (.container fs)) (start stop : Nat)
    (ordered : start ≤ stop) (bounded : stop ≤ b.size) :
    ∃ v, itemsAt b (.container fs) start stop = some v ∧
      SszValue.WellTyped (.progressiveList (.container fs)) v := by
  let k := width (.container fs)
  let readItem := fun i : Nat => SszValue.container <$> fieldsAt b fs (start + k * i)
  have h : ∀ i ∈ List.range ((stop - start) / k),
      ∃ v, readItem i = some v ∧ SszValue.WellTyped (.container fs) v := by
    intro i hi
    have index := List.mem_range.mp hi
    have limit : k * (i + 1) ≤ stop - start :=
      Nat.le_trans (Nat.mul_le_mul_left k (Nat.succ_le_of_lt index)) (Nat.mul_div_le _ _)
    have childBound : start + k * i + fieldsWidth fs ≤ b.size := by
      rw [extent]
      change start + k * i + k ≤ b.size
      rw [Nat.mul_add, Nat.mul_one] at limit
      omega
    obtain ⟨values, exactFields, typed⟩ := fieldsAt_typed b fs ready _ childBound
    exact ⟨.container values, by simp [readItem, exactFields], typed⟩
  obtain ⟨vs, exactItems, typed⟩ := mapM_preserves readItem _ _ h
  refine ⟨.list vs, ?_, (SszValue.wellTyped_iff _ _).mpr typed⟩
  change SszValue.list <$> (List.range ((stop - start) / k)).mapM readItem = some (.list vs)
  simp [exactItems]

private theorem aggregate_values_typed (b : ByteArray) (s : Starts) (h : ordered b s) :
    ∃ v, valuesAt b s = some v ∧ SszValue.WellTyped aggregate.type v := by
  rcases h with ⟨_, _, hi0, hi1, hi2, hi3, hi4⟩
  obtain ⟨d, ed, td⟩ := itemsAt_typed b [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96, .uint 8]
    (by repeat constructor) (by decide) s.deposits s.withdrawals hi0 (by omega)
  obtain ⟨w, ew, tw⟩ := itemsAt_typed b [.byteVector 20, .byteVector 48, .uint 8]
    (by repeat constructor) (by decide) s.withdrawals s.consolidations hi1 (by omega)
  obtain ⟨c, ec, tc⟩ := itemsAt_typed b [.byteVector 20, .byteVector 48, .byteVector 48]
    (by repeat constructor) (by decide) s.consolidations s.builderDeposits hi2 (by omega)
  obtain ⟨bd, ebd, tbd⟩ := itemsAt_typed b [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96]
    (by repeat constructor) (by decide) s.builderDeposits s.builderExits hi3 (by omega)
  obtain ⟨be, ebe, tbe⟩ := itemsAt_typed b [.byteVector 20, .byteVector 48]
    (by repeat constructor) (by decide) s.builderExits b.size hi4 (by omega)
  change itemsAt b deposit _ _ = _ at ed
  change itemsAt b withdrawal _ _ = _ at ew
  change itemsAt b consolidation _ _ = _ at ec
  change itemsAt b builderDeposit _ _ = _ at ebd
  change itemsAt b builderExit _ _ = _ at ebe
  refine ⟨.container [d, w, c, bd, be], by simp [valuesAt, ed, ew, ec, ebd, ebe],
    (SszValue.wellTyped_iff _ _).mpr ?_⟩
  change 5 = 5 ∧ ∀ p ∈ [(.progressiveList deposit, d), (.progressiveList withdrawal, w),
    (.progressiveList consolidation, c), (.progressiveList builderDeposit, bd),
    (.progressiveList builderExit, be)], SszValue.WellTyped p.1 p.2
  refine ⟨rfl, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact td
  · exact tw
  · exact tc
  · exact tbd
  · exact tbe

private theorem accepted_raw_and_typed (b : ByteArray) (a : ExecutionRequests)
    (h : decode b = some a) :
    layoutFits b (readStarts b) ∧ ∃ v, valuesAt b (readStarts b) = some v ∧
      SszValue.WellTyped aggregate.type v ∧ aggregate.toValue a = v := by
  obtain ⟨admitted, v, ev, typedValue⟩ := (decode_result b a).mp h
  obtain ⟨v', ev', wt⟩ := aggregate_values_typed b _ admitted.1
  have eq : v = v' := Option.some.inj (ev.symm.trans ev')
  subst v'
  exact ⟨admitted, v, ev, wt, (ExecutionRequests.ssz_toValue_ofValue v a ⟨wt, typedValue⟩).2⟩

private theorem list_length_of_mapM {α β : Type} (f : α → Option β) (xs : List α)
    (ys : List β) (eq : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa [List.mapM_nil] using congrArg (Option.map List.length) eq.symm
  | cons x rest ih =>
      cases hx : f x with
      | none => simp [List.mapM_cons, hx] at eq
      | some y =>
          cases hz : rest.mapM f with
          | none => simp [List.mapM_cons, hx, hz] at eq
          | some zs =>
              have shape : y :: zs = ys := by simpa [List.mapM_cons, hx, hz] using eq
              rw [← shape, List.length_cons, List.length_cons, ih zs hz]

private theorem itemsAt_count (b : ByteArray) (t : SszType) (start stop : Nat) (xs : List SszValue)
    (h : itemsAt b t start stop = some (.list xs)) :
    xs.length = (stop - start) / width t := by
  cases t <;> try contradiction
  rename_i fs
  let indices := List.range ((stop - start) / width (.container fs))
  let f := fun i : Nat => SszValue.container <$> fieldsAt b fs (start + width (.container fs) * i)
  change SszValue.list <$> indices.mapM f = some (.list xs) at h
  cases h' : indices.mapM f with
  | none => simp [h'] at h
  | some observed =>
      have eq : observed = xs := by simpa [h'] using h
      subst observed
      simpa [indices] using list_length_of_mapM f indices xs h'

private theorem typed_counts (b : ByteArray) (s : Starts) (a : ExecutionRequests)
    (h : valuesAt b s = some (aggregate.toValue a)) :
    a.deposits.size = (s.withdrawals - s.deposits) / width deposit ∧
      a.withdrawals.size = (s.consolidations - s.withdrawals) / width withdrawal ∧
      a.consolidations.size = (s.builderDeposits - s.consolidations) / width consolidation ∧
      a.builderDeposits.size = (s.builderExits - s.builderDeposits) / width builderDeposit ∧
      a.builderExits.size = (b.size - s.builderExits) / width builderExit := by
  change (itemsAt b deposit s.deposits s.withdrawals).bind _ = _ at h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  change (itemsAt b withdrawal s.withdrawals s.consolidations).bind _ = _ at h
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
  change (itemsAt b consolidation s.consolidations s.builderDeposits).bind _ = _ at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  change (itemsAt b builderDeposit s.builderDeposits s.builderExits).bind _ = _ at h
  obtain ⟨bd, hbd, h⟩ := Option.bind_eq_some_iff.mp h
  change (itemsAt b builderExit s.builderExits b.size).bind _ = _ at h
  obtain ⟨be, hbe, h⟩ := Option.bind_eq_some_iff.mp h
  have shape := Option.some.inj h
  change SszValue.container [d, w, c, bd, be] = SszValue.container [
    .list (a.deposits.toList.map DepositRequest.instSszSchema.toValue),
    .list (a.withdrawals.toList.map WithdrawalRequest.instSszSchema.toValue),
    .list (a.consolidations.toList.map ConsolidationRequest.instSszSchema.toValue),
    .list (a.builderDeposits.toList.map BuilderDepositRequest.instSszSchema.toValue),
    .list (a.builderExits.toList.map BuilderExitRequest.instSszSchema.toValue)] at shape
  simp only [SszValue.container.injEq, List.cons.injEq] at shape
  obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := shape
  exact ⟨by simpa using itemsAt_count _ _ _ _ _ hd,
    by simpa using itemsAt_count _ _ _ _ _ hw,
    by simpa using itemsAt_count _ _ _ _ _ hc,
    by simpa using itemsAt_count _ _ _ _ _ hbd,
    by simpa using itemsAt_count _ _ _ _ _ hbe⟩

private theorem widths_reduced :
    width deposit = 192 ∧ width withdrawal = 76 ∧ width consolidation = 116 ∧
      width builderDeposit = 184 ∧ width builderExit = 68 := by decide

private theorem starts_exact (b : ByteArray) (s : Starts) (a : ExecutionRequests)
    (h : layoutFits b s) (hv : valuesAt b s = some (aggregate.toValue a)) :
    s.asList = STFSpec.Stateless.Decoder.RequestModel.starts a := by
  have size := full_chunks b s h
  rcases typed_counts b s a hv with ⟨d, w, c, bd, be⟩
  rw [← d, ← w, ← c, ← bd, ← be] at size
  obtain ⟨wd, ww, wc, wbd, wbe⟩ := widths_reduced
  rw [wd, ww, wc, wbd, wbe] at size
  rcases h.1 with ⟨_, head, first, second, third, fourth, last⟩
  rcases size with ⟨spanD, spanW, spanC, spanBD, spanBE⟩
  have eW : s.withdrawals = 20 + 192 * a.deposits.size := by omega
  have eC : s.consolidations = 20 + 192 * a.deposits.size + 76 * a.withdrawals.size := by omega
  have eBD : s.builderDeposits = 20 + 192 * a.deposits.size +
      76 * a.withdrawals.size + 116 * a.consolidations.size := by omega
  have eBE : s.builderExits = 20 + 192 * a.deposits.size +
      76 * a.withdrawals.size + 116 * a.consolidations.size + 184 * a.builderDeposits.size := by omega
  rw [Starts.asList, STFSpec.Stateless.Decoder.RequestModel.starts,
    head, eW, eC, eBD, eBE]

private theorem accepted_serializable (b : ByteArray) (a : ExecutionRequests)
    (h : decode b = some a) : Ssz.Serializable aggregate.type (aggregate.toValue a) := by
  obtain ⟨admitted, v, raw, _, exactModel⟩ := accepted_raw_and_typed b a h
  rw [← exactModel] at raw
  have headEq := starts_exact b (readStarts b) a admitted raw
  apply STFSpec.Stateless.Decoder.RequestModel.supported a
  rw [← headEq]
  exact starts_fit b

open STFSpec.Base

private theorem word4_is_uint (b : ByteArray) (i : Nat) (bounded : i + 4 ≤ b.size) :
    word4 b i = Uint.ofLeBytes (Bytes.ofByteArray (b.extract i (i + 4))) := by
  have h0 : i < b.size := by omega
  have h1 : i + 1 < b.size := by omega
  have h2 : i + 2 < b.size := by omega
  have h3 : i + 3 < b.size := by omega
  rw [ByteArray.extract_add_four bounded, Uint.ofLeBytes, Bytes.foldr_eq]
  change word4 b i = [b[i], b[i + 1], b[i + 2], b[i + 3]].foldr
    (fun byte acc => 256 * acc + byte.toNat) 0
  simp only [word4, byteNat, getElem?_pos, h0, h1, h2, h3, Option.getD_some,
    List.foldr_cons, List.foldr_nil]
  omega

private theorem word8_is_uint (b : ByteArray) (i : Nat) (bounded : i + 8 ≤ b.size) :
    word8 b i = Uint.ofLeBytes (Bytes.ofByteArray (b.extract i (i + 8))) := by
  have split := ByteArray.extract_eq_extract_append_extract (a := b) (i + 4)
    (show i ≤ i + 4 by omega) (show i + 4 ≤ i + 8 by omega)
  have h0 : i + 4 ≤ b.size := by omega
  have h1 : (i + 4) + 4 ≤ b.size := by omega
  rw [split, show i + 8 = (i + 4) + 4 by omega, ByteArray.extract_add_four h0,
    ByteArray.extract_add_four h1, ← List.toByteArray_append, Uint.ofLeBytes, Bytes.foldr_eq]
  have low := word4_is_uint b i h0
  have high := word4_is_uint b (i + 4) h1
  rw [ByteArray.extract_add_four h0, Uint.ofLeBytes, Bytes.foldr_eq] at low
  rw [ByteArray.extract_add_four h1, Uint.ofLeBytes, Bytes.foldr_eq] at high
  let l0 : List UInt8 := [b[i], b[i + 1], b[i + 2], b[i + 3]]
  let l1 : List UInt8 := [b[i + 4], b[i + 4 + 1], b[i + 4 + 2], b[i + 4 + 3]]
  change word4 b i = l0.foldr (fun byte acc => 256 * acc + byte.toNat) 0 at low
  change word4 b (i + 4) = l1.foldr (fun byte acc => 256 * acc + byte.toNat) 0 at high
  change word8 b i = (l0 ++ l1).foldr (fun byte acc => 256 * acc + byte.toNat) 0
  simp only [word8, low, high, l0, l1, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
  omega

private theorem wire_uint64 (b : ByteArray) (i : Nat) (bounded : i + 8 ≤ b.size) :
    ∃ support : Ssz.Serializable (.uint 8) (.uint (word8 b i)),
      Ssz.encode (.uint 8) (.uint (word8 b i)) support = b.extract i (i + 8) := by
  let chunk := Bytes.ofByteArray (b.extract i (i + 8))
  have size : chunk.size = 8 := by
    rw [← Bytes.size_toByteArray, Bytes.toByteArray_ofByteArray, ByteArray.size_extract,
      Nat.min_eq_left bounded]
    omega
  rw [word8_is_uint b i bounded]
  simpa only [chunk, Bytes.toByteArray_ofByteArray] using
    STFSpec.Stateless.Decoder.LittleEndian.encode_decoded_uint 8 chunk size (by decide)

private theorem wire_offset (b : ByteArray) (i : Nat) (bounded : i + 4 ≤ b.size) :
    ((List.range 4).map (fun j => UInt8.ofNat ((word4 b i / 256 ^ j) % 256))) =
      (b.extract i (i + 4)).data.toList := by
  let chunk := Bytes.ofByteArray (b.extract i (i + 4))
  have size : chunk.size = 4 := by
    rw [← Bytes.size_toByteArray, Bytes.toByteArray_ofByteArray, ByteArray.size_extract,
      Nat.min_eq_left bounded]
    omega
  rw [word4_is_uint b i bounded]
  exact STFSpec.Stateless.Decoder.LittleEndian.little_endian_digits 4 chunk size

private def concatWires (bs : List ByteArray) : ByteArray :=
  ((bs.map fun b => b.data.toList).flatten).toByteArray

private theorem concatWires_cons (b : ByteArray) (bs : List ByteArray) :
    concatWires (b :: bs) = b ++ concatWires bs := by
  cases b
  simp [concatWires, List.toByteArray_append]
  apply ByteArray.ext
  simp [List.data_toByteArray]

private theorem concatWires_append (as bs : List ByteArray) :
    concatWires (as ++ bs) = concatWires as ++ concatWires bs := by
  induction as with
  | nil => simp [concatWires]
  | cons a rest ih =>
      simp only [List.cons_append, concatWires_cons, ih, ByteArray.append_assoc]

private def WireCert (pairs : List (SszType × SszValue)) (parts : List ByteArray) : Prop :=
  pairs.length = parts.length ∧ ∀ q ∈ pairs.zip parts,
    ∃ support : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 support = q.2

private theorem WireCert.cons {p : SszType × SszValue} {ps : List (SszType × SszValue)}
    {part : ByteArray} {parts : List ByteArray}
    (head : ∃ h : Ssz.Serializable p.1 p.2, Ssz.encode p.1 p.2 h = part)
    (tail : WireCert ps parts) : WireCert (p :: ps) (part :: parts) := by
  refine ⟨congrArg Nat.succ tail.1, ?_⟩
  intro q hq
  simp only [List.zip_cons_cons, List.mem_cons] at hq
  rcases hq with rfl | inTail
  · exact head
  · exact tail.2 q inTail

private theorem WireCert.q80 {ps : List (SszType × SszValue)} {bs : List ByteArray}
    (cert : WireCert ps bs) : ps.length = bs.length ∧ ∀ q ∈ ps.zip bs,
      ∀ h : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 h = q.2 := by
  refine ⟨cert.1, ?_⟩
  intro q hq h
  obtain ⟨_, eq⟩ := cert.2 q hq
  exact eq

private theorem WireCert.supports {ps : List (SszType × SszValue)} {bs : List ByteArray}
    (cert : WireCert ps bs) (p : SszType × SszValue) (hp : p ∈ ps) :
    Ssz.Serializable p.1 p.2 := by
  induction ps generalizing bs with
  | nil => simp at hp
  | cons head rest ih =>
      cases bs with
      | nil =>
          have len := cert.1
          simp at len
      | cons part tail =>
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hin
          · obtain ⟨supported, _⟩ := cert.2 (p, part) (by simp)
            exact supported
          · apply ih (bs := tail) _ hin
            refine ⟨Nat.succ.inj cert.1, ?_⟩
            intro q hq
            exact cert.2 q (by simp [hq])

private theorem ready_fixed (fs : List SszType) (ready : ReadyFields fs) :
    ∀ x ∈ fs, ∃ n, x.fixedSize? = some n := by
  induction ready with
  | nil => simp
  | @vector n rest _ ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hin
      · exact ⟨n, SszType.fixedSize?_eq _⟩
      · exact ih x hin
  | @uint64 rest _ ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hin
      · exact ⟨8, SszType.fixedSize?_eq _⟩
      · exact ih x hin

private theorem byte_part (b : ByteArray) (i n : Nat) (bounded : i + n ≤ b.size) :
    ∃ h : Ssz.Serializable (.byteVector n) (.bytes (b.extract i (i + n))),
      Ssz.encode _ _ h = b.extract i (i + n) := by
  have size : (b.extract i (i + n)).size = n := by simp [Nat.min_eq_left bounded]
  let support := (Ssz.serializable_iff (.byteVector n) (.bytes (b.extract i (i + n)))).mpr size
  exact ⟨support, ByteArray.ext (Array.toList_inj.mp (Ssz.encode_eq _ _ support))⟩

private theorem fields_complete (b : ByteArray) (fs : List SszType) (ready : ReadyFields fs)
    (start : Nat) (bounded : start + fieldsWidth fs ≤ b.size) :
    ∃ vs parts, fieldsAt b fs start = some vs ∧ fs.length = vs.length ∧
      WireCert (fs.zip vs) parts ∧ concatWires parts = b.extract start (start + fieldsWidth fs) := by
  induction ready generalizing start with
  | nil => exact ⟨[], [], rfl, rfl, ⟨rfl, by simp⟩, by simp [concatWires, fieldsWidth]⟩
  | @vector n rest _ ih =>
      have h := bounded
      simp only [fieldsWidth, ← Nat.add_assoc] at h
      obtain ⟨vs, parts, er, len, cert, reconstruction⟩ := ih (start + n) h
      let chunk := b.extract start (start + n)
      refine ⟨.bytes chunk :: vs, chunk :: parts, by simp [fieldsAt, er, chunk], congrArg Nat.succ len,
        cert.cons (byte_part b start n (by omega)), ?_⟩
      rw [concatWires_cons, reconstruction]
      simp only [fieldsWidth, ← Nat.add_assoc]
      exact (ByteArray.extract_eq_extract_append_extract (start + n) (by omega) (by omega)).symm
  | @uint64 rest _ ih =>
      have h := bounded
      simp only [fieldsWidth, ← Nat.add_assoc] at h
      obtain ⟨vs, parts, er, len, cert, reconstruction⟩ := ih (start + 8) h
      let chunk := b.extract start (start + 8)
      refine ⟨.uint (word8 b start) :: vs, chunk :: parts, by simp [fieldsAt, er], congrArg Nat.succ len,
        cert.cons (wire_uint64 b start (by omega)), ?_⟩
      rw [concatWires_cons, reconstruction]
      simp only [fieldsWidth, ← Nat.add_assoc]
      exact (ByteArray.extract_eq_extract_append_extract (start + 8) (by omega) (by omega)).symm

private theorem fields_item_wire (b : ByteArray) (fs : List SszType) (ready : ReadyFields fs)
    (start : Nat) (bound : start + fieldsWidth fs ≤ b.size) :
    ∃ v, (.container <$> fieldsAt b fs start) = some v ∧
      ∃ support : Ssz.Serializable (.container fs) v,
        Ssz.encode _ _ support = b.extract start (start + fieldsWidth fs) := by
  obtain ⟨vs, parts, er, hl, cert, layout⟩ := fields_complete b fs ready start bound
  let support := STFSpec.Stateless.Decoder.RequestModel.fixed_container_supported
    fs vs hl cert.supports (ready_fixed fs ready)
  have bytes := STFSpec.Stateless.Decoder.RequestModel.fixed_container_wire
    fs vs support parts cert.q80 (ready_fixed fs ready)
  refine ⟨.container vs, by simp [er], support, ?_⟩
  rw [← layout]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa only [concatWires, List.toList_data_toByteArray] using bytes

private theorem indexed_cert (t : SszType) (f : Nat → Option SszValue) (chunk : Nat → ByteArray)
    (indices : List Nat)
    (each : ∀ i ∈ indices, ∃ v, f i = some v ∧
      ∃ h : Ssz.Serializable t v, Ssz.encode _ _ h = chunk i) :
    ∃ vs, indices.mapM f = some vs ∧ WireCert (vs.map fun v => (t, v)) (indices.map chunk) := by
  induction indices with
  | nil => exact ⟨[], rfl, ⟨rfl, by simp⟩⟩
  | cons i rest ih =>
      obtain ⟨v, h, hcert⟩ := each i (by simp)
      obtain ⟨vs, hv, cert⟩ := ih (fun j hj => each j (List.mem_cons_of_mem i hj))
      exact ⟨v :: vs, by simp [List.mapM_cons, h, hv], cert.cons hcert⟩

private theorem concat_chunks (b : ByteArray) (start width count : Nat) :
    concatWires ((List.range count).map fun i =>
      b.extract (start + width * i) (start + width * (i + 1))) =
      b.extract start (start + width * count) := by
  induction count with
  | zero => simp [concatWires]
  | succ n ih =>
      rw [List.range_succ, List.map_append, concatWires_append, ih]
      simp only [List.map_cons, List.map_nil, concatWires_cons]
      have empty : concatWires [] = ByteArray.empty := rfl
      rw [empty, ByteArray.append_empty]
      symm
      apply ByteArray.extract_eq_extract_append_extract (start + width * n)
      · omega
      · rw [Nat.mul_add, Nat.mul_one]
        omega

private theorem fixed_list_raw_wire (t : SszType) (vs : List SszValue) (cuts : List ByteArray)
    (width : Nat) (fixed : t.fixedSize? = some width)
    (cert : WireCert (vs.map fun v => (t, v)) cuts)
    (support : Ssz.Serializable (.progressiveList t) (.list vs)) :
    Ssz.encode _ _ support = concatWires cuts := by
  have exactEncode := Ssz.encode_eq (.progressiveList t) (.list vs) support cuts cert.q80
  dsimp only at exactEncode
  change (Ssz.encode (.progressiveList t) (.list vs) support).data.toList =
    (let r := ((vs.map (fun v => (t, v))).zip cuts).foldl
      (fun (st : Nat × List UInt8 × List UInt8) q => match q.1.1.fixedSize? with
        | some _ => (st.1, st.2.1 ++ q.2.data.toList, st.2.2)
        | none => (st.1 + q.2.size, st.2.1 ++
          ((List.range 4).map (fun i => UInt8.ofNat ((st.1 / 256 ^ i) % 256))),
          st.2.2 ++ q.2.data.toList)) (_, [], [])
    r.2.1 ++ r.2.2) at exactEncode
  rw [STFSpec.Stateless.Decoder.RequestModel.fixed_wire_fold
     (hl := cert.1) (hf := fun p hp => by
       obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
       exact ⟨width, fixed⟩)] at exactEncode
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa only [List.nil_append, List.append_nil, concatWires, List.toList_data_toByteArray] using exactEncode

private theorem itemsAt_wire (b : ByteArray) (fs : List SszType) (ready : ReadyFields fs)
    (extent : fieldsWidth fs = width (.container fs)) (start stop : Nat)
    (inOrder : start ≤ stop) (bounded : stop ≤ b.size)
    (exactChunks : ((stop - start) / width (.container fs)) * width (.container fs) = stop - start)
    (fixed : (SszType.container fs).fixedSize? = some (width (.container fs))) :
    ∃ v, itemsAt b (.container fs) start stop = some v ∧
      ∀ support : Ssz.Serializable (.progressiveList (.container fs)) v,
        Ssz.encode _ _ support = b.extract start stop := by
  let k := width (.container fs)
  let count := (stop - start) / k
  let f := fun i : Nat => SszValue.container <$> fieldsAt b fs (start + k * i)
  let chunk := fun i : Nat => b.extract (start + k * i) (start + k * (i + 1))
  have h : ∀ i ∈ List.range count, ∃ v, f i = some v ∧
      ∃ support : Ssz.Serializable (.container fs) v, Ssz.encode _ _ support = chunk i := by
    intro i hi
    have index := List.mem_range.mp hi
    have limit : k * (i + 1) ≤ stop - start :=
      Nat.le_trans (Nat.mul_le_mul_left k (Nat.succ_le_of_lt index)) (Nat.mul_div_le _ _)
    have childBound : start + k * i + fieldsWidth fs ≤ b.size := by
      rw [extent]
      change start + k * i + k ≤ b.size
      rw [Nat.mul_add, Nat.mul_one] at limit
      omega
    obtain ⟨v, hv, hs, result⟩ := fields_item_wire b fs ready _ childBound
    refine ⟨v, hv, hs, ?_⟩
    rw [result, extent]
    change b.extract (start + k * i) (start + k * i + k) = chunk i
    simp only [chunk, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  obtain ⟨vs, hv, cert⟩ := indexed_cert (.container fs) f chunk (List.range count) h
  refine ⟨.list vs, ?_, ?_⟩
  · change SszValue.list <$> (List.range count).mapM f = some (.list vs)
    simp [hv]
  · intro support
    rw [fixed_list_raw_wire _ _ _ k fixed cert support]
    change concatWires ((List.range count).map fun i =>
      b.extract (start + k * i) (start + k * (i + 1))) = _
    rw [concat_chunks]
    have term : start + k * count = stop := by
      have ex : count * k = stop - start := exactChunks
      rw [Nat.mul_comm k count, ex]
      omega
    rw [term]

private theorem toList_join (b : ByteArray) (i j k : Nat) (left : i ≤ j) (right : j ≤ k) :
    (b.extract i j).data.toList ++ (b.extract j k).data.toList = (b.extract i k).data.toList := by
  have append := congrArg (fun c : ByteArray => c.data.toList)
    (ByteArray.extract_eq_extract_append_extract (a := b) j left right).symm
  simpa only [ByteArray.toList_data_append] using append

private abbrev digits4 (offset : Nat) : List UInt8 :=
  (List.range 4).map fun i => UInt8.ofNat ((offset / 256 ^ i) % 256)

private theorem accepted_canonical (b : ByteArray) (a : ExecutionRequests)
    (h : decode b = some a) :
    ∃ support : Ssz.Serializable aggregate.type (aggregate.toValue a),
      Ssz.encode _ _ support = b := by
  obtain ⟨admitInput, v, raw, _, exactModel⟩ := accepted_raw_and_typed b a h
  rw [← exactModel] at raw
  let s := readStarts b
  change layoutFits b s at admitInput
  change valuesAt b s = some (aggregate.toValue a) at raw
  have fit : ∀ o ∈ STFSpec.Stateless.Decoder.RequestModel.starts a, o < 2 ^ 32 := by
    rw [← starts_exact b s a admitInput raw]
    exact starts_fit b
  let support := accepted_serializable b a h
  refine ⟨support, ByteArray.ext (Array.toList_inj.mp ?_)⟩
  obtain ⟨bHead, first, in0, in1, in2, in3, in4⟩ := admitInput.1
  obtain ⟨cd, cw, cc, cbd, cbe⟩ := full_chunks b s admitInput
  obtain ⟨d, ed, wd⟩ := itemsAt_wire b [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96, .uint 8]
    (by repeat constructor) (by decide) s.deposits s.withdrawals in0 (by omega) cd (by decide)
  obtain ⟨w, ew, ww⟩ := itemsAt_wire b [.byteVector 20, .byteVector 48, .uint 8]
    (by repeat constructor) (by decide) s.withdrawals s.consolidations in1 (by omega) cw (by decide)
  obtain ⟨c, ec, wc⟩ := itemsAt_wire b [.byteVector 20, .byteVector 48, .byteVector 48]
    (by repeat constructor) (by decide) s.consolidations s.builderDeposits in2 (by omega) cc (by decide)
  obtain ⟨bd, ebd, wbd⟩ := itemsAt_wire b [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96]
    (by repeat constructor) (by decide) s.builderDeposits s.builderExits in3 (by omega) cbd (by decide)
  obtain ⟨be, ebe, wbe⟩ := itemsAt_wire b [.byteVector 20, .byteVector 48]
    (by repeat constructor) (by decide) s.builderExits b.size in4 (by omega) cbe (by decide)
  change itemsAt b deposit _ _ = _ at ed
  change itemsAt b withdrawal _ _ = _ at ew
  change itemsAt b consolidation _ _ = _ at ec
  change itemsAt b builderDeposit _ _ = _ at ebd
  change itemsAt b builderExit _ _ = _ at ebe
  have rebuilt : valuesAt b s = some (.container [d, w, c, bd, be]) := by
    simp [valuesAt, ed, ew, ec, ebd, ebe]
  have shape := Option.some.inj (rebuilt.symm.trans raw)
  change SszValue.container [d, w, c, bd, be] = SszValue.container [
    .list (a.deposits.toList.map DepositRequest.instSszSchema.toValue),
    .list (a.withdrawals.toList.map WithdrawalRequest.instSszSchema.toValue),
    .list (a.consolidations.toList.map ConsolidationRequest.instSszSchema.toValue),
    .list (a.builderDeposits.toList.map BuilderDepositRequest.instSszSchema.toValue),
    .list (a.builderExits.toList.map BuilderExitRequest.instSszSchema.toValue)] at shape
  simp only [SszValue.container.injEq, List.cons.injEq] at shape
  obtain ⟨rfl, rfl, rfl, rfl, rfl, _⟩ := shape
  have encoded := STFSpec.Stateless.Decoder.RequestModel.whole_wire a fit
    (b.extract s.deposits s.withdrawals) (b.extract s.withdrawals s.consolidations)
    (b.extract s.consolidations s.builderDeposits) (b.extract s.builderDeposits s.builderExits)
    (b.extract s.builderExits b.size) wd ww wc wbd wbe
  rw [SszSchema.encodeBytes_eq] at encoded
  change (Ssz.encode aggregate.type (aggregate.toValue a) support).data.toList = _ at encoded
  have zd : (b.extract s.deposits s.withdrawals).size = s.withdrawals - s.deposits := by
    simp only [ByteArray.size_extract, Nat.min_eq_left (show s.withdrawals ≤ b.size by omega)]
  have zw : (b.extract s.withdrawals s.consolidations).size = s.consolidations - s.withdrawals := by
    simp only [ByteArray.size_extract, Nat.min_eq_left (show s.consolidations ≤ b.size by omega)]
  have zc : (b.extract s.consolidations s.builderDeposits).size = s.builderDeposits - s.consolidations := by
    simp only [ByteArray.size_extract, Nat.min_eq_left (show s.builderDeposits ≤ b.size by omega)]
  have zb : (b.extract s.builderDeposits s.builderExits).size = s.builderExits - s.builderDeposits := by
    simp only [ByteArray.size_extract, Nat.min_eq_left in4]
  have off0 : digits4 20 = (b.extract 0 4).data.toList := by
    rw [← first]
    exact wire_offset b 0 (by omega)
  have off1 : digits4 (20 + (b.extract s.deposits s.withdrawals).size) =
      (b.extract 4 8).data.toList := by
    rw [zd, show 20 + (s.withdrawals - s.deposits) = s.withdrawals by omega]
    exact wire_offset b 4 (by omega)
  have off2 : digits4 (20 + (b.extract s.deposits s.withdrawals).size +
      (b.extract s.withdrawals s.consolidations).size) = (b.extract 8 12).data.toList := by
    rw [zd, zw, show 20 + (s.withdrawals - s.deposits) + (s.consolidations - s.withdrawals) =
      s.consolidations by omega]
    exact wire_offset b 8 (by omega)
  have off3 : digits4 (20 + (b.extract s.deposits s.withdrawals).size +
      (b.extract s.withdrawals s.consolidations).size + (b.extract s.consolidations s.builderDeposits).size) =
      (b.extract 12 16).data.toList := by
    rw [zd, zw, zc, show 20 + (s.withdrawals - s.deposits) + (s.consolidations - s.withdrawals) +
      (s.builderDeposits - s.consolidations) = s.builderDeposits by omega]
    exact wire_offset b 12 (by omega)
  have off4 : digits4 (20 + (b.extract s.deposits s.withdrawals).size +
      (b.extract s.withdrawals s.consolidations).size + (b.extract s.consolidations s.builderDeposits).size +
      (b.extract s.builderDeposits s.builderExits).size) = (b.extract 16 20).data.toList := by
    rw [zd, zw, zc, zb, show 20 + (s.withdrawals - s.deposits) + (s.consolidations - s.withdrawals) +
      (s.builderDeposits - s.consolidations) + (s.builderExits - s.builderDeposits) =
      s.builderExits by omega]
    exact wire_offset b 16 (by omega)
  simp only [digits4] at off0 off1 off2 off3 off4
  rw [off0, off1, off2, off3, off4] at encoded
  rw [toList_join b 0 4 8 (by decide) (by decide),
    toList_join b 0 8 12 (by decide) (by decide),
    toList_join b 0 12 16 (by decide) (by decide),
    toList_join b 0 16 20 (by decide) (by decide)] at encoded
  have joinFirst : (b.extract 0 20).data.toList ++ (b.extract s.deposits s.withdrawals).data.toList =
      (b.extract 0 s.withdrawals).data.toList := by
    rw [← first]
    exact toList_join b 0 s.deposits s.withdrawals (by omega) in0
  rw [joinFirst, toList_join b 0 s.withdrawals s.consolidations (by omega) in1,
    toList_join b 0 s.consolidations s.builderDeposits (by omega) in2,
    toList_join b 0 s.builderDeposits s.builderExits (by omega) in3,
    toList_join b 0 s.builderExits b.size (by omega) in4, ByteArray.extract_zero_size] at encoded
  exact encoded

private abbrev leDigits (width value : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofNat ((value / 256 ^ i) % 256))

private theorem num_leDigits (w n : Nat) (fit : n < 2 ^ (8 * w)) :
    Uint.ofLeBytes (Bytes.ofList (leDigits w n)) = n := by
  have digits : leDigits w n = (FixedBytes.ofLeNat n : FixedBytes w).toBytes.toList := by
    rw [FixedBytes.toBytes_ofLeNat, Bytes.toList_generate]
    apply List.map_congr_left
    intro i _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    apply UInt8.toNat_inj.mp
    exact Nat.mod_mod _ _
  rw [digits, Bytes.ofList_toList, Uint.ofLeBytes_eq_reverse,
    FixedBytes.toBytes_ofLeNat_eq_reverse, Bytes.toList_ofList, List.reverse_reverse,
    Bytes.ofList_toList, Uint.ofBeBytes_eq_fold, ← FixedBytes.toNat_eq_fold,
    FixedBytes.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem cut_wire (input : ByteArray) (prefixBytes cells tail : List UInt8)
    (layout : input.data.toList = prefixBytes ++ cells ++ tail) :
    input.extract prefixBytes.length (prefixBytes.length + cells.length) = cells.toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    layout, Nat.add_sub_cancel_left, List.append_assoc, List.drop_append_length, List.take_append_length,
    List.toList_data_toByteArray]

private inductive FixedCells : List SszType → List SszValue → Prop where
  | nil : FixedCells [] []
  | vector {n : Nat} {b : ByteArray} {fs : List SszType} {vs : List SszValue}
      (sized : b.size = n) (tail : FixedCells fs vs) :
      FixedCells (.byteVector n :: fs) (.bytes b :: vs)
  | uint64 {v : Nat} {fs : List SszType} {vs : List SszValue}
      (fit : v < 2 ^ 64) (tail : FixedCells fs vs) :
      FixedCells (.uint 8 :: fs) (.uint v :: vs)

private def rawFieldWire : SszValue → List UInt8
  | .bytes b => b.data.toList
  | .uint n => leDigits 8 n
  | _ => []

private abbrev cellsWire (vs : List SszValue) : List UInt8 := vs.flatMap rawFieldWire

private theorem fixedCells_length (fs : List SszType) (vs : List SszValue) (model : FixedCells fs vs) :
    (cellsWire vs).length = fieldsWidth fs := by
  induction model with
  | nil => rfl
  | vector size _ ih =>
      simp [rawFieldWire, fieldsWidth, List.length_append, size, ih]
  | uint64 _ _ ih =>
      simp [rawFieldWire, fieldsWidth, List.length_append, ih]

private theorem fields_from_wire (input : ByteArray) (fs : List SszType) (vs : List SszValue)
    (model : FixedCells fs vs) (prefixBytes tail : List UInt8)
    (layout : input.data.toList = prefixBytes ++ cellsWire vs ++ tail) :
    fieldsAt input fs prefixBytes.length = some vs := by
  induction model generalizing prefixBytes with
  | nil => rfl
  | @vector n b fs vs sized model ih =>
      have h : input.data.toList = prefixBytes ++ b.data.toList ++ (cellsWire vs ++ tail) := by
        simpa [rawFieldWire, List.append_assoc] using layout
      have read := cut_wire input prefixBytes b.data.toList (cellsWire vs ++ tail) h
      have len : b.data.toList.length = n := by simpa [← ByteArray.size_data] using sized
      rw [len] at read
      have exact : input.extract prefixBytes.length (prefixBytes.length + n) = b := by
        rw [read]
        apply ByteArray.ext
        exact List.data_toByteArray.trans Array.toArray_toList
      have next := ih (prefixBytes ++ b.data.toList) (by simpa [List.append_assoc] using h)
      simp only [List.length_append, len] at next
      simp [fieldsAt, exact, next]
  | @uint64 v fs vs fit model ih =>
      let word := leDigits 8 v
      have h : input.data.toList = prefixBytes ++ word ++ (cellsWire vs ++ tail) := by
        simpa [rawFieldWire, word, List.append_assoc] using layout
      have len : word.length = 8 := by simp [word]
      have total := congrArg List.length h
      simp only [List.length_append, len, Array.length_toList, ByteArray.size_data] at total
      have range : prefixBytes.length + 8 ≤ input.size := by omega
      have read := cut_wire input prefixBytes word (cellsWire vs ++ tail) h
      rw [len] at read
      have exact : word8 input prefixBytes.length = v := by
        rw [word8_is_uint input _ range, read]
        exact num_leDigits 8 v fit
      have next := ih (prefixBytes ++ word) (by simpa [List.append_assoc] using h)
      simp only [List.length_append, len] at next
      simp [fieldsAt, exact, next]

private def modelFields (value : SszValue) : List SszValue :=
  match value with
  | .container fs => fs
  | _ => []

private structure FixedFamily (α : Type) where
  schema : SszSchema α
  fields : List SszType
  itemWidth : Nat
  wire : α → ByteArray
  descriptor : schema.type = .container fields
  widthPositive : 0 < itemWidth
  fixedWidth : width schema.type = itemWidth
  fieldWidth : fieldsWidth fields = itemWidth
  model : ∀ a, schema.toValue a = .container (modelFields (schema.toValue a))
  typed : ∀ a, FixedCells fields (modelFields (schema.toValue a))
  exactWire : ∀ a, (wire a).data.toList = cellsWire (modelFields (schema.toValue a))

private theorem family_item_length {α : Type} (f : FixedFamily α) (a : α) :
    (f.wire a).data.toList.length = f.itemWidth := by
  rw [f.exactWire a, fixedCells_length _ _ (f.typed a), f.fieldWidth]

private def family_wires {α : Type} (f : FixedFamily α) (xs : List α) : List UInt8 :=
  xs.flatMap fun a => (f.wire a).data.toList

private theorem family_wires_length {α : Type} (f : FixedFamily α) (xs : List α) :
    (family_wires f xs).length = xs.length * f.itemWidth := by
  induction xs with
  | nil => simp [family_wires]
  | cons a rest ih =>
      simp [family_wires, List.length_append, family_item_length f a, Nat.succ_mul, Nat.add_comm,
        show (rest.flatMap fun a => (f.wire a).data.toList).length = rest.length * f.itemWidth from ih]

private theorem fixed_items_recovered {α : Type} (f : FixedFamily α) (xs : List α)
    (b : ByteArray) (prefixBytes tail : List UInt8)
    (layout : b.data.toList = prefixBytes ++ family_wires f xs ++ tail) :
    (List.range xs.length).mapM (fun i =>
      SszValue.container <$> fieldsAt b f.fields (prefixBytes.length + f.itemWidth * i)) =
      some (xs.map f.schema.toValue) := by
  induction xs generalizing prefixBytes with
  | nil => rfl
  | cons a rest ih =>
      have here : b.data.toList = prefixBytes ++ cellsWire (modelFields (f.schema.toValue a)) ++
          (family_wires f rest ++ tail) := by
        simpa [family_wires, f.exactWire a, List.append_assoc] using layout
      have head := fields_from_wire b f.fields _ (f.typed a) prefixBytes _ here
      have first :
          SszValue.container <$> fieldsAt b f.fields (prefixBytes.length + f.itemWidth * 0) =
            some (f.schema.toValue a) := by
        rw [Nat.mul_zero, Nat.add_zero, head]
        exact congrArg some (f.model a).symm
      have restLayout : b.data.toList = (prefixBytes ++ (f.wire a).data.toList) ++
          family_wires f rest ++ tail := by
        simpa [family_wires, List.append_assoc] using layout
      have recoveredTail := ih (prefixBytes ++ (f.wire a).data.toList) restLayout
      simp only [List.length_append, family_item_length f a] at recoveredTail
      have regroup (i : Nat) :
          prefixBytes.length + f.itemWidth * i.succ =
            prefixBytes.length + f.itemWidth + f.itemWidth * i := by
        rw [Nat.mul_succ]
        omega
      rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, first, List.mapM_map]
      have tailFun :
          ((fun i => SszValue.container <$> fieldsAt b f.fields (prefixBytes.length + f.itemWidth * i))
            ∘ Nat.succ) =
          (fun i => SszValue.container <$>
            fieldsAt b f.fields (prefixBytes.length + f.itemWidth + f.itemWidth * i)) := by
        funext i
        simp only [Function.comp_apply, regroup]
      rw [tailFun, recoveredTail]
      rfl

private theorem itemsAt_from_family {α : Type} (f : FixedFamily α) (xs : List α) (b : ByteArray)
    (prefixBytes tail : List UInt8)
    (layout : b.data.toList = prefixBytes ++ family_wires f xs ++ tail) :
    itemsAt b f.schema.type prefixBytes.length (prefixBytes.length + (family_wires f xs).length) =
      some (.list (xs.map f.schema.toValue)) := by
  have localWidth : width (.container f.fields) = f.itemWidth := f.descriptor ▸ f.fixedWidth
  rw [f.descriptor]
  change SszValue.list <$> (List.range
    ((prefixBytes.length + (family_wires f xs).length - prefixBytes.length) / width (.container f.fields))).mapM
      (fun i => SszValue.container <$> fieldsAt b f.fields
        (prefixBytes.length + width (.container f.fields) * i)) = _
  rw [Nat.add_sub_cancel_left, localWidth, family_wires_length, Nat.mul_div_left _ f.widthPositive,
    fixed_items_recovered f xs b prefixBytes tail layout]
  rfl

private theorem fixed_bytes_cell {n : Nat} (b : FixedBytes n) :
    b.toBytes.toByteArray.size = n := by
  rw [Bytes.size_toByteArray, FixedBytes.size_toBytes]

private theorem address_cell (a : Address) : a.toBytes.toByteArray.size = 20 := by
  rw [Bytes.size_toByteArray, Address.size_toBytes]

private def depositFamily : FixedFamily DepositRequest where
  schema := DepositRequest.instSszSchema
  fields := [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96, .uint 8]
  itemWidth := 192
  wire := RequestModel.DepositRequest.wire
  descriptor := rfl
  widthPositive := by decide
  fixedWidth := by decide
  fieldWidth := by decide
  model _ := rfl
  typed a := .vector (fixed_bytes_cell a.pubkey) (.vector (fixed_bytes_cell a.withdrawalCredentials)
    (.uint64 a.amount.toNat_lt (.vector (fixed_bytes_cell a.signature)
      (.uint64 a.index.toNat_lt .nil))))
  exactWire a := by
    simp [RequestModel.DepositRequest.wire, modelFields, SszSchema.toValue, rawFieldWire,
      Bytes.toList_toByteArray, List.append_assoc,
      RequestModel.digits]

private def withdrawalFamily : FixedFamily WithdrawalRequest where
  schema := WithdrawalRequest.instSszSchema
  fields := [.byteVector 20, .byteVector 48, .uint 8]
  itemWidth := 76
  wire := RequestModel.WithdrawalRequest.wire
  descriptor := rfl
  widthPositive := by decide
  fixedWidth := by decide
  fieldWidth := by decide
  model _ := rfl
  typed a := .vector (address_cell a.sourceAddress) (.vector (fixed_bytes_cell a.validatorPubkey)
    (.uint64 a.amount.toNat_lt .nil))
  exactWire a := by
    simp [RequestModel.WithdrawalRequest.wire, modelFields, SszSchema.toValue, rawFieldWire,
      Bytes.toList_toByteArray, List.append_assoc,
      RequestModel.digits]

private def consolidationFamily : FixedFamily ConsolidationRequest where
  schema := ConsolidationRequest.instSszSchema
  fields := [.byteVector 20, .byteVector 48, .byteVector 48]
  itemWidth := 116
  wire := RequestModel.ConsolidationRequest.wire
  descriptor := rfl
  widthPositive := by decide
  fixedWidth := by decide
  fieldWidth := by decide
  model _ := rfl
  typed a := .vector (address_cell a.sourceAddress) (.vector (fixed_bytes_cell a.sourcePubkey)
    (.vector (fixed_bytes_cell a.targetPubkey) .nil))
  exactWire a := by
    simp [RequestModel.ConsolidationRequest.wire, modelFields, SszSchema.toValue, rawFieldWire,
      Bytes.toList_toByteArray, List.append_assoc]

private def builderDepositFamily : FixedFamily BuilderDepositRequest where
  schema := BuilderDepositRequest.instSszSchema
  fields := [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96]
  itemWidth := 184
  wire := RequestModel.BuilderDepositRequest.wire
  descriptor := rfl
  widthPositive := by decide
  fixedWidth := by decide
  fieldWidth := by decide
  model _ := rfl
  typed a := .vector (fixed_bytes_cell a.pubkey) (.vector (fixed_bytes_cell a.withdrawalCredentials)
    (.uint64 a.amount.toNat_lt (.vector (fixed_bytes_cell a.signature) .nil)))
  exactWire a := by
    simp [RequestModel.BuilderDepositRequest.wire, modelFields, SszSchema.toValue, rawFieldWire,
      Bytes.toList_toByteArray, List.append_assoc,
      RequestModel.digits]

private def builderExitFamily : FixedFamily BuilderExitRequest where
  schema := BuilderExitRequest.instSszSchema
  fields := [.byteVector 20, .byteVector 48]
  itemWidth := 68
  wire := RequestModel.BuilderExitRequest.wire
  descriptor := rfl
  widthPositive := by decide
  fixedWidth := by decide
  fieldWidth := by decide
  model _ := rfl
  typed a := .vector (address_cell a.sourceAddress) (.vector (fixed_bytes_cell a.pubkey) .nil)
  exactWire a := by
    simp [RequestModel.BuilderExitRequest.wire, modelFields, SszSchema.toValue, rawFieldWire,
      Bytes.toList_toByteArray]

private theorem supported_starts (a : ExecutionRequests)
    (h : Ssz.Serializable aggregate.type (aggregate.toValue a)) :
    ∀ o ∈ RequestModel.starts a, o < 2 ^ 32 := by
  have startsFit := ((Ssz.serializable_iff aggregate.type (aggregate.toValue a)).mp h).2.2
  dsimp only [aggregate, SszSchema.type, SszSchema.toValue, ExecutionRequests.instSszSchema] at startsFit
  simp only [SszType.fixedSize?_eq (.progressiveList _), Option.getD_none,
    List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.foldl_cons, List.foldl_nil, List.nil_append,
    List.append_assoc] at startsFit
  have d : SszType.fixedSize? (.container [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96,
      .uint 8]) = some 192 := by decide
  have w : (.container [.byteVector 20, .byteVector 48, .uint 8] : SszType).fixedSize? = some 76 := by decide
  have c : SszType.fixedSize? (.container [.byteVector 20, .byteVector 48, .byteVector 48]) =
      some 116 := by decide
  have bd : SszType.fixedSize? (.container [.byteVector 48, .byteVector 32, .uint 8, .byteVector 96]) =
      some 184 := by decide
  simpa [RequestModel.starts, d, w, c, bd, List.length_map,
    Array.length_toList] using startsFit

private abbrev depWire (a : ExecutionRequests) := family_wires depositFamily a.deposits.toList
private abbrev wdWire (a : ExecutionRequests) := family_wires withdrawalFamily a.withdrawals.toList
private abbrev conWire (a : ExecutionRequests) := family_wires consolidationFamily a.consolidations.toList
private abbrev bdWire (a : ExecutionRequests) := family_wires builderDepositFamily a.builderDeposits.toList
private abbrev beWire (a : ExecutionRequests) := family_wires builderExitFamily a.builderExits.toList

private def modelStarts (a : ExecutionRequests) : Starts :=
  ⟨20, 20 + (depWire a).length,
    20 + (depWire a).length + (wdWire a).length,
    20 + (depWire a).length + (wdWire a).length + (conWire a).length,
    20 + (depWire a).length + (wdWire a).length + (conWire a).length + (bdWire a).length⟩

private theorem modelStarts_known (a : ExecutionRequests) :
    (modelStarts a).asList = RequestModel.starts a := by
  simp only [modelStarts, Starts.asList, RequestModel.starts, family_wires_length,
    Array.length_toList]
  change [20, 20 + a.deposits.size * 192, 20 + a.deposits.size * 192 + a.withdrawals.size * 76,
    20 + a.deposits.size * 192 + a.withdrawals.size * 76 + a.consolidations.size * 116,
    20 + a.deposits.size * 192 + a.withdrawals.size * 76 + a.consolidations.size * 116 +
      a.builderDeposits.size * 184] = _
  rw [Nat.mul_comm a.deposits.size 192, Nat.mul_comm a.withdrawals.size 76,
    Nat.mul_comm a.consolidations.size 116, Nat.mul_comm a.builderDeposits.size 184]

private theorem family_data {α : Type} (f : FixedFamily α) (xs : List α) :
    (family_wires f xs).toByteArray.data.toList =
      ((xs.map f.wire).map (fun b => b.data.toList)).flatten := by
  rw [List.toList_data_toByteArray, family_wires]
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, List.flatten_cons, ← ih, List.flatMap_cons]

private theorem original_layout (a : ExecutionRequests)
    (support : Ssz.Serializable aggregate.type (aggregate.toValue a)) :
    (Ssz.encode _ _ support).data.toList =
      (modelStarts a).asList.flatMap (leDigits 4) ++
      depWire a ++ wdWire a ++ conWire a ++ bdWire a ++ beWire a := by
  have layout := RequestModel.whole_wire a (supported_starts a support)
    (depWire a).toByteArray (wdWire a).toByteArray (conWire a).toByteArray (bdWire a).toByteArray
    (beWire a).toByteArray
    (fun h => by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      rw [family_data depositFamily a.deposits.toList]
      simp only [depositFamily]
      exact RequestModel.deposits_wire a.deposits.toList h)
    (fun h => by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      rw [family_data withdrawalFamily a.withdrawals.toList]
      simp only [withdrawalFamily]
      exact RequestModel.withdrawals_wire a.withdrawals.toList h)
    (fun h => by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      rw [family_data consolidationFamily a.consolidations.toList]
      simp only [consolidationFamily]
      exact RequestModel.consolidations_wire a.consolidations.toList h)
    (fun h => by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      rw [family_data builderDepositFamily a.builderDeposits.toList]
      simp only [builderDepositFamily]
      exact RequestModel.builderDeposits_wire a.builderDeposits.toList h)
    (fun h => by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      rw [family_data builderExitFamily a.builderExits.toList]
      simp only [builderExitFamily]
      exact RequestModel.builderExits_wire a.builderExits.toList h)
  rw [SszSchema.encodeBytes_eq] at layout
  change (Ssz.encode aggregate.type (aggregate.toValue a) support).data.toList = _ at layout
  simp only [modelStarts, Starts.asList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simpa only [List.toList_data_toByteArray, List.data_toByteArray, List.append_assoc,
    ByteArray.size, List.size_toArray] using layout

private theorem head_words_length (ss : List Nat) : (ss.flatMap (leDigits 4)).length = 4 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s rest ih => simp [List.length_append, ih, Nat.mul_succ, Nat.add_comm]

private theorem mapped_word_at (starts : List Nat) (tail : List UInt8) (i : Nat)
    (present : i < starts.length) :
    (((starts.flatMap (leDigits 4) ++ tail).drop (4 * i)).take 4) = leDigits 4 starts[i] := by
  induction starts generalizing i with
  | nil => simp at present
  | cons start rest ih =>
      have word_length : (leDigits 4 start).length = 4 := by simp
      cases i with
      | zero =>
          simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
          rw [List.append_assoc]
          simpa only [word_length] using (List.take_append_length (l₁ := leDigits 4 start)
            (l₂ := rest.flatMap (leDigits 4) ++ tail))
      | succ i =>
          have offset : 4 * (i + 1) = 4 * i + 4 := by omega
          have skipWord : ((leDigits 4 start ++ rest.flatMap (leDigits 4) ++ tail).drop (4 * (i + 1))) =
              (rest.flatMap (leDigits 4) ++ tail).drop (4 * i) := by
            have firstDrop : ((leDigits 4 start ++ (rest.flatMap (leDigits 4) ++ tail)).drop 4) =
                rest.flatMap (leDigits 4) ++ tail := by
              simpa only [word_length] using (List.drop_append_length (l₁ := leDigits 4 start)
                (l₂ := rest.flatMap (leDigits 4) ++ tail))
            rw [List.append_assoc, offset, Nat.add_comm (4 * i), ← List.drop_drop, firstDrop]
          simp only [List.flatMap_cons, skipWord, List.getElem_cons_succ]
          exact ih i (by simp only [List.length_cons] at present; omega)

private theorem read_original_word (b : ByteArray) (ss : List Nat) (tail : List UInt8) (i : Nat)
    (listed : i < ss.length) (h : b.data.toList = ss.flatMap (leDigits 4) ++ tail)
    (fits : ∀ o ∈ ss, o < 2 ^ 32) : word4 b (4 * i) = ss[i] := by
  have size := congrArg List.length h
  simp only [List.length_append, head_words_length, Array.length_toList, ByteArray.size_data] at size
  have bound : 4 * i + 4 ≤ b.size := by omega
  have exactWord : b.extract (4 * i) (4 * i + 4) = (leDigits 4 ss[i]).toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left, h, mapped_word_at ss tail i listed, List.toList_data_toByteArray]
  rw [word4_is_uint b _ bound, exactWord]
  exact num_leDigits 4 ss[i] (fits _ (List.getElem_mem listed))

private abbrev headBytes (a : ExecutionRequests) := (modelStarts a).asList.flatMap (leDigits 4)

private theorem headBytes_size (a : ExecutionRequests) : (headBytes a).length = 20 := by
  rw [head_words_length]
  rfl

private theorem starts_from_model (a : ExecutionRequests)
    (support : Ssz.Serializable aggregate.type (aggregate.toValue a)) :
    readStarts (Ssz.encode _ _ support) = modelStarts a := by
  let b := Ssz.encode _ _ support
  let s := modelStarts a
  let tail := depWire a ++ wdWire a ++ conWire a ++ bdWire a ++ beWire a
  have layout : b.data.toList = s.asList.flatMap (leDigits 4) ++ tail := by
    simpa [tail, List.append_assoc] using original_layout a support
  have fits : ∀ o ∈ s.asList, o < 2 ^ 32 := by
    change ∀ o ∈ (modelStarts a).asList, o < 2 ^ 32
    rw [modelStarts_known]
    exact supported_starts a support
  have read (i : Nat) (listed : i < s.asList.length) : word4 b (4 * i) = s.asList[i] :=
    read_original_word b s.asList tail i listed layout fits
  change readStarts b = s
  change Starts.mk (word4 b 0) (word4 b 4) (word4 b 8) (word4 b 12) (word4 b 16) =
    Starts.mk s.deposits s.withdrawals s.consolidations s.builderDeposits s.builderExits
  congr 1
  · exact read 0 (by simp [Starts.asList])
  · exact read 1 (by simp [Starts.asList])
  · exact read 2 (by simp [Starts.asList])
  · exact read 3 (by simp [Starts.asList])
  · exact read 4 (by simp [Starts.asList])

private theorem encoded_extent (a : ExecutionRequests)
    (support : Ssz.Serializable aggregate.type (aggregate.toValue a)) :
    (Ssz.encode _ _ support).size =
      20 + (depWire a).length + (wdWire a).length + (conWire a).length +
        (bdWire a).length + (beWire a).length := by
  have len := congrArg List.length (original_layout a support)
  simpa only [List.length_append, headBytes_size, Array.length_toList, ByteArray.size_data] using len

private theorem layoutFits_model (a : ExecutionRequests)
    (support : Ssz.Serializable aggregate.type (aggregate.toValue a)) :
    layoutFits (Ssz.encode _ _ support) (modelStarts a) := by
  refine ⟨?_, ?_⟩
  · unfold ordered modelStarts
    rw [encoded_extent a support]
    dsimp only
    omega
  · unfold divisible modelStarts
    rw [encoded_extent a support]
    simp only [Nat.add_sub_cancel_left, family_wires_length, Array.length_toList]
    change (a.deposits.size * 192) % 192 = 0 ∧ (a.withdrawals.size * 76) % 76 = 0 ∧
      (a.consolidations.size * 116) % 116 = 0 ∧ (a.builderDeposits.size * 184) % 184 = 0 ∧
      (a.builderExits.size * 68) % 68 = 0
    simp

private theorem values_from_model (a : ExecutionRequests)
    (support : Ssz.Serializable aggregate.type (aggregate.toValue a)) :
    valuesAt (Ssz.encode _ _ support) (modelStarts a) = some (aggregate.toValue a) := by
  let b := Ssz.encode _ _ support
  let s := modelStarts a
  let head := headBytes a
  let d := depWire a
  let w := wdWire a
  let c := conWire a
  let bd := bdWire a
  let be := beWire a
  have lay : b.data.toList = head ++ d ++ w ++ c ++ bd ++ be := original_layout a support
  have headLen : head.length = 20 := headBytes_size a
  have hd := itemsAt_from_family depositFamily a.deposits.toList b
    head (w ++ c ++ bd ++ be) (by simpa [head, d, List.append_assoc] using lay)
  have hw := itemsAt_from_family withdrawalFamily a.withdrawals.toList b
    (head ++ d) (c ++ bd ++ be) (by simpa [head, d, w, List.append_assoc] using lay)
  have hc := itemsAt_from_family consolidationFamily a.consolidations.toList b
    (head ++ d ++ w) (bd ++ be) (by simpa [head, d, w, c, List.append_assoc] using lay)
  have hbd := itemsAt_from_family builderDepositFamily a.builderDeposits.toList b
    (head ++ d ++ w ++ c) be (by simpa [head, d, w, c, bd, List.append_assoc] using lay)
  have hbe := itemsAt_from_family builderExitFamily a.builderExits.toList b
    (head ++ d ++ w ++ c ++ bd) [] (by simpa [head, d, w, c, bd, be] using lay)
  simp only [List.length_append, headLen] at hd hw hc hbd hbe
  have finish : b.size = 20 + d.length + w.length + c.length + bd.length + be.length :=
    encoded_extent a support
  rw [← finish] at hbe
  change itemsAt b deposit s.deposits s.withdrawals =
    some (.list (a.deposits.toList.map DepositRequest.instSszSchema.toValue)) at hd
  change itemsAt b withdrawal s.withdrawals s.consolidations =
    some (.list (a.withdrawals.toList.map WithdrawalRequest.instSszSchema.toValue)) at hw
  change itemsAt b consolidation s.consolidations s.builderDeposits =
    some (.list (a.consolidations.toList.map ConsolidationRequest.instSszSchema.toValue)) at hc
  change itemsAt b builderDeposit s.builderDeposits s.builderExits =
    some (.list (a.builderDeposits.toList.map BuilderDepositRequest.instSszSchema.toValue)) at hbd
  change itemsAt b builderExit s.builderExits b.size =
    some (.list (a.builderExits.toList.map BuilderExitRequest.instSszSchema.toValue)) at hbe
  change valuesAt b s = _
  simp [valuesAt, hd, hw, hc, hbd, hbe]
  rfl

private theorem decode_encode_actual (a : ExecutionRequests)
    (support : Ssz.Serializable aggregate.type (aggregate.toValue a)) :
    decode (Ssz.encode _ _ support) = some a := by
  unfold decode
  rw [starts_from_model a support]
  simp only [layoutFits_model a support, ↓reduceIte, values_from_model a support]
  exact (ExecutionRequests.ssz_ofValue_toValue a trivial).1

end STFSpec.Stateless.Decoder.ExecutionRequests

namespace STFSpec.Stateless.Decoder

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private def decodeInput (input : ByteArray) : Except SszError StatelessInput := do
  let body := Bytes.ofByteArray input
  if body.size < schemaIdSize then throw .length
  if (body.extract 0 schemaIdSize).toByteArray != schemaIdBytes then throw .shape
  decodeBody (body.extract schemaIdSize body.size)

end STFSpec.Stateless.Decoder

namespace STFSpec.Stateless.Decoder

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.InputModel

private def PayloadCanonical : Prop :=
  ∀ (body : Bytes) (payload : ExecutionPayload),
    STFSpec.Stateless.Decoder.VariableList.readPayload body = some payload →
      ∃ support : Ssz.Serializable ExecutionPayload.instSszSchema.type
          (ExecutionPayload.instSszSchema.toValue payload),
        Ssz.encode _ _ support = body.toByteArray

private def AggregateCanonical : Prop :=
  ∀ (body : ByteArray) (requests : ExecutionRequests),
    STFSpec.Stateless.Decoder.ExecutionRequests.decode body = some requests →
      ∃ support : Ssz.Serializable ExecutionRequests.instSszSchema.type
          (ExecutionRequests.instSszSchema.toValue requests),
        Ssz.encode _ _ support = body

private theorem decoded_request_supported (body : Bytes) (request : NewPayloadRequest)
    (accepted : decodeRequest body = .ok request)
    (payloadCanonical : PayloadCanonical) (aggregateCanonical : AggregateCanonical) :
    ∃ support : Ssz.Serializable NewPayloadRequest.instSszSchema.type
        (NewPayloadRequest.instSszSchema.toValue request),
      Ssz.encode _ _ support = body.toByteArray := by
  cases hFrame : STFSpec.Stateless.Decoder.RequestFrame.readFrame body with
  | error error =>
    simp [decodeRequest, hFrame, bind, Except.bind] at accepted
  | ok frame =>
    cases hPayload : STFSpec.Stateless.Decoder.VariableList.readPayload frame.payload with
    | none =>
      simp [decodeRequest, hFrame, hPayload, bind, Except.bind] at accepted
    | some payload =>
      cases hRequests : STFSpec.Stateless.Decoder.ExecutionRequests.decode frame.requests.toByteArray with
      | none =>
        simp [decodeRequest, hFrame, hPayload, hRequests, bind, Except.bind] at accepted
      | some requests =>
        simp [decodeRequest, hFrame, hPayload, hRequests, bind, Except.bind, pure, Except.pure] at accepted
        subst request
        obtain ⟨hp, exactPayload⟩ := payloadCanonical frame.payload payload hPayload
        obtain ⟨hr, exactRequests⟩ := aggregateCanonical frame.requests.toByteArray requests hRequests
        exact STFSpec.Stateless.Decoder.RequestFrame.framed_request_canonical
          body frame hFrame payload requests hp exactPayload hr exactRequests

private theorem decoded_body_canonical (body : Bytes) (a : StatelessInput)
    (accepted : decodeBody body = .ok a)
    (payloadCanonical : PayloadCanonical) (aggregateCanonical : AggregateCanonical) :
    ∃ support : Ssz.Serializable StatelessInput.instSszSchema.type
        (StatelessInput.instSszSchema.toValue a),
      Ssz.CountRecoverable StatelessInput.instSszSchema.type (StatelessInput.instSszSchema.toValue a) ∧
        Ssz.encode _ _ support = body.toByteArray

 := by
  cases hFrame : STFSpec.Stateless.Decoder.InputFrame.readFrame body with
  | error error =>
    simp [decodeBody, hFrame, bind, Except.bind] at accepted
  | ok frame =>
    rcases frame with ⟨requestSlice, witnessSlice, chainId⟩
    cases hRequest : decodeRequest requestSlice with
    | error error =>
      simp [decodeBody, hFrame, hRequest, bind, Except.bind] at accepted
    | ok request =>
      cases hWitness : STFSpec.Stateless.Decoder.VariableList.decodeWitnessBody witnessSlice with
      | error error =>
        simp [decodeBody, hFrame, hRequest, hWitness, bind, Except.bind] at accepted
      | ok witness =>
        simp [decodeBody, hFrame, hRequest, hWitness, bind, Except.bind, pure, Except.pure] at accepted
        subst a
        obtain ⟨hr, requestBytes⟩ :=
          decoded_request_supported requestSlice request hRequest payloadCanonical aggregateCanonical
        obtain ⟨hw, _, witnessBytes⟩ := decodedWitness_canonical witnessSlice witness hWitness
        exact from_canonical_child_frames body requestSlice witnessSlice ⟨request, witness, chainId⟩
          hFrame hr requestBytes hw witnessBytes

end STFSpec.Stateless.Decoder

namespace STFSpec.Stateless.Decoder

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private theorem prefix_success (input : ByteArray) (a : StatelessInput)
    (accepted : decodeInput input = .ok a) :
    let wire := Bytes.ofByteArray input
    schemaIdSize ≤ wire.size ∧
      (wire.extract 0 schemaIdSize).toByteArray = schemaIdBytes ∧
      decodeBody (wire.extract schemaIdSize wire.size) = .ok a := by
  dsimp only
  unfold decodeInput at accepted
  dsimp only at accepted
  split at accepted
  · next short =>
    change (Except.error SszError.length : Except SszError StatelessInput) = .ok a at accepted
    contradiction
  · next notShort =>
    split at accepted
    · next mismatch =>
      change (Except.error SszError.shape : Except SszError StatelessInput) = .ok a at accepted
      contradiction
    · next matched =>
      let wireHead := ((Bytes.ofByteArray input).extract 0 schemaIdSize).toByteArray
      change ¬ (!(wireHead == schemaIdBytes)) = true at matched
      have beq : (wireHead == schemaIdBytes) = true := by
        cases found : (wireHead == schemaIdBytes) <;> simp [found] at matched ⊢
      change (wireHead.data == schemaIdBytes.data) = true at beq
      exact ⟨by omega, ByteArray.ext (beq_iff_eq.mp beq), accepted⟩

private theorem split_input (wire : Bytes) (atByte : Nat) :
    wire.toByteArray =
      (wire.extract 0 atByte).toByteArray ++ (wire.extract atByte wire.size).toByteArray := by
  apply ByteArray.ext
  apply Array.ext'
  rw [ByteArray.data_append, Array.toList_append]
  change wire.toList = (wire.extract 0 atByte).toList ++ (wire.extract atByte wire.size).toList
  simp only [Bytes.toList_extract, List.drop_zero, Nat.sub_zero]
  have rest : ((wire.toList.drop atByte).take (wire.size - atByte)) = wire.toList.drop atByte :=
    List.take_of_length_le (by simp only [List.length_drop, Bytes.length_toList, Nat.le_refl])
  rw [rest, List.take_append_drop]

private theorem decoded_input_canonical_with_prefix (input : ByteArray) (a : StatelessInput)
    (accepted : decodeInput input = .ok a)
    (payloadCanonical : PayloadCanonical) (aggregateCanonical : AggregateCanonical) :
    ∃ support : Ssz.Serializable StatelessInput.instSszSchema.type
        (StatelessInput.instSszSchema.toValue a),
      Ssz.CountRecoverable StatelessInput.instSszSchema.type (StatelessInput.instSszSchema.toValue a) ∧
        input = schemaIdBytes ++ Ssz.encode _ _ support

 := by
  let wire := Bytes.ofByteArray input
  obtain ⟨_, wireHead, bodyAccepted⟩ := prefix_success input a accepted
  obtain ⟨support, count, exactBody⟩ :=
    decoded_body_canonical (wire.extract schemaIdSize wire.size) a bodyAccepted payloadCanonical aggregateCanonical
  refine ⟨support, count, ?_⟩
  have observed := split_input wire schemaIdSize
  change input = _ at observed
  rw [exactBody]
  simpa only [wire, wireHead] using observed

end STFSpec.Stateless.Decoder

namespace STFSpec.Stateless.Decoder

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private theorem actual_payload_canonical : PayloadCanonical := by
  intro body payload accepted
  obtain ⟨support, _, bytes⟩ :=
    STFSpec.Stateless.Decoder.VariableList.decodedPayload_canonical body payload accepted
  exact ⟨support, bytes⟩

private theorem actual_aggregate_canonical : AggregateCanonical :=
  STFSpec.Stateless.Decoder.ExecutionRequests.accepted_canonical

private theorem accepted_input_canonical (input : ByteArray) (a : StatelessInput)
    (accepted : decodeInput input = .ok a) :
    ∃ support : Ssz.Serializable StatelessInput.instSszSchema.type
        (StatelessInput.instSszSchema.toValue a),
      Ssz.CountRecoverable StatelessInput.instSszSchema.type (StatelessInput.instSszSchema.toValue a) ∧
        input = schemaIdBytes ++ Ssz.encode _ _ support

 :=
  decoded_input_canonical_with_prefix input a accepted actual_payload_canonical actual_aggregate_canonical

end STFSpec.Stateless.Decoder

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Codec

end STFSpec.Stateless

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace STFSpec.Stateless.Decoder.SchemaTag

open STFSpec.Base STFSpec.Stateless

private def readSchemaTag (bytes : Bytes) : UInt16 :=
  UInt16.ofNat (Uint.ofBeBytes bytes)

private theorem readSchemaTag_toNat (bytes : Bytes) (width : bytes.size = 2) :
    (readSchemaTag bytes).toNat = Uint.ofBeBytes bytes := by
  have fit : Uint.ofBeBytes bytes < 2 ^ 16 := by
    simpa only [width] using Uint.ofBeBytes_lt bytes
  change Uint.ofBeBytes bytes % (2 ^ 16) = Uint.ofBeBytes bytes
  exact Nat.mod_eq_of_lt fit

private theorem fixed_roundtrip_be (width : Nat) (bytes : Bytes) (sized : bytes.size = width) :
    (FixedBytes.ofNat (Uint.ofBeBytes bytes) : FixedBytes width).toBytes = bytes := by
  obtain ⟨fixed, observed⟩ :
      ∃ fixed : FixedBytes width, FixedBytes.ofBytes? bytes = some fixed := by
    cases checked : FixedBytes.ofBytes? (n := width) bytes with
    | none => exact False.elim ((FixedBytes.ofBytes?_eq_none_iff.mp checked) sized)
    | some fixed => exact ⟨fixed, rfl⟩
  have decoded := (FixedBytes.ofBytes?_eq_some_iff.mp observed).2
  have n : Uint.ofBeBytes bytes = fixed.toNat := by
    rw [← decoded, Uint.ofBeBytes_eq_fold, FixedBytes.toNat_eq_fold]
  rw [n, FixedBytes.ofNat_toNat, decoded]

private theorem exact_readback (left right : Bytes) (hLeft : left.size = 2) (hRight : right.size = 2) :
    readSchemaTag left = readSchemaTag right ↔ left = right := by
  constructor
  · intro equality
    have observed := congrArg UInt16.toNat equality
    rw [readSchemaTag_toNat left hLeft, readSchemaTag_toNat right hRight] at observed
    exact (fixed_roundtrip_be 2 left hLeft).symm.trans
      ((congrArg (fun n => (FixedBytes.ofNat n : FixedBytes 2).toBytes) observed).trans
        (fixed_roundtrip_be 2 right hRight))
  · intro equality
    exact congrArg readSchemaTag equality

private theorem selected_tag_readback : readSchemaTag (Bytes.ofByteArray schemaIdBytes) = schemaId := by
  decide

private theorem selected_tag_iff (bytes : Bytes) (width : bytes.size = schemaIdSize) :
    readSchemaTag bytes = schemaId ↔ bytes.toByteArray = schemaIdBytes := by
  rw [← selected_tag_readback, exact_readback bytes (Bytes.ofByteArray schemaIdBytes) width rfl]
  constructor
  · intro equality
    exact (congrArg Bytes.toByteArray equality).trans (Bytes.toByteArray_ofByteArray _)
  · intro equality
    rw [← equality, Bytes.ofByteArray_toByteArray]

end STFSpec.Stateless.Decoder.SchemaTag

namespace STFSpec.Stateless.Decoder.Canonicality

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder STFSpec.Stateless.Decoder.SchemaTag

private def prototypeError : DecodeError → SszError
  | .missingSchemaId => .length
  | .unsupportedSchema _ => .shape
  | .ssz e => e

private theorem packed_prefix_match (bytes : Bytes) (complete : bytes.size = schemaIdSize) :
    (readSchemaId bytes == schemaId) = (bytes.toByteArray == schemaIdBytes) := by
  have equivalent : (readSchemaId bytes == schemaId) = true ↔
      (bytes.toByteArray == schemaIdBytes) = true := by
    rw [beq_iff_eq]
    change readSchemaTag bytes = schemaId ↔
      (bytes.toByteArray.data == schemaIdBytes.data) = true
    rw [beq_iff_eq, ← ByteArray.ext_iff]
    exact selected_tag_iff bytes complete
  cases left : (readSchemaId bytes == schemaId) <;>
    cases right : (bytes.toByteArray == schemaIdBytes) <;>
    simp_all

private theorem production_agrees (wire : ByteArray) :
    (deserializeStatelessInput wire).mapError prototypeError = decodeInput wire := by
  let body := Bytes.ofByteArray wire
  let seen := body.extract 0 schemaIdSize
  by_cases short : body.size < schemaIdSize
  · have length : (Bytes.ofByteArray wire).size < schemaIdSize := short
    simp only [deserializeStatelessInput, decodeInput, length, ite_true]
    rfl
  · have length : ¬ (Bytes.ofByteArray wire).size < schemaIdSize := short
    have complete : seen.size = schemaIdSize := by
      change (body.extract 0 schemaIdSize).size = schemaIdSize
      rw [Bytes.size_extract, Nat.min_eq_left (by omega), Nat.sub_zero]
    have same := packed_prefix_match seen complete
    cases chosen : (seen.toByteArray == schemaIdBytes) with
    | false =>
      have no : (readSchemaId seen == schemaId) = false := same.trans chosen
      have rejectNumeric : (readSchemaId ((Bytes.ofByteArray wire).extract 0 schemaIdSize) != schemaId) = true :=
        congrArg Bool.not no
      have rejectBytes : (((Bytes.ofByteArray wire).extract 0 schemaIdSize).toByteArray != schemaIdBytes) = true :=
        congrArg Bool.not chosen
      simp only [deserializeStatelessInput, decodeInput, length, ite_false, rejectNumeric, rejectBytes, ite_true]
      rfl
    | true =>
      have yes : (readSchemaId seen == schemaId) = true := same.trans chosen
      have acceptNumeric : (readSchemaId ((Bytes.ofByteArray wire).extract 0 schemaIdSize) != schemaId) = false :=
        congrArg Bool.not yes
      have acceptBytes : (((Bytes.ofByteArray wire).extract 0 schemaIdSize).toByteArray != schemaIdBytes) = false :=
        congrArg Bool.not chosen
      simp only [deserializeStatelessInput, decodeInput, length, ite_false, acceptNumeric, acceptBytes,
        Bool.false_eq_true]
      cases Decoder.decodeBody (body.extract schemaIdSize body.size) <;> rfl

private theorem production_ok_iff (wire : ByteArray) (a : StatelessInput) :
    deserializeStatelessInput wire = .ok a ↔ decodeInput wire = .ok a := by
  rw [← production_agrees wire]
  cases deserializeStatelessInput wire <;> simp [Except.mapError]

private theorem production_accepted_canonical (wire : ByteArray) (a : StatelessInput)
    (accepted : deserializeStatelessInput wire = .ok a) :
    ∃ support : Ssz.Serializable StatelessInput.instSszSchema.type
        (StatelessInput.instSszSchema.toValue a),
      Ssz.CountRecoverable StatelessInput.instSszSchema.type (StatelessInput.instSszSchema.toValue a) ∧
        wire = schemaIdBytes ++ Ssz.encode _ _ support

 := by
  apply accepted_input_canonical
  rw [← production_agrees wire, accepted]
  rfl

end STFSpec.Stateless.Decoder.Canonicality

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec

private theorem word_size (n : Nat) : (word n).length = 4 := by
  simp only [word, List.length_map, List.length_range]

private theorem word_eq_fixed (n : Nat) :
    word n = (FixedBytes.ofLeNat n : FixedBytes 4).toBytes.toList := by
  rw [FixedBytes.toBytes_ofLeNat, Bytes.toList_generate]
  apply List.map_congr_left
  intro i _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  apply UInt8.toNat_inj.mp
  exact Nat.mod_mod _ _

private theorem read_word (n : Nat) (fit : n < 2 ^ 32) :
    Uint.ofLeBytes (Bytes.ofList (word n)) = n := by
  rw [word_eq_fixed, Bytes.ofList_toList, Uint.ofLeBytes_eq_reverse,
    FixedBytes.toBytes_ofLeNat_eq_reverse, Bytes.toList_ofList, List.reverse_reverse,
    Bytes.ofList_toList, Uint.ofBeBytes_eq_fold, ← FixedBytes.toNat_eq_fold,
    FixedBytes.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem mapped_word_at (starts : List Nat) (tail : List UInt8)
    (i : Nat) (inHead : i < starts.length) :
    (((starts.flatMap word ++ tail).drop (4 * i)).take 4) = word starts[i] := by
  induction starts generalizing i with
  | nil => simp at inHead
  | cons start rest ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [List.append_assoc, ← word_size start, List.take_append_length]
    | succ i =>
      have offset : 4 * (i + 1) = 4 * i + 4 := by omega
      have dropFirst :
          ((word start ++ rest.flatMap word ++ tail).drop (4 * (i + 1))) =
            (rest.flatMap word ++ tail).drop (4 * i) := by
        rw [List.append_assoc, offset, Nat.add_comm (4 * i), ← List.drop_drop,
          ← word_size start, List.drop_append_length, word_size]
      simp only [List.flatMap_cons, dropFirst, List.getElem_cons_succ]
      exact ih i (by simp only [List.length_cons] at inHead; omega)

private theorem read_offset_at (body : Bytes) (starts : List Nat) (tail : List UInt8)
    (layout : body.toList = starts.flatMap word ++ tail)
    (fit : ∀ start ∈ starts, start < 2 ^ 32) (i : Nat) (inHead : i < starts.length) :
    offsetAt body i = starts[i] := by
  have observed : (body.extract (4 * i) (4 * i + 4)).toList = word starts[i] := by
    rw [Bytes.toList_extract, layout]
    have width : 4 * i + 4 - 4 * i = 4 := by omega
    rw [width, mapped_word_at starts tail i inHead]
  have exactWord : body.extract (4 * i) (4 * i + 4) = Bytes.ofList (word starts[i]) := by
    exact Bytes.ext (observed.trans (Bytes.toList_ofList _).symm)
  rw [offsetAt, exactWord, read_word _ (fit _ (List.getElem_mem inHead))]

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec

private theorem rebuiltStarts_length (cursor : Nat) (sizes : List Nat) :
    (rebuiltStarts cursor sizes).length = sizes.length := by
  induction sizes generalizing cursor with
  | nil => rfl
  | cons size rest ih => simp only [rebuiltStarts, List.length_cons, ih]

private theorem table_tail_eq (body : Bytes) (head : Nat) (rest : List Nat)
    (extent : head = 4 * (rest.length + 1))
    (reads : ∀ i (inHead : i < (head :: rest).length), offsetAt body i = (head :: rest)[i]) :
    laterOffsets body head = rest := by
  have count : head / 4 - 1 = rest.length := by omega
  unfold laterOffsets
  rw [count]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro i inLeft inRight
    have inHead : i + 1 < (head :: rest).length := by simp only [List.length_cons]; omega
    simpa only [List.getElem_map, List.getElem_range, List.getElem_cons_succ] using reads (i + 1) inHead

private theorem extract_first_after_prefix (body : Bytes) (headBytes : List UInt8)
    (first : Bytes) (tail : List UInt8)
    (layout : body.toList = headBytes ++ first.toList ++ tail) :
    body.extract headBytes.length (headBytes.length + first.size) = first := by
  apply Bytes.ext
  rw [Bytes.toList_extract, layout, List.append_assoc, List.drop_append_length,
    Nat.add_sub_cancel_left, ← Bytes.length_toList first, List.take_append_length]

private theorem slices_from_model (body : Bytes) (cursor : Nat)
    (first : Bytes) (rest : List Bytes) (headBytes : List UInt8)
    (headExtent : headBytes.length = cursor)
    (layout : body.toList = headBytes ++ (first :: rest).flatMap Bytes.toList) :
    let later := rebuiltStarts (cursor + first.size) (rest.map Bytes.size)
    Fits body.size cursor later ∧ slices body cursor later = first :: rest := by
  induction rest generalizing first headBytes cursor with
  | nil =>
    have wholeSize : body.size = cursor + first.size := by
      have total := congrArg List.length layout
      simpa only [Bytes.length_toList, List.length_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, headExtent] using total
    have firstSlice := extract_first_after_prefix body headBytes first [] (by
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using layout)
    change cursor ≤ body.size ∧ [body.extract cursor body.size] = [first]
    refine ⟨by omega, ?_⟩
    rw [headExtent] at firstSlice
    rw [wholeSize, firstSlice]
  | cons next rest ih =>
    have nextPrefix : (headBytes ++ first.toList).length = cursor + first.size := by
      rw [List.length_append, headExtent, Bytes.length_toList]
    have nextLayout : body.toList = (headBytes ++ first.toList) ++ (next :: rest).flatMap Bytes.toList := by
      simpa only [List.flatMap_cons, List.append_assoc] using layout
    have suffix := ih (cursor + first.size) next (headBytes ++ first.toList) nextPrefix nextLayout
    have firstSlice := extract_first_after_prefix body headBytes first ((next :: rest).flatMap Bytes.toList)
      nextLayout
    let later := rebuiltStarts (cursor + first.size + next.size) (rest.map Bytes.size)
    change (cursor ≤ cursor + first.size ∧ Fits body.size (cursor + first.size) later) ∧
      body.extract cursor (cursor + first.size) ::
        slices body (cursor + first.size) later = first :: next :: rest
    refine ⟨⟨by omega, suffix.1⟩, ?_⟩
    rw [headExtent] at firstSlice
    rw [firstSlice, suffix.2]

private theorem readFrame_from_layout (body : Bytes) (parts : List Bytes)
    (layout : body.toList =
      (rebuiltStarts (4 * parts.length) (parts.map Bytes.size)).flatMap word ++
        parts.flatMap Bytes.toList)
    (fitted : ∀ start ∈ rebuiltStarts (4 * parts.length) (parts.map Bytes.size), start < 2 ^ 32) :
    readFrame body = .ok parts := by
  cases parts with
  | nil =>
    have bodyEmpty : body.size = 0 := by
      simpa only [Bytes.length_toList, List.map_nil, rebuiltStarts, List.flatMap_nil,
        List.append_nil, List.length_nil] using congrArg List.length layout
    simp [readFrame, bodyEmpty]
  | cons first rest =>
    let head := 4 * (first :: rest).length
    let later := rebuiltStarts (head + first.size) (rest.map Bytes.size)
    have readAt := read_offset_at body (head :: later) ((first :: rest).flatMap Bytes.toList)
      layout fitted
    have readHead : offsetAt body 0 = head := readAt 0 (by simp)
    have headExtent : head = 4 * (later.length + 1) := by
      simp only [head, later, rebuiltStarts_length, List.length_map, List.length_cons]
    have readLater : laterOffsets body head = later := table_tail_eq body head later headExtent readAt
    have headFits : head ≤ body.size := by
      have wholeLength := congrArg List.length layout
      simp only [Bytes.length_toList, List.length_append, starts_wire_size] at wholeLength
      unfold head
      omega
    have headSize : ((head :: later).flatMap word).length = head := by
      exact starts_wire_size (first :: rest) head
    have rebuilt := slices_from_model body head first rest ((head :: later).flatMap word) headSize layout
    apply (readFrame_eq_ok_iff body _).mpr
    rw [readHead, readLater]
    exact Or.inr ⟨by unfold head; simp only [List.length_cons]; omega,
      by unfold head; omega, headFits, rebuilt.1, rebuilt.2.symm⟩

private theorem from_full_byte_starts (parts : List Bytes) (bound : Nat)
    (fits : ∀ o ∈ (((rawBytePairs (.byteList bound) parts).zip (parts.map Bytes.size)).foldl
      advanceVariable (rawByteHead (.byteList bound) parts, [])).2, o < 2 ^ 32) :
    ∀ o ∈ rebuiltStarts (4 * parts.length) (parts.map Bytes.size), o < 2 ^ 32 := by
  have isVariable : (SszType.byteList bound).fixedSize? = none := by rw [SszType.fixedSize?_eq]
  rw [rawByteHead_eq _ isVariable, rawByteFold_eq _ isVariable, fold_rebuiltStarts,
    List.nil_append] at fits
  exact fits

private theorem ordinaryByteList_read_encode (parts : List Bytes) (limit bound : Nat)
    (h : Ssz.Serializable (.list (.byteList bound) limit) (rawByteValues parts)) :
    readFrame (Bytes.ofByteArray (Ssz.encode _ _ h)) = .ok parts := by
  apply readFrame_from_layout
  · exact ordinaryByteList_encode parts limit bound h
  · have support := (Ssz.serializable_iff _ _).mp h
    simp only [rawByteValues, List.map_map, Function.comp_def, Bytes.size_toByteArray] at support
    apply from_full_byte_starts parts bound
    intro start emitted
    apply support.2.2 start
    simp only [rawByteHead, rawBytePairs, List.map_map, Function.comp_def, advanceVariable_eq] at emitted
    with_unfolding_all exact emitted

private theorem progressiveByteList_read_encode (parts : List Bytes) (bound : Nat)
    (h : Ssz.Serializable (.progressiveList (.byteList bound)) (rawByteValues parts)) :
    readFrame (Bytes.ofByteArray (Ssz.encode _ _ h)) = .ok parts := by
  apply readFrame_from_layout
  · exact progressiveByteList_encode parts bound h
  · have support := (Ssz.serializable_iff _ _).mp h
    simp only [rawByteValues, List.map_map, Function.comp_def, Bytes.size_toByteArray] at support
    apply from_full_byte_starts parts bound
    intro start emitted
    apply support.2 start
    simp only [rawByteHead, rawBytePairs, List.map_map, Function.comp_def, advanceVariable_eq] at emitted
    with_unfolding_all exact emitted

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private theorem readWitnessLists_from_emitted (body state code headers : Bytes) (fields : WitnessLists)
    (layout : body.toList =
      ([12, 12 + state.size, 12 + state.size + code.size] : List Nat).flatMap word ++
        (state.toList ++ code.toList ++ headers.toList))
    (fit : ∀ o ∈ [12, 12 + state.size, 12 + state.size + code.size], o < 2 ^ 32)
    (stateFrame : readFrame state = .ok fields.state)
    (codeFrame : readFrame code = .ok fields.codes)
    (headerFrame : readFrame headers = .ok fields.headers) :
    readWitnessLists body = .ok fields := by
  let starts := [12, 12 + state.size, 12 + state.size + code.size]
  let headBytes := starts.flatMap word
  let tail := state.toList ++ code.toList ++ headers.toList
  have observed := read_offset_at body starts tail layout fit
  have first : offsetAt body 0 = 12 := observed 0 (by simp [starts])
  have second : offsetAt body 1 = 12 + state.size := observed 1 (by simp [starts])
  have third : offsetAt body 2 = 12 + state.size + code.size := observed 2 (by simp [starts])
  have headSize : headBytes.length = 12 := by
    simp [headBytes, starts, List.flatMap_cons, List.length_append, word_size]
  have codeHeadSize : (headBytes ++ state.toList).length = 12 + state.size := by
    rw [List.length_append, headSize, Bytes.length_toList]
  have headerHeadSize :
      (headBytes ++ state.toList ++ code.toList).length = 12 + state.size + code.size := by
    rw [List.length_append, codeHeadSize, Bytes.length_toList]
  have wholeSize : body.size = 12 + state.size + code.size + headers.size := by
    have length := congrArg List.length layout
    change body.toList.length = (headBytes ++ tail).length at length
    simp only [tail, List.length_append, Bytes.length_toList, headSize, Nat.add_assoc] at length ⊢
    exact length
  have stateSlice := extract_first_after_prefix body headBytes state
    (code.toList ++ headers.toList) (by simpa only [List.append_assoc] using layout)
  have codeSlice := extract_first_after_prefix body (headBytes ++ state.toList) code
    headers.toList (by simpa only [List.append_assoc] using layout)
  have headerSlice := extract_first_after_prefix body (headBytes ++ state.toList ++ code.toList)
    headers [] (by simpa only [List.append_nil, List.append_assoc] using layout)
  rw [headSize] at stateSlice
  rw [codeHeadSize] at codeSlice
  rw [headerHeadSize, ← wholeSize] at headerSlice
  apply (readWitnessLists_layout body fields).mpr
  rw [first, second, third, stateSlice, codeSlice, headerSlice]
  exact ⟨by omega, rfl, by omega, by omega, by omega, stateFrame, codeFrame, headerFrame⟩

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.InputModel

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.VariableList

private abbrev witnessStateType := SszType.progressiveList (.byteList maxBytesPerWitnessNode)
private abbrev witnessCodeType := SszType.progressiveList (.byteList maxBytesPerCode)
private abbrev witnessHeaderType := SszType.list (.byteList maxBytesPerHeader) maxWitnessHeaders

private def witnessListsOf (witness : ExecutionWitness) : WitnessLists :=
  ⟨witness.state.toList.map Bytes.ofByteArray, witness.codes.toList.map Bytes.ofByteArray,
    witness.headers.toList.map Bytes.ofByteArray⟩

private theorem witnessListsOf_roundtrip (witness : ExecutionWitness) :
    witnessOfLists (witnessListsOf witness) = witness := by
  cases witness
  simp [witnessOfLists, witnessListsOf, List.map_map, Function.comp_def, Bytes.toByteArray_ofByteArray]

private theorem progressive_member_bounds (parts : List Bytes) (bound : Nat)
    (support : Ssz.Serializable (.progressiveList (.byteList bound)) (rawByteValues parts)) :
    ∀ part ∈ parts, part.size ≤ bound := by
  have proof := (Ssz.serializable_iff _ _).mp support
  intro part member
  have child : Ssz.Serializable (.byteList bound) (.bytes part.toByteArray) :=
    proof.1 _ (List.mem_map_of_mem member)
  exact (Ssz.serializable_iff _ _).mp child

private theorem ordinary_member_bounds (parts : List Bytes) (count bound : Nat)
    (support : Ssz.Serializable (.list (.byteList bound) count) (rawByteValues parts)) :
    parts.length ≤ count ∧ ∀ part ∈ parts, part.size ≤ bound := by
  have proof := (Ssz.serializable_iff _ _).mp support
  change (parts.map (fun p => SszValue.bytes p.toByteArray)).length ≤ count ∧ _ at proof
  refine ⟨by simpa only [List.length_map] using proof.1, ?_⟩
  intro part member
  have child : Ssz.Serializable (.byteList bound) (.bytes part.toByteArray) :=
    proof.2.1 _ (List.mem_map_of_mem member)
  exact (Ssz.serializable_iff _ _).mp child

private theorem witness_layout_readback (fields : WitnessLists)
    (support : Ssz.Serializable (.container [witnessStateType, witnessCodeType, witnessHeaderType])
      (.container [rawByteValues fields.state, rawByteValues fields.codes, rawByteValues fields.headers])) :
    let body := Bytes.ofByteArray (Ssz.encode _ _ support)
    readWitnessLists body = .ok fields ∧
      ExecutionWitness.instSszSchema.valid (witnessOfLists fields) := by
  have proof := (Ssz.serializable_iff _ _).mp support
  have children := proof.2.1
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp] at children
  obtain ⟨stateSupport, codeSupport, headerSupport, _⟩ := children
  let state := Bytes.ofByteArray (Ssz.encode witnessStateType (rawByteValues fields.state) stateSupport)
  let code := Bytes.ofByteArray (Ssz.encode witnessCodeType (rawByteValues fields.codes) codeSupport)
  let headers := Bytes.ofByteArray (Ssz.encode witnessHeaderType (rawByteValues fields.headers) headerSupport)
  have stateSize : logicalSize witnessStateType (rawByteValues fields.state) = state.size :=
    (encode_size_model _ _ stateSupport).symm
  have codeSize : logicalSize witnessCodeType (rawByteValues fields.codes) = code.size :=
    (encode_size_model _ _ codeSupport).symm
  have emitted := proof.2.2
  change ∀ o ∈ [12, 12 + logicalSize witnessStateType (rawByteValues fields.state),
    12 + logicalSize witnessStateType (rawByteValues fields.state) +
      logicalSize witnessCodeType (rawByteValues fields.codes)], o < 2 ^ 32 at emitted
  rw [stateSize, codeSize] at emitted
  have wire := Ssz.encode_eq _ _ support [state.toByteArray, code.toByteArray, headers.toByteArray] (by
    refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp]
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, by simp⟩)
  change (Ssz.encode _ _ support).data.toList =
    ((word 12 ++ word (12 + state.size)) ++ word (12 + state.size + code.size)) ++
      ((state.toList ++ code.toList) ++ headers.toList) at wire
  refine ⟨?_, ?_⟩
  · refine readWitnessLists_from_emitted _ state code headers fields ?_ emitted ?_ ?_ ?_
    · simpa only [Bytes.toList_ofByteArray, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc] using wire
    · exact progressiveByteList_read_encode fields.state _ stateSupport
    · exact progressiveByteList_read_encode fields.codes _ codeSupport
    · exact ordinaryByteList_read_encode fields.headers _ _ headerSupport
  · apply (limitsHold_iff fields).mp
    simp only [limitsHold, Bool.and_eq_true, decide_eq_true_eq, bounded, List.all_eq_true]
    obtain ⟨count, headerLimit⟩ := ordinary_member_bounds fields.headers _ _ headerSupport
    exact ⟨⟨⟨progressive_member_bounds fields.state _ stateSupport,
      progressive_member_bounds fields.codes _ codeSupport⟩, count⟩, headerLimit⟩

private theorem decodeWitness_encode (witness : ExecutionWitness)
    (support : Ssz.Serializable ExecutionWitness.instSszSchema.type
      (ExecutionWitness.instSszSchema.toValue witness)) :
    decodeWitnessBody (Bytes.ofByteArray (Ssz.encode _ _ support)) = .ok witness := by
  let fields := witnessListsOf witness
  have same := witnessListsOf_roundtrip witness
  change witnessOfLists fields = witness at same
  have model := witness_value fields
  rw [same] at model
  have structural : Ssz.Serializable ExecutionWitness.instSszSchema.type
      (.container [rawByteValues fields.state, rawByteValues fields.codes, rawByteValues fields.headers]) :=
    model ▸ support
  have bytes := encode_congr_value _ _ _ support structural model
  have readable := witness_layout_readback fields structural
  rw [bytes]
  exact (decodeWitness_exact _ _).mpr ⟨fields, readable.1, readable.2, same.symm⟩

end STFSpec.Stateless.Decoder.InputModel

namespace STFSpec.Stateless.Decoder

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.InputModel
open STFSpec.Stateless.Decoder.VariableList STFSpec.Stateless.Decoder.InputFrame

private def digits (width n : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofNat ((n / 256 ^ i) % 256))

private theorem digits_length (width n : Nat) : (digits width n).length = width := by
  simp only [digits, List.length_map, List.length_range]

private theorem read_digits (width n : Nat) (fit : n < 2 ^ (8 * width)) :
    Uint.ofLeBytes (Bytes.ofList (digits width n)) = n := by
  have observed : digits width n = (FixedBytes.ofLeNat n : FixedBytes width).toBytes.toList := by
    rw [FixedBytes.toBytes_ofLeNat, Bytes.toList_generate]
    apply List.map_congr_left
    intro i _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    apply UInt8.toNat_inj.mp
    exact Nat.mod_mod _ _
  rw [observed, Bytes.ofList_toList, Uint.ofLeBytes_eq_reverse,
    FixedBytes.toBytes_ofLeNat_eq_reverse, Bytes.toList_ofList, List.reverse_reverse,
    Bytes.ofList_toList, Uint.ofBeBytes_eq_fold, ← FixedBytes.toNat_eq_fold,
    FixedBytes.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem input_frame_from_emitted (body request witness : Bytes) (chain : U64)
    (layout : body.toList =
      (([16, 16 + request.size] : List Nat).flatMap word ++ digits 8 chain.toNat) ++
        (request.toList ++ witness.toList))
    (fit : 16 + request.size < 2 ^ 32) :
    STFSpec.Stateless.Decoder.InputFrame.readFrame body = .ok (request, witness, chain) := by
  let starts := [16, 16 + request.size]
  let offsets := starts.flatMap word
  let chainWord := Bytes.ofList (digits 8 chain.toNat)
  let headBytes := offsets ++ chainWord.toList
  let tail := request.toList ++ witness.toList
  have exactLayout : body.toList = headBytes ++ tail := by
    simpa only [headBytes, offsets, starts, tail, chainWord, Bytes.toList_ofList] using layout
  have allFit : ∀ o ∈ starts, o < 2 ^ 32 := by
    simp only [starts, List.mem_cons, List.not_mem_nil, or_false]
    rintro o (rfl | rfl) <;> omega
  have offsetLayout : body.toList = starts.flatMap word ++ (chainWord.toList ++ tail) := by
    simpa only [headBytes, offsets, List.append_assoc] using exactLayout
  have first : requestStart body = 16 :=
    read_offset_at body starts (chainWord.toList ++ tail) offsetLayout allFit 0 (by simp [starts])
  have second : witnessStart body = 16 + request.size :=
    read_offset_at body starts (chainWord.toList ++ tail) offsetLayout allFit 1 (by simp [starts])
  have offsetsSize : offsets.length = 8 := by
    simp [offsets, starts, List.flatMap_cons, List.length_append, word_size]
  have chainSize : chainWord.size = 8 := by
    change (Bytes.ofList (digits 8 chain.toNat)).size = 8
    rw [Bytes.size_ofList, digits_length]
  have headSize : headBytes.length = 16 := by
    change (offsets ++ chainWord.toList).length = 16
    rw [List.length_append, offsetsSize, Bytes.length_toList, chainSize]
  have chainSlice := extract_first_after_prefix body offsets chainWord tail (by
    simpa only [headBytes, offsets, List.append_assoc] using exactLayout)
  rw [offsetsSize, chainSize] at chainSlice
  have decodedChain : chainId body = chain.toNat := by
    unfold chainId
    rw [chainSlice]
    exact read_digits 8 chain.toNat chain.toNat_lt
  have requestSlice := extract_first_after_prefix body headBytes request witness.toList (by
    simpa only [tail, List.append_assoc] using exactLayout)
  have witnessSlice := extract_first_after_prefix body (headBytes ++ request.toList) witness [] (by
    simpa only [tail, List.append_nil, List.append_assoc] using exactLayout)
  have wholeSize : body.size = 16 + request.size + witness.size := by
    have length := congrArg List.length exactLayout
    simpa only [tail, List.length_append, Bytes.length_toList, headSize, Nat.add_assoc] using length
  rw [headSize] at requestSlice
  rw [List.length_append, headSize, Bytes.length_toList, ← wholeSize] at witnessSlice
  apply (readFrame_eq_ok_iff body request witness chain).mpr
  rw [first, second]
  exact ⟨by omega, rfl, by omega, by omega, requestSlice.symm, witnessSlice.symm, decodedChain.symm⟩

private theorem input_encoding_frame (a : StatelessInput)
    (support : Ssz.Serializable actual.type (actual.toValue a))
    (hr : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest))
    (hw : Ssz.Serializable ExecutionWitness.instSszSchema.type
      (ExecutionWitness.instSszSchema.toValue a.witness)) :
    STFSpec.Stateless.Decoder.InputFrame.readFrame (Bytes.ofByteArray (Ssz.encode _ _ support)) =
      .ok (Bytes.ofByteArray (Ssz.encode _ _ hr), Bytes.ofByteArray (Ssz.encode _ _ hw), a.chainId) := by
  let request := Ssz.encode _ _ hr
  let witness := Ssz.encode _ _ hw
  have hc : Ssz.Serializable (.uint 8) (.uint a.chainId.toNat) :=
    (Ssz.serializable_iff _ _).mpr ⟨by decide, a.chainId.toNat_lt⟩
  let chain := Ssz.encode _ _ hc
  have exactChain : chain.data.toList = digits 8 a.chainId.toNat := Ssz.encode_eq _ _ hc
  have complete := Ssz.encode_eq _ _ support [request, witness, chain] (by
    refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, forall_eq_or_imp]
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, by simp⟩)
  change (Ssz.encode _ _ support).data.toList =
    ((word 16 ++ word (16 + request.size)) ++ chain.data.toList) ++
      (request.data.toList ++ witness.data.toList) at complete
  rw [exactChain] at complete
  apply input_frame_from_emitted
  · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Bytes.size_ofByteArray, Bytes.toList_ofByteArray] using complete
  · exact input_request_encoded_bound a support hr

private def RequestInverse : Prop :=
  ∀ (request : NewPayloadRequest)
    (h : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue request)),
      decodeRequest (Bytes.ofByteArray (Ssz.encode _ _ h)) = .ok request

private theorem composed_input_body_inverse (a : StatelessInput)
    (support : Ssz.Serializable actual.type (actual.toValue a))
    (requestInverse : RequestInverse) :
    decodeBody (Bytes.ofByteArray (Ssz.encode _ _ support)) = .ok a := by
  have hr := input_request_serializable a support
  have hfields := ((Ssz.serializable_iff _ _).mp support).2.1
  have hw : Ssz.Serializable ExecutionWitness.instSszSchema.type
      (ExecutionWitness.instSszSchema.toValue a.witness) :=
    hfields (ExecutionWitness.instSszSchema.type, ExecutionWitness.instSszSchema.toValue a.witness) (by simp)
  have frame := input_encoding_frame a support hr hw
  have request := requestInverse a.newPayloadRequest hr
  have witness := decodeWitness_encode a.witness hw
  simp [decodeBody, frame, request, witness, bind, Except.bind, pure, Except.pure]

end STFSpec.Stateless.Decoder

namespace STFSpec.Stateless.Decoder

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.InputModel

private theorem decodeInput_of_selected_prefix (body : ByteArray) (a : StatelessInput)
    (accepted : decodeBody (Bytes.ofByteArray body) = .ok a) :
    decodeInput (schemaIdBytes ++ body) = .ok a := by
  let wire := Bytes.ofByteArray (schemaIdBytes ++ body)
  have joined : wire.toList = schemaIdBytes.data.toList ++ body.data.toList := by
    change (schemaIdBytes ++ body).data.toList = _
    rw [ByteArray.data_append, Array.toList_append]
  have headSize : schemaIdBytes.data.toList.length = schemaIdSize := by
    rw [Array.length_toList]
    rfl
  have wireSize : wire.size = schemaIdSize + body.size := by
    have length := congrArg List.length joined
    simpa only [Bytes.length_toList, List.length_append, headSize, Array.length_toList, ByteArray.size_data] using length
  have head : (wire.extract 0 schemaIdSize).toByteArray = schemaIdBytes := by
    apply ByteArray.ext
    apply Array.ext'
    change (wire.extract 0 schemaIdSize).toList = _
    rw [Bytes.toList_extract, List.drop_zero, Nat.sub_zero, joined, ← headSize, List.take_append_length]
  have tail : wire.extract schemaIdSize wire.size = Bytes.ofByteArray body := by
    apply Bytes.ext
    rw [Bytes.toList_extract, joined, wireSize, Nat.add_sub_cancel_left, ← headSize, List.drop_append_length,
      Bytes.toList_ofByteArray]
    exact List.take_length
  have notShort : ¬ wire.size < schemaIdSize := by omega
  have headMatches : ((wire.extract 0 schemaIdSize).toByteArray != schemaIdBytes) = false := by
    rw [head]
    decide
  unfold decodeInput
  change (do
    if wire.size < schemaIdSize then throw SszError.length
    if (wire.extract 0 schemaIdSize).toByteArray != schemaIdBytes then throw SszError.shape
    decodeBody (wire.extract schemaIdSize wire.size)) = .ok a
  simpa only [notShort, ite_false, headMatches, Bool.false_eq_true, tail] using accepted

private theorem actual_prefixed_input_inverse (a : StatelessInput)
    (h : Ssz.Serializable actual.type (actual.toValue a)) (requestInverse : RequestInverse) :
    decodeInput (schemaIdBytes ++ Ssz.encode _ _ h) = .ok a :=
  decodeInput_of_selected_prefix _ a (composed_input_body_inverse a h requestInverse)

end STFSpec.Stateless.Decoder

namespace STFSpec.Stateless.Decoder.RequestFrame

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.RequestModel

private def hashWire (hashes : List Hash32) : Bytes :=
  Bytes.ofList (hashes.flatMap fun hash => hash.toBytes.toList)

private theorem hashWire_size (hashes : List Hash32) : (hashWire hashes).size = 32 * hashes.length := by
  rw [hashWire, Bytes.size_ofList, List.length_flatMap]
  induction hashes with
  | nil => rfl
  | cons hash rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Bytes.length_toList,
      Hash32.size_toBytes] at *
    omega

private theorem hash_wire_window (hashes : List Hash32) (i : Nat) (inside : i < hashes.length) :
    (((hashWire hashes).toList.drop (32 * i)).take 32) = hashes[i].toBytes.toList := by
  simp only [hashWire, Bytes.toList_ofList] at *
  induction hashes generalizing i with
  | nil => simp at inside
  | cons hash rest ih =>
    have width : hash.toBytes.toList.length = 32 :=
      (Bytes.length_toList _).trans (Hash32.size_toBytes hash)
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [← width, List.take_append_length]
    | succ i =>
      have next : 32 * (i + 1) = 32 + 32 * i := by omega
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [next, ← List.drop_drop, ← width, List.drop_append_length, width]
      exact ih i (by simp only [List.length_cons] at inside; omega)

private theorem hashWire_recover (hashes : List Hash32) : hashChunks (hashWire hashes) = hashes := by
  apply List.ext_getElem
  · rw [hashChunks_count, hashWire_size]
    omega
  · intro i inChunks inHashes
    apply Hash32.toBytes_inj.mp
    simp only [hashChunks, List.getElem_map, List.getElem_finRange, fixedHash_bytes, Fin.val_cast]
    apply Bytes.ext
    rw [Bytes.toList_extract, Nat.add_sub_cancel_left, hash_wire_window hashes i inHashes]

private theorem hashWire_encode (hashes : List Hash32)
    (support : Ssz.Serializable (.progressiveList (.byteVector 32))
      (.list (hashes.map fun hash => .bytes hash.toBytes.toByteArray))) :
    Ssz.encode _ _ support = (hashWire hashes).toByteArray := by
  have layout := fixed_list_wire hashSchema hashes (fun hash => hash.toBytes.toByteArray)
    ⟨32, rfl⟩ hash_wire support
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [Bytes.toList_toByteArray, hashWire, Bytes.toList_ofList]
  exact layout.trans (by
    simp only [List.map_map, Function.comp_def, Bytes.toList_toByteArray, List.flatMap_def])

end STFSpec.Stateless.Decoder.RequestFrame

namespace STFSpec.Stateless.Decoder.RequestFrame

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.InputModel

private theorem requestWord_length (value : Nat) : (word value).length = 4 := by
  simp only [word, List.length_map, List.length_range]

private theorem read_layout_word (body : Bytes) (headBytes tail : List UInt8) (value : Nat)
    (layout : body.toList = headBytes ++ word value ++ tail) (fit : value < 2 ^ 32) :
    offset body headBytes.length = value := by
  let bytes := Bytes.ofList (word value)
  have size : bytes.size = 4 := by simp only [bytes, Bytes.size_ofList, requestWord_length]
  have observed := STFSpec.Stateless.Decoder.VariableList.extract_first_after_prefix body headBytes
    bytes tail (by simpa only [bytes, Bytes.toList_ofList] using layout)
  rw [size] at observed
  rw [offset, observed]
  exact STFSpec.Stateless.Decoder.VariableList.read_word value fit

private theorem readFrame_from_emitted (body payload requests : Bytes) (hashes : List Hash32)
    (parent : Hash32)
    (layout : body.toList =
      (((word 44 ++ word (44 + payload.size)) ++ parent.toBytes.toList) ++
        word (44 + payload.size + (hashWire hashes).size)) ++
        ((payload.toList ++ (hashWire hashes).toList) ++ requests.toList))
    (fitHashes : 44 + payload.size < 2 ^ 32)
    (fitRequests : 44 + payload.size + (hashWire hashes).size < 2 ^ 32) :
    readFrame body = .ok ⟨payload, hashes, parent, requests⟩ := by
  let h := hashWire hashes
  let m := 44 + payload.size
  let n := 44 + payload.size + h.size
  let pHead := word 44 ++ word m
  let pTail := word n ++ ((payload.toList ++ h.toList) ++ requests.toList)
  let headBytes := (pHead ++ parent.toBytes.toList) ++ word n
  let tail := (payload.toList ++ h.toList) ++ requests.toList
  have pWidth : parent.toBytes.toList.length = 32 :=
    (Bytes.length_toList _).trans (Hash32.size_toBytes parent)
  have pHeadLength : pHead.length = 8 := by simp only [pHead, List.length_append, requestWord_length]
  have nHeadLength : (pHead ++ parent.toBytes.toList).length = 40 := by
    rw [List.length_append, pHeadLength, pWidth]
  have headLen : headBytes.length = 44 := by
    change ((pHead ++ parent.toBytes.toList) ++ word n).length = 44
    rw [List.length_append, nHeadLength, requestWord_length]
  have first := read_layout_word body [] (word m ++ parent.toBytes.toList ++ pTail) 44
    (by simpa only [List.nil_append, List.append_assoc, pTail, m, n, h] using layout) (by decide)
  have second := read_layout_word body (word 44) (parent.toBytes.toList ++ pTail) m
    (by simpa only [List.append_assoc, pTail, m, n, h] using layout) fitHashes
  have third := read_layout_word body (pHead ++ parent.toBytes.toList) tail n layout fitRequests
  simp only [List.length_nil] at first
  rw [requestWord_length] at second
  rw [nHeadLength] at third
  have parentSlice := STFSpec.Stateless.Decoder.VariableList.extract_first_after_prefix body pHead
    parent.toBytes pTail (by simpa only [pHead, pTail, m, n, h, List.append_assoc] using layout)
  rw [pHeadLength, Hash32.size_toBytes] at parentSlice
  have payloadSlice := STFSpec.Stateless.Decoder.VariableList.extract_first_after_prefix body headBytes
    payload (h.toList ++ requests.toList) (by
      simpa only [headBytes, pHead, m, n, h, List.append_assoc] using layout)
  rw [headLen] at payloadSlice
  have hashesHeadLength : (headBytes ++ payload.toList).length = m := by
    rw [List.length_append, headLen, Bytes.length_toList]
  have hashesSlice := STFSpec.Stateless.Decoder.VariableList.extract_first_after_prefix body
    (headBytes ++ payload.toList) h requests.toList (by
      simpa only [headBytes, pHead, m, n, h, List.append_assoc] using layout)
  rw [hashesHeadLength] at hashesSlice
  have requestsHeadLength : (headBytes ++ payload.toList ++ h.toList).length = n := by
    rw [List.length_append, hashesHeadLength, Bytes.length_toList]
  have requestsSlice := STFSpec.Stateless.Decoder.VariableList.extract_first_after_prefix body
    (headBytes ++ payload.toList ++ h.toList) requests [] (by
      simpa only [headBytes, pHead, m, n, h, List.append_nil, List.append_assoc] using layout)
  have wholeSize : body.size = n + requests.size := by
    have length := congrArg List.length layout
    change body.toList.length = (headBytes ++ tail).length at length
    simp only [tail, List.length_append, Bytes.length_toList, headLen] at length
    unfold n
    omega
  rw [requestsHeadLength, ← wholeSize] at requestsSlice
  have aligned : h.size % 32 = 0 := by
    change (hashWire hashes).size % 32 = 0
    rw [hashWire_size]
    omega
  have recover : hashChunks h = hashes := hashWire_recover hashes
  apply (readFrame_exact body _).mpr
  change 44 ≤ body.size ∧ offset body 0 = 44 ∧ offset body 0 ≤ offset body 4 ∧
    offset body 4 ≤ offset body 40 ∧ offset body 40 ≤ body.size ∧
    (body.extract (offset body 4) (offset body 40)).size % 32 = 0 ∧
    payload = body.extract (offset body 0) (offset body 4) ∧
    hashes = hashChunks (body.extract (offset body 4) (offset body 40)) ∧
    parent.toBytes = body.extract 8 40 ∧ requests = body.extract (offset body 40) body.size
  rw [first, second, third]
  change 44 ≤ body.size ∧ _ ∧ 44 ≤ m ∧ m ≤ n ∧ n ≤ body.size ∧
    (body.extract m n).size % 32 = 0 ∧ payload = body.extract 44 m ∧
    hashes = hashChunks (body.extract m n) ∧ parent.toBytes = body.extract 8 40 ∧
    requests = body.extract n body.size
  rw [show n = m + h.size from rfl, hashesSlice, ← show n = m + h.size from rfl]
  rw [show m = 44 + payload.size from rfl, payloadSlice, ← show m = 44 + payload.size from rfl]
  rw [parentSlice, requestsSlice, recover]
  refine ⟨?_, rfl, ?_, ?_, ?_, aligned, rfl, rfl, rfl, rfl⟩
  all_goals unfold m n at *
  all_goals omega

private theorem readRequest_encode (request : NewPayloadRequest)
    (support : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue request)) :
    ∃ hp : Ssz.Serializable ExecutionPayload.instSszSchema.type
        (ExecutionPayload.instSszSchema.toValue request.executionPayload),
      ∃ hr : Ssz.Serializable ExecutionRequests.instSszSchema.type
        (ExecutionRequests.instSszSchema.toValue request.executionRequests),
        readFrame (Bytes.ofByteArray (Ssz.encode _ _ support)) =
          .ok ⟨Bytes.ofByteArray (Ssz.encode _ _ hp), request.versionedHashes.toList,
            request.parentBeaconBlockRoot, Bytes.ofByteArray (Ssz.encode _ _ hr)⟩ := by
  let hashes := request.versionedHashes.toList
  let hashValues := SszValue.list (hashes.map fun hash => .bytes hash.toBytes.toByteArray)
  let parent := request.parentBeaconBlockRoot
  let h := hashWire hashes
  have proof := (Ssz.serializable_iff _ _).mp support
  have children := proof.2.1
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp] at children
  obtain ⟨hp, hh, hParent, hr, _⟩ := children
  let p := Bytes.ofByteArray (Ssz.encode _ _ hp)
  let r := Bytes.ofByteArray (Ssz.encode _ _ hr)
  have hashEncoded : Ssz.encode _ _ hh = h.toByteArray := hashWire_encode hashes hh
  have parentEncoded : Ssz.encode _ _ hParent = parent.toBytes.toByteArray :=
    ByteArray.ext (Array.ext' (Ssz.encode_eq _ _ hParent))
  have pSize : logicalSize ExecutionPayload.instSszSchema.type
      (ExecutionPayload.instSszSchema.toValue request.executionPayload) = p.size :=
    (encode_size_model _ _ hp).symm
  have hSize : logicalSize (.progressiveList (.byteVector 32)) hashValues = h.size :=
    (encode_size_model _ _ hh).symm.trans (congrArg ByteArray.size hashEncoded)
  have fit := proof.2.2
  change ∀ o ∈ [44, 44 + logicalSize ExecutionPayload.instSszSchema.type
      (ExecutionPayload.instSszSchema.toValue request.executionPayload),
      44 + logicalSize ExecutionPayload.instSszSchema.type
        (ExecutionPayload.instSszSchema.toValue request.executionPayload) +
        logicalSize (.progressiveList (.byteVector 32)) hashValues], o < 2 ^ 32 at fit
  rw [pSize, hSize] at fit
  have encoded := Ssz.encode_eq _ _ support [p.toByteArray, h.toByteArray, parent.toBytes.toByteArray,
      r.toByteArray] (by
    refine ⟨rfl, ?_⟩
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp]
    exact ⟨fun _ => rfl, fun _ => hashEncoded, fun _ => parentEncoded, fun _ => rfl, by simp⟩)
  change (Ssz.encode _ _ support).data.toList =
    (((word 44 ++ word (44 + p.size)) ++ parent.toBytes.toList) ++ word (44 + p.size + h.size)) ++
      ((p.toList ++ h.toList) ++ r.toList) at encoded
  exact ⟨hp, hr, readFrame_from_emitted _ p r hashes parent encoded
    (fit _ (by simp)) (fit (44 + p.size + h.size) (by simp))⟩

end STFSpec.Stateless.Decoder.RequestFrame

namespace STFSpec.Stateless.Decoder

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.InputModel

private def PayloadInverse : Prop :=
  ∀ (payload : ExecutionPayload)
    (support : Ssz.Serializable ExecutionPayload.instSszSchema.type
       (ExecutionPayload.instSszSchema.toValue payload)),
    STFSpec.Stateless.Decoder.VariableList.readPayload (Bytes.ofByteArray (Ssz.encode _ _ support)) =
      some payload

private def AggregateInverse : Prop :=
  ∀ (requests : ExecutionRequests)
    (support : Ssz.Serializable ExecutionRequests.instSszSchema.type
       (ExecutionRequests.instSszSchema.toValue requests)),
    STFSpec.Stateless.Decoder.ExecutionRequests.decode (Ssz.encode _ _ support) = some requests

private theorem request_inverse_from_children (payloadInverse : PayloadInverse)
    (aggregateInverse : AggregateInverse) : RequestInverse := by
  intro request support
  obtain ⟨hp, hr, frame⟩ :=
    STFSpec.Stateless.Decoder.RequestFrame.readRequest_encode request support
  have payload := payloadInverse request.executionPayload hp
  have requests := aggregateInverse request.executionRequests hr
  simp [decodeRequest, frame, payload, Bytes.toByteArray_ofByteArray, requests, bind, Except.bind, pure, Except.pure]
  all_goals cases request <;> rfl

private theorem full_inverse_from_children (a : StatelessInput)
    (support : Ssz.Serializable actual.type (actual.toValue a)) (payloadInverse : PayloadInverse)
    (aggregateInverse : AggregateInverse) :
    decodeInput (schemaIdBytes ++ Ssz.encode _ _ support) = .ok a :=
  actual_prefixed_input_inverse a support (request_inverse_from_children payloadInverse aggregateInverse)

end STFSpec.Stateless.Decoder

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private def encodedWord (width value : Nat) : Bytes :=
  Bytes.ofList ((List.range width).map (fun i => UInt8.ofNat ((value / 256 ^ i) % 256)))

private theorem encodedWord_size (width value : Nat) : (encodedWord width value).size = width := by
  simp [encodedWord, Bytes.size_ofList]

private theorem encodedWord_read (width value : Nat) (fit : value < 2 ^ (8 * width)) :
    Uint.ofLeBytes (encodedWord width value) = value := by
  have digits : encodedWord width value = (FixedBytes.ofLeNat value : FixedBytes width).toBytes := by
    apply Bytes.ext
    rw [encodedWord, Bytes.toList_ofList, FixedBytes.toBytes_ofLeNat, Bytes.toList_generate]
    apply List.map_congr_left
    intro i _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    apply UInt8.toNat_inj.mp
    exact Nat.mod_mod _ _
  rw [digits, Uint.ofLeBytes_eq_reverse, FixedBytes.toBytes_ofLeNat_eq_reverse,
    Bytes.toList_ofList, List.reverse_reverse, Bytes.ofList_toList, Uint.ofBeBytes_eq_fold,
    ← FixedBytes.toNat_eq_fold, FixedBytes.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem sourceWord_cert (width value : Nat) (fit : value < 2 ^ (8 * width))
    (supported : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 ∨ width = 16 ∨ width = 32) :
    Encodes (.uint width) (.uint value) (encodedWord width value) := by
  have cert := (Ssz.serializable_iff (.uint width) (.uint value)).mpr ⟨supported, fit⟩
  refine ⟨cert, ByteArray.ext (Array.toList_inj.mp ?_)⟩
  simpa only [encodedWord, Bytes.toList_toByteArray, Bytes.toList_ofList] using Ssz.encode_eq _ _ cert

private theorem sourceVector_cert (width : Nat) (b : Bytes) (sized : b.size = width) :
    Encodes (.byteVector width) (.bytes b.toByteArray) b := by
  have cert := (Ssz.serializable_iff (.byteVector width) (.bytes b.toByteArray)).mpr sized
  exact ⟨cert, ByteArray.ext (Array.toList_inj.mp (Ssz.encode_eq _ _ cert))⟩

private theorem uintAt_of_at (body : Bytes) (start width value : Nat)
    (fits : value < 2 ^ (8 * width)) (read : widthWindow body start width = encodedWord width value) :
    uintAt body start width = value := by
  change Uint.ofLeBytes (widthWindow body start width) = value
  rw [read, encodedWord_read _ _ fits]

private theorem rawProgressive_read_encode (parts : List Bytes)
    (support : Ssz.Serializable (.progressiveList .progressiveByteList) (rawByteValues parts)) :
    readFrame (Bytes.ofByteArray (Ssz.encode _ _ support)) = .ok parts := by
  apply readFrame_from_layout
  · exact rawProgressive_encode parts support
  · have h := (Ssz.serializable_iff _ _).mp support
    simp only [rawByteValues, List.map_map, Function.comp_def, Bytes.size_toByteArray] at h
    let e := SszType.progressiveByteList
    have isVariable : e.fixedSize? = none := by rw [SszType.fixedSize?_eq]
    have fits : ∀ o ∈ (((rawBytePairs e parts).zip (parts.map Bytes.size)).foldl
        advanceVariable (rawByteHead e parts, [])).2, o < 2 ^ 32 := by
      intro start emitted
      apply h.2 start
      simp only [rawByteHead, rawBytePairs, List.map_map, Function.comp_def, advanceVariable_eq, e] at emitted
      with_unfolding_all exact emitted
    rw [rawByteHead_eq _ isVariable, rawByteFold_eq _ isVariable, fold_rebuiltStarts, List.nil_append] at fits
    exact fits

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private theorem widthWindow_nested (body : Bytes) (outer total start width : Nat) (inside : start + width ≤ total) :
    widthWindow (widthWindow body outer total) start width = widthWindow body (outer + start) width := by
  apply Bytes.ext
  simp only [widthWindow, Bytes.toList_extract, Nat.add_sub_cancel_left, List.drop_take,
    List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

private theorem window_after_prefix (body : Bytes) (prefixBytes : List UInt8) (piece : Bytes)
    (rest : List UInt8) (layout : body.toList = prefixBytes ++ piece.toList ++ rest)
    (start width : Nat) (starts : prefixBytes.length = start) (sized : piece.size = width) :
    widthWindow body start width = piece := by
  have window := extract_first_after_prefix body prefixBytes piece rest layout
  rw [starts, sized] at window
  exact window

private def withdrawalFieldsWire (w : STFSpec.Block.Withdrawal) : List Bytes :=
  [encodedWord 8 w.index.toNat, encodedWord 8 w.validatorIndex.toNat, w.address.toBytes,
    encodedWord 8 w.amount.toNat]

private def withdrawalWire (w : STFSpec.Block.Withdrawal) : Bytes :=
  Bytes.ofList ((withdrawalFieldsWire w).flatMap Bytes.toList)

private theorem withdrawalWire_size (w : STFSpec.Block.Withdrawal) : (withdrawalWire w).size = 44 := by
  simp [withdrawalWire, withdrawalFieldsWire, Bytes.size_ofList, Bytes.length_toList,
    encodedWord_size, Address.size_toBytes]

private theorem withdrawalModel_from_wire (body : Bytes) (start : Nat) (w : STFSpec.Block.Withdrawal)
    (chunk : widthWindow body start 44 = withdrawalWire w) :
    withdrawalModel body start = withdrawalSchema.toValue w := by
  let b0 := encodedWord 8 w.index.toNat
  let b1 := encodedWord 8 w.validatorIndex.toNat
  let b2 := w.address.toBytes
  let b3 := encodedWord 8 w.amount.toNat
  let localWire := withdrawalWire w
  have s0 : b0.size = 8 := encodedWord_size _ _
  have s1 : b1.size = 8 := encodedWord_size _ _
  have s2 : b2.size = 20 := Address.size_toBytes w.address
  have s3 : b3.size = 8 := encodedWord_size _ _
  have all : localWire.toList = b0.toList ++ b1.toList ++ b2.toList ++ b3.toList := by
    simp [localWire, withdrawalWire, withdrawalFieldsWire, b0, b1, b2, b3, Bytes.toList_ofList, List.append_assoc]
  have w0 : widthWindow localWire 0 8 = b0 :=
    window_after_prefix _ [] b0 (b1.toList ++ b2.toList ++ b3.toList)
      (by simpa only [List.nil_append, List.append_assoc] using all) 0 8 rfl s0
  have w1 : widthWindow localWire 8 8 = b1 :=
    window_after_prefix _ b0.toList b1 (b2.toList ++ b3.toList)
      (by simpa only [List.append_assoc] using all) 8 8 (by simpa [Bytes.length_toList] using s0) s1
  have w2 : widthWindow localWire 16 20 = b2 :=
    window_after_prefix _ (b0.toList ++ b1.toList) b2 b3.toList
      (by simpa only [List.append_assoc] using all) 16 20
      (by simp [Bytes.length_toList, s0, s1]) s2
  have w3 : widthWindow localWire 36 8 = b3 :=
    window_after_prefix _ (b0.toList ++ b1.toList ++ b2.toList) b3 []
      (by simpa only [List.append_nil, List.append_assoc] using all) 36 8
      (by simp [Bytes.length_toList, s0, s1, s2]) s3
  have in0 : widthWindow body start 8 = b0 := by
    have nested := widthWindow_nested body start 44 0 8 (by decide)
    rw [chunk, Nat.add_zero] at nested
    exact nested.symm.trans w0
  have in1 : widthWindow body (start + 8) 8 = b1 := by
    have nested := widthWindow_nested body start 44 8 8 (by decide)
    rw [chunk] at nested
    exact nested.symm.trans w1
  have in2 : widthWindow body (start + 16) 20 = b2 := by
    have nested := widthWindow_nested body start 44 16 20 (by decide)
    rw [chunk] at nested
    exact nested.symm.trans w2
  have in3 : widthWindow body (start + 36) 8 = b3 := by
    have nested := widthWindow_nested body start 44 36 8 (by decide)
    rw [chunk] at nested
    exact nested.symm.trans w3
  have u0 := uintAt_of_at body start 8 _ w.index.toNat_lt in0
  have u1 := uintAt_of_at body (start + 8) 8 _ w.validatorIndex.toNat_lt in1
  have u3 := uintAt_of_at body (start + 36) 8 _ w.amount.toNat_lt in3
  have a2 : readBytes body (start + 16) 20 = .bytes w.address.toBytes.toByteArray := by
    change SszValue.bytes (widthWindow body (start + 16) 20).toByteArray = _
    rw [in2]
  dsimp only [withdrawalModel, withdrawalSchema, SszSchema.toValue, STFSpec.Block.Withdrawal.instSszSchema, readUint]
  rw [u0, u1, a2, u3]

private theorem repeatedWindow_at (chunks : List Bytes) (width : Nat)
    (sized : ∀ b ∈ chunks, b.size = width) (i : Nat) (inside : i < chunks.length) :
    widthWindow (Bytes.ofList (chunks.flatMap Bytes.toList)) (width * i) width = chunks[i] := by
  apply Bytes.ext
  simp only [widthWindow, Bytes.toList_extract, Bytes.toList_ofList, Nat.add_sub_cancel_left]
  induction chunks generalizing i with
  | nil => simp at inside
  | cons first rest ih =>
    have firstSize : first.toList.length = width := by
      rw [Bytes.length_toList]
      exact sized first (by simp)
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [← firstSize, List.take_append_length]
    | succ i =>
      have inRest : i < rest.length := by simpa using inside
      have restSized : ∀ b ∈ rest, b.size = width := fun b hb => sized b (List.mem_cons_of_mem _ hb)
      have skipFirst : (first.toList ++ rest.flatMap Bytes.toList).drop (width * (i + 1)) =
          (rest.flatMap Bytes.toList).drop (width * i) := by
        rw [Nat.mul_succ, Nat.add_comm (width * i), ← List.drop_drop, ← firstSize,
          List.drop_append_length, firstSize]
      simpa only [List.flatMap_cons, skipFirst, List.getElem_cons_succ] using ih restSized i inRest

private def withdrawalListWire (ws : List STFSpec.Block.Withdrawal) : Bytes :=
  Bytes.ofList ((ws.map withdrawalWire).flatMap Bytes.toList)

private theorem withdrawalListWire_size (ws : List STFSpec.Block.Withdrawal) :
    (withdrawalListWire ws).size = 44 * ws.length := by
  simp only [withdrawalListWire, Bytes.size_ofList]
  induction ws with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, Bytes.length_toList,
      withdrawalWire_size, ih, List.length_cons]
    omega

private theorem withdrawalListWire_inverse (ws : List STFSpec.Block.Withdrawal) :
    withdrawalModels (withdrawalListWire ws) = ws.map withdrawalSchema.toValue := by
  have count : (withdrawalListWire ws).size / 44 = ws.length := by
    rw [withdrawalListWire_size]
    omega
  unfold withdrawalModels
  rw [count]
  apply List.ext_getElem
  · simp
  · intro i inLeft inRight
    have inside : i < ws.length := by simpa only [List.length_map] using inRight
    have chunkIndex : i < (ws.map withdrawalWire).length := by simpa only [List.length_map] using inside
    have sized (b : Bytes) (member : b ∈ ws.map withdrawalWire) : b.size = 44 := by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp member
      exact withdrawalWire_size w
    have chunk := repeatedWindow_at (ws.map withdrawalWire) 44 sized i chunkIndex
    simp only [List.getElem_map] at chunk
    simp only [List.getElem_map, List.getElem_range]
    exact withdrawalModel_from_wire (withdrawalListWire ws) (44 * i) ws[i] chunk

private theorem withdrawalListWire_cert (ws : List STFSpec.Block.Withdrawal) :
    Encodes (.progressiveList withdrawalSchema.type) (.list (ws.map withdrawalSchema.toValue))
      (withdrawalListWire ws) := by
  have divisible : (withdrawalListWire ws).size % 44 = 0 := by
    rw [withdrawalListWire_size]
    omega
  rw [← withdrawalListWire_inverse]
  exact withdrawalsCert _ divisible

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless
open STFSpec.Stateless.Decoder.InputModel

private def txParts (p : ExecutionPayload) : List Bytes := p.transactions.toList.map Bytes.ofByteArray

private def vectorRow (width : Nat) (b : Bytes) : FieldRow := (.byteVector width, .bytes b.toByteArray, b)

private def numberRow (width value : Nat) : FieldRow := (.uint width, .uint value, encodedWord width value)

private def typedRows (p : ExecutionPayload) (tx : Bytes) : List FieldRow :=
  [vectorRow 32 p.parentHash.toBytes, vectorRow 20 p.feeRecipient.toBytes,
   vectorRow 32 p.stateRoot.toBytes, vectorRow 32 p.receiptsRoot.toBytes,
   vectorRow 256 p.logsBloom.toBytes, vectorRow 32 p.prevRandao.toBytes,
   numberRow 8 p.blockNumber.toNat, numberRow 8 p.gasLimit.toNat, numberRow 8 p.gasUsed.toNat,
   numberRow 8 p.timestamp.toNat, (.byteList maxExtraDataBytes, .bytes p.extraData, Bytes.ofByteArray p.extraData),
   numberRow 32 p.baseFeePerGas.toNat, vectorRow 32 p.blockHash.toBytes,
   (.progressiveList .progressiveByteList, rawByteValues (txParts p), tx),
   (.progressiveList withdrawalSchema.type, .list (p.withdrawals.toList.map withdrawalSchema.toValue),
     withdrawalListWire p.withdrawals.toList),
   numberRow 8 p.blobGasUsed.toNat, numberRow 8 p.excessBlobGas.toNat,
   (.progressiveByteList, .bytes p.blockAccessList, Bytes.ofByteArray p.blockAccessList),
   numberRow 8 p.slotNumber.toNat]

private theorem typedRows_value (p : ExecutionPayload) (tx : Bytes) :
    payloadSchema.toValue p = .container ((typedRows p tx).map (·.2.1)) := by
  simp [typedRows, txParts, vectorRow, numberRow, rawByteValues, SszSchema.toValue,
    List.map_map, Function.comp_def, Bytes.toByteArray_ofByteArray]

private theorem rowSupport (mask : List Bool) (rows : List FieldRow)
    (h : Ssz.Serializable (.progressiveContainer mask (rows.map (·.1))) (.container (rows.map (·.2.1)))) :
    ∀ q ∈ rows, Ssz.Serializable q.1 q.2.1 := by
  have child := ((Ssz.serializable_iff _ _).mp h).2.1
  change ∀ q ∈ rowPairs rows, Ssz.Serializable q.1 q.2 at child
  rw [rowPairs, List.zip_map'] at child
  intro q membership
  exact child (q.1, q.2.1) (List.mem_map.mpr ⟨q, membership, rfl⟩)

private theorem rowStarts_fromSupport (mask : List Bool) (rows : List FieldRow)
    (h : Ssz.Serializable (.progressiveContainer mask (rows.map (·.1))) (.container (rows.map (·.2.1))))
    (certs : ∀ q ∈ rows, Encodes q.1 q.2.1 q.2.2) :
    ∀ start ∈ rowStarts rows, start < 2 ^ 32 := by
  have starts := ((Ssz.serializable_iff _ _).mp h).2.2
  change ∀ start ∈ (((rowPairs rows).zip ((rowPairs rows).map (fun q => logicalSize q.1 q.2))).foldl
    advanceVariable (rowHeadSize rows, [])).2, start < 2 ^ 32 at starts
  have sizes : (rowPairs rows).map (fun q => logicalSize q.1 q.2) = rows.map (·.2.2.size) := by
    rw [rowPairs, List.zip_map', List.map_map]
    apply List.map_congr_left
    intro row observed
    exact (certs row observed).modelSize
  rw [sizes] at starts
  exact starts

private theorem payloadSourceSupport (p : ExecutionPayload)
    (h : Ssz.Serializable payloadSchema.type (payloadSchema.toValue p)) :
    p.extraData.size ≤ maxExtraDataBytes ∧
      Ssz.Serializable (.progressiveList .progressiveByteList) (rawByteValues (txParts p)) := by
  let marker := Bytes.ofList []
  let rows := typedRows p marker
  have certs : Ssz.Serializable (.progressiveContainer (List.replicate 19 true) (rows.map (·.1)))
      (.container (rows.map (·.2.1))) := (typedRows_value p marker) ▸ h
  have children := rowSupport _ rows certs
  exact ⟨(Ssz.serializable_iff _ _).mp (children (.byteList maxExtraDataBytes, .bytes p.extraData,
    Bytes.ofByteArray p.extraData) (by simp [rows, typedRows])),
    children (.progressiveList .progressiveByteList, rawByteValues (txParts p), marker)
      (by simp [rows, typedRows])⟩

private theorem typedRows_certs (p : ExecutionPayload) (tx : Bytes)
    (extra : p.extraData.size ≤ maxExtraDataBytes)
    (transactions : Encodes (.progressiveList .progressiveByteList) (rawByteValues (txParts p)) tx) :
    ∀ q ∈ typedRows p tx, Encodes q.1 q.2.1 q.2.2 := by
  have extraCert : Encodes (.byteList maxExtraDataBytes) (.bytes p.extraData) (Bytes.ofByteArray p.extraData) := by
    simpa only [Bytes.toByteArray_ofByteArray] using byteListCert (Bytes.ofByteArray p.extraData) maxExtraDataBytes extra
  have balCert : Encodes .progressiveByteList (.bytes p.blockAccessList) (Bytes.ofByteArray p.blockAccessList) := by
    simpa only [Bytes.toByteArray_ofByteArray] using progressiveBytesCert (Bytes.ofByteArray p.blockAccessList)
  simp only [typedRows, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, false_implies, implies_true, and_true,
    vectorRow, numberRow]
  exact ⟨sourceVector_cert _ _ (Hash32.size_toBytes _), sourceVector_cert _ _ (Address.size_toBytes _),
    sourceVector_cert _ _ (Hash32.size_toBytes _), sourceVector_cert _ _ (Hash32.size_toBytes _),
    sourceVector_cert _ _ (FixedBytes.size_toBytes _), sourceVector_cert _ _ (FixedBytes.size_toBytes _),
    sourceWord_cert _ _ p.blockNumber.toNat_lt (by decide), sourceWord_cert _ _ p.gasLimit.toNat_lt (by decide),
    sourceWord_cert _ _ p.gasUsed.toNat_lt (by decide), sourceWord_cert _ _ p.timestamp.toNat_lt (by decide),
    extraCert, sourceWord_cert _ _ p.baseFeePerGas.toNat_lt (by decide),
    sourceVector_cert _ _ (Hash32.size_toBytes _), transactions, withdrawalListWire_cert _,
    sourceWord_cert _ _ p.blobGasUsed.toNat_lt (by decide), sourceWord_cert _ _ p.excessBlobGas.toNat_lt (by decide),
    balCert, sourceWord_cert _ _ p.slotNumber.toNat_lt (by decide)⟩

private theorem typedPayloadWire (p : ExecutionPayload)
    (h : Ssz.Serializable payloadSchema.type (payloadSchema.toValue p)) :
    let txSupport := (payloadSourceSupport p h).2
    let tx := Bytes.ofByteArray (Ssz.encode _ _ txSupport)
    (Ssz.encode _ _ h).data.toList = rowLayout (typedRows p tx) ∧
      ∀ o ∈ rowStarts (typedRows p tx), o < 2 ^ 32 := by
  dsimp only
  let txSupport := (payloadSourceSupport p h).2
  let tx := Bytes.ofByteArray (Ssz.encode _ _ txSupport)
  let rows := typedRows p tx
  have certs := typedRows_certs p tx (payloadSourceSupport p h).1
    (show Encodes (.progressiveList .progressiveByteList) (rawByteValues (txParts p)) tx from
      ⟨txSupport, (Bytes.toByteArray_ofByteArray _).symm⟩)
  have rowsSupport : Ssz.Serializable (.progressiveContainer (List.replicate 19 true) (rows.map (·.1)))
      (.container (rows.map (·.2.1))) := (typedRows_value p tx) ▸ h
  have model : Ssz.encode payloadSchema.type (payloadSchema.toValue p) h =
      Ssz.encode (.progressiveContainer (List.replicate 19 true) (rows.map (·.1)))
        (.container (rows.map (·.2.1))) rowsSupport :=
    encode_congr_value _ _ _ h rowsSupport (typedRows_value p tx)
  exact ⟨(congrArg (fun b : ByteArray => b.data.toList) model).trans
      (progressiveLayoutFromRows _ rows certs rowsSupport),
    rowStarts_fromSupport _ rows rowsSupport certs⟩

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private def typedTails (p : ExecutionPayload) (tx : Bytes) : PayloadTails :=
  ⟨Bytes.ofByteArray p.extraData, tx, withdrawalListWire p.withdrawals.toList,
    Bytes.ofByteArray p.blockAccessList⟩

private def typedStartTx (p : ExecutionPayload) : Nat := 540 + p.extraData.size

private def typedStartWithdrawals (p : ExecutionPayload) (tx : Bytes) : Nat := typedStartTx p + tx.size

private def typedStartBal (p : ExecutionPayload) (tx : Bytes) : Nat :=
  typedStartWithdrawals p tx + (withdrawalListWire p.withdrawals.toList).size

private def typedHead (p : ExecutionPayload) (tx : Bytes) : List Bytes :=
  [p.parentHash.toBytes, p.feeRecipient.toBytes, p.stateRoot.toBytes, p.receiptsRoot.toBytes,
   p.logsBloom.toBytes, p.prevRandao.toBytes, encodedWord 8 p.blockNumber.toNat,
   encodedWord 8 p.gasLimit.toNat, encodedWord 8 p.gasUsed.toNat, encodedWord 8 p.timestamp.toNat,
   encodedWord 4 540, encodedWord 32 p.baseFeePerGas.toNat, p.blockHash.toBytes,
   encodedWord 4 (typedStartTx p), encodedWord 4 (typedStartWithdrawals p tx),
   encodedWord 8 p.blobGasUsed.toNat, encodedWord 8 p.excessBlobGas.toNat,
   encodedWord 4 (typedStartBal p tx), encodedWord 8 p.slotNumber.toNat]

private def payloadWidths : List Nat := [32, 20, 32, 32, 256, 32, 8, 8, 8, 8, 4, 32, 32, 4, 4, 8, 8, 4, 8]

private theorem typedHead_widths (p : ExecutionPayload) (tx : Bytes) :
    (typedHead p tx).map Bytes.size = payloadWidths := by
  simp [typedHead, payloadWidths, encodedWord_size, Hash32.size_toBytes, Address.size_toBytes,
    FixedBytes.size_toBytes]

private theorem flat_length (chunks : List Bytes) :
    (chunks.flatMap Bytes.toList).length = (chunks.map Bytes.size).sum := by
  induction chunks with
  | nil => rfl
  | cons b rest ih => simp [ih, Bytes.length_toList]

private theorem typedHead_length (p : ExecutionPayload) (tx : Bytes) :
    ((typedHead p tx).flatMap Bytes.toList).length = 540 := by
  rw [flat_length, typedHead_widths]
  decide

private theorem word_as_encoded (n : Nat) : word n = (encodedWord 4 n).toList := by
  simp [word, encodedWord, Bytes.toList_ofList]

private theorem rowHeadSize_fields (rows : List FieldRow) :
    rowHeadSize rows = (rows.map (fun q => q.1.fixedSize?.getD 4)).sum := by
  rw [rowHeadSize, rowPairs, List.zip_map', List.map_map]
  rfl

private theorem rowStarts_fold (rows : List FieldRow) :
    rowStarts rows = (rows.foldl (fun s row =>
      match row.1.fixedSize? with
      | some _ => s
      | none => (s.1 + row.2.2.size, s.2 ++ [s.1])) (rowHeadSize rows, [])).2 := by
  unfold rowStarts rowPairs
  rw [List.zip_map', List.zip_map', List.foldl_map] <;> rfl

private theorem rowLayout_fold (rows : List FieldRow) :
    rowLayout rows =
      let state := rows.foldl (fun s row =>
        match row.1.fixedSize? with
        | some _ => (s.1, s.2.1 ++ row.2.2.toList, s.2.2)
        | none => (s.1 + row.2.2.size, s.2.1 ++ word s.1, s.2.2 ++ row.2.2.toList))
        (rowHeadSize rows, [], [])
      state.2.1 ++ state.2.2 := by
  unfold rowLayout rowPairs
  rw [List.zip_map', List.zip_map', List.foldl_map] <;> rfl

set_option maxRecDepth 1024 in
private theorem typedRows_starts (p : ExecutionPayload) (tx : Bytes) :
    rowStarts (typedRows p tx) = [540, typedStartTx p, typedStartWithdrawals p tx, typedStartBal p tx] := by
  rw [rowStarts_fold, rowHeadSize_fields]
  simp [typedRows, vectorRow, numberRow,
    SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _), SszType.fixedSize?_eq (.byteList _),
    SszType.fixedSize?_eq (.progressiveList _), SszType.fixedSize?_eq .progressiveByteList,
    typedStartTx, typedStartWithdrawals, typedStartBal, Bytes.size_ofByteArray]

set_option maxRecDepth 1024 in
private theorem typedRows_layout (p : ExecutionPayload) (tx : Bytes) :
    rowLayout (typedRows p tx) = (typedHead p tx).flatMap Bytes.toList ++
      [Bytes.ofByteArray p.extraData, tx, withdrawalListWire p.withdrawals.toList,
        Bytes.ofByteArray p.blockAccessList].flatMap Bytes.toList := by
  rw [rowLayout_fold, rowHeadSize_fields]
  simp [typedRows, vectorRow, numberRow,
    SszType.fixedSize?_eq (.byteVector _), SszType.fixedSize?_eq (.uint _), SszType.fixedSize?_eq (.byteList _),
    SszType.fixedSize?_eq (.progressiveList _), SszType.fixedSize?_eq .progressiveByteList,
    typedHead, typedStartTx, typedStartWithdrawals, typedStartBal, word_as_encoded,
    Bytes.size_ofByteArray, List.append_assoc]

private theorem widthWindows_from_layout (body : Bytes) (prefixBytes : List UInt8)
    (chunks : List Bytes) (tail : List UInt8)
    (layout : body.toList = prefixBytes ++ chunks.flatMap Bytes.toList ++ tail) :
    widthWindows body prefixBytes.length (chunks.map Bytes.size) = chunks := by
  induction chunks generalizing prefixBytes with
  | nil => rfl
  | cons first rest ih =>
    have firstWindow := window_after_prefix body prefixBytes first (rest.flatMap Bytes.toList ++ tail)
      (by simpa only [List.flatMap_cons, List.append_assoc] using layout) prefixBytes.length first.size rfl rfl
    have next := ih (prefixBytes ++ first.toList) (by
      simpa only [List.flatMap_cons, List.append_assoc] using layout)
    simp only [List.map_cons, widthWindows, firstWindow]
    rw [List.length_append, Bytes.length_toList] at next
    rw [next]

private theorem typedHead_read (body : Bytes) (p : ExecutionPayload) (tx : Bytes)
    (layout : body.toList = (typedHead p tx).flatMap Bytes.toList ++
      [Bytes.ofByteArray p.extraData, tx, withdrawalListWire p.withdrawals.toList,
        Bytes.ofByteArray p.blockAccessList].flatMap Bytes.toList) :
    widthWindows body 0 payloadWidths = typedHead p tx := by
  have windows := widthWindows_from_layout body [] (typedHead p tx) _ (by simpa using layout)
  rw [typedHead_widths] at windows
  exact windows

private theorem typedTails_read (body : Bytes) (p : ExecutionPayload) (tx : Bytes)
    (layout : body.toList = (typedHead p tx).flatMap Bytes.toList ++
      [Bytes.ofByteArray p.extraData, tx, withdrawalListWire p.withdrawals.toList,
        Bytes.ofByteArray p.blockAccessList].flatMap Bytes.toList)
    (extra : uintAt body 436 4 = 540) (txAt : uintAt body 504 4 = typedStartTx p)
    (wdAt : uintAt body 508 4 = typedStartWithdrawals p tx) (balAt : uintAt body 528 4 = typedStartBal p tx) :
    readTails body = some (typedTails p tx) := by
  have slices := slices_from_model body 540 (Bytes.ofByteArray p.extraData)
    [tx, withdrawalListWire p.withdrawals.toList, Bytes.ofByteArray p.blockAccessList]
    ((typedHead p tx).flatMap Bytes.toList) (typedHead_length p tx) layout
  change Fits body.size 540 [typedStartTx p, typedStartWithdrawals p tx, typedStartBal p tx] ∧
    STFSpec.Stateless.Decoder.VariableList.slices body 540 [typedStartTx p, typedStartWithdrawals p tx,
      typedStartBal p tx] = [Bytes.ofByteArray p.extraData, tx, withdrawalListWire p.withdrawals.toList,
        Bytes.ofByteArray p.blockAccessList] at slices
  have fit : 540 ≤ typedStartTx p ∧ typedStartTx p ≤ typedStartWithdrawals p tx ∧
      typedStartWithdrawals p tx ≤ typedStartBal p tx ∧ typedStartBal p tx ≤ body.size := slices.1
  have head : 540 ≤ body.size := Nat.le_trans fit.1 (Nat.le_trans fit.2.1 (Nat.le_trans fit.2.2.1 fit.2.2.2))
  apply (readTails_eq_some _ _).mpr
  rw [extra, txAt, wdAt, balAt]
  refine ⟨⟨head, rfl, fit⟩, ?_⟩
  have equality := slices.2
  simp only [STFSpec.Stateless.Decoder.VariableList.slices, List.cons.injEq, and_true] at equality
  rcases equality with ⟨e, t, w, a⟩
  unfold typedTails
  rw [e, t, w, a]

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private theorem readBytes_of_window (body : Bytes) (start width : Nat) (target : Bytes)
    (read : widthWindow body start width = target) : readBytes body start width = .bytes target.toByteArray := by
  change SszValue.bytes (widthWindow body start width).toByteArray = _
  rw [read]

private theorem readUint_of_window (body : Bytes) (start width value : Nat)
    (fits : value < 2 ^ (8 * width)) (read : widthWindow body start width = encodedWord width value) :
    readUint body start width = .uint value := by
  rw [readUint, uintAt_of_at _ _ _ _ fits read]

private theorem readPayloadModel_of_layout (body : Bytes) (p : ExecutionPayload) (tx : Bytes)
    (read : widthWindows body 0 payloadWidths = typedHead p tx) :
    payloadModel body (typedTails p tx) (txParts p) (withdrawalModels (typedTails p tx).withdrawals) =
      payloadSchema.toValue p := by
  change [widthWindow body 0 32, widthWindow body 32 20, widthWindow body 52 32,
    widthWindow body 84 32, widthWindow body 116 256, widthWindow body 372 32, widthWindow body 404 8,
    widthWindow body 412 8, widthWindow body 420 8, widthWindow body 428 8, widthWindow body 436 4,
    widthWindow body 440 32, widthWindow body 472 32, widthWindow body 504 4, widthWindow body 508 4,
    widthWindow body 512 8, widthWindow body 520 8, widthWindow body 528 4, widthWindow body 532 8] =
      typedHead p tx at read
  simp only [typedHead, List.cons.injEq, and_true] at read
  rcases read with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, _, _, h15, h16, _, h18⟩
  dsimp only [payloadModel, typedTails, payloadSchema, SszSchema.toValue, ExecutionPayload.instSszSchema]
  rw [readBytes_of_window _ _ _ _ h0, readBytes_of_window _ _ _ _ h1, readBytes_of_window _ _ _ _ h2,
    readBytes_of_window _ _ _ _ h3, readBytes_of_window _ _ _ _ h4, readBytes_of_window _ _ _ _ h5,
    readUint_of_window _ _ _ _ p.blockNumber.toNat_lt h6,
    readUint_of_window _ _ _ _ p.gasLimit.toNat_lt h7, readUint_of_window _ _ _ _ p.gasUsed.toNat_lt h8,
    readUint_of_window _ _ _ _ p.timestamp.toNat_lt h9, readUint_of_window _ _ _ _ p.baseFeePerGas.toNat_lt h11,
    readBytes_of_window _ _ _ _ h12, readUint_of_window _ _ _ _ p.blobGasUsed.toNat_lt h15,
    readUint_of_window _ _ _ _ p.excessBlobGas.toNat_lt h16, readUint_of_window _ _ _ _ p.slotNumber.toNat_lt h18,
    withdrawalListWire_inverse]
  simp [txParts, List.map_map, Function.comp_def, Bytes.toByteArray_ofByteArray]
  intro withdrawal _
  rfl

private theorem typedHead_offsets (body : Bytes) (p : ExecutionPayload) (tx : Bytes)
    (read : widthWindows body 0 payloadWidths = typedHead p tx)
    (fits : ∀ o ∈ [540, typedStartTx p, typedStartWithdrawals p tx, typedStartBal p tx], o < 2 ^ 32) :
    uintAt body 436 4 = 540 ∧ uintAt body 504 4 = typedStartTx p ∧
      uintAt body 508 4 = typedStartWithdrawals p tx ∧ uintAt body 528 4 = typedStartBal p tx := by
  change [widthWindow body 0 32, widthWindow body 32 20, widthWindow body 52 32,
    widthWindow body 84 32, widthWindow body 116 256, widthWindow body 372 32, widthWindow body 404 8,
    widthWindow body 412 8, widthWindow body 420 8, widthWindow body 428 8, widthWindow body 436 4,
    widthWindow body 440 32, widthWindow body 472 32, widthWindow body 504 4, widthWindow body 508 4,
    widthWindow body 512 8, widthWindow body 520 8, widthWindow body 528 4, widthWindow body 532 8] =
      typedHead p tx at read
  simp only [typedHead, List.cons.injEq, and_true] at read
  rcases read with ⟨_, _, _, _, _, _, _, _, _, _, e, _, _, t, w, _, _, a, _⟩
  exact ⟨uintAt_of_at _ _ _ _ (by decide) e,
    uintAt_of_at _ _ _ _ (fits _ (by simp)) t,
    uintAt_of_at _ _ _ _ (fits _ (by simp)) w,
    uintAt_of_at _ _ _ _ (fits _ (by simp)) a⟩

private theorem readPayload_encode (p : ExecutionPayload)
    (support : Ssz.Serializable payloadSchema.type (payloadSchema.toValue p)) :
    readPayload (Bytes.ofByteArray (Ssz.encode _ _ support)) = some p := by
  let txSupport := (payloadSourceSupport p support).2
  let tx := Bytes.ofByteArray (Ssz.encode _ _ txSupport)
  let body := Bytes.ofByteArray (Ssz.encode _ _ support)
  have layout : body.toList = (typedHead p tx).flatMap Bytes.toList ++
      [Bytes.ofByteArray p.extraData, tx, withdrawalListWire p.withdrawals.toList,
        Bytes.ofByteArray p.blockAccessList].flatMap Bytes.toList :=
    (typedPayloadWire p support).1.trans (typedRows_layout p tx)
  have fit : ∀ o ∈ rowStarts (typedRows p tx), o < 2 ^ 32 := (typedPayloadWire p support).2
  rw [typedRows_starts] at fit
  have head := typedHead_read body p tx layout
  obtain ⟨e, t, w, a⟩ := typedHead_offsets body p tx head fit
  have tails := typedTails_read body p tx layout e t w a
  have txRead : readFrame (typedTails p tx).transactions = .ok (txParts p) :=
    rawProgressive_read_encode (txParts p) txSupport
  have extra : (typedTails p tx).extraData.size ≤ maxExtraDataBytes := (payloadSourceSupport p support).1
  have div : (typedTails p tx).withdrawals.size % 44 = 0 := by
    change (withdrawalListWire p.withdrawals.toList).size % 44 = 0
    rw [withdrawalListWire_size]
    omega
  have model : readModel body = some (payloadSchema.toValue p) := by
    unfold readModel
    apply Option.bind_eq_some_iff.mpr
    refine ⟨typedTails p tx, tails, ?_⟩
    rw [ite_eq_left (And.intro extra div)]
    apply Option.bind_eq_some_iff.mpr
    exact ⟨txParts p, by rw [txRead]; rfl, congrArg some (readPayloadModel_of_layout body p tx head)⟩
  rw [readPayload, model]
  exact (ExecutionPayload.ssz_ofValue_toValue p extra).1

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless.Decoder

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private theorem actual_payload_inverse : PayloadInverse :=
  VariableList.readPayload_encode

private theorem actual_aggregate_inverse : AggregateInverse :=
  ExecutionRequests.decode_encode_actual

end STFSpec.Stateless.Decoder

namespace STFSpec.Stateless.Decoder.Canonicality

open STFSpec.Base STFSpec.Codec STFSpec.Stateless STFSpec.Stateless.Decoder

private theorem deserializeStatelessInput_ok_iff (wire : ByteArray) (a : StatelessInput) :
    deserializeStatelessInput wire = .ok a ↔
      ∃ support : Ssz.Serializable StatelessInput.instSszSchema.type
          (StatelessInput.instSszSchema.toValue a),
        Ssz.CountRecoverable StatelessInput.instSszSchema.type (StatelessInput.instSszSchema.toValue a) ∧
        wire = schemaIdBytes ++ Ssz.encode _ _ support := by
  constructor
  · intro accepted
    obtain ⟨support, recovered, encoded⟩ := production_accepted_canonical wire a accepted
    exact ⟨support, recovered, encoded⟩
  · rintro ⟨support, _, rfl⟩
    rw [production_ok_iff]
    exact full_inverse_from_children a support actual_payload_inverse actual_aggregate_inverse

end STFSpec.Stateless.Decoder.Canonicality

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Stateless

/-- If `readFrame body = .ok rows`, then `4 * rows.length ≤ body.size`. -/
private theorem frame_rows_le_size (body : Bytes) (rows : List Bytes)
    (accepted : readFrame body = .ok rows) : 4 * rows.length ≤ body.size := by
  rcases (readFrame_eq_ok_iff body rows).mp accepted with ⟨_, rfl⟩ | ⟨_, _, upper, _, _⟩
  · simp
  · rw [readFrame_count body rows accepted]
    omega

/-- If `decodeWitnessBody body = .ok w`, then every state row of `w` has at most 1024 bytes,
`4 * w.state.size + 12 ≤ body.size` and `w.state.size < 2 ^ 30`. -/
private theorem decoded_witness_row_budget (body : Bytes) (w : ExecutionWitness)
    (accepted : decodeWitnessBody body = .ok w) :
    (∀ row ∈ w.state.toList, row.size ≤ 1024) ∧
      4 * w.state.size + 12 ≤ body.size ∧ w.state.size < 2 ^ 30 := by
  obtain ⟨fields, decoded, valid, rfl⟩ := (decodeWitness_exact body w).mp accepted
  obtain ⟨_, _, _, _, _, readState, _, _⟩ := (readWitnessLists_layout body fields).mp decoded
  have rows := frame_rows_le_size _ _ readState
  have ⟨stateExtent, _, wholeExtent, endBound, _⟩ := witness_slices_extents body fields decoded
  have count : (witnessOfLists fields).state.size = fields.state.length := by
    change (fields.state.map Bytes.toByteArray).toArray.size = fields.state.length
    simp only [List.size_toArray, List.length_map]
  refine ⟨valid.1, ?_, ?_⟩
  · rw [count]
    omega
  · rw [count]
    omega

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Codec STFSpec.Stateless.Decoder

/-- If `deserializeStatelessInput wire = .ok a`, then `InputFrame.readFrame` splits the body
after the schema identifier into a request slice, a witness slice and a chain id. The two
slices decode, and `a` is the input built from the decoded request, the decoded witness and
the chain id. -/
private theorem admitted_body (wire : ByteArray) (a : StatelessInput)
    (accepted : deserializeStatelessInput wire = .ok a) :
    ∃ requestSlice witnessSlice chainId request witness,
      InputFrame.readFrame
          ((Bytes.ofByteArray wire).extract schemaIdSize (Bytes.ofByteArray wire).size) =
        .ok (requestSlice, witnessSlice, chainId) ∧
      decodeRequest requestSlice = .ok request ∧
      VariableList.decodeWitnessBody witnessSlice = .ok witness ∧
      a = ⟨request, witness, chainId⟩ := by
  obtain ⟨_, _, admitted⟩ :=
    prefix_success wire a ((Canonicality.production_ok_iff wire a).mp accepted)
  cases frame : InputFrame.readFrame
      ((Bytes.ofByteArray wire).extract schemaIdSize (Bytes.ofByteArray wire).size) with
  | error error => simp only [decodeBody, bind, Except.bind, frame, reduceCtorEq] at admitted
  | ok triple =>
    obtain ⟨requestSlice, witnessSlice, chainId⟩ := triple
    cases request : decodeRequest requestSlice with
    | error error =>
      simp only [decodeBody, bind, Except.bind, frame, request, reduceCtorEq] at admitted
    | ok requestValue =>
      cases witness : VariableList.decodeWitnessBody witnessSlice with
      | error error =>
        simp only [decodeBody, bind, Except.bind, frame, request, witness,
          reduceCtorEq] at admitted
      | ok witnessValue =>
        simp only [decodeBody, bind, Except.bind, frame, request, witness, pure, Except.pure,
          Except.ok.injEq] at admitted
        exact ⟨requestSlice, witnessSlice, chainId, requestValue, witnessValue, rfl, request,
          witness, admitted.symm⟩

/-- If `deserializeStatelessInput wire = .ok a`, then every state row of `a.witness` has at
most 1024 bytes, `4 * a.witness.state.size + 30 ≤ wire.size` and
`a.witness.state.size < 2 ^ 30`. -/
private theorem admitted_node_budget (wire : ByteArray) (a : StatelessInput)
    (accepted : deserializeStatelessInput wire = .ok a) :
    (∀ row ∈ a.witness.state.toList, row.size ≤ 1024) ∧
      4 * a.witness.state.size + 30 ≤ wire.size ∧ a.witness.state.size < 2 ^ 30 := by
  let input := Bytes.ofByteArray wire
  let body := input.extract schemaIdSize input.size
  obtain ⟨rq, wi, chain, r, w, frame, -, witness, rfl⟩ := admitted_body wire a accepted
  obtain ⟨_, _, start, upper, _, slice, _⟩ :=
    (InputFrame.readFrame_eq_ok_iff body rq wi chain).mp frame
  have wiSize : wi.size = body.size - InputFrame.witnessStart body := by
    rw [slice, Bytes.size_extract, Nat.min_self]
  have bodySize : body.size = wire.size - 2 := by
    dsimp only [body, input]
    rw [Bytes.size_extract, Nat.min_self, Bytes.size_ofByteArray]
    rfl
  obtain ⟨width, budget, internalCount⟩ :=
    VariableList.decoded_witness_row_budget wi w witness
  change _ ∧ 4 * w.state.size + 30 ≤ wire.size ∧ _
  exact ⟨width, by omega, internalCount⟩

end STFSpec.Stateless

namespace STFSpec.Stateless.Decoder.VariableList

open STFSpec.Base STFSpec.Stateless

/-- If `decodeWitnessBody body = .ok w`, then `w` has at most `maxWitnessHeaders` headers,
and each header has at most `maxBytesPerHeader` bytes. -/
private theorem decoded_witness_header_bounds (body : Bytes) (w : ExecutionWitness)
    (accepted : decodeWitnessBody body = .ok w) :
    w.headers.size ≤ maxWitnessHeaders ∧
      (∀ header ∈ w.headers.toList, header.size ≤ maxBytesPerHeader) := by
  obtain ⟨_, _, valid, rfl⟩ := (decodeWitness_exact body w).mp accepted
  exact valid.2.2

end STFSpec.Stateless.Decoder.VariableList

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Codec STFSpec.Stateless.Decoder

/-- If `deserializeStatelessInput wire = .ok a`, then `a.witness` has at most
`maxWitnessHeaders` headers, and each header has at most `maxBytesPerHeader` bytes. -/
private theorem admitted_header_bounds (wire : ByteArray) (a : StatelessInput)
    (accepted : deserializeStatelessInput wire = .ok a) :
    a.witness.headers.size ≤ maxWitnessHeaders ∧
      (∀ header ∈ a.witness.headers.toList, header.size ≤ maxBytesPerHeader) := by
  obtain ⟨_, witnessSlice, _, _, witnessValue, -, -, witness, rfl⟩ :=
    admitted_body wire a accepted
  exact VariableList.decoded_witness_header_bounds witnessSlice witnessValue witness

end STFSpec.Stateless

namespace STFSpec.Stateless.Decoder.InputModel

open STFSpec.Stateless STFSpec.Base STFSpec.Codec

/-- If a new-payload request is serializable, so are its payload, versioned hashes, parent
beacon block root and execution requests fields. -/
private theorem request_children_serializable (q : NewPayloadRequest)
    (h : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue q)) :
    Ssz.Serializable ExecutionPayload.instSszSchema.type
      (ExecutionPayload.instSszSchema.toValue q.executionPayload) ∧
    Ssz.Serializable (.progressiveList (.byteVector 32))
      (.list (q.versionedHashes.toList.map (fun h ↦ .bytes h.toBytes.toByteArray))) ∧
    Ssz.Serializable (.byteVector 32) (.bytes q.parentBeaconBlockRoot.toBytes.toByteArray) ∧
    Ssz.Serializable ExecutionRequests.instSszSchema.type
      (ExecutionRequests.instSszSchema.toValue q.executionRequests) := by
  have hs := ((Ssz.serializable_iff _ _).mp h).2.1
  refine ⟨hs (ExecutionPayload.instSszSchema.type,
      ExecutionPayload.instSszSchema.toValue q.executionPayload) ?_,
    hs (.progressiveList (.byteVector 32), .list (q.versionedHashes.toList.map
      (fun h ↦ .bytes h.toBytes.toByteArray))) ?_,
    hs (.byteVector 32, .bytes q.parentBeaconBlockRoot.toBytes.toByteArray) ?_,
    hs (ExecutionRequests.instSszSchema.type,
      ExecutionRequests.instSszSchema.toValue q.executionRequests) ?_⟩ <;>
    simp

/-- If an execution payload is serializable, so are its transactions, withdrawals, extra
data and block access list fields. -/
private theorem payload_children_serializable (p : ExecutionPayload)
    (h : Ssz.Serializable ExecutionPayload.instSszSchema.type
      (ExecutionPayload.instSszSchema.toValue p)) :
    Ssz.Serializable (.progressiveList .progressiveByteList)
      (.list (p.transactions.toList.map SszValue.bytes)) ∧
    Ssz.Serializable (.progressiveList STFSpec.Block.Withdrawal.instSszSchema.type)
      (.list (p.withdrawals.toList.map STFSpec.Block.Withdrawal.instSszSchema.toValue)) ∧
    Ssz.Serializable (.byteList maxExtraDataBytes) (.bytes p.extraData) ∧
    Ssz.Serializable .progressiveByteList (.bytes p.blockAccessList) := by
  have hs := ((Ssz.serializable_iff _ _).mp h).2.1
  refine ⟨hs (.progressiveList .progressiveByteList,
      .list (p.transactions.toList.map SszValue.bytes)) ?_,
    hs (.progressiveList STFSpec.Block.Withdrawal.instSszSchema.type,
      .list (p.withdrawals.toList.map STFSpec.Block.Withdrawal.instSszSchema.toValue)) ?_,
    hs (.byteList maxExtraDataBytes, .bytes p.extraData) ?_,
    hs (.progressiveByteList, .bytes p.blockAccessList) ?_⟩ <;>
    simp

/-- The element counts of the eight lists in a new-payload request: versioned hashes,
transactions, withdrawals and the five execution request lists. -/
private def requestCounts (q : NewPayloadRequest) : List Nat :=
  [q.versionedHashes.size, q.executionPayload.transactions.size,
   q.executionPayload.withdrawals.size, q.executionRequests.deposits.size,
   q.executionRequests.withdrawals.size, q.executionRequests.consolidations.size,
   q.executionRequests.builderDeposits.size, q.executionRequests.builderExits.size]

/-- Each list count of a request is at most its `requestSize`. -/
private theorem counts_le_requestSize (q : NewPayloadRequest) :
    ∀ n ∈ requestCounts q, n ≤ requestSize q := by
  intro n hn
  simp only [requestCounts, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [requestSize, payloadSize, transactionSize, requestsSize] <;> omega

/-- If `b` is a member of `bs`, then its size is at most the sum of the sizes in `bs`. -/
private theorem member_size_le_sum (bs : List ByteArray) (b : ByteArray)
    (hb : b ∈ bs) : b.size ≤ (bs.map ByteArray.size).sum := by
  induction bs with
  | nil => simp at hb
  | cons c bs ih =>
    simp only [List.mem_cons] at hb
    simp only [List.map_cons, List.sum_cons]
    rcases hb with rfl | hb
    · omega
    · have hm := ih hb
      omega

/-- If `b` is a transaction of the request's payload, then its size is at most
`requestSize`. -/
private theorem transaction_le_requestSize (q : NewPayloadRequest)
    (b : ByteArray) (hb : b ∈ q.executionPayload.transactions.toList) :
    b.size ≤ requestSize q := by
  have hm := member_size_le_sum q.executionPayload.transactions.toList b hb
  dsimp only [requestSize, payloadSize, transactionSize, requestsSize]
  omega

/-- The block access list of the request's payload has size at most `requestSize`. -/
private theorem blockAccessList_le_requestSize (q : NewPayloadRequest) :
    q.executionPayload.blockAccessList.size ≤ requestSize q := by
  dsimp only [requestSize, payloadSize]
  omega

/-- If the request is serializable, each of its list counts is at most the size of its SSZ
encoding. -/
private theorem counts_le_request_encoded_size (q : NewPayloadRequest)
    (h : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue q)) :
    ∀ n ∈ requestCounts q, n ≤ (Ssz.encode _ _ h).size := by
  rw [request_encoded_size q h]
  exact counts_le_requestSize q

/-- If the request is serializable and `b` is a transaction of its payload, then the size
of `b` is at most the size of the request's SSZ encoding. -/
private theorem transaction_le_request_encoded_size (q : NewPayloadRequest)
    (h : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue q))
    (b : ByteArray) (hb : b ∈ q.executionPayload.transactions.toList) :
    b.size ≤ (Ssz.encode _ _ h).size := by
  rw [request_encoded_size q h]
  exact transaction_le_requestSize q b hb

/-- If the request is serializable, its block access list has size at most the size of its
SSZ encoding. -/
private theorem blockAccessList_le_request_encoded_size (q : NewPayloadRequest)
    (h : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue q)) :
    q.executionPayload.blockAccessList.size ≤ (Ssz.encode _ _ h).size := by
  rw [request_encoded_size q h]
  exact blockAccessList_le_requestSize q

/-- A fixed byte string of length `n` is rootable as an `n`-byte vector. -/
private theorem bytes_rootable {n : Nat} (bytes : FixedBytes n) :
    Ssz.Rootable (.byteVector n) (.bytes bytes.toBytes.toByteArray) := by
  rw [Ssz.rootable_iff]
  exact (Bytes.size_toByteArray _).trans (FixedBytes.size_toBytes bytes)

/-- An address is rootable as a 20-byte vector. -/
private theorem address_rootable (address : Address) :
    Ssz.Rootable (.byteVector 20) (.bytes address.toBytes.toByteArray) := by
  rw [Ssz.rootable_iff]
  exact (Bytes.size_toByteArray _).trans (Address.size_toBytes address)

/-- A `U64` value is rootable as an 8-byte unsigned integer. -/
private theorem uint_rootable (word : U64) :
    Ssz.Rootable (.uint 8) (.uint word.toNat) := by
  rw [Ssz.rootable_iff]
  exact ⟨by decide, word.toNat_lt⟩

/-- Every deposit request is rootable under its SSZ schema. -/
private theorem deposit_rootable (a : DepositRequest) :
    Ssz.Rootable DepositRequest.instSszSchema.type
      (DepositRequest.instSszSchema.toValue a) := by
  dsimp only [SszSchema.type, SszSchema.toValue, DepositRequest.instSszSchema]
  rw [Ssz.rootable_iff]
  simp [bytes_rootable, uint_rootable]

/-- Every withdrawal request is rootable under its SSZ schema. -/
private theorem withdrawal_rootable (a : WithdrawalRequest) :
    Ssz.Rootable WithdrawalRequest.instSszSchema.type
      (WithdrawalRequest.instSszSchema.toValue a) := by
  dsimp only [SszSchema.type, SszSchema.toValue, WithdrawalRequest.instSszSchema]
  rw [Ssz.rootable_iff]
  simp [bytes_rootable, address_rootable, uint_rootable]

/-- Every consolidation request is rootable under its SSZ schema. -/
private theorem consolidation_rootable (a : ConsolidationRequest) :
    Ssz.Rootable ConsolidationRequest.instSszSchema.type
      (ConsolidationRequest.instSszSchema.toValue a) := by
  dsimp only [SszSchema.type, SszSchema.toValue, ConsolidationRequest.instSszSchema]
  rw [Ssz.rootable_iff]
  simp [bytes_rootable, address_rootable]

/-- Every builder deposit request is rootable under its SSZ schema. -/
private theorem builder_deposit_rootable (a : BuilderDepositRequest) :
    Ssz.Rootable BuilderDepositRequest.instSszSchema.type
      (BuilderDepositRequest.instSszSchema.toValue a) := by
  dsimp only [SszSchema.type, SszSchema.toValue, BuilderDepositRequest.instSszSchema]
  rw [Ssz.rootable_iff]
  simp [bytes_rootable, uint_rootable]

/-- Every builder exit request is rootable under its SSZ schema. -/
private theorem builder_exit_rootable (a : BuilderExitRequest) :
    Ssz.Rootable BuilderExitRequest.instSszSchema.type
      (BuilderExitRequest.instSszSchema.toValue a) := by
  dsimp only [SszSchema.type, SszSchema.toValue, BuilderExitRequest.instSszSchema]
  rw [Ssz.rootable_iff]
  simp [bytes_rootable, address_rootable]

/-- If `s` has container shape `fields` and every value of `s` is rootable, then a
progressive list of `s` values is rootable exactly when it has fewer than `2 ^ 256`
elements. -/
private theorem array_rootable_iff {α : Type} (s : SszSchema α) (fields : List SszType)
    (shape : s.type = .container fields)
    (support : ∀ a, Ssz.Rootable s.type (s.toValue a)) (xs : Array α) :
    Ssz.Rootable (.progressiveList s.type) (.list (xs.toList.map s.toValue)) ↔
      xs.size < 2 ^ 256 := by
  rw [Ssz.rootable_iff]
  have members : ∀ v ∈ xs.toList.map s.toValue, Ssz.Rootable s.type v := by
    intro v member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
    exact support a
  simp only [List.length_map, Array.length_toList]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, members, by simp only [shape]⟩

/-- Execution requests are rootable exactly when each of the five request lists has fewer
than `2 ^ 256` elements. -/
private theorem requests_rootable_iff (r : ExecutionRequests) :
    Ssz.Rootable ExecutionRequests.instSszSchema.type
        (ExecutionRequests.instSszSchema.toValue r) ↔
      r.deposits.size < 2 ^ 256 ∧ r.withdrawals.size < 2 ^ 256 ∧
        r.consolidations.size < 2 ^ 256 ∧ r.builderDeposits.size < 2 ^ 256 ∧
        r.builderExits.size < 2 ^ 256 := by
  change Ssz.Rootable (.progressiveContainer [true, true, true, true, true]
      [.progressiveList DepositRequest.instSszSchema.type,
        .progressiveList WithdrawalRequest.instSszSchema.type,
        .progressiveList ConsolidationRequest.instSszSchema.type,
        .progressiveList BuilderDepositRequest.instSszSchema.type,
        .progressiveList BuilderExitRequest.instSszSchema.type])
      (.container [.list (r.deposits.toList.map DepositRequest.instSszSchema.toValue),
        .list (r.withdrawals.toList.map WithdrawalRequest.instSszSchema.toValue),
        .list (r.consolidations.toList.map ConsolidationRequest.instSszSchema.toValue),
        .list (r.builderDeposits.toList.map BuilderDepositRequest.instSszSchema.toValue),
        .list (r.builderExits.toList.map BuilderExitRequest.instSszSchema.toValue)]) ↔ _
  rw [Ssz.rootable_iff]
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.length_cons, List.length_nil,
    List.filter_cons, id_eq, ite_true, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, forall_eq_or_imp, false_implies, implies_true, and_true,
    true_and]
  rw [array_rootable_iff DepositRequest.instSszSchema _ rfl deposit_rootable,
      array_rootable_iff WithdrawalRequest.instSszSchema _ rfl withdrawal_rootable,
      array_rootable_iff ConsolidationRequest.instSszSchema _ rfl consolidation_rootable,
      array_rootable_iff BuilderDepositRequest.instSszSchema _ rfl builder_deposit_rootable,
      array_rootable_iff BuilderExitRequest.instSszSchema _ rfl builder_exit_rootable]
  simp

/-- A hash is rootable as a 32-byte vector. -/
private theorem hash_rootable (hash : Hash32) :
    Ssz.Rootable (.byteVector 32) (.bytes hash.toBytes.toByteArray) := by
  rw [Ssz.rootable_iff]
  exact (Bytes.size_toByteArray _).trans (Hash32.size_toBytes hash)

/-- A `U256` value is rootable as a 32-byte unsigned integer. -/
private theorem fee_rootable (fee : U256) :
    Ssz.Rootable (.uint 32) (.uint fee.toNat) := by
  rw [Ssz.rootable_iff]
  exact ⟨by decide, fee.toNat_lt⟩

/-- Every payload withdrawal is rootable under its SSZ schema. -/
private theorem withdrawal_record_rootable (a : STFSpec.Block.Withdrawal) :
    Ssz.Rootable STFSpec.Block.Withdrawal.instSszSchema.type
      (STFSpec.Block.Withdrawal.instSszSchema.toValue a) := by
  dsimp only [SszSchema.type, SszSchema.toValue, STFSpec.Block.Withdrawal.instSszSchema]
  rw [Ssz.rootable_iff]
  simp [address_rootable, uint_rootable]

/-- A byte string is rootable as a progressive byte list exactly when it has fewer than
`2 ^ 256` bytes. -/
private theorem raw_bytes_rootable_iff (bs : ByteArray) :
    Ssz.Rootable .progressiveByteList (.bytes bs) ↔ bs.size < 2 ^ 256 := Ssz.rootable_iff _ _

/-- Extra data is rootable exactly when it has at most `maxExtraDataBytes` bytes. -/
private theorem extra_rootable_iff (bs : ByteArray) :
    Ssz.Rootable (.byteList maxExtraDataBytes) (.bytes bs) ↔ bs.size ≤ maxExtraDataBytes := by
  rw [Ssz.rootable_iff]
  exact ⟨And.left, fun h ↦ ⟨h, Nat.lt_of_le_of_lt h (by decide)⟩⟩

/-- A transaction list is rootable exactly when it has fewer than `2 ^ 256` transactions
and each transaction has fewer than `2 ^ 256` bytes. -/
private theorem transactions_rootable_iff (xs : Array ByteArray) :
    Ssz.Rootable (.progressiveList .progressiveByteList)
        (.list (xs.toList.map SszValue.bytes)) ↔
      xs.size < 2 ^ 256 ∧ ∀ x ∈ xs.toList, x.size < 2 ^ 256 := by
  rw [Ssz.rootable_iff]
  simp [raw_bytes_rootable_iff]

/-- A versioned hash list is rootable exactly when it has fewer than `2 ^ 256` hashes. -/
private theorem versionedHashes_rootable_iff (xs : Array VersionedHash) :
    Ssz.Rootable (.progressiveList (.byteVector 32))
      (.list (xs.toList.map (fun h ↦ .bytes h.toBytes.toByteArray))) ↔ xs.size < 2 ^ 256 := by
  rw [Ssz.rootable_iff]
  simp [hash_rootable]

/-- The size bounds under which an execution payload is rootable: extra data within
`maxExtraDataBytes`, fewer than `2 ^ 256` transactions, each of fewer than `2 ^ 256`
bytes, fewer than `2 ^ 256` withdrawals and a block access list of fewer than `2 ^ 256`
bytes. -/
private def PayloadRootBounds (p : ExecutionPayload) : Prop :=
  p.extraData.size ≤ maxExtraDataBytes ∧
  p.transactions.size < 2 ^ 256 ∧ (∀ b ∈ p.transactions.toList, b.size < 2 ^ 256) ∧
  p.withdrawals.size < 2 ^ 256 ∧ p.blockAccessList.size < 2 ^ 256

/-- An execution payload is rootable exactly when it meets `PayloadRootBounds`. -/
private theorem payload_rootable_iff (p : ExecutionPayload) :
    Ssz.Rootable ExecutionPayload.instSszSchema.type
        (ExecutionPayload.instSszSchema.toValue p) ↔
      PayloadRootBounds p := by
  have withdrawals := array_rootable_iff STFSpec.Block.Withdrawal.instSszSchema _
    rfl withdrawal_record_rootable p.withdrawals
  dsimp only [SszSchema.type, SszSchema.toValue, STFSpec.Block.Withdrawal.instSszSchema]
    at withdrawals
  dsimp only [SszSchema.type, SszSchema.toValue, ExecutionPayload.instSszSchema]
  rw [Ssz.rootable_iff]
  simp [PayloadRootBounds, List.replicate_succ, hash_rootable, address_rootable, bytes_rootable,
    uint_rootable, fee_rootable, extra_rootable_iff, transactions_rootable_iff, withdrawals,
    raw_bytes_rootable_iff, and_assoc]

/-- The size bounds under which execution requests are rootable: each of the five request
lists has fewer than `2 ^ 256` elements. -/
private def RequestRootBounds (r : ExecutionRequests) : Prop :=
  r.deposits.size < 2 ^ 256 ∧ r.withdrawals.size < 2 ^ 256 ∧ r.consolidations.size < 2 ^ 256 ∧
  r.builderDeposits.size < 2 ^ 256 ∧ r.builderExits.size < 2 ^ 256

/-- A new-payload request is rootable exactly when its payload meets `PayloadRootBounds`,
it has fewer than `2 ^ 256` versioned hashes and its execution requests meet
`RequestRootBounds`. -/
private theorem newPayload_rootable_iff (r : NewPayloadRequest) :
    Ssz.Rootable NewPayloadRequest.instSszSchema.type
        (NewPayloadRequest.instSszSchema.toValue r) ↔
      PayloadRootBounds r.executionPayload ∧ r.versionedHashes.size < 2 ^ 256 ∧
        RequestRootBounds r.executionRequests := by
  change Ssz.Rootable (.container [ExecutionPayload.instSszSchema.type,
      .progressiveList (.byteVector 32), .byteVector 32,
      ExecutionRequests.instSszSchema.type])
    (.container [ExecutionPayload.instSszSchema.toValue r.executionPayload,
      .list (r.versionedHashes.toList.map (fun h ↦ .bytes h.toBytes.toByteArray)),
      .bytes r.parentBeaconBlockRoot.toBytes.toByteArray,
      ExecutionRequests.instSszSchema.toValue r.executionRequests]) ↔ _
  rw [Ssz.rootable_iff]
  simp [payload_rootable_iff, versionedHashes_rootable_iff, hash_rootable, requests_rootable_iff,
    RequestRootBounds]

/-- If the request is serializable and its SSZ encoding has fewer than `2 ^ 256` bytes,
then the request is rootable. -/
private theorem request_rootable_of_supported_encoding (q : NewPayloadRequest)
    (support : Ssz.Serializable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue q))
    (length : (Ssz.encode _ _ support).size < 2 ^ 256) :
    Ssz.Rootable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue q) := by
  have payload := (request_children_serializable q support).1
  have extra := (payload_children_serializable q.executionPayload payload).2.2.1
  have counts : ∀ n ∈ requestCounts q, n < 2 ^ 256 := fun n member ↦
    Nat.lt_of_le_of_lt (counts_le_request_encoded_size q support n member) length
  have transactions : ∀ b ∈ q.executionPayload.transactions.toList, b.size < 2 ^ 256 :=
    fun b member ↦
      Nat.lt_of_le_of_lt (transaction_le_request_encoded_size q support b member) length
  have bal := Nat.lt_of_le_of_lt (blockAccessList_le_request_encoded_size q support) length
  apply (newPayload_rootable_iff q).mpr
  exact ⟨⟨(Ssz.serializable_iff _ _).mp extra,
      counts _ (by simp [requestCounts]), transactions, counts _ (by simp [requestCounts]), bal⟩,
    counts _ (by simp [requestCounts]),
    ⟨counts _ (by simp [requestCounts]), counts _ (by simp [requestCounts]),
      counts _ (by simp [requestCounts]), counts _ (by simp [requestCounts]),
      counts _ (by simp [requestCounts])⟩⟩

/-- The actual outer offset bounds every count in the request and every
progressively packed byte string that can be hashed at R3. -/
private theorem input_request_progressiveBounds (a : StatelessInput)
    (support : Ssz.Serializable actual.type (actual.toValue a)) :
    let q := a.newPayloadRequest
    (∀ n ∈ requestCounts q, n < 2 ^ 32) ∧
      (∀ b ∈ q.executionPayload.transactions.toList, b.size < 2 ^ 32) ∧
      q.executionPayload.blockAccessList.size < 2 ^ 32 := by
  let q := a.newPayloadRequest
  have request := input_request_serializable a support
  have encoded : (Ssz.encode _ _ request).size < 2 ^ 32 :=
    Nat.lt_of_add_left_lt (input_request_encoded_bound a support request)
  refine ⟨?_, ?_, ?_⟩
  · intro count member
    exact Nat.lt_of_le_of_lt (counts_le_request_encoded_size q request count member) encoded
  · intro bytes member
    exact Nat.lt_of_le_of_lt (transaction_le_request_encoded_size q request bytes member) encoded
  · exact Nat.lt_of_le_of_lt (blockAccessList_le_request_encoded_size q request) encoded

/-- If a stateless input is serializable, its new-payload request is rootable. -/
private theorem input_request_rootable_of_serializable (a : StatelessInput)
    (support : Ssz.Serializable actual.type (actual.toValue a)) :
    Ssz.Rootable NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest) := by
  have request := input_request_serializable a support
  apply request_rootable_of_supported_encoding a.newPayloadRequest request
  have bound := input_request_encoded_bound a support request
  exact Nat.lt_trans (Nat.lt_of_add_left_lt bound) (by decide)

end STFSpec.Stateless.Decoder.InputModel

namespace STFSpec.Stateless.Decoder.Canonicality

open STFSpec.Stateless STFSpec.Base STFSpec.Codec
open STFSpec.Stateless.Decoder.InputModel

/-- The input's new-payload request is rootable, so the caller can compute its root. -/
private abbrev RequestRootDomain (a : StatelessInput) : Prop :=
  Ssz.Rootable NewPayloadRequest.instSszSchema.type
    (NewPayloadRequest.instSszSchema.toValue a.newPayloadRequest)

/-- If `deserializeStatelessInput wire = .ok a`, then the new-payload request of `a` is
rootable. -/
private theorem accepted_request_rootable (wire : ByteArray) (a : StatelessInput)
    (accepted : deserializeStatelessInput wire = .ok a) : RequestRootDomain a := by
  obtain ⟨supported, _, _⟩ := production_accepted_canonical wire a accepted
  exact input_request_rootable_of_serializable a supported

/-- The tight source bounds follow from byte admission and the exact encoded
request in the admitted wire. -/
private theorem accepted_request_progressiveBounds (wire : ByteArray) (a : StatelessInput)
    (accepted : deserializeStatelessInput wire = .ok a) :
    let q := a.newPayloadRequest
    (∀ n ∈ requestCounts q, n < 2 ^ 32) ∧
      (∀ b ∈ q.executionPayload.transactions.toList, b.size < 2 ^ 32) ∧
      q.executionPayload.blockAccessList.size < 2 ^ 32 := by
  obtain ⟨support, _, _⟩ := production_accepted_canonical wire a accepted
  exact input_request_progressiveBounds a support

/-- Run `deserializeStatelessInput`. On success, attach the rootability certificate of the
decoded request. On failure, return the original error. -/
private def admitRootableInput (wire : ByteArray) :
    Except DecodeError { input : StatelessInput //
      Ssz.Rootable NewPayloadRequest.instSszSchema.type
        (NewPayloadRequest.instSszSchema.toValue input.newPayloadRequest) } :=
  match accepted : deserializeStatelessInput wire with
  | .error problem => .error problem
  | .ok input => .ok ⟨input, accepted_request_rootable wire input accepted⟩

/-- If `deserializeStatelessInput wire = .error problem`, then the admitted decode returns
the same `problem`. -/
private theorem admitRootableInput_error (wire : ByteArray) (problem : DecodeError)
    (rejected : deserializeStatelessInput wire = .error problem) :
    admitRootableInput wire = .error problem := by
  unfold admitRootableInput
  split
  · rename_i actual seen
    have same := Except.error.inj (seen.symm.trans rejected)
    cases same
    rfl
  · rename_i input seen
    rw [rejected] at seen
    cases seen

/-- If `deserializeStatelessInput wire = .ok input`, then the admitted decode returns
`input` with its rootability certificate. -/
private theorem admitRootableInput_ok (wire : ByteArray) (input : StatelessInput)
    (accepted : deserializeStatelessInput wire = .ok input) :
    admitRootableInput wire = .ok ⟨input, accepted_request_rootable wire input accepted⟩ := by
  unfold admitRootableInput
  split
  · rename_i problem seen
    rw [accepted] at seen
    cases seen
  · rename_i actual seen
    have same := Except.ok.inj (seen.symm.trans accepted)
    cases same
    rfl

end STFSpec.Stateless.Decoder.Canonicality

namespace STFSpec.Stateless
open STFSpec.Base STFSpec.Codec
open STFSpec.Stateless.Decoder.Canonicality

/-- Decode the wire and retain the request-root domain of the decoded input.
The byte check follows `src/ethereum/forks/amsterdam/stateless_guest.py:26–38`
at the pin. The caller computes the request root. -/
def decodeAdmittedInput (wire : ByteArray) :
    Except DecodeError { input : StatelessInput //
      Ssz.Rootable NewPayloadRequest.instSszSchema.type
        (NewPayloadRequest.instSszSchema.toValue input.newPayloadRequest) } :=
  admitRootableInput wire

/-- The public admitted decoder unfolds to `admitRootableInput`. -/
private theorem decodeAdmittedInput_eq (wire : ByteArray) :
    decodeAdmittedInput wire = admitRootableInput wire := rfl

/-- Projecting the admitted result gives the existing raw decode, including
the original typed error on rejection. -/
theorem decodeAdmittedInput_project (wire : ByteArray) :
    (decodeAdmittedInput wire).map Subtype.val = deserializeStatelessInput wire := by
  rw [decodeAdmittedInput_eq]
  cases observed : deserializeStatelessInput wire with
  | error problem =>
    rw [admitRootableInput_error wire problem observed]
    rfl
  | ok input =>
    rw [admitRootableInput_ok wire input observed]
    rfl

end STFSpec.Stateless

namespace STFSpec.Stateless.Decoder.GenericAdmission

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

/-- The SSZ schema of the selected stateless input. -/
private abbrev schema := StatelessInput.instSszSchema

/-- The canonical success domain of the selected input decoder. -/
private abbrev canonical :=
  STFSpec.Stateless.Decoder.Canonicality.deserializeStatelessInput_ok_iff

/-- Byte arrays that are equal after a common prefix have equal suffixes. -/
private theorem cancelPrefix (prefixBytes left right : ByteArray)
    (same : prefixBytes ++ left = prefixBytes ++ right) : left = right := by
  have observed := congrArg (fun bytes : ByteArray ↦ bytes.data.toList) same
  simp only [ByteArray.data_append, Array.toList_append] at observed
  exact ByteArray.ext (Array.ext' (List.append_cancel_left observed))

/-- The selected decoder admits an input exactly when the wire is the schema prefix followed
by a body that the generic decoder reads as the input's SSZ value. -/
private theorem selectedAdmitsIffGenericModel (wire : ByteArray) (input : StatelessInput) :
    deserializeStatelessInput wire = .ok input ↔
      ∃ body, wire = schemaIdBytes ++ body ∧
        Ssz.decode schema.type body = .ok (schema.toValue input) := by
  constructor
  · intro accepted
    obtain ⟨supports, counts, recognized⟩ := (canonical wire input).mp accepted
    exact ⟨Ssz.encode _ _ supports, recognized, Ssz.decode_encode _ _ supports counts⟩
  · rintro ⟨body, tagged, decoded⟩
    obtain ⟨supports, counts, encoded⟩ :=
      (Ssz.decode_eq_ok_iff schema.type body (schema.toValue input)).mp decoded
    exact (canonical wire input).mpr
      ⟨supports, counts, tagged.trans (congrArg (schemaIdBytes ++ ·) encoded.symm)⟩

/-- A serializable SSZ value is well typed at its type. -/
private theorem serializableWellTyped (ty : SszType) (value : SszValue)
    (supported : Ssz.Serializable ty value) : SszValue.WellTyped ty value := by
  cases ty <;> cases value_eq : value <;>
    (try rw [value_eq] at supported) <;>
    rw [Ssz.serializable_iff] at supported <;> rw [SszValue.wellTyped_iff] <;>
    dsimp only at supported ⊢
  all_goals try first | contradiction | exact True.intro | exact supported | exact supported.2
  case list.list element _ children =>
    exact ⟨supported.1, fun child member ↦
      serializableWellTyped element child (supported.2.1 child member)⟩
  case progressiveList.list element children =>
    exact fun child member ↦ serializableWellTyped element child (supported.1 child member)
  case container.container fields children =>
    exact ⟨supported.1, fun pair member ↦
      serializableWellTyped pair.1 pair.2 (supported.2.1 pair member)⟩
  case progressiveContainer.container _ fields children =>
    exact ⟨supported.1, fun pair member ↦
      serializableWellTyped pair.1 pair.2 (supported.2.1 pair member)⟩
termination_by sizeOf value
decreasing_by
  all_goals
    simp_wf
    rw [value_eq]
    first
    | have smaller := List.sizeOf_lt_of_mem (List.of_mem_zip member).2
      try simp only [SszValue.container.sizeOf_spec]
      omega
    | have smaller := List.sizeOf_lt_of_mem member
      try simp only [SszValue.list.sizeOf_spec]
      omega

mutual
  /-- All list element widths in the schema are variable or positive. -/
  private def countWidths : SszType → Bool
    | .list element _ | .progressiveList element =>
      decide (element.fixedSize? ≠ some 0) && countWidths element
    | .container fields | .progressiveContainer _ fields => countFields fields
    | _ => true
  /-- All list element widths in each field schema are variable or positive. -/
  private def countFields : List SszType → Bool
    | [] => true
    | field :: fields => countWidths field && countFields fields
end

/-- The field check holds exactly when the width check holds for every field. -/
private theorem countFields_all (fields : List SszType) :
    countFields fields = true ↔ ∀ field ∈ fields, countWidths field = true := by
  induction fields with
  | nil => simp [countFields]
  | cons field fields ih => simp [countFields, ih, Bool.and_eq_true]

/-- A well-typed value of a schema that passes the width check has recoverable list counts. -/
private theorem counts_of_widths (type : SszType) (value : SszValue)
    (widths : countWidths type = true) (typed : SszValue.WellTyped type value) :
    Ssz.CountRecoverable type value := by
  cases type <;> cases value_eq : value <;>
    (try rw [value_eq] at typed) <;>
    rw [SszValue.wellTyped_iff] at typed <;> rw [Ssz.countRecoverable_iff] <;>
    dsimp only at typed ⊢
  all_goals try first | contradiction | exact True.intro
  case list.list elem limit xs =>
    simp only [countWidths, Bool.and_eq_true, decide_eq_true_eq] at widths
    exact ⟨widths.1, fun x member ↦ counts_of_widths elem x widths.2 (typed.2 x member)⟩
  case progressiveList.list elem xs =>
    simp only [countWidths, Bool.and_eq_true, decide_eq_true_eq] at widths
    exact ⟨widths.1, fun x member ↦ counts_of_widths elem x widths.2 (typed x member)⟩
  case container.container fields xs =>
    refine ⟨typed.1, ?_⟩
    intro pair member
    have width := (countFields_all fields).mp widths pair.1 (List.of_mem_zip member).1
    exact counts_of_widths pair.1 pair.2 width (typed.2 pair member)
  case progressiveContainer.container active fields xs =>
    refine ⟨typed.1, ?_⟩
    intro pair member
    have width := (countFields_all fields).mp widths pair.1 (List.of_mem_zip member).1
    exact counts_of_widths pair.1 pair.2 width (typed.2 pair member)
termination_by sizeOf value
decreasing_by
  all_goals
    simp_wf
    rw [value_eq]
    first
    | have smaller := List.sizeOf_lt_of_mem (List.of_mem_zip member).2
      try simp only [SszValue.container.sizeOf_spec]
      omega
    | have smaller := List.sizeOf_lt_of_mem member
      try simp only [SszValue.list.sizeOf_spec]
      omega

/-- Every serializable value of the selected schema has recoverable list counts. -/
private theorem statelessCounts (value : SszValue)
    (supported : Ssz.Serializable schema.type value) :
    Ssz.CountRecoverable schema.type value :=
  counts_of_widths schema.type value (by decide)
    (serializableWellTyped schema.type value supported)

/-- A schema prefix, a generic decode of the body and a typed reconstruction of `input` give
selected admission of `input`. -/
private theorem selectedAdmitsOfGenericTypedAdapter (wire body : ByteArray) (raw : SszValue)
    (input : StatelessInput) (tagged : wire = schemaIdBytes ++ body)
    (decoded : Ssz.decode schema.type body = .ok raw)
    (projected : schema.ofValue? raw = some input) :
    deserializeStatelessInput wire = .ok input := by
  obtain ⟨supports, _, _⟩ := (Ssz.decode_eq_ok_iff _ _ _).mp decoded
  have typed := serializableWellTyped schema.type raw supports
  have exactValue := (StatelessInput.ssz_toValue_ofValue raw input ⟨typed, projected⟩).2
  rw [← exactValue] at decoded
  exact (selectedAdmitsIffGenericModel wire input).mpr ⟨body, tagged, decoded⟩

/-- The selected decoder admits the typed reconstruction of an exactly encoded tagged body. -/
private theorem canonicalRawProjectionAdmitted (wire body : ByteArray) (raw : SszValue)
    (projected : StatelessInput)
    (tagged : wire = schemaIdBytes ++ body)
    (supported : Ssz.Serializable schema.type raw)
    (encoding : Ssz.encode schema.type raw supported = body)
    (selected : schema.ofValue? raw = some projected) :
    deserializeStatelessInput wire = .ok projected := by
  have decoded := (Ssz.decode_eq_ok_iff schema.type body raw).mpr
    ⟨supported, statelessCounts raw supported, encoding⟩
  exact selectedAdmitsOfGenericTypedAdapter wire body raw projected tagged decoded selected

/-- The well-typed SSZ value of a stateless input satisfies the schema validity predicate. -/
private theorem actualInputValid (input : StatelessInput)
    (typed : SszValue.WellTyped schema.type (schema.toValue input)) : schema.valid input := by
  have fields := (SszValue.wellTyped_iff schema.type (schema.toValue input)).mp typed
  have request : SszValue.WellTyped NewPayloadRequest.instSszSchema.type
      (NewPayloadRequest.instSszSchema.toValue input.newPayloadRequest) :=
    fields.2 (NewPayloadRequest.instSszSchema.type,
      NewPayloadRequest.instSszSchema.toValue input.newPayloadRequest) (by simp)
  have witness : SszValue.WellTyped ExecutionWitness.instSszSchema.type
      (ExecutionWitness.instSszSchema.toValue input.witness) :=
    fields.2 (ExecutionWitness.instSszSchema.type,
      ExecutionWitness.instSszSchema.toValue input.witness) (by simp)
  have requestFields := (SszValue.wellTyped_iff NewPayloadRequest.instSszSchema.type
    (NewPayloadRequest.instSszSchema.toValue input.newPayloadRequest)).mp request
  have payload : SszValue.WellTyped ExecutionPayload.instSszSchema.type
      (ExecutionPayload.instSszSchema.toValue input.newPayloadRequest.executionPayload) :=
    requestFields.2 (ExecutionPayload.instSszSchema.type,
      ExecutionPayload.instSszSchema.toValue input.newPayloadRequest.executionPayload)
      (by simp)
  have payloadFields := (SszValue.wellTyped_iff ExecutionPayload.instSszSchema.type
    (ExecutionPayload.instSszSchema.toValue input.newPayloadRequest.executionPayload)).mp payload
  have extra := payloadFields.2
    (.byteList maxExtraDataBytes, .bytes input.newPayloadRequest.executionPayload.extraData)
    (by simp)
  have witnessValid : ExecutionWitness.instSszSchema.valid input.witness := by
    dsimp only [SszSchema.type, SszSchema.toValue, SszSchema.valid,
      ExecutionWitness.instSszSchema] at witness ⊢
    simpa [SszValue.wellTyped_iff (.container _) (.container _),
      SszValue.wellTyped_iff (.progressiveList _) (.list _),
      SszValue.wellTyped_iff (.list _ _) (.list _),
      SszValue.wellTyped_iff (.byteList _) (.bytes _), Array.length_toList] using witness
  exact ⟨⟨(SszValue.wellTyped_iff _ _).mp extra, trivial⟩, witnessValid⟩

/-- The selected decoder admits an input exactly when the generic decode of the body after
the schema prefix reconstructs that input. -/
private theorem selectedAdmitsIffGenericTypedAdapter (wire : ByteArray) (input : StatelessInput) :
    deserializeStatelessInput wire = .ok input ↔
      ∃ body raw, wire = schemaIdBytes ++ body ∧
        Ssz.decode schema.type body = .ok raw ∧ schema.ofValue? raw = some input := by
  constructor
  · intro accepted
    obtain ⟨body, tagged, decoded⟩ := (selectedAdmitsIffGenericModel wire input).mp accepted
    obtain ⟨supports, _, _⟩ := (Ssz.decode_eq_ok_iff _ _ _).mp decoded
    have typed := serializableWellTyped schema.type (schema.toValue input) supports
    exact ⟨body, schema.toValue input, tagged, decoded,
      (StatelessInput.ssz_ofValue_toValue input (actualInputValid input typed)).1⟩
  · rintro ⟨body, raw, tagged, decoded, projected⟩
    exact selectedAdmitsOfGenericTypedAdapter wire body raw input tagged decoded projected

/-- The selected schema prefix followed by generic SSZ decoding and typed
reconstruction. The resulting option records rejection or the complete input. -/
private def genericSelectedInput (wire : ByteArray) : Option StatelessInput :=
  let bytes := Bytes.ofByteArray wire
  if (bytes.extract 0 schemaIdSize).toByteArray = schemaIdBytes then
    match Ssz.decode schema.type (bytes.extract schemaIdSize bytes.size).toByteArray with
    | .error _ => none
    | .ok raw => schema.ofValue? raw
  else none

/-- The generic adapter returns an input exactly when the selected decoder admits it. -/
private theorem genericSelectedInput_some_iff (wire : ByteArray) (input : StatelessInput) :
    genericSelectedInput wire = some input ↔ deserializeStatelessInput wire = .ok input := by
  let bytes := Bytes.ofByteArray wire
  let headBytes := (bytes.extract 0 schemaIdSize).toByteArray
  let body := (bytes.extract schemaIdSize bytes.size).toByteArray
  have split := STFSpec.Stateless.Decoder.split_input bytes schemaIdSize
  change wire = headBytes ++ body at split
  constructor
  · intro projected
    change (if headBytes = schemaIdBytes then
      match Ssz.decode schema.type body with
      | .error _ => none
      | .ok raw => schema.ofValue? raw
      else none) = some input at projected
    split at projected
    · rename_i tagged
      rw [tagged] at split
      split at projected
      · contradiction
      · rename_i raw decoded
        exact selectedAdmitsOfGenericTypedAdapter wire body raw input split decoded projected
    · contradiction
  · intro accepted
    have standard :=
      (STFSpec.Stateless.Decoder.Canonicality.production_ok_iff wire input).mp accepted
    have tagged := (STFSpec.Stateless.Decoder.prefix_success wire input standard).2.1
    change headBytes = schemaIdBytes at tagged
    rw [tagged] at split
    obtain ⟨otherBody, raw, full, decoded, projected⟩ :=
      (selectedAdmitsIffGenericTypedAdapter wire input).mp accepted
    have same := cancelPrefix schemaIdBytes body otherBody (split.symm.trans full)
    rw [← same] at decoded
    change (if headBytes = schemaIdBytes then
      match Ssz.decode schema.type body with
      | .error _ => none
      | .ok raw => schema.ofValue? raw
      else none) = some input
    rw [ite_eq_left tagged, decoded]
    exact projected

/-- The generic adapter and the selected decoder agree on rejection and on each admitted
input. -/
private theorem genericSelectedInput_eq (wire : ByteArray) :
    genericSelectedInput wire = (deserializeStatelessInput wire).toOption := by
  cases observed : deserializeStatelessInput wire with
  | ok input => exact (genericSelectedInput_some_iff wire input).mpr observed
  | error problem =>
    cases generic : genericSelectedInput wire with
    | none => rfl
    | some input =>
      have impossible := (genericSelectedInput_some_iff wire input).mp generic
      rw [observed] at impossible
      contradiction

/-- The generic adapter and the admitted decoder agree on rejection and on
every field of each admitted input after forgetting the root-domain proof. -/
private theorem genericAdmittedInput_eq (wire : ByteArray) :
    genericSelectedInput wire = ((decodeAdmittedInput wire).map Subtype.val).toOption := by
  rw [decodeAdmittedInput_project]
  exact genericSelectedInput_eq wire

end STFSpec.Stateless.Decoder.GenericAdmission

namespace STFSpec.Stateless.Decoder.SourceScope

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

/-- The parsed offset table and all returned members fill the variable-list slice. -/
private theorem variableListWireSize (body : Bytes) (parts : List Bytes)
    (read : VariableList.readFrame body = .ok parts) :
    body.size = 4 * parts.length + (parts.map Bytes.size).sum := by
  rcases (VariableList.readFrame_eq_ok_iff body parts).mp read with
    ⟨empty, rfl⟩ | ⟨_, aligned, upper, _⟩
  · simp [empty]
  · have widths := congrArg List.length (VariableList.readFrame_partition body parts read)
    rw [List.length_flatMap, List.length_drop, Bytes.length_toList] at widths
    simp only [Bytes.length_toList] at widths
    change (parts.map Bytes.size).sum = body.size - VariableList.offsetAt body 0 at widths
    have count := VariableList.readFrame_count body parts read
    omega

/-- The member sizes of a list whose members are bounded sum to at most the bound times the
count. -/
private theorem sumMemberSizes (parts : List Bytes) (maximum : Nat)
    (bounded : ∀ part ∈ parts, part.size ≤ maximum) :
    (parts.map Bytes.size).sum ≤ maximum * parts.length := by
  induction parts with
  | nil => simp
  | cons first later ih =>
    have head := bounded first (by simp)
    have tail := ih (fun part present ↦ bounded part (List.mem_cons_of_mem _ present))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- The three decoded witness list scopes fit the casts reached by the source reader.
EELS `src/ethereum/forks/amsterdam/stateless.py:32–70` at the pin gives the schema limits.
Locked eth-remerkleable 0.1.31 `remerkleable/complex.py:186–210` gives the offset casts. -/
private theorem witnessVariableListScopes (body : Bytes) (witness : ExecutionWitness)
    (read : VariableList.decodeWitnessBody body = .ok witness) :
    let first := VariableList.offsetAt body 0
    let second := VariableList.offsetAt body 1
    let third := VariableList.offsetAt body 2
    (body.extract first second).size < 2 ^ 32 ∧
      (body.extract second third).size < 2 ^ 32 ∧
      (body.extract third body.size).size ≤ 263168 ∧ body.size < 2 ^ 32 + 263168 := by
  obtain ⟨fields, decoded, valid, _⟩ := (VariableList.decodeWitness_exact body witness).mp read
  obtain ⟨_, _, _, _, _, _, _, headersRead⟩ :=
    (VariableList.readWitnessLists_layout body fields).mp decoded
  have headerSize := variableListWireSize _ _ headersRead
  have partsCount : (VariableList.WitnessLists.headers fields).length ≤ 256 := by
    have count := valid.2.2.1
    change ((VariableList.WitnessLists.headers fields).map Bytes.toByteArray).toArray.size ≤ 256
      at count
    simpa only [List.size_toArray, List.length_map] using count
  have partSizes : ∀ part ∈ VariableList.WitnessLists.headers fields, part.size ≤ 1024 := by
    intro part present
    have allHeaders := valid.2.2.2
    have size := allHeaders part.toByteArray (by
      change part.toByteArray ∈
        ((VariableList.WitnessLists.headers fields).map Bytes.toByteArray).toArray.toList
      rw [List.toList_toArray]
      exact List.mem_map_of_mem present)
    change part.toByteArray.size ≤ 1024 at size
    exact size
  have headerSizes := sumMemberSizes _ 1024 partSizes
  obtain ⟨stateEnd, codeEnd, witnessesEnd, stateOffset, codeOffset⟩ :=
    VariableList.witness_slices_extents body fields decoded
  dsimp only
  omega

/-- The decoded payload's transaction slice is shorter than `2 ^ 32` bytes.
EELS `src/ethereum/forks/amsterdam/execution_engine/types.py:64–71` at the pin. -/
private theorem payloadTransactionSliceScope (body : Bytes) (payload : ExecutionPayload)
    (read : VariableList.readPayload body = some payload) :
    ∃ tails, VariableList.readTails body = some tails ∧
      (VariableList.PayloadTails.transactions tails).size < 2 ^ 32 := by
  have model := (VariableList.readPayload_valid body payload read).2
  obtain ⟨tails, framed, _⟩ := Option.bind_eq_some_iff.mp model
  have header := (VariableList.readTails_eq_some body tails).mp framed
  have offsets := VariableList.payloadOffsets body tails framed
  have upper := VariableList.uintAt_bound body 508 4 (by have := header.1.1; omega)
  exact ⟨tails, framed, by omega⟩

/-- An admitted wire is shorter than `2 ^ 33 + 263170` bytes. -/
private theorem admitted_wire_size (wire : ByteArray) (input : StatelessInput)
    (accepted : deserializeStatelessInput wire = .ok input) :
    wire.size < 2 ^ 33 + 263170 := by
  let packed := Bytes.ofByteArray wire
  let body := packed.extract schemaIdSize packed.size
  obtain ⟨request, witness, chain, _, observed, opened, _, valid, _⟩ :=
    STFSpec.Stateless.admitted_body wire input accepted
  obtain ⟨head, _, _, _, _, witnessSlice, _⟩ :=
    (InputFrame.readFrame_eq_ok_iff body request witness chain).mp opened
  have extent : witness.size = body.size - InputFrame.witnessStart body := by
    rw [witnessSlice, Bytes.size_extract, Nat.min_self]
  have bodyExtent : body.size = wire.size - 2 := by
    dsimp only [body, packed]
    rw [Bytes.size_extract, Nat.min_self, Bytes.size_ofByteArray]
    rfl
  have witnessBound := (witnessVariableListScopes witness observed valid).2.2.2
  have startBound := InputFrame.witnessStart_lt body
  omega

end STFSpec.Stateless.Decoder.SourceScope
