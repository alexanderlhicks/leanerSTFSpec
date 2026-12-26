/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Block
import STFSpec.Block.ChainContext
import STFSpec.Block.Header
import STFSpec.Block.HeaderRlp
import STFSpec.Block.RequestsHash
import STFSpec.Block.TransactionEnvelope
import STFSpec.Block.WithdrawalRlp
import STFSpec.Commit.Root
import STFSpec.State.PreState
import STFSpec.Stateless.ExecutionRequestsWire
import STFSpec.Stateless.GuestOutcome
import STFSpec.Stateless.Payload
import STFSpec.Stateless.PayloadError
import STFSpec.Stateless.VersionedHashes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Implied execution payload header and block

Library `EthStateless`. Build the ordered R7 commitments and project the
Amsterdam header. Check its advertised hash or convert the block transactions.
EELS `src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:23–122`
and `src/ethereum/forks/amsterdam/execution_engine/new_payload.py:23–42`.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` R7 and §§3–4, 7.
-/

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Hash

/-- A trie input that maps each nibble key to its encoded value. -/
private abbrev PositionMap := Std.ExtTreeMap Nibbles ByteArray

/-- The trie key of the item at `position`: the nibble list of the RLP encoding of
`position`. EELS keys both payload tries this way at
`src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:37,48`. -/
private def positionKey (position : Nat) : Nibbles :=
  bytesToNibbleList (Rlp.encode (Rlp.ofNat position))

/-- Insert one encoded item under the key of the current position, then advance the
position by one. -/
private def positionStep {α : Type} (encode : α → ByteArray)
    (state : Nat × PositionMap) (item : α) : Nat × PositionMap :=
  (state.1 + 1, state.2.insert (positionKey state.1) (encode item))

/-- Map the key of each position in `items` to the encoding of the item at that position.
The fold starts at position 0 with an empty map. -/
private def arrayPositionMap {α : Type} (encode : α → ByteArray)
    (items : Array α) : PositionMap :=
  (items.foldl (positionStep encode) (0, ∅)).2

/-- The list reference for `arrayPositionMap`. Insert each wire under the key of its
list index, in list order, starting from an empty map. -/
private def referencePositionMap (wires : List ByteArray) : PositionMap :=
  wires.zipIdx.foldl (fun map (wire, position) ↦ map.insert (positionKey position) wire) ∅

/-- Folding `positionStep encode` over `items` from `position` and `map` gives the map that
inserts each encoded item under the key of its index, counted from `position`, in list
order. -/
private theorem positionFold_eq {α : Type} (encode : α → ByteArray) (items : List α)
    (position : Nat) (map : PositionMap) :
    (items.foldl (positionStep encode) (position, map)).2 =
      ((items.map encode).zipIdx position).foldl
        (fun out (wire, slot) ↦ out.insert (positionKey slot) wire) map := by
  induction items generalizing position map with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.zipIdx_cons, positionStep]
    exact ih _ _

/-- `arrayPositionMap encode items` equals `referencePositionMap` applied to the encodings
of `items.toList`. -/
private theorem arrayPositionMap_eq {α : Type} (encode : α → ByteArray)
    (items : Array α) :
    arrayPositionMap encode items = referencePositionMap (items.toList.map encode) := by
  unfold arrayPositionMap referencePositionMap
  rw [← Array.foldl_toList]
  exact positionFold_eq _ _ _ _

section

variable (consts : HashConsts)

local notation "EMPTY_OMMER_HASH" => consts.emptyOmmerHash

/-- Assemble the header from the payload, the parent beacon block root and the given
transactions root, withdrawals root, requests hash and block access list hash. Set the
ommers hash to `EMPTY_OMMER_HASH`, the difficulty to 0 and the nonce to
`FixedBytes.ofNat 0`. Take every other field from the payload.
EELS `src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:59–85`. -/
private def payloadHeaderFields (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (transactionsRoot withdrawalsRoot requestsHash blockAccessListHash : Hash32) : Header :=
  { parentHash := payload.parentHash
    ommersHash := EMPTY_OMMER_HASH
    coinbase := payload.feeRecipient
    stateRoot := payload.stateRoot
    transactionsRoot
    receiptRoot := payload.receiptsRoot
    bloom := payload.logsBloom
    difficulty := 0
    number := payload.blockNumber.toNat
    gasLimit := payload.gasLimit.toNat
    gasUsed := payload.gasUsed.toNat
    timestamp := U256.ofNat payload.timestamp.toNat
    extraData := Bytes.ofByteArray payload.extraData
    prevRandao := payload.prevRandao
    nonce := FixedBytes.ofNat 0
    baseFeePerGas := payload.baseFeePerGas.toNat
    withdrawalsRoot
    blobGasUsed := payload.blobGasUsed
    excessBlobGas := payload.excessBlobGas
    parentBeaconBlockRoot
    requestsHash
    blockAccessListHash
    slotNumber := payload.slotNumber }

/-- Build the header that a payload implies. Compute in this order: the transactions root
over the raw transaction wires, the withdrawals root over the RLP-encoded withdrawals, the
requests hash of the encoded execution requests and the keccak hash of the raw block access
list. Both tries use the position keys and `consts.emptyTrieRoot` as the empty root. This
function does not reject an empty transaction wire, where EELS `root` raises. The R7
empty-transaction check must run before it. Pass the header and a proof that its gas
limit is the payload's to `finish`, and return the result.
EELS `src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:23–85`. -/
private def payloadHeaderWith {m : Type → Type} [Monad m] [KeccakQuery m] {α : Type}
    (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests)
    (finish : (header : Header) → header.gasLimit = payload.gasLimit.toNat → α) : m α := do
  let transactionsRoot ← mathRoot consts.emptyTrieRoot (arrayPositionMap id payload.transactions)
  let withdrawalsRoot ← mathRoot consts.emptyTrieRoot
    (arrayPositionMap Rlp.encodeOf payload.withdrawals)
  let requestsHash := computeRequestsHash (encodeExecutionRequests requests).toList
  let blockAccessListHash ← KeccakQuery.keccak payload.blockAccessList
  let header := payloadHeaderFields consts payload parentBeaconBlockRoot transactionsRoot
    withdrawalsRoot requestsHash blockAccessListHash
  pure (finish header rfl)

/-- Build the header that a payload implies, as `payloadHeaderWith` does, and return it.
EELS `src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:23–85`. -/
private def payloadHeader {m : Type → Type} [Monad m] [KeccakQuery m]
    (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) : m Header :=
  payloadHeaderWith consts payload parentBeaconBlockRoot requests fun header _ ↦ header

/-- `payloadHeader` equals the same computation with `referencePositionMap` over the list of
transaction wires and the list of encoded withdrawals in place of the array folds. -/
private theorem payloadHeader_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32) (requests : ExecutionRequests) :
    payloadHeader (m := m) consts payload parentBeaconBlockRoot requests = (do
      let transactionsRoot ← mathRoot consts.emptyTrieRoot
        (referencePositionMap payload.transactions.toList)
      let withdrawalsRoot ← mathRoot consts.emptyTrieRoot
        (referencePositionMap (payload.withdrawals.toList.map Rlp.encodeOf))
      let requestsHash := computeRequestsHash (encodeExecutionRequests requests).toList
      let blockAccessListHash ← KeccakQuery.keccak payload.blockAccessList
      pure (payloadHeaderFields consts payload parentBeaconBlockRoot transactionsRoot
        withdrawalsRoot requestsHash blockAccessListHash)) := by
  simp only [payloadHeader, payloadHeaderWith, arrayPositionMap_eq, List.map_id]

/-- The header from `payloadHeaderFields` has the given transactions root, withdrawals root,
requests hash, block access list hash and parent beacon block root. Its ommers hash is
`EMPTY_OMMER_HASH`. -/
private theorem payloadHeaderFields_commitments (payload : ExecutionPayload)
    (parentBeaconBlockRoot transactionsRoot withdrawalsRoot requestsHash
      blockAccessListHash : Hash32) :
    let h := payloadHeaderFields consts payload parentBeaconBlockRoot transactionsRoot
      withdrawalsRoot requestsHash blockAccessListHash
    h.transactionsRoot = transactionsRoot ∧ h.withdrawalsRoot = withdrawalsRoot ∧
      h.requestsHash = requestsHash ∧ h.blockAccessListHash = blockAccessListHash ∧
      h.parentBeaconBlockRoot = parentBeaconBlockRoot ∧ h.ommersHash = EMPTY_OMMER_HASH :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The header from `payloadHeaderFields` takes its parent hash, coinbase (the fee
recipient), state root, receipt root, bloom, number, gas limit, gas used, timestamp, extra
data, prev randao, base fee, blob gas used, excess blob gas and slot number from the
payload. The number, gas limit, gas used, timestamp and base fee agree as natural numbers,
and the extra data agrees as a byte array. Its difficulty is 0 and its nonce is
`FixedBytes.ofNat 0`. -/
private theorem payloadHeaderFields_retained (payload : ExecutionPayload)
    (parentBeaconBlockRoot transactionsRoot withdrawalsRoot requestsHash
      blockAccessListHash : Hash32) :
    let h := payloadHeaderFields consts payload parentBeaconBlockRoot transactionsRoot
      withdrawalsRoot requestsHash blockAccessListHash
    h.parentHash = payload.parentHash ∧ h.coinbase = payload.feeRecipient ∧
      h.stateRoot = payload.stateRoot ∧ h.receiptRoot = payload.receiptsRoot ∧
      h.bloom = payload.logsBloom ∧ h.difficulty = 0 ∧ h.number = payload.blockNumber.toNat ∧
      h.gasLimit = payload.gasLimit.toNat ∧ h.gasUsed = payload.gasUsed.toNat ∧
      h.timestamp.toNat = payload.timestamp.toNat ∧ h.extraData.toByteArray = payload.extraData ∧
      h.prevRandao = payload.prevRandao ∧ h.nonce = FixedBytes.ofNat 0 ∧
      h.baseFeePerGas = payload.baseFeePerGas.toNat ∧ h.blobGasUsed = payload.blobGasUsed ∧
      h.excessBlobGas = payload.excessBlobGas ∧ h.slotNumber = payload.slotNumber := by
  have timestamp : (U256.ofNat payload.timestamp.toNat).toNat = payload.timestamp.toNat :=
    U256.toNat_ofNat_of_lt (Nat.lt_trans payload.timestamp.toNat_lt (by decide))
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, timestamp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Compare the advertised block hash with the hash of the implied header.
An empty transaction wire returns false before any query. An empty
transaction array proceeds to the comparison. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:23–42` at the pin. -/
def isValidBlockHash {m : Type → Type} [Monad m] [KeccakQuery m]
    (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) : m Bool :=
  if payload.transactions.any (fun transaction ↦ transaction.size == 0) then
    pure false
  else do
    let header ← payloadHeader consts payload parentBeaconBlockRoot requests
    let digest ← KeccakQuery.keccak (Rlp.encodeOf header)
    pure (digest == payload.blockHash)

/-- If some transaction wire is empty, `isValidBlockHash` returns `false` without queries. -/
private theorem isValidBlockHash_of_emptyTransaction {m : Type → Type} [Monad m] [KeccakQuery m]
    (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests)
    (empty : ∃ transaction ∈ payload.transactions, transaction.size = 0) :
    isValidBlockHash (m := m) consts payload parentBeaconBlockRoot requests = pure false := by
  obtain ⟨transaction, member, zero⟩ := empty
  have found : payload.transactions.any (fun transaction ↦ transaction.size == 0) = true :=
    Array.any_eq_true'.2 ⟨transaction, member, beq_iff_eq.mpr zero⟩
  rw [isValidBlockHash, found]
  rfl

/-- If every transaction wire is nonempty, `isValidBlockHash` builds the implied header,
hashes its RLP encoding once and compares the digest with `payload.blockHash`. -/
private theorem isValidBlockHash_of_nonemptyTransactions {m : Type → Type} [Monad m]
    [KeccakQuery m] (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests)
    (nonempty : ∀ transaction ∈ payload.transactions, transaction.size ≠ 0) :
    isValidBlockHash (m := m) consts payload parentBeaconBlockRoot requests = (do
      let header ← payloadHeader consts payload parentBeaconBlockRoot requests
      let digest ← KeccakQuery.keccak (Rlp.encodeOf header)
      pure (digest == payload.blockHash)) := by
  have absent : payload.transactions.any (fun transaction ↦ transaction.size == 0) = false :=
    Array.any_eq_false'.2 fun transaction member zero ↦
      nonempty transaction member (beq_iff_eq.mp zero)
  rw [isValidBlockHash, absent]
  rfl

end

end STFSpec.Stateless

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Hash

/-- Convert one payload transaction wire to a block transaction. An empty wire, or a wire
whose first byte is below 192 (`0xc0`), stays a typed wire. Otherwise `decodeTransaction`
decodes the wire, and a decoder error propagates. For such a first byte, `decodeTransaction`
returns only a legacy transaction or an error, and the legacy transaction replaces the wire.
The arm that keeps the wire for another decoded transaction cannot run. It stands in for the
EELS assertion at line 96.
EELS `src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:88–97`. -/
private def payloadTransactionToBlockTransaction (wire : ByteArray) :
    Except TxDecodeError BlockTx :=
  match wire[0]? with
  | none => .ok (.typed wire)
  | some tag =>
    if 192 ≤ tag.toNat then
      (decodeTransaction (.typed wire)).map (fun tx ↦
        match tx with
        | .legacy legacy => .legacy legacy
        | _ => .typed wire)
    else .ok (.typed wire)

/-- If `wire` is empty or its first byte is below 192, then the conversion keeps `wire` as a
typed wire. -/
private theorem payloadTransactionToBlockTransaction_typed (wire : ByteArray)
    (low : (wire[0]?.getD 0).toNat < 192) :
    payloadTransactionToBlockTransaction wire = .ok (.typed wire) := by
  cases head : wire[0]? with
  | none => simp only [payloadTransactionToBlockTransaction, head]
  | some tag =>
    simp only [head, Option.getD_some] at low
    simp only [payloadTransactionToBlockTransaction, head, Nat.not_le.mpr low, ↓reduceIte]

/-- If the conversion of `wire` fails with `error`, then the first byte of `wire` is at
least 192 and `decodeTransaction` fails on the typed wire with the same `error`. -/
private theorem payloadTransactionToBlockTransaction_error (wire : ByteArray)
    (error : TxDecodeError)
    (rejected : payloadTransactionToBlockTransaction wire = .error error) :
    ∃ tag, wire[0]? = some tag ∧ 192 ≤ tag.toNat ∧
      decodeTransaction (.typed wire) = .error error := by
  cases head : wire[0]? with
  | none => simp only [payloadTransactionToBlockTransaction, head, reduceCtorEq] at rejected
  | some tag =>
    by_cases high : 192 ≤ tag.toNat
    · cases decoded : decodeTransaction (.typed wire) with
      | ok decodedTx =>
        simp only [payloadTransactionToBlockTransaction, head, high, ↓reduceIte, Except.map,
          decoded, reduceCtorEq] at rejected
      | error reached =>
        have same : reached = error := by
          simpa only [payloadTransactionToBlockTransaction, head, high, ↓reduceIte, Except.map,
            decoded, Except.error.injEq] using rejected
        exact ⟨tag, rfl, high, same ▸ rfl⟩
    · simp only [payloadTransactionToBlockTransaction, head, high, ↓reduceIte,
        reduceCtorEq] at rejected

/-- Convert the transaction wires in list order. The wire at list index `i` has position
`base + i`. The first failed conversion stops the scan with `PayloadError.legacyDecode`,
its position and its decoder error. -/
private def convertIndexed (base : Nat) (wires : List ByteArray) :
    Except PayloadError (List BlockTx) :=
  wires.zipIdx base |>.mapM fun (wire, position) ↦
    (payloadTransactionToBlockTransaction wire).mapError (.legacyDecode position)

/-- On a nonempty list, `convertIndexed base` converts the head at position `base`, then
converts the tail from position `base + 1`, and prepends the head result. -/
private theorem convertIndexed_cons (base : Nat) (wire : ByteArray) (wires : List ByteArray) :
    convertIndexed base (wire :: wires) = (do
      let first ← (payloadTransactionToBlockTransaction wire).mapError (.legacyDecode base)
      let rest ← convertIndexed (base + 1) wires
      pure (first :: rest)) := by
  simp only [convertIndexed, List.zipIdx_cons, List.mapM_cons]

/-- If every wire in `earlierWires` converts and `wire` fails with `error`, then for every
`suffix`, `convertIndexed base` on `earlierWires ++ wire :: suffix` fails with
`legacyDecode` at position `base + earlierWires.length` and `error`. -/
private theorem convertIndexed_error_at (base : Nat) (earlierWires : List ByteArray)
    (wire : ByteArray) (suffix : List ByteArray) (error : TxDecodeError)
    (earlier : ∀ previous ∈ earlierWires,
      ∃ tx, payloadTransactionToBlockTransaction previous = .ok tx)
    (rejected : payloadTransactionToBlockTransaction wire = .error error) :
    convertIndexed base (earlierWires ++ wire :: suffix) =
      .error (.legacyDecode (base + earlierWires.length) error) := by
  induction earlierWires generalizing base with
  | nil =>
    simp only [List.nil_append, convertIndexed_cons, bind, Except.bind, Except.mapError,
      rejected, List.length_nil, Nat.add_zero]
  | cons previous rest ih =>
    obtain ⟨tx, accepted⟩ := earlier previous List.mem_cons_self
    have later := ih (base + 1) (fun item member ↦ earlier item (List.mem_cons_of_mem _ member))
    have position : (base + 1) + rest.length = base + (previous :: rest).length := by
      simp only [List.length_cons]; omega
    simp only [List.cons_append, convertIndexed_cons, bind, Except.bind, Except.mapError,
      accepted, later, position]

/-- If `convertIndexed base wires` fails with `problem`, then `wires` splits as
`earlierWires ++ wire :: suffix`, every wire in `earlierWires` converts, and `problem` is
`legacyDecode (base + earlierWires.length) error`. The first byte of `wire` is at least
192, and `decodeTransaction` fails on the typed `wire` with `error`. -/
private theorem convertIndexed_first_error (base : Nat) (wires : List ByteArray)
    (problem : PayloadError) (rejected : convertIndexed base wires = .error problem) :
    ∃ (earlierWires : List ByteArray) (wire : ByteArray) (suffix : List ByteArray) (tag : UInt8)
      (error : TxDecodeError),
      wires = earlierWires ++ wire :: suffix ∧
      problem = .legacyDecode (base + earlierWires.length) error ∧
      (∀ previous ∈ earlierWires, ∃ tx, payloadTransactionToBlockTransaction previous = .ok tx) ∧
      wire[0]? = some tag ∧ 192 ≤ tag.toNat ∧ decodeTransaction (.typed wire) = .error error := by
  induction wires generalizing base with
  | nil =>
    simp only [convertIndexed, List.zipIdx_nil, List.mapM_nil, pure, Except.pure,
      reduceCtorEq] at rejected
  | cons wire rest ih =>
    rw [convertIndexed_cons] at rejected
    cases first : payloadTransactionToBlockTransaction wire with
    | error err =>
      have same : problem = .legacyDecode base err := by
        simpa only [bind, Except.bind, Except.mapError, first, Except.error.injEq] using
          rejected.symm
      obtain ⟨tag, head, high, exactError⟩ :=
        payloadTransactionToBlockTransaction_error wire err first
      exact ⟨[], wire, rest, tag, err, rfl, same, nofun, head, high, exactError⟩
    | ok tx =>
      cases later : convertIndexed (base + 1) rest with
      | ok accepted =>
        simp only [bind, Except.bind, Except.mapError, first, later, pure, Except.pure,
          reduceCtorEq] at rejected
      | error reached =>
        have same : reached = problem := by
          simpa only [bind, Except.bind, Except.mapError, first, later, Except.error.injEq] using
            rejected
        have laterRejected : convertIndexed (base + 1) rest = .error problem :=
          later.trans (congrArg Except.error same)
        obtain ⟨earlierWires, failed, suffix, tag, err, decomp, whereAt, earlier, head, high,
          exactError⟩ := ih (base + 1) laterRejected
        have position :
            (base + 1) + earlierWires.length = base + (wire :: earlierWires).length := by
          simp only [List.length_cons]; omega
        refine ⟨wire :: earlierWires, failed, suffix, tag, err, ?_,
          whereAt.trans (congrArg (fun i ↦ PayloadError.legacyDecode i err) position),
          ?_, head, high, exactError⟩
        · exact congrArg (List.cons wire) decomp
        · intro previous member
          rcases List.mem_cons.mp member with rfl | inPrefix
          · exact ⟨tx, first⟩
          · exact earlier previous inPrefix

/-- Build the block that a payload implies. Build the header with `payloadHeader` first,
then convert the transaction wires with `convertIndexed` from position 0. A successful
conversion gives the block with that header, the converted transactions in order, no
ommers and the payload withdrawals. A failed conversion returns its first error. The
header computation also runs in that case.
EELS `src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:100–122`. -/
private def payloadBlock {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) : m (Except PayloadError Block) := do
  let header ← payloadHeader consts payload parentBeaconBlockRoot requests
  pure ((convertIndexed 0 payload.transactions.toList).map fun converted ↦
    ⟨header, converted.toArray, #[], payload.withdrawals⟩)

/-- `payloadBlock` equals its defining computation: build the header, then map the
conversion result to the block. -/
private theorem payloadBlock_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) :
    payloadBlock (m := m) consts payload parentBeaconBlockRoot requests = (do
      let header ← payloadHeader consts payload parentBeaconBlockRoot requests
      pure ((convertIndexed 0 payload.transactions.toList).map fun converted ↦
        ⟨header, converted.toArray, #[], payload.withdrawals⟩)) := rfl

/-- If the conversion from position 0 returns `transactions`, then `payloadBlock` builds the
header and returns the block with that header, `transactions` in order, no ommers and the
payload withdrawals. -/
private theorem payloadBlock_ok {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) (transactions : List BlockTx)
    (converted : convertIndexed 0 payload.transactions.toList = .ok transactions) :
    payloadBlock (m := m) consts payload parentBeaconBlockRoot requests = (do
      let header ← payloadHeader consts payload parentBeaconBlockRoot requests
      pure (.ok ⟨header, transactions.toArray, #[], payload.withdrawals⟩)) := by
  simp only [payloadBlock_eq, converted, Except.map]

/-- If the conversion from position 0 fails with `problem`, then `payloadBlock` builds the
header, discards it and returns `problem`. -/
private theorem payloadBlock_error {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) (problem : PayloadError)
    (rejected : convertIndexed 0 payload.transactions.toList = .error problem) :
    payloadBlock (m := m) consts payload parentBeaconBlockRoot requests = (do
      let _ ← payloadHeader consts payload parentBeaconBlockRoot requests
      pure (.error problem)) := by
  simp only [payloadBlock_eq, rejected, Except.map]

/-- Check a new payload request in EELS order and build its block. The first empty
transaction wire returns `emptyTransaction` with its index before any query. Otherwise a
false block hash check returns `invalidBlockHash`, and a versioned-hash error returns as
is. Only a request that passes both checks runs the supplied block constructor. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:100–121` at the pin. -/
private def preparePayloadBlockWith {m : Type → Type} [Monad m] [KeccakQuery m] {α : Type}
    (consts : HashConsts) (req : NewPayloadRequest)
    (build : Unit → m (Except PayloadError α)) : m (Except PayloadError α) :=
  let payload := req.executionPayload
  match payload.transactions.findIdx? (fun wire ↦ wire.size == 0) with
  | some index => pure (.error (.emptyTransaction index))
  | none => do
    let validHash ←
      isValidBlockHash consts payload req.parentBeaconBlockRoot req.executionRequests
    if validHash then
      match checkVersionedHashes req with
      | .error problem => pure (.error problem)
      | .ok () => build ()
    else pure (.error .invalidBlockHash)

/-- Check a new payload request in EELS order with `preparePayloadBlockWith` and build its
block with `payloadBlock`. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:100–121` at the pin. -/
private def preparePayloadBlock {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (req : NewPayloadRequest) : m (Except PayloadError Block) :=
  preparePayloadBlockWith consts req fun () ↦
    payloadBlock consts req.executionPayload req.parentBeaconBlockRoot req.executionRequests

/-- If the first empty transaction wire of the payload is at `index`, `preparePayloadBlock`
returns `emptyTransaction index` without a query. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:104–105` at the pin. -/
private theorem preparePayloadBlock_firstEmpty {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (req : NewPayloadRequest) (index : Nat)
    (found : req.executionPayload.transactions.findIdx? (fun wire ↦ wire.size == 0) =
      some index) :
    preparePayloadBlock (m := m) consts req =
      pure (.error (.emptyTransaction index)) := by
  simp only [preparePayloadBlock, preparePayloadBlockWith, found]

/-- If the payload has no empty transaction wire, `preparePayloadBlock` runs the block hash
check, then the versioned-hash check, then `payloadBlock`. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:107–121` at the pin. -/
private theorem preparePayloadBlock_afterEmptyCheck {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (req : NewPayloadRequest)
    (noEmpty : req.executionPayload.transactions.findIdx? (fun wire ↦ wire.size == 0) = none) :
    preparePayloadBlock (m := m) consts req = (do
      let payload := req.executionPayload
      let validHash ←
        isValidBlockHash consts payload req.parentBeaconBlockRoot req.executionRequests
      if validHash then
        match checkVersionedHashes req with
        | .error problem => pure (.error problem)
        | .ok () => payloadBlock consts payload req.parentBeaconBlockRoot req.executionRequests
      else pure (.error .invalidBlockHash)) := by
  simp only [preparePayloadBlock, preparePayloadBlockWith, noEmpty]

/-- If `checkVersionedHashes req` returns `.ok ()`, every transaction wire of the payload
converts, so `convertIndexed 0` returns a transaction list. -/
private theorem acceptedRequestConverts (req : NewPayloadRequest)
    (accepted : checkVersionedHashes req = .ok ()) :
    ∃ txs, convertIndexed 0 req.executionPayload.transactions.toList = .ok txs := by
  cases converted : convertIndexed 0 req.executionPayload.transactions.toList with
  | ok txs => exact ⟨txs, rfl⟩
  | error problem =>
    obtain ⟨earlier, failed, later, tag, decodeProblem, wires, _, _, _, _, rejected⟩ :=
      convertIndexed_first_error 0 req.executionPayload.transactions.toList problem converted
    have member : failed ∈ req.executionPayload.transactions.toList := by
      rw [wires]
      exact List.mem_append.mpr (.inr List.mem_cons_self)
    obtain ⟨tx, found⟩ := checkVersionedHashes_ok_member req accepted failed member
    rw [found] at rejected
    cases rejected

/-- If `checkVersionedHashes req` returns `.ok ()`, `payloadBlock` cannot fail in conversion.
It computes the payload header and returns the block with that header, some transaction
list, no ommers and the payload withdrawals. -/
private theorem acceptedPayloadBlockReturnsBlock {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (req : NewPayloadRequest)
    (accepted : checkVersionedHashes req = .ok ()) :
    ∃ converted : List BlockTx, payloadBlock (m := m) consts req.executionPayload
        req.parentBeaconBlockRoot req.executionRequests = (do
      let header ← payloadHeader consts req.executionPayload
        req.parentBeaconBlockRoot req.executionRequests
      pure (.ok ⟨header, converted.toArray, #[], req.executionPayload.withdrawals⟩)) := by
  obtain ⟨converted, conversions⟩ := acceptedRequestConverts req accepted
  exact ⟨converted, payloadBlock_ok consts req.executionPayload _ _ converted conversions⟩

open STFSpec.State (BlockDiff PreState)
open STFSpec.Vm.Runner (CheckedResult)

/-- A checked block action over the hash constants, block, pre-state and chain context. -/
private abbrev ExecutePreparedBlock (m : Type → Type) :=
  HashConsts → Block → PreState m → ChainContext →
    m (CheckedResult BlockError BlockDiff)

/-- Run the supplied preparation, then run the supplied checked block action on success.
Preserve the projected prepared block in the successful result. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:100–127` at the pin. -/
private def executePreparedPayloadWith {m : Type → Type} [Monad m] {α : Type}
    (prepared : m (Except PayloadError α)) (block : α → Block)
    (execute : α → m (CheckedResult BlockError BlockDiff)) :
    m (CheckedResult StatelessError (BlockDiff × Block)) := do
  match ← prepared with
  | .error problem => pure (.ok (.error (.payload problem)))
  | .ok reached =>
    match ← execute reached with
    | .error problem => pure (.error problem)
    | .ok (.error problem) => pure (.ok (.error (.block problem)))
    | .ok (.ok diff) => pure (.ok (.ok (diff, block reached)))

/-- Prepare the payload with `preparePayloadBlock` and run the supplied checked block action
through `executePreparedPayloadWith`. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:100–127` at the pin. -/
private def executePreparedPayload {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (req : NewPayloadRequest) (pre : PreState m) (ctx : ChainContext)
    (execute : ExecutePreparedBlock m) :
    m (CheckedResult StatelessError (BlockDiff × Block)) :=
  executePreparedPayloadWith (preparePayloadBlock consts req) id fun block ↦
    execute consts block pre ctx

/-- If payload preparation is `pure (.error problem)`, `executePreparedPayload` returns
`problem` as a payload error and does not call `execute`. -/
private theorem executePreparedPayload_rejected {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (consts : HashConsts) (req : NewPayloadRequest) (pre : PreState m)
    (ctx : ChainContext) (execute : ExecutePreparedBlock m) (problem : PayloadError)
    (rejected : preparePayloadBlock (m := m) consts req = pure (.error problem)) :
    executePreparedPayload consts req pre ctx execute =
      pure (.ok (.error (.payload problem))) := by
  simp only [executePreparedPayload, executePreparedPayloadWith, rejected, pure_bind]

/-- If payload preparation is `pure (.ok block)`, `executePreparedPayload` calls `execute`
once on `block`. An internal error stays outer, a block error becomes a stateless block
error and success returns the diff with `block`. -/
private theorem executePreparedPayload_accepted {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (consts : HashConsts) (req : NewPayloadRequest) (pre : PreState m)
    (ctx : ChainContext) (execute : ExecutePreparedBlock m) (block : Block)
    (accepted : preparePayloadBlock (m := m) consts req = pure (.ok block)) :
    executePreparedPayload consts req pre ctx execute = (do
      match ← execute consts block pre ctx with
      | .error problem => pure (.error problem)
      | .ok (.error problem) => pure (.ok (.error (.block problem)))
      | .ok (.ok diff) => pure (.ok (.ok (diff, block)))) := by
  simp only [executePreparedPayload, executePreparedPayloadWith, accepted, pure_bind, id_eq]

/-- A block whose header gas limit fits in a U64. -/
private abbrev BlockGasWidth := { block : Block // block.header.gasLimit < 2 ^ 64 }

/-- Build the payload's block as `payloadBlock` does, with a proof that the header gas
limit, copied from the payload's U64 gas limit, is below `2 ^ 64`. -/
private def payloadBlockGasWidth {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) : m (Except PayloadError BlockGasWidth) := do
  let header ← payloadHeaderWith consts payload parentBeaconBlockRoot requests fun header gas ↦
    (⟨header, gas.symm ▸ payload.gasLimit.toNat_lt⟩ :
      { header : Header // header.gasLimit < 2 ^ 64 })
  pure ((convertIndexed 0 payload.transactions.toList).map fun transactions ↦
    ⟨⟨header.val, transactions.toArray, #[], payload.withdrawals⟩, header.property⟩)

/-- Erasing the gas-width proof gives the action of `payloadBlock`. -/
private theorem payloadBlockGasWidth_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) :
    Except.map Subtype.val <$>
        payloadBlockGasWidth (m := m) consts payload parentBeaconBlockRoot requests =
      payloadBlock consts payload parentBeaconBlockRoot requests := by
  simp only [payloadBlockGasWidth, payloadBlock, payloadHeader, payloadHeaderWith,
    map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1
  funext txRoot
  congr 1
  funext withdrawalsRoot
  congr 1
  funext accessListHash
  cases convertIndexed 0 payload.transactions.toList <;> rfl

/-- Check a new payload request as `preparePayloadBlock` does and build its block with
the gas-width proof. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:100–121` at the pin. -/
private def preparePayloadGasWidth {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (req : NewPayloadRequest) : m (Except PayloadError BlockGasWidth) :=
  preparePayloadBlockWith consts req fun () ↦
    payloadBlockGasWidth consts req.executionPayload req.parentBeaconBlockRoot
      req.executionRequests

/-- Erasing the gas-width proof gives the action of `preparePayloadBlock`. -/
private theorem preparePayloadGasWidth_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (consts : HashConsts) (req : NewPayloadRequest) :
    Except.map Subtype.val <$> preparePayloadGasWidth (m := m) consts req =
      preparePayloadBlock consts req := by
  unfold preparePayloadGasWidth preparePayloadBlock preparePayloadBlockWith
  cases found : req.executionPayload.transactions.findIdx? (fun wire ↦ wire.size == 0) with
  | some ordinal => simp only [found, map_pure, Except.map]
  | none =>
    simp only [found, map_eq_pure_bind, bind_assoc]
    congr 1
    funext valid
    cases valid with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Except.map]
    | true =>
      simp only [↓reduceIte]
      cases checkVersionedHashes req with
      | error rejected => simp only [pure_bind, Except.map]
      | ok accepted =>
        cases accepted
        simpa only [map_eq_pure_bind] using
          payloadBlockGasWidth_erases (m := m) consts req.executionPayload
            req.parentBeaconBlockRoot req.executionRequests

/-- Prepare the payload with the gas-width proof, then run the supplied checked block
action on the block and that proof. Routing matches `executePreparedPayload`. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:100–127` at the pin. -/
private def executePreparedPayloadGasWidth {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (req : NewPayloadRequest) (pre : PreState m) (ctx : ChainContext)
    (execute : HashConsts → (block : Block) → block.header.gasLimit < 2 ^ 64 → PreState m →
      ChainContext → m (CheckedResult BlockError BlockDiff)) :
    m (CheckedResult StatelessError (BlockDiff × Block)) :=
  executePreparedPayloadWith (preparePayloadGasWidth consts req) Subtype.val fun block ↦
    execute consts block.val block.property pre ctx

/-- A block action that ignores the gas-width proof gives the complete action of
`executePreparedPayload`. -/
private theorem executePreparedPayloadGasWidth_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m]
    (consts : HashConsts) (req : NewPayloadRequest) (pre : PreState m) (ctx : ChainContext)
    (execute : ExecutePreparedBlock m) :
    executePreparedPayloadGasWidth consts req pre ctx
        (fun selected block _ ↦ execute selected block) =
      executePreparedPayload consts req pre ctx execute := by
  unfold executePreparedPayloadGasWidth executePreparedPayload executePreparedPayloadWith
  rw [← preparePayloadGasWidth_erases]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1
  funext result
  cases result <;> rfl

#guard
  let zero := Hash32.ofBytes32 (FixedBytes.ofNat 0)
  let payload : ExecutionPayload :=
    { parentHash := zero
      feeRecipient := Address.ofNat 0
      stateRoot := zero
      receiptsRoot := zero
      logsBloom := FixedBytes.ofNat 0
      prevRandao := FixedBytes.ofNat 0
      blockNumber := U64.ofNat 0
      gasLimit := U64.ofNat (2 ^ 64 - 1)
      gasUsed := U64.ofNat 0
      timestamp := U64.ofNat 0
      extraData := ByteArray.empty
      baseFeePerGas := U256.ofNat 0
      blockHash := zero
      transactions := #[]
      withdrawals := #[]
      blobGasUsed := U64.ofNat 0
      excessBlobGas := U64.ofNat 0
      blockAccessList := ByteArray.empty
      slotNumber := U64.ofNat 0 }
  let requests : ExecutionRequests := ⟨#[], #[], #[], #[], #[]⟩
  let consts := HashConsts.literals
  let header : Header := payloadHeader (m := Id) consts payload zero requests
  let digest : Hash32 := KeccakQuery.keccak (m := Id) (Rlp.encodeOf header)
  let request : NewPayloadRequest := ⟨{ payload with blockHash := digest }, #[], zero, requests⟩
  let emptyWire :=
    { request with executionPayload := { payload with transactions := #[ByteArray.empty] } }
  match preparePayloadGasWidth (m := Id) consts request,
      preparePayloadGasWidth (m := Id) consts emptyWire with
  | .ok block, .error (.emptyTransaction 0) => block.val.header.gasLimit == 2 ^ 64 - 1
  | _, _ => false

section OrderedPayloadHandoffControls

/-- A state monad whose trace holds, newest first, the SHA-256 digest of each keccak
preimage as `Sum.inl` and each block callback observation as `Sum.inr`. -/
private abbrev HandoffProbe := StateM (List (Sum (FixedBytes 32) Bool))

/-- Answer each keccak query with `keccak256` and record the SHA-256 digest of its
preimage at the front of the trace. -/
private local instance : KeccakQuery HandoffProbe where
  keccak input := do
    modify (Sum.inl (sha256 input) :: ·)
    pure (keccak256 input)

/-- Control helper: the hash whose big-endian value is `value` modulo `2 ^ 256`. -/
private def handoffHash (value : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat value)

/-- Control helper: the base payload of the handoff guards. It has block number 43, gas
limit 8000000, timestamp 25, base fee 7, slot number 17 and three bytes of extra data. It
has no transactions or withdrawals and an empty block access list, and its other fields
are zero. -/
private def handoffPayload : ExecutionPayload :=
  { parentHash := handoffHash 0, feeRecipient := Address.ofNat 0, stateRoot := handoffHash 0
    receiptsRoot := handoffHash 0
    logsBloom := FixedBytes.ofNat 0, prevRandao := FixedBytes.ofNat 0
    blockNumber := U64.ofNat 43, gasLimit := U64.ofNat 8000000, gasUsed := U64.ofNat 0
    timestamp := U64.ofNat 25
    extraData := ByteArray.mk #[0x11, 0, 0x80], baseFeePerGas := U256.ofNat 7
    blockHash := handoffHash 0, transactions := #[], withdrawals := #[], blobGasUsed := U64.ofNat 0
    excessBlobGas := U64.ofNat 0, blockAccessList := ByteArray.empty, slotNumber := U64.ofNat 17 }

/-- Control helper: the withdrawal with index 3, validator index 9, address 7 and amount
`0x01020304`. -/
private def handoffWithdrawal : Withdrawal :=
  ⟨U64.ofNat 3, U64.ofNat 9, Address.ofNat 7, U64.ofNat 0x01020304⟩

/-- Control helper: the first entry of `handoffHistory` and the parent hash of the parent
header in `handoffContext`. -/
private def handoffFirstHash : Hash32 :=
  handoffHash 0x39e0002b3b97a2c5187910765ed5ab283163e38542fceaa7aa63f97bebf80643

/-- Control helper: the block hash history of `handoffContext`, with `handoffFirstHash`
before a second fixed hash. -/
private def handoffHistory : Array Hash32 :=
  #[handoffFirstHash,
    handoffHash 0xc92a6ef1fb9391da8c4e9d468677361ed687d93e6226bf97db585174e5dbd7f5]

/-- Control helper: the chain context with chain ID `0x0102030405060708` and the history
`handoffHistory`. Its BPO5 parent header has number 42, state root `handoffHash 42` and
parent hash `handoffFirstHash`, and its other fields are zero or empty. -/
private def handoffContext : ChainContext :=
  ⟨U64.ofNat 0x0102030405060708, handoffHistory, .bpo5
    { parentHash := handoffFirstHash, ommersHash := handoffHash 0, coinbase := Address.ofNat 0
      stateRoot := handoffHash 42, transactionsRoot := handoffHash 0, receiptRoot := handoffHash 0
      bloom := FixedBytes.ofNat 0, difficulty := 0, number := 42, gasLimit := 0, gasUsed := 0
      timestamp := U256.ofNat 0, extraData := Bytes.empty, prevRandao := FixedBytes.ofNat 0
      nonce := FixedBytes.ofNat 0, baseFeePerGas := 0, withdrawalsRoot := handoffHash 0
      blobGasUsed := U64.ofNat 0, excessBlobGas := U64.ofNat 0
      parentBeaconBlockRoot := handoffHash 0, requestsHash := handoffHash 0 }⟩

/-- Control helper: the new-payload request for `payload` with `versionedHashes`, a zero
parent beacon block root and empty execution requests. -/
private def handoffRequest (payload : ExecutionPayload) (versionedHashes : Array Hash32 := #[]) :
    NewPayloadRequest :=
  ⟨payload, versionedHashes, handoffHash 0, ⟨#[], #[], #[], #[], #[]⟩⟩

/-- Control helper: `HashConsts.literals` with the transfer topic `handoffHash 73`. -/
private def handoffConsts : HashConsts :=
  {HashConsts.literals with transferTopic := handoffHash 73}

/-- Control helper: the pre-state with one account, at address 77, with nonce 29, balance
37 and code hash `handoffHash 61`. Storage reads return zero, code reads return empty code
and the state root action returns the zero hash. No action queries keccak. -/
private def handoffProvider : PreState HandoffProbe :=
  ⟨fun address ↦ pure (.ok (if address == Address.ofNat 77 then
    some ⟨29, U256.ofNat 37, handoffHash 61⟩ else none)),
   fun _ _ ↦ pure (.ok U256.zero), fun _ ↦ pure (.ok ByteArray.empty),
   fun _ ↦ pure (.ok (handoffHash 0))⟩

/-- Control helper: observe the reached wide block and supplied arguments before returning a
typed block error. -/
private def observePayloadHandoff (consts : HashConsts) (block : Block)
    (_ : block.header.gasLimit < 2 ^ 64) (pre : PreState HandoffProbe) (ctx : ChainContext) :
    HandoffProbe (CheckedResult BlockError BlockDiff) := do
  let account ← pre.getAccount? (Address.ofNat 77)
  let receivedAccount := match account with
    | .ok (some found) =>
      found.nonce == 29 && found.balance == U256.ofNat 37 && found.codeHash == handoffHash 61
    | _ => false
  let receivedArguments := block.header.gasLimit == 2 ^ 64 - 1 &&
    sha256 (Rlp.encodeOf block.header) ==
      FixedBytes.ofNat 0xf98a0c65756ff289b0ea1a3ad9d13708a96a51ce487a1f8b42413d60e55c55db &&
    block.transactions.isEmpty && block.ommers.isEmpty &&
    block.withdrawals.map Rlp.encodeOf == #[Rlp.encodeOf handoffWithdrawal] &&
    consts.emptyCodeHash == handoffConsts.emptyCodeHash &&
    consts.emptyTrieRoot == handoffConsts.emptyTrieRoot &&
    consts.emptyOmmerHash == handoffConsts.emptyOmmerHash &&
    consts.transferTopic == handoffConsts.transferTopic &&
    ctx.chainId == U64.ofNat 0x0102030405060708 && ctx.blockHashes == handoffHistory &&
    sha256 (Rlp.encodeOf ctx.parentHeader) ==
      FixedBytes.ofNat 0x4a3b22848425a32d19df6f9b23a6baa88432d5d89b6f1bf0d8b353872fb000e8 &&
    receivedAccount
  modify (Sum.inr receivedArguments :: ·)
  pure (.ok (.error (.balGasLimitExceeded 29 31)))

/-- Control helper: run `executePreparedPayloadGasWidth` on `req` with `handoffConsts`,
`handoffProvider`, `handoffContext` and the block callback `observePayloadHandoff` from an
empty trace. Return the result and the final trace, newest entry first. -/
private def runPayloadHandoff (req : NewPayloadRequest) :=
  (executePreparedPayloadGasWidth handoffConsts req handoffProvider handoffContext
    observePayloadHandoff).run []

/-- Control helper: the trace entry of a keccak query whose preimage has the SHA-256 digest
`digest`. -/
private def handoffQuery (digest : Nat) : Sum (FixedBytes 32) Bool :=
  Sum.inl (FixedBytes.ofNat digest)

/-- Control helper: the trace entry of the keccak query that hashes the empty block access
list. -/
private def handoffEmptyAccessList : Sum (FixedBytes 32) Bool :=
  handoffQuery 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855

#guard
  let req := handoffRequest {handoffPayload with transactions := #[ByteArray.mk #[0x7f]]}
  match checkVersionedHashes req, runPayloadHandoff req with
  | .error (.invalidVersionedHashes (some (0, .unsupported 0x7f))),
      (.ok (.error (.payload .invalidBlockHash)), trace) =>
    trace.reverse ==
      [handoffQuery 0x673938dc3e33018d774b31291b83e031df301592579352a3baf12a0d0c4090f8,
        handoffEmptyAccessList,
        handoffQuery 0x272f588f52763e420e51686444b1c2a1a932924f1c1f71ca5afb249c158b8631]
  | _, _ => false

#guard
  let payload := {handoffPayload with
    blockHash := handoffHash 0x7a6ff8219a293629326e2b8996618000035299f0da0abfe4e70b7b4f98e8f1f9}
  let req := handoffRequest payload #[handoffHash (2 ^ 248)]
  match runPayloadHandoff req with
  | (.ok (.error (.payload (.invalidVersionedHashes none))), trace) =>
    trace.reverse == [handoffEmptyAccessList,
      handoffQuery 0xf69f1a2045cba7df19c75e0fbf7358f84160200e7d9e9224cb11a506cd74079e]
  | _ => false

#guard
  let payload := {handoffPayload with
    gasLimit := U64.ofNat (2 ^ 64 - 1), withdrawals := #[handoffWithdrawal]
    blockHash := handoffHash 0x62f4864b55c6a7badbcd70bb669082af3ff66d42fe661f4b3552dad8fc6ebada}
  let withdrawalQuery :=
    handoffQuery 0x83b5c89f6b317d3a928cd8ec2290043e28a72214d105485bccb3f6b219f52f39
  match runPayloadHandoff (handoffRequest payload) with
  | (.ok (.error (.block (.balGasLimitExceeded 29 31))), trace) =>
    trace.reverse == [withdrawalQuery, handoffEmptyAccessList,
      handoffQuery 0xf98a0c65756ff289b0ea1a3ad9d13708a96a51ce487a1f8b42413d60e55c55db,
      withdrawalQuery, handoffEmptyAccessList, Sum.inr true]
  | _ => false

end OrderedPayloadHandoffControls

end STFSpec.Stateless
