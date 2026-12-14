/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Block
import STFSpec.Block.Header
import STFSpec.Block.RequestsHash
import STFSpec.Block.TransactionEnvelope
import STFSpec.Block.WithdrawalRlp
import STFSpec.Commit.Root
import STFSpec.Stateless.ExecutionRequestsWire
import STFSpec.Stateless.Payload
import STFSpec.Stateless.PayloadError

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Implied execution payload header and block

Library `EthStateless`. Build the ordered R7 commitments before projecting the
complete Amsterdam header and converting the ordered block transactions. EELS
`src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:23–122`.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` R7 and §§3–4, 7.
-/

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Hash

private abbrev PositionMap := Std.ExtTreeMap Nibbles ByteArray

private def positionKey (position : Nat) : Nibbles :=
  bytesToNibbleList (Rlp.encode (Rlp.ofNat position))

private def positionStep {α : Type} (encode : α → ByteArray)
    (state : Nat × PositionMap) (item : α) : Nat × PositionMap :=
  (state.1 + 1, state.2.insert (positionKey state.1) (encode item))

private def arrayPositionMap {α : Type} (encode : α → ByteArray)
    (items : Array α) : PositionMap :=
  (items.foldl (positionStep encode) (0, ∅)).2

private def referencePositionMap (wires : List ByteArray) : PositionMap :=
  wires.zipIdx.foldl (fun map (wire, position) ↦ map.insert (positionKey position) wire) ∅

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

private theorem arrayPositionMap_eq {α : Type} (encode : α → ByteArray)
    (items : Array α) :
    arrayPositionMap encode items = referencePositionMap (items.toList.map encode) := by
  unfold arrayPositionMap referencePositionMap
  rw [← Array.foldl_toList]
  exact positionFold_eq _ _ _ _

section

variable (consts : HashConsts)

local notation "EMPTY_OMMER_HASH" => consts.emptyOmmerHash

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

private def payloadHeader {m : Type → Type} [Monad m] [KeccakQuery m]
    (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) : m Header := do
  let transactionsRoot ← mathRoot consts.emptyTrieRoot (arrayPositionMap id payload.transactions)
  let withdrawalsRoot ← mathRoot consts.emptyTrieRoot
    (arrayPositionMap Rlp.encodeOf payload.withdrawals)
  let requestsHash := computeRequestsHash (encodeExecutionRequests requests).toList
  let blockAccessListHash ← KeccakQuery.keccak payload.blockAccessList
  pure (payloadHeaderFields consts payload parentBeaconBlockRoot transactionsRoot withdrawalsRoot
    requestsHash blockAccessListHash)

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
  simp only [payloadHeader, arrayPositionMap_eq, List.map_id]

private theorem payloadHeaderFields_commitments (payload : ExecutionPayload)
    (parentBeaconBlockRoot transactionsRoot withdrawalsRoot requestsHash
      blockAccessListHash : Hash32) :
    let h := payloadHeaderFields consts payload parentBeaconBlockRoot transactionsRoot
      withdrawalsRoot requestsHash blockAccessListHash
    h.transactionsRoot = transactionsRoot ∧ h.withdrawalsRoot = withdrawalsRoot ∧
      h.requestsHash = requestsHash ∧ h.blockAccessListHash = blockAccessListHash ∧
      h.parentBeaconBlockRoot = parentBeaconBlockRoot ∧ h.ommersHash = EMPTY_OMMER_HASH :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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

end

end STFSpec.Stateless

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Hash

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

private theorem payloadTransactionToBlockTransaction_typed (wire : ByteArray)
    (low : (wire[0]?.getD 0).toNat < 192) :
    payloadTransactionToBlockTransaction wire = .ok (.typed wire) := by
  cases head : wire[0]? with
  | none => simp only [payloadTransactionToBlockTransaction, head]
  | some tag =>
    simp only [head, Option.getD_some] at low
    simp only [payloadTransactionToBlockTransaction, head, Nat.not_le.mpr low, ↓reduceIte]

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

private def convertIndexed (base : Nat) (wires : List ByteArray) :
    Except PayloadError (List BlockTx) :=
  wires.zipIdx base |>.mapM fun (wire, position) ↦
    (payloadTransactionToBlockTransaction wire).mapError (.legacyDecode position)

private theorem convertIndexed_cons (base : Nat) (wire : ByteArray) (wires : List ByteArray) :
    convertIndexed base (wire :: wires) = (do
      let first ← (payloadTransactionToBlockTransaction wire).mapError (.legacyDecode base)
      let rest ← convertIndexed (base + 1) wires
      pure (first :: rest)) := by
  simp only [convertIndexed, List.zipIdx_cons, List.mapM_cons]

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

private def payloadBlock {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) : m (Except PayloadError Block) := do
  let header ← payloadHeader consts payload parentBeaconBlockRoot requests
  pure ((convertIndexed 0 payload.transactions.toList).map fun converted ↦
    ⟨header, converted.toArray, #[], payload.withdrawals⟩)

private theorem payloadBlock_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) :
    payloadBlock (m := m) consts payload parentBeaconBlockRoot requests = (do
      let header ← payloadHeader consts payload parentBeaconBlockRoot requests
      pure ((convertIndexed 0 payload.transactions.toList).map fun converted ↦
        ⟨header, converted.toArray, #[], payload.withdrawals⟩)) := rfl

private theorem payloadBlock_ok {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) (transactions : List BlockTx)
    (converted : convertIndexed 0 payload.transactions.toList = .ok transactions) :
    payloadBlock (m := m) consts payload parentBeaconBlockRoot requests = (do
      let header ← payloadHeader consts payload parentBeaconBlockRoot requests
      pure (.ok ⟨header, transactions.toArray, #[], payload.withdrawals⟩)) := by
  simp only [payloadBlock_eq, converted, Except.map]

private theorem payloadBlock_error {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (payload : ExecutionPayload) (parentBeaconBlockRoot : Hash32)
    (requests : ExecutionRequests) (problem : PayloadError)
    (rejected : convertIndexed 0 payload.transactions.toList = .error problem) :
    payloadBlock (m := m) consts payload parentBeaconBlockRoot requests = (do
      let _ ← payloadHeader consts payload parentBeaconBlockRoot requests
      pure (.error problem)) := by
  simp only [payloadBlock_eq, rejected, Except.map]

end STFSpec.Stateless
