/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.TransactionEnvelope
import STFSpec.Stateless.Payload
import STFSpec.Stateless.PayloadError

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Payload versioned hashes

Library `EthStateless`. The guard decodes each reached transaction and compares
its complete ordered blob-hash sequence with the request. The checked adapter
retains a reached decode failure as a typed payload diagnostic.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` R7 and §7.
-/

namespace STFSpec.Stateless

open STFSpec.Base STFSpec.Block

private abbrev DecodeFailure := Nat × TxDecodeError

private def decodeAt (index : Nat) (wire : ByteArray) : Except DecodeFailure Transaction :=
  (decodeTransaction (.typed wire)).mapError (fun error ↦ (index, error))

private def blobHashes : Transaction → Array VersionedHash
  | .blob tx => tx.blobVersionedHashes
  | _ => #[]

private def collectStep (acc : Nat × Array VersionedHash) (wire : ByteArray) :
    Except DecodeFailure (Nat × Array VersionedHash) := do
  let tx ← decodeAt acc.1 wire
  pure (acc.1 + 1, acc.2 ++ blobHashes tx)

private def collectHashes (wires : Array ByteArray) : Except DecodeFailure (Array VersionedHash) :=
  (wires.foldlM collectStep (0, #[])).map Prod.snd

/-- Compare the requested hashes after successful ordered envelope decoding.
EELS `src/ethereum/forks/amsterdam/execution_engine/new_payload.py:45–67`. -/
def isValidVersionedHashes (req : NewPayloadRequest) : Bool :=
  match collectHashes req.executionPayload.transactions with
  | .error _ => false
  | .ok hashes => hashes == req.versionedHashes

private def decodeModel (index : Nat) : List ByteArray → Except DecodeFailure (List Transaction)
  | [] => .ok []
  | wire :: wires => do
    let tx ← decodeAt index wire
    let txs ← decodeModel (index + 1) wires
    pure (tx :: txs)

private theorem collectStepModel (wires : List ByteArray) (index : Nat)
    (hashes : Array VersionedHash) :
    ((wires.foldlM collectStep (index, hashes)).map (fun acc ↦ acc.2.toList)) =
      (decodeModel index wires).map (fun txs ↦ hashes.toList ++ txs.flatMap
        (fun tx ↦ (blobHashes tx).toList)) := by
  induction wires generalizing index hashes with
  | nil => simp [decodeModel, Except.map, pure, Except.pure]
  | cons wire wires ih =>
    cases hTx : decodeAt index wire with
    | error err => simp [decodeModel, collectStep, hTx, bind, Except.bind, Except.map]
    | ok tx =>
      simp only [List.foldlM_cons, collectStep, hTx, bind, Except.bind, pure, Except.pure]
      rw [ih]
      cases hRest : decodeModel (index + 1) wires <;>
        simp [decodeModel, hTx, hRest, bind, Except.bind, Except.map, pure, Except.pure,
          List.append_assoc]

private theorem observeCollected (result : Except DecodeFailure (Nat × Array VersionedHash)) :
    (result.map Prod.snd).map Array.toList = result.map (fun acc ↦ acc.2.toList) := by
  cases result <;> rfl

private theorem collectHashesModel (wires : Array ByteArray) :
    (collectHashes wires).map Array.toList =
      (decodeModel 0 wires.toList).map
        (fun txs ↦ txs.flatMap (fun tx ↦ (blobHashes tx).toList)) := by
  have observed := collectStepModel wires.toList 0 #[]
  rw [Array.foldlM_toList] at observed
  simpa only [collectHashes, observeCollected, Array.toList_empty, List.nil_append]
    using observed

private theorem versionedHashes_iff (req : NewPayloadRequest) :
    isValidVersionedHashes req = true ↔
      ∃ txs, decodeModel 0 req.executionPayload.transactions.toList = .ok txs ∧
        txs.flatMap (fun tx ↦ (blobHashes tx).toList) = req.versionedHashes.toList := by
  have observed := collectHashesModel req.executionPayload.transactions
  unfold isValidVersionedHashes
  cases hRuntime : collectHashes req.executionPayload.transactions <;>
    cases hModel : decodeModel 0 req.executionPayload.transactions.toList <;>
    simp [hRuntime, hModel, Except.map] at observed ⊢
  rw [← observed]
  exact ⟨fun h ↦ congrArg Array.toList h, Array.toList_inj.mp⟩

/-- Check the requested versioned hashes and keep a decode failure as a diagnostic. The first
decode failure, at transaction `index` with `error`, gives
`invalidVersionedHashes (some (index, error))`. A successful collection that differs from
`req.versionedHashes` gives `invalidVersionedHashes none`. EELS returns `False` in both cases
and has no counterpart of the index and error. EELS
`src/ethereum/forks/amsterdam/execution_engine/new_payload.py:45–67` at the pin. -/
private def checkVersionedHashesImpl (req : NewPayloadRequest) : Except PayloadError Unit :=
  match collectHashes req.executionPayload.transactions with
  | .error (index, error) => .error (.invalidVersionedHashes (some (index, error)))
  | .ok hashes =>
    if hashes == req.versionedHashes then .ok () else .error (.invalidVersionedHashes none)

/-- `checkVersionedHashesImpl` succeeds exactly when the public `isValidVersionedHashes` is
`true`. -/
private theorem checkVersionedHashes_erases (req : NewPayloadRequest) :
    (checkVersionedHashesImpl req).isOk = isValidVersionedHashes req := by
  delta checkVersionedHashesImpl isValidVersionedHashes
  cases collectHashes req.executionPayload.transactions with
  | error failure =>
    cases failure
    rfl
  | ok hashes =>
    change (if hashes == req.versionedHashes then (Except.ok () : Except PayloadError Unit)
      else .error (.invalidVersionedHashes none)).isOk = (hashes == req.versionedHashes)
    cases hashes == req.versionedHashes <;> rfl

/-- `checkVersionedHashesImpl` returns `invalidVersionedHashes (some (index, error))` exactly when
collecting the hashes fails at `index` with `error`. -/
private theorem checkVersionedHashes_decoder_failure (req : NewPayloadRequest)
    (index : Nat) (error : TxDecodeError) :
    checkVersionedHashesImpl req = .error (.invalidVersionedHashes (some (index, error))) ↔
      collectHashes req.executionPayload.transactions = .error (index, error) := by
  cases observed : collectHashes req.executionPayload.transactions with
  | error failure =>
    obtain ⟨_, _⟩ := failure
    simp [checkVersionedHashesImpl, observed]
  | ok hashes =>
    cases same : hashes == req.versionedHashes <;> simp [checkVersionedHashesImpl, observed, same]

/-- `checkVersionedHashesImpl` returns `invalidVersionedHashes none` exactly when collecting the
hashes succeeds with a sequence that differs from `req.versionedHashes`. -/
private theorem checkVersionedHashes_mismatch (req : NewPayloadRequest) :
    checkVersionedHashesImpl req = .error (.invalidVersionedHashes none) ↔
      ∃ (hashes : Array VersionedHash),
        collectHashes req.executionPayload.transactions = .ok hashes ∧
          hashes.toList ≠ req.versionedHashes.toList := by
  cases observed : collectHashes req.executionPayload.transactions with
  | error failure =>
    simp [checkVersionedHashesImpl, observed]
  | ok hashes =>
    by_cases same : hashes = req.versionedHashes <;>
      simp [checkVersionedHashesImpl, observed, same]

/-- Return `.ok ()` when every wire decodes and the collected blob hashes equal
`req.versionedHashes`. Return `invalidVersionedHashes (some (index, error))` for the first
decode failure, at transaction `index` with `error`, and `invalidVersionedHashes none` for a
different sequence.
EELS `src/ethereum/forks/amsterdam/execution_engine/new_payload.py:45–67` at the pin. -/
def checkVersionedHashes (req : NewPayloadRequest) : Except PayloadError Unit :=
  checkVersionedHashesImpl req

/-- If `decodeModel index wires` succeeds, every wire in `wires` decodes with
`decodeTransaction`. -/
private theorem decodeModel_ok_member (index : Nat) (wires : List ByteArray)
    (txs : List Transaction) (decoded : decodeModel index wires = .ok txs) :
    ∀ wire ∈ wires, ∃ tx, decodeTransaction (.typed wire) = .ok tx := by
  induction wires generalizing index txs with
  | nil => simp
  | cons first rest ih =>
    cases firstResult : decodeTransaction (.typed first) with
    | error problem =>
      simp only [decodeModel, decodeAt, firstResult, Except.mapError, bind, Except.bind,
        reduceCtorEq] at decoded
    | ok firstTx =>
      cases restResult : decodeModel (index + 1) rest with
      | error problem =>
        simp only [decodeModel, decodeAt, firstResult, restResult, Except.mapError, bind,
          Except.bind, reduceCtorEq] at decoded
      | ok restTxs =>
        intro wire member
        rcases List.mem_cons.mp member with rfl | inRest
        · exact ⟨firstTx, firstResult⟩
        · exact ih (index + 1) restTxs restResult wire inRest

/-- If `checkVersionedHashes req` returns `.ok ()`, every transaction wire of the request
decodes with `decodeTransaction`. -/
theorem checkVersionedHashes_ok_member (req : NewPayloadRequest)
    (accepted : checkVersionedHashes req = .ok ()) :
    ∀ wire ∈ req.executionPayload.transactions.toList,
      ∃ tx, decodeTransaction (.typed wire) = .ok tx := by
  change checkVersionedHashesImpl req = .ok () at accepted
  have acceptedBool : isValidVersionedHashes req = true := by
    rw [← checkVersionedHashes_erases, accepted]
    rfl
  obtain ⟨txs, decoded, _⟩ := (versionedHashes_iff req).mp acceptedBool
  exact decodeModel_ok_member 0 req.executionPayload.transactions.toList txs decoded

end STFSpec.Stateless
