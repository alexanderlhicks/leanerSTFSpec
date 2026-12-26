/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes
import STFSpec.Precompiles.KzgVersionedHash
import STFSpec.Precompiles.PointEvaluationConstants
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.Precompile

/-!
# Point evaluation wire fields

Library `EthPrecompiles`. Split the admitted input into five packed byte fields
and encode the two words returned on success. The private route checks the wire
and charge before using a supplied typed verifier.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§3–5 and 7.
-/

namespace STFSpec.Precompiles.PointEvaluation

open STFSpec.Base STFSpec.Vm.Core

/-- Packed bytes whose size is exactly `width`. -/
private abbrev WireField (width : Nat) := {bytes : Bytes // bytes.size = width}

/-- The five input fields in source order, at widths 32, 32, 32, 48 and 48. -/
private structure InputFields where
  versionedHash : WireField 32
  z : WireField 32
  y : WireField 32
  commitment : WireField 48
  proof : WireField 48

/-- Copy the bytes from `start` up to `stop`, with the width proof for `stop - start`. -/
private def exactField (data : Bytes) (start stop : Nat) (fits : stop ≤ data.size) :
    WireField (stop - start) :=
  ⟨data.extract start stop, by rw [Bytes.size_extract, Nat.min_eq_left fits]⟩

/-- Read the five fields after the caller establishes the input width.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:47–51`. -/
private def splitInput (data : Bytes) (length : data.size = 192) : InputFields where
  versionedHash := exactField data 0 32 (by omega)
  z := exactField data 32 64 (by omega)
  y := exactField data 64 96 (by omega)
  commitment := exactField data 96 144 (by omega)
  proof := exactField data 144 192 (by omega)

/-- Each packed field contains exactly the bytes from its input window. -/
private theorem splitInput_toList (data : Bytes) (length : data.size = 192) :
    let fields := splitInput data length
    fields.versionedHash.val.toList = data.toList.take 32 ∧
      fields.z.val.toList = (data.toList.drop 32).take 32 ∧
      fields.y.val.toList = (data.toList.drop 64).take 32 ∧
      fields.commitment.val.toList = (data.toList.drop 96).take 48 ∧
      fields.proof.val.toList = (data.toList.drop 144).take 48 := by
  simp [splitInput, exactField, Bytes.toList_extract]

/-- Encode the blob field count and scalar modulus as two big-endian words.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:69–72`. -/
private def successOutput : Bytes :=
  (FixedBytes.ofNat fieldElementsPerBlob : FixedBytes 32).toBytes ++
    (FixedBytes.ofNat blsModulus : FixedBytes 32).toBytes

/-- The first 32 bytes are the big-endian bytes of `fieldElementsPerBlob`, and the last 32
are those of `blsModulus`. -/
private theorem successOutput_eq : successOutput =
    Bytes.generate 32 (fun i ↦ UInt8.ofNat (fieldElementsPerBlob >>> (8 * (31 - i)))) ++
      Bytes.generate 32 (fun i ↦ UInt8.ofNat (blsModulus >>> (8 * (31 - i)))) := by
  simp only [successOutput, FixedBytes.toBytes_ofNat]

/-- The success output has 64 bytes. -/
private theorem successOutput_size : successOutput.size = 64 := by
  simp only [successOutput, Bytes.size_append, FixedBytes.size_toBytes]

#guard
  let data := Bytes.generate 192 UInt8.ofNat
  let fields := splitInput data (Bytes.size_generate 192 UInt8.ofNat)
  fields.versionedHash.val.toList == (List.range' 0 32).map UInt8.ofNat &&
    fields.z.val.toList == (List.range' 32 32).map UInt8.ofNat &&
    fields.y.val.toList == (List.range' 64 32).map UInt8.ofNat &&
    fields.commitment.val.toList == (List.range' 96 48).map UInt8.ofNat &&
    fields.proof.val.toList == (List.range' 144 48).map UInt8.ofNat

#guard successOutput.toList == List.replicate 30 0 ++ [0x10, 0x00,
  0x73, 0xed, 0xa7, 0x53, 0x29, 0x9d, 0x7d, 0x48,
  0x33, 0x39, 0xd8, 0x08, 0x09, 0xa1, 0xd8, 0x05,
  0x53, 0xbd, 0xa4, 0x02, 0xff, 0xfe, 0x5b, 0xfe,
  0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01]

/-! ## Paid route -/

/-- A pure verifier of the commitment, `z`, `y` and proof bytes, in that order, whose
typed error has type `ε`. -/
private abbrev Verify (ε : Type) :=
  ByteArray → ByteArray → ByteArray → ByteArray → Except ε Bool

/-- A precompile result with its `MeterOk` proof for the entry meter `entry`. -/
private abbrev Certified (entry : GasMeter) := {r : PrecompileResult // MeterOk entry r}

/-- The meter `paid` has at most the execution gas of `entry` and agrees with `entry` in
every other field. -/
private abbrev PaidFrom (entry paid : GasMeter) :=
  paid.gasLeft ≤ entry.gasLeft ∧ { paid with gasLeft := entry.gasLeft } = entry

/-- Delay the call of `verify` on the commitment, `z`, `y` and proof fields, in that order.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:60`. -/
private def typedVerifier {ε : Type} (verify : Verify ε) (fields : InputFields) :
    Unit → Except ε Bool :=
  fun () ↦ verify fields.commitment.val.toByteArray
    fields.z.val.toByteArray fields.y.val.toByteArray
    fields.proof.val.toByteArray

/-- Whether the versioned hash of the commitment field equals the versioned-hash field.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:55`. -/
private def versionedMatches (fields : InputFields) : Bool :=
  let commitment := fields.commitment.val.toByteArray
  (Kzg.commitmentToVersionedHash commitment).toBytes == fields.versionedHash.val

/-- The halt with `reason`, whose `MeterOk` proof is `True.intro`. -/
private def halt (entry : GasMeter) (reason : ExceptionalHalt) : Certified entry :=
  ⟨.halt reason, True.intro⟩

/-- After payment, return the paid meter `charged` and the success output if `hashMatches`
holds and `attempt` returns `true`. Otherwise halt with `.kzgProofError`. The proof
`bounded` certifies the success.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:55–72`. -/
private def certifiedPaid {ε : Type} (entry charged : GasMeter)
    (bounded : PaidFrom entry charged) (hashMatches : Bool)
    (attempt : Unit → Except ε Bool) : Certified entry :=
  if hashMatches then
    match attempt () with
    | .ok true => ⟨.ok charged successOutput, bounded⟩
    | .ok false | .error _ => halt entry .kzgProofError
  else halt entry .kzgProofError

/-- The same stages as `certifiedPaid` without the meter proof. -/
private def rawPaid {ε : Type} (charged : GasMeter) (hashMatches : Bool)
    (attempt : Unit → Except ε Bool) : PrecompileResult :=
  if hashMatches then
    match attempt () with
    | .ok true => .ok charged successOutput
    | .ok false | .error _ => .halt .kzgProofError
  else .halt .kzgProofError

/-- Erasing the proof from `certifiedPaid` gives `rawPaid` on the same meter, hash result
and attempt. -/
private theorem paidProjection {ε : Type} (entry charged : GasMeter)
    (bounded : PaidFrom entry charged) (hashMatches : Bool)
    (attempt : Unit → Except ε Bool) :
    (certifiedPaid entry charged bounded hashMatches attempt).val =
      rawPaid charged hashMatches attempt := by
  cases hashMatches
  · rfl
  · cases h : attempt () with
    | error problem => simp [certifiedPaid, rawPaid, h, halt]
    | ok accepted => cases accepted <;> simp [certifiedPaid, rawPaid, h, halt]

/-- A successful `chargeGas` returns a meter that satisfies `PaidFrom` for its input. -/
private theorem chargeBounds (entry : GasMeter) (price : Nat) (charged : GasMeter)
    (paid : chargeGas entry price = .ok charged) : PaidFrom entry charged := by
  by_cases affordable : price ≤ entry.gasLeft
  · rw [chargeGas_of_le _ _ affordable] at paid
    cases paid
    exact ⟨Nat.sub_le _ _, by cases entry <;> rfl⟩
  · rw [(chargeGas_eq_error_iff entry price .outOfGas).2
      ⟨Nat.lt_of_not_ge affordable, rfl⟩] at paid
    cases paid

/-- Charge `price` on `entry`. A failed charge halts with its error. A successful charge
passes the paid meter and its `PaidFrom` proof to `after`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:54`. -/
private def withCharge (entry : GasMeter) (price : Nat)
    (after : (charged : GasMeter) → PaidFrom entry charged → Certified entry) :
    Certified entry :=
  match observed : chargeGas entry price with
  | .error failure => halt entry failure
  | .ok charged => after charged (chargeBounds entry price charged observed)

/-- If each result of `after` erases to `raw` of its meter, then the erased `withCharge`
halts with the charge error or applies `raw` to the paid meter. -/
private theorem chargeProjection (entry : GasMeter) (price : Nat)
    (after : (charged : GasMeter) → PaidFrom entry charged → Certified entry)
    (raw : GasMeter → PrecompileResult)
    (project : ∀ charged bounded, (after charged bounded).val = raw charged) :
    (withCharge entry price after).val =
      match chargeGas entry price with
      | .error failure => .halt failure
      | .ok charged => raw charged := by
  unfold withCharge
  split
  · rename_i failure observed
    rw [observed]
    rfl
  · rename_i reached observed
    have result := congrArg (fun answer : Except ExceptionalHalt GasMeter ↦
      match answer with
      | .error failure => PrecompileResult.halt failure
      | .ok charged => raw charged) observed
    exact (project _ _).trans result.symm

/-- Check the width, debit execution gas, then check the versioned hash and the supplied proof.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:43–72`. -/
private def certifiedRoute {ε : Type} (verify : Verify ε) (price : Nat) (data : Bytes)
    (entry : GasMeter) : Certified entry :=
  if width : data.size = 192 then
    let fields := splitInput data width
    withCharge entry price fun charged bounded ↦
      certifiedPaid entry charged bounded (versionedMatches fields) (typedVerifier verify fields)
  else halt entry .kzgProofError

/-- The same stages with the meter certificate erased. -/
private def rawRoute {ε : Type} (verify : Verify ε) (price : Nat) (data : Bytes)
    (entry : GasMeter) : PrecompileResult :=
  if width : data.size = 192 then
    let fields := splitInput data width
    match chargeGas entry price with
    | .error failure => .halt failure
    | .ok charged => rawPaid charged (versionedMatches fields) (typedVerifier verify fields)
  else .halt .kzgProofError

/-- The certified and raw routes return the same complete result. -/
private theorem routeProjection {ε : Type} (verify : Verify ε) (price : Nat) (data : Bytes)
    (entry : GasMeter) :
    (certifiedRoute verify price data entry).val = rawRoute verify price data entry := by
  by_cases width : data.size = 192
  · simp only [certifiedRoute, rawRoute, dite_eq_left width]
    exact chargeProjection _ _ _ _ fun charged bounded ↦
      paidProjection entry charged bounded _ _
  · simp only [certifiedRoute, rawRoute, dite_eq_right width, halt]

/-- The precompile entry runs `certifiedRoute` at the price
`cfg.costs.precompilePointEvaluation` and erases its proof through `map` in `m`. -/
private def route {m : Type → Type} [Monad m] {ε : Type} (verify : Verify ε)
    (cfg : VmConfig) : PrecompileFn m :=
  fun data entry ↦
    Subtype.val <$>
      (pure (certifiedRoute verify cfg.costs.precompilePointEvaluation data entry) : m _)

/-- In every monad, the pure certified action witnesses that `route` satisfies
`MeterOk entry` (Q83). -/
private theorem routeSatisfies {m : Type → Type} [Monad m] {ε : Type} (verify : Verify ε)
    (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    SatisfiesM (MeterOk entry) (route (m := m) verify cfg data entry) :=
  ⟨pure (certifiedRoute verify cfg.costs.precompilePointEvaluation data entry), rfl⟩

/-- In a lawful monad the projected action is the pure raw result. -/
private theorem routeToPure {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (verify : Verify ε) (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    route (m := m) verify cfg data entry =
      pure (rawRoute verify cfg.costs.precompilePointEvaluation data entry) := by
  change (Subtype.val <$>
    (pure (certifiedRoute verify cfg.costs.precompilePointEvaluation data entry) :
      m (Certified entry))) = _
  rw [map_pure, routeProjection]

/-- An input whose size is not 192 halts with `.kzgProofError` for every verifier, price
and meter. -/
private theorem routeWrongWidth {ε : Type} (verify : Verify ε) (price : Nat) (data : Bytes)
    (entry : GasMeter) (wrong : data.size ≠ 192) :
    (certifiedRoute verify price data entry).val = .halt .kzgProofError := by
  simp only [certifiedRoute, dite_eq_right wrong, halt]

/-- A 192-byte input with less execution gas than `price` halts with `.outOfGas` for every
verifier and versioned-hash field. -/
private theorem routeDenied {ε : Type} (verify : Verify ε) (price : Nat) (data : Bytes)
    (entry : GasMeter) (width : data.size = 192) (short : entry.gasLeft < price) :
    (certifiedRoute verify price data entry).val = .halt .outOfGas := by
  rw [routeProjection]
  simp only [rawRoute, dite_eq_left width, (chargeGas_eq_error_iff _ _ _).2 ⟨short, rfl⟩]

/-- A failed hash check makes `rawPaid` halt with `.kzgProofError`. -/
private theorem rawPaidMismatch {ε : Type} (charged : GasMeter) (checkHash : Bool)
    (attempt : Unit → Except ε Bool) (wrong : checkHash = false) :
    rawPaid charged checkHash attempt = .halt .kzgProofError := by
  subst checkHash
  rfl

/-- After a passed hash check, `rawPaid` returns `charged` and the success output on a
`true` result and halts with `.kzgProofError` otherwise. -/
private theorem rawPaidMatches {ε : Type} (charged : GasMeter) (checkHash : Bool)
    (attempt : Unit → Except ε Bool) (right : checkHash = true) :
    rawPaid charged checkHash attempt =
      match attempt () with
      | .ok true => .ok charged successOutput
      | .ok false | .error _ => .halt .kzgProofError := by
  subst checkHash
  rfl

/-- A paid 192-byte input whose versioned hash does not match halts with `.kzgProofError`
for every verifier. -/
private theorem routePaidMismatch {ε : Type} (verify : Verify ε) (price : Nat) (data : Bytes)
    (entry : GasMeter) (width : data.size = 192) (enough : price ≤ entry.gasLeft)
    (wrong : versionedMatches (splitInput data width) = false) :
    (certifiedRoute verify price data entry).val = .halt .kzgProofError := by
  rw [routeProjection]
  simp only [rawRoute, dite_eq_left width, chargeGas_of_le _ _ enough]
  exact rawPaidMismatch _ _ _ wrong

/-- For a paid 192-byte input whose versioned hash matches, a `true` verifier result
returns the meter with `price` debited and the success output. A `false` result or a
typed error halts with `.kzgProofError`. -/
private theorem routePaidProjection {ε : Type} (verify : Verify ε) (price : Nat)
    (data : Bytes) (entry : GasMeter) (width : data.size = 192)
    (enough : price ≤ entry.gasLeft)
    (right : versionedMatches (splitInput data width) = true) :
    (certifiedRoute verify price data entry).val =
      match typedVerifier verify (splitInput data width) () with
      | .ok true => .ok { entry with gasLeft := entry.gasLeft - price }
          successOutput
      | .ok false | .error _ => .halt .kzgProofError := by
  rw [routeProjection]
  simp only [rawRoute, dite_eq_left width, chargeGas_of_le _ _ enough]
  exact rawPaidMatches _ _ _ right

/-! ## Paid-route controls -/

section RouteControls

/-- Control helper: the erased result of `certifiedRoute` with the `Unit` error type. -/
private def run (verify : Verify Unit) (price : Nat) (data : Bytes) (meter : GasMeter) :
    PrecompileResult :=
  (certifiedRoute verify price data meter).val

/-- Control helper: a meter with execution gas `gas` and the values 13, 17, -19, 23 and 29
in its other five fields. -/
private def entry (gas : Nat) : GasMeter := ⟨gas, 13, 17, -19, 23, 29⟩

/-- Control helper: the 48 commitment bytes 32 through 79. -/
private def commitmentBytes := Bytes.generate 48 (fun i ↦ UInt8.ofNat (32 + i))
/-- Control helper: the 32 `z` bytes 80 through 111. -/
private def pointBytes := Bytes.generate 32 (fun i ↦ UInt8.ofNat (80 + i))
/-- Control helper: the 32 `y` bytes 112 through 143. -/
private def valueBytes := Bytes.generate 32 (fun i ↦ UInt8.ofNat (112 + i))
/-- Control helper: the 48 proof bytes 144 through 191. -/
private def proofBytes := Bytes.generate 48 (fun i ↦ UInt8.ofNat (144 + i))
/-- Control helper: the versioned hash of `commitmentBytes`. -/
private def versioned := (Kzg.commitmentToVersionedHash commitmentBytes.toByteArray).toBytes
/-- Control helper: a 192-byte input whose versioned-hash field matches its commitment. -/
private def matched := versioned ++ pointBytes ++ valueBytes ++ commitmentBytes ++ proofBytes
/-- Control helper: the fields of `matched` with a zero versioned-hash field, which does
not match the commitment. -/
private def mismatched :=
  Bytes.generate 32 (fun _ ↦ 0) ++ pointBytes ++ valueBytes ++ commitmentBytes ++ proofBytes

/-- Control helper: a verifier that returns `true` exactly when it receives the four
control fields in commitment, `z`, `y` and proof order. -/
private def verifyFields : Verify Unit := fun commitment point value proof ↦
  .ok (commitment == commitmentBytes.toByteArray && point == pointBytes.toByteArray &&
    value == valueBytes.toByteArray && proof == proofBytes.toByteArray)

/-- Control helper: a verifier that always returns `true`. -/
private def accept : Verify Unit := fun _ _ _ _ ↦ .ok true
/-- Control helper: a verifier that always returns `false`. -/
private def reject : Verify Unit := fun _ _ _ _ ↦ .ok false
/-- Control helper: a verifier that always returns the typed error `()`. -/
private def typedError : Verify Unit := fun _ _ _ _ ↦ .error ()

/-- Control helper: whether the result is the `.kzgProofError` halt. -/
private def isKzgError : PrecompileResult → Bool
  | .halt .kzgProofError => true
  | _ => false

/-- Control helper: whether the result is the `.outOfGas` halt. -/
private def isOutOfGas : PrecompileResult → Bool
  | .halt .outOfGas => true
  | _ => false

/-- Control helper: whether the result is a success with execution gas `gas`, the other
five meter fields of `entry` and the 64 bytes of `successOutput`. -/
private def exactSuccess (gas : Nat) : PrecompileResult → Bool
  | .ok meter output =>
    meter.gasLeft == gas && meter.stateGasLeft == 13 && meter.stateGasBaseline == 17 &&
      meter.refundCounter == -19 && meter.stateGasSpilled == 23 &&
      meter.stateGasCommittedSpill == 29 &&
      output.toList == successOutput.toList
  | _ => false

#guard isKzgError (run accept 50000 (matched.extract 0 191) (entry 0))
#guard isOutOfGas (run accept 50000 mismatched (entry 49999))
#guard isKzgError (run accept 50000 mismatched (entry 50000))
#guard isKzgError (run reject 50000 matched (entry 50000))
#guard isKzgError (run typedError 50000 matched (entry 50000))
#guard exactSuccess 9 (run verifyFields 50000 matched (entry 50009))
#guard isOutOfGas (run accept 3 matched (entry 2))
#guard exactSuccess 0 (run verifyFields 3 matched (entry 3))

end RouteControls

end STFSpec.Precompiles.PointEvaluation
