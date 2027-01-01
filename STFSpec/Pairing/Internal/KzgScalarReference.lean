/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes
import STFSpec.Field.Moduli
import STFSpec.Field.Reference
import STFSpec.Pairing.KzgError
import STFSpec.Pairing.KzgG1Constants

/-!
# Private KZG input reference

Admit fixed-width scalar and point inputs in the R5 and R6 validation sequence.

Library `EthPairing`.
Spec guidance: `STFSpec/informal/modules/EthPairing.md` (R5, R6, §3 and §4).
-/

namespace STFSpec.Pairing.Kzg.Internal

open STFSpec.Base STFSpec.Curve STFSpec.Field

/-- The scalar modulus `r`, with a decided lower bound and no square-root exponent hint. -/
private local instance : FieldModulus Bls12381.r := ⟨by decide, none⟩

/-- Read the unsigned big-endian scalar and reject values at or above `r`.
EELS `src/ethereum/crypto/kzg.py:96–104`. EthField owns the untyped decode
`PrimeFieldRef.ofBytesBE?` on a `ByteArray`. This adapter applies the same admission,
`PrimeFieldRef.ofNat?`, to the value of the typed 32-byte word and maps `none` to
`fieldElementTooLarge`. -/
private def bytesToBlsField (bytes : FixedBytes 32) :
    Except KzgError (PrimeFieldRef Bls12381.r) :=
  match PrimeFieldRef.ofNat? bytes.toNat with
  | some scalar => .ok scalar
  | none => .error .fieldElementTooLarge

/-- The read succeeds exactly below `r`, and the scalar keeps the word's value. -/
private theorem bytesToBlsField_eq_ok_iff (bytes : FixedBytes 32)
    (scalar : PrimeFieldRef Bls12381.r) :
    bytesToBlsField bytes = .ok scalar ↔
      bytes.toNat < Bls12381.r ∧ scalar.toNat = bytes.toNat := by
  rw [bytesToBlsField, ← PrimeFieldRef.ofNat?_eq_some_iff]
  cases PrimeFieldRef.ofNat? (p := Bls12381.r) bytes.toNat <;>
    constructor <;> intro result <;> cases result <;> rfl

/-! ### Owner-private controls -/

/-- Control helper: decide that `bytes` reads as the scalar with value `expected`. -/
private def matchesValue (bytes : FixedBytes 32) (expected : Nat) : Bool :=
  match bytesToBlsField bytes with
  | .ok scalar => scalar.toNat == expected
  | .error _ => false

/-- Control helper: decide that `FixedBytes.ofNat word` fails with `fieldElementTooLarge`. -/
private def rejects (word : Nat) : Bool :=
  match bytesToBlsField (FixedBytes.ofNat word) with
  | .error .fieldElementTooLarge => true
  | _ => false

#guard matchesValue (FixedBytes.ofNat 0) 0
#guard matchesValue (FixedBytes.ofNat 1) 1
#guard
  match FixedBytes.ofBytes? (n := 32) (Bytes.ofByteArray ⟨Array.replicate 30 0 ++ #[1, 2]⟩) with
  | some bytes => matchesValue bytes 0x0102
  | none => false
#guard matchesValue (FixedBytes.ofNat (1 <<< 248)) (1 <<< 248)
#guard
  let value := 0x5400112233445566778899aabbccddeeff00112233445566778899aabbccddee
  matchesValue (FixedBytes.ofNat value) value
#guard matchesValue (FixedBytes.ofNat (Bls12381.r - 2))
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffff
#guard matchesValue (FixedBytes.ofNat (Bls12381.r - 1))
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000
#guard rejects Bls12381.r
#guard rejects (Bls12381.r + 1)
#guard rejects (1 <<< 255)
#guard rejects (2 ^ 256 - 1)

/-- Admit the canonical infinity before invoking the supplied finite-point
validator. Preserve the underlying compression error on a failed decode.
EELS `src/ethereum/crypto/kzg.py:77–85` at the pin. -/
private def validateKzgG1With {Point : Type} (infinity : Point)
    (decompress : FixedBytes 48 → Except CompressError Point)
    (isInfinity inSubgroup : Point → Bool) (wire : FixedBytes 48) : Except KzgError Point :=
  if wire.toBytes.toByteArray = g1PointAtInfinity then .ok infinity
  else
    match decompress wire with
    | .error problem => .error (.invalidG1 problem)
    | .ok point =>
      if isInfinity point then .error .infinityNotCanonical
      else if inSubgroup point then .ok point
      else .error .notInSubgroup

/-- The selected point is the supplied infinity or the exact finite decode. -/
private theorem validateKzgG1With_eq_ok_iff {Point : Type} (infinity : Point)
    (decompress : FixedBytes 48 → Except CompressError Point)
    (isInfinity inSubgroup : Point → Bool) (wire : FixedBytes 48) (point : Point) :
    validateKzgG1With infinity decompress isInfinity inSubgroup wire = .ok point ↔
      (wire.toBytes.toByteArray = g1PointAtInfinity ∧ point = infinity) ∨
      (wire.toBytes.toByteArray ≠ g1PointAtInfinity ∧ decompress wire = .ok point ∧
        isInfinity point = false ∧ inSubgroup point = true) := by
  classical
  by_cases canonical : wire.toBytes.toByteArray = g1PointAtInfinity
  · rw [validateKzgG1With, ite_eq_left canonical]
    constructor
    · intro accepted
      exact Or.inl ⟨canonical, (Except.ok.inj accepted).symm⟩
    · rintro (⟨_, rfl⟩ | ⟨impossible, _⟩)
      · rfl
      · exact False.elim (impossible canonical)
  · cases h : decompress wire with
    | error problem => simp [validateKzgG1With, canonical, h]
    | ok decoded =>
      by_cases same : decoded = point
      · subst point
        cases infinite : isInfinity decoded <;> cases member : inSubgroup decoded <;>
          simp [validateKzgG1With, canonical, h, infinite, member]
      · cases infinite : isInfinity decoded <;> cases member : inSubgroup decoded <;>
          simp [validateKzgG1With, canonical, h, infinite, member, same]

/-- Admit the four typed KZG slices with the supplied G1 decoder.
EELS `src/ethereum/crypto/kzg.py:139–149` at the pin. -/
private def prepareKzgInputs {Point : Type} (decodeG1 : FixedBytes 48 → Except KzgError Point)
    (commitment : FixedBytes 48) (z y : FixedBytes 32) (proof : FixedBytes 48) :
    Except KzgError (Point × PrimeFieldRef Bls12381.r × PrimeFieldRef Bls12381.r × Point) := do
  let c ← decodeG1 commitment
  let z ← bytesToBlsField z
  let y ← bytesToBlsField y
  let p ← decodeG1 proof
  pure (c, z, y, p)

/-- `prepareKzgInputs` returns the first reached failure, or all four decoded values in source
order. -/
private theorem prepareKzgInputs_eq {Point : Type}
    (decodeG1 : FixedBytes 48 → Except KzgError Point)
    (commitment : FixedBytes 48) (z y : FixedBytes 32) (proof : FixedBytes 48) :
    prepareKzgInputs decodeG1 commitment z y proof =
      match decodeG1 commitment with
      | .error problem => .error problem
      | .ok c =>
        match bytesToBlsField z with
        | .error problem => .error problem
        | .ok pointZ =>
          match bytesToBlsField y with
          | .error problem => .error problem
          | .ok pointY => (decodeG1 proof).map fun p ↦ (c, pointZ, pointY, p) := by
  unfold prepareKzgInputs
  cases decodeG1 commitment <;> cases bytesToBlsField z <;> cases bytesToBlsField y <;>
    cases decodeG1 proof <;> rfl

/-- Check the admitted KZG inputs in the existing validation order. Retain the first
input error, or apply the supplied check to the complete admitted tuple. -/
private def verifyKzgInputsWith {Point : Type}
    (decodeG1 : FixedBytes 48 → Except KzgError Point)
    (check : Point × PrimeFieldRef Bls12381.r × PrimeFieldRef Bls12381.r × Point → Bool)
    (commitment : FixedBytes 48) (z y : FixedBytes 32) (proof : FixedBytes 48) :
    Except KzgError Bool :=
  (prepareKzgInputs decodeG1 commitment z y proof).map check

/-- The selected check consumes a successful tuple. The first preparation error is unchanged. -/
private theorem verifyKzgInputsWith_eq {Point : Type}
    (decodeG1 : FixedBytes 48 → Except KzgError Point)
    (check : Point × PrimeFieldRef Bls12381.r × PrimeFieldRef Bls12381.r × Point → Bool)
    (commitment : FixedBytes 48) (z y : FixedBytes 32) (proof : FixedBytes 48) :
    verifyKzgInputsWith decodeG1 check commitment z y proof =
      match prepareKzgInputs decodeG1 commitment z y proof with
      | .error problem => .error problem
      | .ok admitted => .ok (check admitted) := by
  unfold verifyKzgInputsWith
  cases prepareKzgInputs decodeG1 commitment z y proof <;> rfl

/-- Control helper: reject 0 as outside the subgroup and 1 as noncanonical infinity, and decode
every other word as its value. -/
private def controlDecodeG1 (wire : FixedBytes 48) : Except KzgError Nat :=
  match wire.toNat with
  | 0 => .error .notInSubgroup
  | 1 => .error .infinityNotCanonical
  | other => .ok other

#guard
  match prepareKzgInputs controlDecodeG1 (FixedBytes.ofNat 0) (FixedBytes.ofNat Bls12381.r)
    (FixedBytes.ofNat Bls12381.r) (FixedBytes.ofNat 1) with
  | .error .notInSubgroup => true
  | _ => false
#guard
  match prepareKzgInputs controlDecodeG1 (FixedBytes.ofNat 2) (FixedBytes.ofNat Bls12381.r)
    (FixedBytes.ofNat 5) (FixedBytes.ofNat 1) with
  | .error .fieldElementTooLarge => true
  | _ => false
#guard
  match prepareKzgInputs controlDecodeG1 (FixedBytes.ofNat 2) (FixedBytes.ofNat 5)
    (FixedBytes.ofNat Bls12381.r) (FixedBytes.ofNat 1) with
  | .error .fieldElementTooLarge => true
  | _ => false
#guard
  match prepareKzgInputs controlDecodeG1 (FixedBytes.ofNat 2) (FixedBytes.ofNat 5)
    (FixedBytes.ofNat 11) (FixedBytes.ofNat 1) with
  | .error .infinityNotCanonical => true
  | _ => false
#guard
  match prepareKzgInputs controlDecodeG1 (FixedBytes.ofNat 2) (FixedBytes.ofNat 5)
    (FixedBytes.ofNat 11) (FixedBytes.ofNat 17) with
  | .ok (c, pointZ, pointY, p) => (c, pointZ.toNat, pointY.toNat, p) == (2, 5, 11, 17)
  | _ => false

/-- Control helper: a supplied decoder with separate compressed, infinity and subgroup
outcomes. -/
private def controlPoint (wire : FixedBytes 48) : Except CompressError Nat :=
  match wire.toNat with
  | 0 => .error .noCFlag
  | value => .ok value

/-- Control helper: admission with infinity `99`, decoded infinity `1` and subgroup members
above `2`. -/
private def controlValidateG1 : FixedBytes 48 → Except KzgError Nat :=
  validateKzgG1With 99 controlPoint (· == 1) (· > 2)

/-- Control helper: the canonical 48-byte infinity encoding `0xc0 ‖ 0⁴⁷`. -/
private def controlInfinityWord : FixedBytes 48 := FixedBytes.ofNat (0xc0 * 256 ^ (47 : Nat))

#guard
  match prepareKzgInputs controlValidateG1 controlInfinityWord (FixedBytes.ofNat 3)
    (FixedBytes.ofNat 5) (FixedBytes.ofNat 17) with
  | .ok (commitment, z, y, proof) => (commitment, z.toNat, y.toNat, proof) == (99, 3, 5, 17)
  | _ => false

#guard
  match prepareKzgInputs controlValidateG1 (FixedBytes.ofNat 0) (FixedBytes.ofNat Bls12381.r)
    (FixedBytes.ofNat 5) (FixedBytes.ofNat 1) with
  | .error (.invalidG1 .noCFlag) => true
  | _ => false

#guard
  match prepareKzgInputs controlValidateG1 (FixedBytes.ofNat 3) (FixedBytes.ofNat Bls12381.r)
    (FixedBytes.ofNat 5) (FixedBytes.ofNat 2) with
  | .error .fieldElementTooLarge => true
  | _ => false

#guard
  match prepareKzgInputs controlValidateG1 (FixedBytes.ofNat 3) (FixedBytes.ofNat 7)
    (FixedBytes.ofNat 5) (FixedBytes.ofNat 1) with
  | .error .infinityNotCanonical => true
  | _ => false

#guard
  match prepareKzgInputs controlValidateG1 (FixedBytes.ofNat 3) (FixedBytes.ofNat 7)
    (FixedBytes.ofNat 5) (FixedBytes.ofNat 2) with
  | .error .notInSubgroup => true
  | _ => false

/-- Control helper: distinguish each position of the admitted tuple. -/
private def matchesKzgInputs
    (admitted : Nat × PrimeFieldRef Bls12381.r × PrimeFieldRef Bls12381.r × Nat) : Bool :=
  let (commitment, z, y, proof) := admitted
  (commitment, z.toNat, y.toNat, proof) == (99, 3, 5, 17)

#guard
  match verifyKzgInputsWith controlValidateG1 matchesKzgInputs controlInfinityWord
    (FixedBytes.ofNat 3) (FixedBytes.ofNat 5) (FixedBytes.ofNat 17) with
  | .ok true => true
  | _ => false

#guard
  match verifyKzgInputsWith controlValidateG1 matchesKzgInputs controlInfinityWord
    (FixedBytes.ofNat 3) (FixedBytes.ofNat 6) (FixedBytes.ofNat 17) with
  | .ok false => true
  | _ => false

#guard
  match verifyKzgInputsWith controlValidateG1 matchesKzgInputs (FixedBytes.ofNat 0)
    (FixedBytes.ofNat Bls12381.r) (FixedBytes.ofNat Bls12381.r) (FixedBytes.ofNat 1) with
  | .error (.invalidG1 .noCFlag) => true
  | _ => false

#guard
  match verifyKzgInputsWith controlValidateG1 matchesKzgInputs controlInfinityWord
    (FixedBytes.ofNat Bls12381.r) (FixedBytes.ofNat 5) (FixedBytes.ofNat 1) with
  | .error .fieldElementTooLarge => true
  | _ => false

#guard
  match verifyKzgInputsWith controlValidateG1 matchesKzgInputs controlInfinityWord
    (FixedBytes.ofNat 3) (FixedBytes.ofNat Bls12381.r) (FixedBytes.ofNat 1) with
  | .error .fieldElementTooLarge => true
  | _ => false

#guard
  match verifyKzgInputsWith controlValidateG1 matchesKzgInputs controlInfinityWord
    (FixedBytes.ofNat 3) (FixedBytes.ofNat 5) (FixedBytes.ofNat 1) with
  | .error .infinityNotCanonical => true
  | _ => false

#print axioms verifyKzgInputsWith_eq

end STFSpec.Pairing.Kzg.Internal
