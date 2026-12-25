/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes
import STFSpec.Field.Moduli
import STFSpec.Field.Reference
import STFSpec.Pairing.KzgError

/-!
# Private KZG scalar reference

Read one scalar from an exact 32-byte word in the R5 validation sequence.

Library `EthPairing`.
Spec guidance: `STFSpec/informal/modules/EthPairing.md` (R5, §3 and §4).
-/

namespace STFSpec.Pairing.Kzg.Internal

open STFSpec.Base STFSpec.Field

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

end STFSpec.Pairing.Kzg.Internal
