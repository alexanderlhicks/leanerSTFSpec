/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Field.ReferenceDecode

/-!
# Exact-width natural-reference big-endian encoding

Library `EthField`. Q89 admits each canonical value that fits its requested
width. The output uses the Base byte model and round-trips through the checked
field decoder.
Spec guidance: `STFSpec/informal/modules/EthField.md` §§3–7.
-/

namespace STFSpec.Field.PrimeFieldRef

open STFSpec.Base

variable {p : Nat} [FieldModulus p]

/-- Encode a canonical field value in exactly `w` big-endian bytes (Q89). -/
def toBytesBE (w : Nat) (a : PrimeFieldRef p) (h : a.toNat < 256 ^ w) : ByteArray :=
  let _ := h
  ((Uint.toBeBytes a.toNat).leftPadZero w).toByteArray

/-- Encoding left-pads the minimal big-endian bytes to the requested width. -/
theorem toBytesBE_eq (w : Nat) (a : PrimeFieldRef p) (h : a.toNat < 256 ^ w) :
    toBytesBE w a h = ((Uint.toBeBytes a.toNat).leftPadZero w).toByteArray := rfl

/-- The value-fit proof ensures the padded output has exactly the requested size. -/
theorem size_toBytesBE (w : Nat) (a : PrimeFieldRef p) (h : a.toNat < 256 ^ w) :
    (toBytesBE w a h).size = w := by
  have fits : (Uint.toBeBytes a.toNat).size ≤ w := by
    apply (Uint.size_toBeBytes_le_iff _ _).mpr
    have radix : 256 ^ w = 2 ^ (8 * w) := by rw [Nat.pow_mul]
    simpa only [radix] using h
  rw [toBytesBE_eq, Bytes.size_toByteArray, Bytes.size_leftPadZero, Nat.max_eq_right fits]

private theorem foldZeroBytes (count : Nat) :
    (List.replicate count (0 : UInt8)).foldl (fun acc byte ↦ 256 * acc + byte.toNat) 0 = 0 := by
  induction count with
  | zero => rfl
  | succ count previous =>
      rw [List.replicate_succ, List.foldl_cons]
      exact previous

/-- Checked decoding of the complete encoding recovers the original field value. -/
theorem ofBytesBE?_toBytesBE (w : Nat) (a : PrimeFieldRef p) (h : a.toNat < 256 ^ w) :
    ofBytesBE? (toBytesBE w a h) = some a := by
  have readback : Uint.ofBeBytes ((Uint.toBeBytes a.toNat).leftPadZero w) = a.toNat := by
    rw [Uint.ofBeBytes_eq_fold, Bytes.toList_leftPadZero, List.foldl_append, foldZeroBytes,
      ← Uint.ofBeBytes_eq_fold, Uint.ofBeBytes_toBeBytes]
  apply (ofBytesBE?_eq_some_iff _ _).mpr
  rw [toBytesBE_eq, Bytes.ofByteArray_toByteArray, readback]
  exact ⟨toNat_lt a, rfl⟩

end STFSpec.Field.PrimeFieldRef
