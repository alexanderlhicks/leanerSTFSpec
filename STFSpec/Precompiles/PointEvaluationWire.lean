/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes
import STFSpec.Precompiles.PointEvaluationConstants

/-!
# Point evaluation wire fields

Library `EthPrecompiles`. Split the admitted input into five packed byte fields
and encode the two words returned on success.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§3–5.
-/

namespace STFSpec.Precompiles.PointEvaluation

open STFSpec.Base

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

end STFSpec.Precompiles.PointEvaluation
