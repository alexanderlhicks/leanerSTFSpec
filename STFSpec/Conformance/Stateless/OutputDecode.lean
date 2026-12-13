/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Stateless.Output

/-!
# Stateless result deserialization

Library `EthConformance`. The fixed-width host decoder and its left inverse.
Spec guidance is in `STFSpec/informal/modules/EthConformance.md` (R10, L-host-inverse).
-/

namespace STFSpec.Conformance

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private def decodeFlag (byte : UInt8) : Except SszError Bool :=
  if byte = 0 then .ok false else if byte = 1 then .ok true else .error .boolByte

/-- Decode the four fields of the SSZ result used by the host.
EELS `src/ethereum/forks/amsterdam/stateless_host.py:41–43` at the pin. -/
def deserializeStatelessOutput (input : ByteArray) : Except SszError StatelessValidationResult :=
  if input.size = 43 then do
    let bytes := Bytes.ofByteArray input
    let some flag := input[32]? | .error .length
    let success ← decodeFlag flag
    let some root := Hash32.ofBytes? (bytes.extract 0 32) | .error .length
    let some chain := U64.ofLeBytes? (bytes.extract 33 41) | .error .length
    let schema := UInt16.ofNat (Uint.ofLeBytes (bytes.extract 41 43))
    pure ⟨root, success, chain, schema⟩
  else
    .error .length

private def digits (width value : Nat) : List UInt8 :=
  (List.range width).map fun i ↦ UInt8.ofNat ((value / 256 ^ i) % 256)

private theorem digits_eq_fixed (width value : Nat) :
    Bytes.ofList (digits width value) = (FixedBytes.ofLeNat (n := width) value).toBytes := by
  apply Bytes.ext
  rw [FixedBytes.toBytes_ofLeNat, Bytes.toList_ofList, Bytes.toList_generate, digits]
  apply List.map_congr_left
  intro i _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact UInt8.toNat.inj (by simp)

private theorem schema_roundtrip (schema : UInt16) :
    UInt16.ofNat (Uint.ofLeBytes (Bytes.ofList (digits 2 schema.toNat))) = schema := by
  rw [digits_eq_fixed, Uint.ofLeBytes_eq_reverse, FixedBytes.toBytes_ofLeNat_eq_reverse,
    Bytes.toList_ofList, List.reverse_reverse, Bytes.ofList_toList,
    Uint.ofBeBytes_eq_fold, ← FixedBytes.toNat_eq_fold,
    FixedBytes.toNat_ofNat_of_lt _ schema.toNat_lt]
  apply UInt16.toNat.inj
  rw [UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt schema.toNat_lt

/-- Deserializing a serialized stateless result recovers all four fields. -/
theorem deserializeStatelessOutput_serializeStatelessOutput (result : StatelessValidationResult) :
    deserializeStatelessOutput (serializeStatelessOutput result) = .ok result := by
  let input := serializeStatelessOutput result
  let bytes := Bytes.ofByteArray input
  let root := result.newPayloadRequestRoot.toBytes.toList
  let flag : UInt8 := if result.successfulValidation then 1 else 0
  let chain := digits 8 result.chainId.toNat
  let schema := digits 2 result.schemaId.toNat
  have layout : bytes.toList = root ++ flag :: (chain ++ schema) := by
    change (serializeStatelessOutput result).data.toList = _
    simpa only [root, flag, chain, schema, digits, List.append_assoc, List.cons_append,
      List.nil_append] using
      serializeStatelessOutput_eq result
  have width : input.size = 43 := serializeStatelessOutput_size result
  have rootLength : root.length = 32 := by
    change result.newPayloadRequestRoot.toBytes.toList.length = 32
    rw [Bytes.length_toList, Hash32.size_toBytes]
  have chainLength : chain.length = 8 := by simp [chain, digits]
  have dropRoot : bytes.toList.drop 32 = flag :: (chain ++ schema) := by
    rw [layout, List.drop_left' rootLength]
  have dropFlag : bytes.toList.drop 33 = chain ++ schema := by
    rw [← List.drop_drop (j := 32) (i := 1), dropRoot, List.drop_succ_cons, List.drop_zero]
  have flagAtIndex : input[32]? = some flag := by
    have packedToList : input[32]? = bytes.toList[32]? := by
      rw [show bytes.toList = input.data.toList from Bytes.toList_ofByteArray input,
        Array.getElem?_toList]
      simp only [getElem?_def, ByteArray.size, ByteArray.getElem_eq_getElem_data]
    rw [packedToList, layout, List.getElem?_append_right (show root.length ≤ 32 by omega),
      rootLength, Nat.sub_self, List.getElem?_cons_zero]
  have rootBytes :
      (Bytes.ofByteArray input).extract 0 32 = result.newPayloadRequestRoot.toBytes := by
    change bytes.extract 0 32 = _
    apply Bytes.ext
    rw [Bytes.toList_extract, layout, List.drop_zero, Nat.sub_zero, List.take_left' rootLength]
  have chainBytes :
      (Bytes.ofByteArray input).extract 33 41 = (U64.toLeBytes8 result.chainId).toBytes := by
    change bytes.extract 33 41 = _
    rw [U64.toLeBytes8, ← digits_eq_fixed]
    apply Bytes.ext
    rw [Bytes.toList_extract, dropFlag, List.take_left' chainLength, Bytes.toList_ofList]
  have schemaBytes : (Bytes.ofByteArray input).extract 41 43 = Bytes.ofList schema := by
    change bytes.extract 41 43 = _
    have schemaLength : schema.length = 2 := by simp [schema, digits]
    apply Bytes.ext
    rw [Bytes.toList_extract, ← List.drop_drop (j := 33) (i := 8), dropFlag,
      List.drop_left' chainLength, show 43 - 41 = 2 by decide, ← schemaLength,
      List.take_length, Bytes.toList_ofList]
  have flagRoundtrip : decodeFlag flag = .ok result.successfulValidation := by
    cases h : result.successfulValidation <;> simp [flag, h, decodeFlag]
  change deserializeStatelessOutput input = .ok result
  rw [deserializeStatelessOutput, ite_eq_left width, flagAtIndex]
  simp only [flagRoundtrip, rootBytes, chainBytes, schemaBytes, Hash32.ofBytes?_toBytes,
    U64.ofLeBytes?_toLeBytes8, schema, schema_roundtrip]
  rfl

end STFSpec.Conformance

/-! ### Exact re-encoding of accepted outputs -/

namespace STFSpec.Conformance

open STFSpec.Base STFSpec.Stateless

private theorem digits_div (width value : Nat) :
    digits (width + 1) value = UInt8.ofNat (value % 256) :: digits width (value / 256) := by
  rw [digits, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
  rw [digits]
  congr 1
  apply List.map_congr_left
  intro index _
  simp only [Function.comp_apply, Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem digits_le_fold (xs : List UInt8) :
    digits xs.length (xs.foldr (fun byte acc ↦ 256 * acc + byte.toNat) 0) = xs := by
  induction xs with
  | nil => rfl
  | cons byte tail ih =>
    let tailValue := tail.foldr (fun b acc ↦ 256 * acc + b.toNat) 0
    change digits (tail.length + 1) (256 * tailValue + byte.toNat) = byte :: tail
    have byteBound := byte.toNat_lt
    have low : (256 * tailValue + byte.toNat) % 256 = byte.toNat := by omega
    have high : (256 * tailValue + byte.toNat) / 256 = tailValue := by omega
    rw [digits_div, low, high, UInt8.ofNat_toNat, ih]

private theorem digits_ofLeBytes (bytes : Bytes) :
    digits bytes.size (Uint.ofLeBytes bytes) = bytes.toList := by
  rw [Uint.ofLeBytes, Bytes.foldr_eq, ← Bytes.length_toList]
  exact digits_le_fold bytes.toList

private theorem success_flag {flag : UInt8} {b : Bool} (success : decodeFlag flag = .ok b) :
    (if b then 1 else 0 : UInt8) = flag := by
  unfold decodeFlag at success
  split at success
  · rename_i h
    cases success
    exact h.symm
  · split at success
    · rename_i h
      cases success
      exact h.symm
    · contradiction

private theorem output_parts (xs : List UInt8) {flag : UInt8} (flagAt : xs[32]? = some flag) :
    xs.take 32 ++ [flag] ++ (xs.drop 33).take 8 ++ xs.drop 41 = xs := by
  obtain ⟨index, hflag⟩ := List.getElem?_eq_some_iff.mp flagAt
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have tail : (xs.drop 33).drop 8 = xs.drop 41 := by rw [List.drop_drop]
  rw [← tail, List.take_append_drop]
  rw [← hflag, ← List.drop_eq_getElem_cons index, List.take_append_drop]

private theorem reencode_fields (wire : ByteArray) (width : wire.size = 43)
    (flag : UInt8) (flagAt : wire[32]? = some flag)
    (ok : Bool) (flagRead : decodeFlag flag = .ok ok)
    (root : Hash32)
    (rootRead : Hash32.ofBytes? ((Bytes.ofByteArray wire).extract 0 32) = some root)
    (chain : U64)
    (chainRead : U64.ofLeBytes? ((Bytes.ofByteArray wire).extract 33 41) = some chain) :
    serializeStatelessOutput ⟨root, ok, chain,
      UInt16.ofNat (Uint.ofLeBytes ((Bytes.ofByteArray wire).extract 41 43))⟩ = wire := by
  let bytes := Bytes.ofByteArray wire
  have byteWidth : bytes.size = 43 := width
  have rootBytes := (Hash32.ofBytes?_eq_some_iff.mp rootRead).2
  change root.toBytes = bytes.extract 0 32 at rootBytes
  have chainValue := (U64.ofLeBytes?_eq_some_iff _ _ |>.mp chainRead).2
  have chainWidth : (bytes.extract 33 41).size = 8 := by
    rw [Bytes.size_extract, byteWidth]
    decide
  have schemaWidth : (bytes.extract 41 43).size = 2 := by
    rw [Bytes.size_extract, byteWidth]
    decide
  have schemaBound : Uint.ofLeBytes (bytes.extract 41 43) < 2 ^ 16 := by
    have bound := Uint.ofLeBytes_lt (bytes.extract 41 43)
    rwa [schemaWidth] at bound
  have schemaValue : (UInt16.ofNat (Uint.ofLeBytes (bytes.extract 41 43))).toNat =
      Uint.ofLeBytes (bytes.extract 41 43) := by
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt schemaBound]
  have chainDigits : digits 8 chain.toNat = (bytes.extract 33 41).toList := by
    change chain.toNat = Uint.ofLeBytes (bytes.extract 33 41) at chainValue
    rw [chainValue, ← chainWidth, digits_ofLeBytes]
  have schemaDigits : digits 2 (UInt16.ofNat (Uint.ofLeBytes (bytes.extract 41 43))).toNat =
      (bytes.extract 41 43).toList := by
    rw [schemaValue, ← schemaWidth, digits_ofLeBytes]
  have listWidth : bytes.toList.length = 43 := by
    rw [Bytes.length_toList, byteWidth]
  have listFlag : bytes.toList[32]? = some flag := by
    change (Bytes.ofByteArray wire).toList[32]? = some flag
    rw [Bytes.toList_ofByteArray, Array.getElem?_toList]
    simpa only [getElem?_def, ByteArray.size, ByteArray.getElem_eq_getElem_data] using flagAt
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [serializeStatelessOutput_eq]
  change root.toBytes.toList ++ [(if ok then 1 else 0 : UInt8)] ++ digits 8 chain.toNat ++
    digits 2 (UInt16.ofNat (Uint.ofLeBytes (bytes.extract 41 43))).toNat = bytes.toList
  rw [rootBytes, success_flag flagRead, chainDigits, schemaDigits]
  simp only [Bytes.toList_extract, Nat.sub_zero, List.drop_zero]
  rw [show 41 - 33 = 8 by decide, show 43 - 41 = 2 by decide]
  have tailWidth : (bytes.toList.drop 41).length = 2 := by
    rw [List.length_drop, listWidth]
  rw [← tailWidth, List.take_length]
  exact output_parts bytes.toList listFlag

/-- Serializing a decoded output reproduces the accepted wire bytes exactly. -/
private theorem serializeStatelessOutput_of_deserializeStatelessOutput_eq_ok {wire : ByteArray}
    {result : StatelessValidationResult} (success : deserializeStatelessOutput wire = .ok result) :
    serializeStatelessOutput result = wire := by
  by_cases width : wire.size = 43
  · have inBounds : 32 < wire.size := by omega
    let flag := wire[32]'inBounds
    have flagAt : wire[32]? = some flag := getElem?_pos wire 32 inBounds
    rw [deserializeStatelessOutput, ite_eq_left width, flagAt] at success
    cases flagRead : decodeFlag flag with
    | error _ => simp [flagRead, bind, Except.bind] at success
    | ok decoded =>
      cases rootRead : Hash32.ofBytes? ((Bytes.ofByteArray wire).extract 0 32) with
      | none => simp [flagRead, rootRead, bind, Except.bind] at success
      | some root =>
        cases chainRead : U64.ofLeBytes? ((Bytes.ofByteArray wire).extract 33 41) with
        | none => simp [flagRead, rootRead, chainRead, bind, Except.bind] at success
        | some chain =>
          simp only [flagRead, rootRead, chainRead, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at success
          subst result
          exact reencode_fields wire width flag flagAt decoded flagRead root rootRead chain
            chainRead
  · simp [deserializeStatelessOutput, width] at success

end STFSpec.Conformance
