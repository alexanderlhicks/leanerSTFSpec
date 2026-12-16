/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Codec

/-!
# Canonical SSZ decoder controls

Library `EthConformance`. Spec guidance `EthCodec` §4 and §7 (Q87 and Q88).
-/

namespace STFSpec.Conformance.SszDecodeControls

open STFSpec.Codec

private inductive Field where
  | integer : Nat → Field
  | boolean : Bool → Field
  | bytes : ByteArray → Field
  | list : Nat → Field
  | container : Nat → Field
  deriving BEq

mutual
  private def fields : SszValue → List Field
    | .uint n => [.integer n]
    | .bool b => [.boolean b]
    | .bytes b => [.bytes b]
    | .list xs => .list xs.length :: nestedFields xs
    | .container xs => .container xs.length :: nestedFields xs
  private def nestedFields : List SszValue → List Field
    | [] => []
    | x :: xs => fields x ++ nestedFields xs
end

private def observe (t : SszType) (wire : List UInt8) : Option (List Field) :=
  (Ssz.decode t wire.toByteArray).toOption.map fields

private def decodeSuccess (t : SszType) (wire : List UInt8) (v : SszValue) : Bool :=
  observe t wire == some (fields v)

private def decodeFailure (t : SszType) (wire : List UInt8) : Bool :=
  (observe t wire).isNone

private theorem inverse (t : SszType) (v : SszValue)
    (h : Ssz.Serializable t v) (recoverable : Ssz.CountRecoverable t v) :
    Ssz.decode t (Ssz.encode t v h) = .ok v :=
  Ssz.decode_encode t v h recoverable

private theorem exactSuccess (t : SszType) (wire : ByteArray) (v : SszValue) :
    Ssz.decode t wire = .ok v ↔
      ∃ h : Ssz.Serializable t v, Ssz.CountRecoverable t v ∧ Ssz.encode t v h = wire :=
  Ssz.decode_eq_ok_iff t wire v

#guard ([1, 2, 4, 8, 16, 32] : List Nat).all fun width =>
  decodeSuccess (.uint width) (List.replicate width 255) (.uint (256 ^ width - 1))
#guard decodeSuccess (.uint 2) [52, 18] (.uint 4660)
#guard decodeFailure (.uint 3) [0, 0, 0]
#guard decodeFailure (.uint 2) [0]
#guard decodeFailure (.uint 2) [0, 0, 0]
#guard decodeSuccess .bool [0] (.bool false)
#guard decodeSuccess .bool [1] (.bool true)
#guard decodeFailure .bool [2]
#guard decodeFailure .bool []
#guard decodeFailure .bool [0, 0]

#guard decodeSuccess (.byteVector 0) [] (.bytes ⟨#[]⟩)
#guard decodeSuccess (.byteVector 2) [0, 9] (.bytes ⟨#[0, 9]⟩)
#guard decodeFailure (.byteVector 1) [0, 9]
#guard decodeSuccess (.byteList 2) [0, 9] (.bytes ⟨#[0, 9]⟩)
#guard decodeFailure (.byteList 1) [0, 9]
#guard decodeSuccess .progressiveByteList [] (.bytes ⟨#[]⟩)
#guard decodeSuccess .progressiveByteList [0, 9] (.bytes ⟨#[0, 9]⟩)

#guard decodeSuccess (.list (.uint 2) 2) [52, 18, 8, 0] (.list [.uint 4660, .uint 8])
#guard decodeFailure (.list (.uint 2) 1) [52, 18, 8, 0]
#guard decodeFailure (.list (.uint 2) 2) [52, 18, 8]
#guard decodeSuccess (.list (.uint 2) 0) [] (.list [])
#guard decodeFailure (.list (.byteVector 0) 0) []
#guard decodeFailure (.progressiveList (.container [])) []

#guard decodeSuccess (.list (.list (.uint 2) 32) 32) [4, 0, 0, 0] (.list [.list []])
#guard decodeSuccess (.progressiveList (.byteList 8)) [8, 0, 0, 0, 8, 0, 0, 0, 42]
  (.list [.bytes ⟨#[]⟩, .bytes ⟨#[42]⟩])
#guard decodeFailure (.progressiveList (.byteList 8)) [8, 0, 0, 0, 7, 0, 0, 0]
#guard decodeFailure (.progressiveList (.byteList 8)) [8, 0, 0, 0, 9, 0, 0, 0]
#guard decodeFailure (.progressiveList (.byteList 8)) [5, 0, 0, 0, 42]
#guard decodeSuccess (.list (.list (.byteVector 0) 0) 2) [] (.list [])
#guard decodeFailure (.list (.list (.byteVector 0) 0) 2) [4, 0, 0, 0]

#guard decodeSuccess (.container [.byteVector 0, .byteList 8, .bool]) [5, 0, 0, 0, 1, 0, 42]
  (.container [.bytes ⟨#[]⟩, .bytes ⟨#[0, 42]⟩, .bool true])
#guard decodeFailure (.container [.byteVector 0, .byteList 8, .bool]) [4, 0, 0, 0, 1]
#guard decodeFailure (.container [.bool]) [0, 1]
#guard decodeSuccess (.container []) [] (.container [])
#guard decodeFailure (.container []) [1]
#guard decodeSuccess (.progressiveContainer [false] [.byteList 1]) [4, 0, 0, 0, 42]
  (.container [.bytes ⟨#[42]⟩])
#guard decodeFailure (.progressiveContainer [] [.byteList 1]) [4, 0, 0, 0, 42, 43]

end STFSpec.Conformance.SszDecodeControls
