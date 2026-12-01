/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Transaction envelope decoding controls

The Block facade preserves the dispatch and first complete Codec error.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.1, 4 and 7 (R-TX-DEC).
-/

namespace STFSpec.Conformance.Block

open STFSpec.Base STFSpec.Block STFSpec.Codec

private theorem structuredLegacy (tx : LegacyTransaction) :
    decodeTransaction (.legacy tx) = .ok (.legacy tx) := rfl

private theorem emptyWire :
    decodeTransaction (.typed ByteArray.empty) = .error .empty := rfl

private def raw (bytes : Array UInt8) : Except TxDecodeError Transaction :=
  decodeTransaction (.typed (ByteArray.mk bytes))

#guard match raw #[201, 128, 128, 128, 128, 128, 128, 27, 128, 128] with
  | .ok (.legacy tx) => tx.to.isNone && tx.v.toNat == 27
  | _ => false

#guard match raw #[1, 203, 128, 128, 128, 128, 128, 128, 128, 192, 128, 128, 128] with
  | .ok (.accessList tx) => tx.to.isNone && tx.accessList.isEmpty
  | _ => false

#guard match raw #[2, 204, 128, 128, 128, 128, 128, 128, 128, 128, 192, 128, 128, 128] with
  | .ok (.feeMarket tx) => tx.to.isNone && tx.accessList.isEmpty
  | _ => false

private def pinnedRecipient : Address := Address.ofNat 0x00ff800000000000000000000000000000000003

#guard match raw #[3, 226, 128, 128, 128, 128, 128, 148, 0, 255, 128, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 128, 128, 192, 128, 192, 128, 128, 128] with
  | .ok (.blob tx) => decide (tx.to = pinnedRecipient) && tx.blobVersionedHashes.isEmpty
  | _ => false

#guard match raw #[4, 225, 128, 128, 128, 128, 128, 148, 0, 255, 128, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 128, 128, 192, 192, 128, 128, 128] with
  | .ok (.setCode tx) => decide (tx.to = pinnedRecipient) && tx.authorizations.isEmpty
  | _ => false

private def unsupported (tag : UInt8) : Bool :=
  match raw #[tag, 255] with
  | .error (.unsupported byte) => byte == tag
  | _ => false

#guard ([0, 5, 127, 128, 191] : List UInt8).all unsupported
#guard match raw #[255, 192] with
  | .error .reservedFF => true
  | _ => false

private def codecError (result : Except TxDecodeError Transaction) (expected : RlpError) : Bool :=
  match result with
  | .error (.rlp error) => decide (error = expected)
  | _ => false

#guard codecError (raw #[1]) .empty
#guard codecError (raw #[2, 128, 128]) .trailing
#guard codecError (raw #[254]) .truncated
#guard codecError (raw #[192]) (.shape "field count")
#guard codecError (raw #[2, 128]) (.shape "fields")

private def fields (tag : UInt8) (items : List RlpItem) : Except TxDecodeError Transaction :=
  decodeTransaction (.typed (ByteArray.mk #[tag] ++ Rlp.encode (.list items)))

private def empty : RlpItem := .bytes ByteArray.empty
private def leadingZero : RlpItem := .bytes (ByteArray.mk #[0, 1])
private def tooWide (zeros : Nat) : RlpItem :=
  .bytes (ByteArray.mk (#[1] ++ Array.replicate zeros 0))

private def accessList (chainId nonce to data access : RlpItem) : Except TxDecodeError Transaction :=
  fields 1 [chainId, nonce, empty, empty, to, empty, data, access, empty, empty, empty]

#guard codecError (fields 1 [leadingZero]) (.shape "field count")
#guard codecError (accessList leadingZero (tooWide 32) leadingZero empty empty)
  (.nonCanonical "integer leading zero")
#guard codecError (accessList empty (tooWide 32) leadingZero empty empty) (.shape "integer width")
#guard codecError (accessList empty empty leadingZero empty empty) (.shape "no union variant")
#guard codecError (accessList empty empty empty (.list []) empty) (.shape "bytes")
#guard codecError (accessList empty empty empty empty empty) (.shape "list")

private def address : RlpItem := .bytes (ByteArray.mk (Array.replicate 20 2))
private def malformedSlots : RlpItem := .list [.list [address, .list [leadingZero]], empty]

#guard codecError (accessList empty empty empty empty malformedSlots) (.shape "fixed bytes length")

private def blob (to hashes : RlpItem) : Except TxDecodeError Transaction :=
  fields 3 [empty, empty, empty, empty, empty, to, empty, empty, .list [],
    empty, hashes, empty, empty, empty]

#guard codecError (blob empty empty) (.shape "fixed bytes length")
#guard codecError (blob address empty) (.shape "list")
#guard codecError (blob address (.list [leadingZero])) (.shape "fixed bytes length")

private def setCode (nonce parity : RlpItem) : Except TxDecodeError Transaction :=
  fields 4 [empty, nonce, empty, empty, empty, address, empty, empty, .list [],
    .list [.list [empty, address, empty, parity, empty, empty]], empty, empty, empty]

#guard codecError (setCode (tooWide 8) leadingZero) (.shape "integer width")
#guard codecError (setCode empty leadingZero) (.nonCanonical "integer leading zero")
#guard codecError (setCode empty (tooWide 1)) (.shape "integer width")

end STFSpec.Conformance.Block
