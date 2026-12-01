/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import Lean.Data.Json.FromToJson

/-!
# Raw transaction carrier checks

Library `EthConformance`. Private facade clients check each complete record and sum.
Interpreted controls compare every field and byte of ten pinned EELS observations.
Separate controls exercise the raw block transaction arms.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–5 and 7.
-/

namespace STFSpec.Conformance.Block.TransactionCarrierChecks

open Lean STFSpec.Base STFSpec.Block

private def legacyFields (tx : LegacyTransaction) :
    U256 × Nat × Nat × Option Address × U256 × Bytes × U256 × U256 × U256 :=
  (tx.nonce, tx.gasPrice, tx.gas, tx.to, tx.value, tx.data, tx.v, tx.r, tx.s)

private theorem legacy_constructor_fields
    (nonce : U256) (gasPrice : Nat) (gas : Nat) (to : Option Address) (value : U256) (data : Bytes)
    (v : U256) (r : U256) (s : U256) :
    legacyFields (LegacyTransaction.mk nonce gasPrice gas to value data v r s) =
      (nonce, gasPrice, gas, to, value, data, v, r, s) := rfl

private theorem legacy_reconstruction (tx : LegacyTransaction) :
    LegacyTransaction.mk tx.nonce tx.gasPrice tx.gas tx.to tx.value tx.data tx.v tx.r tx.s =
      tx := rfl

private def accessListFields (tx : AccessListTransaction) :
    U64 × U256 × Nat × Nat × Option Address × U256 × Bytes × Array Access ×
      U256 × U256 × U256 :=
  (tx.chainId, tx.nonce, tx.gasPrice, tx.gas, tx.to, tx.value, tx.data, tx.accessList, tx.yParity,
    tx.r, tx.s)

private theorem accessList_constructor_fields
    (chainId : U64) (nonce : U256) (gasPrice gas : Nat) (to : Option Address)
    (value : U256) (data : Bytes) (accessList : Array Access) (yParity r s : U256) :
    accessListFields (AccessListTransaction.mk chainId nonce gasPrice gas to value data accessList
      yParity r s) =
      (chainId, nonce, gasPrice, gas, to, value, data, accessList, yParity, r, s) := rfl

private theorem accessList_reconstruction (tx : AccessListTransaction) :
    AccessListTransaction.mk tx.chainId tx.nonce tx.gasPrice tx.gas tx.to tx.value tx.data
      tx.accessList tx.yParity tx.r tx.s = tx := rfl

private def feeMarketFields (tx : FeeMarketTransaction) :
    U64 × U256 × Nat × Nat × Nat × Option Address × U256 × Bytes × Array Access ×
      U256 × U256 × U256 :=
  (tx.chainId, tx.nonce, tx.maxPriorityFeePerGas, tx.maxFeePerGas, tx.gas, tx.to, tx.value,
    tx.data, tx.accessList, tx.yParity, tx.r, tx.s)

private theorem feeMarket_constructor_fields
    (chainId : U64) (nonce : U256) (maxPriorityFeePerGas maxFeePerGas gas : Nat)
    (to : Option Address) (value : U256) (data : Bytes) (accessList : Array Access)
    (yParity r s : U256) :
    feeMarketFields (FeeMarketTransaction.mk chainId nonce maxPriorityFeePerGas maxFeePerGas gas to
      value data accessList yParity r s) =
      (chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data, accessList,
        yParity, r, s) := rfl

private theorem feeMarket_reconstruction (tx : FeeMarketTransaction) :
    FeeMarketTransaction.mk tx.chainId tx.nonce tx.maxPriorityFeePerGas tx.maxFeePerGas tx.gas
      tx.to tx.value tx.data tx.accessList tx.yParity tx.r tx.s = tx := rfl

private def blobFields (tx : BlobTransaction) :
    U64 × U256 × Nat × Nat × Nat × Address × U256 × Bytes × Array Access × U256 ×
      Array VersionedHash × U256 × U256 × U256 :=
  (tx.chainId, tx.nonce, tx.maxPriorityFeePerGas, tx.maxFeePerGas, tx.gas, tx.to, tx.value,
    tx.data, tx.accessList, tx.maxFeePerBlobGas, tx.blobVersionedHashes, tx.yParity, tx.r, tx.s)

private theorem blob_constructor_fields
    (chainId : U64) (nonce : U256) (maxPriorityFeePerGas maxFeePerGas gas : Nat)
    (to : Address) (value : U256) (data : Bytes) (accessList : Array Access)
    (maxFeePerBlobGas : U256) (blobVersionedHashes : Array VersionedHash) (yParity r s : U256) :
    blobFields (BlobTransaction.mk chainId nonce maxPriorityFeePerGas maxFeePerGas gas to value
      data accessList maxFeePerBlobGas blobVersionedHashes yParity r s) =
      (chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data, accessList,
        maxFeePerBlobGas, blobVersionedHashes, yParity, r, s) := rfl

private theorem blob_reconstruction (tx : BlobTransaction) :
    BlobTransaction.mk tx.chainId tx.nonce tx.maxPriorityFeePerGas tx.maxFeePerGas tx.gas tx.to
      tx.value tx.data tx.accessList tx.maxFeePerBlobGas tx.blobVersionedHashes tx.yParity
      tx.r tx.s = tx := rfl

private def setCodeFields (tx : SetCodeTransaction) :
    U64 × U64 × Nat × Nat × Nat × Address × U256 × Bytes × Array Access ×
      Array Authorization × U256 × U256 × U256 :=
  (tx.chainId, tx.nonce, tx.maxPriorityFeePerGas, tx.maxFeePerGas, tx.gas, tx.to, tx.value,
    tx.data, tx.accessList, tx.authorizations, tx.yParity, tx.r, tx.s)

private theorem setCode_constructor_fields
    (chainId nonce : U64) (maxPriorityFeePerGas maxFeePerGas gas : Nat) (to : Address)
    (value : U256) (data : Bytes) (accessList : Array Access)
    (authorizations : Array Authorization) (yParity r s : U256) :
    setCodeFields (SetCodeTransaction.mk chainId nonce maxPriorityFeePerGas maxFeePerGas gas to
      value data accessList authorizations yParity r s) =
      (chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data, accessList,
        authorizations, yParity, r, s) := rfl

private theorem setCode_reconstruction (tx : SetCodeTransaction) :
    SetCodeTransaction.mk tx.chainId tx.nonce tx.maxPriorityFeePerGas tx.maxFeePerGas tx.gas tx.to
      tx.value tx.data tx.accessList tx.authorizations tx.yParity tx.r tx.s = tx := rfl

private theorem legacy_payload_inj (tx other : LegacyTransaction) :
    Transaction.legacy tx = Transaction.legacy other ↔ tx = other :=
  ⟨Transaction.legacy.inj, congrArg Transaction.legacy⟩

private theorem accessList_payload_inj (tx other : AccessListTransaction) :
    Transaction.accessList tx = Transaction.accessList other ↔ tx = other :=
  ⟨Transaction.accessList.inj, congrArg Transaction.accessList⟩

private theorem feeMarket_payload_inj (tx other : FeeMarketTransaction) :
    Transaction.feeMarket tx = Transaction.feeMarket other ↔ tx = other :=
  ⟨Transaction.feeMarket.inj, congrArg Transaction.feeMarket⟩

private theorem blob_payload_inj (tx other : BlobTransaction) :
    Transaction.blob tx = Transaction.blob other ↔ tx = other :=
  ⟨Transaction.blob.inj, congrArg Transaction.blob⟩

private theorem setCode_payload_inj (tx other : SetCodeTransaction) :
    Transaction.setCode tx = Transaction.setCode other ↔ tx = other :=
  ⟨Transaction.setCode.inj, congrArg Transaction.setCode⟩

private theorem block_legacy_payload_inj (tx other : LegacyTransaction) :
    BlockTx.legacy tx = BlockTx.legacy other ↔ tx = other :=
  ⟨BlockTx.legacy.inj, congrArg BlockTx.legacy⟩

private theorem block_typed_payload_inj (bytes other : ByteArray) :
    BlockTx.typed bytes = BlockTx.typed other ↔ bytes = other :=
  ⟨BlockTx.typed.inj, congrArg BlockTx.typed⟩

private theorem block_legacy_ne_typed (tx : LegacyTransaction) (bytes : ByteArray) :
    BlockTx.legacy tx ≠ BlockTx.typed bytes := by
  intro h
  cases h

private def transactionTag : Transaction → String
  | .legacy _ => "LegacyTransaction"
  | .accessList _ => "AccessListTransaction"
  | .feeMarket _ => "FeeMarketTransaction"
  | .blob _ => "BlobTransaction"
  | .setCode _ => "SetCodeTransaction"

private theorem transaction_ne_of_tag_ne (tx other : Transaction)
    (h : transactionTag tx ≠ transactionTag other) : tx ≠ other :=
  fun eq ↦ h (congrArg transactionTag eq)

private theorem hasAccessList_cases (l : LegacyTransaction) (a : AccessListTransaction)
    (f : FeeMarketTransaction) (b : BlobTransaction) (s : SetCodeTransaction) :
    hasAccessList (.legacy l) = false ∧
      hasAccessList (.accessList a) = true ∧ hasAccessList (.feeMarket f) = true ∧
      hasAccessList (.blob b) = true ∧ hasAccessList (.setCode s) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def byteValues (bytes : List UInt8) : Json :=
  toJson (bytes.map UInt8.toNat)

private def observeBytes (bytes : Bytes) : Json := byteValues bytes.toList

private def observeAddress (address : Address) : Json := observeBytes address.toBytes

private def observeRecipient : Option Address → Json
  | none => .null
  | some address => observeAddress address

private def observeAccess (entry : Access) : Json :=
  toJson [observeAddress entry.account, toJson (entry.slots.map fun slot ↦
    observeBytes slot.toBytes)]

private def observeAuthorization (auth : Authorization) : Json :=
  toJson [toJson auth.chainId.toNat, observeAddress auth.address, toJson auth.nonce.toNat,
    toJson auth.yParity.toNat, toJson auth.r.toNat, toJson auth.s.toNat]

private def observeLegacy (tx : LegacyTransaction) : List Json :=
  [toJson tx.nonce.toNat, toJson tx.gasPrice, toJson tx.gas, observeRecipient tx.to,
    toJson tx.value.toNat, observeBytes tx.data, toJson tx.v.toNat, toJson tx.r.toNat,
    toJson tx.s.toNat]

private def observeAccessList (tx : AccessListTransaction) : List Json :=
  [toJson tx.chainId.toNat, toJson tx.nonce.toNat, toJson tx.gasPrice, toJson tx.gas,
    observeRecipient tx.to, toJson tx.value.toNat, observeBytes tx.data,
    toJson (tx.accessList.map observeAccess), toJson tx.yParity.toNat, toJson tx.r.toNat,
    toJson tx.s.toNat]

private def observeFeeMarket (tx : FeeMarketTransaction) : List Json :=
  [toJson tx.chainId.toNat, toJson tx.nonce.toNat, toJson tx.maxPriorityFeePerGas,
    toJson tx.maxFeePerGas, toJson tx.gas, observeRecipient tx.to, toJson tx.value.toNat,
    observeBytes tx.data, toJson (tx.accessList.map observeAccess), toJson tx.yParity.toNat,
    toJson tx.r.toNat, toJson tx.s.toNat]

private def observeBlob (tx : BlobTransaction) : List Json :=
  [toJson tx.chainId.toNat, toJson tx.nonce.toNat, toJson tx.maxPriorityFeePerGas,
    toJson tx.maxFeePerGas, toJson tx.gas, observeAddress tx.to, toJson tx.value.toNat,
    observeBytes tx.data, toJson (tx.accessList.map observeAccess),
    toJson tx.maxFeePerBlobGas.toNat,
    toJson (tx.blobVersionedHashes.map fun hash ↦ observeBytes hash.toBytes),
    toJson tx.yParity.toNat, toJson tx.r.toNat, toJson tx.s.toNat]

private def observeSetCode (tx : SetCodeTransaction) : List Json :=
  [toJson tx.chainId.toNat, toJson tx.nonce.toNat, toJson tx.maxPriorityFeePerGas,
    toJson tx.maxFeePerGas, toJson tx.gas, observeAddress tx.to, toJson tx.value.toNat,
    observeBytes tx.data, toJson (tx.accessList.map observeAccess),
    toJson (tx.authorizations.map observeAuthorization), toJson tx.yParity.toNat,
    toJson tx.r.toNat, toJson tx.s.toNat]

private def observeTransaction (tx : Transaction) : String × List Json :=
  (transactionTag tx, match tx with
    | .legacy value => observeLegacy value
    | .accessList value => observeAccessList value
    | .feeMarket value => observeFeeMarket value
    | .blob value => observeBlob value
    | .setCode value => observeSetCode value)

private def observeBlockTx : BlockTx → String × List Json
  | .legacy tx => ("LegacyTransaction", observeLegacy tx)
  | .typed bytes => ("typed", [byteValues bytes.toList])

/-! ### Inputs for the complete source comparisons -/

private def sampleAddress : Address := Address.ofNat 0x000102030405060708090a0b0c0d0e0f10111213
private def zeroAddress : Address := Address.ofNat 0

private def firstSlot : Bytes32 :=
  FixedBytes.ofNat 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f

private def secondSlot : Bytes32 :=
  FixedBytes.ofNat 0x202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f

private def accessList : Array Access :=
  let entry := Access.mk sampleAddress #[firstSlot, secondSlot, firstSlot]
  #[entry, Access.mk zeroAddress #[], entry]

private def blobHashes : Array VersionedHash :=
  #[Hash32.ofBytes32 firstSlot, Hash32.ofBytes32 secondSlot, Hash32.ofBytes32 firstSlot]

private def authorizations : Array Authorization :=
  let first := Authorization.mk (U256.ofNat (2 ^ 255 + 13)) sampleAddress U64.max
    (U8.ofNat 255) (U256.ofNat 14) (U256.ofNat 15)
  let second := Authorization.mk (U256.ofNat 1) zeroAddress U64.zero
    (U8.ofNat 2) (U256.ofNat 16) (U256.ofNat 17)
  #[first, second, first]

private def nonce : U256 := U256.ofNat (2 ^ 255 + 18)
private def gasPrice : Nat := 2 ^ 270 + 3
private def priorityFee : Nat := 2 ^ 270 + 4
private def maxFee : Nat := 2 ^ 271 + 5
private def gas : Nat := 2 ^ 258 + 6
private def value : U256 := U256.ofNat (2 ^ 255 + 7)
private def data : Bytes := Bytes.ofList [0, 255, 128, 0, 1]
private def recoveryId : U256 := U256.ofNat (2 ^ 255 + 8)
private def parity : U256 := U256.ofNat (2 ^ 128 + 9)
private def r : U256 := U256.ofNat (2 ^ 240 + 10)
private def s : U256 := U256.ofNat (2 ^ 245 + 11)
private def maxBlobFee : U256 := U256.ofNat (2 ^ 250 + 12)

private def legacySample (to : Option Address) : LegacyTransaction :=
  LegacyTransaction.mk nonce gasPrice gas to value data recoveryId r s

private def accessListSample (to : Option Address) (entries : Array Access := accessList) :
    Transaction :=
  .accessList (AccessListTransaction.mk U64.max nonce gasPrice gas to value data entries
    parity r s)

private def feeMarketSample (to : Option Address) (entries : Array Access := accessList) :
    Transaction :=
  .feeMarket (FeeMarketTransaction.mk U64.max nonce priorityFee maxFee gas to value data
    entries parity r s)

private def blobSample (to : Address) (entries : Array Access := accessList) : Transaction :=
  .blob (BlobTransaction.mk U64.max nonce priorityFee maxFee gas to value data entries
    maxBlobFee blobHashes parity r s)

private def setCodeSample (to : Address) (entries : Array Access := accessList) : Transaction :=
  .setCode (SetCodeTransaction.mk U64.max U64.max priorityFee maxFee gas to value data
    entries authorizations parity r s)

/-! ### Complete expected observations -/

private def word (bit offset : Nat) : Json := toJson (2 ^ bit + offset)

private def expectedAddress : Json := toJson (List.range 20)
private def expectedZeroAddress : Json := toJson (List.replicate 20 (0 : Nat))
private def expectedData : Json := toJson ([0, 255, 128, 0, 1] : List Nat)
private def expectedU64Max : Json := toJson ((2 : Nat) ^ 64 - 1)

private def expectedHashes : Json :=
  toJson [List.range 32, List.range' 32 32, List.range 32]

private def expectedAccessList : Json :=
  let entry := toJson [expectedAddress, expectedHashes]
  toJson [entry, toJson [expectedZeroAddress, Json.arr #[]], entry]

private def expectedAuthorizations : Json :=
  let first := toJson [word 255 13, expectedAddress, expectedU64Max,
    toJson (255 : Nat), toJson (14 : Nat), toJson (15 : Nat)]
  let second := toJson [toJson (1 : Nat), expectedZeroAddress, toJson (0 : Nat),
    toJson (2 : Nat), toJson (16 : Nat), toJson (17 : Nat)]
  toJson [first, second, first]

private def expectedLegacy (to : Json) : String × List Json :=
  ("LegacyTransaction",
    [word 255 18, word 270 3, word 258 6, to, word 255 7, expectedData,
      word 255 8, word 240 10, word 245 11])

private def expectedAccessListTx (to : Json) : String × List Json :=
  ("AccessListTransaction",
    [expectedU64Max, word 255 18, word 270 3, word 258 6, to, word 255 7, expectedData,
      expectedAccessList, word 128 9, word 240 10, word 245 11])

private def expectedFeeMarket (to : Json) : String × List Json :=
  ("FeeMarketTransaction",
    [expectedU64Max, word 255 18, word 270 4, word 271 5, word 258 6, to,
      word 255 7, expectedData, expectedAccessList, word 128 9, word 240 10, word 245 11])

private def expectedBlob (to : Json) : String × List Json :=
  ("BlobTransaction",
    [expectedU64Max, word 255 18, word 270 4, word 271 5, word 258 6, to,
      word 255 7, expectedData, expectedAccessList, word 250 12, expectedHashes,
      word 128 9, word 240 10, word 245 11])

private def expectedSetCode (to : Json) : String × List Json :=
  ("SetCodeTransaction",
    [expectedU64Max, expectedU64Max, word 270 4, word 271 5, word 258 6, to,
      word 255 7, expectedData, expectedAccessList, expectedAuthorizations,
      word 128 9, word 240 10, word 245 11])

#guard observeTransaction (.legacy (legacySample none)) == expectedLegacy Json.null
#guard observeTransaction (.legacy (legacySample (some zeroAddress))) ==
  expectedLegacy expectedZeroAddress
#guard observeTransaction (accessListSample none) == expectedAccessListTx Json.null
#guard observeTransaction (accessListSample (some zeroAddress)) ==
  expectedAccessListTx expectedZeroAddress
#guard observeTransaction (feeMarketSample none) == expectedFeeMarket Json.null
#guard observeTransaction (feeMarketSample (some zeroAddress)) ==
  expectedFeeMarket expectedZeroAddress
#guard observeTransaction (blobSample zeroAddress) == expectedBlob expectedZeroAddress
#guard observeTransaction (blobSample sampleAddress) == expectedBlob expectedAddress
#guard observeTransaction (setCodeSample zeroAddress) == expectedSetCode expectedZeroAddress
#guard observeTransaction (setCodeSample sampleAddress) == expectedSetCode expectedAddress

#guard !(hasAccessList (.legacy (legacySample none)))
#guard !(hasAccessList (.legacy (legacySample (some zeroAddress))))
#guard [#[], accessList, #[⟨zeroAddress, #[]⟩, ⟨sampleAddress, #[secondSlot, firstSlot, firstSlot]⟩]] |>.all
  (fun entries =>
    hasAccessList (accessListSample none entries) &&
      hasAccessList (accessListSample (some zeroAddress) entries) &&
      hasAccessList (feeMarketSample none entries) &&
      hasAccessList (feeMarketSample (some zeroAddress) entries) &&
      hasAccessList (blobSample zeroAddress entries) &&
      hasAccessList (blobSample sampleAddress entries) &&
      hasAccessList (setCodeSample zeroAddress entries) &&
      hasAccessList (setCodeSample sampleAddress entries))

#guard observeBlockTx (.legacy (legacySample none)) == expectedLegacy Json.null
#guard observeBlockTx (.legacy (legacySample (some zeroAddress))) ==
  expectedLegacy expectedZeroAddress
#guard observeBlockTx (.typed ⟨#[]⟩) == ("typed", [Json.arr #[]])
#guard observeBlockTx (.typed ⟨#[1]⟩) == ("typed", [toJson ([1] : List Nat)])
#guard observeBlockTx (.typed ⟨#[2, 192]⟩) == ("typed", [toJson ([2, 192] : List Nat)])
#guard observeBlockTx (.typed ⟨#[0, 255, 128, 0, 1]⟩) ==
  ("typed", [toJson ([0, 255, 128, 0, 1] : List Nat)])
#guard observeBlockTx (.typed ⟨#[255, 195, 0]⟩) ==
  ("typed", [toJson ([255, 195, 0] : List Nat)])

end STFSpec.Conformance.Block.TransactionCarrierChecks
