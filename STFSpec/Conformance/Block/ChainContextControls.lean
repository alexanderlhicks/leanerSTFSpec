/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Raw chain context controls

Library `EthConformance`. Check complete independent field storage through the Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–5 and 7.
-/

namespace STFSpec.Conformance.Block.ChainContextControls

open STFSpec.Base STFSpec.Block STFSpec.Codec

private theorem fields (id : U64) (hashes : Array Hash32) (parent : ParentHeader) :
    let mk : U64 → Array Hash32 → ParentHeader → ChainContext := ChainContext.mk
    let context := mk id hashes parent
    (context.chainId : U64) = id ∧ (context.blockHashes : Array Hash32) = hashes ∧
      (context.parentHeader : ParentHeader) = parent :=
  ⟨rfl, rfl, rfl⟩

private theorem reconstruct (context : ChainContext) :
    ChainContext.mk context.chainId context.blockHashes context.parentHeader = context := rfl

private theorem chain_id_frame (context : ChainContext) (id : U64) :
    let updated := { context with chainId := id }
    updated.chainId = id ∧ updated.blockHashes = context.blockHashes ∧
      updated.parentHeader = context.parentHeader :=
  ⟨rfl, rfl, rfl⟩

private theorem hashes_frame (context : ChainContext) (hashes : Array Hash32) :
    let updated := { context with blockHashes := hashes }
    updated.chainId = context.chainId ∧ updated.blockHashes = hashes ∧
      updated.parentHeader = context.parentHeader :=
  ⟨rfl, rfl, rfl⟩

private theorem parent_frame (context : ChainContext) (parent : ParentHeader) :
    let updated := { context with parentHeader := parent }
    updated.chainId = context.chainId ∧ updated.blockHashes = context.blockHashes ∧
      updated.parentHeader = parent :=
  ⟨rfl, rfl, rfl⟩

private def word (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)

private def head : Header :=
  { parentHash := word (2 ^ 256 - 1)
    ommersHash := word 2
    coinbase := Address.ofNat 3
    stateRoot := word 4
    transactionsRoot := word 5
    receiptRoot := word 6
    bloom := FixedBytes.ofNat 7
    difficulty := 8
    number := 9
    gasLimit := 10001
    gasUsed := 5002
    timestamp := U256.ofNat 33
    extraData := Bytes.ofList [0, 0x80, 0xff]
    prevRandao := FixedBytes.ofNat 10
    nonce := FixedBytes.ofNat 11
    baseFeePerGas := 1000
    withdrawalsRoot := word 12
    blobGasUsed := U64.ofNat 14
    excessBlobGas := U64.ofNat 15
    parentBeaconBlockRoot := word 16
    requestsHash := word 17
    blockAccessListHash := word 18
    slotNumber := U64.ofNat 99 }

private def previous : PrevHeader :=
  let h := head
  ⟨h.parentHash, h.ommersHash, h.coinbase, h.stateRoot, h.transactionsRoot, h.receiptRoot, h.bloom,
    h.difficulty, h.number, h.gasLimit, h.gasUsed, h.timestamp, h.extraData, h.prevRandao, h.nonce,
    h.baseFeePerGas, h.withdrawalsRoot, h.blobGasUsed, h.excessBlobGas, h.parentBeaconBlockRoot,
    h.requestsHash⟩

private def observeParent (parent : ParentHeader) : Bool × ByteArray :=
  match parent with
  | .amsterdam header => (true, Rlp.encodeOf header)
  | .bpo5 header => (false, Rlp.encodeOf header)

private def check (id : U64) (hashes : Array Hash32) : Bool :=
  let amsterdam := ChainContext.mk id hashes (.amsterdam head)
  let bpo5 := ChainContext.mk id hashes (.bpo5 previous)
  amsterdam.chainId == id && amsterdam.blockHashes == hashes &&
    observeParent amsterdam.parentHeader == (true, Rlp.encodeOf head) &&
    bpo5.chainId == id && bpo5.blockHashes == hashes &&
    observeParent bpo5.parentHeader == (false, Rlp.encodeOf previous)

#guard check U64.zero #[]
#guard check (U64.ofNat 17) ((#[2, 1, 2, 0] : Array Nat).map word)
#guard check (U64.ofNat (2 ^ 64 - 1)) ((Array.range 263).map (fun n ↦ word ((3 * n + 41) % 83)))

end STFSpec.Conformance.Block.ChainContextControls
