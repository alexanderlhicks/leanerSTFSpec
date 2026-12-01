/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Block chain history controls

Library `EthConformance`. Check the complete recent hash action through the Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–5 and 7.
-/

namespace STFSpec.Conformance.Block.BlockChainControls

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Hash

private theorem chain_fields {σ : Type} (blocks : Array Block) (state : σ) (chainId : U64) :
    let chain := BlockChain.mk blocks state chainId
    chain.blocks = blocks ∧ chain.state = state ∧ chain.chainId = chainId :=
  ⟨rfl, rfl, rfl⟩

private theorem chain_reconstruct {σ : Type} (chain : BlockChain σ) :
    BlockChain.mk chain.blocks chain.state chain.chainId = chain := rfl

private theorem parents_eq (blocks : Array Block) :
    ((blocks.extract (blocks.size - 255)).map (·.header.parentHash)).toList =
      (blocks.toList.drop (blocks.toList.length - 255)).map (·.header.parentHash) := by
  simp only [Array.toList_map, Array.toList_extract, List.extract, Array.length_toList]
  rw [List.take_of_length_le]
  simp

private theorem parents_size (blocks : Array Block) :
    ((blocks.extract (blocks.size - 255)).map (·.header.parentHash)).size =
      min 255 blocks.size := by
  rw [← Array.length_toList, parents_eq]
  simp only [List.length_map, List.length_drop, Array.length_toList]
  omega

private theorem recent_eq (blocks : Array Block) : blocks.back? = blocks.toList.getLast? := by
  rw [Array.back?_eq_getElem?, List.getLast?_eq_getElem?, Array.length_toList]
  simp

private theorem hash_action {m : Type → Type} [Monad m] [KeccakQuery m] {σ : Type}
    (chain : BlockChain σ) :
    getLast256BlockHashes (m := m) chain = (match chain.blocks.toList.getLast? with
      | none => pure #[]
      | some newest => do
        let digest ← KeccakQuery.keccak (Rlp.encodeOf newest.header)
        pure (((chain.blocks.toList.drop (chain.blocks.toList.length - 255)).map
          (·.header.parentHash)).toArray.push digest)) := by
  rw [getLast256BlockHashes, recent_eq, ← parents_eq]
  cases chain.blocks.toList.getLast? <;> simp only [Array.toArray_toList]

private theorem state_and_id_irrelevant {m : Type → Type} [Monad m] [KeccakQuery m]
    {σ τ : Type} (blocks : Array Block) (state : σ) (otherState : τ) (firstId secondId : U64) :
    getLast256BlockHashes (m := m) (BlockChain.mk blocks state firstId) =
      getLast256BlockHashes (BlockChain.mk blocks otherState secondId) := rfl

private def word (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)

private def header (n : Nat) : Header :=
  { parentHash := word ((3 * n + 5) % 17)
    ommersHash := word 2
    coinbase := Address.ofNat 3
    stateRoot := word 4
    transactionsRoot := word 5
    receiptRoot := word 6
    bloom := FixedBytes.ofNat 7
    difficulty := 8
    number := (17 * n) % 1021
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
    slotNumber := U64.ofNat (99 + n) }

private def history (length : Nat) : Array Block :=
  (Array.range length).map fun i ↦ ⟨header i, #[], #[], #[]⟩

private abbrev Observer := ExceptT Nat (StateM (Option Hash32 × Array ByteArray))

private local instance : KeccakQuery Observer where
  keccak input := ExceptT.mk fun (answer, trace) ↦
    let result := match answer with
      | none => .error 73
      | some hash => .ok hash
    (result, (answer, trace.push input))

private def check (length : Nat) : Bool :=
  let blocks := history length
  let chain := BlockChain.mk blocks true (U64.ofNat 17)
  let changed := blocks.map fun b ↦
    { b with
      transactions := #[.typed (ByteArray.mk #[0])]
      ommers := #[header 3]
      withdrawals := #[⟨U64.ofNat 1, U64.ofNat 2, Address.ofNat 3, U64.ofNat 4⟩] }
  let altered := BlockChain.mk changed (17 : Nat) (U64.ofNat 81)
  let expectedParents :=
    ((List.range length).drop (length - 255)).map (fun i ↦ word ((3 * i + 5) % 17))
  let expectedTrace :=
    if length = 0 then #[] else #[Rlp.encodeOf (header (length - 1))]
  let sample := word 987654
  let expected := if length = 0 then #[] else expectedParents.toArray.push sample
  let run (chain : BlockChain Bool) (answer : Option Hash32) :=
    ((getLast256BlockHashes (m := Observer) chain).run).run (answer, #[])
  let (result, (_, trace)) := run chain (some sample)
  let (other, (_, otherTrace)) :=
    ((getLast256BlockHashes (m := Observer) altered).run).run (some sample, #[])
  let (failed, (_, failedTrace)) := run chain none
  let matchesFailure := match failed with
    | .error reason => length != 0 && reason == 73
    | .ok hashes => length == 0 && hashes.isEmpty
  result.toOption == some expected && other.toOption == some expected &&
    trace == expectedTrace && otherTrace == expectedTrace && failedTrace == expectedTrace &&
    matchesFailure

#guard ([0, 1, 255, 256, 257, 512] : List Nat).all check

end STFSpec.Conformance.Block.BlockChainControls
