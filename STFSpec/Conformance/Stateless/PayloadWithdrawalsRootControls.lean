/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.WithdrawalRlp
import STFSpec.Block.WithdrawalTrieValue
import STFSpec.Commit.Root

/-!
# Payload withdrawals root controls

Library `EthConformance`. The private client commits captured payload withdrawal lists
through the shipped RLP encoder and unsecured trie root. EELS builds the header field
in `src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:42–51` at the pin.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` §§3–4 and §8.
-/

namespace STFSpec.Conformance.Stateless.PayloadWithdrawalsRoot

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Hash

local instance : TrieValue (Option Bytes) := Withdrawal.encodedTrieValue

private abbrev WithdrawalTrie := Trie Bytes (Option Bytes)
private abbrev QueryLog := Array (ByteArray × Hash32)
private abbrev Observe := StateM QueryLog

@[instance_reducible] private def queryTrace : KeccakQuery Observe where
  keccak input := do
    let answer := keccak256 input
    modify fun trace ↦ trace.push (input, answer)
    pure answer

private def positionKey (position : Nat) : Bytes :=
  Bytes.ofByteArray (Rlp.encode (Rlp.ofNat position))

private def withdrawalValue (withdrawal : Withdrawal) : Bytes :=
  Bytes.ofByteArray (Rlp.encodeOf withdrawal)

private theorem withdrawalValue_valid (withdrawal : Withdrawal) :
    TrieValue.Valid (some (withdrawalValue withdrawal) : Option Bytes) := by
  change withdrawalValue withdrawal ≠ Bytes.empty
  intro equal
  have size := congrArg (fun (bytes : Bytes) ↦ bytes.toByteArray.size) equal
  change (Rlp.encodeOf withdrawal).size = 0 at size
  change (Rlp.encode (.list _)).size = 0 at size
  rw [Rlp.size_encode_list] at size
  split at size <;> omega

private def populate (rows : List (Withdrawal × Nat)) (initial : WithdrawalTrie) :
    WithdrawalTrie :=
  rows.foldl (fun trie (withdrawal, position) ↦
    trieSet trie (positionKey position) (some (withdrawalValue withdrawal))) initial

private theorem populate_unsecured (rows : List (Withdrawal × Nat)) (initial : WithdrawalTrie)
    (unsecured : initial.secured = false) : (populate rows initial).secured = false := by
  induction rows generalizing initial with
  | nil => exact unsecured
  | cons row rest ih => exact ih _ unsecured

private theorem populate_safe (rows : List (Withdrawal × Nat)) (initial : WithdrawalTrie)
    (safe : initial.PrepareSafe) : (populate rows initial).PrepareSafe := by
  induction rows generalizing initial with
  | nil => exact safe
  | cons row rest ih =>
    exact ih _ ((trieSet_prepareSafe_iff initial (positionKey row.2)
      (some (withdrawalValue row.1)) safe).mpr (.inr (withdrawalValue_valid row.1)))

private def observe (emptyRoot : Hash32) (withdrawals : List Withdrawal) : Hash32 × QueryLog :=
  let initial : WithdrawalTrie := ⟨false, none, ∅⟩
  let rows := withdrawals.zipIdx
  let trie := populate rows initial
  letI : KeccakQuery Observe := queryTrace
  let action := root (m := Observe) emptyRoot trie (populate_unsecured rows initial rfl)
    (populate_safe rows initial (Trie.prepareSafe_empty false none))
  action.run #[]

private def hashOfNat (value : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat value)

private def emptyRoot : Hash32 := (HashConsts.query (m := Id)).emptyTrieRoot

private def withdrawal (index validator address amount : Nat) : Withdrawal :=
  ⟨U64.ofNat index, U64.ofNat validator, Address.ofNat address, U64.ofNat amount⟩

private def rootMatches (withdrawals : List Withdrawal) (expectedRoot queryCount : Nat) : Bool :=
  let (digest, queries) := observe emptyRoot withdrawals
  digest == hashOfNat expectedRoot && queries.size == queryCount

/-! Captured withdrawals from
`blockchain_tests/for_amsterdam/shanghai/eip4895_withdrawals/withdrawals/` in the pinned
EEST archive. Each expected root is the archived header field. -/

-- withdrawals_root.json, 0x1d457179afb0, block 0
#guard rootMatches []
  0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421 0
#guard (observe (hashOfNat 0xa5) [] |>.1) == hashOfNat 0xa5
#guard (observe (hashOfNat 0xa5) [] |>.2).isEmpty
-- withdrawals_root.json, 0x64a323494484, block 0
private def singletonWithdrawal : List Withdrawal :=
  [withdrawal 0 0 0x60478971839c84963db1986c096a4f416ff31f42 1]

#guard rootMatches singletonWithdrawal
  0xe6df9c8b0020ff28198b5dfe5c841369f278bc988171df7319309d7f40919f61 1

private def zeroAmounts : List Withdrawal :=
  [withdrawal 0 0 0xc0f6dc9e5836f54caadbf59cc69346c508e1992b 0,
    withdrawal 0 0 0x37f536464af59c8d7358cae965f92cbeadd58dcb 0]

-- zero_amount.json, 0xa7af01f68d68, block 0
#guard rootMatches zeroAmounts
  0x3120ed99200ee588dac5caedf41e5b8c865cf7024d5704ae4c85224318e1c361 1
#guard (observe emptyRoot zeroAmounts).2.toList.map (fun query ↦ query.1.data.toList) ==
  [[0xf8, 0x47, 0xdb, 0x31, 0x99, 0xd8, 0x80, 0x80, 0x94, 0x37, 0xf5, 0x36, 0x46, 0x4a,
    0xf5, 0x9c, 0x8d, 0x73, 0x58, 0xca, 0xe9, 0x65, 0xf9, 0x2c, 0xbe, 0xad, 0xd5, 0x8d,
    0xcb, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0xdb, 0x30, 0x99, 0xd8, 0x80,
    0x80, 0x94, 0xc0, 0xf6, 0xdc, 0x9e, 0x58, 0x36, 0xf5, 0x4c, 0xaa, 0xdb, 0xf5, 0x9c,
    0xc6, 0x93, 0x46, 0xc5, 0x08, 0xe1, 0x99, 0x2b, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80]]

private def mixedAmounts : List Withdrawal := zeroAmounts ++
  [withdrawal 1 0 0x95d1be958d22adf294428c13cc71d89ff320bfd3 1,
    withdrawal 2 0 0x621bccc1be164ceafcc132dd24bd847f2cd8992c (2 ^ 64 - 1)]

-- zero_amount.json, 0x2e697d4fa31b, block 0
#guard rootMatches mixedAmounts
  0x022ff2c13ad1e20e1e8df006d4bb0f555184e2e7a3fec6be30bb38a8cf0d99a7 3
#guard (observe emptyRoot mixedAmounts).2.toList.map
    (fun (input, answer) ↦ (input.size, answer)) ==
  [(36, hashOfNat 0x715b0e6beb7e85a86bb8f0a700a6b220aad52ce0a5974c4dbda753cb338099f5),
    (105, hashOfNat 0xb4b678ab31818d7b38d72ef3cefb09f7081503f970d809389f56bb08bb3fcc17),
    (78, hashOfNat 0x022ff2c13ad1e20e1e8df006d4bb0f555184e2e7a3fec6be30bb38a8cf0d99a7)]

-- multiple_withdrawals_same_address.json, 0x017506154f91, block 1
private def offsetIndexes : List Withdrawal :=
  (List.range 16).map fun position ↦ withdrawal (position + 16) 1 2 1

#guard rootMatches offsetIndexes
  0x0f3ac4c96514e301b84c6153df7262af39286390710ba08c2086d5a7c0791443 2

-- multiple_withdrawals_same_address.json, 0x377bc2315354, block 0
private def repeatedAddresses : List Withdrawal :=
  let addresses := (List.range 17).map (· + 1) ++ [256, 2 ^ 160 - 1]
  (List.replicate 16 addresses).flatten.zipIdx.map fun (address, position) ↦
    withdrawal position position address 1

#guard repeatedAddresses.length == 304
#guard rootMatches repeatedAddresses
  0x6ddc6bfd5872e436d7d35399660bfe6574086ac552a38aa803057c46897a90d5 72
#guard [0, 1, 127, 128, 255, 256].map (fun position ↦ (positionKey position).toList) ==
  [[0x80], [0x01], [0x7f], [0x81, 0x80], [0x81, 0xff], [0x82, 0x01, 0x00]]

end STFSpec.Conformance.Stateless.PayloadWithdrawalsRoot
