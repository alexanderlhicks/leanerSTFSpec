/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.ReceiptRlp
import STFSpec.Block.Transaction
import STFSpec.Commit.Trie

/-!
# Receipt envelope encoding

Library `EthBlock`. The transaction variant selects the receipt envelope.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §2.1 and §§3–5, 7.
-/

namespace STFSpec.Block

open STFSpec.Codec

/-- Keep a legacy receipt or prefix the receipt RLP with the typed transaction's byte.
Pinned EELS `src/ethereum/forks/amsterdam/blocks.py:394–414`. -/
def encodeReceipt (transaction : Transaction) (receipt : Receipt) : EncodedReceipt :=
  match transaction with
  | .legacy _ => .legacy receipt
  | .accessList _ => .typed (ByteArray.mk #[1] ++ Rlp.encodeOf receipt)
  | .feeMarket _ => .typed (ByteArray.mk #[2] ++ Rlp.encodeOf receipt)
  | .blob _ => .typed (ByteArray.mk #[3] ++ Rlp.encodeOf receipt)
  | .setCode _ => .typed (ByteArray.mk #[4] ++ Rlp.encodeOf receipt)

/-- Interpret the optional receipt envelope for trie preparation.
EELS `src/ethereum/forks/amsterdam/blocks.py:394–414` and
`src/ethereum/merkle_patricia_trie.py:252–269,429–439`. -/
@[instance_reducible] def EncodedReceipt.trieValue : Commit.TrieValue (Option EncodedReceipt) where
  encode
    | none => ByteArray.empty
    | some (.legacy receipt) => Rlp.encodeOf receipt
    | some (.typed bytes) => bytes
  Valid
    | none => False
    | some (.legacy _) => True
    | some (.typed bytes) => bytes ≠ ByteArray.empty
  encode_ne_empty
    | none, valid => False.elim valid
    | some (.legacy _), _ => by
      intro empty
      have size := congrArg ByteArray.size empty
      change (Rlp.encode (.list _)).size = 0 at size
      rw [Rlp.size_encode_list] at size
      split at size <;> omega
    | some (.typed _), valid => valid

/-- Encode a legacy receipt once and retain the complete supplied typed bytes. -/
theorem EncodedReceipt.trieValue_encode (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.encode value =
      (match value with
       | none => ByteArray.empty
       | some (.legacy receipt) => Rlp.encodeOf receipt
       | some (.typed bytes) => bytes) := by
  cases value with
  | none => rfl
  | some value => cases value <;> rfl

/-- Preparation requires a present legacy record or nonempty typed bytes. -/
theorem EncodedReceipt.trieValue_valid (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.Valid value ↔
      (match value with
       | none => False
       | some (.legacy _) => True
       | some (.typed bytes) => bytes ≠ ByteArray.empty) := Iff.rfl

end STFSpec.Block
