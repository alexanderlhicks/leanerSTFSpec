/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.ReceiptRlp
import STFSpec.Block.Transaction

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

end STFSpec.Block
