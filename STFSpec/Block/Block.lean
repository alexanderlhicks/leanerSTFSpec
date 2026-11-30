/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Header
import STFSpec.Block.Transaction
import STFSpec.Block.Withdrawal

/-!
# Raw Amsterdam block

Library `EthBlock`. The four fields retain their complete supplied values in source order.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.1, 3–5 and 7.
-/

namespace STFSpec.Block

/-- Raw block storage. EELS `src/ethereum/forks/amsterdam/blocks.py:276–324`. -/
structure Block where
  header : Header
  transactions : Array BlockTx
  ommers : Array Header
  withdrawals : Array Withdrawal

end STFSpec.Block
