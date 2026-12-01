/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BalBuilder
import STFSpec.Block.BlockError

/-!
# Block routing for BAL updater errors

Library `EthBlock`. Lift the complete updater diagnostic at the Block boundary.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.12, 5 and 7.
-/

namespace STFSpec.Block

/-- Retain the reached BAL nonce payload and route State errors through the existing adapter.
EELS `src/ethereum/forks/amsterdam/block_access_lists.py:765–824` and
`src/ethereum/forks/amsterdam/state_tracker.py:823–858`. -/
def BlockError.ofBalUpdateError : BalUpdateError → BlockError
  | .state error => ofStateError error
  | .nonceOverflow address nonce => .balNonceOverflow address nonce

end STFSpec.Block
