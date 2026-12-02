/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BalBuilder
import STFSpec.Block.BlockOutput
import STFSpec.State.BlockState

namespace STFSpec.Block

/-- The raw block output, block state and BAL builder carried together by the Lean body.
EELS `src/ethereum/forks/amsterdam/fork.py:301–321,813–852` at the pin. -/
abbrev BlockAcc (m : Type → Type) := BlockOutput × State.BlockState m × BalBuilder

end STFSpec.Block
