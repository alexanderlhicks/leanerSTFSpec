/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Header

/-!
# Raw chain context

Library `EthBlock`. Store the supplied chain ID, block hashes and parent header.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–5 and 7.
-/

namespace STFSpec.Block

open STFSpec.Base

/-- Supplied chain context for block execution.
EELS `src/ethereum/forks/amsterdam/fork.py:138–150`. -/
structure ChainContext where
  chainId : U64
  blockHashes : Array Hash32
  parentHeader : ParentHeader

end STFSpec.Block
