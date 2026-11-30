/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

/-!
# Intrinsic gas cost

Library `EthBlock`. Raw storage for the execution cost and the calldata floor.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–7.
-/

namespace STFSpec.Block

/-- The two independent intrinsic gas values from pinned EELS
`src/ethereum/forks/amsterdam/transactions.py:43–55`. -/
structure IntrinsicGasCost where
  /-- Intrinsic execution gas. -/
  execution : Nat
  /-- Minimum gas cost based on calldata size and the access list data surcharge. -/
  calldataFloor : Nat

end STFSpec.Block
