/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Transaction

/-!
# Maximum execution gas fee

Library `EthBlock`. Compute the unbounded fee for a supplied execution gas limit.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.5 and 5.
-/

namespace STFSpec.Block

/-- Price the supplied execution gas limit at the transaction's fee cap.
EELS `src/ethereum/forks/amsterdam/transactions.py:840–847`. -/
def calculateMaxGasFee (tx : Transaction) (gasLimit : Nat) : Nat :=
  let cap := match tx with
    | .legacy tx => tx.gasPrice
    | .accessList tx => tx.gasPrice
    | .feeMarket tx => tx.maxFeePerGas
    | .blob tx => tx.maxFeePerGas
    | .setCode tx => tx.maxFeePerGas
  gasLimit * cap

end STFSpec.Block
