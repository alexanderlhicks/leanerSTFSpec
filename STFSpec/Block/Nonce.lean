/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockError
import STFSpec.Block.Transaction

/-!
# Transaction nonce check

Library `EthBlock`. Compare the transaction's nonce with the supplied sender nonce.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.5 and 5.
-/

namespace STFSpec.Block

/-- Check whether the transaction nonce equals the sender nonce.
Pinned EELS `src/ethereum/forks/amsterdam/transactions.py:850–857`. -/
def checkNonce (transaction : Transaction) (senderNonce : Nat) : Except TxError Unit :=
  let nonce := match transaction with
    | .legacy tx => tx.nonce.toNat
    | .accessList tx => tx.nonce.toNat
    | .feeMarket tx => tx.nonce.toNat
    | .blob tx => tx.nonce.toNat
    | .setCode tx => tx.nonce.toNat
  if nonce < senderNonce then .error (.nonceMismatch true)
  else if senderNonce < nonce then .error (.nonceMismatch false)
  else .ok ()

end STFSpec.Block
