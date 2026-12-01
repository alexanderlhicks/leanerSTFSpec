/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.LogsBloom
import STFSpec.Block.ReceiptEnvelope
import STFSpec.Vm.Core.Exceptions

/-!
# Transaction receipt production

Library `EthBlock`. Produce the envelope from a frame outcome and its logs.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.9, 3–5 and 7.
-/

namespace STFSpec.Block

open STFSpec.Hash STFSpec.Vm.Core

/-- Use the supplied cumulative gas and logs and mark success when the frame error is absent.
EELS `src/ethereum/forks/amsterdam/fork.py:628–662`. -/
def makeReceipt {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : Transaction) (error : Option FrameError) (gas : Nat) (logs : Array Log) :
    m EncodedReceipt := do
  let bloom ← logsBloom logs
  pure (encodeReceipt tx ⟨error.isNone, gas, bloom, logs⟩)

end STFSpec.Block
