/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.TransactionSnapshot
import STFSpec.Vm.Core.StateLift
import STFSpec.Vm.Runner.Output

/-!
# Non-top frame settlement

Library `EthVmRunner`. Settle a reached terminal result and produce the F11
child-return proof. The caller supplies its snapshot and the reached frame's
committed-spill proof. Top-level settlement is separate.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§2.4/2.5/7.
-/

namespace STFSpec.Vm.Runner.Internal
open STFSpec.Base STFSpec.State STFSpec.Vm.Core

private def settleResult :
    (r : FrameResult) → r.frame.gasMeter.stateGasCommittedSpill = 0 →
    {s : FrameResult // ChildSettled s.frame s.error.isSome}
  | ⟨f, output, none⟩, zero =>
    ⟨⟨f, output, none⟩, ⟨zero, trivial⟩⟩
  | ⟨f, output, some .revert⟩, zero =>
    ⟨⟨{f with gasMeter := restoreStateGas f.gasMeter}, output, some .revert⟩,
      ⟨zero, restoreStateGas_post f.gasMeter⟩⟩
  | ⟨f, _, some (.halt error)⟩, zero =>
    let restored := restoreStateGas f.gasMeter
    let forfeited := forfeitRemainingGas restored (restoreStateGas_post f.gasMeter).1
    ⟨⟨{f with gasMeter := forfeited}, Bytes.empty, some (.halt error)⟩,
      ⟨zero, restoreStateGas_post f.gasMeter⟩⟩

/-- Settle a non-top terminal result using the caller's saved writes.
Revert preserves its output and returns restored gas. Exceptional halt clears
output and forfeits execution gas after restoring state gas. Either failure
installs the snapshot and retains current observations. Successful return
leaves meter and world untouched. EELS `vm/interpreter.py:450–469` at the pin. -/
def settleNonTop {m : Type → Type} [Monad m] (saved : TxRevertible)
    (raw : FrameResult) (zero : raw.frame.gasMeter.stateGasCommittedSpill = 0) :
    VmM m {r : FrameResult // ChildSettled r.frame r.error.isSome} :=
  if raw.error.isSome then do
    liftState (restoreTxState saved)
    pure (settleResult raw zero)
  else
    pure (settleResult raw zero)

end STFSpec.Vm.Runner.Internal
