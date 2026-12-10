/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.EtherUpdates
import STFSpec.State.TransactionSnapshot
import STFSpec.Vm.Core.Context
import STFSpec.Vm.Core.StateLift
import STFSpec.Vm.Core.TransferLog

/-!
# Message entry preparation

Library `EthVmRunner`. Save the revertible transaction state and apply the
optional message transfer before execution. Spec guidance:
`STFSpec/informal/modules/EthVmRunner.md` §§2.4, 5 and 7.
-/

namespace STFSpec.Vm.Runner

open STFSpec.Base STFSpec.State STFSpec.Vm.Core

/-- Save the entry snapshot, then make the selected transfer. Only a successful
transfer between distinct addresses appends a log. Pinned EELS
`src/ethereum/forks/amsterdam/vm/interpreter.py:414–431`. -/
def prepareMessageTransfer {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame) :
    VmM m (Frame × TxRevertible) := fun world ↦
  let snapshot := copyTxState world.tx
  if ctx.shouldTransferValue && decide (ctx.value ≠ U256.zero) then
    ExceptT.mk do
      match ← ((liftState (moveEther ctx.caller ctx.currentTarget ctx.value)).run world).run with
      | .error fault => pure (.error fault)
      | .ok ((), reached) =>
        let next := if ctx.caller = ctx.currentTarget then f else
          emitTransferLog f ctx.systemAddress reached.tx.block.consts.transferTopic
            ctx.caller ctx.currentTarget ctx.value
        pure (.ok ((next, snapshot), reached))
  else
    ExceptT.mk (pure (.ok ((f, snapshot), world)))

end STFSpec.Vm.Runner
