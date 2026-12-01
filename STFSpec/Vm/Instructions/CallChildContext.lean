/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Core.Context
import STFSpec.Vm.Instructions.CallRequest

/-!
# Immutable CALL child context

Library `EthVmInstructions`. Form the fixed context for an admitted CALL request.
Spec guidance in `STFSpec/informal/modules/EthVmInstructions.md` §§2.6/5/7 (Q108).
-/

namespace STFSpec.Vm.Instructions
open STFSpec.Vm.Core

/-- Build the immutable child context after the caller establishes the depth bound.
The request carries the opcode's own static flag. The child also inherits
staticness from its parent. EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:395–441`. -/
def childCtxOfCall (ctx : FrameCtx) (req : CallRequest)
    (h : ctx.depth < STACK_DEPTH_LIMIT) : FrameCtx :=
  { ctx with
    caller := req.caller
    currentTarget := req.to
    value := req.value
    callData := req.callData
    codeAddress := some req.codeAddress
    code := req.code
    jumpdests := validJumpDestinations req.code
    depth := ctx.depth + 1
    depth_le := Nat.succ_le_of_lt h
    shouldTransferValue := req.shouldTransferValue
    isStatic := req.isStatic || ctx.isStatic
    disablePrecompiles := req.disablePrecompiles }

/-- The complete immutable CALL context (Q108). -/
theorem childCtxOfCall_eq (ctx : FrameCtx) (req : CallRequest)
    (h : ctx.depth < STACK_DEPTH_LIMIT) :
    childCtxOfCall ctx req h =
      { config := ctx.config
        blockEnv := ctx.blockEnv
        txEnv := ctx.txEnv
        caller := req.caller
        currentTarget := req.to
        value := req.value
        callData := req.callData
        codeAddress := some req.codeAddress
        code := req.code
        jumpdests := validJumpDestinations req.code
        depth := ctx.depth + 1
        depth_le := Nat.succ_le_of_lt h
        shouldTransferValue := req.shouldTransferValue
        isStatic := req.isStatic || ctx.isStatic
        disablePrecompiles := req.disablePrecompiles
        systemAddress := ctx.systemAddress } := rfl

end STFSpec.Vm.Instructions
