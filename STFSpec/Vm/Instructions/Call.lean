/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.State.AccountDefault
import STFSpec.State.AccountEmptiness
import STFSpec.State.Code
import STFSpec.Vm.Core.CallGas
import STFSpec.Vm.Core.MemoryGas
import STFSpec.Vm.Core.StateLift
import STFSpec.Vm.Instructions.DelegationDesignator
import STFSpec.Vm.Instructions.Handler

/-!
# CALL

Library `EthVmInstructions`. Price and prepare a standalone CALL through
its first exit or child request. Spec guidance in
`STFSpec/informal/modules/EthVmInstructions.md` §§2.6 and 7.
-/

namespace STFSpec.Vm.Instructions
open STFSpec.Base STFSpec.State STFSpec.Vm.Core

private structure CallOperands where
  requestedGas : U256
  recipient : Address
  value : U256
  inputOffset : U256
  inputSize : U256
  outputOffset : U256
  outputSize : U256

private def popOperand (stack : Stack) : Except (Stack × ExceptionalHalt) (U256 × Stack) :=
  match stack.pop with
  | .error error => .error (stack, error)
  | .ok result => .ok result

private theorem roomAfterPop (stack remaining : Stack) (word : U256)
    (popped : stack.pop = .ok (word, remaining)) : remaining.size < STACK_DEPTH_LIMIT := by
  have bound := stack.size_le
  rw [Stack.size_eq_length_toList, (Stack.pop_eq_ok_iff stack remaining word).mp popped] at bound
  rw [Stack.size_eq_length_toList]
  simp only [List.length_cons] at bound
  change remaining.toList.length < 1024
  omega

private def popCallOperands (stack : Stack) :
    Except (Stack × ExceptionalHalt) (CallOperands × {s : Stack // s.size < STACK_DEPTH_LIMIT}) := do
  let (gas, s) ← popOperand stack
  let (to, s) ← popOperand s
  let (value, s) ← popOperand s
  let (inputOffset, s) ← popOperand s
  let (inputSize, s) ← popOperand s
  let (outputOffset, s) ← popOperand s
  match popped : s.pop with
  | .error error => .error (s, error)
  | .ok (outputSize, remaining) =>
    .ok (⟨gas, Address.ofU256Masked to, value, inputOffset, inputSize, outputOffset, outputSize⟩,
      ⟨remaining, roomAfterPop s remaining outputSize popped⟩)

private structure CallMemory (memory : Memory) (operands : CallOperands) where
  extent : ExtendMemory
  aligned : extent.expandBy % 32 = 0
  inputCovered : operands.inputSize.toNat = 0 ∨
    operands.inputOffset.toNat + operands.inputSize.toNat ≤ memory.size + extent.expandBy

private def quoteMemory (cfg : VmConfig) (memory : Memory) (operands : CallOperands) :
    CallMemory memory operands :=
  let windows := [(operands.inputOffset, operands.inputSize), (operands.outputOffset, operands.outputSize)]
  ⟨calculateGasExtendMemory cfg memory windows, calculateGasExtendMemory_aligned cfg memory windows,
    calculateGasExtendMemory_covers cfg memory windows operands.inputOffset operands.inputSize (by simp [windows])⟩

private structure CallCode where
  address : Address
  delegated : Bool
  bytes : ByteArray
  accessedAddresses : AddrSet
  price : Nat

private abbrev CallCodeResult := Except (Frame × ExceptionalHalt) CallCode

private def accountAccessPrice (cfg : VmConfig) (frame : Frame) (address : Address) : Nat :=
  if address ∈ frame.accessedAddresses then cfg.costs.warmAccess else cfg.costs.coldAccountAccess

private def warmAccount (frame : Frame) (address : Address) : Frame :=
  if address ∈ frame.accessedAddresses then frame
  else { frame with accessedAddresses := frame.accessedAddresses.insert address }

private def readAccountCode {m : Type → Type} [Monad m] (address : Address) : VmM m ByteArray := do
  let account ← liftState (getAccount address)
  liftState (getCode account.codeHash)

private def finishCode {m : Type → Type} [Monad m] (frame : Frame) (address : Address)
    (delegated : Bool) (price : Nat) : VmM m CallCodeResult := do
  let code ← readAccountCode address
  pure (.ok ⟨address, delegated, code, frame.accessedAddresses, price⟩)

private def quoteCode {m : Type → Type} [Monad m] (cfg : VmConfig) (frame : Frame)
    (recipient : Address) (memoryCost transferCost : Nat) : VmM m CallCodeResult :=
  let extra := accountAccessPrice cfg frame recipient + transferCost
  match checkGas frame.gasMeter (extra + memoryCost) with
  | .error error => pure (.error (frame, error))
  | .ok () => do
    let warmed := warmAccount frame recipient
    let code ← readAccountCode recipient
    match getDelegatedCodeAddress (Bytes.ofByteArray code) with
    | none => finishCode warmed recipient false (extra + memoryCost)
    | some delegate =>
      let price := extra + accountAccessPrice cfg warmed delegate + memoryCost
      match checkGas warmed.gasMeter price with
      | .error error => pure (.error (warmed, error))
      | .ok () => finishCode (warmAccount warmed delegate) delegate true price

private def pushZero (stack : Stack) (room : stack.size < STACK_DEPTH_LIMIT) : Stack :=
  match pushed : stack.push U256.zero with
  | .ok result => result
  | .error error =>
    False.elim (Nat.ne_of_lt room ((Stack.push_eq_error_iff stack U256.zero error).mp pushed).1)

private def newAccountPrice (cfg : VmConfig) : Nat :=
  cfg.stateCosts.bytesPerNewAccount * cfg.stateCosts.costPerStateByte

private def denyChild (ctx : FrameCtx) (parent : Frame) (grant reservoir : Nat) (charged : Bool)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) : StepResult ctx :=
  let restored := restoreChildGas parent.gasMeter grant reservoir
  let meter := if charged then creditStateGasRefund restored (newAccountPrice ctx.config) else restored
  .continue { parent with gasMeter := meter, stack := pushZero parent.stack room, pc := parent.pc + 1 }

private def forwardCall {m : Type → Type} [Monad m] (ctx : FrameCtx) (parent : Frame)
    (operands : CallOperands) (memory : CallMemory parent.memory operands) (code : CallCode)
    (charged : Bool) (room : parent.stack.size < STACK_DEPTH_LIMIT) : VmM m (StepResult ctx) := do
  let grant := calculateMessageCallGas ctx.config operands.value operands.requestedGas.toNat
    parent.gasMeter.gasLeft 0 0 ctx.config.costs.callStipend
  match chargeGas parent.gasMeter grant.cost with
  | .error error => pure (.halt parent error)
  | .ok forwarded =>
    let (reservoir, drained) := drainStateGasReservoir forwarded
    let expanded := parent.memory.expand memory.extent.expandBy memory.aligned
    let sender ← liftState (getAccount ctx.currentTarget)
    let suspended := { parent with gasMeter := drained, memory := expanded, returnData := Bytes.empty }
    if admitted : ctx.depth < STACK_DEPTH_LIMIT ∧ ¬sender.balance.toNat < operands.value.toNat then
      have covered : operands.inputSize.toNat = 0 ∨
          operands.inputOffset.toNat + operands.inputSize.toNat ≤ expanded.size := by
        dsimp only [expanded]
        rw [← Memory.length_toBytes, Memory.toBytes_expand, List.length_append,
          Memory.length_toBytes, List.length_replicate]
        exact memory.inputCovered
      let request : CallRequest :=
        { gas := grant.subCall
          stateGasReservoir := reservoir
          value := operands.value
          caller := ctx.currentTarget
          to := operands.recipient
          codeAddress := code.address
          shouldTransferValue := true
          isStatic := false
          disablePrecompiles := code.delegated
          newAccountCharged := charged
          callData := expanded.readBytes operands.inputOffset.toNat operands.inputSize.toNat covered
          code := Bytes.ofByteArray code.bytes
          outOffset := operands.outputOffset
          outSize := operands.outputSize }
      pure (.call suspended request admitted.1 room)
    else
      pure (denyChild ctx suspended grant.subCall reservoir charged room)

private def payCall {m : Type → Type} [Monad m] (ctx : FrameCtx) (parent : Frame)
    (operands : CallOperands) (memory : CallMemory parent.memory operands) (code : CallCode)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) : VmM m (StepResult ctx) := do
  let warmed := { parent with accessedAddresses := code.accessedAddresses }
  match chargeGas parent.gasMeter code.price with
  | .error error => pure (.halt warmed error)
  | .ok executionMeter =>
    let charged ← if operands.value = U256.zero then pure false else do
      let alive ← liftState (isAccountAlive operands.recipient)
      pure (!alive)
    let paid := if charged then chargeStateGas executionMeter (newAccountPrice ctx.config)
      else .ok executionMeter
    match paid with
    | .error error => pure (.halt { warmed with gasMeter := executionMeter } error)
    | .ok meter => forwardCall ctx { warmed with gasMeter := meter } operands memory code charged room

private def callAfterPop {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (operands : CallOperands) (room : frame.stack.size < STACK_DEPTH_LIMIT) :
    VmM m (StepResult ctx) := do
  let memory := quoteMemory ctx.config frame.memory operands
  let transfer := if operands.value = U256.zero then ctx.config.costs.zero else ctx.config.costs.callValue
  match ← quoteCode ctx.config frame operands.recipient memory.extent.cost transfer with
  | .error (halted, error) => pure (.halt halted error)
  | .ok code => payCall ctx frame operands memory code room

/-- Pop seven operands and prepare a child call or complete the local exit.
EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:369–441,465–590`. -/
def call {m : Type → Type} [Monad m] : Handler m := fun ctx frame =>
  match popCallOperands frame.stack with
  | .error (stack, error) => pure (.halt { frame with stack } error)
  | .ok (operands, remaining) =>
    let popped := { frame with stack := remaining.val }
    if ctx.isStatic && decide (operands.value ≠ U256.zero) then
      pure (.halt popped .writeInStaticContext)
    else callAfterPop ctx popped operands remaining.property

private theorem call_popFailure {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (world : VmWorld m) (remaining : Stack) (error : ExceptionalHalt)
    (popped : popCallOperands frame.stack = .error (remaining, error)) :
    ((call ctx frame).run world).run =
      pure (.ok (.halt { frame with stack := remaining } error, world)) := by
  rw [call, popped]
  rfl

private theorem call_staticFailure {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (world : VmWorld m) (operands : CallOperands) (remaining : {s : Stack // s.size < STACK_DEPTH_LIMIT})
    (popped : popCallOperands frame.stack = .ok (operands, remaining))
    (static : ctx.isStatic = true) (nonzero : operands.value ≠ U256.zero) :
    ((call ctx frame).run world).run =
      pure (.ok (.halt { frame with stack := remaining.val } .writeInStaticContext, world)) := by
  have denied : (ctx.isStatic && decide (operands.value ≠ U256.zero)) = true := by
    simp [static, nonzero]
  simp only [call, popped, denied, ite_true]
  rfl

private theorem quoteCode_initialFailure {m : Type → Type} [Monad m] (cfg : VmConfig) (frame : Frame)
    (target : Address) (memoryCost transferCost : Nat) (world : VmWorld m)
    (short : frame.gasMeter.gasLeft < accountAccessPrice cfg frame target + transferCost + memoryCost) :
    ((quoteCode cfg frame target memoryCost transferCost).run world).run =
      pure (.ok (.error (frame, .outOfGas), world)) := by
  have denied := (checkGas_eq_error_iff frame.gasMeter _ .outOfGas).mpr ⟨short, rfl⟩
  rw [quoteCode, denied]
  rfl

end STFSpec.Vm.Instructions
