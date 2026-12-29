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
# CALL family

Library `EthVmInstructions`. Price and prepare each CALL-family opcode
through its first exit or child request. Spec guidance in
`STFSpec/informal/modules/EthVmInstructions.md` §§2.6 and 7.
-/

namespace STFSpec.Vm.Instructions
open STFSpec.Base STFSpec.State STFSpec.Vm.Core

private structure CallOperands where
  requestedGas : U256
  target : Address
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

private def popMemoryOperands (stack : Stack) (gas to value : U256) :
    Except (Stack × ExceptionalHalt) (CallOperands × {s : Stack // s.size < STACK_DEPTH_LIMIT}) := do
  let (inputOffset, s) ← popOperand stack
  let (inputSize, s) ← popOperand s
  let (outputOffset, s) ← popOperand s
  match popped : s.pop with
  | .error error => .error (s, error)
  | .ok (outputSize, remaining) =>
    .ok (⟨gas, Address.ofU256Masked to, value, inputOffset, inputSize, outputOffset, outputSize⟩,
      ⟨remaining, roomAfterPop s remaining outputSize popped⟩)

private def popCallOperands (stack : Stack) :
    Except (Stack × ExceptionalHalt) (CallOperands × {s : Stack // s.size < STACK_DEPTH_LIMIT}) := do
  let (gas, s) ← popOperand stack
  let (to, s) ← popOperand s
  let (value, s) ← popOperand s
  popMemoryOperands s gas to value

private def popSixOperands (stack : Stack) :
    Except (Stack × ExceptionalHalt) (CallOperands × {s : Stack // s.size < STACK_DEPTH_LIMIT}) := do
  let (gas, s) ← popOperand stack
  let (to, s) ← popOperand s
  popMemoryOperands s gas to U256.zero

private structure CallMemory (memory : Memory) (operands : CallOperands) where
  extent : ExtendMemory
  aligned : extent.expandBy % 32 = 0
  inputCovered : operands.inputSize.toNat = 0 ∨
    operands.inputOffset.toNat + operands.inputSize.toNat ≤ memory.size + extent.expandBy
  outputCovered : operands.outputSize.toNat = 0 ∨
    operands.outputOffset.toNat + operands.outputSize.toNat ≤ memory.size + extent.expandBy

private def quoteMemory (cfg : VmConfig) (memory : Memory) (operands : CallOperands) :
    CallMemory memory operands :=
  let windows := [(operands.inputOffset, operands.inputSize), (operands.outputOffset, operands.outputSize)]
  ⟨calculateGasExtendMemory cfg memory windows, calculateGasExtendMemory_aligned cfg memory windows,
    calculateGasExtendMemory_covers cfg memory windows operands.inputOffset operands.inputSize
      (by simp [windows]),
    calculateGasExtendMemory_covers cfg memory windows operands.outputOffset operands.outputSize
      (by simp [windows])⟩

private theorem expandedInputCovered {memory : Memory} {operands : CallOperands}
    (quote : CallMemory memory operands) :
    operands.inputSize.toNat = 0 ∨ operands.inputOffset.toNat + operands.inputSize.toNat ≤
      (memory.expand quote.extent.expandBy quote.aligned).size := by
  rw [← Memory.length_toBytes, Memory.toBytes_expand, List.length_append,
    Memory.length_toBytes, List.length_replicate]
  exact quote.inputCovered

/-- The output window of a memory quote is empty or fits in the memory after the quoted
expansion. -/
private theorem expandedOutputCovered {memory : Memory} {operands : CallOperands}
    (quote : CallMemory memory operands) :
    operands.outputSize.toNat = 0 ∨ operands.outputOffset.toNat + operands.outputSize.toNat ≤
      (memory.expand quote.extent.expandBy quote.aligned).size := by
  rw [← Memory.length_toBytes, Memory.toBytes_expand, List.length_append,
    Memory.length_toBytes, List.length_replicate]
  exact quote.outputCovered

private structure CallCode where
  address : Address
  delegated : Bool
  bytes : ByteArray
  accessedAddresses : AddrSet
  extraCost : Nat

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
    (delegated : Bool) (extraCost : Nat) : VmM m CallCodeResult := do
  let code ← readAccountCode address
  pure (.ok ⟨address, delegated, code, frame.accessedAddresses, extraCost⟩)

private def quoteCode {m : Type → Type} [Monad m] (cfg : VmConfig) (frame : Frame)
    (recipient : Address) (memoryCost transferCost : Nat) : VmM m CallCodeResult :=
  let extra := accountAccessPrice cfg frame recipient + transferCost
  match checkGas frame.gasMeter (extra + memoryCost) with
  | .error error => pure (.error (frame, error))
  | .ok () => do
    let warmed := warmAccount frame recipient
    let code ← readAccountCode recipient
    match getDelegatedCodeAddress (Bytes.ofByteArray code) with
    | none => finishCode warmed recipient false extra
    | some delegate =>
      let delegatedExtra := extra + accountAccessPrice cfg warmed delegate
      match checkGas warmed.gasMeter (delegatedExtra + memoryCost) with
      | .error error => pure (.error (warmed, error))
      | .ok () => finishCode (warmAccount warmed delegate) delegate true delegatedExtra

private def pushZero (stack : Stack) (room : stack.size < STACK_DEPTH_LIMIT) : Stack :=
  match pushed : stack.push U256.zero with
  | .ok result => result
  | .error error =>
    False.elim (Nat.ne_of_lt room ((Stack.push_eq_error_iff stack U256.zero error).mp pushed).1)

private def denyChild (ctx : FrameCtx) (parent : Frame) (grant reservoir : Nat) (charged : Bool)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) : StepResult ctx :=
  let restored := restoreChildGas parent.gasMeter grant reservoir
  let meter := if charged then creditStateGasRefund restored ctx.config.stateCosts.newAccount
    else restored
  .continue { parent with gasMeter := meter, stack := pushZero parent.stack room, pc := parent.pc + 1 }

private structure ChildCall where
  value : U256
  caller : Address
  recipient : Address
  shouldTransferValue : Bool
  isStatic : Bool

/-- For a child request, the output window of the request is empty or fits in the suspended
parent's memory. The property is `True` for every other step result. -/
private abbrev OutputWindowFits {ctx : FrameCtx} : StepResult ctx → Prop
  | .call parent request _ _ =>
    request.outSize.toNat = 0 ∨
      request.outOffset.toNat + request.outSize.toNat ≤ parent.memory.size
  | _ => True

/-- If the output window of `request` is empty or fits in the parent memory, then the window at
`request.outOffset` with length `min request.outSize.toNat output.size`, which receives the
copied prefix of `output`, is also empty or fits in the parent memory. This conclusion is the
copied-window premise of `resumeAfterCall`. -/
private theorem copiedWindowFits (parent : Frame) (request : CallRequest) (output : Bytes)
    (window : request.outSize.toNat = 0 ∨
      request.outOffset.toNat + request.outSize.toNat ≤ parent.memory.size) :
    let copied := min request.outSize.toNat output.size
    copied = 0 ∨ request.outOffset.toNat + copied ≤ parent.memory.size := by
  rcases window with empty | fits
  · exact Or.inl (by simp [empty])
  · exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) fits)

/-- A step result with a proof of `OutputWindowFits` for it. -/
private abbrev CallResult (ctx : FrameCtx) :=
  {result : StepResult ctx // OutputWindowFits result}

/-- The last stage of a CALL-family action. It receives the step result and its
`OutputWindowFits` proof and returns an `α`. -/
private abbrev FinishCall (ctx : FrameCtx) (α : Type) :=
  (result : StepResult ctx) → OutputWindowFits result → α

/-- Return the step result and discard its output-window proof. The public handlers use this
last stage. -/
private def resultOnly {ctx : FrameCtx} : FinishCall ctx (StepResult ctx) :=
  fun result _ ↦ result

/-- Return the step result together with its output-window proof as a `CallResult`. -/
private def resultWithWindow {ctx : FrameCtx} : FinishCall ctx (CallResult ctx) :=
  fun result window ↦ ⟨result, window⟩

private def preflight {α : Type} (ctx : FrameCtx) (finish : FinishCall ctx α)
    (parent : Frame) (operands : CallOperands)
    (code : CallCode) (child : ChildCall) (grant reservoir : Nat) (charged insufficient : Bool)
    (covered : operands.inputSize.toNat = 0 ∨
      operands.inputOffset.toNat + operands.inputSize.toNat ≤ parent.memory.size)
    (outputCovered : operands.outputSize.toNat = 0 ∨
      operands.outputOffset.toNat + operands.outputSize.toNat ≤ parent.memory.size)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) : α :=
  let suspended := { parent with returnData := Bytes.empty }
  if admitted : ctx.depth < STACK_DEPTH_LIMIT ∧ insufficient = false then
    let request : CallRequest :=
      { gas := grant
        stateGasReservoir := reservoir
        value := child.value
        caller := child.caller
        to := child.recipient
        codeAddress := code.address
        shouldTransferValue := child.shouldTransferValue
        isStatic := child.isStatic
        disablePrecompiles := code.delegated
        newAccountCharged := charged
        callData := parent.memory.readBytes operands.inputOffset.toNat operands.inputSize.toNat covered
        code := Bytes.ofByteArray code.bytes
        outOffset := operands.outputOffset
        outSize := operands.outputSize }
    let result : StepResult ctx := .call suspended request admitted.1 room
    finish result outputCovered
  else
    finish (denyChild ctx suspended grant reservoir charged room) trivial

private def forwardCall {m : Type → Type} [Monad m] {α : Type}
    (ctx : FrameCtx) (finish : FinishCall ctx α) (parent : Frame)
    (operands : CallOperands) (memory : CallMemory parent.memory operands) (code : CallCode)
    (charged : Bool) (room : parent.stack.size < STACK_DEPTH_LIMIT) : VmM m α := do
  let grant := calculateMessageCallGas ctx.config operands.value operands.requestedGas.toNat
    parent.gasMeter.gasLeft 0 0 ctx.config.costs.callStipend
  match chargeGas parent.gasMeter grant.cost with
  | .error error => pure (finish (.halt parent error) trivial)
  | .ok forwarded =>
    let (reservoir, drained) := drainStateGasReservoir forwarded
    let expanded := parent.memory.expand memory.extent.expandBy memory.aligned
    let sender ← liftState (getAccount ctx.currentTarget)
    pure (preflight ctx finish { parent with gasMeter := drained, memory := expanded } operands
      code ⟨operands.value, ctx.currentTarget, operands.target, true, false⟩ grant.subCall
      reservoir charged (decide (sender.balance.toNat < operands.value.toNat))
      (expandedInputCovered memory) (expandedOutputCovered memory) room)

private def payCall {m : Type → Type} [Monad m] {α : Type}
    (ctx : FrameCtx) (finish : FinishCall ctx α) (parent : Frame)
    (operands : CallOperands) (memory : CallMemory parent.memory operands) (code : CallCode)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) : VmM m α := do
  let warmed := { parent with accessedAddresses := code.accessedAddresses }
  match chargeGas parent.gasMeter (code.extraCost + memory.extent.cost) with
  | .error error => pure (finish (.halt warmed error) trivial)
  | .ok executionMeter =>
    let charged ← if operands.value = U256.zero then pure false else do
      let alive ← liftState (isAccountAlive operands.target)
      pure (!alive)
    let paid := if charged then chargeStateGas executionMeter ctx.config.stateCosts.newAccount
      else .ok executionMeter
    match paid with
    | .error error =>
      pure (finish (.halt { warmed with gasMeter := executionMeter } error) trivial)
    | .ok meter =>
      forwardCall ctx finish { warmed with gasMeter := meter } operands memory code charged room

private def callAfterPop {m : Type → Type} [Monad m] {α : Type}
    (ctx : FrameCtx) (finish : FinishCall ctx α) (frame : Frame)
    (operands : CallOperands) (room : frame.stack.size < STACK_DEPTH_LIMIT) :
    VmM m α := do
  let memory := quoteMemory ctx.config frame.memory operands
  let transfer := if operands.value = U256.zero then ctx.config.costs.zero else ctx.config.costs.callValue
  match ← quoteCode ctx.config frame operands.target memory.extent.cost transfer with
  | .error (halted, error) => pure (finish (.halt halted error) trivial)
  | .ok code => payCall ctx finish frame operands memory code room

/-- Pop seven operands and run CALL through its first exit or child request. Then pass the
step result and its output-window proof to `finish`. -/
private def callAction {m : Type → Type} [Monad m] {α : Type}
    (ctx : FrameCtx) (finish : FinishCall ctx α) (frame : Frame) : VmM m α :=
  match popCallOperands frame.stack with
  | .error (stack, error) => pure (finish (.halt { frame with stack } error) trivial)
  | .ok (operands, remaining) =>
    let popped := { frame with stack := remaining.val }
    if ctx.isStatic && decide (operands.value ≠ U256.zero) then
      pure (finish (.halt popped .writeInStaticContext) trivial)
    else callAfterPop ctx finish popped operands remaining.property

/-- Pop seven operands and prepare a child call or complete the local exit.
EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:369–441,465–590`. -/
def call {m : Type → Type} [Monad m] : Handler m := fun ctx frame ↦
  callAction ctx resultOnly frame

private inductive LinkedCall
  | callcode
  | delegatecall
  | staticcall

private def LinkedCall.pop (kind : LinkedCall) (stack : Stack) :
    Except (Stack × ExceptionalHalt) (CallOperands × {s : Stack // s.size < STACK_DEPTH_LIMIT}) :=
  match kind with
  | .callcode => popCallOperands stack
  | .delegatecall | .staticcall => popSixOperands stack

private def LinkedCall.child (kind : LinkedCall) (ctx : FrameCtx) (operands : CallOperands) : ChildCall :=
  match kind with
  | .callcode => ⟨operands.value, ctx.currentTarget, ctx.currentTarget, true, false⟩
  | .delegatecall => ⟨ctx.value, ctx.caller, ctx.currentTarget, false, false⟩
  | .staticcall => ⟨U256.zero, ctx.currentTarget, operands.target, true, true⟩

private def linkedAfterPop {m : Type → Type} [Monad m] {α : Type} (kind : LinkedCall)
    (ctx : FrameCtx) (finish : FinishCall ctx α) (parent : Frame) (operands : CallOperands)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) : VmM m α := do
  let cfg := ctx.config
  let memory := quoteMemory cfg parent.memory operands
  let transfer := match kind with
    | .callcode => if operands.value = U256.zero then cfg.costs.zero else cfg.costs.callValue
    | .delegatecall | .staticcall => 0
  match ← quoteCode cfg parent operands.target memory.extent.cost transfer with
  | .error (halted, fault) => pure (finish (.halt halted fault) trivial)
  | .ok code =>
    let warmed := { parent with accessedAddresses := code.accessedAddresses }
    let grant := calculateMessageCallGas cfg operands.value operands.requestedGas.toNat
      parent.gasMeter.gasLeft memory.extent.cost code.extraCost cfg.costs.callStipend
    match chargeGas parent.gasMeter (grant.cost + memory.extent.cost) with
    | .error fault => pure (finish (.halt warmed fault) trivial)
    | .ok paid =>
      let (reservoir, drained) := drainStateGasReservoir paid
      let expanded := parent.memory.expand memory.extent.expandBy memory.aligned
      let dispatch (insufficient : Bool) :=
        preflight ctx finish { warmed with gasMeter := drained, memory := expanded } operands code
          (kind.child ctx operands) grant.subCall reservoir false insufficient
          (expandedInputCovered memory) (expandedOutputCovered memory) room
      match kind with
      | .callcode => do
        let sender ← liftState (getAccount ctx.currentTarget)
        pure (dispatch (decide (sender.balance.toNat < operands.value.toNat)))
      | .delegatecall | .staticcall => pure (dispatch false)

/-- Pop the operands of the selected linked opcode and run it through its first exit or child
request. Then pass the step result and its output-window proof to `finish`. -/
private def linkedAction {m : Type → Type} [Monad m] {α : Type} (kind : LinkedCall)
    (ctx : FrameCtx) (finish : FinishCall ctx α) (frame : Frame) : VmM m α :=
  match kind.pop frame.stack with
  | .error (stack, fault) => pure (finish (.halt { frame with stack } fault) trivial)
  | .ok (operands, remaining) =>
    linkedAfterPop kind ctx finish { frame with stack := remaining.val } operands
      remaining.property

/-- Prepare a self-call using the selected code and explicit value.
EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:592–704`. -/
def callcode {m : Type → Type} [Monad m] : Handler m :=
  fun ctx frame ↦ linkedAction .callcode ctx resultOnly frame

/-- Prepare a child with the parent's caller and value and without a value transfer.
EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:781–882`. -/
def delegatecall {m : Type → Type} [Monad m] : Handler m :=
  fun ctx frame ↦ linkedAction .delegatecall ctx resultOnly frame

/-- Prepare a static child at the selected address with zero value.
EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:884–985`. -/
def staticcall {m : Type → Type} [Monad m] : Handler m :=
  fun ctx frame ↦ linkedAction .staticcall ctx resultOnly frame

/-- The `Subtype.val` of `preflight` with `resultWithWindow` is `preflight` with
`resultOnly`. -/
private theorem preflight_erases (ctx : FrameCtx) (parent : Frame) (operands : CallOperands)
    (code : CallCode) (child : ChildCall) (grant reservoir : Nat) (charged insufficient : Bool)
    (inputCovered : operands.inputSize.toNat = 0 ∨
      operands.inputOffset.toNat + operands.inputSize.toNat ≤ parent.memory.size)
    (outputCovered : operands.outputSize.toNat = 0 ∨
      operands.outputOffset.toNat + operands.outputSize.toNat ≤ parent.memory.size)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    (preflight ctx resultWithWindow parent operands code child grant reservoir charged insufficient
      inputCovered outputCovered room).val =
        preflight ctx resultOnly parent operands code child grant reservoir charged insufficient
          inputCovered outputCovered room := by
  dsimp only [preflight]
  split <;> rfl

/-- Mapping `Subtype.val` over `forwardCall` with `resultWithWindow` gives `forwardCall` with
`resultOnly`. -/
private theorem forwardCall_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (parent : Frame) (operands : CallOperands)
    (memory : CallMemory parent.memory operands) (code : CallCode) (charged : Bool)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    Subtype.val <$> forwardCall (m := m) ctx resultWithWindow parent operands memory code
        charged room =
      forwardCall ctx resultOnly parent operands memory code charged room := by
  dsimp only [forwardCall]
  split
  · simp only [map_pure, resultWithWindow, resultOnly]
  · simp only [map_bind, map_pure, preflight_erases]

/-- Mapping `Subtype.val` over `payCall` with `resultWithWindow` gives `payCall` with
`resultOnly`. -/
private theorem payCall_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (parent : Frame) (operands : CallOperands)
    (memory : CallMemory parent.memory operands) (code : CallCode)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    Subtype.val <$> payCall (m := m) ctx resultWithWindow parent operands memory code room =
      payCall ctx resultOnly parent operands memory code room := by
  cases execution : chargeGas parent.gasMeter (code.extraCost + memory.extent.cost) with
  | error error => simp only [payCall, execution, map_pure, resultWithWindow, resultOnly]
  | ok meter =>
    by_cases zero : operands.value = U256.zero
    · simp only [payCall, execution, zero, ite_true, pure_bind, Bool.false_eq_true, ite_false,
        forwardCall_erases]
    · simp only [payCall, execution, zero, ite_false, pure_bind, map_bind]
      apply congrArg (fun next ↦ liftState (m := m) (isAccountAlive operands.target) >>= next)
      funext alive
      split
      · simp only [map_pure, resultWithWindow, resultOnly]
      · exact forwardCall_erases _ _ _ _ _ _ _

/-- Mapping `Subtype.val` over `callAfterPop` with `resultWithWindow` gives `callAfterPop` with
`resultOnly`. -/
private theorem callAfterPop_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (frame : Frame) (operands : CallOperands)
    (room : frame.stack.size < STACK_DEPTH_LIMIT) :
    Subtype.val <$> callAfterPop (m := m) ctx resultWithWindow frame operands room =
      callAfterPop ctx resultOnly frame operands room := by
  simp only [callAfterPop, map_bind]
  congr 1
  funext quoted
  rcases quoted with ⟨halted, fault⟩ | code
  · simp only [map_pure, resultWithWindow, resultOnly]
  · exact payCall_erases _ _ _ _ _ _

/-- Mapping `Subtype.val` over `callAction` with `resultWithWindow` gives the public `call`
handler. -/
private theorem callAction_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (frame : Frame) :
    Subtype.val <$> callAction (m := m) ctx resultWithWindow frame = call ctx frame := by
  dsimp only [call, callAction]
  split
  · simp only [map_pure, resultWithWindow, resultOnly]
  · split
    · simp only [map_pure, resultWithWindow, resultOnly]
    · exact callAfterPop_erases _ _ _ _

/-- Mapping `Subtype.val` over `linkedAfterPop` with `resultWithWindow` gives `linkedAfterPop`
with `resultOnly`. -/
private theorem linkedAfterPop_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (kind : LinkedCall) (ctx : FrameCtx) (parent : Frame) (operands : CallOperands)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    Subtype.val <$> linkedAfterPop (m := m) kind ctx resultWithWindow parent operands room =
      linkedAfterPop kind ctx resultOnly parent operands room := by
  simp only [linkedAfterPop, map_bind]
  congr 1
  funext quoted
  rcases quoted with ⟨halted, fault⟩ | code
  · simp only [map_pure, resultWithWindow, resultOnly]
  · dsimp only
    split
    · simp only [map_pure, resultWithWindow, resultOnly]
    · cases kind <;> simp only [map_bind, map_pure, preflight_erases]

/-- Mapping `Subtype.val` over `linkedAction` with `resultWithWindow` gives `linkedAction` with
`resultOnly`, which the public `callcode`, `delegatecall` and `staticcall` handlers run. -/
private theorem linkedAction_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (kind : LinkedCall) (ctx : FrameCtx) (frame : Frame) :
    Subtype.val <$> linkedAction (m := m) kind ctx resultWithWindow frame =
      linkedAction kind ctx resultOnly frame := by
  dsimp only [linkedAction]
  split
  · simp only [map_pure, resultWithWindow, resultOnly]
  · exact linkedAfterPop_erases _ _ _ _ _

private theorem linked_popFailure {m : Type → Type} [Monad m] (kind : LinkedCall)
    (ctx : FrameCtx) (frame : Frame) (world : VmWorld m) (remaining : Stack)
    (fault : ExceptionalHalt) (popped : kind.pop frame.stack = .error (remaining, fault)) :
    ((linkedAction kind ctx resultOnly frame).run world).run =
      pure (.ok (.halt { frame with stack := remaining } fault, world)) := by
  rw [linkedAction, popped]
  rfl

private theorem call_popFailure {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (world : VmWorld m) (remaining : Stack) (error : ExceptionalHalt)
    (popped : popCallOperands frame.stack = .error (remaining, error)) :
    ((call ctx frame).run world).run =
      pure (.ok (.halt { frame with stack := remaining } error, world)) := by
  rw [call, callAction, popped]
  rfl

private theorem call_staticFailure {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (world : VmWorld m) (operands : CallOperands) (remaining : {s : Stack // s.size < STACK_DEPTH_LIMIT})
    (popped : popCallOperands frame.stack = .ok (operands, remaining))
    (static : ctx.isStatic = true) (nonzero : operands.value ≠ U256.zero) :
    ((call ctx frame).run world).run =
      pure (.ok (.halt { frame with stack := remaining.val } .writeInStaticContext, world)) := by
  have denied : (ctx.isStatic && decide (operands.value ≠ U256.zero)) = true := by
    simp [static, nonzero]
  simp only [call, callAction, popped, denied, ite_true]
  rfl

private theorem quoteCode_initialFailure {m : Type → Type} [Monad m] (cfg : VmConfig) (frame : Frame)
    (target : Address) (memoryCost transferCost : Nat) (world : VmWorld m)
    (short : frame.gasMeter.gasLeft < accountAccessPrice cfg frame target + transferCost + memoryCost) :
    ((quoteCode cfg frame target memoryCost transferCost).run world).run =
      pure (.ok (.error (frame, .outOfGas), world)) := by
  have denied := (checkGas_eq_error_iff frame.gasMeter _ .outOfGas).mpr ⟨short, rfl⟩
  rw [quoteCode, denied]
  rfl

/-- A code quote whose early halt records that the halted frame keeps the opening meter. -/
private abbrev CertifiedQuoteResult (opening : Frame) :=
  Except ({reached : Frame // reached.gasMeter = opening.gasMeter} × ExceptionalHalt) CallCode

/-- Read the code at `address` and return the quote, as `finishCode` does. -/
private def finishCertifiedQuote {m : Type → Type} [Monad m] {opening : Frame} (frame : Frame)
    (address : Address) (delegated : Bool) (extraCost : Nat) :
    VmM m (CertifiedQuoteResult opening) := do
  let code ← readAccountCode address
  pure (.ok ⟨address, delegated, code, frame.accessedAddresses, extraCost⟩)

/-- Warming an address leaves the gas meter unchanged. -/
private theorem warmAccount_gasMeter (frame : Frame) (address : Address) :
    (warmAccount frame address).gasMeter = frame.gasMeter := by
  unfold warmAccount
  split <;> rfl

/-- Quote the target code as `quoteCode` does, and record that an early halt keeps the meter. -/
private def quoteCodeWithCoordinates {m : Type → Type} [Monad m] (cfg : VmConfig) (frame : Frame)
    (recipient : Address) (memoryCost transferCost : Nat) : VmM m (CertifiedQuoteResult frame) :=
  let extra := accountAccessPrice cfg frame recipient + transferCost
  match checkGas frame.gasMeter (extra + memoryCost) with
  | .error error => pure (.error (⟨frame, rfl⟩, error))
  | .ok () => do
    let warmed := warmAccount frame recipient
    let code ← readAccountCode recipient
    match getDelegatedCodeAddress (Bytes.ofByteArray code) with
    | none => finishCertifiedQuote warmed recipient false extra
    | some delegate =>
      let delegatedExtra := extra + accountAccessPrice cfg warmed delegate
      match checkGas warmed.gasMeter (delegatedExtra + memoryCost) with
      | .error error => pure (.error (⟨warmed, warmAccount_gasMeter frame recipient⟩, error))
      | .ok () => finishCertifiedQuote (warmAccount warmed delegate) delegate true delegatedExtra

/-- `reached` has the baseline and committed spill of `opening`. -/
private abbrev KeepsCallMeter (opening reached : GasMeter) : Prop :=
  reached.stateGasBaseline = opening.stateGasBaseline ∧
    reached.stateGasCommittedSpill = opening.stateGasCommittedSpill

/-- A successful execution-gas charge keeps both settlement coordinates. -/
private theorem execCharge_keepsCallMeter (start reached : GasMeter) (price : Nat)
    (charged : chargeGas start price = .ok reached) : KeepsCallMeter start reached := by
  unfold chargeGas at charged
  split at charged
  · contradiction
  · cases charged
    exact ⟨rfl, rfl⟩

/-- A successful state-gas charge keeps both settlement coordinates. -/
private theorem stateCharge_keepsCallMeter (start reached : GasMeter) (price : Nat)
    (charged : chargeStateGas start price = .ok reached) : KeepsCallMeter start reached := by
  unfold chargeStateGas at charged
  split at charged
  · cases charged
    exact ⟨rfl, rfl⟩
  · split at charged
    · cases charged
      exact ⟨rfl, rfl⟩
    · contradiction

namespace Internal

/-- The two settlement coordinates on a CALL-family continuation, halt or suspension. -/
abbrev CallKeepsCoordinates {ctx : FrameCtx} (opening : GasMeter) : StepResult ctx → Prop
  | .continue reached | .halt reached _ | .call reached _ _ _ =>
    KeepsCallMeter opening reached.gasMeter
  | .stop .. | .revert .. | .create .. => False

end Internal

open Internal (CallKeepsCoordinates)

/-- The last stage receives both proofs for the reached CALL-family result. -/
private abbrev FinishCertifiedCall (ctx : FrameCtx) (opening : GasMeter) (α : Type) :=
  (result : StepResult ctx) → OutputWindowFits result → CallKeepsCoordinates opening result → α

/-- The coordinates kept after a charge are also those of the meter before it. -/
private theorem callKeepsCoordinates_trans {ctx : FrameCtx} {opening next : GasMeter}
    (same : KeepsCallMeter opening next) (result : StepResult ctx)
    (kept : CallKeepsCoordinates next result) : CallKeepsCoordinates opening result := by
  cases result <;> first
    | exact ⟨kept.1.trans same.1, kept.2.trans same.2⟩
    | exact False.elim kept

/-- A quoted halt keeps both settlement coordinates of its opening frame. -/
private theorem quotedHalt_keepsCoordinates {ctx : FrameCtx} {opening : Frame}
    (halted : {reached : Frame // reached.gasMeter = opening.gasMeter}) (error : ExceptionalHalt) :
    CallKeepsCoordinates opening.gasMeter (StepResult.halt (ctx := ctx) halted.val error) := by
  change KeepsCallMeter _ halted.val.gasMeter
  rw [halted.property]
  exact ⟨rfl, rfl⟩

/-- Move `finish` past a charge that kept both settlement coordinates. -/
private def FinishCertifiedCall.afterCharge {ctx : FrameCtx} {opening next : GasMeter} {α : Type}
    (finish : FinishCertifiedCall ctx opening α) (same : KeepsCallMeter opening next) :
    FinishCertifiedCall ctx next α :=
  fun result window kept ↦ finish result window (callKeepsCoordinates_trans same result kept)

/-- A denied child keeps both settlement coordinates of the parent. -/
private theorem denyChild_keepsCallMeter (ctx : FrameCtx) (parent : Frame) (grant reservoir : Nat)
    (charged : Bool) (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    CallKeepsCoordinates parent.gasMeter (denyChild ctx parent grant reservoir charged room) := by
  cases charged <;> exact ⟨rfl, rfl⟩

/-- Admit or deny the child as `preflight` does, and pass both proofs to `finish`. -/
private def preflightWithCoordinates {α : Type} (ctx : FrameCtx) (parent : Frame)
    (finish : FinishCertifiedCall ctx parent.gasMeter α) (operands : CallOperands)
    (code : CallCode) (child : ChildCall) (grant reservoir : Nat) (charged insufficient : Bool)
    (covered : operands.inputSize.toNat = 0 ∨
      operands.inputOffset.toNat + operands.inputSize.toNat ≤ parent.memory.size)
    (outputCovered : operands.outputSize.toNat = 0 ∨
      operands.outputOffset.toNat + operands.outputSize.toNat ≤ parent.memory.size)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) : α :=
  let suspended := { parent with returnData := Bytes.empty }
  if admitted : ctx.depth < STACK_DEPTH_LIMIT ∧ insufficient = false then
    let request : CallRequest :=
      { gas := grant
        stateGasReservoir := reservoir
        value := child.value
        caller := child.caller
        to := child.recipient
        codeAddress := code.address
        shouldTransferValue := child.shouldTransferValue
        isStatic := child.isStatic
        disablePrecompiles := code.delegated
        newAccountCharged := charged
        callData :=
          parent.memory.readBytes operands.inputOffset.toNat operands.inputSize.toNat covered
        code := Bytes.ofByteArray code.bytes
        outOffset := operands.outputOffset
        outSize := operands.outputSize }
    let result : StepResult ctx := .call suspended request admitted.1 room
    finish result outputCovered ⟨rfl, rfl⟩
  else
    finish (denyChild ctx suspended grant reservoir charged room) trivial
      (denyChild_keepsCallMeter ctx suspended grant reservoir charged room)

/-- Charge the forwarded gas and drain the reservoir as `forwardCall` does, then pass both proofs
through `preflightWithCoordinates`. -/
private def forwardCallWithCoordinates {m : Type → Type} [Monad m] {α : Type}
    (ctx : FrameCtx) (parent : Frame) (finish : FinishCertifiedCall ctx parent.gasMeter α)
    (operands : CallOperands) (memory : CallMemory parent.memory operands) (code : CallCode)
    (charged : Bool) (room : parent.stack.size < STACK_DEPTH_LIMIT) : VmM m α := do
  let grant := calculateMessageCallGas ctx.config operands.value operands.requestedGas.toNat
    parent.gasMeter.gasLeft 0 0 ctx.config.costs.callStipend
  match paid : chargeGas parent.gasMeter grant.cost with
  | .error error => pure (finish (.halt parent error) trivial ⟨rfl, rfl⟩)
  | .ok forwarded =>
    let reservoir := (drainStateGasReservoir forwarded).1
    let drained := (drainStateGasReservoir forwarded).2
    let expanded := parent.memory.expand memory.extent.expandBy memory.aligned
    let sender ← liftState (getAccount ctx.currentTarget)
    pure (preflightWithCoordinates ctx { parent with gasMeter := drained, memory := expanded }
      (finish.afterCharge (execCharge_keepsCallMeter parent.gasMeter forwarded grant.cost paid))
      operands code ⟨operands.value, ctx.currentTarget, operands.target, true, false⟩ grant.subCall
      reservoir charged (decide (sender.balance.toNat < operands.value.toNat))
      (expandedInputCovered memory) (expandedOutputCovered memory) room)

/-- Pay the access, transfer, memory and new-account charges as `payCall` does, then forward
the call. -/
private def payCallWithCoordinates {m : Type → Type} [Monad m] {α : Type}
    (ctx : FrameCtx) (parent : Frame) (finish : FinishCertifiedCall ctx parent.gasMeter α)
    (operands : CallOperands) (memory : CallMemory parent.memory operands) (code : CallCode)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) : VmM m α := do
  let warmed := { parent with accessedAddresses := code.accessedAddresses }
  match execution : chargeGas parent.gasMeter (code.extraCost + memory.extent.cost) with
  | .error error => pure (finish (.halt warmed error) trivial ⟨rfl, rfl⟩)
  | .ok executionMeter =>
    let charged ← if operands.value = U256.zero then pure false else do
      let alive ← liftState (isAccountAlive operands.target)
      pure (!alive)
    let paid := if charged then chargeStateGas executionMeter ctx.config.stateCosts.newAccount
      else .ok executionMeter
    let afterExecution := finish.afterCharge (execCharge_keepsCallMeter _ _ _ execution)
    match stateCharge : paid with
    | .error error =>
      pure (afterExecution (.halt { warmed with gasMeter := executionMeter } error) trivial
        ⟨rfl, rfl⟩)
    | .ok meter =>
      have kept : KeepsCallMeter executionMeter meter := by
        unfold paid at stateCharge
        split at stateCharge
        · exact stateCharge_keepsCallMeter _ _ _ stateCharge
        · cases stateCharge
          exact ⟨rfl, rfl⟩
      forwardCallWithCoordinates ctx { warmed with gasMeter := meter }
        (afterExecution.afterCharge kept) operands memory code charged room

/-- Quote the memory and code of CALL after its pops, as `callAfterPop` does, then pay for it. -/
private def callAfterPopWithCoordinates {m : Type → Type} [Monad m] {α : Type}
    (ctx : FrameCtx) (frame : Frame) (finish : FinishCertifiedCall ctx frame.gasMeter α)
    (operands : CallOperands) (room : frame.stack.size < STACK_DEPTH_LIMIT) :
    VmM m α := do
  let memory := quoteMemory ctx.config frame.memory operands
  let transfer :=
    if operands.value = U256.zero then ctx.config.costs.zero else ctx.config.costs.callValue
  match ← quoteCodeWithCoordinates ctx.config frame operands.target memory.extent.cost
      transfer with
  | .error (halted, error) =>
    pure (finish (.halt halted.val error) trivial (quotedHalt_keepsCoordinates halted error))
  | .ok code => payCallWithCoordinates ctx frame finish operands memory code room

/-- Pop seven operands and run CALL through its first exit or child request. Then pass the
step result and its output-window proof to `finish`. -/
private def callActionWithCoordinates {m : Type → Type} [Monad m] {α : Type}
    (ctx : FrameCtx) (frame : Frame) (finish : FinishCertifiedCall ctx frame.gasMeter α) :
    VmM m α :=
  match popCallOperands frame.stack with
  | .error (stack, error) => pure (finish (.halt { frame with stack } error) trivial ⟨rfl, rfl⟩)
  | .ok (operands, remaining) =>
    let popped := { frame with stack := remaining.val }
    if ctx.isStatic && decide (operands.value ≠ U256.zero) then
      pure (finish (.halt popped .writeInStaticContext) trivial ⟨rfl, rfl⟩)
    else callAfterPopWithCoordinates ctx popped finish operands remaining.property

/-- Quote, charge and admit the selected linked opcode after its pops, as `linkedAfterPop`
does. -/
private def linkedAfterPopWithCoordinates {m : Type → Type} [Monad m] {α : Type}
    (kind : LinkedCall) (ctx : FrameCtx) (parent : Frame)
    (finish : FinishCertifiedCall ctx parent.gasMeter α) (operands : CallOperands)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) : VmM m α := do
  let cfg := ctx.config
  let memory := quoteMemory cfg parent.memory operands
  let transfer := match kind with
    | .callcode => if operands.value = U256.zero then cfg.costs.zero else cfg.costs.callValue
    | .delegatecall | .staticcall => 0
  match ← quoteCodeWithCoordinates cfg parent operands.target memory.extent.cost transfer with
  | .error (halted, fault) =>
    pure (finish (.halt halted.val fault) trivial (quotedHalt_keepsCoordinates halted fault))
  | .ok code =>
    let warmed := { parent with accessedAddresses := code.accessedAddresses }
    let grant := calculateMessageCallGas cfg operands.value operands.requestedGas.toNat
      parent.gasMeter.gasLeft memory.extent.cost code.extraCost cfg.costs.callStipend
    match charged : chargeGas parent.gasMeter (grant.cost + memory.extent.cost) with
    | .error fault => pure (finish (.halt warmed fault) trivial ⟨rfl, rfl⟩)
    | .ok paid =>
      let reservoir := (drainStateGasReservoir paid).1
      let drained := (drainStateGasReservoir paid).2
      let expanded := parent.memory.expand memory.extent.expandBy memory.aligned
      let dispatch (insufficient : Bool) :=
        preflightWithCoordinates ctx { warmed with gasMeter := drained, memory := expanded }
          (finish.afterCharge (execCharge_keepsCallMeter parent.gasMeter paid _ charged))
          operands code (kind.child ctx operands) grant.subCall reservoir false insufficient
          (expandedInputCovered memory) (expandedOutputCovered memory) room
      match kind with
      | .callcode => do
        let sender ← liftState (getAccount ctx.currentTarget)
        pure (dispatch (decide (sender.balance.toNat < operands.value.toNat)))
      | .delegatecall | .staticcall => pure (dispatch false)

/-- Pop the operands of the selected linked opcode and run it through its first exit or child
request. Then pass the step result and its output-window proof to `finish`. -/
private def linkedActionWithCoordinates {m : Type → Type} [Monad m] {α : Type}
    (kind : LinkedCall) (ctx : FrameCtx) (frame : Frame)
    (finish : FinishCertifiedCall ctx frame.gasMeter α) : VmM m α :=
  match kind.pop frame.stack with
  | .error (stack, fault) => pure (finish (.halt { frame with stack } fault) trivial ⟨rfl, rfl⟩)
  | .ok (operands, remaining) =>
    linkedAfterPopWithCoordinates kind ctx { frame with stack := remaining.val } finish operands
      remaining.property

/-- Forget the meter proof on an early quote halt. -/
private def eraseCertifiedQuote {frame : Frame} : CertifiedQuoteResult frame → CallCodeResult
  | .error (certified, failure) => .error (certified.val, failure)
  | .ok code => .ok code

/-- Erasure turns the certified final code read into `finishCode`. -/
private theorem finishCertifiedQuote_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (opening warmed : Frame) (address : Address) (delegated : Bool) (price : Nat) :
    eraseCertifiedQuote <$>
        finishCertifiedQuote (m := m) (opening := opening) warmed address delegated price =
      finishCode warmed address delegated price := by
  simp only [finishCertifiedQuote, finishCode, map_bind, map_pure, eraseCertifiedQuote]

/-- Erasure turns the certified quote into `quoteCode`. -/
private theorem quoteCodeWithCoordinates_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : VmConfig) (frame : Frame) (address : Address) (memory transfer : Nat) :
    eraseCertifiedQuote <$> quoteCodeWithCoordinates (m := m) cfg frame address memory transfer =
      quoteCode cfg frame address memory transfer := by
  simp only [quoteCodeWithCoordinates, quoteCode]
  split
  · simp only [map_pure, eraseCertifiedQuote]
  · simp only [map_bind]
    congr 1
    funext code
    split
    · apply finishCertifiedQuote_erases
    · split
      · simp only [map_pure, eraseCertifiedQuote]
      · apply finishCertifiedQuote_erases

/-- If `finish` projects back to its result, the certified preflight projects to `preflight`. -/
private theorem preflightWithCoordinates_erases {α : Type} {ctx : FrameCtx}
    (project : α → StepResult ctx) (parent : Frame)
    (finish : FinishCertifiedCall ctx parent.gasMeter α)
    (erases : ∀ result window kept, project (finish result window kept) = result)
    (operands : CallOperands) (code : CallCode) (child : ChildCall)
    (grant reservoir : Nat) (charged insufficient : Bool)
    (inputCovered : operands.inputSize.toNat = 0 ∨
      operands.inputOffset.toNat + operands.inputSize.toNat ≤ parent.memory.size)
    (outputCovered : operands.outputSize.toNat = 0 ∨
      operands.outputOffset.toNat + operands.outputSize.toNat ≤ parent.memory.size)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    project (preflightWithCoordinates ctx parent finish operands code child grant reservoir
      charged insufficient inputCovered outputCovered room) =
    preflight ctx resultOnly parent operands code child grant reservoir charged insufficient
      inputCovered outputCovered room := by
  simp only [preflightWithCoordinates, preflight]
  split <;> exact erases _ _ _

/-- If `finish` projects back to its result, the certified forward projects to
`forwardCall`. -/
private theorem forwardCallWithCoordinates_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} {ctx : FrameCtx} (project : α → StepResult ctx) (parent : Frame)
    (finish : FinishCertifiedCall ctx parent.gasMeter α)
    (erases : ∀ result window kept, project (finish result window kept) = result)
    (operands : CallOperands) (memory : CallMemory parent.memory operands) (code : CallCode)
    (charged : Bool) (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    project <$>
        forwardCallWithCoordinates (m := m) ctx parent finish operands memory code charged room =
      forwardCall ctx resultOnly parent operands memory code charged room := by
  simp only [forwardCallWithCoordinates, forwardCall]
  split <;> rename_i _ paid
  · simp only [paid, map_pure, erases, resultOnly]
  · simp only [paid, map_bind, map_pure]
    congr 1
    funext sender
    apply congrArg pure
    apply preflightWithCoordinates_erases
    intro result window kept
    exact erases result window _

/-- If `finish` projects back to its result, the certified payment projects to `payCall`. -/
private theorem payCallWithCoordinates_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} {ctx : FrameCtx} (project : α → StepResult ctx) (parent : Frame)
    (finish : FinishCertifiedCall ctx parent.gasMeter α)
    (erases : ∀ result window kept, project (finish result window kept) = result)
    (operands : CallOperands) (memory : CallMemory parent.memory operands) (code : CallCode)
    (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    project <$> payCallWithCoordinates (m := m) ctx parent finish operands memory code room =
      payCall ctx resultOnly parent operands memory code room := by
  simp only [payCallWithCoordinates, payCall]
  split <;> rename_i _ paid
  · simp only [paid, map_pure, erases, resultOnly]
  · conv =>
      rhs
      rw [paid]
    by_cases zero : operands.value = U256.zero
    · simp only [zero, ite_true, pure_bind]
      apply forwardCallWithCoordinates_erases
      intro result window kept
      exact erases result window _
    · simp only [zero, ite_false, map_bind]
      congr 1
      funext alive
      simp only [pure_bind]
      split <;> rename_i _ stateCharge
      · simp only [stateCharge, map_pure, FinishCertifiedCall.afterCharge, erases, resultOnly]
      · conv =>
          rhs
          rw [stateCharge]
        apply forwardCallWithCoordinates_erases
        intro result window kept
        exact erases result window _

/-- If `finish` projects back to its result, the certified CALL tail projects to
`callAfterPop`. -/
private theorem callAfterPopWithCoordinates_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} {ctx : FrameCtx} (project : α → StepResult ctx) (parent : Frame)
    (finish : FinishCertifiedCall ctx parent.gasMeter α)
    (erases : ∀ result window kept, project (finish result window kept) = result)
    (operands : CallOperands) (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    project <$> callAfterPopWithCoordinates (m := m) ctx parent finish operands room =
      callAfterPop ctx resultOnly parent operands room := by
  simp only [callAfterPopWithCoordinates, callAfterPop]
  rw [← quoteCodeWithCoordinates_erases]
  simp only [map_bind, bind_map_left]
  congr 1
  funext quoted
  rcases quoted with ⟨error, fault⟩ | code
  · simp only [eraseCertifiedQuote, map_pure, resultOnly, erases]
  · exact payCallWithCoordinates_erases (m := m) project parent finish erases operands _ code room

/-- If `finish` projects back to its result, the certified CALL action projects to `call`. -/
private theorem callActionWithCoordinates_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} {ctx : FrameCtx} (project : α → StepResult ctx) (opening : Frame)
    (finish : FinishCertifiedCall ctx opening.gasMeter α)
    (erases : ∀ result window kept, project (finish result window kept) = result) :
    project <$> callActionWithCoordinates (m := m) ctx opening finish = call ctx opening := by
  simp only [callActionWithCoordinates, call, callAction]
  split
  · simp only [map_pure, erases, resultOnly]
  · split
    · simp only [map_pure, erases, resultOnly]
    · apply callAfterPopWithCoordinates_erases
      exact erases

/-- If `finish` projects back to its result, the certified linked tail projects to
`linkedAfterPop`. -/
private theorem linkedAfterPopWithCoordinates_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} {ctx : FrameCtx} (project : α → StepResult ctx) (kind : LinkedCall) (parent : Frame)
    (finish : FinishCertifiedCall ctx parent.gasMeter α)
    (erases : ∀ result window kept, project (finish result window kept) = result)
    (operands : CallOperands) (room : parent.stack.size < STACK_DEPTH_LIMIT) :
    project <$> linkedAfterPopWithCoordinates (m := m) kind ctx parent finish operands room =
      linkedAfterPop kind ctx resultOnly parent operands room := by
  simp only [linkedAfterPopWithCoordinates, linkedAfterPop]
  rw [← quoteCodeWithCoordinates_erases]
  simp only [map_bind, bind_map_left]
  congr 1
  funext quoted
  rcases quoted with ⟨error, fault⟩ | code
  · simp only [eraseCertifiedQuote, map_pure, erases, resultOnly]
  · dsimp only [eraseCertifiedQuote]
    split <;> rename_i _ paid
    · simp only [paid, map_pure, erases, resultOnly]
    · conv =>
        rhs
        rw [paid]
      cases kind
      · simp only [map_bind, map_pure]
        congr 1
        funext sender
        apply congrArg pure
        apply preflightWithCoordinates_erases
        intro result window kept
        exact erases result window _
      · rw [map_pure]
        apply congrArg pure
        apply preflightWithCoordinates_erases
        intro result window kept
        exact erases result window _
      · rw [map_pure]
        apply congrArg pure
        apply preflightWithCoordinates_erases
        intro result window kept
        exact erases result window _

/-- If `finish` projects back to its result, the certified linked action projects to
`linkedAction`. -/
private theorem linkedActionWithCoordinates_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} {ctx : FrameCtx} (project : α → StepResult ctx) (kind : LinkedCall)
    (opening : Frame) (finish : FinishCertifiedCall ctx opening.gasMeter α)
    (erases : ∀ result window kept, project (finish result window kept) = result) :
    project <$> linkedActionWithCoordinates (m := m) kind ctx opening finish =
      linkedAction kind ctx resultOnly opening := by
  simp only [linkedActionWithCoordinates, linkedAction]
  split
  · simp only [map_pure, erases, resultOnly]
  · apply linkedAfterPopWithCoordinates_erases
    exact erases

namespace Internal

/-- The four CALL-family opcodes that the certified producer can select. -/
inductive CallSelection where
  | call | callcode | delegatecall | staticcall

/-- The reached CALL-family result, with both facts needed at a scheduler suspension. -/
abbrev CertifiedCall (ctx : FrameCtx) (opening : GasMeter) :=
  {result : StepResult ctx // CallKeepsCoordinates opening result ∧
    (match result with
     | .call parent request _ _ => ∀ output : Bytes,
         let copied := min request.outSize.toNat output.size
         copied = 0 ∨ request.outOffset.toNat + copied ≤ parent.memory.size
     | _ => True)}

/-- Pack the reached result with its coordinates and the copied-window proof of a suspension. -/
private def returnCertified {ctx : FrameCtx} {opening : GasMeter} :
    FinishCertifiedCall ctx opening (CertifiedCall ctx opening) := fun result window kept ↦
  ⟨result, kept, by
    cases result <;> first
      | exact fun output ↦ copiedWindowFits _ _ output window
      | trivial⟩

/-- Run the selected reached action and retain both proofs alongside its raw result. -/
def callWithCoordinates {m : Type → Type} [Monad m] (selection : CallSelection)
    (ctx : FrameCtx) (frame : Frame) : VmM m (CertifiedCall ctx frame.gasMeter) :=
  match selection with
  | .call => callActionWithCoordinates ctx frame returnCertified
  | .callcode => linkedActionWithCoordinates .callcode ctx frame returnCertified
  | .delegatecall => linkedActionWithCoordinates .delegatecall ctx frame returnCertified
  | .staticcall => linkedActionWithCoordinates .staticcall ctx frame returnCertified

/-- Select the corresponding raw handler. -/
def CallSelection.handler {m : Type → Type} [Monad m] : CallSelection → Handler m
  | .call => STFSpec.Vm.Instructions.call
  | .callcode => STFSpec.Vm.Instructions.callcode
  | .delegatecall => STFSpec.Vm.Instructions.delegatecall
  | .staticcall => STFSpec.Vm.Instructions.staticcall

/-- Erasure preserves the entire selected handler action. -/
theorem callWithCoordinates_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (selection : CallSelection) (ctx : FrameCtx) (opening : Frame) :
    Subtype.val <$> callWithCoordinates (m := m) selection ctx opening =
      selection.handler ctx opening := by
  cases selection
  · exact callActionWithCoordinates_erases Subtype.val opening returnCertified
      (fun _ _ _ ↦ rfl)
  · exact linkedActionWithCoordinates_erases Subtype.val .callcode opening returnCertified
      (fun _ _ _ ↦ rfl)
  · exact linkedActionWithCoordinates_erases Subtype.val .delegatecall opening returnCertified
      (fun _ _ _ ↦ rfl)
  · exact linkedActionWithCoordinates_erases Subtype.val .staticcall opening returnCertified
      (fun _ _ _ ↦ rfl)

end Internal

end STFSpec.Vm.Instructions
