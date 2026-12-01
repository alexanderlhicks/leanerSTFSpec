/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Instructions

/-!
# CALL child context controls

Library `EthConformance`. Check the immutable context through the Instructions facade.
Spec guidance in `STFSpec/informal/modules/EthVmInstructions.md` §4 (Q108).
-/

namespace STFSpec.Conformance.Vm.Instructions.CallChildContextControls
open STFSpec.Base STFSpec.Vm.Core STFSpec.Vm.Instructions

private theorem inherited (ctx : FrameCtx) (req : CallRequest)
    (h : ctx.depth < STACK_DEPTH_LIMIT) :
    let child := childCtxOfCall ctx req h
    child.config = ctx.config ∧ child.blockEnv = ctx.blockEnv ∧
      child.txEnv = ctx.txEnv ∧ child.systemAddress = ctx.systemAddress := by
  simp [childCtxOfCall_eq]

private theorem requestFields (ctx : FrameCtx) (req : CallRequest)
    (h : ctx.depth < STACK_DEPTH_LIMIT) :
    let child := childCtxOfCall ctx req h
    child.caller = req.caller ∧ child.currentTarget = req.to ∧ child.value = req.value ∧
      child.callData = req.callData ∧ child.codeAddress = some req.codeAddress ∧
      child.code = req.code ∧ child.jumpdests = validJumpDestinations req.code ∧
      child.depth = ctx.depth + 1 ∧ child.shouldTransferValue = req.shouldTransferValue ∧
      child.isStatic = (req.isStatic || ctx.isStatic) ∧
      child.disablePrecompiles = req.disablePrecompiles := by
  simp [childCtxOfCall_eq]

private theorem flags (ctx : FrameCtx) (req : CallRequest)
    (h : ctx.depth < STACK_DEPTH_LIMIT) :
    (childCtxOfCall {ctx with isStatic := false} {req with isStatic := false} h).isStatic = false ∧
    (childCtxOfCall {ctx with isStatic := true} {req with isStatic := false} h).isStatic = true ∧
    (childCtxOfCall {ctx with isStatic := false} {req with isStatic := true} h).isStatic = true ∧
    (childCtxOfCall {ctx with isStatic := true} {req with isStatic := true} h).isStatic = true :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem lastDepthAndZeroCodeAddress (ctx : FrameCtx) (req : CallRequest) :
    let config := {ctx.config with limits := {ctx.config.limits with stackDepthLimit := 0}}
    let bounded : 1023 ≤ STACK_DEPTH_LIMIT := by decide
    let admitted : 1023 < STACK_DEPTH_LIMIT := by decide
    let parent := {ctx with config, depth := 1023, depth_le := bounded}
    let child := childCtxOfCall parent {req with codeAddress := Address.ofNat 0} admitted
    child.depth = 1024 ∧ child.codeAddress = some (Address.ofNat 0) ∧ child.config = config :=
  ⟨rfl, rfl, rfl⟩

private theorem freshJumpMap (ctx : FrameCtx) (req : CallRequest)
    (h : ctx.depth < STACK_DEPTH_LIMIT) :
    let parent := {ctx with jumpdests := validJumpDestinations (Bytes.ofList [0, 91])}
    let child := childCtxOfCall parent {req with code := Bytes.ofList [96, 91, 91]} h
    parent.jumpdests.contains 1 = true ∧ child.jumpdests.contains 1 = false ∧
      child.jumpdests.contains 2 = true := by
  change (validJumpDestinations (Bytes.ofList [0, 91])).contains 1 = true ∧
    (validJumpDestinations (Bytes.ofList [96, 91, 91])).contains 1 = false ∧
    (validJumpDestinations (Bytes.ofList [96, 91, 91])).contains 2 = true
  decide

private theorem ignoresFrameAndResumeFields (ctx : FrameCtx) (req : CallRequest)
    (h : ctx.depth < STACK_DEPTH_LIMIT) (gas reservoir : Nat) (charged : Bool)
    (offset size : U256) :
    childCtxOfCall ctx { req with
      gas := gas
      stateGasReservoir := reservoir
      newAccountCharged := charged
      outOffset := offset
      outSize := size } h = childCtxOfCall ctx req h := rfl

end STFSpec.Conformance.Vm.Instructions.CallChildContextControls
