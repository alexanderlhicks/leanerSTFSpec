/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.IncorporateChild
import STFSpec.Vm.Core.Limits
import STFSpec.Vm.Instructions.CallRequest
import STFSpec.Vm.Instructions.ChildOutcome

/-!
# CALL-family resume

Library `EthVmInstructions`. Incorporate the settled child and write only the
part of its output the parent requested. Keep the complete output in return data.
Spec guidance: `STFSpec/informal/modules/EthVmInstructions.md` §§2.6/3/5/7.
-/

namespace STFSpec.Vm.Instructions
open STFSpec.Base STFSpec.Vm.Core

private def pushWithRoom (stack : Stack) (value : U256) (room : stack.size < STACK_DEPTH_LIMIT) :
    Stack :=
  match h : stack.push value with
  | .ok result => result
  | .error error =>
    False.elim (Nat.ne_of_lt room ((Stack.push_eq_error_iff stack value error).mp h).1)

/-- Resume a CALL-family instruction after child settlement. The copied prefix
must be empty or fit in the suspended parent's memory.
EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:443–462`. -/
def resumeAfterCall (cfg : VmConfig) (parent : Frame) (req : CallRequest)
    (c : ChildOutcome) (hs : parent.stack.size < STACK_DEPTH_LIMIT)
    (hw : let n := min req.outSize.toNat c.output.size
          n = 0 ∨ req.outOffset.toNat + n ≤ parent.memory.size) : Frame :=
  let n := min req.outSize.toNat c.output.size
  let copied := c.output.extract 0 n
  have copiedSize : copied.size = n := by
    change (c.output.extract 0 n).size = n
    rw [Bytes.size_extract, Nat.min_eq_left (Nat.min_le_right _ _), Nat.sub_zero]
  let failed := c.error.isSome
  let incorporated := incorporateChild parent c.frame failed c.settled
  let meter := if failed && req.newAccountCharged then
    creditStateGasRefund incorporated.gasMeter cfg.stateCosts.newAccount
  else incorporated.gasMeter
  let result := if failed then U256.zero else U256.ofNat 1
  { incorporated with
    gasMeter := meter
    stack := pushWithRoom parent.stack result hs
    memory := parent.memory.write req.outOffset.toNat copied (by rw [copiedSize]; exact hw)
    returnData := c.output
    pc := parent.pc + 1 }

private theorem resumeAfterCall_pc_stack_returnData (cfg : VmConfig) (parent : Frame)
    (req : CallRequest) (c : ChildOutcome) (hs : parent.stack.size < STACK_DEPTH_LIMIT)
    (hw : let n := min req.outSize.toNat c.output.size
          n = 0 ∨ req.outOffset.toNat + n ≤ parent.memory.size) :
    let resumed := resumeAfterCall cfg parent req c hs hw
    let value := if c.error.isSome then U256.zero else U256.ofNat 1
    resumed.pc = parent.pc + 1 ∧ resumed.stack.toList = value :: parent.stack.toList ∧
      resumed.returnData = c.output := by
  refine ⟨rfl, ?_, rfl⟩
  unfold resumeAfterCall pushWithRoom
  dsimp only
  split
  · next result h => exact ((Stack.push_eq_ok_iff _ result _).mp h).2
  · next error h =>
    exact False.elim (Nat.ne_of_lt hs ((Stack.push_eq_error_iff _ _ error).mp h).1)

private theorem resumeAfterCall_memory (cfg : VmConfig) (parent : Frame) (req : CallRequest)
    (c : ChildOutcome) (hs : parent.stack.size < STACK_DEPTH_LIMIT)
    (hw : let n := min req.outSize.toNat c.output.size
          n = 0 ∨ req.outOffset.toNat + n ≤ parent.memory.size) :
    let memory := (resumeAfterCall cfg parent req c hs hw).memory
    let n := min req.outSize.toNat c.output.size
    let o := req.outOffset.toNat
    memory.size = parent.memory.size ∧
      memory.toBytes = parent.memory.toBytes.take o ++ c.output.toList.take n ++
        parent.memory.toBytes.drop (o + n) ∧ (n = 0 → memory = parent.memory) := by
  unfold resumeAfterCall
  dsimp only
  have slicedSize :
      (c.output.extract 0 (min req.outSize.toNat c.output.size)).size =
        min req.outSize.toNat c.output.size := by
    rw [Bytes.size_extract, Nat.min_eq_left (Nat.min_le_right _ _), Nat.sub_zero]
  refine ⟨Memory.size_write _ _ _ _, ?_, ?_⟩
  · rw [Memory.toBytes_write, Bytes.toList_extract, List.drop_zero, Nat.sub_zero, slicedSize]
  · intro empty
    have emptySlice := slicedSize.trans empty
    simp only [Memory.write, emptySlice, ↓reduceDIte]

private theorem resumeAfterCall_phi (cfg : VmConfig) (parent : Frame) (req : CallRequest)
    (c : ChildOutcome) (hs : parent.stack.size < STACK_DEPTH_LIMIT)
    (hw : let n := min req.outSize.toNat c.output.size
          n = 0 ∨ req.outOffset.toNat + n ≤ parent.memory.size) :
    (resumeAfterCall cfg parent req c hs hw).gasMeter.phi =
      parent.gasMeter.phi + c.frame.gasMeter.phi := by
  unfold resumeAfterCall
  dsimp only
  split
  · rw [creditStateGasRefund_phi]
    exact incorporateChild_phi parent c.frame c.error.isSome c.settled
  · exact incorporateChild_phi parent c.frame c.error.isSome c.settled

end STFSpec.Vm.Instructions
