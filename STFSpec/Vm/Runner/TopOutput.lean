/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Runner.Output
import STFSpec.Vm.Core.VmFault

/-!
# Post-dispatch top-level output

Library `EthVmRunner`. Project an observed result after dispatch without
running or settling a frame. Use the existing refund diagnostic and keep
signed net state-gas usage (R-TOP-3).
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§2.1, 3 and 7.
-/

namespace STFSpec.Vm.Runner.Internal
open STFSpec.Base STFSpec.Vm.Core STFSpec.Vm.Runner

/-- Check the signed refund and project an observed dispatched top frame.
Failed frames contribute no logs or deletions. The output field is independent
of the frame's last child return data.
Pinned EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:295–321`. -/
def projectTopLevelOutput (result : FrameResult) (reservoir : Nat)
    (bounded : result.frame.gasMeter.stateGasBaseline ≤ reservoir) :
    Except VmFault TransactionOutput :=
  let gas := result.frame.gasMeter
  if gas.refundCounter < 0 then .error (.u256Overflow .refundCounter)
  else match U256.ofNat? gas.refundCounter.toNat with
  | none => .error (.u256Overflow .refundCounter)
  | some refund =>
    let (logs, deletes) := match result.error with
      | none => (result.frame.logs, result.frame.accountsToDelete)
      | some _ => (LogRope.empty, (∅ : AddrSet))
    .ok ⟨gas.gasLeft, refund.toNat, logs, deletes, result.error, result.output,
      gas.stateGasLeft, txStateGasUsed gas reservoir bounded⟩

/-- Refund conversion fails exactly for a negative or too-large result. -/
theorem projectTopLevelOutput_error_iff (result : FrameResult) (reservoir : Nat)
    (bounded : result.frame.gasMeter.stateGasBaseline ≤ reservoir) :
    projectTopLevelOutput result reservoir bounded = .error (.u256Overflow .refundCounter) ↔
      result.frame.gasMeter.refundCounter < 0 ∨
        2 ^ 256 ≤ result.frame.gasMeter.refundCounter.toNat := by
  unfold projectTopLevelOutput
  dsimp only
  split
  · rename_i negative
    simp [negative]
  · rename_i notNegative
    simp only [notNegative, false_or]
    generalize castEq : U256.ofNat? result.frame.gasMeter.refundCounter.toNat = cast
    cases cast with
    | none =>
      exact iff_of_true rfl ((U256.ofNat?_eq_none_iff _).1 castEq)
    | some word =>
      have limit := ((U256.ofNat?_eq_some_iff _ _).1 castEq).1
      simp [Nat.not_le.mpr limit]

/-- Complete output on the fitting refund domain. -/
theorem projectTopLevelOutput_ok (result : FrameResult) (reservoir : Nat)
    (bounded : result.frame.gasMeter.stateGasBaseline ≤ reservoir)
    (nonneg : 0 ≤ result.frame.gasMeter.refundCounter)
    (fits : result.frame.gasMeter.refundCounter.toNat < 2 ^ 256) :
    projectTopLevelOutput result reservoir bounded = .ok {
      gasLeft := result.frame.gasMeter.gasLeft
      refundCounter := result.frame.gasMeter.refundCounter.toNat
      logs := if result.error.isSome then .empty else result.frame.logs
      accountsToDelete := if result.error.isSome then ∅ else result.frame.accountsToDelete
      error := result.error
      returnData := result.output
      stateGasLeft := result.frame.gasMeter.stateGasLeft
      stateGasUsed := (reservoir : Int) - (result.frame.gasMeter.stateGasLeft : Int) +
        (result.frame.gasMeter.stateGasSpilled : Int) +
        (result.frame.gasMeter.stateGasCommittedSpill : Int) } := by
  have castEq := (U256.ofNat?_eq_some_iff _ _).2 ⟨fits, U256.toNat_ofNat_of_lt fits⟩
  cases errorEq : result.error <;>
    simp [projectTopLevelOutput, Int.not_lt.mpr nonneg, castEq, U256.toNat_ofNat_of_lt fits,
      errorEq, txStateGasUsed_eq]

end STFSpec.Vm.Runner.Internal
