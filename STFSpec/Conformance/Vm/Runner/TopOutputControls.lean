/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Runner.TopOutput

/-!
# Dispatched top-level output controls

Check the refund bounds and distinguish the frame's own output from its
last child return data. Exercise the successful and failed log projections.
-/

namespace STFSpec.Conformance.Vm.Runner.TopOutputControls
open STFSpec.Base STFSpec.Vm.Core STFSpec.Vm.Runner

private def author := Address.ofNat 17
private def deleted := Address.ofNat 23
private def topic := Hash32.ofBytes32 (FixedBytes.ofNat 9)

private def frame (refund : Int) : Frame :=
  ⟨7,Stack.empty,Memory.empty,⟨17,103,90,refund,1,0⟩,
    .leaf [⟨author,#[topic],Bytes.ofList [9,1]⟩],(∅ : AddrSet).insert deleted,
    Bytes.ofList [8],∅,∅⟩

private def control (refund : Int) (fault : Option FrameError) :
    Except VmFault TransactionOutput :=
  Internal.projectTopLevelOutput ⟨frame refund,Bytes.ofList [3,5],fault⟩ 100
    (by change 90 ≤ 100; decide)

private def commonFields (r : TransactionOutput) (stateGasLeft : Nat) (stateGasUsed : Int) :
    Bool :=
  r.gasLeft == 17 && r.stateGasLeft == stateGasLeft && r.stateGasUsed == stateGasUsed &&
    r.returnData.toList == [3,5]

private def successFields (r : TransactionOutput) (refund : Nat) : Bool :=
  let completeLog := match r.logs.toList with
    | [l] => l.address == author && l.topics.toList == [topic] && l.data.toList == [9,1]
    | _ => false
  r.refundCounter == refund && r.error.isNone && completeLog &&
    r.accountsToDelete.toList == [deleted]

#guard (match control 19 none with
  | .ok r => commonFields r 103 (-2) && successFields r 19
  | .error _ => false)
#guard (match control 0 (some (.halt .outOfGas)) with
  | .ok r => commonFields r 103 (-2) && r.logs.toList.isEmpty &&
      r.accountsToDelete.toList.isEmpty &&
      (r.error matches some (.halt .outOfGas)) && r.refundCounter == 0
  | .error _ => false)
#guard (match control 19 (some .revert) with
  | .ok r => commonFields r 103 (-2) && r.logs.toList.isEmpty &&
      r.accountsToDelete.toList.isEmpty &&
      (r.error matches some .revert) && r.refundCounter == 19
  | .error _ => false)
#guard (match control (-1) none with
  | .error (.u256Overflow .refundCounter) => true
  | _ => false)
#guard (match control (2 ^ 256) (some .revert) with
  | .error (.u256Overflow .refundCounter) => true
  | _ => false)
#guard (match control (2 ^ 256 - 1) none with
  | .ok r => commonFields r 103 (-2) && successFields r (2 ^ 256 - 1)
  | .error _ => false)

#guard (
  let returned := { frame 23 with gasMeter := ⟨17,103,100,23,5,11⟩ }
  match Internal.projectTopLevelOutput ⟨returned,Bytes.ofList [3,5],none⟩ 100 (by decide) with
  | .ok r => commonFields r 103 13 && successFields r 23
  | .error _ => false)

end STFSpec.Conformance.Vm.Runner.TopOutputControls
