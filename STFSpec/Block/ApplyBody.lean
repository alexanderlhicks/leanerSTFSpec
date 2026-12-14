/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockAcc
import STFSpec.Block.TransactionEnvelope

/-!
# Apply an Amsterdam block body

Library `EthBlock`. The transaction scan decodes each reached entry and runs the
supplied transaction action before advancing. EELS
`src/ethereum/forks/amsterdam/fork.py:827–828`.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` R-AB and §§3–4, 7.
-/

namespace STFSpec.Block

open STFSpec.Vm.Runner

private def foldBlockTransactions {m : Type → Type} [Monad m] (transactions : Array BlockTx)
    (process : BlockAcc m → Transaction → Nat → BlockM m (BlockAcc m))
    (index : Nat) (acc : BlockAcc m) : BlockM m (BlockAcc m) :=
  if hasNext : index < transactions.size then
    match decodeTransaction transactions[index] with
    | .error fault => throw (.txDecode index fault)
    | .ok tx => do
      let reached ← process acc tx index
      foldBlockTransactions transactions process (index + 1) reached
  else pure acc
termination_by transactions.size - index

private theorem foldBlockTransactions_done (transactions : Array BlockTx)
    (process : BlockAcc Id → Transaction → Nat → BlockM Id (BlockAcc Id))
    (index : Nat) (acc : BlockAcc Id) (done : transactions.size ≤ index) :
    ((foldBlockTransactions transactions process index acc).run.run) = .ok (.ok acc) := by
  rw [foldBlockTransactions, dite_eq_right (Nat.not_lt_of_ge done)]
  rfl

private theorem foldBlockTransactions_next (transactions : Array BlockTx)
    (process : BlockAcc Id → Transaction → Nat → BlockM Id (BlockAcc Id))
    (index : Nat) (acc : BlockAcc Id) (hasNext : index < transactions.size) :
    ((foldBlockTransactions transactions process index acc).run.run) =
      match decodeTransaction transactions[index] with
      | .error fault => .ok (.error (.txDecode index fault))
      | .ok tx => match (process acc tx index).run.run with
        | .error internal => .error internal
        | .ok (.error block) => .ok (.error block)
        | .ok (.ok reached) => (foldBlockTransactions transactions process (index + 1) reached).run.run := by
  rw [foldBlockTransactions, dite_eq_left hasNext]
  cases decodeTransaction transactions[index] with
  | error fault => rfl
  | ok tx =>
    change _ = (show CheckedResult BlockError (BlockAcc Id) from match (process acc tx index).run.run with
      | .error internal => .error internal
      | .ok (.error block) => .ok (.error block)
      | .ok (.ok reached) => (foldBlockTransactions transactions process (index + 1) reached).run.run)
    rw [ExceptT.run_bind, ExceptT.run_bind]
    generalize (process acc tx index).run.run = observed
    cases observed with
    | error internal => rfl
    | ok result => cases result <;> rfl

end STFSpec.Block
