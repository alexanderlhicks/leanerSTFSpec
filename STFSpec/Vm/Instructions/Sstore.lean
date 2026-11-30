/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.State.CurrentStorage
import STFSpec.State.SetStorage
import STFSpec.State.StorageOriginal
import STFSpec.Vm.Core.StateLift
import STFSpec.Vm.Instructions.Handler
import STFSpec.Vm.Instructions.SstoreCharges

/-!
# SSTORE

Library `EthVmInstructions`. Check execution gas before reading storage, then
pay both charges before the guarded write.
Spec guidance: `STFSpec/informal/modules/EthVmInstructions.md` §§2.4/5/7.
-/

namespace STFSpec.Vm.Instructions

open Base State Core

private def payCharges (meter : GasMeter) (charges : SstoreCharges) :
    Except (ExceptionalHalt × GasMeter) GasMeter :=
  let refunded := addRefund meter charges.refundDelta
  let credited := match charges.stateCredit with
    | none => refunded
    | some amount => creditStateGasRefund refunded amount
  match chargeGas credited charges.execution with
  | .error reason => .error (reason, credited)
  | .ok paid =>
    match chargeStateGas paid charges.state with
    | .error reason => .error (reason, paid)
    | .ok settled => .ok settled

private def readChargeWrite {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame)
    (key : Bytes32) (value : U256) (cold : Bool) : VmM m (StepResult ctx) := do
  let original ← liftState (getStorageOriginal ctx.currentTarget key)
  let current ← liftState (getStorage ctx.currentTarget key)
  let charges := sstoreCharges ctx.config original current value cold
  match payCharges f.gasMeter charges with
  | .error (reason, reached) => pure (.halt { f with gasMeter := reached } reason)
  | .ok paid =>
    liftState (setStorage ctx.currentTarget key value)
    pure (.continue { f with gasMeter := paid, pc := f.pc + 1 })

private def sentryPrice (cfg : VmConfig) (cold : Bool) : Nat :=
  let access := cfg.costs.zero + (if cold then cfg.costs.coldStorageAccess else cfg.costs.warmAccess)
  max access (cfg.costs.callStipend + 1)

private def afterPops {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame)
    (key : Bytes32) (value : U256) : VmM m (StepResult ctx) :=
  let slot := (ctx.currentTarget, key)
  let cold := decide (slot ∉ f.accessedStorageKeys)
  match checkGas f.gasMeter (sentryPrice ctx.config cold) with
  | .error reason => pure (.halt f reason)
  | .ok () =>
    let slots := if cold then f.accessedStorageKeys.insert slot else f.accessedStorageKeys
    readChargeWrite ctx { f with accessedStorageKeys := slots } key value cold

private def sstoreReference {m : Type → Type} [Monad m] : Handler m := fun ctx f ↦
  if ctx.isStatic then
    pure (.halt f .writeInStaticContext)
  else
    match f.stack.pop with
    | .error reason => pure (.halt f reason)
    | .ok (word, rest) =>
      let key := word.toBeBytes32
      match rest.pop with
      | .error reason => pure (.halt { f with stack := rest } reason)
      | .ok (value, tail) =>
        afterPops ctx { f with stack := tail } key value

private theorem pop_error_of_empty (stack : Stack) (empty : stack.size = 0) :
    stack.pop = .error .stackUnderflow := by
  rw [Stack.size_eq_length_toList] at empty
  exact (Stack.pop_eq_error_iff stack .stackUnderflow).mpr ⟨List.length_eq_zero_iff.mp empty, rfl⟩

private theorem pop_failure_impossible (stack : Stack) (reason : ExceptionalHalt)
    (nonempty : stack.size ≠ 0) (failed : stack.pop = .error reason) : False := by
  have empty := ((Stack.pop_eq_error_iff stack reason).mp failed).1
  apply nonempty
  simp [Stack.size_eq_length_toList, empty]

/-- Check static execution before popping the key and value. Check gas before
warming or reading the slot. Pay the storage charges before the guarded write.
EELS `src/ethereum/forks/amsterdam/vm/instructions/storage.py:68–161` at the pin. -/
def sstore {m : Type → Type} [Monad m] : Handler m := fun ctx f ↦
  if ctx.isStatic then
    pure (.halt f .writeInStaticContext)
  else if empty : f.stack.size = 0 then
    pure (.halt f .stackUnderflow)
  else
    match popped : f.stack.pop with
    | .error reason => False.elim (pop_failure_impossible f.stack reason empty popped)
    | .ok (word, rest) =>
      let key := word.toBeBytes32
      if empty : rest.size = 0 then
        pure (.halt { f with stack := rest } .stackUnderflow)
      else
        match popped : rest.pop with
        | .error reason => False.elim (pop_failure_impossible rest reason empty popped)
        | .ok (value, tail) =>
          afterPops ctx { f with stack := tail } key value

private theorem sstore_eq_reference {m : Type → Type} [Monad m] :
    (sstore : Handler m) = sstoreReference := by
  funext ctx f
  unfold sstore sstoreReference
  split
  · rfl
  · split
    · rename_i empty
      rw [pop_error_of_empty f.stack empty]
    · rename_i nonempty
      split
      · rename_i reason popped
        exact False.elim (pop_failure_impossible f.stack reason nonempty popped)
      · rename_i word rest popped
        conv => rhs; rw [popped]; dsimp only
        split
        · rename_i empty
          rw [pop_error_of_empty rest empty]
        · rename_i nonempty
          split
          · rename_i reason popped
            exact False.elim (pop_failure_impossible rest reason nonempty popped)
          · rename_i value tail popped
            conv => rhs; rw [popped]

private theorem sstore_of_static {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame)
    (w : VmWorld m) (static : ctx.isStatic = true) :
    ((sstore ctx f).run w).run = pure (.ok (.halt f .writeInStaticContext, w)) := by
  simp only [sstore_eq_reference, sstoreReference, static, ite_true]
  rfl

private theorem sstore_of_first_pop_error {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (f : Frame) (w : VmWorld m) (reason : ExceptionalHalt)
    (nonstatic : ctx.isStatic = false) (failed : f.stack.pop = .error reason) :
    ((sstore ctx f).run w).run = pure (.ok (.halt f reason, w)) := by
  simp only [sstore_eq_reference, sstoreReference, nonstatic, Bool.false_eq_true, ite_false, failed]
  rfl

private theorem sstore_of_second_pop_error {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (f : Frame) (w : VmWorld m) (word : U256) (rest : Stack)
    (reason : ExceptionalHalt) (nonstatic : ctx.isStatic = false)
    (popped : f.stack.pop = .ok (word, rest)) (failed : rest.pop = .error reason) :
    ((sstore ctx f).run w).run = pure (.ok (.halt { f with stack := rest } reason, w)) := by
  simp only [sstore_eq_reference, sstoreReference, nonstatic, Bool.false_eq_true, ite_false, popped, failed]
  rfl

private theorem sstore_of_pops {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame)
    (word value : U256) (rest tail : Stack) (nonstatic : ctx.isStatic = false)
    (keyPop : f.stack.pop = .ok (word, rest)) (valuePop : rest.pop = .ok (value, tail)) :
    (sstore ctx f : VmM m (StepResult ctx)) =
      afterPops ctx { f with stack := tail } word.toBeBytes32 value := by
  simp only [sstore_eq_reference, sstoreReference, nonstatic, Bool.false_eq_true, ite_false, keyPop, valuePop]

private theorem after_pops_of_sentry_error {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (f : Frame) (w : VmWorld m) (key : Bytes32) (value : U256)
    (reason : ExceptionalHalt)
    (failed : checkGas f.gasMeter
      (sentryPrice ctx.config (decide ((ctx.currentTarget, key) ∉ f.accessedStorageKeys))) =
        .error reason) :
    ((afterPops ctx f key value).run w).run = pure (.ok (.halt f reason, w)) := by
  simp only [afterPops, failed]
  rfl

private theorem after_pops_of_sentry_ok {m : Type → Type} [Monad m]
    (ctx : FrameCtx) (f : Frame) (key : Bytes32) (value : U256)
    (admitted : checkGas f.gasMeter
      (sentryPrice ctx.config (decide ((ctx.currentTarget, key) ∉ f.accessedStorageKeys))) = .ok ()) :
    let slot := (ctx.currentTarget, key)
    let cold := decide (slot ∉ f.accessedStorageKeys)
    let slots := if cold then f.accessedStorageKeys.insert slot else f.accessedStorageKeys
    (afterPops ctx f key value : VmM m (StepResult ctx)) =
      readChargeWrite ctx { f with accessedStorageKeys := slots } key value cold := by
  simp only [afterPops, admitted]

private theorem bind_lift_run {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (action : StateM m α) (next : α → VmM m β) (w : VmWorld m) :
    (((liftState action >>= next).run w).run) = (do
      match ← (action.run w.tx).run with
      | .error error => pure (.error (.state error))
      | .ok (value, tx) => ((next value).run { w with tx := tx }).run) := by
  simp only [StateT.run_bind, ExceptT.run_bind, liftState_run, bind_assoc]
  congr 1
  funext result
  cases result with
  | error _ => simp only [pure_bind]
  | ok result =>
    rcases result with ⟨value, tx⟩
    simp only [pure_bind]

private theorem read_charge_write_run {m : Type → Type} [Monad m] [LawfulMonad m]
    (ctx : FrameCtx) (f : Frame) (w : VmWorld m) (key : Bytes32) (value : U256) (cold : Bool) :
    ((readChargeWrite ctx f key value cold).run w).run = (do
      match ← ((getStorageOriginal ctx.currentTarget key).run w.tx).run with
      | .error error => pure (.error (.state error))
      | .ok (original, originalTx) =>
        match ← ((getStorage ctx.currentTarget key).run originalTx).run with
        | .error error => pure (.error (.state error))
        | .ok (current, currentTx) =>
          let charges := sstoreCharges ctx.config original current value cold
          let refunded := addRefund f.gasMeter charges.refundDelta
          let credited := match charges.stateCredit with
            | none => refunded
            | some amount => creditStateGasRefund refunded amount
          let reached := { w with tx := currentTx }
          match chargeGas credited charges.execution with
          | .error reason =>
            pure (.ok (.halt { f with gasMeter := credited } reason, reached))
          | .ok paid =>
            match chargeStateGas paid charges.state with
            | .error reason => pure (.ok (.halt { f with gasMeter := paid } reason, reached))
            | .ok settled =>
              match ← ((setStorage ctx.currentTarget key value).run currentTx).run with
              | .error error => pure (.error (.state error))
              | .ok (_, updated) =>
                pure (.ok (.continue { f with gasMeter := settled, pc := f.pc + 1 },
                  { w with tx := updated }))) := by
  simp only [readChargeWrite, bind_lift_run]
  congr 1
  funext first
  cases first with
  | error _ => rfl
  | ok first =>
    rcases first with ⟨original, originalTx⟩
    dsimp only
    congr 1
    funext second
    cases second with
    | error _ => rfl
    | ok second =>
      rcases second with ⟨current, currentTx⟩
      let charges := sstoreCharges ctx.config original current value cold
      let refunded := addRefund f.gasMeter charges.refundDelta
      let credited := match charges.stateCredit with
        | none => refunded
        | some amount => creditStateGasRefund refunded amount
      simp only [payCharges]
      cases chargeGas credited charges.execution with
      | error _ => rfl
      | ok paid =>
        dsimp only
        cases chargeStateGas paid charges.state with
        | error _ => rfl
        | ok settled =>
          simp only [bind_lift_run, StateT.run_pure, ExceptT.run_pure]
          congr 1
          funext written
          cases written with
          | error _ => rfl
          | ok written => cases written <;> rfl

end STFSpec.Vm.Instructions
