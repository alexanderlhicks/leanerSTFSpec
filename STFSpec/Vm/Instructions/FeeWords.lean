/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Instructions.Handler
import STFSpec.Base.TaylorExponential

/-!
# Checked context words

Library `EthVmInstructions`. GASPRICE, BASEFEE, NUMBER, GASLIMIT and BLOBBASEFEE
charge before converting their selected context value. BLOBBASEFEE also
checks the selected denominator and computes the price after payment. Each
handler pushes the checked word before advancing the PC.
Spec guidance: `STFSpec/informal/modules/EthVmInstructions.md` §§2/3/5/7.
-/

namespace STFSpec.Vm.Instructions

open STFSpec.Base STFSpec.Vm.Core

private def pushPaidReference (ctx : FrameCtx) (frame : Frame) (word : U256) : StepResult ctx :=
  match frame.stack.push word with
  | .error error => .halt frame error
  | .ok stack => .continue { frame with stack, pc := frame.pc + 1 }

private theorem push_error_contradicts_space (stack : Stack) (word : U256) (error : ExceptionalHalt)
    (space : stack.size ≠ 1024) (failed : stack.push word = .error error) : False :=
  space ((Stack.push_eq_error_iff stack word error).mp failed).1

private def pushPaid (ctx : FrameCtx) (frame : Frame) (word : U256) : StepResult ctx :=
  if full : frame.stack.size = 1024 then
    .halt frame .stackOverflow
  else
    match pushed : frame.stack.push word with
    | .error error => False.elim (push_error_contradicts_space frame.stack word error full pushed)
    | .ok stack => .continue { frame with stack, pc := frame.pc + 1 }

private theorem pushPaid_eq_reference (ctx : FrameCtx) (frame : Frame) (word : U256) :
    pushPaid ctx frame word = pushPaidReference ctx frame word := by
  unfold pushPaid pushPaidReference
  by_cases full : frame.stack.size = 1024
  · have rejected := (Stack.push_eq_error_iff frame.stack word .stackOverflow).mpr ⟨full, rfl⟩
    simp only [dite_eq_left full, rejected]
  · simp only [dite_eq_right full]
    split
    · rename_i error failed
      exact False.elim (push_error_contradicts_space frame.stack word error full failed)
    · rename_i stack pushed
      simp only [pushed]

private def runPaidContextWord {m : Type → Type} [Monad m] (site : OverflowSite) (value : Nat)
    (ctx : FrameCtx) (frame : Frame) : VmM m (StepResult ctx) :=
  match U256.ofNat? value with
  | none => fun _ ↦ ExceptT.mk (pure (.error (.u256Overflow site)))
  | some word => pure (pushPaid ctx frame word)

private def runContextWord {m : Type → Type} [Monad m] (site : OverflowSite) (price value : Nat)
    (ctx : FrameCtx) (frame : Frame) : VmM m (StepResult ctx) :=
  match chargeGas frame.gasMeter price with
  | .error error => pure (.halt frame error)
  | .ok paid => runPaidContextWord site value ctx { frame with gasMeter := paid }

/-- Charge and push the checked effective transaction gas price.
EELS `src/ethereum/forks/amsterdam/vm/instructions/environment.py:307–327`. -/
def gasprice {m : Type → Type} [Monad m] : Handler m :=
  fun ctx frame ↦
    runContextWord .gasPrice ctx.config.costs.opcodeGasPrice ctx.txEnv.effectiveGasPrice ctx frame

/-- Charge and push the checked current block base value.
EELS `src/ethereum/forks/amsterdam/vm/instructions/environment.py:539–559`. -/
def baseFee {m : Type → Type} [Monad m] : Handler m :=
  fun ctx frame ↦
    runContextWord .baseFee ctx.config.costs.opcodeBaseFee ctx.blockEnv.baseFeePerGas ctx frame

/-- Charge and push the checked current block number.
EELS `src/ethereum/forks/amsterdam/vm/instructions/block.py:139–169`. -/
def number {m : Type → Type} [Monad m] : Handler m :=
  fun ctx frame ↦
    runContextWord .blockNumber ctx.config.costs.opcodeNumber ctx.blockEnv.number ctx frame

/-- Charge and push the checked current block gas limit.
EELS `src/ethereum/forks/amsterdam/vm/instructions/block.py:205–235`. -/
def gasLimit {m : Type → Type} [Monad m] : Handler m :=
  fun ctx frame ↦
    runContextWord .blockGasLimit ctx.config.costs.opcodeGasLimit ctx.blockEnv.blockGasLimit ctx frame

private def blobBaseFeeQuote (ctx : FrameCtx) (positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction) : Nat :=
  taylorExponential ctx.config.costs.blobMinGasPrice ctx.blockEnv.excessBlobGas.toNat
    ctx.config.costs.blobBaseFeeUpdateFraction positive

private def blobBaseFeeCappedQuote (ctx : FrameCtx)
    (positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction) : Nat :=
  taylorExponentialCapped ctx.config.costs.blobMinGasPrice ctx.blockEnv.excessBlobGas.toNat
    ctx.config.costs.blobBaseFeeUpdateFraction (2 ^ 256) positive

/-- A quote capped at the first unrepresentable price gives the same checked conversion. -/
private theorem blobBaseFeeCappedQuote_conversion (ctx : FrameCtx)
    (positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction) :
    U256.ofNat? (blobBaseFeeCappedQuote ctx positive) =
      U256.ofNat? (blobBaseFeeQuote ctx positive) := by
  unfold blobBaseFeeCappedQuote
  rw [taylorExponentialCapped_eq]
  change U256.ofNat? (min (2 ^ 256) (blobBaseFeeQuote ctx positive)) =
    U256.ofNat? (blobBaseFeeQuote ctx positive)
  by_cases fits : blobBaseFeeQuote ctx positive < 2 ^ 256
  · rw [Nat.min_eq_right (Nat.le_of_lt fits)]
  · have oversized : 2 ^ 256 ≤ blobBaseFeeQuote ctx positive := Nat.le_of_not_gt fits
    rw [Nat.min_eq_left oversized, (U256.ofNat?_eq_none_iff _).mpr oversized,
      (U256.ofNat?_eq_none_iff _).mpr (Nat.le_refl _)]

/-- Charge, check the selected denominator and push the checked blob base fee.
EELS `src/ethereum/forks/amsterdam/vm/instructions/environment.py:589–610`. -/
def blobBaseFee {m : Type → Type} [Monad m] : Handler m := fun ctx frame ↦
  match chargeGas frame.gasMeter ctx.config.costs.opcodeBlobBaseFee with
  | .error error => pure (.halt frame error)
  | .ok paid =>
    if positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction then
      runPaidContextWord .blobBaseFee (blobBaseFeeCappedQuote ctx positive) ctx
        { frame with gasMeter := paid }
    else
      fun _ ↦ ExceptT.mk (pure (.error .blobBaseFeeDenominatorZero))

private theorem runContextWord_denied {m : Type → Type} [Monad m] (site : OverflowSite) (price value : Nat)
    (ctx : FrameCtx) (frame : Frame) (world : VmWorld m) (short : frame.gasMeter.gasLeft < price) :
    ((runContextWord site price value ctx frame).run world).run = pure (.ok (.halt frame .outOfGas, world)) := by
  have rejected := (chargeGas_eq_error_iff _ _ _).mpr ⟨short, rfl⟩
  simp only [runContextWord, rejected]
  rfl

private theorem runContextWord_conversion_fault {m : Type → Type} [Monad m]
    (site : OverflowSite) (price value : Nat) (ctx : FrameCtx) (frame : Frame) (world : VmWorld m)
    (enough : price ≤ frame.gasMeter.gasLeft) (oversized : 2 ^ 256 ≤ value) :
    ((runContextWord site price value ctx frame).run world).run = pure (.error (.u256Overflow site)) := by
  simp only [runContextWord, chargeGas_of_le _ _ enough, runPaidContextWord,
    (U256.ofNat?_eq_none_iff _).mpr oversized]
  rfl

private theorem word_of_fitting_value (value : Nat) (fits : value < 2 ^ 256) :
    U256.ofNat? value = some (U256.ofNat value) :=
  (U256.ofNat?_eq_some_iff value _).mpr ⟨fits, U256.toNat_ofNat_of_lt fits⟩

private theorem runContextWord_full {m : Type → Type} [Monad m] (site : OverflowSite) (price value : Nat)
    (ctx : FrameCtx) (frame : Frame) (world : VmWorld m)
    (enough : price ≤ frame.gasMeter.gasLeft) (fits : value < 2 ^ 256) (full : frame.stack.size = 1024) :
    ((runContextWord site price value ctx frame).run world).run =
      pure (.ok (.halt { frame with gasMeter.gasLeft := frame.gasMeter.gasLeft - price }
        .stackOverflow, world)) := by
  have rejected := (Stack.push_eq_error_iff frame.stack (U256.ofNat value) .stackOverflow).mpr ⟨full, rfl⟩
  simp only [runContextWord, chargeGas_of_le _ _ enough, runPaidContextWord,
    word_of_fitting_value _ fits, pushPaid_eq_reference, pushPaidReference, rejected]
  rfl

private theorem runContextWord_success {m : Type → Type} [Monad m] (site : OverflowSite) (price value : Nat)
    (ctx : FrameCtx) (frame : Frame) (world : VmWorld m) (enough : price ≤ frame.gasMeter.gasLeft)
    (fits : value < 2 ^ 256) (space : frame.stack.size < 1024) :
    ∃ stack, stack.toList = U256.ofNat value :: frame.stack.toList ∧
      ((runContextWord site price value ctx frame).run world).run =
        pure (.ok (.continue { frame with
          stack := stack
          pc := frame.pc + 1
          gasMeter.gasLeft := frame.gasMeter.gasLeft - price }, world)) := by
  cases pushed : frame.stack.push (U256.ofNat value) with
  | error error =>
    exact False.elim (push_error_contradicts_space _ _ error (Nat.ne_of_lt space) pushed)
  | ok stack =>
    refine ⟨stack, ((Stack.push_eq_ok_iff _ _ _).mp pushed).2, ?_⟩
    simp only [runContextWord, chargeGas_of_le _ _ enough, runPaidContextWord,
      word_of_fitting_value _ fits, pushPaid_eq_reference, pushPaidReference, pushed]
    rfl

private theorem runContextWord_continue_phi (site : OverflowSite) (price value : Nat)
    (ctx : FrameCtx) (frame next : Frame) (world nextWorld : VmWorld Id)
    (result : ((runContextWord site price value ctx frame).run world).run = .ok (.continue next, nextWorld)) :
    next.gasMeter.phi + price = frame.gasMeter.phi := by
  cases charged : chargeGas frame.gasMeter price with
  | error error =>
    simp only [runContextWord, charged] at result
    change Except.ok (StepResult.halt (ctx := ctx) frame error, world) = _ at result
    have impossible := (Prod.mk.inj (Except.ok.inj result)).1
    cases impossible
  | ok meter =>
    cases converted : U256.ofNat? value with
    | none =>
      simp only [runContextWord, charged, runPaidContextWord, converted] at result
      contradiction
    | some word =>
      simp only [runContextWord, charged, runPaidContextWord, converted, pushPaid_eq_reference,
        pushPaidReference] at result
      cases pushed : frame.stack.push word with
      | error error =>
        rw [pushed] at result
        change Except.ok (StepResult.halt (ctx := ctx) { frame with gasMeter := meter } error, world) = _ at result
        have impossible := (Prod.mk.inj (Except.ok.inj result)).1
        cases impossible
      | ok stack =>
        rw [pushed] at result
        have nextFrame := StepResult.continue.inj (Prod.mk.inj (Except.ok.inj result)).1
        subst next
        exact chargeGas_phi frame.gasMeter price meter charged

private theorem runContextWord_continue_progress (site : OverflowSite) (price value : Nat)
    (ctx : FrameCtx) (frame next : Frame) (world nextWorld : VmWorld Id)
    (result : ((runContextWord site price value ctx frame).run world).run = .ok (.continue next, nextWorld))
    (positive : 1 ≤ price) : next.gasMeter.phi + 1 ≤ frame.gasMeter.phi := by
  have accounting := runContextWord_continue_phi site price value ctx frame next world nextWorld result
  omega

private theorem blobBaseFee_denied {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (world : VmWorld m) (short : frame.gasMeter.gasLeft < ctx.config.costs.opcodeBlobBaseFee) :
    ((blobBaseFee ctx frame).run world).run = pure (.ok (.halt frame .outOfGas, world)) := by
  simp only [blobBaseFee, (chargeGas_eq_error_iff _ _ _).mpr ⟨short, rfl⟩]
  rfl

private theorem blobBaseFee_zero {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (world : VmWorld m) (enough : ctx.config.costs.opcodeBlobBaseFee ≤ frame.gasMeter.gasLeft)
    (zero : ctx.config.costs.blobBaseFeeUpdateFraction = 0) :
    ((blobBaseFee ctx frame).run world).run = pure (.error .blobBaseFeeDenominatorZero) := by
  simp only [blobBaseFee, chargeGas_of_le _ _ enough, dite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq zero))]
  rfl

private theorem blobBaseFee_of_denominator_pos {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (frame : Frame) (positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction) :
    blobBaseFee (m := m) ctx frame =
      runContextWord .blobBaseFee ctx.config.costs.opcodeBlobBaseFee (blobBaseFeeQuote ctx positive) ctx frame := by
  simp only [blobBaseFee, runContextWord]
  split
  · rfl
  · simp only [dite_eq_left positive, runPaidContextWord, blobBaseFeeCappedQuote_conversion]

private theorem blobBaseFee_conversion_fault {m : Type → Type} [Monad m] (ctx : FrameCtx)
    (frame : Frame) (world : VmWorld m) (enough : ctx.config.costs.opcodeBlobBaseFee ≤ frame.gasMeter.gasLeft)
    (positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction) (oversized : 2 ^ 256 ≤ blobBaseFeeQuote ctx positive) :
    ((blobBaseFee ctx frame).run world).run = pure (.error (.u256Overflow .blobBaseFee)) := by
  rw [blobBaseFee_of_denominator_pos ctx frame positive]
  exact runContextWord_conversion_fault _ _ _ ctx frame world enough oversized

private theorem blobBaseFee_full {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (world : VmWorld m) (enough : ctx.config.costs.opcodeBlobBaseFee ≤ frame.gasMeter.gasLeft)
    (positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction) (fits : blobBaseFeeQuote ctx positive < 2 ^ 256)
    (full : frame.stack.size = 1024) :
    ((blobBaseFee ctx frame).run world).run =
      pure (.ok (.halt { frame with gasMeter.gasLeft := frame.gasMeter.gasLeft - ctx.config.costs.opcodeBlobBaseFee }
        .stackOverflow, world)) := by
  rw [blobBaseFee_of_denominator_pos ctx frame positive]
  exact runContextWord_full _ _ _ ctx frame world enough fits full

private theorem blobBaseFee_success {m : Type → Type} [Monad m] (ctx : FrameCtx) (frame : Frame)
    (world : VmWorld m) (enough : ctx.config.costs.opcodeBlobBaseFee ≤ frame.gasMeter.gasLeft)
    (positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction) (fits : blobBaseFeeQuote ctx positive < 2 ^ 256)
    (space : frame.stack.size < 1024) :
    ∃ stack, stack.toList = U256.ofNat (blobBaseFeeQuote ctx positive) :: frame.stack.toList ∧
      ((blobBaseFee ctx frame).run world).run =
        pure (.ok (.continue { frame with
          stack := stack
          pc := frame.pc + 1
          gasMeter.gasLeft := frame.gasMeter.gasLeft - ctx.config.costs.opcodeBlobBaseFee }, world)) := by
  rw [blobBaseFee_of_denominator_pos ctx frame positive]
  exact runContextWord_success _ _ _ ctx frame world enough fits space

private theorem blobBaseFee_continue_phi (ctx : FrameCtx) (frame next : Frame) (world nextWorld : VmWorld Id)
    (result : ((blobBaseFee ctx frame).run world).run = .ok (.continue next, nextWorld)) :
    next.gasMeter.phi + ctx.config.costs.opcodeBlobBaseFee = frame.gasMeter.phi := by
  by_cases positive : 0 < ctx.config.costs.blobBaseFeeUpdateFraction
  · rw [blobBaseFee_of_denominator_pos ctx frame positive] at result
    exact runContextWord_continue_phi _ _ _ ctx frame next world nextWorld result
  · by_cases enough : ctx.config.costs.opcodeBlobBaseFee ≤ frame.gasMeter.gasLeft
    · rw [blobBaseFee_zero ctx frame world enough (Nat.eq_zero_of_not_pos positive)] at result
      contradiction
    · rw [blobBaseFee_denied ctx frame world (Nat.lt_of_not_ge enough)] at result
      have impossible := (Prod.mk.inj (Except.ok.inj result)).1
      cases impossible

private theorem blobBaseFee_continue_progress (ctx : FrameCtx) (frame next : Frame) (world nextWorld : VmWorld Id)
    (result : ((blobBaseFee ctx frame).run world).run = .ok (.continue next, nextWorld))
    (positive : 1 ≤ ctx.config.costs.opcodeBlobBaseFee) : next.gasMeter.phi + 1 ≤ frame.gasMeter.phi := by
  have accounting := blobBaseFee_continue_phi ctx frame next world nextWorld result
  omega

end STFSpec.Vm.Instructions
