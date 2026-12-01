/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Transaction

/-!
# Effective gas price

Library `EthBlock`. Compare the raw transaction's selected price or fee cap with the base fee.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.5/2.12/5/7 (Q106).
-/

namespace STFSpec.Block

/-- The two price failures before the caller attaches the transaction index.
EELS `src/ethereum/forks/amsterdam/transactions.py:821–837`. -/
inductive EffectiveGasPriceError where
  | gasPriceBelowBaseFee
  | insufficientMaxFeePerGas (maxFee baseFee : Nat)

private def plainPrice (gasPrice baseFee : Nat) : Except EffectiveGasPriceError Nat :=
  if gasPrice < baseFee then .error .gasPriceBelowBaseFee else .ok gasPrice

private def cappedPrice (priority maxFee baseFee : Nat) : Except EffectiveGasPriceError Nat :=
  if maxFee < baseFee then .error (.insufficientMaxFeePerGas maxFee baseFee)
  else .ok (baseFee + min priority (maxFee - baseFee))

/-- Compute the effective price on raw Nat fees and retain either local failure.
EELS `src/ethereum/forks/amsterdam/transactions.py:811–837`. -/
def calculateEffectiveGasPrice (tx : Transaction) (baseFee : Nat) :
    Except EffectiveGasPriceError Nat :=
  match tx with
  | .legacy t => plainPrice t.gasPrice baseFee
  | .accessList t => plainPrice t.gasPrice baseFee
  | .feeMarket t => cappedPrice t.maxPriorityFeePerGas t.maxFeePerGas baseFee
  | .blob t => cappedPrice t.maxPriorityFeePerGas t.maxFeePerGas baseFee
  | .setCode t => cappedPrice t.maxPriorityFeePerGas t.maxFeePerGas baseFee

/-- The whole price or local error for each of the five decoded variants (Q106). -/
theorem calculateEffectiveGasPrice_eq (tx : Transaction) (baseFee : Nat) :
    calculateEffectiveGasPrice tx baseFee =
      let plain : Nat → Except EffectiveGasPriceError Nat := fun gasPrice =>
        if gasPrice < baseFee then .error .gasPriceBelowBaseFee else .ok gasPrice
      let capped : Nat → Nat → Except EffectiveGasPriceError Nat := fun priority maxFee =>
        if maxFee < baseFee then .error (.insufficientMaxFeePerGas maxFee baseFee)
        else .ok (baseFee + min priority (maxFee - baseFee))
      match tx with
      | .legacy t => plain t.gasPrice
      | .accessList t => plain t.gasPrice
      | .feeMarket t => capped t.maxPriorityFeePerGas t.maxFeePerGas
      | .blob t => capped t.maxPriorityFeePerGas t.maxFeePerGas
      | .setCode t => capped t.maxPriorityFeePerGas t.maxFeePerGas := rfl

end STFSpec.Block
