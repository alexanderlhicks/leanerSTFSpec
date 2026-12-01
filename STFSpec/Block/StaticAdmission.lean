/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockError
import STFSpec.Block.IntrinsicPricing

/-!
# Static transaction admission

Library `EthBlock`. Check the raw decoded transaction against the selected limits.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.4, 5 and 7 (Q113).
-/

namespace STFSpec.Block

open STFSpec.Base

private def transactionGas : Transaction → Nat
  | .legacy tx => tx.gas
  | .accessList tx => tx.gas
  | .feeMarket tx => tx.gas
  | .blob tx => tx.gas
  | .setCode tx => tx.gas

private def checkCommon {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (nonce : Nat) (to : Option Address) (size gas : Nat) : Except TxError Unit := do
  if 2 ^ 64 - 1 ≤ nonce then throw .nonceOverflow
  if to.isNone && decide (cfg.limits.maxInitCodeSize < size) then throw .initCodeTooLarge
  if cfg.gas.txMaxTotalGasLimit < gas then throw .transactionGasLimitExceeded

private def checkFeeCaps (priority fee : Nat) : Except TxError Unit := do
  if fee < priority then throw .priorityFeeGreaterThanMaxFee

private def firstOfBytes (bytes : Bytes) (positive : 0 < bytes.size) : UInt8 :=
  bytes[0]'positive

private theorem positiveVersionedHash (hash : VersionedHash) : 0 < hash.toBytes.size := by
  rw [Hash32.size_toBytes]
  decide

private def hasKzgVersion (hash : VersionedHash) : Bool :=
  firstOfBytes hash.toBytes (positiveVersionedHash hash) == 0x01

private def checkBlobHashes (maximum : Nat) (hashes : Array VersionedHash) : Except TxError Unit := do
  if hashes.size = 0 then throw .noBlobData
  if maximum < hashes.size then throw .blobCountExceeded
  if !hashes.all hasKzgVersion then throw .invalidBlobVersionedHash

private def checkPrefix {m : Type → Type} [Monad m] (cfg : BlockConfig m) :
    Transaction → Except TxError Unit
  | .legacy t => checkCommon cfg t.nonce.toNat t.to t.data.size t.gas
  | .accessList t => checkCommon cfg t.nonce.toNat t.to t.data.size t.gas
  | .feeMarket t => do
    checkCommon cfg t.nonce.toNat t.to t.data.size t.gas
    checkFeeCaps t.maxPriorityFeePerGas t.maxFeePerGas
  | .blob t => do
    checkCommon cfg t.nonce.toNat (some t.to) t.data.size t.gas
    checkFeeCaps t.maxPriorityFeePerGas t.maxFeePerGas
    checkBlobHashes cfg.tx.blobCountLimit t.blobVersionedHashes
  | .setCode t => do
    checkCommon cfg t.nonce.toNat (some t.to) t.data.size t.gas
    checkFeeCaps t.maxPriorityFeePerGas t.maxFeePerGas
    if t.authorizations.size = 0 then throw .emptyAuthorizationList

private def checkCost (cost : IntrinsicGasCost) (gas cap : Nat) : Except TxError IntrinsicGasCost :=
  if gas < cost.execution then .error (.insufficientTransactionGas 0)
  else if gas < cost.calldataFloor then .error (.insufficientTransactionGas 1)
  else if cap < cost.execution then .error (.insufficientTransactionGas 2)
  else if cap < cost.calldataFloor then .error (.insufficientTransactionGas 3)
  else .ok cost

private theorem checkCost_ok_bounds (computed cost : IntrinsicGasCost) (gas cap : Nat)
    (accepted : checkCost computed gas cap = .ok cost) :
    computed = cost ∧ cost.execution ≤ gas ∧ cost.calldataFloor ≤ gas ∧
      cost.execution ≤ cap ∧ cost.calldataFloor ≤ cap := by
  by_cases execution : gas < computed.execution
  · simp [checkCost, execution] at accepted
  by_cases floor : gas < computed.calldataFloor
  · simp [checkCost, execution, floor] at accepted
  by_cases executionCap : cap < computed.execution
  · simp [checkCost, execution, floor, executionCap] at accepted
  by_cases floorCap : cap < computed.calldataFloor
  · simp [checkCost, execution, floor, executionCap, floorCap] at accepted
  simp [checkCost, execution, floor, executionCap, floorCap] at accepted
  subst cost
  exact ⟨rfl, Nat.le_of_not_gt execution, Nat.le_of_not_gt floor, Nat.le_of_not_gt executionCap,
    Nat.le_of_not_gt floorCap⟩

/-- Check preliminary guards, then return the admitted intrinsic cost.
EELS `src/ethereum/forks/amsterdam/transactions.py:587–684`. -/
def validateTransaction {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) : Transaction → Address → Except TxError IntrinsicGasCost :=
  fun tx sender => do
    checkPrefix cfg tx
    let cost := calculateIntrinsicCost cfg tx sender
    checkCost cost (transactionGas tx) cfg.gas.txMaxGasLimit

/-- The complete result in source order on the supplied transaction carriers. -/
theorem validateTransaction_eq {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (sender : Address) :
    validateTransaction cfg tx sender = (
      let common : Nat → Option Address → Nat → Nat → Except TxError Unit :=
        fun nonce to size gas => do
          if 2^64 - 1 ≤ nonce then throw .nonceOverflow
          if to.isNone && decide (cfg.limits.maxInitCodeSize < size) then throw .initCodeTooLarge
          if cfg.gas.txMaxTotalGasLimit < gas then throw .transactionGasLimitExceeded
      let compareFees : Nat → Nat → Except TxError Unit := fun priority fee => do
        if fee < priority then throw .priorityFeeGreaterThanMaxFee
      let checkBlobs : Array VersionedHash → Except TxError Unit := fun hashes => do
        if hashes.size = 0 then throw .noBlobData
        if cfg.tx.blobCountLimit < hashes.size then throw .blobCountExceeded
        if !hashes.toList.all (fun hash => hash.toBytes.toList.head? == some 0x01) then
          throw .invalidBlobVersionedHash
      let checked : Except TxError Unit := match tx with
        | .legacy t => common t.nonce.toNat t.to t.data.size t.gas
        | .accessList t => common t.nonce.toNat t.to t.data.size t.gas
        | .feeMarket t => do
          common t.nonce.toNat t.to t.data.size t.gas
          compareFees t.maxPriorityFeePerGas t.maxFeePerGas
        | .blob t => do
          common t.nonce.toNat (some t.to) t.data.size t.gas
          compareFees t.maxPriorityFeePerGas t.maxFeePerGas
          checkBlobs t.blobVersionedHashes
        | .setCode t => do
          common t.nonce.toNat (some t.to) t.data.size t.gas
          compareFees t.maxPriorityFeePerGas t.maxFeePerGas
          if t.authorizations.size = 0 then throw .emptyAuthorizationList
      let gas := match tx with
        | .legacy t => t.gas
        | .accessList t => t.gas
        | .feeMarket t => t.gas
        | .blob t => t.gas
        | .setCode t => t.gas
      do
        checked
        let cost := calculateIntrinsicCost cfg tx sender
        if gas < cost.execution then .error (.insufficientTransactionGas 0)
        else if gas < cost.calldataFloor then .error (.insufficientTransactionGas 1)
        else if cfg.gas.txMaxGasLimit < cost.execution then .error (.insufficientTransactionGas 2)
        else if cfg.gas.txMaxGasLimit < cost.calldataFloor then .error (.insufficientTransactionGas 3)
        else .ok cost) := by
  have version_eq (hash : VersionedHash) :
      hasKzgVersion hash = (hash.toBytes.toList.head? == some (0x01 : UInt8)) := by
    have byteBound := positiveVersionedHash hash
    have listBound : 0 < hash.toBytes.toList.length := by simpa only [Bytes.length_toList]
    simp only [hasKzgVersion, firstOfBytes, List.head?_eq_getElem?,
      List.getElem?_eq_getElem listBound, Bytes.getElem_toList _ _ byteBound, Option.some_beq_some]
  have all_eq (hashes : Array VersionedHash) :
      hashes.all hasKzgVersion =
        hashes.toList.all (fun hash => hash.toBytes.toList.head? == some (0x01 : UInt8)) := by
    rw [← Array.all_toList]
    exact congrArg hashes.toList.all (funext version_eq)
  cases tx <;>
    simp only [validateTransaction, checkPrefix, checkCommon, checkFeeCaps, checkBlobHashes,
      checkCost, transactionGas, all_eq] <;> rfl

/-- Successful admission preserves the computed cost and establishes its four local bounds. -/
theorem validateTransaction_ok_bounds {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (sender : Address) (cost : IntrinsicGasCost) :
    let gas := match tx with
      | .legacy t => t.gas
      | .accessList t => t.gas
      | .feeMarket t => t.gas
      | .blob t => t.gas
      | .setCode t => t.gas
    validateTransaction cfg tx sender = .ok cost →
      calculateIntrinsicCost cfg tx sender = cost ∧
        cost.execution ≤ gas ∧ cost.calldataFloor ≤ gas ∧
        cost.execution ≤ cfg.gas.txMaxGasLimit ∧ cost.calldataFloor ≤ cfg.gas.txMaxGasLimit := by
  dsimp only
  intro accepted
  unfold validateTransaction at accepted
  cases checked : checkPrefix cfg tx with
  | error failure =>
    rw [checked] at accepted
    change (Except.error failure : Except TxError IntrinsicGasCost) = .ok cost at accepted
    cases accepted
  | ok success =>
    cases success
    rw [checked] at accepted
    change checkCost (calculateIntrinsicCost cfg tx sender) (transactionGas tx)
      cfg.gas.txMaxGasLimit = .ok cost at accepted
    exact checkCost_ok_bounds _ _ _ _ accepted

end STFSpec.Block
