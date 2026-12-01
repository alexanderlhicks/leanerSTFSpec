/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockConfig
import STFSpec.Block.CalldataTokens
import STFSpec.Block.IntrinsicGasCost
import STFSpec.Block.Transaction
import STFSpec.Vm.Core.CallGas

/-!
# Intrinsic transaction pricing

Library `EthBlock`. Calculate execution cost and calldata floor from supplied raw fields.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.3, 5 and 7 (Q111).
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Vm.Core

private def accessExecutionCost (gas : GasCosts) (entry : Access) : Nat :=
  gas.txAccessListAddress + entry.slots.size * gas.txAccessListStorageKey

private def accessFloorTokens (params : TxParams) (entry : Access) : Nat :=
  params.accessListAddressFloorTokens + entry.slots.size * params.accessListStorageKeyFloorTokens

private def addAccessCosts (gas : GasCosts) (params : TxParams) (totals : Nat × Nat)
    (entry : Access) : Nat × Nat :=
  (totals.1 + accessExecutionCost gas entry, totals.2 + accessFloorTokens params entry)

private theorem foldAccessList_eq (gas : GasCosts) (params : TxParams) (entries : List Access)
    (totals : Nat × Nat) :
    entries.foldl (addAccessCosts gas params) totals =
      (totals.1 + (entries.map (accessExecutionCost gas)).sum,
        totals.2 + (entries.map (accessFloorTokens params)).sum) := by
  induction entries generalizing totals with
  | nil => simp
  | cons entry rest ih =>
    rw [List.foldl_cons, ih]
    simp [addAccessCosts, Nat.add_assoc]

private theorem foldAccessCosts_eq (gas : GasCosts) (params : TxParams) (entries : Array Access) :
    entries.foldl (addAccessCosts gas params) (0, 0) =
      ((entries.toList.map (accessExecutionCost gas)).sum,
        (entries.toList.map (accessFloorTokens params)).sum) := by
  rw [← Array.foldl_toList, foldAccessList_eq]
  simp

private def priceFields {m : Type → Type} [Monad m] (cfg : BlockConfig m) (sender : Address)
    (to : Option Address) (value : U256) (data : Bytes) (accesses : Array Access)
    (authorizationCount : Nat) : IntrinsicGasCost :=
  let gas := cfg.gas
  let base := gas.txBase + (match to with
    | none => gas.createAccess
    | some destination =>
      if destination = sender then 0
      else gas.coldAccountAccess + (if value = U256.zero then 0 else gas.txValueCost))
  let init := if to.isNone then initCodeCost cfg.runnerEnv.vm data.size else 0
  let dataCost := countTokensInData data.toByteArray * gas.txDataTokenStandard
  let (accessCost, accessTokens) := accesses.foldl (addAccessCosts gas cfg.tx) (0, 0)
  let accessData := accessTokens * gas.txDataTokenFloor
  let authCost := gas.executionPerAuthBaseCost * authorizationCount
  { execution := base + init + dataCost + accessCost + accessData + authCost
    calldataFloor := base + data.size * gas.txDataTokenStandard * gas.txDataTokenFloor + accessData }

/-- Calculate both intrinsic gas costs from the raw transaction and selected prices.
EELS `src/ethereum/forks/amsterdam/transactions.py:687–796`. -/
def calculateIntrinsicCost {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) : Transaction → Address → IntrinsicGasCost :=
  fun tx sender =>
    match tx with
    | .legacy t => priceFields cfg sender t.to t.value t.data #[] 0
    | .accessList t => priceFields cfg sender t.to t.value t.data t.accessList 0
    | .feeMarket t => priceFields cfg sender t.to t.value t.data t.accessList 0
    | .blob t => priceFields cfg sender (some t.to) t.value t.data t.accessList 0
    | .setCode t =>
      priceFields cfg sender (some t.to) t.value t.data t.accessList t.authorizations.size

/-- The complete intrinsic execution cost and calldata floor as occurrence sums. -/
theorem calculateIntrinsicCost_eq {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (sender : Address) :
    calculateIntrinsicCost cfg tx sender =
      let fields : Option Address × U256 × Bytes × Array Access × Nat :=
        match tx with
        | .legacy t => (t.to, t.value, t.data, #[], 0)
        | .accessList t => (t.to, t.value, t.data, t.accessList, 0)
        | .feeMarket t => (t.to, t.value, t.data, t.accessList, 0)
        | .blob t => (some t.to, t.value, t.data, t.accessList, 0)
        | .setCode t => (some t.to, t.value, t.data, t.accessList, t.authorizations.size)
      let (to, value, data, accesses, authorizationCount) := fields
      let gas := cfg.gas
      let base := gas.txBase + (match to with
        | none => gas.createAccess
        | some destination =>
          if destination = sender then 0
          else gas.coldAccountAccess + (if value = U256.zero then 0 else gas.txValueCost))
      let init := if to.isNone then initCodeCost cfg.runnerEnv.vm data.size else 0
      let dataCost := countTokensInData data.toByteArray * gas.txDataTokenStandard
      let accessCost := (accesses.toList.map (fun entry =>
        gas.txAccessListAddress + entry.slots.size * gas.txAccessListStorageKey)).sum
      let accessTokens := (accesses.toList.map (fun entry =>
        cfg.tx.accessListAddressFloorTokens +
          entry.slots.size * cfg.tx.accessListStorageKeyFloorTokens)).sum
      let accessData := accessTokens * gas.txDataTokenFloor
      let authCost := gas.executionPerAuthBaseCost * authorizationCount
      { execution := base + init + dataCost + accessCost + accessData + authCost
        calldataFloor := base + data.size * gas.txDataTokenStandard * gas.txDataTokenFloor + accessData } := by
  cases tx <;> simp only [calculateIntrinsicCost, priceFields, foldAccessCosts_eq] <;> rfl

end STFSpec.Block
