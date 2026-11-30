/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.U256
import STFSpec.Vm.Core.Config

/-!
# SSTORE charges

Library `EthVmInstructions`. Calculate the four Q102 charges and refund
values from the supplied configuration and slot words.
Spec guidance: `STFSpec/informal/modules/EthVmInstructions.md` §§2.4/5/7.
-/

namespace STFSpec.Vm.Instructions

open Base Core

/-- Complete numeric charge and refund result of the Q102 SSTORE calculation. -/
structure SstoreCharges where
  execution : Nat
  state : Nat
  refundDelta : Int
  stateCredit : Option Nat

/-- Calculate the execution and state charges, signed clear or restoration
refund, and the optional state credit for the supplied slot values and warmth.
EELS `src/ethereum/forks/amsterdam/vm/instructions/storage.py:88–151` and
`src/ethereum/forks/amsterdam/vm/gas.py:40–60` at the pin. -/
def sstoreCharges (cfg : VmConfig) (original current new : U256)
    (cold : Bool) : SstoreCharges :=
  let access := cfg.costs.zero + (if cold then cfg.costs.coldStorageAccess else cfg.costs.warmAccess)
  if current = new then
    ⟨access, 0, 0, none⟩
  else
    let write := cfg.costs.storageWrite
    let clear := cfg.costs.refundStorageClear
    let storageSet := cfg.stateCosts.bytesPerStorageSet * cfg.stateCosts.costPerStateByte
    let grant := if original ≠ U256.zero ∧ current ≠ U256.zero ∧ new = U256.zero then clear else 0
    let reverse := if original ≠ U256.zero ∧ current = U256.zero then clear else 0
    let restore := if original = new then Int.ofNat write else 0
    ⟨if original = current then access + write else access,
      if original = current ∧ original = U256.zero then storageSet else 0,
      grant - reverse + restore,
      if original = new ∧ original = U256.zero then some storageSet else none⟩

/-- Exact four-field Q102 equation for every raw configuration and slot triple. -/
theorem sstoreCharges_eq (cfg : VmConfig) (original current new : U256)
    (cold : Bool) :
    sstoreCharges cfg original current new cold =
      let access := cfg.costs.zero +
        (if cold then cfg.costs.coldStorageAccess else cfg.costs.warmAccess)
      let write := cfg.costs.storageWrite
      let clear := cfg.costs.refundStorageClear
      let storageSet := cfg.stateCosts.bytesPerStorageSet * cfg.stateCosts.costPerStateByte
      let changed := current ≠ new
      let clean := original = current ∧ changed
      let restored := changed ∧ original = new
      { execution := if clean then access + write else access
        state := if clean ∧ original = U256.zero then storageSet else 0
        refundDelta :=
          (if changed ∧ original ≠ U256.zero ∧ current ≠ U256.zero ∧ new = U256.zero
            then clear else 0) -
          (if changed ∧ original ≠ U256.zero ∧ current = U256.zero then clear else 0) +
          (if restored then Int.ofNat write else 0)
        stateCredit := if restored ∧ original = U256.zero then some storageSet else none } := by
  by_cases same : current = new <;> simp [sstoreCharges, same]

end STFSpec.Vm.Instructions
