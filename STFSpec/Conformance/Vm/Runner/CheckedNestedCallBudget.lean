/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Hash.KeccakQuery
import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Runner

/-!
# Checked nested CALL budget controls

Library `EthConformance`. Run the same parent and child contracts through
`processTopLevelChecked` with sufficient budgets and with a policy that exhausts
only the child. Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§4/7.
-/

set_option warningAsError true
set_option autoImplicit false

namespace STFSpec.Conformance.Vm.Runner.CheckedNestedCallBudget

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

private def caller : Address := Address.ofNat 70
private def target : Address := Address.ofNat 71
private def child : Address := Address.ofNat 72

-- Call with 40 gas, no input or value, and a 32-byte output window at zero.
-- Discard the success flag and return the copied word.
private def parentCode : Bytes :=
  Bytes.ofList [0x60, 32, 0x5f, 0x5f, 0x5f, 0x5f, 0x60, 72, 0x60, 40, 0xf1,
    0x50, 0x60, 32, 0x5f, 0xf3]

-- Store 42 at offset zero and return that word.
private def childCode : Bytes :=
  Bytes.ofList [0x60, 42, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]

private def provider : PreState Id :=
  let parentHash := KeccakQuery.keccak (m := Id) parentCode.toByteArray
  let childHash := KeccakQuery.keccak (m := Id) childCode.toByteArray
  ⟨fun address ↦ .ok (if address = target then some ⟨0, U256.zero, parentHash⟩
    else if address = child then some ⟨0, U256.zero, childHash⟩
    else if address = caller then some ⟨0, U256.zero, HashConsts.literals.emptyCodeHash⟩
    else none),
    fun _ _ ↦ .ok U256.zero,
    fun hash ↦ .ok (if hash = parentHash then parentCode.toByteArray
      else if hash = childHash then childCode.toByteArray else ByteArray.empty),
    fun _ ↦ .ok HashConsts.literals.emptyTrieRoot⟩

private def noPrecompiles : PrecompileTable Id where
  lookup _ := none
  addresses := ∅
  lookup_iff _ := by simp
  meter_law _ _ _ _ lookedUp := by cases lookedUp

private def env : RunnerEnv Id :=
  ⟨noPrecompiles, STFSpec.Fork.Amsterdam.vmConfig,
    STFSpec.Fork.Amsterdam.systemAddrs.systemAddress⟩

private def block : BlockEnvironment where
  chainId := U64.ofNat 1
  blockGasLimit := 1000000
  blockHashes := #[]
  coinbase := Address.ofNat 111
  number := 1
  baseFeePerGas := 1
  time := U256.zero
  prevRandao := FixedBytes.ofNat 0
  excessBlobGas := U64.zero
  parentBeaconBlockRoot := Hash32.ofBytes32 (FixedBytes.ofNat 0)
  slotNumber := U64.zero

private def tx (gas : Nat) : TransactionEnvironment :=
  ⟨caller, target, false, Bytes.empty, U256.zero, gas, 1, gas, 0, 0, ∅, ∅, #[], #[], none, none⟩

private def run (budget : BudgetPolicy) :=
  let state := TxState.new (BlockState.new provider HashConsts.literals)
  runVmChecked (processTopLevelChecked env budget block (tx 30000) ∅) ⟨state⟩

private def accepts (budget : BudgetPolicy) : Bool :=
  match run budget with
  | .ok (.ok ((out, paid), _)) =>
    out.error.isNone && out.gasLeft == 26957 && out.refundCounter == 0 &&
      out.stateGasLeft == 0 && out.stateGasUsed == 0 && out.logs.toList.isEmpty &&
      out.accountsToDelete.isEmpty && paid.isEmpty &&
      out.returnData.toList == List.replicate 31 0 ++ [42]
  | _ => false

private def exhaustsAt (budget : BudgetPolicy) (depth : Nat) : Bool :=
  match run budget with
  | .error (.fuelExhausted actual) => actual == depth
  | _ => false

-- The child opens below this gas threshold and the parent opens above it.
private def onlyParent : BudgetPolicy :=
  fun meter ↦ if meter.gasLeft < 1000 then 0 else phiBudget meter

#guard accepts phiBudget
#guard accepts (constBudget 512)
#guard exhaustsAt onlyParent 1
#guard exhaustsAt (constBudget 0) 0

end STFSpec.Conformance.Vm.Runner.CheckedNestedCallBudget
