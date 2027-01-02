/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Hash.KeccakQuery
import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Runner

/-!
# Checked memory-word fetch controls

Library `EthConformance`. Exercise the certified memory-word fetch through
`processTopLevelChecked` with `phiBudget`, the Amsterdam configuration and a supplied ordinary
contract.
Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§4/7.
-/

set_option warningAsError true
set_option autoImplicit false

namespace STFSpec.Conformance.Vm.Runner.CheckedMemoryWordControls

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

private def caller : Address := Address.ofNat 70
private def target : Address := Address.ofNat 71

private def provider (code : Bytes) : PreState Id :=
  let codeHash := KeccakQuery.keccak (m := Id) code.toByteArray
  ⟨fun address ↦ .ok (if address = target then some ⟨0, U256.zero, codeHash⟩
    else if address = caller then some ⟨0, U256.zero, HashConsts.literals.emptyCodeHash⟩
    else none),
    fun _ _ ↦ .ok U256.zero,
    fun hash ↦ .ok (if hash = codeHash then code.toByteArray else ByteArray.empty),
    fun _ ↦ .ok HashConsts.literals.emptyTrieRoot⟩

private def noPrecompiles : PrecompileTable Id where
  lookup _ := none
  addresses := ∅
  lookup_iff _ := by simp
  meter_law _ _ _ _ lookedUp := by cases lookedUp

private def env : RunnerEnv Id :=
  ⟨noPrecompiles, STFSpec.Fork.Amsterdam.vmConfig,
    STFSpec.Fork.Amsterdam.systemAddrs.systemAddress⟩

private def block : BlockEnvironment :=
  ⟨U64.ofNat 1, 1000000, #[], Address.ofNat 111, 1, 1, U256.zero, FixedBytes.ofNat 0,
    U64.zero, HashConsts.literals.emptyTrieRoot, U64.zero⟩

private def tx (gas : Nat) : TransactionEnvironment :=
  ⟨caller, target, false, Bytes.empty, U256.zero, gas, 1, gas, 0, 0, ∅, ∅, #[], #[], none, none⟩

private def run (program : List UInt8) (gas : Nat) :=
  let state := TxState.new (BlockState.new (provider (Bytes.ofList program)) HashConsts.literals)
  ((processTopLevelChecked env phiBudget block (tx gas) ∅).run ⟨state⟩).run

private def quietOutput (out : TransactionOutput) (paid : AddrSet) : Bool :=
  out.refundCounter == 0 && out.stateGasLeft == 0 && out.stateGasUsed == 0 &&
    out.logs.toList.isEmpty && out.accountsToDelete.isEmpty && paid.isEmpty

-- Store a word across a 32-byte boundary, replace its last byte, and load it back.
-- Store the loaded word in a fresh window and return that window.
private def overlapProgram : List UInt8 :=
  [0x7f] ++ (List.range 32).map UInt8.ofNat ++
    [0x60, 1, 0x52, 0x60, 0xee, 0x60, 32, 0x53, 0x60, 1, 0x51,
     0x60, 64, 0x52, 0x60, 32, 0x60, 64, 0xf3]

private def acceptsOverlap : Bool :=
  match run overlapProgram 100 with
  | .ok (.ok (out, paid), _) =>
    out.error.isNone && out.gasLeft == 55 && quietOutput out paid &&
      out.returnData.toList == (List.range 31).map UInt8.ofNat ++ [0xee]
  | _ => false

private def halts (program : List UInt8) (gas : Nat) (expected : ExceptionalHalt → Bool) : Bool :=
  match run program gas with
  | .ok (.ok (out, paid), _) =>
    match out.error with
    | some (.halt actual) =>
      expected actual && out.gasLeft == 0 && out.returnData.toList.isEmpty && quietOutput out paid
    | _ => false
  | _ => false

private def outOfGas : ExceptionalHalt → Bool
  | .outOfGas => true
  | _ => false

private def stackUnderflow : ExceptionalHalt → Bool
  | .stackUnderflow => true
  | _ => false

#guard acceptsOverlap
#guard halts overlapProgram 14 outOfGas
#guard halts [0x51] 100 stackUnderflow
#guard halts [0x52] 100 stackUnderflow
#guard halts [0x5f, 0x52] 100 stackUnderflow
#guard halts [0x53] 100 stackUnderflow
#guard halts [0x5f, 0x53] 100 stackUnderflow

end STFSpec.Conformance.Vm.Runner.CheckedMemoryWordControls
