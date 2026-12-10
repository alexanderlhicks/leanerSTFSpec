/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Instructions.Arithmetic
import STFSpec.Vm.Instructions.Balance
import STFSpec.Vm.Instructions.Bitwise
import STFSpec.Vm.Instructions.BlobHash
import STFSpec.Vm.Instructions.BlockHash
import STFSpec.Vm.Instructions.Call
import STFSpec.Vm.Instructions.CallDataLoad
import STFSpec.Vm.Instructions.Comparison
import STFSpec.Vm.Instructions.ContextWords
import STFSpec.Vm.Instructions.ControlFlow
import STFSpec.Vm.Instructions.Create
import STFSpec.Vm.Instructions.Dup
import STFSpec.Vm.Instructions.DynamicSwap
import STFSpec.Vm.Instructions.ExtCodeCopy
import STFSpec.Vm.Instructions.FeeWords
import STFSpec.Vm.Instructions.Handler
import STFSpec.Vm.Instructions.Keccak
import STFSpec.Vm.Instructions.LocalCopy
import STFSpec.Vm.Instructions.LogOpcode
import STFSpec.Vm.Instructions.MemoryWords
import STFSpec.Vm.Instructions.Ops
import STFSpec.Vm.Instructions.PcGasWords
import STFSpec.Vm.Instructions.Pop
import STFSpec.Vm.Instructions.Push
import STFSpec.Vm.Instructions.ReturnRevert
import STFSpec.Vm.Instructions.SelfBalance
import STFSpec.Vm.Instructions.Selfdestruct
import STFSpec.Vm.Instructions.SizeWords
import STFSpec.Vm.Instructions.Sload
import STFSpec.Vm.Instructions.Sstore
import STFSpec.Vm.Instructions.Stop
import STFSpec.Vm.Instructions.Swap
import STFSpec.Vm.Instructions.Tload
import STFSpec.Vm.Instructions.Tstore

/-!
# Amsterdam opcode dispatch

Library `EthVmInstructions`. The opcode match selects the existing handler.
A step fetches once and returns the selected action without settlement or recursion.
Spec guidance: `STFSpec/informal/modules/EthVmInstructions.md` §§2.3/3/7.
-/

namespace STFSpec.Vm.Instructions

open STFSpec.Base STFSpec.Hash STFSpec.Vm.Core

/-- Select the existing handler for an Amsterdam opcode.
EELS `src/ethereum/forks/amsterdam/vm/instructions/__init__.py:223–377`. -/
def opImplementation {m : Type → Type} [Monad m] [KeccakQuery m] : Ops → Handler m
  | .add => add
  | .mul => mul
  | .sub => sub
  | .div => div
  | .sdiv => sdiv
  | .mod => mod
  | .smod => smod
  | .addmod => addmod
  | .mulmod => mulmod
  | .exp => exp
  | .signextend => signextend
  | .lt => lessThan
  | .gt => greaterThan
  | .slt => signedLessThan
  | .sgt => signedGreaterThan
  | .eq => equal
  | .iszero => isZero
  | .and => bitwiseAnd
  | .or => bitwiseOr
  | .xor => bitwiseXor
  | .not => bitwiseNot
  | .byte => getByte
  | .shl => bitwiseShl
  | .shr => bitwiseShr
  | .sar => bitwiseSar
  | .clz => countLeadingZeros
  | .keccak => keccak
  | .address => address
  | .balance => balance
  | .origin => origin
  | .caller => caller
  | .callvalue => callvalue
  | .calldataload => calldataload
  | .calldatasize => calldatasize
  | .calldatacopy => calldatacopy
  | .codesize => codesize
  | .codecopy => codecopy
  | .gasprice => gasprice
  | .extcodesize => extcodesize
  | .extcodecopy => extcodecopy
  | .returndatasize => returndatasize
  | .returndatacopy => returndatacopy
  | .extcodehash => extcodehash
  | .blockhash => blockHash
  | .coinbase => coinbase
  | .timestamp => timestamp
  | .number => number
  | .prevrandao => prevRandao
  | .gaslimit => gasLimit
  | .chainid => chainId
  | .selfbalance => selfBalance
  | .basefee => baseFee
  | .blobhash => blobHash
  | .blobbasefee => blobBaseFee
  | .slotnum => slotNumber
  | .stop => stop
  | .jump => jump
  | .jumpi => jumpi
  | .pc => pc
  | .gas => gasLeft
  | .jumpdest => jumpdest
  | .sload => sload
  | .sstore => sstore
  | .tload => tload
  | .tstore => tstore
  | .pop => pop
  | .push0 => pushN 0
  | .push1 => pushN 1
  | .push2 => pushN 2
  | .push3 => pushN 3
  | .push4 => pushN 4
  | .push5 => pushN 5
  | .push6 => pushN 6
  | .push7 => pushN 7
  | .push8 => pushN 8
  | .push9 => pushN 9
  | .push10 => pushN 10
  | .push11 => pushN 11
  | .push12 => pushN 12
  | .push13 => pushN 13
  | .push14 => pushN 14
  | .push15 => pushN 15
  | .push16 => pushN 16
  | .push17 => pushN 17
  | .push18 => pushN 18
  | .push19 => pushN 19
  | .push20 => pushN 20
  | .push21 => pushN 21
  | .push22 => pushN 22
  | .push23 => pushN 23
  | .push24 => pushN 24
  | .push25 => pushN 25
  | .push26 => pushN 26
  | .push27 => pushN 27
  | .push28 => pushN 28
  | .push29 => pushN 29
  | .push30 => pushN 30
  | .push31 => pushN 31
  | .push32 => pushN 32
  | .dup1 => dupN 0
  | .dup2 => dupN 1
  | .dup3 => dupN 2
  | .dup4 => dupN 3
  | .dup5 => dupN 4
  | .dup6 => dupN 5
  | .dup7 => dupN 6
  | .dup8 => dupN 7
  | .dup9 => dupN 8
  | .dup10 => dupN 9
  | .dup11 => dupN 10
  | .dup12 => dupN 11
  | .dup13 => dupN 12
  | .dup14 => dupN 13
  | .dup15 => dupN 14
  | .dup16 => dupN 15
  | .swap1 => swapN 0
  | .swap2 => swapN 1
  | .swap3 => swapN 2
  | .swap4 => swapN 3
  | .swap5 => swapN 4
  | .swap6 => swapN 5
  | .swap7 => swapN 6
  | .swap8 => swapN 7
  | .swap9 => swapN 8
  | .swap10 => swapN 9
  | .swap11 => swapN 10
  | .swap12 => swapN 11
  | .swap13 => swapN 12
  | .swap14 => swapN 13
  | .swap15 => swapN 14
  | .swap16 => swapN 15
  | .dupn => dupn
  | .swapn => swapn
  | .exchange => exchange
  | .mload => mload
  | .mstore => mstore
  | .mstore8 => mstore8
  | .msize => msize
  | .mcopy => mcopy
  | .log0 => logN 0
  | .log1 => logN 1
  | .log2 => logN 2
  | .log3 => logN 3
  | .log4 => logN 4
  | .create => create
  | .call => call
  | .callcode => callcode
  | .return_ => return_
  | .delegatecall => delegatecall
  | .create2 => create2
  | .staticcall => staticcall
  | .revert => revert
  | .selfdestruct => selfdestruct

/-- Fetch one opcode and return its complete action, or stop at the code boundary.
EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:438–445`. -/
def step {m : Type → Type} [Monad m] [KeccakQuery m] : Handler m := fun ctx frame ↦
  if available : frame.pc < ctx.code.size then
    let byte := ctx.code[frame.pc]'available
    match Ops.ofByte? byte with
    | none => pure (.halt frame (.invalidOpcode byte))
    | some op => opImplementation op ctx frame
  else pure (.stop frame Bytes.empty)

private theorem step_eof {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (frame : Frame) (outside : ctx.code.size ≤ frame.pc) :
    step (m := m) ctx frame = pure (.stop frame Bytes.empty) := by
  simp only [step, dite_eq_right (Nat.not_lt_of_ge outside)]

private theorem step_invalid {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (frame : Frame) (available : frame.pc < ctx.code.size)
    (unknown : Ops.ofByte? (ctx.code[frame.pc]'available) = none) :
    step (m := m) ctx frame = pure (.halt frame (.invalidOpcode (ctx.code[frame.pc]'available))) := by
  simp only [step, dite_eq_left available, unknown]

private theorem step_selected {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (frame : Frame) (available : frame.pc < ctx.code.size) (op : Ops)
    (known : Ops.ofByte? (ctx.code[frame.pc]'available) = some op) :
    step (m := m) ctx frame = opImplementation op ctx frame := by
  simp only [step, dite_eq_left available, known]

end STFSpec.Vm.Instructions
