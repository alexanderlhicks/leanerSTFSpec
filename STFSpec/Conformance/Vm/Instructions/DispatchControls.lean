/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Vm.Instructions

/-!
# Amsterdam opcode dispatch controls

Library `EthConformance`. Literal routes from pinned EELS bind each byte to
its complete handler action. The fetch guards cover all unassigned bytes
and the code boundary. See EthVmInstructions §4.
-/

namespace STFSpec.Conformance.Vm.Instructions.DispatchControls

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

private structure Route (m : Type → Type) [Monad m] [KeccakQuery m] where
  byte : UInt8
  op : Ops
  handler : Handler m
  decode : Ops.ofByte? byte = some op
  select : opImplementation op = handler

private def routes {m : Type → Type} [Monad m] [KeccakQuery m] : List (Route m) :=
  [⟨0x00, .stop, STFSpec.Vm.Instructions.stop, rfl, rfl⟩,
   ⟨0x01, .add, STFSpec.Vm.Instructions.add, rfl, rfl⟩,
   ⟨0x02, .mul, STFSpec.Vm.Instructions.mul, rfl, rfl⟩,
   ⟨0x03, .sub, STFSpec.Vm.Instructions.sub, rfl, rfl⟩,
   ⟨0x04, .div, STFSpec.Vm.Instructions.div, rfl, rfl⟩,
   ⟨0x05, .sdiv, STFSpec.Vm.Instructions.sdiv, rfl, rfl⟩,
   ⟨0x06, .mod, STFSpec.Vm.Instructions.mod, rfl, rfl⟩,
   ⟨0x07, .smod, STFSpec.Vm.Instructions.smod, rfl, rfl⟩,
   ⟨0x08, .addmod, STFSpec.Vm.Instructions.addmod, rfl, rfl⟩,
   ⟨0x09, .mulmod, STFSpec.Vm.Instructions.mulmod, rfl, rfl⟩,
   ⟨0x0a, .exp, STFSpec.Vm.Instructions.exp, rfl, rfl⟩,
   ⟨0x0b, .signextend, STFSpec.Vm.Instructions.signextend, rfl, rfl⟩,
   ⟨0x10, .lt, STFSpec.Vm.Instructions.lessThan, rfl, rfl⟩,
   ⟨0x11, .gt, STFSpec.Vm.Instructions.greaterThan, rfl, rfl⟩,
   ⟨0x12, .slt, STFSpec.Vm.Instructions.signedLessThan, rfl, rfl⟩,
   ⟨0x13, .sgt, STFSpec.Vm.Instructions.signedGreaterThan, rfl, rfl⟩,
   ⟨0x14, .eq, STFSpec.Vm.Instructions.equal, rfl, rfl⟩,
   ⟨0x15, .iszero, STFSpec.Vm.Instructions.isZero, rfl, rfl⟩,
   ⟨0x16, .and, STFSpec.Vm.Instructions.bitwiseAnd, rfl, rfl⟩,
   ⟨0x17, .or, STFSpec.Vm.Instructions.bitwiseOr, rfl, rfl⟩,
   ⟨0x18, .xor, STFSpec.Vm.Instructions.bitwiseXor, rfl, rfl⟩,
   ⟨0x19, .not, STFSpec.Vm.Instructions.bitwiseNot, rfl, rfl⟩,
   ⟨0x1a, .byte, STFSpec.Vm.Instructions.getByte, rfl, rfl⟩,
   ⟨0x1b, .shl, STFSpec.Vm.Instructions.bitwiseShl, rfl, rfl⟩,
   ⟨0x1c, .shr, STFSpec.Vm.Instructions.bitwiseShr, rfl, rfl⟩,
   ⟨0x1d, .sar, STFSpec.Vm.Instructions.bitwiseSar, rfl, rfl⟩,
   ⟨0x1e, .clz, STFSpec.Vm.Instructions.countLeadingZeros, rfl, rfl⟩,
   ⟨0x20, .keccak, STFSpec.Vm.Instructions.keccak, rfl, rfl⟩,
   ⟨0x30, .address, STFSpec.Vm.Instructions.address, rfl, rfl⟩,
   ⟨0x31, .balance, STFSpec.Vm.Instructions.balance, rfl, rfl⟩,
   ⟨0x32, .origin, STFSpec.Vm.Instructions.origin, rfl, rfl⟩,
   ⟨0x33, .caller, STFSpec.Vm.Instructions.caller, rfl, rfl⟩,
   ⟨0x34, .callvalue, STFSpec.Vm.Instructions.callvalue, rfl, rfl⟩,
   ⟨0x35, .calldataload, STFSpec.Vm.Instructions.calldataload, rfl, rfl⟩,
   ⟨0x36, .calldatasize, STFSpec.Vm.Instructions.calldatasize, rfl, rfl⟩,
   ⟨0x37, .calldatacopy, STFSpec.Vm.Instructions.calldatacopy, rfl, rfl⟩,
   ⟨0x38, .codesize, STFSpec.Vm.Instructions.codesize, rfl, rfl⟩,
   ⟨0x39, .codecopy, STFSpec.Vm.Instructions.codecopy, rfl, rfl⟩,
   ⟨0x3a, .gasprice, STFSpec.Vm.Instructions.gasprice, rfl, rfl⟩,
   ⟨0x3b, .extcodesize, STFSpec.Vm.Instructions.extcodesize, rfl, rfl⟩,
   ⟨0x3c, .extcodecopy, STFSpec.Vm.Instructions.extcodecopy, rfl, rfl⟩,
   ⟨0x3d, .returndatasize, STFSpec.Vm.Instructions.returndatasize, rfl, rfl⟩,
   ⟨0x3e, .returndatacopy, STFSpec.Vm.Instructions.returndatacopy, rfl, rfl⟩,
   ⟨0x3f, .extcodehash, STFSpec.Vm.Instructions.extcodehash, rfl, rfl⟩,
   ⟨0x40, .blockhash, STFSpec.Vm.Instructions.blockHash, rfl, rfl⟩,
   ⟨0x41, .coinbase, STFSpec.Vm.Instructions.coinbase, rfl, rfl⟩,
   ⟨0x42, .timestamp, STFSpec.Vm.Instructions.timestamp, rfl, rfl⟩,
   ⟨0x43, .number, STFSpec.Vm.Instructions.number, rfl, rfl⟩,
   ⟨0x44, .prevrandao, STFSpec.Vm.Instructions.prevRandao, rfl, rfl⟩,
   ⟨0x45, .gaslimit, STFSpec.Vm.Instructions.gasLimit, rfl, rfl⟩,
   ⟨0x46, .chainid, STFSpec.Vm.Instructions.chainId, rfl, rfl⟩,
   ⟨0x47, .selfbalance, STFSpec.Vm.Instructions.selfBalance, rfl, rfl⟩,
   ⟨0x48, .basefee, STFSpec.Vm.Instructions.baseFee, rfl, rfl⟩,
   ⟨0x49, .blobhash, STFSpec.Vm.Instructions.blobHash, rfl, rfl⟩,
   ⟨0x4a, .blobbasefee, STFSpec.Vm.Instructions.blobBaseFee, rfl, rfl⟩,
   ⟨0x4b, .slotnum, STFSpec.Vm.Instructions.slotNumber, rfl, rfl⟩,
   ⟨0x50, .pop, STFSpec.Vm.Instructions.pop, rfl, rfl⟩,
   ⟨0x51, .mload, STFSpec.Vm.Instructions.mload, rfl, rfl⟩,
   ⟨0x52, .mstore, STFSpec.Vm.Instructions.mstore, rfl, rfl⟩,
   ⟨0x53, .mstore8, STFSpec.Vm.Instructions.mstore8, rfl, rfl⟩,
   ⟨0x54, .sload, STFSpec.Vm.Instructions.sload, rfl, rfl⟩,
   ⟨0x55, .sstore, STFSpec.Vm.Instructions.sstore, rfl, rfl⟩,
   ⟨0x56, .jump, STFSpec.Vm.Instructions.jump, rfl, rfl⟩,
   ⟨0x57, .jumpi, STFSpec.Vm.Instructions.jumpi, rfl, rfl⟩,
   ⟨0x58, .pc, STFSpec.Vm.Instructions.pc, rfl, rfl⟩,
   ⟨0x59, .msize, STFSpec.Vm.Instructions.msize, rfl, rfl⟩,
   ⟨0x5a, .gas, STFSpec.Vm.Instructions.gasLeft, rfl, rfl⟩,
   ⟨0x5b, .jumpdest, STFSpec.Vm.Instructions.jumpdest, rfl, rfl⟩,
   ⟨0x5c, .tload, STFSpec.Vm.Instructions.tload, rfl, rfl⟩,
   ⟨0x5d, .tstore, STFSpec.Vm.Instructions.tstore, rfl, rfl⟩,
   ⟨0x5e, .mcopy, STFSpec.Vm.Instructions.mcopy, rfl, rfl⟩,
   ⟨0x5f, .push0, (STFSpec.Vm.Instructions.pushN 0), rfl, rfl⟩,
   ⟨0x60, .push1, (STFSpec.Vm.Instructions.pushN 1), rfl, rfl⟩,
   ⟨0x61, .push2, (STFSpec.Vm.Instructions.pushN 2), rfl, rfl⟩,
   ⟨0x62, .push3, (STFSpec.Vm.Instructions.pushN 3), rfl, rfl⟩,
   ⟨0x63, .push4, (STFSpec.Vm.Instructions.pushN 4), rfl, rfl⟩,
   ⟨0x64, .push5, (STFSpec.Vm.Instructions.pushN 5), rfl, rfl⟩,
   ⟨0x65, .push6, (STFSpec.Vm.Instructions.pushN 6), rfl, rfl⟩,
   ⟨0x66, .push7, (STFSpec.Vm.Instructions.pushN 7), rfl, rfl⟩,
   ⟨0x67, .push8, (STFSpec.Vm.Instructions.pushN 8), rfl, rfl⟩,
   ⟨0x68, .push9, (STFSpec.Vm.Instructions.pushN 9), rfl, rfl⟩,
   ⟨0x69, .push10, (STFSpec.Vm.Instructions.pushN 10), rfl, rfl⟩,
   ⟨0x6a, .push11, (STFSpec.Vm.Instructions.pushN 11), rfl, rfl⟩,
   ⟨0x6b, .push12, (STFSpec.Vm.Instructions.pushN 12), rfl, rfl⟩,
   ⟨0x6c, .push13, (STFSpec.Vm.Instructions.pushN 13), rfl, rfl⟩,
   ⟨0x6d, .push14, (STFSpec.Vm.Instructions.pushN 14), rfl, rfl⟩,
   ⟨0x6e, .push15, (STFSpec.Vm.Instructions.pushN 15), rfl, rfl⟩,
   ⟨0x6f, .push16, (STFSpec.Vm.Instructions.pushN 16), rfl, rfl⟩,
   ⟨0x70, .push17, (STFSpec.Vm.Instructions.pushN 17), rfl, rfl⟩,
   ⟨0x71, .push18, (STFSpec.Vm.Instructions.pushN 18), rfl, rfl⟩,
   ⟨0x72, .push19, (STFSpec.Vm.Instructions.pushN 19), rfl, rfl⟩,
   ⟨0x73, .push20, (STFSpec.Vm.Instructions.pushN 20), rfl, rfl⟩,
   ⟨0x74, .push21, (STFSpec.Vm.Instructions.pushN 21), rfl, rfl⟩,
   ⟨0x75, .push22, (STFSpec.Vm.Instructions.pushN 22), rfl, rfl⟩,
   ⟨0x76, .push23, (STFSpec.Vm.Instructions.pushN 23), rfl, rfl⟩,
   ⟨0x77, .push24, (STFSpec.Vm.Instructions.pushN 24), rfl, rfl⟩,
   ⟨0x78, .push25, (STFSpec.Vm.Instructions.pushN 25), rfl, rfl⟩,
   ⟨0x79, .push26, (STFSpec.Vm.Instructions.pushN 26), rfl, rfl⟩,
   ⟨0x7a, .push27, (STFSpec.Vm.Instructions.pushN 27), rfl, rfl⟩,
   ⟨0x7b, .push28, (STFSpec.Vm.Instructions.pushN 28), rfl, rfl⟩,
   ⟨0x7c, .push29, (STFSpec.Vm.Instructions.pushN 29), rfl, rfl⟩,
   ⟨0x7d, .push30, (STFSpec.Vm.Instructions.pushN 30), rfl, rfl⟩,
   ⟨0x7e, .push31, (STFSpec.Vm.Instructions.pushN 31), rfl, rfl⟩,
   ⟨0x7f, .push32, (STFSpec.Vm.Instructions.pushN 32), rfl, rfl⟩,
   ⟨0x80, .dup1, (STFSpec.Vm.Instructions.dupN 0), rfl, rfl⟩,
   ⟨0x81, .dup2, (STFSpec.Vm.Instructions.dupN 1), rfl, rfl⟩,
   ⟨0x82, .dup3, (STFSpec.Vm.Instructions.dupN 2), rfl, rfl⟩,
   ⟨0x83, .dup4, (STFSpec.Vm.Instructions.dupN 3), rfl, rfl⟩,
   ⟨0x84, .dup5, (STFSpec.Vm.Instructions.dupN 4), rfl, rfl⟩,
   ⟨0x85, .dup6, (STFSpec.Vm.Instructions.dupN 5), rfl, rfl⟩,
   ⟨0x86, .dup7, (STFSpec.Vm.Instructions.dupN 6), rfl, rfl⟩,
   ⟨0x87, .dup8, (STFSpec.Vm.Instructions.dupN 7), rfl, rfl⟩,
   ⟨0x88, .dup9, (STFSpec.Vm.Instructions.dupN 8), rfl, rfl⟩,
   ⟨0x89, .dup10, (STFSpec.Vm.Instructions.dupN 9), rfl, rfl⟩,
   ⟨0x8a, .dup11, (STFSpec.Vm.Instructions.dupN 10), rfl, rfl⟩,
   ⟨0x8b, .dup12, (STFSpec.Vm.Instructions.dupN 11), rfl, rfl⟩,
   ⟨0x8c, .dup13, (STFSpec.Vm.Instructions.dupN 12), rfl, rfl⟩,
   ⟨0x8d, .dup14, (STFSpec.Vm.Instructions.dupN 13), rfl, rfl⟩,
   ⟨0x8e, .dup15, (STFSpec.Vm.Instructions.dupN 14), rfl, rfl⟩,
   ⟨0x8f, .dup16, (STFSpec.Vm.Instructions.dupN 15), rfl, rfl⟩,
   ⟨0x90, .swap1, (STFSpec.Vm.Instructions.swapN 0), rfl, rfl⟩,
   ⟨0x91, .swap2, (STFSpec.Vm.Instructions.swapN 1), rfl, rfl⟩,
   ⟨0x92, .swap3, (STFSpec.Vm.Instructions.swapN 2), rfl, rfl⟩,
   ⟨0x93, .swap4, (STFSpec.Vm.Instructions.swapN 3), rfl, rfl⟩,
   ⟨0x94, .swap5, (STFSpec.Vm.Instructions.swapN 4), rfl, rfl⟩,
   ⟨0x95, .swap6, (STFSpec.Vm.Instructions.swapN 5), rfl, rfl⟩,
   ⟨0x96, .swap7, (STFSpec.Vm.Instructions.swapN 6), rfl, rfl⟩,
   ⟨0x97, .swap8, (STFSpec.Vm.Instructions.swapN 7), rfl, rfl⟩,
   ⟨0x98, .swap9, (STFSpec.Vm.Instructions.swapN 8), rfl, rfl⟩,
   ⟨0x99, .swap10, (STFSpec.Vm.Instructions.swapN 9), rfl, rfl⟩,
   ⟨0x9a, .swap11, (STFSpec.Vm.Instructions.swapN 10), rfl, rfl⟩,
   ⟨0x9b, .swap12, (STFSpec.Vm.Instructions.swapN 11), rfl, rfl⟩,
   ⟨0x9c, .swap13, (STFSpec.Vm.Instructions.swapN 12), rfl, rfl⟩,
   ⟨0x9d, .swap14, (STFSpec.Vm.Instructions.swapN 13), rfl, rfl⟩,
   ⟨0x9e, .swap15, (STFSpec.Vm.Instructions.swapN 14), rfl, rfl⟩,
   ⟨0x9f, .swap16, (STFSpec.Vm.Instructions.swapN 15), rfl, rfl⟩,
   ⟨0xa0, .log0, (STFSpec.Vm.Instructions.logN 0), rfl, rfl⟩,
   ⟨0xa1, .log1, (STFSpec.Vm.Instructions.logN 1), rfl, rfl⟩,
   ⟨0xa2, .log2, (STFSpec.Vm.Instructions.logN 2), rfl, rfl⟩,
   ⟨0xa3, .log3, (STFSpec.Vm.Instructions.logN 3), rfl, rfl⟩,
   ⟨0xa4, .log4, (STFSpec.Vm.Instructions.logN 4), rfl, rfl⟩,
   ⟨0xe6, .dupn, STFSpec.Vm.Instructions.dupn, rfl, rfl⟩,
   ⟨0xe7, .swapn, STFSpec.Vm.Instructions.swapn, rfl, rfl⟩,
   ⟨0xe8, .exchange, STFSpec.Vm.Instructions.exchange, rfl, rfl⟩,
   ⟨0xf0, .create, STFSpec.Vm.Instructions.create, rfl, rfl⟩,
   ⟨0xf1, .call, STFSpec.Vm.Instructions.call, rfl, rfl⟩,
   ⟨0xf2, .callcode, STFSpec.Vm.Instructions.callcode, rfl, rfl⟩,
   ⟨0xf3, .return_, STFSpec.Vm.Instructions.return_, rfl, rfl⟩,
   ⟨0xf4, .delegatecall, STFSpec.Vm.Instructions.delegatecall, rfl, rfl⟩,
   ⟨0xf5, .create2, STFSpec.Vm.Instructions.create2, rfl, rfl⟩,
   ⟨0xfa, .staticcall, STFSpec.Vm.Instructions.staticcall, rfl, rfl⟩,
   ⟨0xfd, .revert, STFSpec.Vm.Instructions.revert, rfl, rfl⟩,
   ⟨0xff, .selfdestruct, STFSpec.Vm.Instructions.selfdestruct, rfl, rfl⟩]

private theorem route_fetch {m : Type → Type} [Monad m] [KeccakQuery m] (route : Route m)
    (ctx : FrameCtx) (frame : Frame) (available : frame.pc < ctx.code.size)
    (fetched : ctx.code[frame.pc]'available = route.byte) :
    step ctx frame = route.handler ctx frame := by
  simp only [step, dite_eq_left available, fetched, route.decode, route.select]

private theorem eof_fetch {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (frame : Frame) (outside : ctx.code.size ≤ frame.pc) :
    step (m := m) ctx frame = pure (.stop frame Bytes.empty) := by
  simp only [step, dite_eq_right (Nat.not_lt_of_ge outside)]

private theorem invalid_fetch {m : Type → Type} [Monad m] [KeccakQuery m]
    (ctx : FrameCtx) (frame : Frame) (available : frame.pc < ctx.code.size)
    (unknown : Ops.ofByte? (ctx.code[frame.pc]'available) = none) :
    step (m := m) ctx frame = pure (.halt frame (.invalidOpcode (ctx.code[frame.pc]'available))) := by
  simp only [step, dite_eq_left available, unknown]

private def addr (n : Nat) := Address.ofNat n
private def hash (n : Nat) := Hash32.ofBytes32 (FixedBytes.ofNat n)

private def blockEnv : BlockEnvironment :=
  ⟨U64.ofNat 11, 13, #[hash 17, hash 19], addr 23, 29, 31,
    U256.ofNat 37, FixedBytes.ofNat 41, U64.ofNat 43, hash 47, U64.ofNat 53⟩

private def txEnv : TransactionEnvironment :=
  ⟨addr 59, addr 61, true, Bytes.ofList [0, 128, 0], U256.ofNat 67, 71, 73,
    79, 83, 89, ∅, ∅, #[], #[], some 0, some (hash 97)⟩

private def context (code : Bytes) : FrameCtx :=
  ⟨STFSpec.Fork.Amsterdam.vmConfig, blockEnv, txEnv, addr 101, addr 103,
    U256.max, Bytes.ofList [255, 0, 128], some (addr 0), code,
    validJumpDestinations code, 1024, by decide, true, true, false, addr 107⟩

private def world : VmWorld Id :=
  let pre : PreState Id := ⟨fun _ ↦ .ok none, fun _ _ ↦ .ok (U256.ofNat 109),
    fun _ ↦ .ok (ByteArray.mk #[0, 255, 128]), fun _ ↦ .ok (hash 113)⟩
  let block : BlockState Id :=
    ⟨pre, ⟨hash 127, hash 131, hash 137, hash 139⟩,
      (∅ : Std.ExtTreeMap Address (Option Account)).insert (addr 149) none,
      ⟨157, ∅, ∅⟩, ∅, ⟨163, ∅, ∅⟩, ∅, ∅, ∅, ∅, ∅, ∅,
      some (2 ^ 290 + 167)⟩
  let rev : TxRevertible :=
    ⟨∅, ⟨173, ∅, ∅⟩, ∅, ⟨179, ∅, ∅⟩, ∅, ∅, ∅,
      (∅ : Std.ExtTreeMap (Address × Bytes32) U256).insert
        (addr 181, FixedBytes.ofNat 191) (U256.ofNat 193)⟩
  let obs : TxObs :=
    ⟨(∅ : Std.HashSet Address).insert (addr 197), ∅, ∅,
      (∅ : Std.HashSet Address).insert (addr 199)⟩
  ⟨⟨block, rev, obs⟩⟩

private def expanded : Memory := Memory.empty.expand 32 (by decide)

private theorem expanded_size : expanded.size = 32 := by
  rw [← Memory.length_toBytes, expanded, Memory.toBytes_expand, Memory.toBytes_empty]
  rfl

private def memory : Memory := expanded.write 2 (Bytes.ofList [0, 128, 255, 1]) (by
  right
  rw [expanded_size]
  decide)

private def frame (pc gas : Nat) (stack : Stack) : Frame :=
  let entry : Log := ⟨addr 256, #[hash 256, hash 1, hash 256], Bytes.ofList [255, 0, 128]⟩
  ⟨pc, stack, memory, ⟨gas, 101, 2, -17, 5, 11⟩,
    .concat (.leaf [entry]) (.concat .empty (.leaf [entry])),
    (∅ : AddrSet).insert (addr 256), Bytes.ofList [0, 255, 128, 0],
    (∅ : AddrSet).insert (addr 1),
    ((∅ : SlotSet).insert (addr 1, FixedBytes.ofNat 256)).insert (addr 256, FixedBytes.ofNat 1)⟩

private def frameModel (f : Frame) :=
  (f.pc, f.stack.toList.map U256.toNat, f.memory.toBytes,
    (f.gasMeter.gasLeft, f.gasMeter.stateGasLeft, f.gasMeter.stateGasBaseline,
      f.gasMeter.refundCounter, f.gasMeter.stateGasSpilled, f.gasMeter.stateGasCommittedSpill),
    f.logs.toList.map (fun l ↦
      (l.address.toNat, l.topics.toList.map Hash32.toNat, l.data.toList)),
    f.accountsToDelete.toList.map Address.toNat, f.returnData.toList,
    f.accessedAddresses.toList.map Address.toNat,
    f.accessedStorageKeys.toList.map (fun (a, k) ↦ (a.toNat, k.toNat)))

private def worldModel (w : VmWorld Id) :=
  let tx := w.tx
  let storage := ((tx.block.preState.getStorage (addr 1) (FixedBytes.ofNat 2)).toOption).map
    U256.toNat
  (tx.block.accountOrder.next, tx.block.storageAddressOrder.next,
    tx.rev.accountOrder.next, tx.rev.storageAddressOrder.next,
    tx.block.oldestAncestorOffset, tx.block.consts.emptyCodeHash.toNat,
    storage, tx.obs.createdAccounts.contains (addr 199), tx.obs.accountReads.contains (addr 197))

private def stackOf (words : List Nat) : Option Stack :=
  words.reverse.foldlM (fun stack word ↦ (stack.push (U256.ofNat word)).toOption) Stack.empty

private def rawFetch (code : Bytes) (pc : Nat) (expectEof : Bool) : Bool := Id.run do
  let some stack := stackOf [19, 255] | return false
  let input := frame pc 2 stack
  let ctx := context code
  let result := ((step (m := Id) ctx input).run world).run
  match result with
  | .ok (.stop reached output, next) =>
    return expectEof && output == Bytes.empty && frameModel reached == frameModel input &&
      worldModel next == worldModel world
  | .ok (.halt reached (.invalidOpcode byte), next) =>
    return !expectEof && byte == 0x0C && frameModel reached == frameModel input &&
      worldModel next == worldModel world
  | _ => return false

#guard rawFetch Bytes.empty 0 true
#guard rawFetch (Bytes.ofList (List.replicate 7 0)) 7 true
#guard rawFetch (Bytes.ofList (List.replicate 7 0 ++ [0x0C])) 7 false


private def unknownBytePreserves (byte : UInt8) : Bool := Id.run do
  let some stack := stackOf [19, 255] | return false
  let input := frame 1 2 stack
  let ctx := context (Bytes.ofList [0, byte, 0])
  let result := ((step (m := Id) ctx input).run world).run
  match result with
  | .ok (.halt reached (.invalidOpcode offending), retained) =>
    return offending == byte && frameModel reached == frameModel input &&
      worldModel retained == worldModel world
  | _ => return false

private def unassigned : List UInt8 :=
  [0x0c, 0x0d, 0x0e, 0x0f, 0x1f, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27,
   0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x4c, 0x4d, 0x4e, 0x4f,
   0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xb0,
   0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xbb, 0xbc,
   0xbd, 0xbe, 0xbf, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7, 0xc8,
   0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf, 0xd0, 0xd1, 0xd2, 0xd3, 0xd4,
   0xd5, 0xd6, 0xd7, 0xd8, 0xd9, 0xda, 0xdb, 0xdc, 0xdd, 0xde, 0xdf, 0xe0,
   0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe9, 0xea, 0xeb, 0xec, 0xed, 0xee, 0xef,
   0xf6, 0xf7, 0xf8, 0xf9, 0xfb, 0xfc, 0xfe]

#guard unassigned.length == 103
#guard unassigned.all unknownBytePreserves
#guard rawFetch (Bytes.ofList [255, 0, 12]) (2 ^ 256 + 11) true

private def assigned : List UInt8 := (routes (m := Id)).map (·.byte)

#guard assigned.length == 153
#guard (List.range 256).all (fun n ↦ assigned.contains (UInt8.ofNat n) != unassigned.contains (UInt8.ofNat n))

end STFSpec.Conformance.Vm.Instructions.DispatchControls
