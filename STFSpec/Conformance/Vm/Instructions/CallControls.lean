/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Hash
import STFSpec.State.BlockInitialization
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Instructions

/-!
# Standalone CALL-family controls

Library `EthConformance`. Observe each public handler through its immediate
exit or exact child request. Spec guidance in
`STFSpec/informal/modules/EthVmInstructions.md` §§2.6 and 4.
-/

namespace STFSpec.Conformance.Vm.Instructions.CallControls
open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

private inductive Read where
  | account (address : Nat)
  | code (hash : Nat)
deriving DecidableEq

private abbrev TraceM := StateT (List Read) Id

private inductive RecipientCode where
  | ordinary
  | delegate
  | selfDelegate

private inductive CallOpcode
  | call
  | callcode
  | delegatecall
  | staticcall

private structure Scenario where
  opcode : CallOpcode := .call
  gas : Nat := 20000
  value : Nat := 0
  contextValue : Nat := 0
  zeroSeed : Nat := 0
  isStatic : Bool := false
  supplied : Nat := 7
  highRecipient : Bool := false
  present : Bool := true
  balance : Nat := 100
  code : RecipientCode := .ordinary
  warm : List Nat := []
  depthLimit : Bool := false
  failSender : Bool := false
  failRead : Option Nat := none

private def address := Address.ofNat
private def digest (n : Nat) := Hash32.ofBytes32 (FixedBytes.ofNat n)
private def constants := Id.run (HashConsts.query (m := Id))

private def designator (n : Nat) : Bytes :=
  Bytes.ofList ([0xef, 0x01, 0x00] ++ (address n).toBytes.toList)

private def ordinary : Bytes := Bytes.ofList [0x60, 0x01]

private def provider (s : Scenario) : PreState TraceM where
  getAccount? a := do
    let ordinal := (← get).length + 1
    modify (· ++ [.account a.toNat])
    if s.failRead = some ordinal then
      pure (.error (.missing (.node (digest a.toNat))))
    else if a = address 7 then
      pure (.ok (if s.present then some ⟨4, U256.ofNat 5, digest 17⟩ else none))
    else if a = address 8 then
      pure (.ok (some ⟨3, U256.one, digest 19⟩))
    else if a = address 2 && !s.failSender then
      pure (.ok (some ⟨3, U256.ofNat s.balance, digest 23⟩))
    else
      pure (.error (.missing (.node (digest a.toNat))))
  getStorage _ _ := pure (.ok U256.zero)
  getCode h := do
    let ordinal := (← get).length + 1
    modify (· ++ [.code h.toNat])
    if s.failRead = some ordinal then
      pure (.error (.missing (.code h)))
    else if h = digest 17 then
      let code := match s.code with
        | .ordinary => ordinary
        | .delegate => designator 8
        | .selfDelegate => designator 7
      pure (.ok code.toByteArray)
    else if h = digest 19 then
      pure (.ok (designator 9).toByteArray)
    else pure (.error (.missing (.code h)))
  stateRoot _ := pure (.ok (digest 11))

private def context (s : Scenario) : FrameCtx :=
  let code := Bytes.ofList [0xf1]
  let cfg := STFSpec.Fork.Amsterdam.vmConfig
  ⟨{ cfg with costs := { cfg.costs with zero := s.zeroSeed } },
    ⟨U64.ofNat 11, 13, #[digest 17], address 23, 29, 31, U256.ofNat 37,
      FixedBytes.ofNat 41, U64.ofNat 43, digest 47, U64.ofNat 53⟩,
    ⟨address 59, address 61, true, Bytes.empty, U256.ofNat 67, 71, 73, 79, 83,
      89, ∅, ∅, #[], #[], some 0, some (digest 97)⟩,
    address 1, address 2, U256.ofNat s.contextValue, Bytes.empty, some (address 2), code,
    validJumpDestinations code, if s.depthLimit then STACK_DEPTH_LIMIT else 0,
    by split <;> omega, false, s.isStatic, false, address 107⟩

private def entryBytes : List UInt8 := (List.range 32).map UInt8.ofNat
private def entryData : List UInt8 := [112, 114, 105, 111, 114]

private def frame (s : Scenario) : Frame :=
  let to := (if s.highRecipient then 2 ^ 240 else 0) + 7
  let value := match s.opcode with
    | .call | .callcode => [s.value]
    | .delegatecall | .staticcall => []
  let operands := [27, to] ++ value ++ [30, 5, 60, 1]
  let words := (operands.take s.supplied ++
    if operands.length ≤ s.supplied then [113] else []).map U256.ofNat
  let stack := words.reverse.foldl (fun (t : Stack) w => (t.push w).toOption.getD t) Stack.empty
  let memory := (Memory.empty.expand 32 (by decide)).write 0 (Bytes.ofList entryBytes) (by decide)
  ⟨17, stack, memory, ⟨s.gas, 77, 12, -9, 5, 3⟩, LogRope.empty, ∅, Bytes.ofList entryData,
    s.warm.foldl (fun (set : AddrSet) a => set.insert (address a)) ∅, ∅⟩

private abbrev MeterView := Nat × Nat × Nat × Int × Nat × Nat

private structure RequestView where
  gas : Nat
  reservoir : Nat
  value : Nat
  caller : Nat
  target : Nat
  codeAddress : Nat
  transfer : Bool
  staticCall : Bool
  disablePrecompiles : Bool
  accountCharged : Bool
  input : List UInt8
  code : List UInt8
  outputOffset : Nat
  outputSize : Nat
deriving DecidableEq

private def requestView (r : CallRequest) : RequestView :=
  ⟨r.gas, r.stateGasReservoir, r.value.toNat, r.caller.toNat, r.to.toNat, r.codeAddress.toNat,
    r.shouldTransferValue, r.isStatic, r.disablePrecompiles, r.newAccountCharged,
    r.callData.toList, r.code.toList, r.outOffset.toNat, r.outSize.toNat⟩

private structure ResultView where
  tag : String
  pc : Nat
  stack : List Nat
  memory : List UInt8
  meter : MeterView
  warm : List Nat
  returnData : List UInt8
  request : Option RequestView
  trace : List Read
  accountReads : List Nat
  codeReads : List Nat
deriving DecidableEq

private def selected (opcode : CallOpcode) : Handler TraceM :=
  match opcode with
  | .call => call
  | .callcode => callcode
  | .delegatecall => delegatecall
  | .staticcall => staticcall

private def run (s : Scenario) : Except VmFault (StepResult (context s) × VmWorld TraceM) × List Read :=
  let world : VmWorld TraceM := ⟨TxState.new (BlockState.new (provider s) constants)⟩
  (((selected s.opcode (context s) (frame s)).run world).run).run []

private def observe (s : Scenario) : Option ResultView := do
  let (outcome, trace) := run s
  let (result, updated) ← outcome.toOption
  let (tag, parent, request) ← match result with
    | .continue parent => some ("continue", parent, none)
    | .call parent request _ _ => some ("call", parent, some (requestView request))
    | .halt parent .outOfGas => some ("outOfGas", parent, none)
    | .halt parent .stackUnderflow => some ("stackUnderflow", parent, none)
    | .halt parent .writeInStaticContext => some ("writeInStaticContext", parent, none)
    | _ => none
  let meter := parent.gasMeter
  let untouched := parent.logs.toList.isEmpty && parent.accountsToDelete.toList.isEmpty &&
    parent.accessedStorageKeys.toList.isEmpty
  if !untouched then none else
    some ⟨tag, parent.pc, parent.stack.toList.map U256.toNat, parent.memory.toBytes,
      (meter.gasLeft, meter.stateGasLeft, meter.stateGasBaseline, meter.refundCounter,
        meter.stateGasSpilled, meter.stateGasCommittedSpill),
      (parent.accessedAddresses.toList.map Address.toNat).mergeSort, parent.returnData.toList,
      request, trace, (updated.tx.obs.accountReads.toList.map Address.toNat).mergeSort,
      (updated.tx.obs.codeReads.toList.map Hash32.toNat).mergeSort⟩

private def expanded := entryBytes ++ List.replicate 32 0

private def early (tag : String) (gas : Nat) (stack warm : List Nat)
    (trace : List Read) (accounts codes : List Nat) : ResultView :=
  ⟨tag, 17, stack, entryBytes, (gas, 77, 12, -9, 5, 3), warm, entryData, none, trace, accounts, codes⟩

private def admitted (meter : MeterView) (warm : List Nat) (trace : List Read)
    (accounts codes : List Nat) (grant reservoir value target : Nat)
    (delegated charged : Bool) (code : Bytes) : ResultView :=
  ⟨"call", 17, [113], expanded, meter, warm, [],
    some ⟨grant, reservoir, value, 2, 7, target, true, false, delegated, charged,
      [30, 31, 0, 0, 0], code.toList, 60, 1⟩, trace, accounts, codes⟩

private def denied (meter : MeterView) (trace : List Read) (codes : List Nat) : ResultView :=
  ⟨"continue", 18, [0, 113], expanded, meter, [7], [], none, trace, [2, 7], codes⟩

private def firstRead : List Read := [.account 7, .code 17]
private def repeatedRead : List Read := firstRead ++ firstRead
private def ordinaryTrace : List Read := repeatedRead ++ [.account 2]
private def valueTrace : List Read := repeatedRead ++ [.account 7, .account 2]
private def delegatedTrace : List Read := firstRead ++ [.account 8, .code 19, .account 2]
private def missingTrace : List Read := [.account 7, .account 7, .account 7]

-- Every failed pop precedes static denial and leaves the exact residual stack.
#guard (List.range 7).all fun n =>
  observe { supplied := n, value := 17, isStatic := true } =
    some (early "stackUnderflow" 20000 [] [] [] [] [])
#guard observe { value := 17, isStatic := true } =
  some (early "writeInStaticContext" 20000 [113] [] [] [] [])

#guard observe { isStatic := true } =
  some (admitted (16970, 0, 12, -9, 5, 3) [7] ordinaryTrace [2, 7] [17] 27 77 0 7 false false ordinary)
#guard observe { value := 17, highRecipient := true } =
  some (admitted (5670, 0, 12, -9, 5, 3) [7] valueTrace [2, 7] [17] 2327 77 17 7 false false ordinary)

-- An unaffordable initial quote completes no State access. The delegation quote
-- makes its two reads, then denies before warming or reading the selected account.
#guard observe { gas := 3002 } =
  some (early "outOfGas" 3002 [113] [] [] [] [])
#guard observe { gas := 6002, code := .delegate } =
  some (early "outOfGas" 6002 [113] [7] firstRead [7] [17])

#guard observe { gas := 3030 } =
  some (admitted (0, 0, 12, -9, 5, 3) [7] ordinaryTrace [2, 7] [17] 27 77 0 7 false false ordinary)
#guard observe { gas := 6030, code := .delegate } =
  some (admitted (0, 0, 12, -9, 5, 3) [7, 8] delegatedTrace [2, 7, 8] [17, 19]
    27 77 0 8 true false (designator 9))
#guard observe { gas := 3130, code := .delegate, warm := [8] } =
  some (admitted (0, 0, 12, -9, 5, 3) [7, 8] delegatedTrace [2, 7, 8] [17, 19]
    27 77 0 8 true false (designator 9))
#guard observe { gas := 3130, code := .selfDelegate } =
  some (admitted (0, 0, 12, -9, 5, 3) [7] ordinaryTrace [2, 7] [17] 27 77 0 7 true false (designator 7))

#guard observe { gas := 5000, depthLimit := true } =
  some (denied (1997, 77, 12, -9, 5, 3) ordinaryTrace [17])
#guard observe { value := 17, balance := 5 } =
  some (denied (7997, 77, 12, -9, 5, 3) valueTrace [17])
#guard observe { gas := 200000, value := 17, present := false } =
  some (admitted (2147, 0, 12, -9, 183528, 3) [7] (missingTrace ++ [.account 2]) [2, 7] []
    2327 0 17 7 false true Bytes.empty)
#guard observe { gas := 100000, value := 17, present := false } =
  some (early "outOfGas" 85697 [113] [7] missingTrace [7] [])
#guard observe { gas := 200000, value := 17, present := false, balance := 5 } =
  some (denied (188002, 72, 12, -9, 0, 3) (missingTrace ++ [.account 2]) [])

private def senderFaultAtDepthLimit : Bool :=
  let s : Scenario := { gas := 5000, depthLimit := true, failSender := true }
  let world : VmWorld TraceM := ⟨TxState.new (BlockState.new (provider s) constants)⟩
  let (result, trace) := (((call (context s) (frame s)).run world).run).run []
  match result with
  | .error (.state (.witness (.missing (.node hash)))) =>
    decide (hash = digest 2 ∧ trace = ordinaryTrace)
  | _ => false

#guard senderFaultAtDepthLimit

private def linkedRequest (grant value caller recipient codeAddress : Nat)
    (transfer static delegated : Bool) (code : Bytes) : RequestView :=
  ⟨grant, 77, value, caller, recipient, codeAddress, transfer, static, delegated,
    false, [30, 31, 0, 0, 0], code.toList, 60, 1⟩

private def linkedAdmitted (meter : MeterView) (warm : List Nat) (trace : List Read)
    (accounts codes : List Nat) (request : RequestView) : ResultView :=
  ⟨"call", 17, [113], expanded, meter, warm, [], some request, trace, accounts, codes⟩

private def fault (s : Scenario) : Option (Bool × Nat × List Read) :=
  match run s with
  | (.error (.state (.witness (.missing (.node hash)))), trace) => some (false, hash.toNat, trace)
  | (.error (.state (.witness (.missing (.code hash)))), trace) => some (true, hash.toNat, trace)
  | _ => none

private def childStaticness (s : Scenario) : Option Bool :=
  match run s with
  | (.ok (.call _ request depth _, _), _) => some (childCtxOfCall (context s) request depth).isStatic
  | _ => none

-- Linked opcodes preserve the reached pop prefix in a static parent.
#guard (List.range 7).all fun n =>
  observe { opcode := .callcode, supplied := n, value := 17, isStatic := true } =
    some (early "stackUnderflow" 20000 [] [] [] [] [])
#guard ([CallOpcode.delegatecall, CallOpcode.staticcall]).all fun opcode =>
  (List.range 6).all fun n =>
    observe { opcode, supplied := n, contextValue := 17, isStatic := true } =
      some (early "stackUnderflow" 20000 [] [] [] [] [])

-- CALLCODE checks the sender and transfers to itself even in a static parent.
#guard observe { opcode := .callcode, value := 17, isStatic := true, highRecipient := true } =
  some (linkedAdmitted (5670, 0, 12, -9, 5, 3) [7] ordinaryTrace [2, 7] [17]
    (linkedRequest 2327 17 2 2 7 true false false ordinary))
#guard observe { opcode := .callcode, value := 17, balance := 5 } =
  some (denied (7997, 77, 12, -9, 5, 3) ordinaryTrace [17])
#guard observe { opcode := .callcode, gas := 5000, depthLimit := true } =
  some (denied (1997, 77, 12, -9, 5, 3) ordinaryTrace [17])
#guard fault { opcode := .callcode, gas := 5000, depthLimit := true, failSender := true } =
  some (false, 2, ordinaryTrace)
#guard observe { opcode := .callcode, value := 17, present := false } =
  some (linkedAdmitted (5670, 0, 12, -9, 5, 3) [7] [.account 7, .account 7, .account 2] [2, 7] []
    (linkedRequest 2327 17 2 2 7 true false false Bytes.empty))

-- The no-value handlers never read the balance. The delegate inherits the
-- parent's value without its transfer price or the nonzero-value stipend.
#guard observe { opcode := .delegatecall, contextValue := 17, isStatic := true, failSender := true } =
  some (linkedAdmitted (16970, 0, 12, -9, 5, 3) [7] repeatedRead [7] [17]
    (linkedRequest 27 17 1 2 7 false false false ordinary))
#guard observe { opcode := .staticcall, contextValue := 17, failSender := true } =
  some (linkedAdmitted (16970, 0, 12, -9, 5, 3) [7] repeatedRead [7] [17]
    (linkedRequest 27 0 2 7 7 true true false ordinary))
#guard childStaticness { opcode := .delegatecall, isStatic := true } = some true
#guard childStaticness { opcode := .staticcall } = some true
#guard observe { opcode := .staticcall, gas := 5000, depthLimit := true, failSender := true } =
  some ⟨"continue", 18, [0, 113], expanded, (1997, 77, 12, -9, 5, 3), [7], [],
    none, repeatedRead, [7], [17]⟩

#guard ([CallOpcode.callcode, CallOpcode.delegatecall, CallOpcode.staticcall]).all fun opcode =>
  observe { opcode, gas := 3002, failRead := some 1 } =
    some (early "outOfGas" 3002 [113] [] [] [] [])
#guard ([CallOpcode.callcode, CallOpcode.delegatecall, CallOpcode.staticcall]).all fun opcode =>
  observe { opcode, gas := 6002, code := .delegate, failRead := some 3 } =
    some (early "outOfGas" 6002 [113] [7] firstRead [7] [17])
#guard fault { opcode := .delegatecall, gas := 6003, code := .delegate, failRead := some 3 } =
  some (false, 8, firstRead ++ [.account 8])
#guard fault { opcode := .staticcall, gas := 6003, code := .delegate, failRead := some 4 } =
  some (true, 19, firstRead ++ [.account 8, .code 19])

#guard observe { opcode := .delegatecall, gas := 6030, code := .delegate } =
  some (linkedAdmitted (0, 0, 12, -9, 5, 3) [7, 8] (firstRead ++ [.account 8, .code 19])
    [7, 8] [17, 19] (linkedRequest 27 0 1 2 8 false false true (designator 9)))
#guard observe { opcode := .staticcall, gas := 3130, code := .delegate, warm := [8] } =
  some (linkedAdmitted (0, 0, 12, -9, 5, 3) [7, 8] (firstRead ++ [.account 8, .code 19])
    [7, 8] [17, 19] (linkedRequest 27 0 2 7 8 true true true (designator 9)))
#guard observe { opcode := .delegatecall, gas := 3130, code := .selfDelegate } =
  some (linkedAdmitted (0, 0, 12, -9, 5, 3) [7] repeatedRead [7] [17]
    (linkedRequest 27 0 1 2 7 false false true (designator 7)))

-- A raw nonzero ZERO seed is used by memory pricing and the grant. Only
-- CALLCODE also uses it in the value surcharge.
#guard observe { opcode := .delegatecall, gas := 3037, zeroSeed := 7 } =
  some (linkedAdmitted (0, 0, 12, -9, 5, 3) [7] repeatedRead [7] [17]
    (linkedRequest 34 0 1 2 7 false false false ordinary))
#guard observe { opcode := .callcode, gas := 3037, zeroSeed := 7 } =
  some (linkedAdmitted (0, 0, 12, -9, 5, 3) [7] ordinaryTrace [2, 7] [17]
    (linkedRequest 27 0 2 2 7 true false false ordinary))

end STFSpec.Conformance.Vm.Instructions.CallControls
