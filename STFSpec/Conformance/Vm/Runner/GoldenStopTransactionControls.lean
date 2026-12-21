/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Commit.Root
import STFSpec.Curve.Secp256k1Recovery
import STFSpec.Fork.Amsterdam
import STFSpec.State
import STFSpec.State.EtherUpdates
import STFSpec.Vm.Core.BlockGasCapacity
import STFSpec.Vm.Core.TransactionGasAllocation
import STFSpec.Vm.Core.TransactionGasSettlement
import STFSpec.Vm.Instructions.Stop
import STFSpec.Vm.Runner

/-!
# Signed STOP transaction control

Library `EthConformance`. Compose selected transaction stages with the reached provider
answers from the Amsterdam EEST `test_existing_account_no_refund` fixture. This test does
not implement a transaction runner or execute a Lean guest fixture.
-/

namespace STFSpec.Conformance.Vm.Runner.GoldenStopTransactionControls

open STFSpec.Base STFSpec.Block STFSpec.Codec STFSpec.Commit STFSpec.Curve STFSpec.Hash
open STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions STFSpec.Vm.Runner

private inductive ProviderOp where
  | account (address : Address)
  | code (digest : Hash32)
  deriving BEq

private abbrev Trace := _root_.StateM (List ProviderOp)

private local instance : KeccakQuery Trace where
  keccak input trace := (KeccakQuery.keccak (m := Id) input, trace)

private def sender : Address := Address.ofNat 0xccbcccb8575994e288e5bd021cc371dd8a8ff1eb
private def authority : Address := Address.ofNat 0xf6c3a9edc1afa0ad5b720e4d42e1437c43d3b3ff
private def target : Address := Address.ofNat 0x37f536464af59c8d7358cae965f92cbeadd58dcb
private def beneficiary : Address := Address.ofNat 0x2adc25665018aa1fe0e6bc666dac8fc2697ff9ba

private def hash (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)
private def emptyCodeHash : Hash32 :=
  hash 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470
private def stopCodeHash : Hash32 :=
  hash 0xbc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a
private def designationHash : Hash32 :=
  hash 0x2a9e1b8f2404139083ebe4357c10fe52c3bbd4f7ba52136da5bccd6d8aff1f91
private def initialBalance : Nat := 1000000000000000000000000000

private def preState : PreState Trace where
  getAccount? address := do
    modify (ProviderOp.account address :: ·)
    if address == sender || address == authority then
      return .ok (some ⟨0, U256.ofNat initialBalance, emptyCodeHash⟩)
    if address == target then return .ok (some ⟨1, U256.zero, stopCodeHash⟩)
    if address == beneficiary then return .ok none
    return .error (.missing .leaf)
  getCode digest := do
    modify (ProviderOp.code digest :: ·)
    if digest == stopCodeHash then return .ok ⟨#[0]⟩
    return .error (.missing (.code digest))
  getStorage _ _ := pure (.error (.missing .leaf))
  stateRoot _ := pure (.error (.missing .leaf))

private def addresses (entries : List Address) : AddrSet :=
  entries.foldl (fun set address => set.insert address) ∅

-- Preparation needs the source warm-address set. This case does not invoke a precompile.
private def precompiles : PrecompileTable Trace :=
  let installed := addresses ((List.range 17).map (fun i => Address.ofNat (i + 1)) ++
    [Address.ofNat 0x100])
  let unchanged : PrecompileFn Trace := fun input meter => pure (.ok meter input)
  { addresses := installed
    lookup := fun address => if address ∈ installed then some unchanged else none
    lookup_iff := by intro address; by_cases h : address ∈ installed <;> simp [h]
    meter_law := by
      intro address action input meter found
      change (if address ∈ installed then some unchanged else none) = some action at found
      split at found
      · cases found
        exact ⟨pure ⟨.ok meter input, Nat.le_refl _, rfl⟩, rfl⟩
      · contradiction }

private def runner : RunnerEnv Trace :=
  ⟨precompiles, STFSpec.Fork.Amsterdam.vmConfig, STFSpec.Fork.Amsterdam.systemAddrs.systemAddress⟩

private def config : BlockConfig Trace :=
  ⟨STFSpec.Fork.Amsterdam.gasCosts, STFSpec.Fork.Amsterdam.stateGasCosts,
    STFSpec.Fork.Amsterdam.blockParams, STFSpec.Fork.Amsterdam.txParams,
    STFSpec.Fork.Amsterdam.systemAddrs, hash 7, precompiles, STFSpec.Fork.Amsterdam.vmLimits,
    ⟨255, 254, 253, 252, 251⟩⟩

private def blockEnv : BlockEnvironment where
  chainId := U64.ofNat 1
  blockGasLimit := 120000000
  blockHashes := #[hash 0xaaf4f4ba4cb3ca3274421bca73302531b0b9de10c833cded0af6f617bf866993]
  coinbase := beneficiary
  number := 1
  baseFeePerGas := 7
  time := U256.ofNat 1000
  prevRandao := FixedBytes.ofNat 0
  excessBlobGas := U64.zero
  parentBeaconBlockRoot := hash 0
  slotNumber := U64.zero

private def signedTx : SetCodeTransaction where
  chainId := U64.ofNat 1
  nonce := U64.zero
  maxPriorityFeePerGas := 0
  maxFeePerGas := 7
  gas := 120000000
  to := target
  value := U256.zero
  data := Bytes.empty
  accessList := #[]
  authorizations := #[{
    chainId := U256.zero
    address := target
    nonce := U64.zero
    yParity := U8.ofNat 1
    r := U256.ofNat 0x65bb1bf30c657342d95abdc08bd63d65dba4de483904bcf52c7524c94fa83465
    s := U256.ofNat 0x6a279ba9c05bf7691dcbb3b4a02732463b3ac38753d088e92a3fbb2b9915ee01 }]
  yParity := U256.ofNat 1
  r := U256.ofNat 0x567aeb0ee13e2400bb00a2e00a410a635528430a77b10614d6c45a2fb6c04661
  s := U256.ofNat 0x1ff75e777e288d24491c402a137ec15f5a303150e588784071077e2014a435b7

private def txEnv : TransactionEnvironment where
  origin := sender
  recipient := signedTx.to
  isCreate := false
  data := signedTx.data
  value := signedTx.value
  gasLimit := 120000000
  effectiveGasPrice := 7
  executionGasGrant := 16754400
  stateGasReservoir := 103222784
  calldataFloor := 15000
  accessListAddresses := ∅
  accessListStorageKeys := ∅
  blobVersionedHashes := #[]
  authorizations := signedTx.authorizations
  indexInBlock := some 0
  txHash := some (hash 0x140439890d8a60a14db26dbe0f5a6ca7c6f0985116352dfb50fef156b9f1b3be)

private def witness (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

-- This only selects the reached typed-transaction case. It supplies no raw sender error.
private def recoverTypedSender (tx : SetCodeTransaction) : Trace (Option Address) := do
  if tx.r.toNat = 0 ∨ STFSpec.Field.Secp256k1.n ≤ tx.r.toNat ∨
      tx.s.toNat = 0 ∨ STFSpec.Field.Secp256k1.n / 2 < tx.s.toNat ∨ 1 < tx.yParity.toNat then
    return none
  let input ← signingHash7702 tx
  let .ok key := STFSpec.Curve.Secp256k1.recover tx.r tx.s (tx.yParity.toNat == 1) input
    | return none
  let digest ← KeccakQuery.keccak key.toBytes.toByteArray
  return some (Address.ofNat digest.toNat)

private def prepay : VmM Trace (Option (Nat × Nat)) := do
  let tx := Transaction.setCode signedTx
  if signedTx.chainId != blockEnv.chainId then return none
  let some payer ← (liftM (recoverTypedSender signedTx) : VmM Trace (Option Address)) | return none
  if payer != txEnv.origin then return none
  let .ok intrinsic := validateTransaction config tx payer | return none
  let .ok () := checkBlockGasCapacity config.gas U64.zero blockEnv ⟨0, 0, U64.zero⟩
    signedTx.gas U64.zero (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _) | return none
  let admitted ← liftState (getAccount payer)
  let .ok price := calculateEffectiveGasPrice tx blockEnv.baseFeePerGas | return none
  let maxFee := calculateMaxGasFee tx signedTx.gas
  let .ok () := checkNonce tx admitted.nonce | return none
  if admitted.balance.toNat < maxFee + signedTx.value.toNat then return none
  let code ← liftState (getCode admitted.codeHash)
  if admitted.codeHash != HashConsts.literals.emptyCodeHash &&
      !isValidDelegation (Bytes.ofByteArray code) then return none
  let some ⟨hFits⟩ := witness (intrinsic.execution ≤ signedTx.gas) | return none
  let some ⟨hCap⟩ := witness (intrinsic.execution ≤ config.gas.txMaxGasLimit) | return none
  let allocation := allocateEvmGas runner.vm signedTx.gas intrinsic.execution hFits hCap
  if allocation.executionGas != txEnv.executionGasGrant ||
      allocation.stateGasReservoir != txEnv.stateGasReservoir ||
      intrinsic.calldataFloor != txEnv.calldataFloor || price != txEnv.effectiveGasPrice ||
      signedTx.gas != txEnv.gasLimit then return none
  let .typed wire := encodeTransaction tx | return none
  let digest ← (liftM (KeccakQuery.keccak (m := Trace) wire) : VmM Trace Hash32)
  if txEnv.txHash != some digest then return none
  let current ← liftState (getAccount payer)
  let charge := txEnv.gasLimit * price
  if current.balance.toNat < charge then return none
  let some balance := U256.ofNat? (current.balance.toNat - charge) | return none
  liftState (incrementNonce payer)
  liftState (setAccountBalance payer balance)
  return some (intrinsic.execution, charge)

private def settle (meter : GasMeter) : Option TransactionGasSettlement := do
  if meter.refundCounter < 0 then return ← none
  let refund ← U256.ofNat? meter.refundCounter.toNat
  let ⟨knownBaseline⟩ ← witness (meter.stateGasBaseline ≤ txEnv.stateGasReservoir)
  let stateGasUsed := txStateGasUsed meter txEnv.stateGasReservoir knownBaseline
  let ⟨returnedFits⟩ ← witness (meter.gasLeft + meter.stateGasLeft ≤ txEnv.gasLimit)
  let ⟨stateFits⟩ ← witness (stateGasUsed.toNat ≤ txEnv.gasLimit - meter.gasLeft - meter.stateGasLeft)
  let ⟨floorFits⟩ ← witness (txEnv.calldataFloor ≤ txEnv.gasLimit)
  return settleTransactionGas txEnv.gasLimit txEnv.calldataFloor meter.gasLeft meter.stateGasLeft
    refund stateGasUsed returnedFits stateFits floorFits

private local instance : TrieValue (Option EncodedReceipt) := EncodedReceipt.trieValue

private def singletonReceipt (key : Bytes) (receipt : EncodedReceipt) :
    Trie Bytes (Option EncodedReceipt) :=
  ⟨false, none, (∅ : Std.ExtTreeMap Bytes (Option EncodedReceipt)).insert key (some receipt)⟩

private theorem singletonSafe (key : Bytes) (receipt : EncodedReceipt)
    (valid : TrieValue.Valid (some receipt)) : (singletonReceipt key receipt).PrepareSafe := by
  intro atKey value found
  change ((∅ : Std.ExtTreeMap Bytes (Option EncodedReceipt)).insert key (some receipt))[atKey]? =
    some value at found
  rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty] at found
  split at found
  · cases found
    exact valid
  · contradiction

private def receiptRoot (wire : ByteArray) (nonempty : wire ≠ ByteArray.empty) : Trace Hash32 :=
  let key := Bytes.ofByteArray (Rlp.encodeOf (0 : Nat))
  let receipt := EncodedReceipt.typed wire
  root HashConsts.literals.emptyTrieRoot (singletonReceipt key receipt) rfl
    (singletonSafe key receipt nonempty)

private abbrev AccountView := Nat × Nat × Hash32
private def accountWrite (t : TxState Trace) (address : Address) : Option (Option AccountView) :=
  t.rev.accountWrites[address]?.map (Option.map fun account =>
    (account.nonce, account.balance.toNat, account.codeHash))

private def expectedReceipt : List UInt8 :=
  [0x04, 0xf9, 0x01, 0x09, 0x01, 0x83, 0x01, 0x05, 0xbe, 0xb9, 0x01] ++
    List.replicate 257 0 ++ [0xc0]

private structure Checks where
  prepayment : Bool
  terminal : Bool
  settlement : Bool
  credits : Bool
  receiptBytes : Bool
  receiptDigest : Bool
  writes : Bool
  providerOrder : Bool
  deriving BEq, Repr

private def expectedEffects (t : TxState Trace) (paid : AddrSet) : Bool :=
  t.rev.accountOrder.toList == [sender, authority, beneficiary] &&
  t.rev.accountWrites.toList.length == 3 &&
  accountWrite t sender == some (some (1, 999999999999999999999530958, emptyCodeHash)) &&
  accountWrite t authority == some (some (1, initialBalance, designationHash)) &&
  accountWrite t beneficiary == some none &&
  t.rev.codeWrites.toList.length == 1 &&
  t.rev.codeWrites[designationHash]?.map (·.data.toList) ==
    some ([0xef, 0x01, 0x00] ++ target.toBytes.toList) &&
  t.obs.accountReads.toList.length == 4 &&
  [beneficiary, target, sender, authority].all (fun address => decide (address ∈ t.obs.accountReads)) &&
  t.obs.codeReads.toList == [stopCodeHash] &&
  t.obs.storageReads.toList.isEmpty && t.obs.createdAccounts.toList.isEmpty &&
  t.rev.storageClears.toList == [beneficiary] && t.rev.storageWrites.toList.isEmpty &&
  t.rev.transient.toList.isEmpty && t.rev.storageAddressOrder.toList.isEmpty &&
  t.rev.storageSlotOrder.toList.isEmpty && paid.toList == [sender, authority]

private def run : VmM Trace (Option (AddrSet × Checks)) := do
  let some charge ← prepay | return none
  let funded : VmWorld Trace ← get
  let prepayment := charge == (22816, 840000000) &&
    funded.tx.rev.accountOrder.toList == [sender] &&
    funded.tx.rev.accountWrites.toList.length == 1 &&
    accountWrite funded.tx sender == some (some (1, 999999999999999999160000000, emptyCodeHash))
  let reservoir := txEnv.stateGasReservoir
  let entry : GasMeter := ⟨txEnv.executionGasGrant, reservoir, reservoir, 0, 0, 0⟩
  let .ok (ctx, frame, paid) ← createEvm runner blockEnv txEnv (addresses [sender])
    entry (fun _ => Nat.le_refl _) | return none
  if ctx.codeAddress != some target || ctx.code.toList != [0] || frame.pc != 0 then return none
  let .stop done data ← stop ctx frame | return none
  let meter := done.gasMeter
  let some result := settle meter | return none
  if txEnv.effectiveGasPrice < blockEnv.baseFeePerGas then return none
  let some senderCredit := U256.ofNat? (result.gasLeft * txEnv.effectiveGasPrice) | return none
  let some minerCredit := U256.ofNat?
    (result.gasUsed * (txEnv.effectiveGasPrice - blockEnv.baseFeePerGas)) | return none
  liftState (createEther sender senderCredit)
  liftState (createEther beneficiary minerCredit)
  let receipt ← (liftM (makeReceipt (m := Trace) (.setCode signedTx) none result.gasUsed
    done.logs.toList.toArray) : VmM Trace EncodedReceipt)
  let .typed wire := receipt | return none
  let some ⟨nonempty⟩ := witness (wire ≠ ByteArray.empty) | return none
  let root ← (liftM (receiptRoot wire nonempty) : VmM Trace Hash32)
  return some (paid, {
    prepayment
    terminal := done.pc == 1 && data.size == 0 &&
      (meter.gasLeft, meter.stateGasLeft, meter.stateGasBaseline, meter.refundCounter,
        meter.stateGasSpilled, meter.stateGasCommittedSpill) == (16745400, 103187594, 103187594, 0, 0, 0)
    settlement := (result.gasUsed, result.gasLeft, result.executionGasUsed, result.stateGasUsed) ==
      (67006, 119932994, 31816, 35190)
    credits := (senderCredit.toNat, minerCredit.toNat) == (839530958, 0)
    receiptBytes := wire.data.toList == expectedReceipt
    receiptDigest := root == hash 0x8ae499349c58b7d4404ea2ac2146331316058a55954f430fb81e52070f723128
    writes := false
    providerOrder := false })

private def expectedProviderOrder : List ProviderOp :=
  List.replicate 3 (.account sender) ++ List.replicate 4 (.account authority) ++
    [.account target, .code stopCodeHash, .account target, .code stopCodeHash, .account beneficiary]

private def observed : Option Checks :=
  let initial : VmWorld Trace := ⟨TxState.new (BlockState.new preState HashConsts.literals)⟩
  let (result, trace) := (((run.run initial).run).run) []
  match result with
  | .ok (some (paid, checks), world) =>
    some { checks with
      writes := expectedEffects world.tx paid
      providerOrder := trace.reverse == expectedProviderOrder }
  | _ => none

#guard match ((preState.getAccount? beneficiary).run []).1,
    ((preState.getAccount? (Address.ofNat 0)).run []).1 with
  | .ok none, .error (.missing .leaf) => true
  | _, _ => false

#guard expectedReceipt.length == 269
#guard observed == some {
  prepayment := true
  terminal := true
  settlement := true
  credits := true
  receiptBytes := true
  receiptDigest := true
  writes := true
  providerOrder := true }

end STFSpec.Conformance.Vm.Runner.GoldenStopTransactionControls
