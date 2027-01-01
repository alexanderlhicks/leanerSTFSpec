/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.TaylorExponential
import STFSpec.Block.BalErrorAdapter
import STFSpec.Block.BlockAcc
import STFSpec.Block.BlockAccessListGasLimit
import STFSpec.Block.BlockConfig
import STFSpec.Block.EffectiveGasPrice
import STFSpec.Block.MaxGasFee
import STFSpec.Block.Nonce
import STFSpec.Block.ReceiptEnvelope
import STFSpec.Block.ReceiptProduction
import STFSpec.Block.StaticAdmission
import STFSpec.Block.SystemAddrs
import STFSpec.Block.TransactionEnvelope
import STFSpec.Block.WithdrawalRlp
import STFSpec.Codec.Address
import STFSpec.State.AccountDefault
import STFSpec.State.AccountScalars
import STFSpec.State.ClearAccountPreservingBalance
import STFSpec.State.Code
import STFSpec.State.EtherUpdates
import STFSpec.State.Incorporation
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Core.BlockGasCapacity
import STFSpec.Vm.Core.Environments
import STFSpec.Vm.Core.TransactionGasAllocation
import STFSpec.Vm.Core.TransactionGasSettlement
import STFSpec.Vm.Core.World
import STFSpec.Vm.Instructions.DelegationDesignator
import STFSpec.Vm.Runner.Output
import STFSpec.Vm.Runner.RecoverAuthority

/-!
# Apply an Amsterdam block body

Library `EthBlock`. Run the two supplied system actions before the transaction
scan. The scan decodes each reached entry and runs the supplied transaction
action before advancing. The private transaction entry registers the wire
and admits the chain ID. The unchecked system action builds a fresh transaction
context and incorporates the supplied runner result. The checked action first
reads the target's code and checks the frame result of the reached unchecked call.
The body suffix credits withdrawals at the final access index, collects execution
requests and validates the resulting block access list.
EELS `src/ethereum/forks/amsterdam/fork.py:665–780,815–920,1034–1049,1096–1115`.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` R-AB and §§3–4, 7.
-/

namespace STFSpec.Block

open STFSpec.Vm.Runner

/-- Scan the block transactions from `index`. Decode the entry at each index with
`decodeTransaction`, then run `process` on the accumulator, the decoded transaction and the
index. A decoder failure throws `BlockError.txDecode` with the index and the decoder
error. After the last entry, return the accumulator.
EELS `src/ethereum/forks/amsterdam/fork.py:827–828`. -/
private def foldBlockTransactions {m : Type → Type} [Monad m] {α : Type}
    (transactions : Array BlockTx) (process : α → Transaction → Nat → BlockM m α)
    (index : Nat) (acc : α) : BlockM m α :=
  if hasNext : index < transactions.size then
    match decodeTransaction transactions[index] with
    | .error fault => throw (.txDecode index fault)
    | .ok tx => do
      let reached ← process acc tx index
      foldBlockTransactions transactions process (index + 1) reached
  else pure acc
termination_by transactions.size - index

/-- Project any additional accumulator facts through the same transaction scan.
The projection must agree on each supplied processor action. -/
private theorem foldBlockTransactions_map {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (transactions : Array BlockTx) (project : α → β)
    (process : α → Transaction → Nat → BlockM m α)
    (erased : β → Transaction → Nat → BlockM m β)
    (agrees : ∀ acc tx index, project <$> process acc tx index = erased (project acc) tx index)
    (index : Nat) (acc : α) :
    project <$> foldBlockTransactions transactions process index acc =
      foldBlockTransactions transactions erased index (project acc) := by
  by_cases hasNext : index < transactions.size
  · rw [foldBlockTransactions, foldBlockTransactions, dite_eq_left hasNext, dite_eq_left hasNext]
    cases decodeTransaction transactions[index] with
    | error fault =>
      change project <$> (throw (BlockError.txDecode index fault) : BlockM m α) =
        (throw (BlockError.txDecode index fault) : BlockM m β)
      apply ExceptT.ext
      simp only [ExceptT.run_map, ExceptT.run_throw, map_pure, Except.map]
    | ok tx =>
      dsimp only
      rw [map_bind, ← agrees, bind_map_left]
      congr 1
      funext reached
      exact foldBlockTransactions_map transactions project process erased agrees (index + 1)
        reached
  · rw [foldBlockTransactions, foldBlockTransactions, dite_eq_right hasNext, dite_eq_right hasNext,
      map_pure]
termination_by transactions.size - index

/-- On `Id`, if `index` is at least the size of `transactions`, then the checked run of the
scan returns `acc`. -/
private theorem foldBlockTransactions_done (transactions : Array BlockTx)
    (process : BlockAcc Id → Transaction → Nat → BlockM Id (BlockAcc Id))
    (index : Nat) (acc : BlockAcc Id) (done : transactions.size ≤ index) :
    ((foldBlockTransactions transactions process index acc).run.run) = .ok (.ok acc) := by
  rw [foldBlockTransactions, dite_eq_right (Nat.not_lt_of_ge done)]
  rfl

/-- On `Id`, if `index` is below the size of `transactions`, then the scan first decodes the
entry at `index`. A decoder failure gives the block error `txDecode` with `index` and the
decoder error. Otherwise the scan runs `process` once on the accumulator, the decoded
transaction and `index`. An internal failure or a block error of `process` ends the scan
with that result. A reached accumulator continues the scan from `index + 1`. -/
private theorem foldBlockTransactions_next (transactions : Array BlockTx)
    (process : BlockAcc Id → Transaction → Nat → BlockM Id (BlockAcc Id))
    (index : Nat) (acc : BlockAcc Id) (hasNext : index < transactions.size) :
    ((foldBlockTransactions transactions process index acc).run.run) =
      match decodeTransaction transactions[index] with
      | .error fault => .ok (.error (.txDecode index fault))
      | .ok tx => match (process acc tx index).run.run with
        | .error internal => .error internal
        | .ok (.error block) => .ok (.error block)
        | .ok (.ok reached) =>
          (foldBlockTransactions transactions process (index + 1) reached).run.run := by
  rw [foldBlockTransactions, dite_eq_left hasNext]
  cases decodeTransaction transactions[index] with
  | error fault => rfl
  | ok tx =>
    change _ = (show CheckedResult BlockError (BlockAcc Id) from
      match (process acc tx index).run.run with
      | .error internal => .error internal
      | .ok (.error block) => .ok (.error block)
      | .ok (.ok reached) =>
        (foldBlockTransactions transactions process (index + 1) reached).run.run)
    rw [ExceptT.run_bind, ExceptT.run_bind]
    generalize (process acc tx index).run.run = observed
    cases observed with
    | error internal => rfl
    | ok result => cases result <;> rfl

open STFSpec.Base STFSpec.Vm.Core

/-- Read the chain ID needed by transaction admission. A legacy `v` of 27 or 28
has no chain ID. Any other value below 35 gives the indexed signature error.
At 35 and above, the checked U64 conversion gives the chain ID or the
arithmetic overflow. Each typed transaction carries its chain ID directly.
EELS `src/ethereum/forks/amsterdam/transactions.py:860–875`. -/
private def transactionChainIdAt (index : Nat) : Transaction → Except BlockError (Option U64)
  | .legacy tx =>
    let v := tx.v.toNat
    if v == 27 || v == 28 then .ok none
    else if v < 35 then .error (.invalidTransaction index .invalidSignature)
    else
      match U64.ofNat? ((v - 35) >>> 1) with
      | none => .error (.arith .chainIdOverflow)
      | some chainId => .ok (some chainId)
  | .accessList tx => .ok (some tx.chainId)
  | .feeMarket tx => .ok (some tx.chainId)
  | .blob tx => .ok (some tx.chainId)
  | .setCode tx => .ok (some tx.chainId)

/-- Admit a transaction with no chain ID or the expected chain ID. Preserve an
extraction error and report both IDs on a mismatch.
EELS `src/ethereum/forks/amsterdam/fork.py:1044–1049`. -/
private def admitTransactionChainId (expected : U64) (index : Nat) (tx : Transaction) :
    Except BlockError Unit := do
  match ← transactionChainIdAt index tx with
  | none => pure ()
  | some actual =>
    if actual == expected then pure ()
    else throw (.invalidTransaction index (.wrongChainId expected actual))

/-- Set the BAL index to the next ordinal and add the encoded transaction to
the dense trie values. The caller supplies the index width proof.
EELS `src/ethereum/forks/amsterdam/fork.py:1034–1042`. -/
private def registerTransaction {m : Type → Type} (acc : BlockAcc m) (tx : Transaction)
    (index : Nat) (_fits : index + 1 < 2 ^ 32) : BlockAcc m :=
  let builder := acc.2.2.setIndex (U32.ofNat (index + 1))
  let value := BlockTx.trieValue.encode (some (encodeTransaction tx))
  ({ acc.1 with transactionValues := acc.1.transactionValues.push value }, acc.2.1, builder)

/-- Register the transaction before checking its chain ID. Success gives the
registered accumulator. An extraction error or mismatch ends this action.
EELS `src/ethereum/forks/amsterdam/fork.py:1034–1049`. -/
private def prepareIndexedTransaction {m : Type → Type} (expected : U64) (acc : BlockAcc m)
    (tx : Transaction) (index : Nat) (fits : index + 1 < 2 ^ 32) :
    Except BlockError (BlockAcc m) :=
  let registered := registerTransaction acc tx index fits
  match admitTransactionChainId expected index tx with
  | .error error => .error error
  | .ok () => .ok registered

/-- Registration changes only the transaction values and the builder index.
The U32 given to the builder represents the exact successor ordinal. -/
private theorem registerTransaction_eq {m : Type → Type}
    (acc : BlockAcc m) (tx : Transaction) (index : Nat) (fits : index + 1 < 2 ^ 32) :
    (U32.ofNat (index + 1)).toNat = index + 1 ∧
    let wire := BlockTx.trieValue.encode (some (encodeTransaction tx))
    registerTransaction acc tx index fits =
      ({ acc.1 with transactionValues := acc.1.transactionValues.push wire },
        acc.2.1, acc.2.2.setIndex (U32.ofNat (index + 1))) :=
  ⟨U32.toNat_ofNat_of_lt fits, rfl⟩

/-- Preparation returns the first chain-ID admission error unchanged, and on
success the registered accumulator. -/
private theorem prepareIndexedTransaction_eq {m : Type → Type}
    (expected : U64) (acc : BlockAcc m) (tx : Transaction) (index : Nat)
    (fits : index + 1 < 2 ^ 32) :
    prepareIndexedTransaction expected acc tx index fits =
      (admitTransactionChainId expected index tx).map
        (fun _ ↦ registerTransaction acc tx index fits) := by
  cases h : admitTransactionChainId expected index tx <;>
    simp [prepareIndexedTransaction, h, Except.map]

/-- A successful preparation gives the exact registered accumulator and a
successful chain-ID admission for the transaction at this ordinal. -/
private theorem prepareIndexedTransaction_ok {m : Type → Type}
    (expected : U64) (acc : BlockAcc m) (tx : Transaction) (index : Nat)
    (fits : index + 1 < 2 ^ 32) {registered : BlockAcc m} :
    prepareIndexedTransaction expected acc tx index fits = .ok registered ↔
      admitTransactionChainId expected index tx = .ok () ∧
        registerTransaction acc tx index fits = registered := by
  cases h : admitTransactionChainId expected index tx with
  | error fault => simp [prepareIndexedTransaction, h]
  | ok accepted => cases accepted; simp [prepareIndexedTransaction, h]

/-- Run the two system actions that precede the transaction scan. First run `runSystem` at
the beacon roots address with the parent beacon block root as data. Then run it at the
history storage address with the last entry of `blockHashes`, the parent hash, as data.
If `blockHashes` is empty, the second action does not run, and the prelude throws
`BlockError.missingParentHash`. Discard both transaction outputs and return the reached
accumulator. EELS `src/ethereum/forks/amsterdam/fork.py:815–825`. -/
private def runBodySystemPrelude {m : Type → Type} [Monad m] {α : Type} (system : SystemAddrs)
    (env : BlockEnvironment) (acc : α)
    (runSystem : α → Address → ByteArray → BlockM m (TransactionOutput × α)) :
    BlockM m α := do
  let (_, afterBeacon) ←
    runSystem acc system.beaconRoots env.parentBeaconBlockRoot.toBytes.toByteArray
  match env.blockHashes.back? with
  | none => throw .missingParentHash
  | some parent => do
    let (_, afterHistory) ←
      runSystem afterBeacon system.historyStorage parent.toBytes.toByteArray
    pure afterHistory

/-- Project the reached system accumulator through both calls. -/
private theorem runBodySystemPrelude_map {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (system : SystemAddrs) (env : BlockEnvironment) (project : α → β)
    (runSystem : α → Address → ByteArray → BlockM m (TransactionOutput × α))
    (erased : β → Address → ByteArray → BlockM m (TransactionOutput × β))
    (agrees : ∀ acc target data,
      (fun result ↦ (result.1, project result.2)) <$> runSystem acc target data =
        erased (project acc) target data)
    (acc : α) :
    project <$> runBodySystemPrelude system env acc runSystem =
      runBodySystemPrelude system env (project acc) erased := by
  unfold runBodySystemPrelude
  rw [map_bind, ← agrees, bind_map_left]
  congr 1
  funext result
  rcases result with ⟨output, afterBeacon⟩
  dsimp only
  cases env.blockHashes.back? with
  | none =>
    apply ExceptT.ext
    simp only [ExceptT.run_map, ExceptT.run_throw, map_pure, Except.map]
  | some parent =>
    dsimp only
    rw [map_bind, ← agrees, bind_map_left]
    congr 1
    funext result
    simp only [map_pure]

/-- On `Id`, the checked run of the prelude is this case split. An internal failure or a
block error of the beacon roots action ends the run. Otherwise an empty `blockHashes` gives
`missingParentHash`. Otherwise the history storage action runs on the reached accumulator.
Its internal failure or block error ends the run, and its success returns its reached
accumulator. -/
private theorem runBodySystemPrelude_run (system : SystemAddrs) (env : BlockEnvironment)
    (acc : BlockAcc Id)
    (runSystem : BlockAcc Id → Address → ByteArray → BlockM Id (TransactionOutput × BlockAcc Id)) :
    (runBodySystemPrelude system env acc runSystem).run.run =
      match (runSystem acc system.beaconRoots
          env.parentBeaconBlockRoot.toBytes.toByteArray).run.run with
      | .error fault => .error fault
      | .ok (.error error) => .ok (.error error)
      | .ok (.ok (_, afterBeacon)) =>
        match env.blockHashes.back? with
        | none => .ok (.error .missingParentHash)
        | some parent =>
          match (runSystem afterBeacon system.historyStorage
              parent.toBytes.toByteArray).run.run with
          | .error fault => .error fault
          | .ok (.error error) => .ok (.error error)
          | .ok (.ok (_, reached)) => .ok (.ok reached) := by
  rw [runBodySystemPrelude, ExceptT.run_bind, ExceptT.run_bind]
  generalize
    (runSystem acc system.beaconRoots env.parentBeaconBlockRoot.toBytes.toByteArray).run.run =
      outcome
  rcases outcome with fail | ⟨error | ⟨output, afterBeacon⟩⟩
  · rfl
  · rfl
  · cases env.blockHashes.back? with
    | none => rfl
    | some hash =>
      change ((runSystem afterBeacon system.historyStorage hash.toBytes.toByteArray >>=
        fun result ↦ pure result.2).run.run) =
        (show CheckedResult BlockError (BlockAcc Id) from
          match (runSystem afterBeacon system.historyStorage hash.toBytes.toByteArray).run.run with
          | .error fault => .error fault
          | .ok (.error error) => .ok (.error error)
          | .ok (.ok (_, reached)) => .ok (.ok reached))
      rw [ExceptT.run_bind, ExceptT.run_bind]
      generalize
        (runSystem afterBeacon system.historyStorage hash.toBytes.toByteArray).run.run = history
      rcases history with fail | ⟨error | ⟨used, afterHistory⟩⟩ <;> rfl

/-- Run the system prelude, then scan the transactions from index 0 with
`processTransaction` on the reached accumulator. This prefix ends after the transaction
loop. EELS `src/ethereum/forks/amsterdam/fork.py:815–828`. -/
private def applyBodyPrefix {m : Type → Type} [Monad m] {α : Type} (system : SystemAddrs)
    (env : BlockEnvironment) (transactions : Array BlockTx) (acc : α)
    (runSystem : α → Address → ByteArray → BlockM m (TransactionOutput × α))
    (processTransaction : α → Transaction → Nat → BlockM m α) :
    BlockM m α := do
  let reached ← runBodySystemPrelude system env acc runSystem
  foldBlockTransactions transactions processTransaction 0 reached

/-- On `Id`, the checked run of the prefix runs the prelude first. An internal failure or a
block error of the prelude ends the run. Otherwise the scan runs from index 0 on the reached
accumulator. -/
private theorem applyBodyPrefix_run (system : SystemAddrs) (env : BlockEnvironment)
    (transactions : Array BlockTx) (acc : BlockAcc Id)
    (runSystem : BlockAcc Id → Address → ByteArray → BlockM Id (TransactionOutput × BlockAcc Id))
    (processTransaction : BlockAcc Id → Transaction → Nat → BlockM Id (BlockAcc Id)) :
    (applyBodyPrefix system env transactions acc runSystem processTransaction).run.run =
      match (runBodySystemPrelude system env acc runSystem).run.run with
      | .error fault => .error fault
      | .ok (.error error) => .ok (.error error)
      | .ok (.ok reached) =>
        (foldBlockTransactions transactions processTransaction 0 reached).run.run := by
  rw [applyBodyPrefix, ExceptT.run_bind, ExceptT.run_bind]
  generalize (runBodySystemPrelude system env acc runSystem).run.run = outcome
  rcases outcome with fail | ⟨error | reached⟩ <;> rfl

open STFSpec.State

/-- Build the transaction environment of a system call to `target` with call data `data`.
The origin is the configured system address, and the call is not a creation. The gas limit
and the execution grant are the configured system gas, and the gas price is the block base
fee. The state gas reservoir is the storage-set cost times the configured maximum number of
storage writes for each call. The value and the calldata floor are zero. The access lists, the
blob hashes and the authorizations are empty. The index in the block and the transaction hash
are absent.
EELS `src/ethereum/forks/amsterdam/fork.py:750–772` at the pin. -/
private def systemTransactionEnvironment {m : Type → Type} [Monad m] (config : BlockConfig m)
    (env : BlockEnvironment) (target : Address) (data : ByteArray) : TransactionEnvironment where
  origin := config.system.systemAddress
  recipient := target
  isCreate := false
  data := Bytes.ofByteArray data
  value := U256.zero
  gasLimit := config.system.txGas
  effectiveGasPrice := env.baseFeePerGas
  executionGasGrant := config.system.txGas
  stateGasReservoir := config.stateGas.storageSet * config.system.maxSstoresPerCall
  calldataFloor := 0
  accessListAddresses := ∅
  accessListStorageKeys := ∅
  blobVersionedHashes := #[]
  authorizations := #[]
  indexInBlock := none
  txHash := none

/-- Run one system call to `target` with call data `data` through the supplied `execute`.
The call uses `systemTransactionEnvironment`, the empty address set and a world over a fresh
transaction state on the block state of `acc`. An internal failure of `execute` passes
through, and a VM fault becomes `BlockError.ofVmFault`. On success, the definition updates
the BAL builder of `acc` from the reached transaction state, and an update error becomes
`BlockError.ofBalUpdateError`. Then `incorporateTxIntoBlock` merges the observed transaction
into the block state. Pass the call output, merged block state and updated builder to
`finish`. EELS
`src/ethereum/forks/amsterdam/fork.py:724–780` and
`src/ethereum/forks/amsterdam/state_tracker.py:804–858` at the pin. -/
private def processUncheckedSystemTransactionWith {m : Type → Type} [Monad m] {α : Type}
    (config : BlockConfig m)
    (env : BlockEnvironment) (acc : BlockAcc m) (target : Address) (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet → VmWorld m →
      m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m)))
    (finish : TransactionOutput → BlockState m → BalBuilder → α) : BlockM m α :=
  ExceptT.mk (ExceptT.mk do
    let tx := TxState.new acc.2.1
    let context := systemTransactionEnvironment config env target data
    match ← execute config.runnerEnv env context ∅ ⟨tx⟩ with
    | .error internal => pure (.error internal)
    | .ok (.error fault) => pure (.ok (.error (BlockError.ofVmFault fault)))
    | .ok (.ok ((output, _), reached)) =>
      match ← updateBuilderFromTx acc.2.2 reached.tx with
      | .error fault => pure (.ok (.error (BlockError.ofBalUpdateError fault)))
      | .ok (builder, observed) =>
        let next := (incorporateTxIntoBlock observed).1
        pure (.ok (.ok (finish output next builder))))

/-- Run `processUncheckedSystemTransactionWith` and return the call output with the unchanged
block output, the merged block state and the updated builder. EELS
`src/ethereum/forks/amsterdam/fork.py:724–780` at the pin. -/
private def processUncheckedSystemTransaction {m : Type → Type} [Monad m] (config : BlockConfig m)
    (env : BlockEnvironment) (acc : BlockAcc m) (target : Address) (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet → VmWorld m →
      m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    BlockM m (TransactionOutput × BlockAcc m) :=
  processUncheckedSystemTransactionWith config env acc target data execute
    fun output state builder ↦ (output, acc.1, state, builder)

/-- The checked run of `processUncheckedSystemTransaction` calls `execute` on
`systemTransactionEnvironment`, the empty address set and a world over `TxState.new acc.2.1`.
An internal failure passes through, and a VM fault becomes `BlockError.ofVmFault`. After a
successful call, `updateBuilderFromTx` runs on the builder of `acc`, and an update error
becomes `BlockError.ofBalUpdateError`. Success returns the output with `acc.1`, the first
component of `incorporateTxIntoBlock observed` and the new builder. The equation holds by
`rfl`. -/
private theorem processUncheckedSystemTransaction_run {m : Type → Type} [Monad m]
    (config : BlockConfig m) (env : BlockEnvironment) (acc : BlockAcc m) (target : Address)
    (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet → VmWorld m →
      m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    (processUncheckedSystemTransaction config env acc target data execute).run.run =
      (do
        match ← execute config.runnerEnv env (systemTransactionEnvironment config env target data)
          ∅ ⟨TxState.new acc.2.1⟩ with
        | .error internal => pure (.error internal)
        | .ok (.error fault) => pure (.ok (.error (BlockError.ofVmFault fault)))
        | .ok (.ok ((output, _), reached)) =>
          match ← updateBuilderFromTx acc.2.2 reached.tx with
          | .error fault => pure (.ok (.error (BlockError.ofBalUpdateError fault)))
          | .ok (builder, observed) =>
            pure (.ok (.ok (output, acc.1, (incorporateTxIntoBlock observed).1, builder)))) := rfl

/-- Read the target account and its code through a fresh transaction state over `state`.
The code read sees prior deployments in the block. The caller discards the returned
transaction state. A provider failure returns the State error.
EELS `src/ethereum/forks/amsterdam/fork.py:689–701` at the pin. -/
private def readCheckedSystemCode {m : Type → Type} [Monad m]
    (state : BlockState m) (target : Address) : m (Except StateError (ByteArray × TxState m)) :=
  let inspect : STFSpec.State.StateM m ByteArray := do
    let account ← getAccount target
    getCode account.codeHash
  (inspect.run (TxState.new state)).run

/-- Check the target code, then run the unchecked system transaction over the original
accumulator. A State fault is adapted with `ofStateError`. Empty code raises
`systemContractNoCode`. A reached unchecked failure passes through. If the unchecked
action returns with a frame error, raise `systemContractFailed`. Otherwise return its
complete output and reached accumulator.
EELS `src/ethereum/forks/amsterdam/fork.py:665–721` at the pin. -/
private def processCheckedSystemTransaction {m : Type → Type} [Monad m] (config : BlockConfig m)
    (env : BlockEnvironment) (acc : BlockAcc m) (target : Address) (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet → VmWorld m →
      m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    BlockM m (TransactionOutput × BlockAcc m) :=
  ExceptT.mk (ExceptT.mk do
    match ← readCheckedSystemCode acc.2.1 target with
    | .error fault => pure (.ok (.error (BlockError.ofStateError fault)))
    | .ok (code, _) =>
      if code.size = 0 then
        pure (.ok (.error (.systemContractNoCode target)))
      else
        match ← (processUncheckedSystemTransaction config env acc target data execute).run.run with
        | .error fault => pure (.error fault)
        | .ok (.error fault) => pure (.ok (.error fault))
        | .ok (.ok (output, reached)) =>
          if output.error.isSome then pure (.ok (.error (.systemContractFailed target)))
          else pure (.ok (.ok (output, reached))))

/-- The complete checked run reads code before entering the unchecked action. The incoming
accumulator supplies the unchecked action's state. Frame errors are classified only
after the unchecked action finishes. The equation holds by `rfl`. -/
private theorem processCheckedSystemTransaction_run {m : Type → Type} [Monad m]
    (config : BlockConfig m) (env : BlockEnvironment) (acc : BlockAcc m) (target : Address)
    (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet → VmWorld m →
      m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    (processCheckedSystemTransaction config env acc target data execute).run.run =
      (do
        match ← readCheckedSystemCode acc.2.1 target with
        | .error fault => pure (.ok (.error (BlockError.ofStateError fault)))
        | .ok (code, _) =>
          if code.size = 0 then pure (.ok (.error (.systemContractNoCode target)))
          else
            match ←
                (processUncheckedSystemTransaction config env acc target data execute).run.run with
            | .error fault => pure (.error fault)
            | .ok (.error fault) => pure (.ok (.error fault))
            | .ok (.ok (output, reached)) =>
              if output.error.isSome then pure (.ok (.error (.systemContractFailed target)))
              else pure (.ok (.ok (output, reached)))) := rfl

open STFSpec.Codec

/-- The selected Gwei-to-wei factor has the exact source ratio.
EELS `src/ethereum/forks/amsterdam/fork.py:113` at the pin. -/
private abbrev WithdrawalScale := {scale : U256 // scale.toNat = 10 ^ 9}

/-- Convert a withdrawal's unsigned amount to wei using the selected factor. -/
private def withdrawalWei (scale : WithdrawalScale) (withdrawal : Withdrawal) : U256 :=
  U256.ofNat (withdrawal.amount.toNat * scale.val.toNat)

/-- The wei amount is the exact product of the Gwei amount and the selected factor. The
product stays below `2 ^ 256` because the amount is below `2 ^ 64` and the factor is
`10 ^ 9`. -/
private theorem withdrawalWei_exact (scale : WithdrawalScale) (withdrawal : Withdrawal) :
    (withdrawalWei scale withdrawal).toNat = withdrawal.amount.toNat * scale.val.toNat := by
  apply U256.toNat_ofNat_of_lt
  rw [scale.property]
  have bounded := U64.toNat_lt withdrawal.amount
  omega

/-- Append the complete encoded withdrawal value, then credit the account.
EELS `src/ethereum/forks/amsterdam/fork.py:1106–1113` at the pin. -/
private def creditWithdrawal {m : Type → Type} [Monad m] (scale : WithdrawalScale)
    (encoded : Array ByteArray) (withdrawal : Withdrawal) :
    STFSpec.State.StateM m (Array ByteArray) := do
  let next := encoded.push (Rlp.encodeOf withdrawal)
  createEther withdrawal.address (withdrawalWei scale withdrawal)
  pure next

/-- Credit the withdrawals in order and collect their encoded values in the same order. The
first State error stops the fold. EELS `src/ethereum/forks/amsterdam/fork.py:1106–1113` at
the pin. -/
private def collectWithdrawals {m : Type → Type} [Monad m] (scale : WithdrawalScale)
    (withdrawals : Array Withdrawal) : STFSpec.State.StateM m (Array ByteArray) :=
  withdrawals.foldlM (creditWithdrawal scale) #[]

/-- `collectWithdrawals` is the list fold of `creditWithdrawal` over the withdrawals. -/
private theorem collectWithdrawals_list {m : Type → Type} [Monad m] (scale : WithdrawalScale)
    (withdrawals : Array Withdrawal) :
    collectWithdrawals (m := m) scale withdrawals =
      withdrawals.toList.foldlM (creditWithdrawal scale) #[] :=
  Array.foldlM_toList.symm

/-- Use one fresh transaction for the ordered credits. A State error routes through
`ofStateError` before any BAL work. Otherwise update the BAL at the index already set in
`builder`. A BAL error routes through `ofBalUpdateError`, and success incorporates the
observed transaction. The caller stores the encoded values as `BlockOutput.withdrawalValues`,
which `collectCommitments` keys by position (R-TRIE).
EELS `src/ethereum/forks/amsterdam/fork.py:1096–1115` and
`src/ethereum/forks/amsterdam/state_tracker.py:804–858` at the pin. -/
private def applyWithdrawalBatch {m : Type → Type} [Monad m] (scale : WithdrawalScale)
    (withdrawals : Array Withdrawal) (block : BlockState m) (builder : BalBuilder) :
    BlockM m (Array ByteArray × BlockState m × BalBuilder) :=
  ExceptT.mk (ExceptT.mk do
    match ← ((collectWithdrawals scale withdrawals).run (TxState.new block)).run with
    | .error fault => pure (.ok (.error (BlockError.ofStateError fault)))
    | .ok (encoded, tx) =>
      match ← updateBuilderFromTx builder tx with
      | .error fault => pure (.ok (.error (BlockError.ofBalUpdateError fault)))
      | .ok (nextBuilder, observed) =>
        pure (.ok (.ok (encoded, (incorporateTxIntoBlock observed).1, nextBuilder))))

/-- Forward the first reached State or BAL error and incorporate only the
successful BAL result. -/
private theorem applyWithdrawalBatch_run {m : Type → Type} [Monad m] (scale : WithdrawalScale)
    (withdrawals : Array Withdrawal) (block : BlockState m) (builder : BalBuilder) :
    (applyWithdrawalBatch scale withdrawals block builder).run.run =
      (do
        match ← ((collectWithdrawals scale withdrawals).run (TxState.new block)).run with
        | .error fault => pure (.ok (.error (BlockError.ofStateError fault)))
        | .ok (encoded, tx) =>
          match ← updateBuilderFromTx builder tx with
          | .error fault => pure (.ok (.error (BlockError.ofBalUpdateError fault)))
          | .ok (nextBuilder, observed) =>
            pure (.ok (.ok (encoded, (incorporateTxIntoBlock observed).1, nextBuilder)))) := rfl

/-- Append the configured request tag and complete body when the body is nonempty.
EELS `src/ethereum/forks/amsterdam/fork.py:872–874,882–920`. -/
private def appendExecutionRequest {m : Type → Type} (acc : BlockAcc m) (tag : UInt8)
    (bytes : ByteArray) : BlockAcc m :=
  if bytes.isEmpty then acc
  else ({ acc.1 with requests := acc.1.requests.push (⟨#[tag]⟩ ++ bytes) }, acc.2)

/-- A checked system call from the reached accumulator to a target with the given data. -/
private abbrev CheckedRequestCall (m : Type → Type) :=
  BlockAcc m → Address → ByteArray → BlockM m (TransactionOutput × BlockAcc m)

/-- Call the checked system transaction and append its nonempty returned bytes.
The next stage uses the reached accumulator.
EELS `src/ethereum/forks/amsterdam/fork.py:875–920` at the pin. -/
private def runRequestContract {m : Type → Type} [Monad m] (runChecked : CheckedRequestCall m)
    (acc : BlockAcc m) (address : Address) (tag : UInt8) : BlockM m (BlockAcc m) := do
  let (result, reached) ← runChecked acc address ByteArray.empty
  return appendExecutionRequest reached tag result.returnData.toByteArray

/-- Scan deposits first, then process the four checked request contracts in
Amsterdam order. Use the supplied tags for the forwarded results.
EELS `src/ethereum/forks/amsterdam/fork.py:855–920`. -/
private def processRequestsWith {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (acc : BlockAcc m) (receipts : ProducedReceiptValues acc.1.receiptValues)
    (runChecked : CheckedRequestCall m) : BlockM m (BlockAcc m) :=
  match parseDepositRequests cfg acc.1 receipts with
  | .error error => throw error
  | .ok depositData => do
    let withDeposits := appendExecutionRequest acc cfg.requestTags.deposit depositData
    let withdrawal ← runRequestContract runChecked withDeposits
      cfg.system.withdrawalRequests cfg.requestTags.withdrawal
    let consolidation ← runRequestContract runChecked withdrawal
      cfg.system.consolidationRequests cfg.requestTags.consolidation
    let builderDeposit ← runRequestContract runChecked consolidation
      cfg.system.builderDeposits cfg.requestTags.builderDeposit
    runRequestContract runChecked builderDeposit cfg.system.builderExits
      cfg.requestTags.builderExit

/-- Use the checked system transaction action for all four configured request contracts.
The caller supplies the checked runner and the certificate for the reached receipt array. -/
private def processGeneralPurposeRequestsThrough {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) (acc : BlockAcc m)
    (receipts : ProducedReceiptValues acc.1.receiptValues)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    BlockM m (BlockAcc m) :=
  processRequestsWith cfg acc receipts fun reached address data ↦
    processCheckedSystemTransaction cfg env reached address data execute

/-- A reached deposit error ends the request stage before any system action. -/
private theorem processRequestsWith_depositError {m : Type → Type} [Monad m]
    (cfg : BlockConfig m)
    (acc : BlockAcc m) (receipts : ProducedReceiptValues acc.1.receiptValues)
    (runChecked : CheckedRequestCall m) (error : BlockError)
    (rejected : parseDepositRequests cfg acc.1 receipts = .error error) :
    processRequestsWith cfg acc receipts runChecked = throw error := by
  rw [processRequestsWith, rejected]

/-- On deposit success, process the four supplied calls on the successively
reached accumulators after appending the deposit group when it is nonempty. -/
private theorem processRequestsWith_deposits {m : Type → Type} [Monad m]
    (cfg : BlockConfig m)
    (acc : BlockAcc m) (receipts : ProducedReceiptValues acc.1.receiptValues)
    (runChecked : CheckedRequestCall m) (bytes : ByteArray)
    (accepted : parseDepositRequests cfg acc.1 receipts = .ok bytes) :
    processRequestsWith cfg acc receipts runChecked = (do
      let start := appendExecutionRequest acc cfg.requestTags.deposit bytes
      let first ← runRequestContract runChecked start cfg.system.withdrawalRequests
        cfg.requestTags.withdrawal
      let second ← runRequestContract runChecked first cfg.system.consolidationRequests
        cfg.requestTags.consolidation
      let third ← runRequestContract runChecked second cfg.system.builderDeposits
        cfg.requestTags.builderDeposit
      runRequestContract runChecked third cfg.system.builderExits
        cfg.requestTags.builderExit) := by
  rw [processRequestsWith, accepted]

/-- Install the final access index, process withdrawals and requests in order,
then materialize and validate the reached BAL. The request action receives the
same certified receipt array. EELS `src/ethereum/forks/amsterdam/fork.py:830–850`. -/
private def finishBodyWith {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (acc : BlockAcc m)
    (receipts : ProducedReceiptValues acc.1.receiptValues)
    (scale : WithdrawalScale) (withdrawals : Array Withdrawal)
    (count : Nat) (_indexFits : count + 1 < 2 ^ 32)
    (positive : 0 < cfg.gas.blockAccessListItem)
    (runRequests : (reached : BlockAcc m) → ProducedReceiptValues reached.1.receiptValues →
      BlockM m (BlockAcc m)) : BlockM m (BlockAcc m) := do
  let builder := acc.2.2.setIndex (U32.ofNat (count + 1))
  let (values, state, reachedBuilder) ← applyWithdrawalBatch scale withdrawals acc.2.1 builder
  let withWithdrawals : BlockAcc m :=
    ({ acc.1 with withdrawalValues := values }, state, reachedBuilder)
  let reached ← runRequests withWithdrawals receipts
  let bal := buildBlockAccessList reached.2.2 reached.2.1
  match validateBlockAccessListGasLimit bal env.blockGasLimit cfg.gas.blockAccessListItem
      positive with
  | .error problem => throw problem
  | .ok () => pure ({ reached.1 with blockAccessList := bal }, reached.2)

/-- Use the configured certified request stage and its checked system runner
for the body suffix. The caller supplies the reached post-transaction
accumulator and proof of its receipt values. -/
private def finishBodyThrough {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (acc : BlockAcc m)
    (receipts : ProducedReceiptValues acc.1.receiptValues)
    (scale : WithdrawalScale) (withdrawals : Array Withdrawal) (count : Nat)
    (indexFits : count + 1 < 2 ^ 32) (positive : 0 < cfg.gas.blockAccessListItem)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    BlockM m (BlockAcc m) :=
  finishBodyWith cfg env acc receipts scale withdrawals count indexFits positive
    fun reached evidence ↦
      processGeneralPurposeRequestsThrough cfg env reached evidence execute

/-- A body accumulator with the Q144 produced-receipt certificate for its receipt values. -/
private abbrev ReceiptAccumulator (m : Type → Type) :=
  { acc : BlockAcc m // ProducedReceiptValues acc.1.receiptValues }

/-- A registered receipt accumulator together with the chain-ID admission of its transaction. -/
private abbrev AdmittedReceipt (m : Type → Type) (expected : U64) (index : Nat)
    (tx : Transaction) :=
  { _ready : ReceiptAccumulator m // admitTransactionChainId expected index tx = .ok () }

/-- Prepare one indexed receipt-accumulator entry. A failed chain-ID check returns
its original error. Success retains the receipt certificate and supplies the chain-ID
equation to the transaction continuation. EELS `src/ethereum/forks/amsterdam/fork.py:1034–1049`. -/
private def prepareIndexedReceiptTransaction {m : Type → Type} (expected : U64)
    (acc : ReceiptAccumulator m) (tx : Transaction) (index : Nat) (fits : index + 1 < 2 ^ 32) :
    Except BlockError (AdmittedReceipt m expected index tx) :=
  match prepared : prepareIndexedTransaction expected acc.val tx index fits with
  | .error problem => .error problem
  | .ok registered =>
    have admitted := (prepareIndexedTransaction_ok expected acc.val tx index fits).mp prepared
    let ready : ReceiptAccumulator m := ⟨registered, by
      rw [← admitted.2, (registerTransaction_eq acc.val tx index fits).2]
      exact acc.property⟩
    .ok ⟨ready, admitted.1⟩

/-- Erase the two proofs to recover the complete indexed preparation result. -/
private theorem prepareIndexedReceiptTransaction_project {m : Type → Type} (expected : U64)
    (acc : ReceiptAccumulator m) (tx : Transaction) (index : Nat) (fits : index + 1 < 2 ^ 32) :
    (prepareIndexedReceiptTransaction expected acc tx index fits).map (fun ready ↦ ready.val.val) =
      prepareIndexedTransaction expected acc.val tx index fits := by
  unfold prepareIndexedReceiptTransaction
  split <;> first | rfl | rename_i prepared; exact prepared.symm

/-- The registered accumulator retains the entire ordered receipt array. -/
private theorem prepareIndexedReceiptTransaction_receipts {m : Type → Type} (expected : U64)
    (acc : ReceiptAccumulator m) (tx : Transaction) (index : Nat) (fits : index + 1 < 2 ^ 32)
    (ready : AdmittedReceipt m expected index tx)
    (prepared : prepareIndexedReceiptTransaction expected acc tx index fits = .ok ready) :
    ready.val.val.1.receiptValues = acc.val.1.receiptValues := by
  have projected := prepareIndexedReceiptTransaction_project expected acc tx index fits
  rw [prepared] at projected
  change Except.ok ready.val.val = prepareIndexedTransaction expected acc.val tx index fits
    at projected
  have registered :=
    (prepareIndexedTransaction_ok expected acc.val tx index fits).mp projected.symm
  rw [← registered.2, (registerTransaction_eq acc.val tx index fits).2]

/-- A receipt accumulator whose transaction array ends at the next scan index. -/
private abbrev IndexedReceipt (m : Type → Type) (index : Nat) :=
  { acc : ReceiptAccumulator m // acc.val.1.transactionValues.size = index }

/-- Complete an already registered transaction at its reached index. The processor
retains the registered transaction count and supplies the next receipt certificate. -/
private abbrev ProcessRegisteredReceipt (m : Type → Type) (expected : U64) :=
  ∀ (index : Nat) (tx : Transaction), IndexedReceipt m (index + 1) →
    admitTransactionChainId expected index tx = .ok () → BlockM m (IndexedReceipt m (index + 1))

/-- A successful preparation extends the transaction array to the next dense position. -/
private theorem prepareIndexedReceiptTransaction_index {m : Type → Type} (expected : U64)
    (index : Nat) (acc : IndexedReceipt m index) (tx : Transaction) (fits : index + 1 < 2 ^ 32)
    (ready : AdmittedReceipt m expected index tx)
    (prepared : prepareIndexedReceiptTransaction expected acc.val tx index fits = .ok ready) :
    ready.val.val.1.transactionValues.size = index + 1 := by
  have projected := prepareIndexedReceiptTransaction_project expected acc.val tx index fits
  rw [prepared] at projected
  change Except.ok ready.val.val = prepareIndexedTransaction expected acc.val.val tx index fits
    at projected
  have registered :=
    (prepareIndexedTransaction_ok expected acc.val.val tx index fits).mp projected.symm
  rw [← registered.2, (registerTransaction_eq acc.val.val tx index fits).2]
  change (acc.val.val.1.transactionValues.push _).size = _
  rw [Array.size_push, acc.property]

/-- Run the indexed admission once and enter the paid continuation only on success. -/
private def processIndexedReceiptTransaction {m : Type → Type} [Monad m] (expected : U64)
    (process : ProcessRegisteredReceipt m expected) (index : Nat) (acc : IndexedReceipt m index)
    (tx : Transaction) (fits : index + 1 < 2 ^ 32) : BlockM m (IndexedReceipt m (index + 1)) :=
  match prepared : prepareIndexedReceiptTransaction expected acc.val tx index fits with
  | .error problem => throw problem
  | .ok ready =>
    process index tx
      ⟨ready.val, prepareIndexedReceiptTransaction_index expected index acc tx fits ready prepared⟩
      ready.property

/-- Decode only the next reached transaction. Its array position supplies the exact
access-list ordinal bound, and the certified result supplies the next dense position.
EELS `src/ethereum/forks/amsterdam/fork.py:827–828,1034–1049` at the pin. -/
private def foldIndexedReceiptTransactions {m : Type → Type} [Monad m]
    (transactions : Array BlockTx) (expected : U64) (finalFits : transactions.size + 1 < 2 ^ 32)
    (process : ProcessRegisteredReceipt m expected) (index : Nat)
    (inRange : index ≤ transactions.size) (acc : IndexedReceipt m index) :
    BlockM m (IndexedReceipt m transactions.size) :=
  if hasNext : index < transactions.size then
    match decodeTransaction transactions[index] with
    | .error problem => throw (.txDecode index problem)
    | .ok tx => do
      have fits : index + 1 < 2 ^ 32 := by omega
      let reached ← processIndexedReceiptTransaction expected process index acc tx fits
      foldIndexedReceiptTransactions transactions expected finalFits process (index + 1) hasNext
        reached
  else pure ⟨acc.val, acc.property.trans (Nat.le_antisymm inRange (Nat.le_of_not_gt hasNext))⟩
termination_by transactions.size - index

/-- Erase the dense index proof through the actual lazy scan, including any reached
decode, registration or continuation error. -/
private theorem foldIndexedReceiptTransactions_map {m : Type → Type} [Monad m] [LawfulMonad m]
    (transactions : Array BlockTx) (expected : U64) (finalFits : transactions.size + 1 < 2 ^ 32)
    (process : ProcessRegisteredReceipt m expected)
    (erased : ReceiptAccumulator m → Transaction → Nat → BlockM m (ReceiptAccumulator m))
    (agrees : ∀ (index : Nat) (acc : IndexedReceipt m index) (tx : Transaction)
      (fits : index + 1 < 2 ^ 32),
      Subtype.val <$> processIndexedReceiptTransaction expected process index acc tx fits =
        erased acc.val tx index)
    (index : Nat) (inRange : index ≤ transactions.size) (acc : IndexedReceipt m index) :
    Subtype.val <$>
        foldIndexedReceiptTransactions transactions expected finalFits process index inRange acc =
      foldBlockTransactions transactions erased index acc.val := by
  by_cases hasNext : index < transactions.size
  · rw [foldIndexedReceiptTransactions, foldBlockTransactions, dite_eq_left hasNext,
      dite_eq_left hasNext]
    cases decodeTransaction transactions[index] with
    | error problem =>
      change Subtype.val <$>
          (throw (BlockError.txDecode index problem) : BlockM m (IndexedReceipt m _)) =
        (throw (BlockError.txDecode index problem) : BlockM m (ReceiptAccumulator m))
      apply ExceptT.ext
      simp only [ExceptT.run_map, ExceptT.run_throw, map_pure, Except.map]
    | ok tx =>
      dsimp only
      have fits : index + 1 < 2 ^ 32 := by omega
      rw [map_bind, ← agrees index acc tx fits, bind_map_left]
      congr 1
      funext reached
      exact foldIndexedReceiptTransactions_map transactions expected finalFits process erased
        agrees (index + 1) hasNext reached
  · rw [foldIndexedReceiptTransactions, foldBlockTransactions, dite_eq_right hasNext,
      dite_eq_right hasNext, map_pure]
termination_by transactions.size - index

/-- Run an unchecked system call and carry the unchanged receipt certificate. -/
private def processReceiptSystemTransaction {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (acc : ReceiptAccumulator m) (target : Address) (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    BlockM m (TransactionOutput × ReceiptAccumulator m) :=
  processUncheckedSystemTransactionWith cfg env acc.val target data execute
    fun output state builder ↦ (output, ⟨(acc.val.1, state, builder), acc.property⟩)

/-- Erasing the certificate from the certified system call gives
`processUncheckedSystemTransaction` on the underlying accumulator. -/
private theorem processReceiptSystemTransaction_map {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) (acc : ReceiptAccumulator m)
    (target : Address) (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    (fun result ↦ (result.1, result.2.val)) <$>
        processReceiptSystemTransaction cfg env acc target data execute =
      processUncheckedSystemTransaction cfg env acc.val target data execute := by
  apply ExceptT.ext
  apply ExceptT.ext
  simp only [processReceiptSystemTransaction, processUncheckedSystemTransaction,
    processUncheckedSystemTransactionWith, ExceptT.run_map, ExceptT.run_mk, map_bind]
  congr 1
  funext result
  rcases result with internal | ⟨fault | ⟨⟨output, paid⟩, reached⟩⟩
  · simp only [map_pure, Except.map]
  · simp only [map_pure, Except.map]
  · simp only [map_bind]
    congr 1
    funext updated
    rcases updated with fault | ⟨builder, observed⟩ <;> simp only [map_pure, Except.map]

/-- Erasing the receipt proof gives the same complete body prefix when the
supplied transaction actions agree on their projected accumulators. -/
private theorem receiptBodyPrefix_map {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) (acc : ReceiptAccumulator m)
    (transactions : Array BlockTx)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m)))
    (process : ReceiptAccumulator m → Transaction → Nat → BlockM m (ReceiptAccumulator m))
    (erased : BlockAcc m → Transaction → Nat → BlockM m (BlockAcc m))
    (agrees : ∀ current tx index, Subtype.val <$> process current tx index =
      erased current.val tx index) :
    Subtype.val <$> applyBodyPrefix cfg.system env transactions acc
        (fun current target data ↦
          processReceiptSystemTransaction cfg env current target data execute)
        process =
      applyBodyPrefix cfg.system env transactions acc.val
        (fun current target data ↦
          processUncheckedSystemTransaction cfg env current target data execute)
        erased := by
  unfold applyBodyPrefix
  rw [map_bind, ← runBodySystemPrelude_map cfg.system env Subtype.val
    (agrees := fun current target data ↦
      processReceiptSystemTransaction_map cfg env current target data execute), bind_map_left]
  congr 1
  funext reached
  exact foldBlockTransactions_map transactions Subtype.val process erased agrees 0 reached

/-- Run the system prelude, then decode and process the transactions in order.
The supplied transaction processor carries the receipt certificate at each success.
Use the reached certificate to complete the withdrawals, requests and BAL.
EELS `src/ethereum/forks/amsterdam/fork.py:815–850` at the pin. -/
private def applyReceiptBodyThrough {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (acc : ReceiptAccumulator m)
    (transactions : Array BlockTx) (scale : WithdrawalScale) (withdrawals : Array Withdrawal)
    (indexFits : transactions.size + 1 < 2 ^ 32) (positive : 0 < cfg.gas.blockAccessListItem)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m)))
    (process : ReceiptAccumulator m → Transaction → Nat → BlockM m (ReceiptAccumulator m)) :
    BlockM m (BlockAcc m) := do
  let reached ← applyBodyPrefix cfg.system env transactions acc
    (fun current target data ↦ processReceiptSystemTransaction cfg env current target data execute)
    process
  finishBodyThrough cfg env reached.val reached.property scale withdrawals transactions.size
    indexFits positive execute

/-- The system prelude preserves the transaction-array position as well as the
receipt certificate. -/
private def processIndexedReceiptSystemTransaction {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) {index : Nat} (acc : IndexedReceipt m index)
    (target : Address) (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    BlockM m (TransactionOutput × IndexedReceipt m index) :=
  processUncheckedSystemTransactionWith cfg env acc.val.val target data execute
    fun output state builder ↦
      (output, ⟨⟨(acc.val.val.1, state, builder), acc.val.property⟩, acc.property⟩)

/-- Erasing the position proof recovers the existing system-call result. -/
private theorem processIndexedReceiptSystemTransaction_map {m : Type → Type} [Monad m]
    [LawfulMonad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) {index : Nat} (acc : IndexedReceipt m index)
    (target : Address) (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    (fun result ↦ (result.1, result.2.val)) <$>
        processIndexedReceiptSystemTransaction cfg env acc target data execute =
      processReceiptSystemTransaction cfg env acc.val target data execute := by
  apply ExceptT.ext
  apply ExceptT.ext
  simp only [processIndexedReceiptSystemTransaction, processReceiptSystemTransaction,
    processUncheckedSystemTransactionWith, ExceptT.run_map, ExceptT.run_mk, map_bind]
  congr 1
  funext result
  rcases result with internal | ⟨fault | ⟨⟨output, paid⟩, reached⟩⟩
  · simp only [map_pure, Except.map]
  · simp only [map_pure, Except.map]
  · simp only [map_bind]
    congr 1
    funext updated
    rcases updated with fault | ⟨builder, observed⟩ <;> simp only [map_pure, Except.map]

/-- Run the system prelude and then the paid scan from index zero. Each reached
registration extends the dense array before the continuation. -/
private def indexedReceiptBodyPrefix {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (acc : IndexedReceipt m 0)
    (transactions : Array BlockTx) (indexFits : transactions.size + 1 < 2 ^ 32)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m)))
    (process : ProcessRegisteredReceipt m env.chainId) :
    BlockM m (IndexedReceipt m transactions.size) := do
  let reached ← runBodySystemPrelude cfg.system env acc
    (fun current target data ↦
      processIndexedReceiptSystemTransaction cfg env current target data execute)
  foldIndexedReceiptTransactions transactions env.chainId indexFits process 0 (Nat.zero_le _)
    reached

/-- Project to the existing body prefix when the supplied transaction action agrees
with the certified registration and its continuation. -/
private theorem indexedReceiptBodyPrefix_map {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) (acc : IndexedReceipt m 0)
    (transactions : Array BlockTx) (indexFits : transactions.size + 1 < 2 ^ 32)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m)))
    (process : ProcessRegisteredReceipt m env.chainId)
    (erased : ReceiptAccumulator m → Transaction → Nat → BlockM m (ReceiptAccumulator m))
    (agrees : ∀ (index : Nat) (current : IndexedReceipt m index) (tx : Transaction)
      (fits : index + 1 < 2 ^ 32),
      Subtype.val <$> processIndexedReceiptTransaction env.chainId process index current tx fits =
        erased current.val tx index) :
    Subtype.val <$> indexedReceiptBodyPrefix cfg env acc transactions indexFits execute process =
      applyBodyPrefix cfg.system env transactions acc.val
        (fun current target data ↦
          processReceiptSystemTransaction cfg env current target data execute)
        erased := by
  unfold indexedReceiptBodyPrefix applyBodyPrefix
  rw [map_bind, ← runBodySystemPrelude_map cfg.system env Subtype.val
    (agrees := fun current target data ↦
      processIndexedReceiptSystemTransaction_map cfg env current target data execute),
    bind_map_left]
  congr 1
  funext reached
  exact foldIndexedReceiptTransactions_map transactions env.chainId indexFits process erased
    agrees 0 (Nat.zero_le _) reached

/-- Process the indexed transactions and pass their certified receipts to the
existing withdrawal, request and BAL stages. EELS
`src/ethereum/forks/amsterdam/fork.py:815–850` at the pin. -/
private def applyIndexedReceiptBodyThrough {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (acc : IndexedReceipt m 0)
    (transactions : Array BlockTx) (scale : WithdrawalScale) (withdrawals : Array Withdrawal)
    (indexFits : transactions.size + 1 < 2 ^ 32) (positive : 0 < cfg.gas.blockAccessListItem)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m)))
    (process : ProcessRegisteredReceipt m env.chainId) : BlockM m (BlockAcc m) := do
  let reached ← indexedReceiptBodyPrefix cfg env acc transactions indexFits execute process
  finishBodyThrough cfg env reached.val.val reached.val.property scale withdrawals
    transactions.size indexFits positive execute

/-- Erasing the dense position recovers the existing receipt-certified body when the
supplied transaction actions agree after projection. -/
private theorem applyIndexedReceiptBodyThrough_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) (acc : IndexedReceipt m 0)
    (transactions : Array BlockTx) (scale : WithdrawalScale) (withdrawals : Array Withdrawal)
    (indexFits : transactions.size + 1 < 2 ^ 32) (positive : 0 < cfg.gas.blockAccessListItem)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet →
      VmWorld m → m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m)))
    (process : ProcessRegisteredReceipt m env.chainId)
    (erased : ReceiptAccumulator m → Transaction → Nat → BlockM m (ReceiptAccumulator m))
    (agrees : ∀ (index : Nat) (current : IndexedReceipt m index) (tx : Transaction)
      (fits : index + 1 < 2 ^ 32),
      Subtype.val <$> processIndexedReceiptTransaction env.chainId process index current tx fits =
        erased current.val tx index) :
    applyIndexedReceiptBodyThrough cfg env acc transactions scale withdrawals indexFits positive
        execute process =
      applyReceiptBodyThrough cfg env acc.val transactions scale withdrawals indexFits positive
        execute erased := by
  unfold applyIndexedReceiptBodyThrough applyReceiptBodyThrough
  rw [← indexedReceiptBodyPrefix_map cfg env acc transactions indexFits execute process erased
    agrees, bind_map_left]

section

open STFSpec.Base STFSpec.Codec STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

/-- The upfront execution debit bounds both fee products of the settled gas, so the refund to
the payer and the priority fee to the coinbase fit in U256. -/
private theorem settledFeeWidths (txGas floor gasLeft stateLeft price : Nat)
    (refund : U256) (signedState : Int) (payerBalance : U256)
    (returned : gasLeft + stateLeft ≤ txGas)
    (stateFits : signedState.toNat ≤ txGas - gasLeft - stateLeft)
    (floorFits : floor ≤ txGas) (paidUpfront : txGas * price ≤ payerBalance.toNat)
    (base : Nat) :
    let settlement := settleTransactionGas txGas floor gasLeft stateLeft refund signedState
      returned stateFits floorFits
    settlement.gasLeft * price < 2 ^ 256 ∧
      settlement.gasUsed * (price - base) < 2 ^ 256 := by
  have gasUsed :=
    settleTransactionGas_gasUsed_le txGas floor gasLeft stateLeft refund signedState
      returned stateFits floorFits
  have gasLeftBound :
      (settleTransactionGas txGas floor gasLeft stateLeft refund signedState
        returned stateFits floorFits).gasLeft ≤ txGas := by
    rw [settleTransactionGas_eq]
    exact Nat.sub_le _ _
  have productFits := Nat.lt_of_le_of_lt paidUpfront payerBalance.toNat_lt
  exact ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ gasLeftBound) productFits,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul gasUsed (Nat.sub_le _ _)) productFits⟩

/-- Credit the unused gas refund to the payer, then the priority fee to the coinbase. The
width premises certify both U256 conversions. -/
private def disburseSettledFees {m : Type → Type} [Monad m]
    (payer coinbase : Address) (settlement : TransactionGasSettlement) (price base : Nat)
    (_baseFits : base ≤ price) (_refundFits : settlement.gasLeft * price < 2 ^ 256)
    (_priorityFits : settlement.gasUsed * (price - base) < 2 ^ 256) : StateM m Unit := do
  createEther payer (U256.ofNat (settlement.gasLeft * price))
  createEther coinbase (U256.ofNat (settlement.gasUsed * (price - base)))

/-- Append the receipt trie value and the transaction logs to the block output. -/
private def appendReceiptAndLogs (out : BlockOutput) (receipt : EncodedReceipt)
    (logs : LogRope) : BlockOutput :=
  let wire := EncodedReceipt.trieValue.encode (some receipt)
  { out with
    receiptValues := out.receiptValues.push wire
    blockLogs := out.blockLogs.append logs }

/-- Add the settled execution, state, blob and cumulative gas to the block counters. -/
private def recordSettledGas (out : BlockOutput) (settlement : TransactionGasSettlement)
    (blobGas : U64) (_fits : out.blobGasUsed.toNat + blobGas.toNat < 2 ^ 64) : BlockOutput :=
  { out with
    blockGasUsed := out.blockGasUsed + settlement.executionGasUsed
    blockStateGasUsed := out.blockStateGasUsed + settlement.stateGasUsed
    blobGasUsed := U64.ofNat (out.blobGasUsed.toNat + blobGas.toNat)
    cumulativeGasUsed := out.cumulativeGasUsed + settlement.gasUsed }

/-- Settle the gas of a transaction output with the gas limit and calldata floor of its
context. -/
private def settleOutput (context : TransactionEnvironment) (output : TransactionOutput)
    (returned : output.gasLeft + output.stateGasLeft ≤ context.gasLimit)
    (stateFits :
      output.stateGasUsed.toNat ≤ context.gasLimit - output.gasLeft - output.stateGasLeft)
    (floorFits : context.calldataFloor ≤ context.gasLimit) : TransactionGasSettlement :=
  settleTransactionGas context.gasLimit context.calldataFloor output.gasLeft output.stateGasLeft
    (U256.ofNat output.refundCounter) output.stateGasUsed returned stateFits floorFits

/-- The caller's bounds that make settlement of `output` total. -/
private structure SettlementBounds (env : BlockEnvironment) (context : TransactionEnvironment)
    (output : TransactionOutput) where
  /-- The payer balance from which the upfront execution debit was taken. -/
  payerBalance : U256
  /-- The upfront execution debit fits in that balance. -/
  executionDebit : context.gasLimit * context.effectiveGasPrice ≤ payerBalance.toNat
  /-- The base fee does not exceed the effective gas price. -/
  baseFits : env.baseFeePerGas ≤ context.effectiveGasPrice
  /-- The refund counter fits in U256. -/
  refundFits : output.refundCounter < 2 ^ 256
  /-- The returned execution and state gas do not exceed the gas limit. -/
  returned : output.gasLeft + output.stateGasLeft ≤ context.gasLimit
  /-- The state gas used fits in the gas consumed. -/
  stateFits : output.stateGasUsed.toNat ≤ context.gasLimit - output.gasLeft - output.stateGasLeft
  /-- The calldata floor does not exceed the gas limit. -/
  floorFits : context.calldataFloor ≤ context.gasLimit

/-- Carry the exact receipt and its wire-domain premise in a proof erased from
execution. The bloom traversal is the same one used by `makeReceipt`. -/
private def makeReceiptCertified {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : Transaction) (error : Option FrameError) (gas : Nat) (logs : Array Log)
    (fits : ∀ bloom : Bloom,
      Rlp.Encodable (RlpEncode.toRlp (⟨error.isNone, gas, bloom, logs⟩ : Receipt))) :
    m { value : EncodedReceipt // ∃ receipt : Receipt,
      value = encodeReceipt tx receipt ∧ Rlp.Encodable (RlpEncode.toRlp receipt) } := do
  let bloom ← logsBloom logs
  pure ⟨encodeReceipt tx ⟨error.isNone, gas, bloom, logs⟩, ⟨_, rfl, fits bloom⟩⟩

/-- Dropping the certificate gives `makeReceipt`. -/
private theorem makeReceiptCertified_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m]
    (tx : Transaction) (error : Option FrameError) (gas : Nat) (logs : Array Log)
    (fits : ∀ bloom : Bloom,
      Rlp.Encodable (RlpEncode.toRlp (⟨error.isNone, gas, bloom, logs⟩ : Receipt))) :
    (do
      let certified ← makeReceiptCertified (m := m) tx error gas logs fits
      pure certified.val) = makeReceipt tx error gas logs := by
  simp only [makeReceiptCertified, makeReceipt, bind_assoc, pure_bind]

/-- Appending a certified receipt preserves the produced-receipt invariant. -/
private theorem producedReceiptValues_push (wires : Array ByteArray)
    (produced : ProducedReceiptValues wires)
    (tx : Transaction) (value : EncodedReceipt)
    (certified : ∃ receipt : Receipt,
      value = encodeReceipt tx receipt ∧ Rlp.Encodable (RlpEncode.toRlp receipt)) :
    ProducedReceiptValues (wires.push (EncodedReceipt.trieValue.encode (some value))) := by
  obtain ⟨receipts, ordered, priorFits⟩ := produced
  obtain ⟨receipt, rfl, fits⟩ := certified
  refine ⟨receipts ++ [(tx, receipt)], ?_, ?_⟩
  · rw [Array.toList_push, ordered, List.map_append]
    rfl
  · intro entry present
    rcases List.mem_append.mp present with prior | latest
    · exact priorFits entry prior
    · have h := List.mem_singleton.mp latest
      rwa [h]

/-- Complete the same ordered clears, BAL update and incorporation, carrying
proof about the already produced output across the state-only steps. -/
private def finishCertifiedTransactionWith {m : Type → Type} [Monad m] {α : Type}
    (acc : BlockAcc m) (ordered : List Address) (tx : TxState m)
    (complete : (reached : BlockAcc m) → reached.1 = acc.1 → α) : BlockM m α :=
  ExceptT.mk (ExceptT.mk do
    match ← ((ordered.forM clearAccountPreservingBalance : StateM m Unit).run tx).run with
    | .error fault => pure (.ok (.error (BlockError.ofStateError fault)))
    | .ok ((), cleared) =>
      match ← updateBuilderFromTx acc.2.2 cleared with
      | .error fault => pure (.ok (.error (BlockError.ofBalUpdateError fault)))
      | .ok (nextBuilder, observed) =>
        pure (.ok (.ok (complete (acc.1, (incorporateTxIntoBlock observed).1, nextBuilder) rfl))))

/-- Settle a transaction in source order: fee credits, gas counters, the receipt at the updated
cumulative gas, the receipt and log append, then the ordered clears, BAL update and
incorporation. A caller invariant `extra` established on the appended output is carried to
the result. EELS `src/ethereum/forks/amsterdam/fork.py:965–1001,1057–1093` at the pin. -/
private def settleTransactionTailCertifiedWith {m : Type → Type} [Monad m] [KeccakQuery m]
    {α : Type}
    (env : BlockEnvironment) (context : TransactionEnvironment) (output : TransactionOutput)
    (acc : BlockAcc m) (transaction : Transaction) (tx : TxState m)
    (bounds : SettlementBounds env context output) (blobGas : U64)
    (blobFits : acc.1.blobGasUsed.toNat + blobGas.toNat < 2 ^ 64) (ordered : List Address)
    (receiptProof : ProducedReceiptValues acc.1.receiptValues)
    (receiptFits : ∀ bloom : Bloom, Rlp.Encodable (RlpEncode.toRlp ({
      succeeded := output.error.isNone
      cumulativeGasUsed := acc.1.cumulativeGasUsed + (settleOutput context output
        bounds.returned bounds.stateFits bounds.floorFits).gasUsed
      bloom := bloom
      logs := output.logs.toList.toArray } : Receipt)))
    (extra : BlockOutput → Prop)
    (certify : ∀ receipt, extra (appendReceiptAndLogs (recordSettledGas acc.1
      (settleOutput context output bounds.returned bounds.stateFits bounds.floorFits)
      blobGas blobFits) receipt output.logs))
    (complete : (reached : BlockAcc m) → ProducedReceiptValues reached.1.receiptValues →
      extra reached.1 → α) : BlockM m α := do
  let settlement := settleOutput context output bounds.returned bounds.stateFits bounds.floorFits
  have fees := settledFeeWidths context.gasLimit context.calldataFloor output.gasLeft
    output.stateGasLeft context.effectiveGasPrice (U256.ofNat output.refundCounter)
    output.stateGasUsed bounds.payerBalance bounds.returned bounds.stateFits bounds.floorFits
    bounds.executionDebit env.baseFeePerGas
  let afterFees ← ExceptT.mk (ExceptT.mk do
    let action := disburseSettledFees (m := m) context.origin env.coinbase settlement
      context.effectiveGasPrice env.baseFeePerGas bounds.baseFits fees.1 fees.2
    match ← (action.run tx).run with
    | .error problem => pure (.ok (.error (BlockError.ofStateError problem)))
    | .ok ((), reached) => pure (.ok (.ok reached)))
  let counted := recordSettledGas acc.1 settlement blobGas blobFits
  let receipt ← ExceptT.lift (ExceptT.lift (makeReceiptCertified transaction output.error
    counted.cumulativeGasUsed output.logs.toList.toArray receiptFits))
  let recorded := appendReceiptAndLogs counted receipt.val output.logs
  have producer : ProducedReceiptValues recorded.receiptValues :=
    producedReceiptValues_push acc.1.receiptValues receiptProof transaction receipt.val
      receipt.property
  finishCertifiedTransactionWith (recorded, acc.2) ordered afterFees fun reached outputEq ↦
    complete reached (by simpa only [outputEq] using producer)
      (by simpa only [outputEq] using certify receipt.val)

/-- Settle a transaction and return the reached accumulator with its produced-receipt
invariant. -/
private def settleTransactionTailCertified {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : BlockEnvironment) (context : TransactionEnvironment) (output : TransactionOutput)
    (acc : BlockAcc m) (transaction : Transaction) (tx : TxState m)
    (bounds : SettlementBounds env context output) (blobGas : U64)
    (blobFits : acc.1.blobGasUsed.toNat + blobGas.toNat < 2 ^ 64) (ordered : List Address)
    (receiptProof : ProducedReceiptValues acc.1.receiptValues)
    (receiptFits : ∀ bloom : Bloom, Rlp.Encodable (RlpEncode.toRlp ({
      succeeded := output.error.isNone
      cumulativeGasUsed := acc.1.cumulativeGasUsed + (settleOutput context output
        bounds.returned bounds.stateFits bounds.floorFits).gasUsed
      bloom := bloom
      logs := output.logs.toList.toArray } : Receipt))) :
    BlockM m { reached : BlockAcc m // ProducedReceiptValues reached.1.receiptValues } :=
  settleTransactionTailCertifiedWith env context output acc transaction tx bounds blobGas blobFits
    ordered receiptProof receiptFits (fun _ ↦ True) (fun _ ↦ trivial)
    (fun reached produced _ ↦ ⟨reached, produced⟩)

/-- Carry the dense transaction ordinal through receipt production and incorporation. -/
private def settleIndexed {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : BlockEnvironment) (context : TransactionEnvironment) (output : TransactionOutput)
    (index : Nat) (acc : IndexedReceipt m index) (transaction : Transaction) (tx : TxState m)
    (bounds : SettlementBounds env context output) (blobGas : U64)
    (blobFits : acc.val.val.1.blobGasUsed.toNat + blobGas.toNat < 2 ^ 64) (ordered : List Address)
    (receiptFits : ∀ bloom : Bloom, Rlp.Encodable (RlpEncode.toRlp ({
      succeeded := output.error.isNone
      cumulativeGasUsed := acc.val.val.1.cumulativeGasUsed + (settleOutput context output
        (SettlementBounds.returned bounds) (SettlementBounds.stateFits bounds)
        (SettlementBounds.floorFits bounds)).gasUsed
      bloom := bloom
      logs := output.logs.toList.toArray } : Receipt))) : BlockM m (IndexedReceipt m index) :=
  settleTransactionTailCertifiedWith env context output acc.val.val transaction tx bounds blobGas
    blobFits ordered acc.val.property receiptFits
    (fun reached ↦ reached.transactionValues.size = index) (fun _ ↦ acc.property)
    (fun reached produced dense ↦ ⟨⟨reached, produced⟩, dense⟩)

/-- Dropping the ordinal gives the unindexed certified settlement. -/
private theorem settleIndexed_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m]
    (env : BlockEnvironment) (context : TransactionEnvironment) (output : TransactionOutput)
    (index : Nat) (acc : IndexedReceipt m index) (transaction : Transaction) (tx : TxState m)
    (bounds : SettlementBounds env context output) (blobGas : U64)
    (blobFits : acc.val.val.1.blobGasUsed.toNat + blobGas.toNat < 2 ^ 64) (ordered : List Address)
    (receiptFits : ∀ bloom : Bloom, Rlp.Encodable (RlpEncode.toRlp ({
      succeeded := output.error.isNone
      cumulativeGasUsed := acc.val.val.1.cumulativeGasUsed + (settleOutput context output
        (SettlementBounds.returned bounds) (SettlementBounds.stateFits bounds)
        (SettlementBounds.floorFits bounds)).gasUsed
      bloom := bloom
      logs := output.logs.toList.toArray } : Receipt))) :
    (do
      let outcome ← (settleIndexed env context output index acc transaction tx bounds blobGas
        blobFits ordered receiptFits).run.run
      pure (outcome.map (Except.map Subtype.val))) =
      (settleTransactionTailCertified env context output acc.val.val transaction tx bounds blobGas
        blobFits ordered acc.val.property receiptFits).run.run := by
  unfold settleIndexed
  unfold settleTransactionTailCertified
  unfold settleTransactionTailCertifiedWith
  simp only [ExceptT.run_bind, ExceptT.run_mk, ExceptT.run_lift, bind_assoc, map_eq_pure_bind]
  congr 1
  funext fees
  cases fees with
  | error problem => simp only [ExceptT.run_pure, pure_bind, Except.map]
  | ok pair =>
    rcases pair with ⟨⟨⟩, reached⟩
    simp only [pure_bind, ExceptT.run_bind, ExceptT.run_lift, bind_assoc, map_eq_pure_bind]
    congr 1
    funext receipt
    unfold finishCertifiedTransactionWith
    simp only [ExceptT.run_mk, bind_assoc]
    congr 1
    funext clears
    cases clears with
    | error problem => simp only [pure_bind, Except.map]
    | ok pair =>
      rcases pair with ⟨returned, cleared⟩
      cases returned
      simp only [bind_assoc]
      congr 1
      funext bal
      cases bal <;> simp only [pure_bind, Except.map]

end

/-- The selected final access index represents the exact successor ordinal. -/
private theorem finalBodyIndex_exact (count : Nat) (fits : count + 1 < 2 ^ 32) :
    (U32.ofNat (count + 1)).toNat = count + 1 :=
  U32.toNat_ofNat_of_lt fits

/-- The signature scalars `r` and `s` of any transaction variant. -/
private def senderScalars : Transaction → U256 × U256
  | .legacy tx => (tx.r, tx.s)
  | .accessList tx => (tx.r, tx.s)
  | .feeMarket tx => (tx.r, tx.s)
  | .blob tx => (tx.r, tx.s)
  | .setCode tx => (tx.r, tx.s)

/-- Accept a typed `yParity` of 0 or 1 with its signing action, or reject it before any
hash query. -/
private def typedSenderSigning {m : Type → Type} (parity : U256)
    (signing : Unit → m Hash32) : Option (Bool × m Hash32) :=
  if parity.toNat == 0 then some (false, signing ())
  else if parity.toNat == 1 then some (true, signing ())
  else none

/-- Select the recovery parity and signing action for the admitted chain. A protected
legacy signature signs with `expected`, which `admittedProtectedLegacyChain` relates to
`v`. -/
private def selectAdmittedSigning {m : Type → Type} [Monad m] [STFSpec.Hash.KeccakQuery m]
    (expected : U64) (index : Nat) (tx : Transaction)
    (_chain : admitTransactionChainId expected index tx = .ok ()) : Option (Bool × m Hash32) :=
  match tx with
  | .legacy legacy =>
    let v := legacy.v.toNat
    if v == 27 || v == 28 then some (v - 27 == 1, signingHashPre155 legacy)
    else some ((v - 35) &&& 1 == 1, signingHash155 legacy expected)
  | .accessList tx => typedSenderSigning tx.yParity (fun () => signingHash2930 tx)
  | .feeMarket tx => typedSenderSigning tx.yParity (fun () => signingHash1559 tx)
  | .blob tx => typedSenderSigning tx.yParity (fun () => signingHash4844 tx)
  | .setCode tx => typedSenderSigning tx.yParity (fun () => signingHash7702 tx)

/-- Admission identifies the legacy signing chain for a protected signature. -/
private theorem admittedProtectedLegacyChain (expected : U64) (index : Nat)
    (tx : LegacyTransaction)
    (not27 : tx.v.toNat ≠ 27) (not28 : tx.v.toNat ≠ 28)
    (admitted : admitTransactionChainId expected index (.legacy tx) = .ok ()) :
    35 ≤ tx.v.toNat ∧ expected.toNat = (tx.v.toNat - 35) / 2 := by
  have flag : (tx.v.toNat == 27 || tx.v.toNat == 28) = false := by simp [not27, not28]
  have width : 35 ≤ tx.v.toNat := by
    apply Nat.le_of_not_gt
    intro short
    simp [admitTransactionChainId, transactionChainIdAt, flag, short, Bind.bind, Except.bind]
      at admitted
  have notShort := Nat.not_lt_of_ge width
  unfold admitTransactionChainId transactionChainIdAt at admitted
  simp only [flag, Bool.false_eq_true, ite_false, notShort] at admitted
  cases converted : U64.ofNat? ((tx.v.toNat - 35) >>> 1) with
  | none =>
    rw [converted] at admitted
    cases admitted
  | some actual =>
    rw [converted] at admitted
    by_cases same : actual = expected
    · subst actual
      have selected := ((U64.ofNat?_eq_some_iff _ _).mp converted).2
      exact ⟨width, by simpa [Nat.shiftRight_eq_div_pow] using selected⟩
    · simp [Bind.bind, Except.bind, same] at admitted

/-- Recover the sender on the chain-ID domain admitted by the block entry.
EELS `src/ethereum/forks/amsterdam/transactions.py:878–939` at the pin. -/
private def recoverAdmittedSender {m : Type → Type} [Monad m] [STFSpec.Hash.KeccakQuery m]
    (expected : U64) (index : Nat) (tx : Transaction)
    (chain : admitTransactionChainId expected index tx = .ok ()) :
    m (Except BlockError Address) := do
  let (r, s) := senderScalars tx
  let rejected := BlockError.invalidTransaction index .invalidSignature
  if r.toNat = 0 ∨ STFSpec.Field.Secp256k1.n ≤ r.toNat then return .error rejected
  if s.toNat = 0 ∨ STFSpec.Field.Secp256k1.n / 2 < s.toNat then return .error rejected
  match selectAdmittedSigning (m := m) expected index tx chain with
  | none => pure (.error rejected)
  | some (odd, signing) =>
    let digest ← signing
    match STFSpec.Curve.Secp256k1.recover r s odd digest with
    | .error _ => pure (.error rejected)
    | .ok key =>
      let hashed ← STFSpec.Hash.KeccakQuery.keccak key.toBytes.toByteArray
      pure (.ok (Address.ofNat hashed.toNat))

/-- The whole recovery action, one check at a time. -/
private theorem recoverAdmittedSender_eq {m : Type → Type} [Monad m] [STFSpec.Hash.KeccakQuery m]
    (expected : U64) (index : Nat) (tx : Transaction)
    (chain : admitTransactionChainId expected index tx = .ok ()) :
    recoverAdmittedSender (m := m) expected index tx chain =
      (let (r, s) := senderScalars tx
      let rejected := BlockError.invalidTransaction index .invalidSignature
      if r.toNat = 0 ∨ STFSpec.Field.Secp256k1.n ≤ r.toNat then pure (.error rejected)
      else if s.toNat = 0 ∨ STFSpec.Field.Secp256k1.n / 2 < s.toNat then pure (.error rejected)
      else
        match selectAdmittedSigning (m := m) expected index tx chain with
        | none => pure (.error rejected)
        | some (odd, signing) => do
          let digest ← signing
          match STFSpec.Curve.Secp256k1.recover r s odd digest with
          | .error _ => pure (.error rejected)
          | .ok key =>
            let hashed ← STFSpec.Hash.KeccakQuery.keccak key.toBytes.toByteArray
            pure (.ok (Address.ofNat hashed.toNat))) := rfl

/-- The sender and intrinsic cost of an admitted static transaction. -/
private structure AcceptedIntrinsic {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (tx : Transaction) where
  sender : Address
  cost : IntrinsicGasCost
  admitted : validateTransaction cfg tx sender = .ok cost

/-- Pass a recovery error through, or check static admission for the recovered sender and
start the transaction state. A static rejection carries the transaction index. -/
private def finishStaticAdmission {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (index : Nat) (block : BlockState m)
    (recovered : Except BlockError Address) :
    Except BlockError (AcceptedIntrinsic cfg tx × TxState m) :=
  match recovered with
  | .error problem => .error problem
  | .ok sender =>
    match admitted : validateTransaction cfg tx sender with
    | .error problem => .error (.invalidTransaction index problem)
    | .ok cost => .ok (⟨sender, cost, admitted⟩, TxState.new block)

/-- Recover the admitted sender, check static admission and start the transaction state.
EELS `src/ethereum/forks/amsterdam/fork.py:538–540` at the pin. -/
private def beginTransactionAdmission {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (expected : U64) (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId expected index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId expected index candidate = .ok () → m (Except BlockError Address)) :
    m (Except BlockError (AcceptedIntrinsic cfg tx × TxState m)) := do
  let recovered ← recover tx chain
  pure (finishStaticAdmission cfg tx index block recovered)

/-- The complete admission action: run the recovery once, return its error, or return the
static admission result for the recovered sender. -/
private theorem beginTransactionAdmission_eq {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (expected : U64) (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId expected index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId expected index candidate = .ok () → m (Except BlockError Address)) :
    beginTransactionAdmission cfg expected tx index block chain recover =
      (do
        match ← recover tx chain with
        | .error problem => pure (.error problem)
        | .ok sender =>
          pure (match admitted : validateTransaction cfg tx sender with
            | .error problem => .error (.invalidTransaction index problem)
            | .ok cost => .ok (⟨sender, cost, admitted⟩, TxState.new block))) := by
  unfold beginTransactionAdmission
  congr 1
  funext recovered
  cases recovered <;> rfl

/-- A successful admission came from the recovered sender and starts `TxState.new` on the
original block. -/
private theorem finishStaticAdmission_ok {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (index : Nat) (block : BlockState m)
    (recovered : Except BlockError Address) (accepted : AcceptedIntrinsic cfg tx)
    (tracker : TxState m)
    (result : finishStaticAdmission cfg tx index block recovered = .ok (accepted, tracker)) :
    recovered = .ok accepted.sender ∧ tracker = TxState.new block := by
  cases recovered with
  | error problem => simp [finishStaticAdmission] at result
  | ok sender =>
    simp only [finishStaticAdmission] at result
    split at result
    next problem _ => cases result
    next cost admitted =>
      have same := Except.ok.inj result
      cases same
      exact ⟨rfl, rfl⟩

/-- Successful static validation of a blob transaction bounds its blob count by the
configured limit. -/
private theorem acceptedBlobCount {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (tx : BlobTransaction) (sender : Address) (cost : IntrinsicGasCost)
    (accepted : validateTransaction cfg (.blob tx) sender = .ok cost) :
    tx.blobVersionedHashes.size ≤ cfg.tx.blobCountLimit := by
  apply Nat.le_of_not_gt
  intro exceeds
  rw [validateTransaction_eq] at accepted
  by_cases nonce : 2 ^ 64 - 1 ≤ tx.nonce.toNat
  · simp [nonce, Bind.bind, Except.bind] at accepted
  by_cases gas : cfg.gas.txMaxTotalGasLimit < tx.gas
  · simp [nonce, gas, Bind.bind, Except.bind] at accepted
  by_cases fee : tx.maxFeePerGas < tx.maxPriorityFeePerGas
  · simp [nonce, gas, fee, Bind.bind, Except.bind] at accepted
    change (Except.error .priorityFeeGreaterThanMaxFee : Except TxError IntrinsicGasCost) =
      .ok cost at accepted
    cases accepted
  have nonempty : tx.blobVersionedHashes.size ≠ 0 := by omega
  simp [nonce, gas, fee, nonempty, exceeds, Bind.bind, Except.bind] at accepted
  change (Except.error .blobCountExceeded : Except TxError IntrinsicGasCost) = .ok cost at accepted
  cases accepted

/-- The blob gas word for `count` blobs at `perBlob` gas each. -/
private abbrev admittedBlobGasWord (perBlob : U64) (count : Nat) : U64 :=
  U64.ofNat (perBlob.toNat * count)

/-- In-range count and product make the checked U64 conversion and multiplication return
the blob gas word. -/
private theorem admittedBlobGas_eq_checked (perBlob : U64) (count : Nat)
    (countFits : count < 2 ^ 64) (productFits : perBlob.toNat * count < 2 ^ 64) :
    (U64.ofNat? count).bind (U64.checkedMul perBlob) =
      some (admittedBlobGasWord perBlob count) := by
  have countValue := U64.toNat_ofNat_of_lt countFits
  have countOk := (U64.ofNat?_eq_some_iff _ _).mpr ⟨countFits, countValue⟩
  have productOk :
      U64.checkedMul perBlob (U64.ofNat count) = some (admittedBlobGasWord perBlob count) := by
    apply (U64.checkedMul_eq_some_iff _ _ _).mpr
    rw [countValue]
    exact ⟨productFits, U64.toNat_ofNat_of_lt productFits⟩
  rw [countOk]
  exact productOk

/-- After static acceptance and under the two schedule width bounds, the checked blob request
returns the blob gas word, whose value is the exact product. -/
private theorem admittedBlobGas_of_accepted {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (tx : BlobTransaction) (sender : Address) (cost : IntrinsicGasCost)
    (accepted : validateTransaction cfg (.blob tx) sender = .ok cost)
    (countLimitFits : cfg.tx.blobCountLimit < 2 ^ 64)
    (productLimitFits : cfg.gas.perBlob.toNat * cfg.tx.blobCountLimit < 2 ^ 64) :
    let count := tx.blobVersionedHashes.size
    let blob := admittedBlobGasWord cfg.gas.perBlob count
    (U64.ofNat? count).bind (U64.checkedMul cfg.gas.perBlob) = some blob ∧
      blob.toNat = cfg.gas.perBlob.toNat * count := by
  dsimp only
  have count := acceptedBlobCount cfg tx sender cost accepted
  have product :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left cfg.gas.perBlob.toNat count) productLimitFits
  exact ⟨admittedBlobGas_eq_checked _ _ (Nat.lt_of_le_of_lt count countLimitFits) product,
    U64.toNat_ofNat_of_lt product⟩

/-- The caller's schedule width bounds on the blob count limit and its product with the
per-blob gas. Other transaction variants need no bound. -/
private def BlobRequestFits {m : Type → Type} [Monad m] (cfg : BlockConfig m) :
    Transaction → Prop
  | .blob _ =>
    cfg.tx.blobCountLimit < 2 ^ 64 ∧ cfg.gas.perBlob.toNat * cfg.tx.blobCountLimit < 2 ^ 64
  | _ => True

/-- `gas` is the checked blob request of the transaction, and zero for a variant without
blobs. -/
private def CheckedBlobRequest {m : Type → Type} [Monad m] (cfg : BlockConfig m) (gas : U64) :
    Transaction → Prop
  | .blob tx =>
    (U64.ofNat? tx.blobVersionedHashes.size).bind (U64.checkedMul cfg.gas.perBlob) = some gas
  | _ => gas = U64.zero

/-- Compute the reached execution and blob requests. The static blob-count
guard and the caller's schedule bounds certify the two U64 operations. -/
private def admittedGasRequests {m : Type → Type} [Monad m] (cfg : BlockConfig m) :
    (tx : Transaction) → AcceptedIntrinsic cfg tx → BlobRequestFits cfg tx →
      Nat × {gas : U64 // CheckedBlobRequest cfg gas tx}
  | .legacy tx, _, _ => (tx.gas, ⟨U64.zero, rfl⟩)
  | .accessList tx, _, _ => (tx.gas, ⟨U64.zero, rfl⟩)
  | .feeMarket tx, _, _ => (tx.gas, ⟨U64.zero, rfl⟩)
  | .setCode tx, _, _ => (tx.gas, ⟨U64.zero, rfl⟩)
  | .blob tx, admitted, fits =>
    (tx.gas, ⟨admittedBlobGasWord cfg.gas.perBlob tx.blobVersionedHashes.size,
      (admittedBlobGas_of_accepted cfg tx admitted.sender admitted.cost admitted.admitted
        fits.1 fits.2).1⟩)

/-- The indexed transaction error of a capacity rejection. -/
private def capacityErrorAt (index : Nat) : CapacityError → BlockError
  | .executionLimit => .invalidTransaction index (.gasUsedExceedsLimit .execution)
  | .stateLimit => .invalidTransaction index (.gasUsedExceedsLimit .state)
  | .blobLimit => .invalidTransaction index .blobGasLimitExceeded

/-- The three block gas counters reached in the block output. -/
private def currentBlockGas (output : BlockOutput) : BlockGasCounters :=
  ⟨output.blockGasUsed, output.blockStateGasUsed, output.blobGasUsed⟩

/-- A successful capacity check bounds the cumulative blob gas by the selected U64 maximum. -/
private theorem admittedBlobSettlementWidth (costs : GasCosts) (blobMaximum : U64)
    (env : BlockEnvironment) (counters : BlockGasCounters) (execution : Nat) (blobs : U64)
    (executionFits : counters.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : counters.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : counters.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (accepted : checkBlockGasCapacity costs blobMaximum env counters execution blobs
      executionFits stateFits blobFits = .ok ()) :
    counters.blobGasUsed.toNat + blobs.toNat < 2 ^ 64 := by
  rw [checkBlockGasCapacity_eq] at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases accepted
    · split at accepted
      · cases accepted
      · rename_i withinBlobRoom
        have room := Nat.le_of_not_gt withinBlobRoom
        have withinMaximum : counters.blobGasUsed.toNat + blobs.toNat ≤ blobMaximum.toNat := by
          omega
        exact Nat.lt_of_le_of_lt withinMaximum blobMaximum.toNat_lt

/-- Run the reached capacity check before observing the sender account.
EELS `src/ethereum/forks/amsterdam/fork.py:542–546` at the pin. -/
private def checkCapacityThenRead {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (admitted : AcceptedIntrinsic cfg tx) (started : TxState m)
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat) :
    m (Except BlockError (U64 × Account × TxState m)) := do
  let (execution, blobs) := admittedGasRequests cfg tx admitted width
  match checkBlockGasCapacity cfg.gas blobMaximum env (currentBlockGas output) execution
      blobs.val executionFits stateFits blobFits with
  | .error problem => pure (.error (capacityErrorAt index problem))
  | .ok () =>
    match ← ((getAccount admitted.sender).run started).run with
    | .error problem => pure (.error (BlockError.ofStateError problem))
    | .ok (account, reached) => pure (.ok (blobs.val, account, reached))

/-- A capacity rejection returns the indexed error before the sender read. -/
private theorem checkCapacityThenRead_reject {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (admitted : AcceptedIntrinsic cfg tx) (started : TxState m)
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat) (fault : CapacityError)
    (rejected : let requested := admittedGasRequests cfg tx admitted width
      checkBlockGasCapacity cfg.gas blobMaximum env (currentBlockGas output) requested.1
        requested.2.val executionFits stateFits blobFits = .error fault) :
    checkCapacityThenRead cfg blobMaximum env output tx index admitted started width executionFits
        stateFits blobFits =
      pure (.error (capacityErrorAt index fault)) := by
  unfold checkCapacityThenRead
  dsimp only at rejected ⊢
  rw [rejected]

/-- After successful capacity checks the action reads the sender and returns the blob
request, account and reached state. -/
private theorem checkCapacityThenRead_accepted {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (admitted : AcceptedIntrinsic cfg tx) (started : TxState m)
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (accepted : let requested := admittedGasRequests cfg tx admitted width
      checkBlockGasCapacity cfg.gas blobMaximum env (currentBlockGas output) requested.1
        requested.2.val executionFits stateFits blobFits = .ok ()) :
    checkCapacityThenRead cfg blobMaximum env output tx index admitted started width executionFits
        stateFits blobFits =
      (do
        match ← ((getAccount admitted.sender).run started).run with
        | .error problem => pure (.error (BlockError.ofStateError problem))
        | .ok (account, reached) =>
          pure (.ok ((admittedGasRequests cfg tx admitted width).2.val, account, reached))) := by
  unfold checkCapacityThenRead
  dsimp only at accepted ⊢
  rw [accepted]

/-- The successful sender read returns the blob amount checked against this block's counters. -/
private theorem checkCapacityThenRead_blobSettlementWidth {σ : Type}
    (cfg : BlockConfig (_root_.StateM σ)) (blobMaximum : U64) (env : BlockEnvironment)
    (output : BlockOutput) (tx : Transaction) (index : Nat) (admitted : AcceptedIntrinsic cfg tx)
    (started : TxState (_root_.StateM σ)) (width : BlobRequestFits cfg tx)
    (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (blob : U64) (payer : Account) (reached : TxState (_root_.StateM σ)) (before after : σ)
    (accepted : (checkCapacityThenRead cfg blobMaximum env output tx index admitted started width
      executionFits stateFits blobFits).run before = (.ok (blob, payer, reached), after)) :
    output.blobGasUsed.toNat + blob.toNat < 2 ^ 64 := by
  let requested := admittedGasRequests cfg tx admitted width
  cases checked : checkBlockGasCapacity cfg.gas blobMaximum env (currentBlockGas output)
      requested.1 requested.2.val executionFits stateFits blobFits with
  | error problem =>
    rw [checkCapacityThenRead_reject cfg blobMaximum env output tx index admitted started width
      executionFits stateFits blobFits problem checked] at accepted
    cases accepted
  | ok success =>
    cases success
    rw [checkCapacityThenRead_accepted cfg blobMaximum env output tx index admitted started width
      executionFits stateFits blobFits checked] at accepted
    rw [StateT.run_bind] at accepted
    rcases observed : (((getAccount admitted.sender).run started).run).run before with
      ⟨error | ⟨account, tracker⟩, state⟩
    · rw [observed] at accepted
      cases accepted
    · rw [observed] at accepted
      change (Except.ok (requested.2.val, account, tracker), state) =
        (Except.ok (blob, payer, reached), after) at accepted
      have sameBlob : requested.2.val = blob :=
        congrArg Prod.fst (Except.ok.inj (Prod.mk.inj accepted).1)
      rw [← sameBlob]
      exact admittedBlobSettlementWidth cfg.gas blobMaximum env (currentBlockGas output)
        requested.1 requested.2.val executionFits stateFits blobFits checked

/-- Recover and statically admit the transaction before checking capacity and reading
the payer. The reached continuation keeps the admitted sender and intrinsic cost.
EELS `src/ethereum/forks/amsterdam/fork.py:538–546` at the pin. -/
private def beginAdmissionThroughCapacity {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat) :
    m (Except BlockError (AcceptedIntrinsic cfg tx × U64 × Account × TxState m)) := do
  match ← beginTransactionAdmission cfg env.chainId tx index block chain recover with
  | .error problem => pure (.error problem)
  | .ok (admitted, started) =>
    let checked ← checkCapacityThenRead cfg blobMaximum env output tx index admitted started
      width executionFits stateFits blobFits
    pure (checked.map (fun (blob, payer, reached) ↦ (admitted, blob, payer, reached)))

/-- The composite runs the supplied recovery once. Only successful static admission
reaches the capacity and payer action. -/
private theorem beginAdmissionThroughCapacity_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat) :
    beginAdmissionThroughCapacity cfg blobMaximum env output tx index block chain recover
      width executionFits stateFits blobFits = (do
      let recovered ← recover tx chain
      match finishStaticAdmission cfg tx index block recovered with
      | .error problem => pure (.error problem)
      | .ok (admitted, started) =>
        let checked ← checkCapacityThenRead cfg blobMaximum env output tx index admitted started
          width executionFits stateFits blobFits
        pure (checked.map (fun (blob, payer, reached) ↦ (admitted, blob, payer, reached)))) := by
  simp only [beginAdmissionThroughCapacity, beginTransactionAdmission, bind_assoc, pure_bind]

/-- A reached static rejection passes through before capacity or provider access. -/
private theorem beginAdmissionThroughCapacity_staticRejected {m : Type → Type}
    [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (sender : Address) (problem : TxError)
    (recovered : recover tx chain = pure (.ok sender))
    (rejected : validateTransaction cfg tx sender = .error problem) :
    beginAdmissionThroughCapacity cfg blobMaximum env output tx index block chain recover
      width executionFits stateFits blobFits =
        pure (.error (.invalidTransaction index problem)) := by
  rw [beginAdmissionThroughCapacity_eq, recovered, pure_bind]
  have failed : finishStaticAdmission cfg tx index block (.ok sender) =
      .error (.invalidTransaction index problem) := by
    simp only [finishStaticAdmission]
    split <;> simp_all
  rw [failed]

/-- A capacity rejection after admission still returns before the payer observation. -/
private theorem beginAdmissionThroughCapacity_capacityRejected {m : Type → Type}
    [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (admission : AcceptedIntrinsic cfg tx) (started : TxState m) (fault : CapacityError)
    (admitted : beginTransactionAdmission cfg env.chainId tx index block chain recover =
      pure (.ok (admission, started)))
    (rejected : let requested := admittedGasRequests cfg tx admission width
      checkBlockGasCapacity cfg.gas blobMaximum env (currentBlockGas output) requested.1
        requested.2.val executionFits stateFits blobFits = .error fault) :
    beginAdmissionThroughCapacity cfg blobMaximum env output tx index block chain recover
      width executionFits stateFits blobFits = pure (.error (capacityErrorAt index fault)) := by
  simp only [beginAdmissionThroughCapacity, admitted, pure_bind]
  rw [checkCapacityThenRead_reject cfg blobMaximum env output tx index admission started width
    executionFits stateFits blobFits fault rejected, pure_bind]
  rfl

/-- A nonempty blob list requires a positive blob base fee update fraction, the
divisor of the blob gas price. EELS `src/ethereum/forks/amsterdam/vm/gas.py:957–976`
and `src/ethereum/forks/amsterdam/vm/gas.py:1001–1035`. -/
private def BlobFeeReady (costs : GasCosts) : Transaction → Prop
  | .blob blob => blob.blobVersionedHashes.size ≠ 0 → 0 < costs.blobBaseFeeUpdateFraction
  | _ => True

/-- Attach the transaction index to the effective-price diagnostic. -/
private def priceErrorAt (index : Nat) : EffectiveGasPriceError → BlockError
  | .gasPriceBelowBaseFee => .gasPriceBelowBaseFee index
  | .insufficientMaxFeePerGas maximum base =>
    .invalidTransaction index (.insufficientMaxFeePerGas maximum base)

/-- Cap the admission quote one unit above the maximum to retain the strict fee test. -/
private def admissionBlobQuote (costs : GasCosts) (excess : U64) (blob : BlobTransaction)
    (positive : 0 < costs.blobBaseFeeUpdateFraction) : Nat :=
  taylorExponentialCapped costs.blobMinGasPrice excess.toNat costs.blobBaseFeeUpdateFraction
    (blob.maxFeePerBlobGas.toNat + 1) positive

/-- The capped admission quote exceeds the transaction maximum exactly when the exact price does. -/
private theorem admissionBlobQuote_above (costs : GasCosts) (excess : U64)
    (blob : BlobTransaction) (positive : 0 < costs.blobBaseFeeUpdateFraction) :
    blob.maxFeePerBlobGas.toNat < admissionBlobQuote costs excess blob positive ↔
      blob.maxFeePerBlobGas.toNat < taylorExponential costs.blobMinGasPrice excess.toNat
        costs.blobBaseFeeUpdateFraction positive := by
  simp only [admissionBlobQuote, taylorExponentialCapped_eq, Nat.lt_min]
  omega

/-- Check the blob fee cap on a reached nonempty list and add the priced blob request.
The supplied blob gas comes from the earlier checked conversion and multiplication.
EELS `src/ethereum/forks/amsterdam/fork.py:553–562`. -/
private def maximumFeeWithBlob (costs : GasCosts) (excess : U64) (index maximum : Nat)
    (blobGas : U64) : (tx : Transaction) → BlobFeeReady costs tx → Except BlockError Nat
  | .blob blob, ready =>
    if empty : blob.blobVersionedHashes.size = 0 then .ok maximum
    else
      let price := admissionBlobQuote costs excess blob (ready empty)
      if blob.maxFeePerBlobGas.toNat < price then
        .error (.invalidTransaction index .insufficientMaxFeePerBlobGas)
      else .ok (maximum + blobGas.toNat * blob.maxFeePerBlobGas.toNat)
  | _, _ => .ok maximum

/-- Using the capped quote preserves the complete maximum-fee result for each transaction. -/
private theorem maximumFeeWithBlob_eq_exact (costs : GasCosts) (excess : U64)
    (index maximum : Nat) (blobGas : U64) (tx : Transaction) (ready : BlobFeeReady costs tx) :
    maximumFeeWithBlob costs excess index maximum blobGas tx ready =
      (match tx, ready with
      | .blob blob, ready =>
        if empty : blob.blobVersionedHashes.size = 0 then .ok maximum
        else
          let price := taylorExponential costs.blobMinGasPrice excess.toNat
            costs.blobBaseFeeUpdateFraction (ready empty)
          if blob.maxFeePerBlobGas.toNat < price then
            .error (.invalidTransaction index .insufficientMaxFeePerBlobGas)
          else .ok (maximum + blobGas.toNat * blob.maxFeePerBlobGas.toNat)
      | _, _ => .ok maximum) := by
  cases tx with
  | blob blob =>
    by_cases empty : blob.blobVersionedHashes.size = 0
    · simp [maximumFeeWithBlob, empty]
    · simp [maximumFeeWithBlob, empty, admissionBlobQuote_above]
  | legacy tx | accessList tx | feeMarket tx | setCode tx => rfl

/-- Run effective pricing, the maximum fee, nonce and balance checks on the reached
payer account. The caller resumes with the same account and tracker.
EELS `src/ethereum/forks/amsterdam/fork.py:548–570`. -/
private def priceAndCheckPayer (costs : GasCosts) (env : BlockEnvironment) (index : Nat)
    (tx : Transaction) (blobGas : U64) (payer : Account) (ready : BlobFeeReady costs tx) :
    Except BlockError (Nat × Nat) := do
  let effective ← (calculateEffectiveGasPrice tx env.baseFeePerGas).mapError (priceErrorAt index)
  let (gasLimit, value) := match tx with
    | .legacy t => (t.gas, t.value)
    | .accessList t => (t.gas, t.value)
    | .feeMarket t => (t.gas, t.value)
    | .blob t => (t.gas, t.value)
    | .setCode t => (t.gas, t.value)
  let maximum ← maximumFeeWithBlob costs env.excessBlobGas index
    (calculateMaxGasFee tx gasLimit) blobGas tx ready
  (checkNonce tx payer.nonce).mapError (BlockError.invalidTransaction index)
  if payer.balance.toNat < maximum + value.toNat then
    .error (.invalidTransaction index .insufficientBalance)
  else .ok (effective, maximum)

/-- The first price failure returns at the reached index. -/
private theorem priceAndCheckPayer_priceRejected (costs : GasCosts) (env : BlockEnvironment)
    (index : Nat) (tx : Transaction) (blobGas : U64) (payer : Account)
    (ready : BlobFeeReady costs tx) (problem : EffectiveGasPriceError)
    (rejected : calculateEffectiveGasPrice tx env.baseFeePerGas = .error problem) :
    priceAndCheckPayer costs env index tx blobGas payer ready =
      .error (priceErrorAt index problem) := by
  simp [priceAndCheckPayer, rejected, Except.mapError, Bind.bind, Except.bind]

/-- A blob transaction with an empty list skips the blob price computation. -/
private theorem maximumFeeWithBlob_empty (costs : GasCosts) (excess : U64)
    (index maximum : Nat) (blobGas : U64) (blob : BlobTransaction)
    (ready : BlobFeeReady costs (.blob blob)) (empty : blob.blobVersionedHashes.size = 0) :
    maximumFeeWithBlob costs excess index maximum blobGas (.blob blob) ready = .ok maximum := by
  simp [maximumFeeWithBlob, empty]

/-- A reached blob fee cap failure keeps the indexed nominal error. -/
private theorem maximumFeeWithBlob_rejected (costs : GasCosts) (excess : U64)
    (index maximum : Nat) (blobGas : U64) (blob : BlobTransaction)
    (ready : BlobFeeReady costs (.blob blob)) (nonempty : blob.blobVersionedHashes.size ≠ 0)
    (insufficient : blob.maxFeePerBlobGas.toNat <
      taylorExponential costs.blobMinGasPrice excess.toNat costs.blobBaseFeeUpdateFraction
        (ready nonempty)) :
    maximumFeeWithBlob costs excess index maximum blobGas (.blob blob) ready =
      .error (.invalidTransaction index .insufficientMaxFeePerBlobGas) := by
  simp [maximumFeeWithBlob, nonempty, admissionBlobQuote_above, insufficient]

/-- Continue with pricing and payer checks only after the reached payer read returns.
A successful result carries the admitted sender and intrinsic certificate, the checked
blob request, the two prices and the original reached payer and tracker. -/
private def beginAdmissionThroughPricing {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) :
    m (Except BlockError (AcceptedIntrinsic cfg tx × U64 × Nat × Nat × Account × TxState m)) := do
  match ← beginAdmissionThroughCapacity cfg blobMaximum env output tx index block chain recover
      width executionFits stateFits blobFits with
  | .error problem => pure (.error problem)
  | .ok (admitted, blob, payer, reached) =>
    pure ((priceAndCheckPayer cfg.gas env index tx blob payer ready).map
      (fun (effective, maximum) ↦ (admitted, blob, effective, maximum, payer, reached)))

/-- An earlier block or provider error is returned before the pure pricing checks. -/
private theorem beginAdmissionThroughPricing_rejected {m : Type → Type} [Monad m]
    [LawfulMonad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) (problem : BlockError)
    (rejected : beginAdmissionThroughCapacity cfg blobMaximum env output tx index block chain
      recover width executionFits stateFits blobFits = pure (.error problem)) :
    beginAdmissionThroughPricing cfg blobMaximum env output tx index block chain recover width
      executionFits stateFits blobFits ready = pure (.error problem) := by
  simp only [beginAdmissionThroughPricing, rejected, pure_bind]

/-- A reached payer supplies the account for the next checks. This equation preserves
the entire pricing result, including a failure or the reached continuation. -/
private theorem beginAdmissionThroughPricing_reached {m : Type → Type} [Monad m]
    [LawfulMonad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) (admitted : AcceptedIntrinsic cfg tx)
    (blob : U64) (payer : Account) (reached : TxState m)
    (accepted : beginAdmissionThroughCapacity cfg blobMaximum env output tx index block chain
      recover width executionFits stateFits blobFits =
        pure (.ok (admitted, blob, payer, reached))) :
    beginAdmissionThroughPricing cfg blobMaximum env output tx index block chain recover width
      executionFits stateFits blobFits ready =
      pure ((priceAndCheckPayer cfg.gas env index tx blob payer ready).map
        (fun (effective, maximum) ↦ (admitted, blob, effective, maximum, payer, reached))) := by
  simp only [beginAdmissionThroughPricing, accepted, pure_bind]

open STFSpec.Vm.Instructions (isValidDelegation)

/-- Observe the reached payer code and reject an ordinary contract sender.
The reserved empty-code hash uses the block's acquired constants.
EELS `src/ethereum/forks/amsterdam/fork.py:571–575`. -/
private def checkPayerCode {m : Type → Type} [Monad m] (index : Nat)
    (payer : Account) (started : TxState m) : m (Except BlockError (TxState m)) := do
  match ← ((getCode payer.codeHash).run started).run with
  | .error problem => pure (.error (BlockError.ofStateError problem))
  | .ok (code, reached) =>
    if payer.codeHash ≠ started.block.consts.emptyCodeHash ∧
        isValidDelegation (Bytes.ofByteArray code) = false then
      pure (.error (.invalidTransaction index .invalidSender))
    else pure (.ok reached)

/-- The reserved code hash leaves the tracker and provider untouched. -/
private theorem checkPayerCode_reserved {m : Type → Type} [Monad m] [LawfulMonad m]
    (index : Nat) (payer : Account) (started : TxState m)
    (reserved : payer.codeHash = started.block.consts.emptyCodeHash) :
    checkPayerCode index payer started = pure (.ok started) := by
  simp [checkPayerCode, getCode_action, reserved, pure_bind]

/-- A reached code read error keeps its existing block diagnostic. -/
private theorem checkPayerCode_readRejected {m : Type → Type} [Monad m] [LawfulMonad m]
    (index : Nat) (payer : Account) (started : TxState m) (problem : StateError)
    (rejected : ((getCode payer.codeHash).run started).run = pure (.error problem)) :
    checkPayerCode index payer started = pure (.error (BlockError.ofStateError problem)) := by
  simp [checkPayerCode, rejected, pure_bind]

/-- A reached delegation keeps the exact tracker of its successful code read. -/
private theorem checkPayerCode_delegated {m : Type → Type} [Monad m] [LawfulMonad m]
    (index : Nat) (payer : Account) (started reached : TxState m) (code : ByteArray)
    (read : ((getCode payer.codeHash).run started).run = pure (.ok (code, reached)))
    (valid : isValidDelegation (Bytes.ofByteArray code) = true) :
    checkPayerCode index payer started = pure (.ok reached) := by
  simp [checkPayerCode, read, valid, pure_bind]

/-- Ordinary nonempty code rejects at the current transaction index. -/
private theorem checkPayerCode_contractRejected {m : Type → Type} [Monad m] [LawfulMonad m]
    (index : Nat) (payer : Account) (started reached : TxState m) (code : ByteArray)
    (read : ((getCode payer.codeHash).run started).run = pure (.ok (code, reached)))
    (nonempty : payer.codeHash ≠ started.block.consts.emptyCodeHash)
    (ordinary : isValidDelegation (Bytes.ofByteArray code) = false) :
    checkPayerCode index payer started =
      pure (.error (.invalidTransaction index .invalidSender)) := by
  simp [checkPayerCode, read, nonempty, ordinary, pure_bind]

/-- Continue with the sender code check after the reached payer has passed pricing,
nonce and balance validation. The returned state is the tracker of the code read. -/
private def beginAdmissionThroughPayerCode {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) :
    m (Except BlockError (AcceptedIntrinsic cfg tx × U64 × Nat × Nat × Account × TxState m)) := do
  match ← beginAdmissionThroughPricing cfg blobMaximum env output tx index block chain recover
      width executionFits stateFits blobFits ready with
  | .error problem => pure (.error problem)
  | .ok (admitted, blob, effective, maximum, payer, reached) =>
    let checked ← checkPayerCode index payer reached
    pure (checked.map (fun afterCode ↦ (admitted, blob, effective, maximum, payer, afterCode)))

/-- A prior error survives verbatim and returns before the code check. -/
private theorem beginAdmissionThroughPayerCode_rejected {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) (problem : BlockError)
    (rejected : beginAdmissionThroughPricing cfg blobMaximum env output tx index block chain
      recover width executionFits stateFits blobFits ready = pure (.error problem)) :
    beginAdmissionThroughPayerCode cfg blobMaximum env output tx index block chain recover
      width executionFits stateFits blobFits ready = pure (.error problem) := by
  simp only [beginAdmissionThroughPayerCode, rejected, pure_bind]

/-- The selected transaction gas limit consumed by allocation. -/
private def allocationGasLimit : Transaction → Nat
  | .legacy tx => tx.gas
  | .accessList tx => tx.gas
  | .feeMarket tx => tx.gas
  | .blob tx => tx.gas
  | .setCode tx => tx.gas

/-- Automatic allocation at the reached admitted transaction. Both local bounds come
from the actual static admission certificate and the same configured execution cap.
EELS `src/ethereum/forks/amsterdam/fork.py:577–579` and
`src/ethereum/forks/amsterdam/vm/gas.py:1105–1137`. -/
private def allocateAdmittedTransaction {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (admitted : AcceptedIntrinsic cfg tx) :
    EvmGasAllocation :=
  have bounds :=
    validateTransaction_ok_bounds cfg tx admitted.sender admitted.cost admitted.admitted
  allocateEvmGas cfg.runnerEnv.vm (allocationGasLimit tx) admitted.cost.execution
    bounds.2.1 bounds.2.2.2.1

/-- The result has the capped grant followed by the residual state reservoir. -/
private theorem allocateAdmittedTransaction_eq {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (admitted : AcceptedIntrinsic cfg tx) :
    let gas := allocationGasLimit tx
    let intrinsic := admitted.cost.execution
    let grant := min (cfg.gas.txMaxGasLimit - intrinsic) (gas - intrinsic)
    allocateAdmittedTransaction cfg tx admitted =
      { executionGas := grant, stateGasReservoir := gas - intrinsic - grant } := rfl

/-- The intrinsic execution charge, execution grant and state reservoir partition
the selected transaction gas. The floor is a separate settlement input. -/
private theorem allocateAdmittedTransaction_partition {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (admitted : AcceptedIntrinsic cfg tx) :
    let allocation := allocateAdmittedTransaction cfg tx admitted
    admitted.cost.execution + allocation.executionGas + allocation.stateGasReservoir =
      allocationGasLimit tx := by
  have bounds :=
    validateTransaction_ok_bounds cfg tx admitted.sender admitted.cost admitted.admitted
  have intrinsic : admitted.cost.execution ≤ allocationGasLimit tx := bounds.2.1
  have grant := Nat.min_le_right (cfg.gas.txMaxGasLimit - admitted.cost.execution)
    (allocationGasLimit tx - admitted.cost.execution)
  simp only [allocateAdmittedTransaction_eq]
  omega

open STFSpec.Hash (KeccakQuery)
open STFSpec.Codec (computeContractAddressQ)

/-- The fields selected from the raw transaction during environment construction. -/
private structure TransactionEnvironmentFields where
  recipient : Option Address
  data : Bytes
  value : U256
  accesses : Array Access
  blobs : Array VersionedHash
  authorizations : Array Authorization

/-- Only the blob and set-code variants supply their corresponding ordered arrays. -/
private def transactionEnvironmentFields : Transaction → TransactionEnvironmentFields
  | .legacy tx => ⟨tx.to, tx.data, tx.value, #[], #[], #[]⟩
  | .accessList tx => ⟨tx.to, tx.data, tx.value, tx.accessList, #[], #[]⟩
  | .feeMarket tx => ⟨tx.to, tx.data, tx.value, tx.accessList, #[], #[]⟩
  | .blob tx => ⟨some tx.to, tx.data, tx.value, tx.accessList, tx.blobVersionedHashes, #[]⟩
  | .setCode tx => ⟨some tx.to, tx.data, tx.value, tx.accessList, #[], tx.authorizations⟩

/-- Deduplicate the access-list addresses and address-slot pairs independently. -/
private def transactionAccessSets (accesses : Array Access) : AddrSet × SlotSet :=
  accesses.foldl (fun (addresses, keys) entry ↦
    (addresses.insert entry.account,
      entry.slots.foldl (fun reached slot ↦ reached.insert (entry.account, slot)) keys)) (∅, ∅)

/-- The sender is paid. Creation and nonzero value also pay the recipient. -/
private def initialPaidWrites (sender recipient : Address) (create : Bool) (value : U256) :
    AddrSet :=
  let paid := (∅ : AddrSet).insert sender
  if create = true ∨ value ≠ U256.zero then paid.insert recipient else paid

/-- Membership in the initial paid-write set follows the sender and recipient rule. -/
private theorem mem_initialPaidWrites (address sender recipient : Address) (create : Bool)
    (value : U256) :
    address ∈ initialPaidWrites sender recipient create value ↔
      address = sender ∨ ((create = true ∨ value ≠ U256.zero) ∧ address = recipient) := by
  by_cases paid : create = true ∨ value ≠ U256.zero
  · simp [initialPaidWrites, paid, Std.ExtTreeSet.mem_insert]
    simp [eq_comm, or_comm]
  · simp [initialPaidWrites, paid, Std.ExtTreeSet.mem_insert]
    exact eq_comm

/-- Build the reached transaction environment. Creation first queries the address
from the actual payer nonce. Both paths query the exact signed transaction wire
once for the transaction hash. Pass the environment, its paid-write set and four field
equations to `finish`. EELS `src/ethereum/forks/amsterdam/fork.py:577–624`. -/
private def buildAdmittedTransactionEnvironmentWith {m : Type → Type} [Monad m] [KeccakQuery m]
    {α : Type}
    (cfg : BlockConfig m) (tx : Transaction) (index effective : Nat)
    (admitted : AcceptedIntrinsic cfg tx) (payer : Account)
    (finish : (context : TransactionEnvironment) → (paid : AddrSet) →
      context.gasLimit = allocationGasLimit tx → context.effectiveGasPrice = effective →
      context.calldataFloor = admitted.cost.calldataFloor →
      context.stateGasReservoir =
        (allocateAdmittedTransaction cfg tx admitted).stateGasReservoir → α) :
    m α := do
  let allocation := allocateAdmittedTransaction cfg tx admitted
  let fields := transactionEnvironmentFields tx
  let (addresses, keys) := transactionAccessSets fields.accesses
  let recipient ← match fields.recipient with
    | some recipient => pure recipient
    | none => computeContractAddressQ admitted.sender payer.nonce
  let create := fields.recipient.isNone
  let paid := initialPaidWrites admitted.sender recipient create fields.value
  let digest ← getTransactionHash (encodeTransaction tx)
  let context : TransactionEnvironment :=
    { origin := admitted.sender
      recipient := recipient
      isCreate := create
      data := fields.data
      value := fields.value
      gasLimit := allocationGasLimit tx
      effectiveGasPrice := effective
      executionGasGrant := allocation.executionGas
      stateGasReservoir := allocation.stateGasReservoir
      calldataFloor := admitted.cost.calldataFloor
      accessListAddresses := addresses
      accessListStorageKeys := keys
      blobVersionedHashes := fields.blobs
      authorizations := fields.authorizations
      indexInBlock := some index
      txHash := some digest }
  pure (finish context paid rfl rfl rfl rfl)

/-- Expose the prepared environment and its initial paid-write set. -/
private def buildAdmittedTransactionEnvironment {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : BlockConfig m) (tx : Transaction) (index effective : Nat)
    (admitted : AcceptedIntrinsic cfg tx) (payer : Account) :
    m (TransactionEnvironment × AddrSet) :=
  buildAdmittedTransactionEnvironmentWith cfg tx index effective admitted payer
    (fun context paid _ _ _ _ ↦ (context, paid))

/-- The selected numeric inputs and allocation used by downstream settlement. -/
private structure PreparedEnvironmentFields {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (effective : Nat)
    (admitted : AcceptedIntrinsic cfg tx) (context : TransactionEnvironment) : Prop where
  gasLimit : context.gasLimit = allocationGasLimit tx
  price : context.effectiveGasPrice = effective
  floor : context.calldataFloor = admitted.cost.calldataFloor
  reservoir :
    context.stateGasReservoir = (allocateAdmittedTransaction cfg tx admitted).stateGasReservoir

/-- Carry the exact reused environment action with its numeric field evidence. -/
private def buildCertifiedTransactionEnvironment {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : BlockConfig m) (tx : Transaction) (index effective : Nat)
    (admitted : AcceptedIntrinsic cfg tx) (payer : Account) :
    m { value : TransactionEnvironment × AddrSet //
      PreparedEnvironmentFields cfg tx effective admitted value.1 } :=
  buildAdmittedTransactionEnvironmentWith cfg tx index effective admitted payer
    (fun context paid gasLimit price floor reservoir ↦
      ⟨(context, paid), ⟨gasLimit, price, floor, reservoir⟩⟩)

/-- With concrete pure Keccak queries, environment construction leaves the outer state
untouched. -/
private theorem buildCertifiedTransactionEnvironment_pure {σ : Type}
    [KeccakQuery (_root_.StateM σ)]
    (concrete : ∀ input, KeccakQuery.keccak (m := _root_.StateM σ) input =
      pure (Id.run (KeccakQuery.keccak (m := Id) input)))
    (cfg : BlockConfig (_root_.StateM σ)) (tx : Transaction) (index effective : Nat)
    (admitted : AcceptedIntrinsic cfg tx) (payer : Account) :
    ∃ prepared, buildCertifiedTransactionEnvironment cfg tx index effective admitted payer =
      pure prepared := by
  simp only [buildCertifiedTransactionEnvironment, buildAdmittedTransactionEnvironmentWith]
  split
  · simp only [getTransactionHash, concrete, pure_bind]
    exact ⟨_, rfl⟩
  · rw [STFSpec.Codec.computeContractAddressQ_eq]
    simp only [getTransactionHash, concrete, pure_bind]
    exact ⟨_, rfl⟩

/-- Erasure recovers the complete original construction, including the creation address
query when creating and the transaction hash query. -/
private theorem buildCertifiedTransactionEnvironment_erases {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (cfg : BlockConfig m) (tx : Transaction)
    (index effective : Nat) (admitted : AcceptedIntrinsic cfg tx) (payer : Account) :
    Subtype.val <$> buildCertifiedTransactionEnvironment cfg tx index effective admitted payer =
      buildAdmittedTransactionEnvironment cfg tx index effective admitted payer := by
  simp only [buildCertifiedTransactionEnvironment, buildAdmittedTransactionEnvironment,
    buildAdmittedTransactionEnvironmentWith]
  split <;> simp only [map_bind, map_pure]

/-- Check the admitted transaction and prepare the VM environment and paid-write set.
The supplied recovery consumes the registration proof. Every other reached check runs
before constructing the environment, and success carries the tracker of the sender reads.
EELS `src/ethereum/forks/amsterdam/fork.py:538–624`. -/
private def checkAdmittedTransaction {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) :
    m (Except BlockError (TransactionEnvironment × AddrSet × TxState m)) := do
  match ← beginAdmissionThroughPayerCode cfg blobMaximum env output tx index block chain recover
      width executionFits stateFits blobFits ready with
  | .error problem => pure (.error problem)
  | .ok (admitted, _, effective, _, payer, reached) =>
    let (environment, paid) ←
      buildAdmittedTransactionEnvironment cfg tx index effective admitted payer
    pure (.ok (environment, paid, reached))

/-- At fixed admission inputs, equality of all three capacity counters preserves
the complete action, including the reached error or environment and tracker. -/
private theorem checkAdmittedTransaction_eq_of_capacity {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (left right : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx)
    (leftExecution : left.blockGasUsed ≤ env.blockGasLimit)
    (leftState : left.blockStateGasUsed ≤ env.blockGasLimit)
    (leftBlob : left.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (rightExecution : right.blockGasUsed ≤ env.blockGasLimit)
    (rightState : right.blockStateGasUsed ≤ env.blockGasLimit)
    (rightBlob : right.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx)
    (same : currentBlockGas left = currentBlockGas right) :
    checkAdmittedTransaction cfg blobMaximum env left tx index block chain recover
      width leftExecution leftState leftBlob ready =
    checkAdmittedTransaction cfg blobMaximum env right tx index block chain recover
      width rightExecution rightState rightBlob ready := by
  have execution := congrArg BlockGasCounters.blockGasUsed same
  have state := congrArg BlockGasCounters.blockStateGasUsed same
  have blob := congrArg BlockGasCounters.blobGasUsed same
  cases left with
  | mk leftGas leftStateGas _ _ _ _ _ leftBlobGas _ _ =>
    cases right with
    | mk rightGas rightStateGas _ _ _ _ _ rightBlobGas _ _ =>
      change leftGas = rightGas at execution
      change leftStateGas = rightStateGas at state
      change leftBlobGas = rightBlobGas at blob
      subst rightGas rightStateGas rightBlobGas
      rfl

/-- Recover the admitted sender for the receipt-indexed continuation.
EELS `src/ethereum/forks/amsterdam/fork.py:538–546` at the pin. -/
private def checkRegisteredTransaction {m : Type → Type} [Monad m] [KeccakQuery m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (tx : Transaction)
    (index : Nat) (registered : IndexedReceipt m (index + 1))
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (width : BlobRequestFits cfg tx)
    (executionFits : registered.val.val.1.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : registered.val.val.1.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : registered.val.val.1.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) :
    m (Except BlockError (TransactionEnvironment × AddrSet × TxState m)) :=
  checkAdmittedTransaction cfg blobMaximum env registered.val.val.1 tx index registered.val.val.2.1
    chain (recoverAdmittedSender env.chainId index) width executionFits stateFits blobFits ready

/-- An admission rejection cannot reach the environment hash actions. -/
private theorem checkAdmittedTransaction_rejected {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment)
    (output : BlockOutput) (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) (problem : BlockError)
    (rejected : beginAdmissionThroughPayerCode cfg blobMaximum env output tx index block chain
      recover width executionFits stateFits blobFits ready = pure (.error problem)) :
    checkAdmittedTransaction cfg blobMaximum env output tx index block chain recover width
      executionFits stateFits blobFits ready = pure (.error problem) := by
  simp only [checkAdmittedTransaction, rejected, pure_bind]

/-- A successful legacy or access-list price is at most the transaction gas price. -/
private theorem plainPrice_le_feeCap (fee base effective : Nat)
    (accepted : (if fee < base then
      (.error .gasPriceBelowBaseFee : Except EffectiveGasPriceError Nat)
      else .ok fee) = .ok effective) :
    effective ≤ fee := by
  split at accepted
  · cases accepted
  · cases accepted
    exact Nat.le_refl _

/-- A successful capped price is at most the maximum fee per gas. -/
private theorem cappedPrice_le_feeCap (priority fee base effective : Nat)
    (accepted : (if fee < base then
      (.error (.insufficientMaxFeePerGas fee base) : Except EffectiveGasPriceError Nat)
      else .ok (base + min priority (fee - base))) = .ok effective) :
    effective ≤ fee := by
  split at accepted
  · cases accepted
  · have edge := Nat.min_le_right priority (fee - base)
    cases accepted
    omega

/-- A successful effective price charges execution gas at most at the fee cap. -/
private theorem effectiveFee_le_maximum (tx : Transaction) (base effective gasLimit : Nat)
    (accepted : calculateEffectiveGasPrice tx base = .ok effective) :
    gasLimit * effective ≤ calculateMaxGasFee tx gasLimit := by
  rw [calculateEffectiveGasPrice_eq] at accepted
  apply Nat.mul_le_mul_left gasLimit
  cases tx <;> first
    | exact plainPrice_le_feeCap _ _ _ accepted
    | exact cappedPrice_le_feeCap _ _ _ _ accepted

/-- The actual blob fee uses the inclusion price under the same selected schedule. -/
private def actualBlobFee (costs : GasCosts) (excess : U64) (blobGas : U64) :
    (tx : Transaction) → BlobFeeReady costs tx → Nat
  | .blob blob, ready =>
    if empty : blob.blobVersionedHashes.size = 0 then 0
    else blobGas.toNat * taylorExponential costs.blobMinGasPrice excess.toNat
      costs.blobBaseFeeUpdateFraction (ready empty)
  | _, _ => 0

/-- The admitted maximum covers execution at its cap and blobs at the inclusion price. -/
private theorem actualBlobFee_le_maximum (costs : GasCosts) (excess : U64)
    (index cap maximum : Nat) (blobGas : U64) (tx : Transaction) (ready : BlobFeeReady costs tx)
    (accepted : maximumFeeWithBlob costs excess index cap blobGas tx ready = .ok maximum) :
    cap + actualBlobFee costs excess blobGas tx ready ≤ maximum := by
  cases tx with
  | blob blob =>
    by_cases empty : blob.blobVersionedHashes.size = 0
    · simp [maximumFeeWithBlob, empty] at accepted
      simp [actualBlobFee, empty, accepted]
    · have nonempty : (blob.blobVersionedHashes.size = 0 → False) := empty
      simp only [maximumFeeWithBlob_eq_exact, dite_eq_right empty] at accepted
      split at accepted
      · cases accepted
      · rename_i fits
        have costLe := Nat.mul_le_mul_left blobGas.toNat (Nat.le_of_not_gt fits)
        cases accepted
        rw [actualBlobFee, dite_eq_right nonempty]
        exact Nat.add_le_add_left costLe cap
  | legacy tx | accessList tx | feeMarket tx | setCode tx =>
    simp [maximumFeeWithBlob] at accepted
    simp [actualBlobFee, accepted]

/-- At the reached debit the caller supplies the two subtraction bounds on the observed
balance. Increment the nonce before setting the balance.
EELS `src/ethereum/forks/amsterdam/fork.py:947–962`. -/
private def writePayerDebit {m : Type → Type} [Monad m] (sender : Address) (observed : Account)
    (executionFee blobFee : Nat) (_executionFits : executionFee ≤ observed.balance.toNat)
    (_blobFits : blobFee ≤ observed.balance.toNat - executionFee) : StateM m Unit := do
  incrementNonce sender
  setAccountBalance sender (U256.ofNat (observed.balance.toNat - executionFee - blobFee))

/-- The nominal balance conversion retains the full nonnegative debit result. -/
private theorem payerDebit_balance_exact (observed : Account) (executionFee blobFee : Nat) :
    (U256.ofNat (observed.balance.toNat - executionFee - blobFee)).toNat =
      observed.balance.toNat - executionFee - blobFee := by
  apply U256.toNat_ofNat_of_lt
  exact Nat.lt_of_le_of_lt (by omega) observed.balance.toNat_lt

/-- The value field of each transaction variant. -/
private def payerValue : Transaction → U256
  | .legacy tx => tx.value
  | .accessList tx => tx.value
  | .feeMarket tx => tx.value
  | .blob tx => tx.value
  | .setCode tx => tx.value

/-- Expose the payer checks with the gas and value selected by the transaction variant. -/
private theorem priceAndCheckPayer_eq (costs : GasCosts) (env : BlockEnvironment) (index : Nat)
    (tx : Transaction) (blobGas : U64) (payer : Account) (ready : BlobFeeReady costs tx) :
    priceAndCheckPayer costs env index tx blobGas payer ready = (do
      let effective ←
        (calculateEffectiveGasPrice tx env.baseFeePerGas).mapError (priceErrorAt index)
      let maximum ← maximumFeeWithBlob costs env.excessBlobGas index
        (calculateMaxGasFee tx (allocationGasLimit tx)) blobGas tx ready
      (checkNonce tx payer.nonce).mapError (BlockError.invalidTransaction index)
      if payer.balance.toNat < maximum + (payerValue tx).toNat then
        .error (.invalidTransaction index .insufficientBalance)
      else .ok (effective, maximum)) := by
  cases tx <;> rfl

/-- An admitted price and payer balance cover the actual execution and blob debits.
At the debit reread this applies when the observed balance is the admitted one.
EELS `src/ethereum/forks/amsterdam/fork.py:548–569,947–962`. -/
private theorem admittedPayer_coversUpfront (costs : GasCosts) (env : BlockEnvironment)
    (index : Nat) (tx : Transaction) (blobGas : U64) (payer : Account)
    (ready : BlobFeeReady costs tx) (effective maximum : Nat)
    (accepted :
      priceAndCheckPayer costs env index tx blobGas payer ready = .ok (effective, maximum)) :
    let executionFee := allocationGasLimit tx * effective
    let blobFee := actualBlobFee costs env.excessBlobGas blobGas tx ready
    executionFee ≤ payer.balance.toNat ∧ blobFee ≤ payer.balance.toNat - executionFee := by
  rw [priceAndCheckPayer_eq] at accepted
  cases priced : calculateEffectiveGasPrice tx env.baseFeePerGas with
  | error problem => simp [priced, Except.mapError, Bind.bind, Except.bind] at accepted
  | ok selected =>
    cases fees : maximumFeeWithBlob costs env.excessBlobGas index
        (calculateMaxGasFee tx (allocationGasLimit tx)) blobGas tx ready with
    | error problem => simp [priced, fees, Except.mapError, Bind.bind, Except.bind] at accepted
    | ok cap =>
      cases nonce : checkNonce tx payer.nonce with
      | error problem =>
        simp [priced, fees, nonce, Except.mapError, Bind.bind, Except.bind] at accepted
      | ok checked =>
        cases checked
        by_cases short : payer.balance.toNat < cap + (payerValue tx).toNat
        · simp [priced, fees, nonce, short, Except.mapError, Bind.bind, Except.bind] at accepted
        · have capped :=
            effectiveFee_le_maximum tx env.baseFeePerGas selected (allocationGasLimit tx) priced
          have withBlob := actualBlobFee_le_maximum costs env.excessBlobGas index
            (calculateMaxGasFee tx (allocationGasLimit tx)) cap blobGas tx ready fees
          simp [priced, fees, nonce, short, Except.mapError, Bind.bind, Except.bind] at accepted
          obtain ⟨rfl, rfl⟩ := accepted
          dsimp only
          omega

/-- The reached payer and the certificate for its effective price and maximum payment. -/
private structure PricedPayer {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (index : Nat) (tx : Transaction)
    (ready : BlobFeeReady cfg.gas tx) where
  admitted : AcceptedIntrinsic cfg tx
  blobGas : U64
  effective : Nat
  maximum : Nat
  account : Account
  priced : priceAndCheckPayer cfg.gas env index tx blobGas account ready = .ok (effective, maximum)

/-- Pair the pure pricing reply with the tracker and the exact success equation. -/
private def certifyPayerPrice {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (index : Nat) (tx : Transaction) (ready : BlobFeeReady cfg.gas tx)
    (admitted : AcceptedIntrinsic cfg tx) (blob : U64) (payer : Account) (reached : TxState m)
    (reply : Except BlockError (Nat × Nat))
    (priced : priceAndCheckPayer cfg.gas env index tx blob payer ready = reply) :
    Except BlockError (PricedPayer cfg env index tx ready × TxState m) :=
  match reply with
  | .error problem => .error problem
  | .ok (effective, maximum) => .ok (⟨admitted, blob, effective, maximum, payer, priced⟩, reached)

/-- Projecting the certified payer gives the plain pricing reply. -/
private theorem certifyPayerPrice_map {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (index : Nat) (tx : Transaction) (ready : BlobFeeReady cfg.gas tx)
    (admitted : AcceptedIntrinsic cfg tx) (blob : U64) (payer : Account) (reached : TxState m)
    (reply : Except BlockError (Nat × Nat))
    (priced : priceAndCheckPayer cfg.gas env index tx blob payer ready = reply) :
    (certifyPayerPrice cfg env index tx ready admitted blob payer reached reply priced).map
      (fun (value, tracker) ↦
        (value.admitted, value.blobGas, value.effective, value.maximum, value.account, tracker)) =
    reply.map (fun (effective, maximum) ↦
      (admitted, blob, effective, maximum, payer, reached)) := by
  cases reply with
  | error problem => rfl
  | ok pair => cases pair; rfl

/-- Carry the exact payer check success through the same recovery, capacity and read action. -/
private def beginAdmissionWithPricedPayer {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) :
    m (Except BlockError (PricedPayer cfg env index tx ready × TxState m)) := do
  match ← beginAdmissionThroughCapacity cfg blobMaximum env output tx index block chain recover
      width executionFits stateFits blobFits with
  | .error problem => pure (.error problem)
  | .ok (admitted, blob, payer, reached) =>
    pure (certifyPayerPrice cfg env index tx ready admitted blob payer reached
      (priceAndCheckPayer cfg.gas env index tx blob payer ready) rfl)

/-- The debit reread needs equality of the observed and admitted balances. -/
private theorem PricedPayer.coversObservedDebit {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) (index : Nat) (tx : Transaction)
    (ready : BlobFeeReady cfg.gas tx) (payer : PricedPayer cfg env index tx ready)
    (observed : Account) (balance_eq : observed.balance = payer.account.balance) :
    let executionFee := allocationGasLimit tx * payer.effective
    let blobFee := actualBlobFee cfg.gas env.excessBlobGas payer.blobGas tx ready
    executionFee ≤ observed.balance.toNat ∧ blobFee ≤ observed.balance.toNat - executionFee := by
  simp only [balance_eq]
  exact admittedPayer_coversUpfront cfg.gas env index tx payer.blobGas payer.account ready
    payer.effective payer.maximum payer.priced

/-- Erasing the price certificate preserves the whole action and its reached tracker. -/
private theorem beginAdmissionWithPricedPayer_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState m)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () → m (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) :
    (fun result ↦ result.map (fun (payer, reached) ↦
      (payer.admitted, payer.blobGas, payer.effective, payer.maximum, payer.account, reached))) <$>
      beginAdmissionWithPricedPayer cfg blobMaximum env output tx index block chain recover
        width executionFits stateFits blobFits ready =
    beginAdmissionThroughPricing cfg blobMaximum env output tx index block chain recover width
      executionFits stateFits blobFits ready := by
  simp only [beginAdmissionWithPricedPayer, beginAdmissionThroughPricing, map_bind]
  congr 1
  funext result
  rcases result with problem | ⟨admitted, blob, account, reached⟩
  · simp [Except.map]
  · simp only [map_pure, certifyPayerPrice_map]

/-- A payer reread retains the actual reached tracker and identifies the observed balance. -/
private abbrev DebitRead (m : Type → Type) (admittedBalance : U256) :=
  { observed : Account × TxState m // observed.1.balance = admittedBalance }

/-- A concrete read may carry the local balance equality for each reached successful reply. -/
private def certifyDebitReadId (started : TxState Id) (sender : Address) (balance : U256)
    (agrees : ∀ observed reached, ((getAccount sender).run started).run = .ok (observed, reached) →
      observed.balance = balance) :
    Except StateError (DebitRead Id balance) :=
  match result : ((getAccount sender).run started).run with
  | .error problem => .error problem
  | .ok (observed, reached) => .ok ⟨(observed, reached), agrees observed reached result⟩

/-- Attaching the local equality leaves the full concrete payer observation unchanged. -/
private theorem certifyDebitReadId_project (started : TxState Id) (sender : Address)
    (balance : U256)
    (agrees : ∀ observed reached, ((getAccount sender).run started).run = .ok (observed, reached) →
      observed.balance = balance) :
    (certifyDebitReadId started sender balance agrees).map Subtype.val =
      ((getAccount sender).run started).run := by
  unfold certifyDebitReadId
  split <;> first | rfl | rename_i result; exact result.symm

/-- Debit after the reached payer reread. Its local equality carries the admission
bounds to that observed balance. The nonce update precedes the balance write.
EELS `src/ethereum/forks/amsterdam/fork.py:947–962`. -/
private def debitPricedPayer {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (index : Nat) (tx : Transaction) (ready : BlobFeeReady cfg.gas tx)
    (payer : PricedPayer cfg env index tx ready)
    (read : m (Except StateError (DebitRead m payer.account.balance))) :
    m (Except StateError (TxState m)) := do
  match ← read with
  | .error problem => pure (.error problem)
  | .ok result =>
    let observed := result.val.1
    let executionFee := allocationGasLimit tx * payer.effective
    let blobFee := actualBlobFee cfg.gas env.excessBlobGas payer.blobGas tx ready
    have fits := payer.coversObservedDebit cfg env index tx ready observed result.property
    match ← ((writePayerDebit payer.admitted.sender observed executionFee blobFee
          fits.1 fits.2).run result.val.2).run with
    | .error problem => pure (.error problem)
    | .ok (_, reached) => pure (.ok reached)

/-- A read failure ends the debit before either write. -/
private theorem debitPricedPayer_readRejected {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) (index : Nat) (tx : Transaction)
    (ready : BlobFeeReady cfg.gas tx) (payer : PricedPayer cfg env index tx ready)
    (read : m (Except StateError (DebitRead m payer.account.balance))) (problem : StateError)
    (rejected : read = pure (.error problem)) :
    debitPricedPayer cfg env index tx ready payer read = pure (.error problem) := by
  simp only [debitPricedPayer, rejected, pure_bind]

/-- For the concrete Id provider, the account answer depends on the block and the
revertible overlays. Observation-only changes are erased from this comparison. -/
private theorem getAccount_answer_congr (sender : Address) (before after : TxState Id)
    (block : after.block = before.block) (revertible : after.rev = before.rev) :
    (((getAccount sender).run after).run).map Prod.fst =
      (((getAccount sender).run before).run).map Prod.fst := by
  have txLookup : after.rev.accountWrites[sender]? = before.rev.accountWrites[sender]? :=
    congrArg (fun rev ↦ rev.accountWrites[sender]?) revertible
  have blockLookup : after.block.accountWrites[sender]? = before.block.accountWrites[sender]? :=
    congrArg (fun state ↦ state.accountWrites[sender]?) block
  have provider :
      after.block.preState.getAccount? sender = before.block.preState.getAccount? sender :=
    congrArg (fun state ↦ state.preState.getAccount? sender) block
  have consts : after.block.consts = before.block.consts :=
    congrArg (fun state ↦ state.consts) block
  rw [getAccount_action, getAccount_action, consts]
  cases txEntry : before.rev.accountWrites[sender]? with
  | some value =>
    rw [getAccountOptional_of_tx after sender value (txLookup.trans txEntry),
      getAccountOptional_of_tx before sender value txEntry]
    rfl
  | none =>
    rw [getAccountOptional_of_missing after sender (txLookup.trans txEntry),
      getAccountOptional_of_missing before sender txEntry]
    let markedAfter : TxState Id :=
      { after with obs.accountReads := after.obs.accountReads.insert sender }
    let markedBefore : TxState Id :=
      { before with obs.accountReads := before.obs.accountReads.insert sender }
    have provider : markedAfter.block.preState.getAccount? sender =
        markedBefore.block.preState.getAccount? sender := provider
    cases blockEntry : before.block.accountWrites[sender]? with
    | some value =>
      rw [getPreStateAccountOptional_of_block markedAfter sender value
          (blockLookup.trans blockEntry),
        getPreStateAccountOptional_of_block markedBefore sender value blockEntry]
      rfl
    | none =>
      rw [getPreStateAccountOptional_of_missing markedAfter sender (blockLookup.trans blockEntry),
        getPreStateAccountOptional_of_missing markedBefore sender blockEntry, provider]
      cases markedBefore.block.preState.getAccount? sender <;> rfl

/-- At Id, the successful sender and code observations preserve the account lookup
inputs. The actual debit reread therefore returns the admitted account. -/
private theorem payerReread_afterCodeId (sender : Address)
    (started afterAccount afterCode : TxState Id) (payer observed : Account)
    (code : ByteArray) (reached : TxState Id)
    (accountRead : ((getAccount sender).run started).run = .ok (payer, afterAccount))
    (codeRead : ((getCode payer.codeHash).run afterAccount).run = .ok (code, afterCode))
    (reread : ((getAccount sender).run afterCode).run = .ok (observed, reached)) :
    observed = payer := by
  have accountFields := getAccount_frames started sender payer afterAccount accountRead
  have codeFields := getCode_frames afterAccount payer.codeHash code afterCode codeRead
  have same := getAccount_answer_congr sender started afterCode
    (codeFields.1.trans accountFields.1) (codeFields.2.1.trans accountFields.2.1)
  rw [accountRead, reread] at same
  exact Except.ok.inj same

/-- A successful capacity-and-read action at Id carries the reached account observation. -/
private theorem checkCapacityThenRead_observedId
    (cfg : BlockConfig Id) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (admitted : AcceptedIntrinsic cfg tx) (started : TxState Id)
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (blob : U64) (payer : Account) (reached : TxState Id)
    (accepted : checkCapacityThenRead cfg blobMaximum env output tx index admitted started width
      executionFits stateFits blobFits = .ok (blob, payer, reached)) :
    ((getAccount admitted.sender).run started).run = .ok (payer, reached) := by
  unfold checkCapacityThenRead at accepted
  dsimp only at accepted
  split at accepted
  · cases accepted
  · cases observed : ((getAccount admitted.sender).run started).run with
    | error problem => simp [observed, Bind.bind] at accepted
    | ok pair =>
      rcases pair with ⟨account, tracker⟩
      simp [observed, Bind.bind, Id.instMonad] at accepted
      obtain ⟨_, rfl, rfl⟩ := accepted
      rfl

/-- At Id, successful pricing retains the exact earlier observation of the admitted account. -/
private theorem beginAdmissionWithPricedPayer_observedId
    (cfg : BlockConfig Id) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState Id)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () →
        Id (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) (payer : PricedPayer cfg env index tx ready)
    (reached : TxState Id)
    (accepted : beginAdmissionWithPricedPayer cfg blobMaximum env output tx index block chain
      recover width executionFits stateFits blobFits ready = .ok (payer, reached)) :
    ∃ (started : TxState Id),
      ((getAccount payer.admitted.sender).run started).run =
        Except.ok (payer.account, reached) := by
  have erased := beginAdmissionWithPricedPayer_eq cfg blobMaximum env output tx index block
    chain recover width executionFits stateFits blobFits ready
  rw [accepted] at erased
  change Except.ok
      (payer.admitted, payer.blobGas, payer.effective, payer.maximum, payer.account, reached) =
    beginAdmissionThroughPricing cfg blobMaximum env output tx index block chain recover
      width executionFits stateFits blobFits ready at erased
  unfold beginAdmissionThroughPricing beginAdmissionThroughCapacity at erased
  cases begun : beginTransactionAdmission cfg env.chainId tx index block chain recover with
  | error problem => simp [begun, Bind.bind, Id.instMonad] at erased
  | ok pair =>
    rcases pair with ⟨admitted, started⟩
    cases checked : checkCapacityThenRead cfg blobMaximum env output tx index admitted started
        width executionFits stateFits blobFits with
    | error problem => simp [begun, checked, Except.map, Bind.bind, Id.instMonad] at erased
    | ok result =>
      rcases result with ⟨blob, account, observed⟩
      have priceResult : Except.ok (payer.admitted, payer.blobGas, payer.effective,
          payer.maximum, payer.account, reached) =
            (priceAndCheckPayer cfg.gas env index tx blob account ready).map
              (fun (effective, maximum) ↦
                (admitted, blob, effective, maximum, account, observed)) := by
        simpa only [begun, checked, Bind.bind, Pure.pure, Id.instMonad, Except.map] using erased
      cases priced : priceAndCheckPayer cfg.gas env index tx blob account ready with
      | error problem => simp only [priced, Except.map, reduceCtorEq] at priceResult
      | ok fee =>
        rcases fee with ⟨effective, maximum⟩
        simp only [priced, Except.map, Except.ok.injEq, Prod.mk.injEq] at priceResult
        obtain ⟨adm, _, _, _, acct, tracker⟩ := priceResult
        rw [adm, acct, tracker]
        exact ⟨started, checkCapacityThenRead_observedId cfg blobMaximum env output tx index
          admitted started width executionFits stateFits blobFits blob account observed checked⟩

/-- Passing the sender-code predicate identifies the actual successful code observation. -/
private theorem checkPayerCode_observedId (index : Nat) (payer : Account)
    (started reached : TxState Id) (accepted : checkPayerCode index payer started = .ok reached) :
    ∃ code, ((getCode payer.codeHash).run started).run = Except.ok (code, reached) := by
  unfold checkPayerCode at accepted
  cases read : ((getCode payer.codeHash).run started).run with
  | error problem => simp [read, Bind.bind] at accepted
  | ok pair =>
    rcases pair with ⟨code, observed⟩
    simp only [Bind.bind, read] at accepted
    split at accepted
    · cases accepted
    · cases accepted
      exact ⟨code, rfl⟩

/-- Carry the exact sender observations into the concrete certified payer reread. -/
private theorem pricedPayerReread_agreesId
    (cfg : BlockConfig Id) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState Id)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () →
        Id (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat) (ready : BlobFeeReady cfg.gas tx)
    (payer : PricedPayer cfg env index tx ready) (afterAccount afterCode : TxState Id)
    (priced : beginAdmissionWithPricedPayer cfg blobMaximum env output tx index block chain
      recover width executionFits stateFits blobFits ready = .ok (payer, afterAccount))
    (senderAccepted : checkPayerCode index payer.account afterAccount = .ok afterCode)
    (observed : Account) (reached : TxState Id)
    (reread : ((getAccount payer.admitted.sender).run afterCode).run = .ok (observed, reached)) :
    observed.balance = payer.account.balance := by
  obtain ⟨started, accountRead⟩ := beginAdmissionWithPricedPayer_observedId cfg blobMaximum env
    output tx index block chain recover width executionFits stateFits blobFits ready payer
    afterAccount priced
  obtain ⟨code, codeRead⟩ :=
    checkPayerCode_observedId index payer.account afterAccount afterCode senderAccepted
  exact congrArg Account.balance (payerReread_afterCodeId payer.admitted.sender started
    afterAccount afterCode payer.account observed code reached accountRead codeRead reread)

/-- Prepare the VM environment and debit its payer in the concrete `Id` execution.
The allocation and environment hashes precede the debit, as in EELS
`src/ethereum/forks/amsterdam/fork.py:1051–1053`. -/
private def prepareDebitedTransactionId
    (cfg : BlockConfig Id) (blobMaximum : U64) (env : BlockEnvironment) (output : BlockOutput)
    (tx : Transaction) (index : Nat) (block : BlockState Id)
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () →
        Id (Except BlockError Address))
    (width : BlobRequestFits cfg tx) (executionFits : output.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : output.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : output.blobGasUsed.toNat ≤ blobMaximum.toNat) (ready : BlobFeeReady cfg.gas tx) :
    Except BlockError (TransactionEnvironment × AddrSet × TxState Id) :=
  match priced : beginAdmissionWithPricedPayer cfg blobMaximum env output tx index block chain
      recover width executionFits stateFits blobFits ready with
  | .error problem => .error problem
  | .ok (payer, afterAccount) =>
    match senderAccepted : checkPayerCode index payer.account afterAccount with
    | .error problem => .error problem
    | .ok afterCode =>
      let built := buildAdmittedTransactionEnvironment cfg tx index payer.effective
        payer.admitted payer.account
      let read := certifyDebitReadId afterCode payer.admitted.sender payer.account.balance
        (pricedPayerReread_agreesId cfg blobMaximum env output tx index block chain recover
          width executionFits stateFits blobFits ready payer afterAccount afterCode priced
          senderAccepted)
      match debitPricedPayer cfg env index tx ready payer read with
      | .error problem => .error (BlockError.ofStateError problem)
      | .ok reached => .ok (built.1, built.2, reached)

/-- Enter the concrete debit with the exact receipt-indexed counters and provider. -/
private def prepareRegisteredDebitId
    (cfg : BlockConfig Id) (blobMaximum : U64) (env : BlockEnvironment) (tx : Transaction)
    (index : Nat) (registered : IndexedReceipt Id (index + 1))
    (chain : admitTransactionChainId env.chainId index tx = .ok ())
    (recover : (candidate : Transaction) →
      admitTransactionChainId env.chainId index candidate = .ok () →
        Id (Except BlockError Address))
    (width : BlobRequestFits cfg tx)
    (executionFits : registered.val.val.1.blockGasUsed ≤ env.blockGasLimit)
    (stateFits : registered.val.val.1.blockStateGasUsed ≤ env.blockGasLimit)
    (blobFits : registered.val.val.1.blobGasUsed.toNat ≤ blobMaximum.toNat)
    (ready : BlobFeeReady cfg.gas tx) :
    Except BlockError (TransactionEnvironment × AddrSet × TxState Id) :=
  prepareDebitedTransactionId cfg blobMaximum env registered.val.val.1 tx index
    registered.val.val.2.1 chain recover width executionFits stateFits blobFits ready

/-- An accepted legacy or access-list gas price covers the base fee. -/
private theorem plainPrice_base_le (gasPrice base effective : Nat)
    (accepted : (if gasPrice < base then
      (.error .gasPriceBelowBaseFee : Except EffectiveGasPriceError Nat) else .ok gasPrice) =
        .ok effective) :
    base ≤ effective := by
  split at accepted
  · cases accepted
  · rename_i fits
    cases accepted
    exact Nat.le_of_not_gt fits

/-- An accepted capped price covers the base fee. -/
private theorem cappedPrice_base_le (priority maxFee base effective : Nat)
    (accepted : (if maxFee < base then
      (.error (.insufficientMaxFeePerGas maxFee base) : Except EffectiveGasPriceError Nat)
      else .ok (base + min priority (maxFee - base))) = .ok effective) :
    base ≤ effective := by
  split at accepted
  · cases accepted
  · cases accepted
    exact Nat.le_add_right _ _

/-- The selected effective price covers the base fee on each successful variant. -/
private theorem acceptedEffectivePrice_base_le (tx : Transaction) (base effective : Nat)
    (accepted : calculateEffectiveGasPrice tx base = .ok effective) : base ≤ effective := by
  rw [calculateEffectiveGasPrice_eq] at accepted
  cases tx with
  | legacy tx => exact plainPrice_base_le tx.gasPrice base effective accepted
  | accessList tx => exact plainPrice_base_le tx.gasPrice base effective accepted
  | feeMarket tx =>
    exact cappedPrice_base_le tx.maxPriorityFeePerGas tx.maxFeePerGas base effective accepted
  | blob tx =>
    exact cappedPrice_base_le tx.maxPriorityFeePerGas tx.maxFeePerGas base effective accepted
  | setCode tx =>
    exact cappedPrice_base_le tx.maxPriorityFeePerGas tx.maxFeePerGas base effective accepted

/-- The accepted payer supplies the original execution debit and base-fee bounds
needed for settlement. These bounds use the original balance before the debit. -/
private theorem PricedPayer.settlementFees {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (env : BlockEnvironment) (index : Nat) (tx : Transaction)
    (ready : BlobFeeReady cfg.gas tx) (payer : PricedPayer cfg env index tx ready) :
    allocationGasLimit tx * payer.effective ≤ payer.account.balance.toNat ∧
      env.baseFeePerGas ≤ payer.effective := by
  refine ⟨(payer.coversObservedDebit cfg env index tx ready payer.account rfl).1, ?_⟩
  have accepted := payer.priced
  rw [priceAndCheckPayer_eq] at accepted
  cases price : calculateEffectiveGasPrice tx env.baseFeePerGas with
  | error problem => simp [price, Except.mapError, Bind.bind, Except.bind] at accepted
  | ok effective =>
    cases fees : maximumFeeWithBlob cfg.gas env.excessBlobGas index
        (calculateMaxGasFee tx (allocationGasLimit tx)) payer.blobGas tx ready with
    | error problem => simp [price, fees, Except.mapError, Bind.bind, Except.bind] at accepted
    | ok maximum =>
      cases nonce : checkNonce tx payer.account.nonce with
      | error problem =>
        simp [price, fees, nonce, Except.mapError, Bind.bind, Except.bind] at accepted
      | ok acceptedNonce =>
        cases acceptedNonce
        by_cases short : payer.account.balance.toNat < maximum + (payerValue tx).toNat
        · simp [price, fees, nonce, short, Except.mapError, Bind.bind, Except.bind] at accepted
        · simp [price, fees, nonce, short, Except.mapError, Bind.bind, Except.bind] at accepted
          rw [← accepted.1]
          exact acceptedEffectivePrice_base_le tx env.baseFeePerGas effective price

/-- The reached debit, VM input and original fee information needed at settlement. -/
private structure FundedTransaction (m : Type → Type) (env : BlockEnvironment) where
  context : TransactionEnvironment
  paid : AddrSet
  tracker : TxState m
  payerBalance : U256
  blobGas : U64
  executionDebit : context.gasLimit * context.effectiveGasPrice ≤ payerBalance.toNat
  baseFits : env.baseFeePerGas ≤ context.effectiveGasPrice
  floorFits : context.calldataFloor ≤ context.gasLimit

/-- The reached fee proof supplies the debit and base-fee bounds, and static
admission supplies the calldata floor bound carried by the environment. -/
private def packFundedTransaction {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (index : Nat) (tx : Transaction) (ready : BlobFeeReady cfg.gas tx)
    (payer : PricedPayer cfg env index tx ready)
    (prepared : { value : TransactionEnvironment × AddrSet //
      PreparedEnvironmentFields cfg tx payer.effective payer.admitted value.1 })
    (reached : TxState m) : FundedTransaction m env :=
  have fees := payer.settlementFees cfg env index tx ready
  have floor := (validateTransaction_ok_bounds cfg tx payer.admitted.sender payer.admitted.cost
    payer.admitted.admitted).2.2.1
  { context := prepared.val.1
    paid := prepared.val.2
    tracker := reached
    payerBalance := payer.account.balance
    blobGas := payer.blobGas
    executionDebit := by rw [prepared.property.gasLimit, prepared.property.price]; exact fees.1
    baseFits := by rw [prepared.property.price]; exact fees.2
    floorFits := by rw [prepared.property.floor, prepared.property.gasLimit]; exact floor }

/-- Build the environment (the creation address query when creating, then the transaction
hash), then run the supplied certified reread and debit. A reread or debit failure maps
through `BlockError.ofStateError`. EELS `src/ethereum/forks/amsterdam/fork.py:577–624,947–962`. -/
private def fundAfterPayerChecks {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : BlockConfig m)
    (env : BlockEnvironment) (index : Nat) (tx : Transaction) (ready : BlobFeeReady cfg.gas tx)
    (payer : PricedPayer cfg env index tx ready)
    (read : m (Except StateError (DebitRead m payer.account.balance))) :
    m (Except BlockError (FundedTransaction m env)) := do
  let prepared ←
    buildCertifiedTransactionEnvironment cfg tx index payer.effective payer.admitted payer.account
  match ← debitPricedPayer cfg env index tx ready payer read with
  | .error problem => pure (.error (BlockError.ofStateError problem))
  | .ok reached => pure (.ok (packFundedTransaction cfg env index tx ready payer prepared reached))

/-- The certified continuation projects to the complete original construction and debit action. -/
private theorem fundAfterPayerChecks_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m]
    (cfg : BlockConfig m) (env : BlockEnvironment) (index : Nat) (tx : Transaction)
    (ready : BlobFeeReady cfg.gas tx) (payer : PricedPayer cfg env index tx ready)
    (read : m (Except StateError (DebitRead m payer.account.balance))) :
    (fun reply ↦ reply.map (fun entry ↦ (entry.context, entry.paid, entry.tracker))) <$>
        fundAfterPayerChecks cfg env index tx ready payer read = (do
      let built ← buildAdmittedTransactionEnvironment cfg tx index payer.effective payer.admitted
        payer.account
      match ← debitPricedPayer cfg env index tx ready payer read with
      | .error problem => pure (.error (BlockError.ofStateError problem))
      | .ok reached => pure (.ok (built.1, built.2, reached))) := by
  unfold fundAfterPayerChecks
  rw [map_bind, ← buildCertifiedTransactionEnvironment_erases, bind_map_left]
  congr 1
  funext prepared
  rw [map_bind]
  congr 1
  funext reply
  cases reply <;> simp only [map_pure, Except.map, packFundedTransaction]

/-- Under concrete pure Keccak, a reached reread fixes the complete funding
reply and final outer state obtained by resuming with that reread reply. -/
private theorem fundAfterPayerChecks_of_reached_read {σ : Type}
    [KeccakQuery (_root_.StateM σ)]
    (concrete : ∀ input, KeccakQuery.keccak (m := _root_.StateM σ) input =
      pure (Id.run (KeccakQuery.keccak (m := Id) input)))
    (cfg : BlockConfig (_root_.StateM σ)) (env : BlockEnvironment) (index : Nat)
    (tx : Transaction) (ready : BlobFeeReady cfg.gas tx)
    (payer : PricedPayer cfg env index tx ready)
    (read :
      _root_.StateM σ (Except StateError (DebitRead (_root_.StateM σ) payer.account.balance)))
    (reply : Except StateError (DebitRead (_root_.StateM σ) payer.account.balance))
    (start reached : σ) (observed : read.run start = (reply, reached)) :
    (fundAfterPayerChecks cfg env index tx ready payer read).run start =
      (fundAfterPayerChecks cfg env index tx ready payer (pure reply)).run reached := by
  have runBind {α β : Type} (head : _root_.StateM σ α) (next : α → _root_.StateM σ β)
      (state : σ) : (head >>= next).run state =
        let (value, after) := head.run state
        (next value).run after := rfl
  obtain ⟨prepared, built⟩ := buildCertifiedTransactionEnvironment_pure concrete cfg tx index
    payer.effective payer.admitted payer.account
  have debit : (debitPricedPayer cfg env index tx ready payer read).run start =
      (debitPricedPayer cfg env index tx ready payer (pure reply)).run reached := by
    simp only [debitPricedPayer, runBind, observed] <;> rfl
  simp only [fundAfterPayerChecks, built, pure_bind, runBind, debit]

/-- Settlement premises supplied for the reached checked runner result. -/
private structure ReachedRegisteredSettlement {m : Type → Type} (env : BlockEnvironment)
    (position : Nat) (registered : IndexedReceipt m position)
    (funded : FundedTransaction m env) (output : TransactionOutput) : Prop where
  /-- The reached refund counter fits its settlement word. -/
  refundFits : output.refundCounter < 2 ^ 256
  /-- The returned gas fits the funded transaction limit. -/
  returned : output.gasLeft + output.stateGasLeft ≤ funded.context.gasLimit
  /-- Positive state usage fits the gas actually consumed. -/
  stateFits : output.stateGasUsed.toNat ≤
    funded.context.gasLimit - output.gasLeft - output.stateGasLeft
  /-- Adding this transaction's blob gas fits the block counter. -/
  blobFits : registered.val.val.1.blobGasUsed.toNat + funded.blobGas.toNat < 2 ^ 64
  /-- The reached receipt is encodable for every bloom. -/
  receiptFits : ∀ bloom : Bloom, Rlp.Encodable (RlpEncode.toRlp ({
    succeeded := output.error.isNone
    cumulativeGasUsed := registered.val.val.1.cumulativeGasUsed +
      (settleOutput funded.context output returned stateFits funded.floorFits).gasUsed
    bloom := bloom
    logs := output.logs.toList.toArray } : Receipt))

/-- Settle the reached runner world with the payer's debit and the dense receipt index.
EELS `src/ethereum/forks/amsterdam/fork.py:1057–1093`. -/
private def settleReachedRegistered {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : BlockEnvironment) (position : Nat) (registered : IndexedReceipt m position)
    (transaction : Transaction) (funded : FundedTransaction m env) (output : TransactionOutput)
    (world : VmWorld m) (ordered : List Address)
    (facts : ReachedRegisteredSettlement env position registered funded output) :
    BlockM m (IndexedReceipt m position) :=
  settleIndexed env funded.context output position registered transaction world.tx
    { payerBalance := funded.payerBalance
      executionDebit := funded.executionDebit
      baseFits := funded.baseFits
      refundFits := facts.refundFits
      returned := facts.returned
      stateFits := facts.stateFits
      floorFits := funded.floorFits }
    funded.blobGas facts.blobFits ordered facts.receiptFits

/-- A checked action that is the outer success projection of a typed action. -/
private def IsTypedSettlementAction {m : Type → Type} [Monad m] {α : Type}
    (action : BlockM m α) : Prop :=
  ∃ typed : m (Except BlockError α), action.run.run = Except.ok <$> typed

/-- Typed settlement actions are closed under bind. -/
private theorem isTypedSettlementAction_bind {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (head : BlockM m α) (next : α → BlockM m β)
    (headTyped : IsTypedSettlementAction head)
    (nextTyped : ∀ value, IsTypedSettlementAction (next value)) :
    IsTypedSettlementAction (head >>= next) := by
  obtain ⟨step, stepEq⟩ := headTyped
  let following := fun value ↦ Classical.choose (nextTyped value)
  refine ⟨(do
    match ← step with
    | .error problem => pure (.error problem)
    | .ok value => following value), ?_⟩
  rw [ExceptT.run_bind, ExceptT.run_bind, stepEq, bind_map_left, map_bind]
  congr 1
  funext result
  cases result with
  | error problem => simp only [ExceptT.run_pure, map_pure]
  | ok value => exact Classical.choose_spec (nextTyped value)

/-- A base action lifted through both checked layers is typed. -/
private theorem isTypedSettlementAction_lift {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (action : m α) :
    IsTypedSettlementAction (ExceptT.lift (ExceptT.lift action)) := by
  refine ⟨Except.ok <$> action, ?_⟩
  simp only [ExceptT.run_lift, map_eq_pure_bind, ExceptT.run_bind, ExceptT.run_pure, bind_assoc,
    pure_bind]

/-- Ordered clearing followed by the BAL update is a typed settlement action. -/
private theorem finishCertifiedTransactionWith_isTyped {m : Type → Type} [Monad m]
    [LawfulMonad m] {α : Type} (acc : BlockAcc m) (ordered : List Address) (tx : TxState m)
    (complete : (reached : BlockAcc m) → reached.1 = acc.1 → α) :
    IsTypedSettlementAction (finishCertifiedTransactionWith acc ordered tx complete) := by
  refine ⟨(do
    match ← ((ordered.forM clearAccountPreservingBalance : StateM m Unit).run tx).run with
    | .error fault => pure (.error (BlockError.ofStateError fault))
    | .ok ((), cleared) =>
      match ← updateBuilderFromTx acc.2.2 cleared with
      | .error fault => pure (.error (BlockError.ofBalUpdateError fault))
      | .ok (nextBuilder, observed) =>
        pure (.ok (complete (acc.1, (incorporateTxIntoBlock observed).1, nextBuilder) rfl))), ?_⟩
  rw [finishCertifiedTransactionWith.eq_def, ExceptT.run_mk, ExceptT.run_mk, map_bind]
  congr 1
  funext result
  rcases result with fault | ⟨⟨⟩, cleared⟩
  · simp only [map_pure]
  · dsimp only
    rw [map_bind]
    congr 1
    funext result
    rcases result with fault | ⟨builder, observed⟩ <;> simp only [map_pure]

/-- Certified settlement returns a typed result in the original lawful base action. -/
private theorem settleReachedRegistered_lawfulTyped {m : Type → Type} [Monad m] [LawfulMonad m]
    [KeccakQuery m] (env : BlockEnvironment) (position : Nat)
    (registered : IndexedReceipt m position) (transaction : Transaction)
    (funded : FundedTransaction m env) (output : TransactionOutput) (world : VmWorld m)
    (ordered : List Address)
    (facts : ReachedRegisteredSettlement env position registered funded output) :
    IsTypedSettlementAction
      (settleReachedRegistered env position registered transaction funded output world ordered
        facts) := by
  rw [settleReachedRegistered.eq_def, settleIndexed.eq_def]
  unfold settleTransactionTailCertifiedWith
  apply isTypedSettlementAction_bind
  · let settlement :=
      settleOutput funded.context output facts.returned facts.stateFits funded.floorFits
    have fees := settledFeeWidths funded.context.gasLimit funded.context.calldataFloor
      output.gasLeft output.stateGasLeft funded.context.effectiveGasPrice
      (U256.ofNat output.refundCounter) output.stateGasUsed funded.payerBalance facts.returned
      facts.stateFits funded.floorFits funded.executionDebit env.baseFeePerGas
    let pay := disburseSettledFees (m := m) funded.context.origin env.coinbase settlement
      funded.context.effectiveGasPrice env.baseFeePerGas funded.baseFits fees.1 fees.2
    refine ⟨(do
      match ← (pay.run world.tx).run with
      | .error problem => pure (.error (BlockError.ofStateError problem))
      | .ok ((), reached) => pure (.ok reached)), ?_⟩
    rw [ExceptT.run_mk, ExceptT.run_mk, map_bind]
    dsimp only
    congr 1
    funext result
    rcases result with problem | ⟨⟨⟩, reached⟩ <;> simp only [map_pure]
  · intro afterFees
    apply isTypedSettlementAction_bind
    · exact isTypedSettlementAction_lift _
    · intro receipt
      exact finishCertifiedTransactionWith_isTyped _ _ _ _

/-- Run a supplied checked executor once from the funded tracker. If it returns a frame
result, settle on its reached world and state. EELS
`src/ethereum/forks/amsterdam/fork.py:1055–1093`. -/
private def executeReachedRegistered {σ : Type}
    [KeccakQuery (_root_.StateM σ)]
    (config : BlockConfig (_root_.StateM σ)) (env : BlockEnvironment)
    (position : Nat) (registered : IndexedReceipt (_root_.StateM σ) position)
    (transaction : Transaction)
    (prepare : Except BlockError (FundedTransaction (_root_.StateM σ) env) × σ)
    (execute : RunnerEnv (_root_.StateM σ) → BlockEnvironment → TransactionEnvironment →
      AddrSet → VmWorld (_root_.StateM σ) →
      _root_.StateM σ
        (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld (_root_.StateM σ))))
    (ordered : TransactionOutput → List Address)
    (certify : ∀ funded start output paid world reached,
      prepare = (.ok funded, start) →
      (execute config.runnerEnv env funded.context funded.paid ⟨funded.tracker⟩).run start =
        (.ok (.ok ((output, paid), world)), reached) →
      ReachedRegisteredSettlement env position registered funded output) :
    CheckedResult BlockError (IndexedReceipt (_root_.StateM σ) position) × σ :=
  match prepare with
  | (.error problem, reached) => (.ok (.error problem), reached)
  | (.ok funded, start) =>
    match executed :
      (execute config.runnerEnv env funded.context funded.paid ⟨funded.tracker⟩).run start with
    | (.error internal, reached) => (.error internal, reached)
    | (.ok (.error fault), reached) => (.ok (.error (BlockError.ofVmFault fault)), reached)
    | (.ok (.ok ((output, paid), world)), reached) =>
      let facts := certify funded start output paid world reached rfl executed
      (settleReachedRegistered env position registered transaction funded output world
        (ordered output) facts).run.run.run reached

/-- The settlement action returns a typed result, never an outer error, from `start`. -/
private def settlementReturnsTyped {σ α : Type} (action : BlockM (_root_.StateM σ) α)
    (start : σ) : Prop :=
  ∃ (outcome : Except BlockError α) (reached : σ),
    action.run.run.run start = (.ok outcome, reached)

/-- Certified settlement stays in the typed channel through the reached fee,
receipt, clearing and BAL actions. The final state is the state of that run. -/
private theorem settleReachedRegistered_returnsTyped {σ : Type}
    [KeccakQuery (_root_.StateM σ)] (env : BlockEnvironment) (position : Nat)
    (registered : IndexedReceipt (_root_.StateM σ) position)
    (transaction : Transaction) (funded : FundedTransaction (_root_.StateM σ) env)
    (output : TransactionOutput) (world : VmWorld (_root_.StateM σ)) (ordered : List Address)
    (facts : ReachedRegisteredSettlement env position registered funded output) (start : σ) :
    settlementReturnsTyped
      (settleReachedRegistered env position registered transaction funded output world ordered
        facts)
      start := by
  obtain ⟨typed, projects⟩ :=
    settleReachedRegistered_lawfulTyped env position registered transaction funded output world
      ordered facts
  refine ⟨(typed.run start).1, (typed.run start).2, ?_⟩
  rw [projects]
  rfl

/-- An outer error in the registered step comes from the actual funded runner.
The equivalence preserves the runner's error and exact reached state. -/
private theorem executeReachedRegistered_internalError_iff {σ : Type}
    [KeccakQuery (_root_.StateM σ)]
    (config : BlockConfig (_root_.StateM σ)) (env : BlockEnvironment)
    (position : Nat) (registered : IndexedReceipt (_root_.StateM σ) position)
    (transaction : Transaction)
    (prepare : Except BlockError (FundedTransaction (_root_.StateM σ) env) × σ)
    (execute : RunnerEnv (_root_.StateM σ) → BlockEnvironment → TransactionEnvironment →
      AddrSet → VmWorld (_root_.StateM σ) →
      _root_.StateM σ
        (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld (_root_.StateM σ))))
    (ordered : TransactionOutput → List Address)
    (certify : ∀ funded start output paid world reached,
      prepare = (.ok funded, start) →
      (execute config.runnerEnv env funded.context funded.paid ⟨funded.tracker⟩).run start =
        (.ok (.ok ((output, paid), world)), reached) →
      ReachedRegisteredSettlement env position registered funded output)
    (problem : InternalError) (finish : σ) :
    executeReachedRegistered config env position registered transaction prepare execute ordered
      certify = (.error problem, finish) ↔
      ∃ (funded : FundedTransaction (_root_.StateM σ) env) (start : σ),
        prepare = (.ok funded, start) ∧
        (execute config.runnerEnv env funded.context funded.paid ⟨funded.tracker⟩).run start =
          (.error problem, finish) := by
  rw [executeReachedRegistered.eq_def]
  obtain ⟨rejected | funded, start⟩ := prepare
  · constructor
    · intro impossible
      cases impossible
    · rintro ⟨_, _, impossible, _⟩
      cases impossible
  · dsimp only
    constructor
    · intro completed
      split at completed
      next actual reached executed =>
        cases completed
        exact ⟨funded, start, rfl, executed⟩
      next fault reached executed =>
        cases completed
      next output paid world reached executed =>
        obtain ⟨outcome, finish, observed⟩ := settleReachedRegistered_returnsTyped env position
          registered transaction funded output world (ordered output)
          (certify funded start output paid world reached rfl executed) reached
        rw [observed] at completed
        cases completed
    · rintro ⟨actual, entered, prepared, executed⟩
      have actualEq : funded = actual := Except.ok.inj (congrArg Prod.fst prepared)
      have enteredEq : start = entered := congrArg Prod.snd prepared
      subst actual
      subst entered
      split
      next actual reached observed =>
        rw [observed] at executed
        cases executed
        rfl
      next fault reached observed =>
        rw [observed] at executed
        cases executed
      next output paid world reached observed =>
        rw [observed] at executed
        cases executed

/-- Adapt a supplied reached preparation and checked runner to the existing indexed scan.
The chain-ID equation comes from registration. The output retains the same index. -/
private def processRegisteredAtState {σ : Type} [KeccakQuery (_root_.StateM σ)]
    (config : BlockConfig (_root_.StateM σ)) (env : BlockEnvironment)
    (prepare : ∀ (index : Nat) (transaction : Transaction)
      (_registered : IndexedReceipt (_root_.StateM σ) (index + 1)),
      admitTransactionChainId env.chainId index transaction = .ok () →
      σ → Except BlockError (FundedTransaction (_root_.StateM σ) env) × σ)
    (execute : RunnerEnv (_root_.StateM σ) → BlockEnvironment → TransactionEnvironment →
      AddrSet → VmWorld (_root_.StateM σ) →
      _root_.StateM σ
        (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld (_root_.StateM σ))))
    (ordered : TransactionOutput → List Address)
    (certify : ∀ index transaction registered chain before funded start output paid world reached,
      prepare index transaction registered chain before = (.ok funded, start) →
      (execute config.runnerEnv env funded.context funded.paid ⟨funded.tracker⟩).run start =
        (.ok (.ok ((output, paid), world)), reached) →
      ReachedRegisteredSettlement env (index + 1) registered funded output) :
    ProcessRegisteredReceipt (_root_.StateM σ) env.chainId :=
  fun index transaction registered chain ↦ ExceptT.mk (ExceptT.mk (fun before ↦
    executeReachedRegistered config env (index + 1) registered transaction
      (prepare index transaction registered chain before) execute ordered
      (certify index transaction registered chain before)))

end STFSpec.Block
