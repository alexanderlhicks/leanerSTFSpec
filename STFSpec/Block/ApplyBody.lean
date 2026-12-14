/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BalErrorAdapter
import STFSpec.Block.BlockAcc
import STFSpec.Block.BlockConfig
import STFSpec.Block.SystemAddrs
import STFSpec.Block.TransactionEnvelope
import STFSpec.State.Incorporation
import STFSpec.State.TransactionInitialization
import STFSpec.Vm.Core.Environments
import STFSpec.Vm.Core.World
import STFSpec.Vm.Runner.Output

/-!
# Apply an Amsterdam block body

Library `EthBlock`. Run the two supplied system actions before the transaction
scan. The scan decodes each reached entry and runs the supplied transaction
action before advancing. The unchecked system action builds a fresh transaction
context and incorporates the supplied runner result. EELS
`src/ethereum/forks/amsterdam/fork.py:724–780,815–828`.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` R-AB and §§3–4, 7.
-/

namespace STFSpec.Block

open STFSpec.Vm.Runner

private def foldBlockTransactions {m : Type → Type} [Monad m] (transactions : Array BlockTx)
    (process : BlockAcc m → Transaction → Nat → BlockM m (BlockAcc m))
    (index : Nat) (acc : BlockAcc m) : BlockM m (BlockAcc m) :=
  if hasNext : index < transactions.size then
    match decodeTransaction transactions[index] with
    | .error fault => throw (.txDecode index fault)
    | .ok tx => do
      let reached ← process acc tx index
      foldBlockTransactions transactions process (index + 1) reached
  else pure acc
termination_by transactions.size - index

private theorem foldBlockTransactions_done (transactions : Array BlockTx)
    (process : BlockAcc Id → Transaction → Nat → BlockM Id (BlockAcc Id))
    (index : Nat) (acc : BlockAcc Id) (done : transactions.size ≤ index) :
    ((foldBlockTransactions transactions process index acc).run.run) = .ok (.ok acc) := by
  rw [foldBlockTransactions, dite_eq_right (Nat.not_lt_of_ge done)]
  rfl

private theorem foldBlockTransactions_next (transactions : Array BlockTx)
    (process : BlockAcc Id → Transaction → Nat → BlockM Id (BlockAcc Id))
    (index : Nat) (acc : BlockAcc Id) (hasNext : index < transactions.size) :
    ((foldBlockTransactions transactions process index acc).run.run) =
      match decodeTransaction transactions[index] with
      | .error fault => .ok (.error (.txDecode index fault))
      | .ok tx => match (process acc tx index).run.run with
        | .error internal => .error internal
        | .ok (.error block) => .ok (.error block)
        | .ok (.ok reached) => (foldBlockTransactions transactions process (index + 1) reached).run.run := by
  rw [foldBlockTransactions, dite_eq_left hasNext]
  cases decodeTransaction transactions[index] with
  | error fault => rfl
  | ok tx =>
    change _ = (show CheckedResult BlockError (BlockAcc Id) from match (process acc tx index).run.run with
      | .error internal => .error internal
      | .ok (.error block) => .ok (.error block)
      | .ok (.ok reached) => (foldBlockTransactions transactions process (index + 1) reached).run.run)
    rw [ExceptT.run_bind, ExceptT.run_bind]
    generalize (process acc tx index).run.run = observed
    cases observed with
    | error internal => rfl
    | ok result => cases result <;> rfl

open STFSpec.Base STFSpec.Vm.Core

private def runBodySystemPrelude {m : Type → Type} [Monad m] (system : SystemAddrs)
    (env : BlockEnvironment) (acc : BlockAcc m)
    (runSystem : BlockAcc m → Address → ByteArray → BlockM m (TransactionOutput × BlockAcc m)) :
    BlockM m (BlockAcc m) := do
  let (_, afterBeacon) ← runSystem acc system.beaconRoots env.parentBeaconBlockRoot.toBytes.toByteArray
  match env.blockHashes.back? with
  | none => throw .missingParentHash
  | some parent => do
    let (_, afterHistory) ← runSystem afterBeacon system.historyStorage parent.toBytes.toByteArray
    pure afterHistory

private theorem runBodySystemPrelude_run (system : SystemAddrs) (env : BlockEnvironment)
    (acc : BlockAcc Id)
    (runSystem : BlockAcc Id → Address → ByteArray → BlockM Id (TransactionOutput × BlockAcc Id)) :
    (runBodySystemPrelude system env acc runSystem).run.run =
      match (runSystem acc system.beaconRoots env.parentBeaconBlockRoot.toBytes.toByteArray).run.run with
      | .error fault => .error fault
      | .ok (.error error) => .ok (.error error)
      | .ok (.ok (_, afterBeacon)) =>
        match env.blockHashes.back? with
        | none => .ok (.error .missingParentHash)
        | some parent =>
          match (runSystem afterBeacon system.historyStorage parent.toBytes.toByteArray).run.run with
          | .error fault => .error fault
          | .ok (.error error) => .ok (.error error)
          | .ok (.ok (_, reached)) => .ok (.ok reached) := by
  rw [runBodySystemPrelude, ExceptT.run_bind, ExceptT.run_bind]
  generalize (runSystem acc system.beaconRoots env.parentBeaconBlockRoot.toBytes.toByteArray).run.run = outcome
  rcases outcome with fail | ⟨error | ⟨output, afterBeacon⟩⟩
  · rfl
  · rfl
  · cases env.blockHashes.back? with
    | none => rfl
    | some hash =>
      change ((runSystem afterBeacon system.historyStorage hash.toBytes.toByteArray >>=
        fun result => pure result.2).run.run) =
        (show CheckedResult BlockError (BlockAcc Id) from
          match (runSystem afterBeacon system.historyStorage hash.toBytes.toByteArray).run.run with
          | .error fault => .error fault
          | .ok (.error error) => .ok (.error error)
          | .ok (.ok (_, reached)) => .ok (.ok reached))
      rw [ExceptT.run_bind, ExceptT.run_bind]
      generalize (runSystem afterBeacon system.historyStorage hash.toBytes.toByteArray).run.run = history
      rcases history with fail | ⟨error | ⟨used, afterHistory⟩⟩ <;> rfl

private def applyBodyPrefix {m : Type → Type} [Monad m] (system : SystemAddrs)
    (env : BlockEnvironment) (transactions : Array BlockTx) (acc : BlockAcc m)
    (runSystem : BlockAcc m → Address → ByteArray → BlockM m (TransactionOutput × BlockAcc m))
    (processTransaction : BlockAcc m → Transaction → Nat → BlockM m (BlockAcc m)) : BlockM m (BlockAcc m) := do
  let reached ← runBodySystemPrelude system env acc runSystem
  foldBlockTransactions transactions processTransaction 0 reached

private theorem applyBodyPrefix_run (system : SystemAddrs) (env : BlockEnvironment)
    (transactions : Array BlockTx) (acc : BlockAcc Id)
    (runSystem : BlockAcc Id → Address → ByteArray → BlockM Id (TransactionOutput × BlockAcc Id))
    (processTransaction : BlockAcc Id → Transaction → Nat → BlockM Id (BlockAcc Id)) :
    (applyBodyPrefix system env transactions acc runSystem processTransaction).run.run =
      match (runBodySystemPrelude system env acc runSystem).run.run with
      | .error fault => .error fault
      | .ok (.error error) => .ok (.error error)
      | .ok (.ok reached) => (foldBlockTransactions transactions processTransaction 0 reached).run.run := by
  rw [applyBodyPrefix, ExceptT.run_bind, ExceptT.run_bind]
  generalize (runBodySystemPrelude system env acc runSystem).run.run = outcome
  rcases outcome with fail | ⟨error | reached⟩ <;> rfl


open STFSpec.State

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

private def processUncheckedSystemTransaction {m : Type → Type} [Monad m] (config : BlockConfig m)
    (env : BlockEnvironment) (acc : BlockAcc m) (target : Address) (data : ByteArray)
    (execute : RunnerEnv m → BlockEnvironment → TransactionEnvironment → AddrSet → VmWorld m →
      m (CheckedResult VmFault ((TransactionOutput × AddrSet) × VmWorld m))) :
    BlockM m (TransactionOutput × BlockAcc m) :=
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
        pure (.ok (.ok (output, acc.1, next, builder))))

private theorem processUncheckedSystemTransaction_run {m : Type → Type} [Monad m] (config : BlockConfig m)
    (env : BlockEnvironment) (acc : BlockAcc m) (target : Address) (data : ByteArray)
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

end STFSpec.Block
