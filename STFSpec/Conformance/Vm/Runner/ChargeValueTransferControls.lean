/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.State
import STFSpec.Vm.Runner

/-!
# Top-level value-transfer charge controls

Library `EthConformance`. Check the full meter, observations and fault channels
through the Runner facade. Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` §§4 and 7.
-/

namespace STFSpec.Conformance

open STFSpec.Base STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

private def price (cfg : VmConfig) : Nat :=
  cfg.stateCosts.bytesPerNewAccount * cfg.stateCosts.costPerStateByte

private theorem run_zero {m : Type → Type} [Monad m] (cfg : VmConfig) (meter : GasMeter)
    (recipient : Address) (value : U256) (world : VmWorld m) (zero : value.toNat = 0) :
    ((chargeValueTransferToNonAliveAccount cfg meter recipient value).run world).run =
      pure (.ok (.ok meter, world)) := by
  simp only [chargeValueTransferToNonAliveAccount, zero, Nat.lt_irrefl, ↓reduceIte]
  rfl

private theorem run_nonzero_id (cfg : VmConfig) (meter : GasMeter) (recipient : Address)
    (value : U256) (world : VmWorld Id) (positive : 0 < value.toNat) :
    ((chargeValueTransferToNonAliveAccount cfg meter recipient value).run world).run =
      match ((isAccountAlive recipient).run world.tx).run with
      | .error error => .error (.state error)
      | .ok (alive, observed) =>
        .ok ((if alive then .ok meter else chargeStateGas meter (price cfg)), ⟨observed⟩) := by
  simp only [chargeValueTransferToNonAliveAccount, positive, ↓reduceIte]
  simp only [StateT.run_bind, ExceptT.run_bind, liftState_run]
  cases ((isAccountAlive recipient).run world.tx).run with
  | error => rfl
  | ok pair =>
    obtain ⟨alive, observed⟩ := pair
    cases alive <;> rfl

private theorem returned_fields (meter out : GasMeter) (amount : Nat)
    (success : chargeStateGas meter amount = .ok out) :
    (out.stateGasBaseline, out.refundCounter, out.stateGasCommittedSpill) =
      (meter.stateGasBaseline, meter.refundCounter, meter.stateGasCommittedSpill) := by
  unfold chargeStateGas at success
  split at success
  · cases success; rfl
  · split at success <;> cases success
    rfl

private theorem selected_configuration {m : Type → Type} [Monad m] (a b : VmConfig)
    (amount : a.stateCosts.bytesPerNewAccount = b.stateCosts.bytesPerNewAccount)
    (rate : a.stateCosts.costPerStateByte = b.stateCosts.costPerStateByte) :
    ∀ (meter : GasMeter) (recipient : Address) (value : U256),
      chargeValueTransferToNonAliveAccount (m := m) a meter recipient value =
        chargeValueTransferToNonAliveAccount (m := m) b meter recipient value := by
  intro meter recipient value
  simp only [chargeValueTransferToNonAliveAccount, amount, rate]

private abbrev Trace := _root_.StateM (List Address)

private def recipient : Address := Address.ofNat 0x0707070707070707070707070707070707070707

private def provider (account : Except WitnessError (Option Account)) : PreState Trace where
  getAccount? address := do
    modify (· ++ [address])
    pure account
  getStorage _ _ := pure (.error (.missing .leaf))
  getCode _ := pure (.error (.missing .leaf))
  stateRoot _ := pure (.error (.missing .leaf))

private def initial (account : Except WitnessError (Option Account)) : VmWorld Trace :=
  ⟨TxState.new (BlockState.new (provider account) HashConsts.literals)⟩

private def cfg := STFSpec.Fork.Amsterdam.vmConfig

private def meter (reservoir : Nat) : GasMeter := ⟨7, reservoir, 183611, -23, 13, 17⟩

private def meterview (g : GasMeter) : Nat × Nat × Nat × Int × Nat × Nat :=
  (g.gasLeft, g.stateGasLeft, g.stateGasBaseline, g.refundCounter, g.stateGasSpilled,
    g.stateGasCommittedSpill)

#guard price cfg == 183600

#guard match (((chargeValueTransferToNonAliveAccount cfg (meter 0) recipient U256.zero).run
    (initial (.error (.missing .leaf)))).run).run [] with
  | (.ok (.ok after, world), trace) =>
    meterview after == meterview (meter 0) &&
      trace.isEmpty && world.tx.obs.accountReads.isEmpty
  | _ => false

#guard match (((chargeValueTransferToNonAliveAccount cfg (meter 183593) recipient U256.one).run
    (initial (.ok none))).run).run [] with
  | (.ok (.ok after, world), trace) =>
    meterview after == (0, 0, 183611, -23, 20, 17) &&
      trace == [recipient] && world.tx.obs.accountReads.contains recipient
  | _ => false

#guard match (((chargeValueTransferToNonAliveAccount cfg (meter 183592) recipient U256.one).run
    (initial (.ok none))).run).run [] with
  | (.ok (.error .outOfGas, world), trace) =>
    trace == [recipient] && world.tx.obs.accountReads.contains recipient
  | _ => false

#guard match (((chargeValueTransferToNonAliveAccount cfg (meter 183600) recipient U256.one).run
    (initial (.error (.missing .leaf)))).run).run [] with
  | (.error (.state (.witness (.missing .leaf))), trace) => trace == [recipient]
  | _ => false

private def empty : Account := emptyAccount HashConsts.literals
private def live : Account := { empty with nonce := 1, balance := U256.ofNat 19 }

private def expectsSuccess (before : GasMeter) (expected : GasMeter) (world : VmWorld Trace)
    (providerReads : List Address) : Bool :=
  let action := chargeValueTransferToNonAliveAccount cfg before recipient U256.one
  match ((action.run world).run).run [] with
  | (.ok (.ok after, worldAfter), trace) =>
    meterview after == meterview expected && trace == providerReads &&
      worldAfter.tx.obs.accountReads.contains recipient
  | _ => false

#guard expectsSuccess (meter 0) (meter 0) (initial (.ok (some live))) [recipient]
#guard expectsSuccess (meter 183603) (meter 3) (initial (.ok (some empty))) [recipient]

private def liveBlock : VmWorld Trace :=
  let world := initial (.error (.missing .leaf))
  let block := world.tx.block
  let block := { block with accountWrites := block.accountWrites.insert recipient (some live) }
  ⟨{ world.tx with block }⟩

#guard expectsSuccess (meter 0) (meter 0) liveBlock []

private def tombstone : VmWorld Trace :=
  let tx := liveBlock.tx
  let rev := { tx.rev with accountWrites := tx.rev.accountWrites.insert recipient none }
  ⟨{ tx with rev }⟩

#guard expectsSuccess (meter 183600) (meter 0) tombstone []

end STFSpec.Conformance
