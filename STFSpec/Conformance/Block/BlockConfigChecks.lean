/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Fork.Amsterdam

/-!
# Block configuration transport checks

Library `EthConformance`. Use the public Block facade to check exact field
retention, F8 forwarding and reuse of Q83's table certificates.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–4 and 7.
-/

namespace STFSpec.Conformance.Block.BlockConfigChecks

open STFSpec.Base STFSpec.Block STFSpec.Vm.Core STFSpec.Vm.Runner

/-- The five request tags of `tags` in group order. -/
private def tagFields (tags : RequestTags) : UInt8 × UInt8 × UInt8 × UInt8 × UInt8 :=
  (tags.deposit, tags.withdrawal, tags.consolidation, tags.builderDeposit, tags.builderExit)

/-- The anonymous constructor retains each of the five tags in its field. -/
private theorem retainsTagFields
    (deposit withdrawal consolidation builderDeposit builderExit : UInt8) :
    tagFields ⟨deposit, withdrawal, consolidation, builderDeposit, builderExit⟩ =
      (deposit, withdrawal, consolidation, builderDeposit, builderExit) := rfl

/-- Rebuilding a tag record from its five projections gives the same record. -/
private theorem reconstructTags (tags : RequestTags) :
    (⟨tags.deposit, tags.withdrawal, tags.consolidation, tags.builderDeposit, tags.builderExit⟩ :
      RequestTags) = tags := by
  cases tags
  rfl

private theorem retainsFields {m : Type → Type} [Monad m]
    (gas : GasCosts) (stateGas : StateGasCosts) (block : BlockParams)
    (tx : TxParams) (system : SystemAddrs) (topic : Hash32) (table : PrecompileTable m)
    (limits : VmLimits) (tags : RequestTags) :
    let cfg : BlockConfig m := ⟨gas, stateGas, block, tx, system, topic, table, limits, tags⟩
    (cfg.gas, cfg.stateGas, cfg.block, cfg.tx, cfg.system, cfg.depositEventSignatureHash,
      cfg.precompiles, cfg.limits, cfg.requestTags) =
      (gas, stateGas, block, tx, system, topic, table, limits, tags) := rfl

private theorem reconstruct {m : Type → Type} [Monad m] (cfg : BlockConfig m) :
    (⟨cfg.gas, cfg.stateGas, cfg.block, cfg.tx, cfg.system, cfg.depositEventSignatureHash,
      cfg.precompiles, cfg.limits, cfg.requestTags⟩ : BlockConfig m) = cfg := by
  cases cfg
  rfl

/-- Updating the deposit topic changes only that field. -/
private theorem changeTopic {m : Type → Type} [Monad m] (cfg : BlockConfig m) (topic : Hash32) :
    { cfg with depositEventSignatureHash := topic } =
      ⟨cfg.gas, cfg.stateGas, cfg.block, cfg.tx, cfg.system, topic,
        cfg.precompiles, cfg.limits, cfg.requestTags⟩ := rfl

/-- Updating the request tags changes only that field. -/
private theorem changeTags {m : Type → Type} [Monad m] (cfg : BlockConfig m) (tags : RequestTags) :
    { cfg with requestTags := tags } =
      ⟨cfg.gas, cfg.stateGas, cfg.block, cfg.tx, cfg.system, cfg.depositEventSignatureHash,
        cfg.precompiles, cfg.limits, tags⟩ := rfl

private theorem exactRunnerEnv {m : Type → Type} [Monad m] (cfg : BlockConfig m) :
    cfg.runnerEnv =
      ⟨cfg.precompiles, ⟨cfg.gas, cfg.stateGas, cfg.limits⟩, cfg.system.systemAddress⟩ := rfl

private theorem transportedDomain {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (address : Address) :
    (cfg.runnerEnv.precompiles.lookup address).isSome ↔ address ∈ cfg.precompiles.addresses :=
  cfg.runnerEnv.precompiles.lookup_iff address

private theorem transportedCertificate {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (address : Address) (entry : PrecompileFn m) (input : Bytes) (meter : GasMeter)
    (installed : cfg.precompiles.lookup address = some entry) :
    SatisfiesM (MeterOk meter) (entry input meter) :=
  cfg.runnerEnv.precompiles.meter_law address entry input meter installed

private theorem irrelevantInputs {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (block : BlockParams) (tx : TxParams) (system : SystemAddrs) (topic : Hash32)
    (tags : RequestTags)
    (sameAddress : system.systemAddress = cfg.system.systemAddress) :
    ({ cfg with
      block := block
      tx := tx
      system := system
      depositEventSignatureHash := topic
      requestTags := tags }).runnerEnv = cfg.runnerEnv := by
  simp only [BlockConfig.runnerEnv, sameAddress]

private theorem changePolicy {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (gas : GasCosts) (stateGas : StateGasCosts) (limits : VmLimits) :
    ({ cfg with gas := gas, stateGas := stateGas, limits := limits }).runnerEnv =
      { cfg.runnerEnv with vm := ⟨gas, stateGas, limits⟩ } := rfl

private theorem changeTable {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (table : PrecompileTable m) :
    ({ cfg with precompiles := table }).runnerEnv =
      { cfg.runnerEnv with precompiles := table } := rfl

private def target : Address := Address.ofNat (2 ^ 158 + 29)
private def rawCaller : Address := Address.ofNat (2 ^ 159 + 71)
private def echo : PrecompileFn Id := fun input meter ↦ .ok meter input

private def entryAt (a : Address) : Option (PrecompileFn Id) :=
  if a = target then some echo else none

private def table : PrecompileTable Id where
  lookup := entryAt
  addresses := (∅ : AddrSet).insert target
  lookup_iff a := by
    simp only [Std.ExtTreeSet.mem_insert, Std.ExtTreeSet.not_mem_empty, or_false,
      Std.LawfulEqOrd.compare_eq_iff_eq]
    by_cases same : a = target
    · simp [entryAt, same]
    · simp [entryAt, same, Ne.symm same]
  meter_law a fn input meter present := by
    by_cases same : a = target
    · simp only [entryAt, ite_eq_left same, Option.some.injEq] at present
      subst fn
      exact (satisfiesM_id_iff _ _).2 ⟨Nat.le_refl _, rfl⟩
    · simp [entryAt, same] at present

private def sample : BlockConfig Id where
  gas := { STFSpec.Fork.Amsterdam.gasCosts with zero := 47, blockAccessListItem := 0 }
  stateGas := { STFSpec.Fork.Amsterdam.stateGasCosts with costPerStateByte := 0 }
  block := ⟨0, 1, 2 ^ 80 + 3⟩
  tx := ⟨2 ^ 70 + 13, 0, 17⟩
  system := { STFSpec.Fork.Amsterdam.systemAddrs with systemAddress := rawCaller, txGas := 0 }
  depositEventSignatureHash := Hash32.ofBytes32 (FixedBytes.ofNat (2 ^ 255 + 0xa5))
  precompiles := table
  limits := ⟨0, 2 ^ 65 + 19, 1⟩
  requestTags := ⟨255, 0, 17, 17, 128⟩

#guard sample.depositEventSignatureHash.toBytes.toList == [0x80] ++ List.replicate 30 0 ++ [0xa5]
#guard tagFields sample.requestTags == (255, 0, 17, 17, 128)

/-- The sample configuration with a different deposit topic. -/
private def changedTopic : BlockConfig Id :=
  { sample with depositEventSignatureHash := Hash32.ofBytes32 (FixedBytes.ofNat 37) }

/-- The changed-topic configuration with different request tags. -/
private def changedTags : BlockConfig Id :=
  { changedTopic with requestTags := ⟨0, 255, 128, 8, 8⟩ }

#guard changedTags.depositEventSignatureHash.toBytes.toList == List.replicate 31 0 ++ [37]
#guard tagFields changedTopic.requestTags == (255, 0, 17, 17, 128)
#guard tagFields changedTags.requestTags == (0, 255, 128, 8, 8)

private def meterFields (g : GasMeter) :=
  (g.gasLeft, g.stateGasLeft, g.stateGasBaseline, g.refundCounter, g.stateGasSpilled,
    g.stateGasCommittedSpill)

private def matchesSample : Bool :=
  let r := sample.runnerEnv
  let meter : GasMeter := ⟨2 ^ 75 + 11, 17, 19, -23, 29, 31⟩
  let input := Bytes.ofByteArray ⟨#[0, 127, 255, 29]⟩
  r.systemAddress == rawCaller &&
    (r.vm.costs.zero, r.vm.costs.blockAccessListItem, r.vm.stateCosts.costPerStateByte) == (47, 0, 0) &&
    (r.vm.limits.stackDepthLimit, r.vm.limits.maxCodeSize, r.vm.limits.maxInitCodeSize) ==
      (0, 2 ^ 65 + 19, 1) &&
    r.precompiles.addresses.toList == [target] &&
    (r.precompiles.lookup rawCaller).isNone &&
    match r.precompiles.lookup target with
    | none => false
    | some entry =>
      match Id.run (entry input meter) with
      | .ok result bytes => meterFields result == meterFields meter && bytes == input
      | .halt _ => false

#guard matchesSample

end STFSpec.Conformance.Block.BlockConfigChecks
