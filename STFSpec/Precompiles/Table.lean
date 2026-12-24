/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Precompiles.Addresses
import STFSpec.Vm.Core.Precompile

/-!
# Assembly of certified Amsterdam precompile entries

Library `EthPrecompiles`. Assemble the pinned address table from supplied
actions and their meter certificates.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§3 and 7.
-/

namespace STFSpec.Precompiles

open STFSpec.Base STFSpec.Vm.Core

/-- A precompile action with a `SatisfiesM (MeterOk entry)` witness for every input and entry
meter. -/
private structure CertifiedEntry (m : Type → Type) [Monad m] where
  run : PrecompileFn m
  meter : ∀ input entry, SatisfiesM (MeterOk entry) (run input entry)

/-- One certified entry for each of the 18 Amsterdam precompiles, in address order.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/mapping.py:59–78` at `59c1473d`. -/
private structure CertifiedProviders (m : Type → Type) [Monad m] where
  ecrecover : CertifiedEntry m
  sha256 : CertifiedEntry m
  ripemd160 : CertifiedEntry m
  identity : CertifiedEntry m
  modexp : CertifiedEntry m
  altBn128Add : CertifiedEntry m
  altBn128Mul : CertifiedEntry m
  altBn128PairingCheck : CertifiedEntry m
  blake2f : CertifiedEntry m
  pointEvaluation : CertifiedEntry m
  bls12G1Add : CertifiedEntry m
  bls12G1Msm : CertifiedEntry m
  bls12G2Add : CertifiedEntry m
  bls12G2Msm : CertifiedEntry m
  bls12Pairing : CertifiedEntry m
  bls12MapFpToG1 : CertifiedEntry m
  bls12MapFp2ToG2 : CertifiedEntry m
  p256verify : CertifiedEntry m

/-- The unsigned values of the 18 precompile addresses, in ascending order. -/
private def slots : List Nat :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09,
   0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x100]

/-- The 18 named precompile addresses, in the order of `slots`. -/
private def namedAddresses : List Address :=
  [ecrecoverAddress, sha256Address, ripemd160Address, identityAddress, modexpAddress,
    altBn128AddAddress, altBn128MulAddress, altBn128PairingCheckAddress, blake2fAddress,
    pointEvaluationAddress, bls12G1AddAddress, bls12G1MsmAddress, bls12G2AddAddress,
    bls12G2MsmAddress, bls12PairingAddress, bls12MapFpToG1Address, bls12MapFp2ToG2Address,
    p256verifyAddress]

/-- The named addresses are the slots converted by `Address.ofNat`. -/
private theorem namedAddresses_eq : namedAddresses = slots.map Address.ofNat := rfl

/-- The certified entry at an unsigned address value, or `none` outside `slots`. -/
private def select {m : Type → Type} [Monad m] (p : CertifiedProviders m)
    (slot : Nat) : Option (CertifiedEntry m) :=
  match slot with
  | 0x01 => some p.ecrecover
  | 0x02 => some p.sha256
  | 0x03 => some p.ripemd160
  | 0x04 => some p.identity
  | 0x05 => some p.modexp
  | 0x06 => some p.altBn128Add
  | 0x07 => some p.altBn128Mul
  | 0x08 => some p.altBn128PairingCheck
  | 0x09 => some p.blake2f
  | 0x0a => some p.pointEvaluation
  | 0x0b => some p.bls12G1Add
  | 0x0c => some p.bls12G1Msm
  | 0x0d => some p.bls12G2Add
  | 0x0e => some p.bls12G2Msm
  | 0x0f => some p.bls12Pairing
  | 0x10 => some p.bls12MapFpToG1
  | 0x11 => some p.bls12MapFp2ToG2
  | 0x100 => some p.p256verify
  | _ => none

/-- `select` returns an entry exactly at the values in `slots`. -/
private theorem select_domain {m : Type → Type} [Monad m] (p : CertifiedProviders m) (slot : Nat) :
    (select p slot).isSome ↔ slot ∈ slots := by
  unfold select
  split <;> simp_all [slots]

/-- Every slot is below `2 ^ 160`. -/
private theorem slot_bound (slot : Nat) (member : slot ∈ slots) : slot < 2 ^ 160 := by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at member
  omega

/-- An address is named exactly when its unsigned value is a slot. -/
private theorem address_domain (address : Address) :
    address ∈ namedAddresses ↔ address.toNat ∈ slots := by
  rw [namedAddresses_eq]
  constructor
  · intro member
    rcases List.mem_map.mp member with ⟨slot, inside, equality⟩
    have same := congrArg Address.toNat equality
    rw [Address.toNat_ofNat_of_lt _ (slot_bound slot inside)] at same
    simpa only [same] using inside
  · intro member
    exact List.mem_map.mpr ⟨address.toNat, member, Address.ofNat_toNat address⟩

/-- The address set that contains exactly the listed addresses. -/
private def addressSet (values : List Address) : AddrSet :=
  values.foldr (fun address reached ↦ reached.insert address) ∅

/-- Membership in `addressSet values` is membership in `values`. -/
private theorem addressSet_domain (address : Address) (values : List Address) :
    address ∈ addressSet values ↔ address ∈ values := by
  induction values with
  | nil => simp [addressSet]
  | cons key values ih =>
    change address ∈ (addressSet values).insert key ↔ _
    simp only [Std.ExtTreeSet.mem_insert, List.mem_cons, ih]
    rw [Std.LawfulEqOrd.compare_eq_iff_eq, eq_comm (a := key)]

/-- The table that selects an entry by the full unsigned address value and returns its action.
Its domain is the set of named addresses, and its meter law is the selected entry's witness. -/
private def assembleTable {m : Type → Type} [Monad m] (p : CertifiedProviders m) :
    PrecompileTable m where
  lookup address := (select p address.toNat).map CertifiedEntry.run
  addresses := addressSet namedAddresses
  lookup_iff address := by
    rw [Option.isSome_map, select_domain, addressSet_domain, address_domain]
  meter_law address f input entry lookup := by
    cases chosen : select p address.toNat with
    | none => simp [chosen] at lookup
    | some provider =>
      have same : provider.run = f :=
        Option.some.inj (by simpa only [chosen, Option.map_some] using lookup)
      subst f
      exact provider.meter input entry

/-- Each named address looks up the action of its own provider. -/
private theorem namedLookups {m : Type → Type} [Monad m] (p : CertifiedProviders m) :
    let lookup := (assembleTable p).lookup
    lookup ecrecoverAddress = some p.ecrecover.run ∧
    lookup sha256Address = some p.sha256.run ∧
    lookup ripemd160Address = some p.ripemd160.run ∧
    lookup identityAddress = some p.identity.run ∧
    lookup modexpAddress = some p.modexp.run ∧
    lookup altBn128AddAddress = some p.altBn128Add.run ∧
    lookup altBn128MulAddress = some p.altBn128Mul.run ∧
    lookup altBn128PairingCheckAddress = some p.altBn128PairingCheck.run ∧
    lookup blake2fAddress = some p.blake2f.run ∧
    lookup pointEvaluationAddress = some p.pointEvaluation.run ∧
    lookup bls12G1AddAddress = some p.bls12G1Add.run ∧
    lookup bls12G1MsmAddress = some p.bls12G1Msm.run ∧
    lookup bls12G2AddAddress = some p.bls12G2Add.run ∧
    lookup bls12G2MsmAddress = some p.bls12G2Msm.run ∧
    lookup bls12PairingAddress = some p.bls12Pairing.run ∧
    lookup bls12MapFpToG1Address = some p.bls12MapFpToG1.run ∧
    lookup bls12MapFp2ToG2Address = some p.bls12MapFp2ToG2.run ∧
    lookup p256verifyAddress = some p.p256verify.run := by
  dsimp only
  repeat' first | apply And.intro | rfl

/-- The table has no entry at `0x010000`, whose only nonzero byte lies above the two lowest
bytes. -/
private theorem excludesOtherHighBytes {m : Type → Type} [Monad m] (p : CertifiedProviders m) :
    (assembleTable p).lookup (Address.ofNat 0x010000) = none := rfl

section Controls

/-- A test entry that prepends `name` to the trace and returns its input with the entry meter
unchanged. Its witness factors the action through a subtype that carries the `MeterOk` proof. -/
private def recordEntry (name : UInt8) : CertifiedEntry (StateM (List UInt8)) :=
  let certified := fun input entry ↦ do
    modify (name :: ·)
    pure (⟨.ok entry input, Nat.le_refl _, rfl⟩ :
      {result : PrecompileResult // MeterOk entry result})
  ⟨fun input entry ↦ Subtype.val <$> certified input entry,
    fun input entry ↦ ⟨certified input entry, rfl⟩⟩

/-- The assembled table over test entries tagged 1 to 18 in address order. -/
private def probeTable : PrecompileTable (StateM (List UInt8)) :=
  assembleTable ⟨recordEntry 1, recordEntry 2, recordEntry 3, recordEntry 4,
    recordEntry 5, recordEntry 6, recordEntry 7, recordEntry 8, recordEntry 9,
    recordEntry 10, recordEntry 11, recordEntry 12, recordEntry 13, recordEntry 14,
    recordEntry 15, recordEntry 16, recordEntry 17, recordEntry 18⟩

/-- Whether the `probeTable` entry at `address` returns the probe input with all six meter fields
unchanged and prepends `name` to the trace `[0xfe]`. -/
private def probeEntry (address : Address) (name : UInt8) : Bool :=
  let input := Bytes.ofList [0x00, 0x7f, 0x80, 0xff]
  let entry : GasMeter := ⟨7, 42, 300, -9, 2, 1⟩
  match probeTable.lookup address with
  | none => false
  | some run =>
    let (observed, trace) := (run input entry).run [0xfe]
    match observed with
    | .halt _ => false
    | .ok meter output =>
      trace == [name, 0xfe] && output == input &&
      meter.gasLeft == 7 && meter.stateGasLeft == 42 && meter.stateGasBaseline == 300 &&
      meter.refundCounter == -9 && meter.stateGasSpilled == 2 && meter.stateGasCommittedSpill == 1

#guard (namedAddresses.zip ((List.range 18).map fun i ↦ UInt8.ofNat (i + 1))).all
  fun (address, name) ↦ probeEntry address name

#guard probeTable.addresses.toList == namedAddresses

#guard [0x00, 0x12, 0xff, 0x101, 0x10000, 0x10001, 2 ^ 160 - 1].all fun raw ↦
  (probeTable.lookup (Address.ofNat raw)).isNone

end Controls

end STFSpec.Precompiles
