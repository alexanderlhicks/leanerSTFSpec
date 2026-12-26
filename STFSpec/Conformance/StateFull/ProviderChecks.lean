/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.StateFull
import STFSpec.State.ModelsLookups

/-!
# Full-state provider checks

Library `EthConformance`. Check the full-state lookup boundary and the complete
root actions through the actual public provider.
Spec guidance: `STFSpec/informal/modules/EthStateFull.md` §§3–4 and 7.
-/

namespace STFSpec.Conformance.StateFull.ProviderChecks

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.StateCommit STFSpec.StateFull

private abbrev concrete : HashConsts := Id.run (HashConsts.query (m := Id))

private theorem codeSuccess (s : FullState) (consts : HashConsts) (h : Hash32)
    (code : ByteArray) (answer : (s.toPreState (m := Id) consts).getCode h = .ok code) :
    s.σ.code? consts h = some code := by
  change (match s.σ.code? consts h with
    | some stored => Except.ok stored
    | none => Except.error (WitnessError.missing (.code h))) = .ok code at answer
  cases found : s.σ.code? consts h <;> simp_all

private theorem lookupAgreement (s : FullState) (consts : HashConsts) :
    ModelsLookups consts (s.toPreState (m := Id) consts) s.σ := by
  refine ⟨?_, ?_, codeSuccess s consts⟩
  · intro _ _ found
    exact Except.ok.inj found
  · intro _ _ _ found
    exact Except.ok.inj found

private theorem codeReserved (s : FullState) (consts : HashConsts) :
    (s.toPreState (m := Id) consts).getCode consts.emptyCodeHash = .ok ByteArray.empty := by
  simp only [FullState.toPreState, MathState.code?_empty]
  rfl

private theorem codeAgreement (s : FullState) (consts : HashConsts) :
    ModelsCode (s.toPreState (m := Id) consts) ↔ consts.emptyCodeHash = concrete.emptyCodeHash := by
  constructor
  · intro agreement
    exact (agreement.2 _ _ (codeReserved s consts)).symm
  · intro coherent
    refine ⟨?_, ?_⟩
    · rw [← coherent]
      exact codeReserved s consts
    · intro digest bytes found
      have stored := codeSuccess s consts digest bytes found
      by_cases reserved : digest = consts.emptyCodeHash
      · subst digest
        rw [MathState.code?_empty] at stored
        rw [← Option.some.inj stored, coherent]
        rfl
      · rw [MathState.code?_of_ne _ _ _ reserved] at stored
        exact s.codeAuthentic _ _ stored

private theorem providerRoot {m : Type → Type} [Monad m] [KeccakQuery m]
    (s : FullState) (consts : HashConsts) (d : BlockDiff) :
    (s.toPreState (m := m) consts).stateRoot d =
      (do
        let root ← mathStateRoot consts (s.σ.apply d)
        pure (.ok root)) := rfl

private theorem standaloneRoot {m : Type → Type} [Monad m] [KeccakQuery m]
    (s : FullState) (consts : HashConsts) :
    s.stateRoot (m := m) consts = mathStateRoot consts s.σ := rfl

/-- At `Id`, the provider's transition root is pure success with the mathematical
root of the raw post-state, for every diff. -/
private theorem providerRootId (full : FullState) (consts : HashConsts) (diff : BlockDiff) :
    (full.toPreState (m := Id) consts).stateRoot diff =
      .ok (Id.run (mathStateRoot (m := Id) consts (full.σ.apply diff))) := rfl

/-- At the concrete hash constants, the provider satisfies the five clauses of
the full backend contract `Models` (EthStateCommit). The root clause follows
SC8 `ModelsRoot` and so keeps its `BlockDiff.WF` premise, which the proof does
not use. `providerRootId` gives the root equation on every raw diff. -/
private theorem concreteModelClauses (full : FullState) :
    let pre := full.toPreState (m := Id) concrete
    MathState.WF full.σ ∧ CodeAuthentic full.σ ∧ ModelsLookups concrete pre full.σ ∧
      ModelsCode pre ∧
      (∀ diff root, BlockDiff.WF full.σ diff → pre.stateRoot diff = .ok root →
        root = Id.run (mathStateRoot (m := Id) concrete (full.σ.apply diff))) := by
  refine ⟨full.wf, full.codeAuthentic, lookupAgreement full concrete,
    (codeAgreement full concrete).mpr rfl, ?_⟩
  intro diff root _ actual
  rw [providerRootId] at actual
  exact (Except.ok.inj actual).symm

/-- A code lookup at `Id` succeeds exactly when the digest is the supplied
empty-code hash or has an entry in the raw code table. -/
private theorem codeProgress_iff (full : FullState) (consts : HashConsts) (digest : Hash32) :
    (∃ code, (full.toPreState (m := Id) consts).getCode digest = .ok code) ↔
      digest = consts.emptyCodeHash ∨ ∃ code, full.σ.code[digest]? = some code := by
  by_cases reserved : digest = consts.emptyCodeHash
  · subst digest
    simp only [true_or]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨ByteArray.empty, codeReserved full consts⟩⟩
  · simp only [reserved, false_or]
    have stored := MathState.code?_of_ne full.σ consts digest reserved
    constructor
    · rintro ⟨code, actual⟩
      exact ⟨code, stored ▸ codeSuccess full consts digest code actual⟩
    · rintro ⟨code, found⟩
      refine ⟨code, ?_⟩
      change (match full.σ.code? consts digest with
        | some bytes => Except.ok bytes
        | none => Except.error (WitnessError.missing (WitnessItem.code digest))) = .ok code
      rw [stored, found]

private def hash (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)
private def owner : Address := Address.ofNat (2 ^ 159 + 67)
private def absent : Address := Address.ofNat 131
private def oldSlot : Bytes32 := FixedBytes.ofNat (2 ^ 252 + 53)
private def newSlot : Bytes32 := FixedBytes.ofNat 23
private def missingHash := hash 303
private def blob : ByteArray := ⟨#[0, 97, 127, 255, 0]⟩
private def digest := Id.run (KeccakQuery.keccak (m := Id) blob)
private def oldWord := U256.ofNat (2 ^ 255 + 41)
private def account : Account := ⟨2 ^ 69 + 131, U256.ofNat (2 ^ 255 + 97), digest⟩

private def base : MathState :=
  ⟨(∅ : Std.ExtTreeMap Address Account).insert owner account, ∅,
    (∅ : Std.ExtTreeMap Hash32 ByteArray).insert digest blob⟩

private theorem baseWf : MathState.WF base := by
  rw [MathState.wf_iff]
  simp [base]

private theorem baseAuthentic : CodeAuthentic base := by
  intro key bytes stored
  simp only [base, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty,
    Std.LawfulEqOrd.compare_eq_iff_eq] at stored
  by_cases same : digest = key
  · simp only [ite_eq_left same] at stored
    rw [← Option.some.inj stored, ← same]
    rfl
  · simp [same] at stored

private def seeded : Except StateError FullState :=
  (FullState.ofMath base baseWf baseAuthentic).setStorage owner oldSlot oldWord

private def emptyModel : MathState := ⟨∅, ∅, ∅⟩

private def emptyState : FullState := .ofMath emptyModel MathState.wf_empty (by
  intro h bytes stored
  simp [emptyModel] at stored)

private def emptyDiff : BlockDiff := ⟨∅, [], ∅, [], ∅, ∅, ∅⟩

private def replaceSlot (address : Address) (value : U256) : BlockDiff :=
  { emptyDiff with
    storageChanges := (∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).insert
      address ((∅ : Std.ExtTreeMap Bytes32 U256).insert newSlot value) }

private def clearRewrite : BlockDiff :=
  { replaceSlot owner (U256.ofNat 37) with storageClears := (∅ : Std.ExtTreeSet Address).insert owner }

private def deleteClear : BlockDiff :=
  { emptyDiff with
    accountChanges := (∅ : Std.ExtTreeMap Address (Option Account)).insert owner none
    storageClears := (∅ : Std.ExtTreeSet Address).insert owner }

private def codeOnly : BlockDiff :=
  { emptyDiff with
    codeChanges := (∅ : Std.ExtTreeMap Hash32 ByteArray).insert missingHash ⟨#[255, 1]⟩ }

private def rootBefore := hash 0x28ddb837bb5bc720eac13e14e9e4543e13b491748e3195563005ca87edb23eb9
private def rootLiveWrite := hash 0x51a3ac491d32f2941c982986abf2966dffb708c99ca91786a4e43548f6313492
private def rootClearRewrite := hash 0xee1d45a15d8adb911eb514c1761d03313372a2d7d36c596e03002379fa5d281c
private def emptyRoot := hash 0x56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421

private def hasSuccess {α : Type} [BEq α] (result : Except WitnessError α) (expected : α) : Bool :=
  match result with
  | .ok value => value == expected
  | .error _ => false

private def missingCodeIs (result : Except WitnessError ByteArray) (expected : Hash32) : Bool :=
  match result with
  | .error (.missing (.code actual)) => actual == expected
  | _ => false

private def lookupControl (s : FullState) : Bool :=
  let provider := s.toPreState (m := Id) concrete
  hasSuccess (provider.getAccount? owner) (some account) &&
    hasSuccess (provider.getAccount? absent) none &&
    hasSuccess (provider.getStorage owner oldSlot) oldWord &&
    hasSuccess (provider.getStorage owner newSlot) U256.zero &&
    hasSuccess (provider.getStorage absent oldSlot) U256.zero &&
    hasSuccess (provider.getCode digest) blob &&
    hasSuccess (provider.getCode concrete.emptyCodeHash) ByteArray.empty &&
    missingCodeIs (provider.getCode missingHash) missingHash

private def rootControl (s : FullState) : Bool :=
  let provider := s.toPreState (m := Id) concrete
  let orphan := replaceSlot absent (U256.ofNat 93)
  Id.run (s.stateRoot (m := Id) concrete) == rootBefore &&
    hasSuccess (provider.stateRoot emptyDiff) rootBefore &&
    hasSuccess (provider.stateRoot (replaceSlot owner (U256.ofNat 37))) rootLiveWrite &&
    hasSuccess (provider.stateRoot clearRewrite) rootClearRewrite &&
    hasSuccess (provider.stateRoot deleteClear) emptyRoot &&
    hasSuccess (provider.stateRoot codeOnly) rootBefore &&
    hasSuccess (provider.stateRoot orphan) rootBefore &&
    (s.σ.apply orphan).storageAt absent newSlot == U256.ofNat 93 &&
    (s.σ.apply codeOnly).code[missingHash]? == some ⟨#[255, 1]⟩ &&
    hasSuccess (provider.getStorage owner oldSlot) oldWord &&
    hasSuccess (provider.getStorage owner newSlot) U256.zero

#guard digest == hash 0x26e24b3569760508aa814a6166d693a11e7aeb02c90243701e06e1b73c00c872
#guard Id.run (emptyState.stateRoot (m := Id) concrete) == emptyRoot
#guard match seeded with
  | .ok s => lookupControl s && rootControl s
  | .error _ => false

private abbrev Observed := ExceptT Nat (_root_.StateM (List ByteArray))
private def prior : List ByteArray := [⟨#[17, 0, 33]⟩]
private def selected : HashConsts := { concrete with emptyCodeHash := digest, emptyTrieRoot := hash 47 }

private abbrev oracle (failAt : Option Nat) : KeccakQuery Observed :=
  ⟨fun input ↦ ExceptT.mk fun seen ↦
    let digest := Id.run (KeccakQuery.keccak (m := Id) input)
    let answer := if failAt = some seen.length then Except.error seen.length else .ok digest
    (answer, seen ++ [input])⟩

private def lookupTrace (s : FullState) : Bool :=
  letI : KeccakQuery Observed := oracle (some 1)
  let p := s.toPreState (m := Observed) selected
  let read := do
    let a ← p.getAccount? owner
    let v ← p.getStorage owner oldSlot
    let reserved ← p.getCode digest
    let missing ← p.getCode missingHash
    pure (hasSuccess a (some account) && hasSuccess v oldWord &&
      hasSuccess reserved ByteArray.empty && missingCodeIs missing missingHash)
  match read.run.run prior with
  | (.ok good, seen) => good && seen == prior
  | (.error _, _) => false

private def rootTrace (s : FullState) (delta : BlockDiff) : Bool :=
  letI : KeccakQuery Observed := oracle none
  let expected := (mathStateRoot (m := Observed) concrete (s.σ.apply delta)).run.run prior
  let p := s.toPreState (m := Observed) concrete
  match (p.stateRoot delta).run.run prior, expected with
  | (.ok (.ok digest), actual), (.ok want, trace) =>
    digest == want && actual == trace && actual.length > prior.length
  | _, _ => false

private def currentRootTrace (s : FullState) : Bool :=
  letI : KeccakQuery Observed := oracle none
  let expected := (mathStateRoot (m := Observed) concrete s.σ).run.run prior
  match (s.stateRoot (m := Observed) concrete).run.run prior, expected with
  | (.ok digest, actual), (.ok want, trace) =>
    digest == want && actual == trace && actual.length > prior.length
  | _, _ => false

private def rootFailure (s : FullState) : Bool :=
  letI : KeccakQuery Observed := oracle (some 1)
  let p := s.toPreState (m := Observed) concrete
  match (p.stateRoot clearRewrite).run.run prior with
  | (.error atIndex, seen) => atIndex == 1 && seen == prior ++ [newSlot.toBytes.toByteArray]
  | _ => false

private def emptyTrace : Bool :=
  letI : KeccakQuery Observed := oracle (some 1)
  match (emptyState.stateRoot (m := Observed) selected).run.run prior with
  | (.ok digest, seen) => digest == selected.emptyTrieRoot && seen == prior
  | _ => false

#guard emptyTrace
#guard match seeded with
  | .ok s => lookupTrace s && rootTrace s clearRewrite && currentRootTrace s && rootFailure s
  | .error _ => false

end STFSpec.Conformance.StateFull.ProviderChecks
