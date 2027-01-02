/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.StateWitness

/-!
# Fixed-scope witness callback clients

Library `EthConformance`. Facade clients check that a `withWitness` callback cannot return its
provider or run an action of another monad, and check the four replies on an empty witness.
Spec guidance: `STFSpec/informal/modules/EthStateWitness.md` §§5 and 7.
-/

set_option autoImplicit false
set_option warningAsError true

namespace STFSpec.Conformance.StateWitness.FixedWitnessCallerProofs

open STFSpec.Base STFSpec.Commit STFSpec.Hash STFSpec.State STFSpec.StateWitness

/-- Control helper: the block diff with no writes. -/
private def emptyDiff : BlockDiff := ⟨∅, [], ∅, [], ∅, ∅, ∅⟩

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
#check fun (consts : HashConsts) (nodes : NodeDB) (codes : CodeDB) (parent : Hash32) ↦
  (withWitness consts nodes codes parent fun provider ↦
    pure (show PreState Id from provider) : PreState Id)

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
#check fun {foreign : Type → Type} (consts : HashConsts) (nodes : NodeDB) (codes : CodeDB)
    (parent : Hash32) (other : PreState foreign) ↦
  (withWitness consts nodes codes parent fun {m} _ _ _ current ↦ do
    let address := Address.ofNat 23
    let _ ← (show m (Except WitnessError (Option Account)) from other.getAccount? address)
    current.getAccount? address : Except WitnessError (Option Account))

/-- Control helper: read one account, its first slot, the code of `key` and the empty-diff
root through `withWitness`. -/
private def readReply (consts : HashConsts) (parent : Hash32) (key : Hash32) :
    Except WitnessError (Option Account) × Except WitnessError U256 ×
      Except WitnessError ByteArray × Except WitnessError Hash32 :=
  withWitness consts ⟨∅⟩ ⟨∅⟩ parent fun provider ↦ do
    let address := Address.ofNat 23
    let account ← provider.getAccount? address
    let storage ← provider.getStorage address (FixedBytes.ofNat 0)
    let code ← provider.getCode key
    let root ← provider.stateRoot emptyDiff
    pure (account, storage, code, root)

#guard
  let consts := HashConsts.literals
  let missingParent := consts.emptyCodeHash
  let absentCode := Hash32.ofBytes32 (FixedBytes.ofNat 17)
  let empty := readReply consts consts.emptyTrieRoot consts.emptyCodeHash
  let missing := readReply consts missingParent absentCode
  match empty, missing with
  | (.ok none, .ok zero, .ok code, .ok root),
      (.error (.missing (.node accountParent)), .error (.missing (.node storageParent)),
        .error (.missing (.code digest)), .error (.missing (.node replayParent))) =>
    zero == U256.zero && code == ByteArray.empty && root == consts.emptyTrieRoot &&
      accountParent == missingParent && storageParent == missingParent &&
      replayParent == missingParent && digest == absentCode
  | _, _ => false

end STFSpec.Conformance.StateWitness.FixedWitnessCallerProofs
