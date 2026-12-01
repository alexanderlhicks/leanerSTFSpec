/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.U32
import STFSpec.State.Account
import Std.Data.ExtTreeMap
import Std.Data.ExtTreeSet

/-!
# Block access list builder initialization

Library `EthBlock`. The current access index, account data and two memo tables are private.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–7.
-/

namespace STFSpec.Block

open STFSpec.Base

private local instance accountMemoOrd : Ord (U32 × Address) := lexOrd
private local instance storageMemoOrd : Ord (U32 × Address × Bytes32) := lexOrd

private structure AccountData where
  storageChanges : Std.ExtTreeMap U256 (Std.ExtTreeMap U32 U256)
  storageReads : Std.ExtTreeSet U256
  balance : Std.ExtTreeMap U32 U256
  nonce : Std.ExtTreeMap U32 U64
  code : Std.ExtTreeMap U32 ByteArray

/-- Block access list builder. EELS `src/ethereum/forks/amsterdam/block_access_lists.py:285–334`. -/
structure BalBuilder where
  private mk ::
  private index : U32
  private accounts : Std.ExtTreeMap Address AccountData
  private indexStartAccounts : Std.ExtTreeMap (U32 × Address) (Option State.Account)
  private indexStartStorage : Std.ExtTreeMap (U32 × Address × Bytes32) U256

namespace BalBuilder

/-- Initialize at access index zero with empty account and memo tables. -/
def empty : BalBuilder :=
  ⟨U32.zero, ∅, ∅, ∅⟩

/-- Replace the access index and retain the accumulated account and memo tables. -/
def setIndex (builder : BalBuilder) (index : U32) : BalBuilder :=
  { builder with index := index }

private theorem empty_fields :
    empty.index = U32.zero ∧ empty.accounts = ∅ ∧
      empty.indexStartAccounts = ∅ ∧ empty.indexStartStorage = ∅ :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem setIndex_fields (builder : BalBuilder) (index : U32) :
    (builder.setIndex index).index = index ∧
      (builder.setIndex index).accounts = builder.accounts ∧
      (builder.setIndex index).indexStartAccounts = builder.indexStartAccounts ∧
      (builder.setIndex index).indexStartStorage = builder.indexStartStorage :=
  ⟨rfl, rfl, rfl, rfl⟩

private def replacementControls : Bool :=
  let address := Address.ofNat 0
  let slot : Bytes32 := FixedBytes.ofNat 0
  let start := U32.ofNat 3
  let accountKey := (start, address)
  let storageKey := (start, address, slot)
  let value := U256.ofNat 19
  let builder : BalBuilder := {
    index := start
    accounts := empty.accounts.insert address ⟨∅, ∅, ∅, ∅, ∅⟩
    indexStartAccounts := empty.indexStartAccounts.insert accountKey none
    indexStartStorage := empty.indexStartStorage.insert storageKey value
  }
  empty.index == U32.zero &&
    empty.accounts.isEmpty && empty.indexStartAccounts.isEmpty && empty.indexStartStorage.isEmpty &&
    (empty.indexStartAccounts.get? accountKey).isNone &&
    [start, U32.ofNat (2 ^ 32 - 1), U32.zero, U32.zero, U32.one].all (fun index ↦
      let updated := builder.setIndex index
      updated.index == index &&
        updated.accounts.size == 1 && (updated.accounts.get? address).isSome &&
        updated.indexStartAccounts.size == 1 &&
        (match updated.indexStartAccounts.get? accountKey with
         | some none => true
         | _ => false) &&
        updated.indexStartStorage.size == 1 && updated.indexStartStorage.get? storageKey == some value)

#guard replacementControls

end BalBuilder
end STFSpec.Block
