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

private def emptyAccountData : AccountData :=
  ⟨∅, ∅, ∅, ∅, ∅⟩

private def editAccount (builder : BalBuilder) (address : Address)
    (edit : Option AccountData → Option AccountData) : BalBuilder :=
  { builder with accounts := builder.accounts.alter address edit }

private def addToAccount (builder : BalBuilder) (address : Address)
    (edit : AccountData → AccountData) : BalBuilder :=
  editAccount builder address (fun account => some (edit (account.getD emptyAccountData)))

private abbrev StorageChanges :=
  Std.ExtTreeMap U256 (Std.ExtTreeMap U32 U256)

private def recordWrite (writes : StorageChanges) (slot : U256) (index : U32)
    (value : U256) : StorageChanges :=
  writes.alter slot (fun current => some ((current.getD ∅).insert index value))

private def eraseWrite (writes : StorageChanges) (slot : U256) (index : U32) : StorageChanges :=
  writes.alter slot fun current =>
    current.bind fun entries =>
      let retained := entries.erase index
      if retained.isEmpty then none else some retained

private def recordNonce (nonces : Std.ExtTreeMap U32 U64) (index : U32)
    (nonce : U64) : Std.ExtTreeMap U32 U64 :=
  nonces.alter index fun current =>
    match current with
    | none => some nonce
    | some stored => some (if stored.toNat < nonce.toNat then nonce else stored)

/-- Record the last storage value at the selected slot and index. -/
def addStorageWrite :
    BalBuilder → Address → U256 → U32 → U256 → BalBuilder :=
  fun builder address slot index value =>
    addToAccount builder address fun account =>
      { account with storageChanges := recordWrite account.storageChanges slot index value }

/-- Record a storage read, retaining pending writes to the same slot. -/
def addStorageRead : BalBuilder → Address → U256 → BalBuilder :=
  fun builder address slot =>
    addToAccount builder address fun account =>
      { account with storageReads := account.storageReads.insert slot }

/-- Record the last balance at the selected index. -/
def addBalanceChange : BalBuilder → Address → U32 → U256 → BalBuilder :=
  fun builder address index balance =>
    addToAccount builder address fun account =>
      { account with balance := account.balance.insert index balance }

/-- Record the maximum unsigned nonce at the selected index. -/
def addNonceChange : BalBuilder → Address → U32 → U64 → BalBuilder :=
  fun builder address index nonce =>
    addToAccount builder address fun account =>
      { account with nonce := recordNonce account.nonce index nonce }

/-- Record the last code value at the selected index. -/
def addCodeChange : BalBuilder → Address → U32 → ByteArray → BalBuilder :=
  fun builder address index code =>
    addToAccount builder address fun account =>
      { account with code := account.code.insert index code }

/-- Erase the selected write and omit an empty resulting slot map. -/
def removeStorageWrite :
    BalBuilder → Address → U256 → U32 → BalBuilder :=
  fun builder address slot index =>
    editAccount builder address (Option.map fun account =>
      { account with storageChanges := eraseWrite account.storageChanges slot index })

/-- Erase the balance change at the selected index. -/
def removeBalanceChange : BalBuilder → Address → U32 → BalBuilder :=
  fun builder address index =>
    editAccount builder address (Option.map fun account =>
      { account with balance := account.balance.erase index })

/-- Erase the nonce change at the selected index. -/
def removeNonceChange : BalBuilder → Address → U32 → BalBuilder :=
  fun builder address index =>
    editAccount builder address (Option.map fun account =>
      { account with nonce := account.nonce.erase index })

/-- Erase the code change at the selected index. -/
def removeCodeChange : BalBuilder → Address → U32 → BalBuilder :=
  fun builder address index =>
    editAccount builder address (Option.map fun account =>
      { account with code := account.code.erase index })

/-- Ensure the selected account entry exists. -/
def addTouchedAccount : BalBuilder → Address → BalBuilder :=
  fun builder address => addToAccount builder address id

private theorem editAccount_eq (builder : BalBuilder) (address queried : Address)
    (edit : Option AccountData → Option AccountData) :
    let updated := editAccount builder address edit
    updated.index = builder.index ∧ updated.indexStartAccounts = builder.indexStartAccounts ∧
      updated.indexStartStorage = builder.indexStartStorage ∧
      updated.accounts[queried]? =
        if address = queried then edit builder.accounts[address]? else builder.accounts[queried]? := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [editAccount, Std.ExtTreeMap.getElem?_alter, Std.compare_eq_iff_eq]

private theorem recordWrite_eq (writes : StorageChanges) (slot queried : U256) (index : U32)
    (value : U256) :
    (recordWrite writes slot index value)[queried]? =
      if slot = queried then some ((writes[slot]?.getD ∅).insert index value)
      else writes[queried]? := by
  simp only [recordWrite, Std.ExtTreeMap.getElem?_alter, Std.compare_eq_iff_eq]

private theorem eraseWrite_eq (writes : StorageChanges) (slot queried : U256) (index : U32) :
    (eraseWrite writes slot index)[queried]? =
      if slot = queried then
        match writes[slot]? with
        | none => none
        | some entries =>
          let retained := entries.erase index
          if retained.isEmpty then none else some retained
      else writes[queried]? := by
  simp only [eraseWrite, Std.ExtTreeMap.getElem?_alter, Std.compare_eq_iff_eq]
  cases writes[slot]? <;> rfl

private theorem insertIndex_eq {α : Type} (entries : Std.ExtTreeMap U32 α)
    (index queried : U32) (value : α) :
    (entries.insert index value)[queried]? =
      if index = queried then some value else entries[queried]? := by
  simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]

private theorem eraseIndex_eq {α : Type} (entries : Std.ExtTreeMap U32 α)
    (index queried : U32) :
    (entries.erase index)[queried]? =
      if index = queried then none else entries[queried]? := by
  simp only [Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq]

private theorem recordNonce_eq (nonces : Std.ExtTreeMap U32 U64) (index queried : U32)
    (nonce : U64) :
    (recordNonce nonces index nonce)[queried]? =
      if index = queried then
        match nonces[index]? with
        | none => some nonce
        | some stored => some (if stored.toNat < nonce.toNat then nonce else stored)
      else nonces[queried]? := by
  simp only [recordNonce, Std.ExtTreeMap.getElem?_alter, Std.compare_eq_iff_eq]

private theorem readSet_insert (reads : Std.ExtTreeSet U256) (slot queried : U256) :
    queried ∈ reads.insert slot ↔ slot = queried ∨ queried ∈ reads := by
  simp only [Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq]

private theorem recordWrite_keeps_nonempty (writes : StorageChanges) (slot queried : U256)
    (index : U32) (value : U256) (entries : Std.ExtTreeMap U32 U256)
    (previous : ∀ (key : U256) (current : Std.ExtTreeMap U32 U256),
      writes[key]? = some current → current.isEmpty = false)
    (found : (recordWrite writes slot index value)[queried]? = some entries) :
    entries.isEmpty = false := by
  rw [recordWrite_eq] at found
  split at found
  · cases found
    apply Std.ExtTreeMap.isEmpty_eq_false_iff.mpr
    intro empty
    have lookedUp := congrArg (fun (map : Std.ExtTreeMap U32 U256) => map[index]?) empty
    simp at lookedUp
  · exact previous queried entries found

private theorem eraseWrite_keeps_nonempty (writes : StorageChanges) (slot queried : U256)
    (index : U32) (entries : Std.ExtTreeMap U32 U256)
    (previous : ∀ (key : U256) (current : Std.ExtTreeMap U32 U256),
      writes[key]? = some current → current.isEmpty = false)
    (found : (eraseWrite writes slot index)[queried]? = some entries) :
    entries.isEmpty = false := by
  rw [eraseWrite_eq] at found
  split at found
  · cases h : writes[slot]? with
    | none => simp [h] at found
    | some old =>
      simp only [h] at found
      split at found
      · simp at found
      · rename_i retained
        cases found
        simpa using retained
  · exact previous queried entries found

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

private def mutationControls : Bool :=
  let address := Address.ofNat 1
  let absent := Address.ofNat 2
  let current := U32.ofNat 41
  let selected := U32.ofNat (2^32 - 1)
  let slot := U256.ofNat 5
  let value := U256.ofNat 19
  let greater := U64.ofNat (2^64 - 1)
  let key : Bytes32 := FixedBytes.ofNat 7
  let code := ByteArray.mk #[0, 0xff]
  let initial : BalBuilder :=
    { empty with
      index := current
      indexStartAccounts := empty.indexStartAccounts.insert (current, address) none
      indexStartStorage := empty.indexStartStorage.insert (current, address, key) value }
  let filled := initial
    |>.removeStorageWrite absent slot selected
    |>.addStorageRead address slot
    |>.addStorageWrite address slot selected U256.zero
    |>.addStorageWrite address slot selected value
    |>.addBalanceChange address selected value
    |>.addNonceChange address selected greater
    |>.addNonceChange address selected U64.zero
    |>.addCodeChange address selected code
    |>.addTouchedAccount address
  let erased := filled
    |>.removeStorageWrite address slot selected
    |>.removeBalanceChange address selected
    |>.removeNonceChange address selected
    |>.removeCodeChange address selected
  match filled.accounts[address]?, erased.accounts[address]? with
  | some raw, some retained =>
    filled.index == current && erased.index == current &&
    (erased.indexStartAccounts[(current, address)]?.isSome) &&
    erased.indexStartAccounts[(current, address)]?.join.isNone &&
    erased.indexStartStorage[(current, address, key)]? == some value &&
    (erased.accounts[absent]?.isNone) &&
    (raw.storageChanges[slot]?.bind (fun map => map[selected]?)) == some value &&
    raw.balance[selected]? == some value && raw.nonce[selected]? == some greater &&
    (raw.code[selected]?.map ByteArray.toList) == some code.toList &&
    raw.storageReads.contains slot && retained.storageReads.contains slot &&
    retained.storageChanges.isEmpty && retained.balance.isEmpty && retained.nonce.isEmpty &&
    retained.code.isEmpty
  | _, _ => false

#guard mutationControls

end BalBuilder
end STFSpec.Block
