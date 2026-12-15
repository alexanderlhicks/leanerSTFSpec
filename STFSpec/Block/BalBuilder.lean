/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.U32
import STFSpec.Block.BlockAccessList
import STFSpec.State.BlockState
import STFSpec.State.Code
import STFSpec.State.PreTxReads
import Std.Data.ExtTreeMap
import Std.Data.ExtTreeSet

/-!
# Block access list builder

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

/-- Local result diagnostics of replaying one transaction into the BAL builder (Q118). -/
inductive BalUpdateError where
  | state (error : State.StateError)
  | nonceOverflow (address : Address) (nonce : Nat)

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

private def slotLt (a b : U256) : Prop := a.toNat < b.toNat

private def excludeWrites : List U256 → List U256 → List U256
  | [], _ => []
  | reads, [] => reads
  | read :: reads, write :: writes =>
    match compare read write with
    | .lt => read :: excludeWrites reads (write :: writes)
    | .eq => excludeWrites reads writes
    | .gt => excludeWrites (read :: reads) writes
termination_by reads writes => reads.length + writes.length

private theorem not_mem_cons_of_lt {slot first : U256} {tail : List U256}
    (smaller : slotLt slot first) (sorted : (first :: tail).Pairwise slotLt) :
    slot ∉ first :: tail := by
  intro member
  rcases List.mem_cons.mp member with equal | later
  · subst slot
    exact (Nat.lt_irrefl _) smaller
  · have bigger := (List.pairwise_cons.mp sorted).1 slot later
    exact (Nat.lt_asymm smaller) bigger

private theorem filterWithoutHead {reads writes : List U256} {write : U256}
    (absent : write ∉ reads) :
    reads.filter (fun read => decide (read ∉ write :: writes)) =
      reads.filter (fun read => decide (read ∉ writes)) := by
  apply List.filter_congr
  intro read member
  have different : read ≠ write := by
    intro equal
    subst read
    exact absent member
  simp [List.mem_cons, different]

private theorem excludeWrites_eq_filter (reads writes : List U256)
    (orderedReads : reads.Pairwise slotLt) (orderedWrites : writes.Pairwise slotLt) :
    excludeWrites reads writes = reads.filter (fun read => decide (read ∉ writes)) := by
  cases reads with
  | nil => simp [excludeWrites]
  | cons read reads =>
    cases writes with
    | nil =>
      rw [excludeWrites]
      · symm
        apply List.filter_eq_self.mpr
        intro _ _
        simp
      · exact List.cons_ne_nil _ _
    | cons write writes =>
      have orderedReadTail := (List.pairwise_cons.mp orderedReads).2
      have orderedWriteTail := (List.pairwise_cons.mp orderedWrites).2
      rw [excludeWrites]
      cases comparison : compare read write with
      | lt =>
        have readAbsent := not_mem_cons_of_lt (U256.compare_eq_lt_iff _ _ |>.mp comparison) orderedWrites
        rw [List.filter_cons_of_pos (p := fun slot => decide (slot ∉ write :: writes)) (decide_eq_true readAbsent)]
        rw [excludeWrites_eq_filter reads (write :: writes) orderedReadTail orderedWrites]
      | eq =>
        have equal := U256.compare_eq_eq_iff _ _ |>.mp comparison
        subst write
        have readAbsent : read ∉ reads := by
          intro member
          exact (Nat.lt_irrefl _) ((List.pairwise_cons.mp orderedReads).1 read member)
        rw [List.filter_cons_of_neg (p := fun slot => decide (slot ∉ read :: writes)) (by simp)]
        rw [filterWithoutHead readAbsent]
        exact excludeWrites_eq_filter reads writes orderedReadTail orderedWriteTail
      | gt =>
        have writeAbsent := not_mem_cons_of_lt (U256.compare_eq_gt_iff _ _ |>.mp comparison) orderedReads
        rw [filterWithoutHead writeAbsent]
        exact excludeWrites_eq_filter (read :: reads) writes orderedReads orderedWriteTail
termination_by reads.length + writes.length

private theorem materialized_reads_eq_filter {α : Type}
    (reads : Std.ExtTreeSet U256) (writes : Std.ExtTreeMap U256 α) :
    excludeWrites reads.toList writes.keys =
      reads.toList.filter (fun read => decide (read ∉ writes)) := by
  have orderedReads : reads.toList.Pairwise slotLt :=
    Std.ExtTreeSet.ordered_toList.imp (fun h => U256.compare_eq_lt_iff _ _ |>.mp h)
  have orderedWrites : writes.keys.Pairwise slotLt :=
    Std.ExtTreeMap.ordered_keys.imp (fun h => U256.compare_eq_lt_iff _ _ |>.mp h)
  rw [excludeWrites_eq_filter _ _ orderedReads orderedWrites]
  apply List.filter_congr
  intro read _
  simp

private def excludeWritesRev (keptReversed : List U256) : List U256 → List U256 → List U256
  | [], _ => keptReversed.reverse
  | reads, [] => keptReversed.reverseAux reads
  | read :: reads, write :: writes =>
    match compare read write with
    | .lt => excludeWritesRev (read :: keptReversed) reads (write :: writes)
    | .eq => excludeWritesRev keptReversed reads writes
    | .gt => excludeWritesRev keptReversed (read :: reads) writes
termination_by reads writes => reads.length + writes.length

private theorem excludeWritesRev_eq (keptReversed reads writes : List U256) :
    excludeWritesRev keptReversed reads writes = keptReversed.reverse ++ excludeWrites reads writes := by
  cases reads with
  | nil => simp [excludeWritesRev, excludeWrites]
  | cons read reads =>
    cases writes with
    | nil => simp [excludeWritesRev, excludeWrites, List.reverseAux_eq]
    | cons write writes =>
      rw [excludeWritesRev, excludeWrites]
      cases comparison : compare read write with
      | lt =>
        rw [excludeWritesRev_eq (read :: keptReversed) reads (write :: writes)]
        simp [List.reverse_cons]
      | eq => exact excludeWritesRev_eq keptReversed reads writes
      | gt => exact excludeWritesRev_eq keptReversed (read :: reads) writes
termination_by reads.length + writes.length

private theorem linear_reads_eq_filter {α : Type}
    (reads : Std.ExtTreeSet U256) (writes : Std.ExtTreeMap U256 α) :
    excludeWritesRev [] reads.toList writes.keys =
      reads.toList.filter (fun read => decide (read ∉ writes)) := by
  rw [excludeWritesRev_eq]
  exact materialized_reads_eq_filter reads writes

private def materializeAccount (address : Address) (account : AccountData) : AccountChanges where
  address := address
  storageChanges := account.storageChanges.toList.map fun (slot, writes) =>
    ⟨slot, writes.toList.map fun (index, value) => ⟨index, value⟩⟩
  storageReads := excludeWritesRev [] account.storageReads.toList account.storageChanges.keys
  balanceChanges := account.balance.toList.map fun (index, value) => ⟨index, value⟩
  nonceChanges := account.nonce.toList.map fun (index, value) => ⟨index, value⟩
  codeChanges := account.code.toList.map fun (index, value) => ⟨index, value⟩

/-- Materialize every builder account in address order.
EELS `src/ethereum/forks/amsterdam/block_access_lists.py:625–686`. -/
def build (builder : BalBuilder) : BlockAccessList :=
  builder.accounts.foldl
    (fun accounts address entry => accounts.push (materializeAccount address entry)) #[]

private theorem materializeAccount_reads (address : Address) (account : AccountData) :
    (materializeAccount address account).storageReads =
      account.storageReads.toList.filter (fun slot => decide (slot ∉ account.storageChanges)) :=
  linear_reads_eq_filter account.storageReads account.storageChanges

private theorem read_slot_mem (address : Address) (account : AccountData) (slot : U256) :
    slot ∈ (materializeAccount address account).storageReads ↔
      slot ∈ account.storageReads ∧ slot ∉ account.storageChanges := by
  rw [materializeAccount_reads]
  simp only [List.mem_filter, Std.ExtTreeSet.mem_toList, decide_eq_true_eq]

private theorem read_slots_ordered (address : Address) (account : AccountData) :
    (materializeAccount address account).storageReads.Pairwise slotLt := by
  rw [materializeAccount_reads]
  exact (Std.ExtTreeSet.ordered_toList.imp fun h => (U256.compare_eq_lt_iff _ _).mp h).filter _

private theorem materializePush_toList (entries : List (Address × AccountData))
    (result : Array AccountChanges) :
    (entries.foldl (fun acc (address, entry) => acc.push (materializeAccount address entry)) result).toList =
      result.toList ++ entries.map fun (address, entry) => materializeAccount address entry := by
  induction entries generalizing result with
  | nil => simp
  | cons entry entries ih =>
    rcases entry with ⟨address, data⟩
    simp only [List.foldl_cons, List.map_cons, ih, Array.toList_push, List.append_assoc,
      List.singleton_append]

private theorem build_toList (builder : BalBuilder) :
    (build builder).toList = builder.accounts.toList.map
      fun (address, entry) => materializeAccount address entry := by
  rw [build, Std.ExtTreeMap.foldl_eq_foldl_toList, materializePush_toList]
  rfl

private theorem addresses_ordered (builder : BalBuilder) :
    (build builder).toList.Pairwise (fun a b => compare a.address b.address = .lt) := by
  rw [build_toList, List.pairwise_map]
  exact Std.ExtTreeMap.ordered_keys_toList

private theorem storage_key_toNat (key : Bytes32) :
    (U256.ofNat key.toNat).toNat = key.toNat :=
  U256.toNat_ofNat_of_lt (by simpa only using key.toNat_lt)

private theorem storage_key_injective (first second : Bytes32)
    (same : U256.ofNat first.toNat = U256.ofNat second.toNat) : first = second := by
  apply FixedBytes.toNat_inj.mp
  simpa only [storage_key_toNat] using congrArg U256.toNat same

private theorem orderedIndices {α β : Type} (entries : Std.ExtTreeMap U32 α)
    (encode : U32 × α → β) (index : β → U32)
    (preserves : ∀ entry, index (encode entry) = entry.1) :
    (entries.toList.map encode).Pairwise (fun a b => (index a).toNat < (index b).toNat) := by
  rw [List.pairwise_map]
  simpa only [preserves] using
    (Std.ExtTreeMap.ordered_keys_toList (t := entries)).imp (fun h => (U32.compare_eq_lt_iff _ _).mp h)

private theorem storage_slots_ordered (address : Address) (account : AccountData) :
    (materializeAccount address account).storageChanges.Pairwise
      (fun a b => a.slot.toNat < b.slot.toNat) := by
  change (account.storageChanges.toList.map
    (fun (slot, writes) => SlotChanges.mk slot (writes.toList.map fun (index, value) => ⟨index, value⟩))).Pairwise _
  rw [List.pairwise_map]
  exact Std.ExtTreeMap.ordered_keys_toList.imp (fun h => (U256.compare_eq_lt_iff _ _).mp h)

private theorem storage_indices_ordered (writes : Std.ExtTreeMap U32 U256) :
    (writes.toList.map (fun (index, value) => StorageChange.mk index value)).Pairwise
      (fun a b => a.blockAccessIndex.toNat < b.blockAccessIndex.toNat) :=
  orderedIndices writes _ StorageChange.blockAccessIndex (by intro entry; cases entry; rfl)

private theorem account_indices_ordered (address : Address) (account : AccountData) :
    let entry := materializeAccount address account
    entry.balanceChanges.Pairwise
        (fun a b => a.blockAccessIndex.toNat < b.blockAccessIndex.toNat) ∧
      entry.nonceChanges.Pairwise
        (fun a b => a.blockAccessIndex.toNat < b.blockAccessIndex.toNat) ∧
      entry.codeChanges.Pairwise
        (fun a b => a.blockAccessIndex.toNat < b.blockAccessIndex.toNat) :=
  ⟨orderedIndices account.balance _ BalanceChange.blockAccessIndex (by intro entry; cases entry; rfl),
    orderedIndices account.nonce _ NonceChange.blockAccessIndex (by intro entry; cases entry; rfl),
    orderedIndices account.code _ CodeChange.blockAccessIndex (by intro entry; cases entry; rfl)⟩

private def readSetAt (builder : BalBuilder) (address : Address) : Std.ExtTreeSet U256 :=
  (builder.accounts[address]?.map AccountData.storageReads).getD ∅

private theorem readSetAt_addStorageRead (builder : BalBuilder) (address queried : Address) (slot : U256) :
    readSetAt (builder.addStorageRead address slot) queried =
      if address = queried then (readSetAt builder queried).insert slot else readSetAt builder queried := by
  unfold readSetAt addStorageRead addToAccount
  rw [(editAccount_eq builder address queried _).2.2.2]
  split
  · rename_i same
    subst queried
    cases builder.accounts[address]? <;> rfl
  · rfl

private theorem readSetAt_addTouchedAccount (builder : BalBuilder) (address queried : Address) :
    readSetAt (builder.addTouchedAccount address) queried = readSetAt builder queried := by
  unfold readSetAt addTouchedAccount addToAccount
  rw [(editAccount_eq builder address queried _).2.2.2]
  split
  · rename_i same
    subst queried
    cases builder.accounts[address]? <;> rfl
  · rfl

private def addPair (builder : BalBuilder) (pair : Address × Bytes32) : BalBuilder :=
  builder.addStorageRead pair.1 (U256.ofNat pair.2.toNat)

private theorem foldTouch_reads (addresses : List Address) (builder : BalBuilder) (queried : Address) :
    readSetAt (addresses.foldl BalBuilder.addTouchedAccount builder) queried = readSetAt builder queried := by
  induction addresses generalizing builder with
  | nil => rfl
  | cons address addresses ih =>
    rw [List.foldl_cons, ih, readSetAt_addTouchedAccount]

private theorem foldStorage_reads (entries : List (Address × Bytes32)) (builder : BalBuilder)
    (queried : Address) (slot : U256) :
    slot ∈ readSetAt (entries.foldl addPair builder) queried ↔
      slot ∈ readSetAt builder queried ∨ entries.any (fun entry =>
        decide (entry.1 = queried ∧ U256.ofNat entry.2.toNat = slot)) = true := by
  induction entries generalizing builder with
  | nil => simp
  | cons entry entries ih =>
    rw [List.foldl_cons, ih, addPair, readSetAt_addStorageRead]
    by_cases same : entry.1 = queried
    · simp [same, List.any_cons, Bool.or_eq_true, or_assoc, or_left_comm]
    · simp [same, List.any_cons]

private def collectBlockReads {m : Type → Type} (builder : BalBuilder)
    (block : State.BlockState m) : BalBuilder :=
  let withStorage := block.storageReads.fold addPair builder
  block.accountReads.fold BalBuilder.addTouchedAccount withStorage

private theorem observed_storage_reads {m : Type → Type} (block : State.BlockState m)
    (builder : BalBuilder) (queried : Address) (slot : U256) :
    slot ∈ readSetAt (collectBlockReads builder block) queried ↔
      slot ∈ readSetAt builder queried ∨ ∃ entry ∈ block.storageReads,
        entry.1 = queried ∧ U256.ofNat entry.2.toNat = slot := by
  unfold collectBlockReads
  rw [Std.HashSet.fold_eq_foldl_toList, foldTouch_reads, Std.HashSet.fold_eq_foldl_toList,
    foldStorage_reads, List.any_eq_true]
  simp only [Std.HashSet.mem_toList, decide_eq_true_eq]

section

open STFSpec.State

private def stateResult {m : Type → Type} [Monad m] {α : Type}
    (read : m (Except StateError α)) : ExceptT BalUpdateError m α :=
  ExceptT.mk do
    let result ← read
    pure (result.mapError BalUpdateError.state)

private def memoizedAccount {m : Type → Type} [Monad m] (builder : BalBuilder)
    (tx : TxState m) (address : Address) :
    ExceptT BalUpdateError m (Option Account × BalBuilder) := do
  let key := (builder.index, address)
  match builder.indexStartAccounts[key]? with
  | some value => pure (value, builder)
  | none =>
    let value ← stateResult (preTxAccount tx address)
    pure (value, { builder with
      indexStartAccounts := builder.indexStartAccounts.insert key value })

private def memoizedStorage {m : Type → Type} [Monad m] (builder : BalBuilder)
    (tx : TxState m) (address : Address) (slot : Bytes32) :
    ExceptT BalUpdateError m (U256 × BalBuilder) := do
  let key := (builder.index, address, slot)
  match builder.indexStartStorage[key]? with
  | some value => pure (value, builder)
  | none =>
    let value ← stateResult (preTxStorage tx address slot)
    pure (value, { builder with
      indexStartStorage := builder.indexStartStorage.insert key value })

private def updateNonce {m : Type → Type} [Monad m] (builder : BalBuilder)
    (address : Address) (pre post : Account) : ExceptT BalUpdateError m BalBuilder := do
  if pre.nonce = post.nonce then
    pure (builder.removeNonceChange address builder.index)
  else
    match U64.ofNat? post.nonce with
    | none => throw (.nonceOverflow address post.nonce)
    | some nonce => pure (builder.addNonceChange address builder.index nonce)

private def accountWrite {m : Type → Type} [Monad m] (builder : BalBuilder)
    (tx : TxState m) (address : Address) (postValue : Option Account) :
    ExceptT BalUpdateError m (BalBuilder × TxState m) := do
  let (preValue, builder) ← memoizedAccount builder tx address
  let fallback := emptyAccount tx.block.consts
  let pre := preValue.getD fallback
  let post := postValue.getD fallback
  let builder :=
    if pre.balance = post.balance then builder.removeBalanceChange address builder.index
    else builder.addBalanceChange address builder.index post.balance
  let builder ← updateNonce builder address pre post
  if pre.codeHash = post.codeHash then
    pure (builder.removeCodeChange address builder.index, tx)
  else
    let (code, observed) ← stateResult ((getCode post.codeHash).run tx).run
    pure (builder.addCodeChange address builder.index code, observed)

private def visitAccount {m : Type → Type} [Monad m]
    (running : BalBuilder × TxState m) (address : Address) :
    ExceptT BalUpdateError m (BalBuilder × TxState m) :=
  match running.2.rev.accountWrites[address]? with
  | none => pure running
  | some post => accountWrite running.1 running.2 address post

private def visitSlot {m : Type → Type} [Monad m] (tx : TxState m)
    (address : Address) (values : Std.ExtTreeMap Bytes32 U256)
    (builder : BalBuilder) (slot : Bytes32) : ExceptT BalUpdateError m BalBuilder := do
  match values[slot]? with
  | none => pure builder
  | some post =>
    let (pre, builder) ← memoizedStorage builder tx address slot
    let word := U256.ofNat slot.toNat
    if pre = post then pure (builder.removeStorageWrite address word builder.index)
    else pure (builder.addStorageWrite address word builder.index post)

private def visitStorage {m : Type → Type} [Monad m] (tx : TxState m)
    (builder : BalBuilder) (address : Address) : ExceptT BalUpdateError m BalBuilder :=
  match tx.rev.storageWrites[address]? with
  | none => pure builder
  | some slots =>
    let order := (tx.rev.storageSlotOrder[address]?).getD WriteOrder.empty
    order.toList.foldlM (visitSlot tx address slots) builder

end

end BalBuilder

/-- Replay the recorded account and storage writes at the builder's current index.
The successful result retains the transaction state from the ordered code reads.
EELS `src/ethereum/forks/amsterdam/block_access_lists.py:765–824` at the pin. -/
def updateBuilderFromTx {m : Type → Type} [Monad m] (builder : BalBuilder) (tx : State.TxState m) :
    m (Except BalUpdateError (BalBuilder × State.TxState m)) :=
  do
    let accounts ← (tx.rev.accountOrder.toList.foldlM BalBuilder.visitAccount (builder, tx)).run
    match accounts with
    | .error error => pure (.error error)
    | .ok (builder, observed) =>
      let storage ← (observed.rev.storageAddressOrder.toList.foldlM
        (BalBuilder.visitStorage observed) builder).run
      match storage with
      | .error error => pure (.error error)
      | .ok builder => pure (.ok (builder, observed))


/-- Add block storage and account reads, then materialize the resulting list.
EELS `src/ethereum/forks/amsterdam/block_access_lists.py:827–847`. -/
def buildBlockAccessList {m : Type → Type} (builder : BalBuilder)
    (block : State.BlockState m) : BlockAccessList :=
  (BalBuilder.collectBlockReads builder block).build

private theorem buildBlockAccessList_reads {m n : Type → Type} (builder : BalBuilder)
    (first : State.BlockState m) (second : State.BlockState n)
    (accountReads : first.accountReads = second.accountReads)
    (storageReads : first.storageReads = second.storageReads) :
    buildBlockAccessList builder first = buildBlockAccessList builder second := by
  simp only [buildBlockAccessList, BalBuilder.collectBlockReads, accountReads, storageReads]

namespace UpdaterChecks

open STFSpec.State BalBuilder

private theorem skippedAccount {m : Type → Type} [Monad m] (builder : BalBuilder)
    (tx : TxState m) (address : Address) (missing : tx.rev.accountWrites[address]? = none) :
    (visitAccount (builder, tx) address).run = pure (.ok (builder, tx)) := by
  rw [visitAccount, missing]
  rfl

private theorem cachedAbsence {m : Type → Type} [Monad m] (builder : BalBuilder)
    (tx : TxState m) (address : Address)
    (hit : builder.indexStartAccounts[(builder.index, address)]? = some none) :
    (memoizedAccount builder tx address).run = pure (.ok (none, builder)) := by
  simp only [memoizedAccount, hit]
  rfl

private theorem cachedZero {m : Type → Type} [Monad m] (builder : BalBuilder)
    (tx : TxState m) (address : Address) (slot : Bytes32)
    (hit : builder.indexStartStorage[(builder.index, address, slot)]? = some U256.zero) :
    (memoizedStorage builder tx address slot).run = pure (.ok (U256.zero, builder)) := by
  simp only [memoizedStorage, hit]
  rfl

private theorem unchangedNonce {m : Type → Type} [Monad m] (builder : BalBuilder)
    (address : Address) (pre post : Account) (same : pre.nonce = post.nonce) :
    (updateNonce builder address pre post : ExceptT BalUpdateError m BalBuilder).run =
      pure (.ok (builder.removeNonceChange address builder.index)) := by
  rw [updateNonce, ite_eq_left same]
  rfl

private theorem reachedNonceOverflow {m : Type → Type} [Monad m] (builder : BalBuilder)
    (address : Address) (pre post : Account) (different : pre.nonce ≠ post.nonce)
    (tooLarge : 2 ^ 64 ≤ post.nonce) :
    (updateNonce builder address pre post : ExceptT BalUpdateError m BalBuilder).run =
      pure (.error (.nonceOverflow address post.nonce)) := by
  rw [updateNonce, ite_eq_right different, (U64.ofNat?_eq_none_iff _).mpr tooLarge]
  rfl

private theorem missingSlots {m : Type → Type} [Monad m] (builder : BalBuilder)
    (tx : TxState m) (address : Address) (present : Std.ExtTreeMap Bytes32 U256)
    (found : tx.rev.storageWrites[address]? = some present)
    (noIndex : tx.rev.storageSlotOrder[address]? = none) :
    (visitStorage tx builder address).run = pure (.ok builder) := by
  simp only [visitStorage, found, noIndex, Option.getD_none, WriteOrder.toList_empty, List.foldlM_nil]
  rfl

private theorem stateResult_action {m : Type → Type} [Monad m] {α : Type}
    (read : m (Except StateError α)) :
    (stateResult read).run = (do
      let result ← read
      pure (result.mapError BalUpdateError.state)) := rfl

private theorem updateBuilderFromTx_action {m : Type → Type} [Monad m]
    (builder : BalBuilder) (tx : TxState m) :
    updateBuilderFromTx builder tx = (do
      let accounts ← (tx.rev.accountOrder.toList.foldlM visitAccount (builder, tx)).run
      match accounts with
      | .error error => pure (.error error)
      | .ok (builder, observed) =>
        let storage ← (observed.rev.storageAddressOrder.toList.foldlM
          (visitStorage observed) builder).run
        match storage with
        | .error error => pure (.error error)
        | .ok builder => pure (.ok (builder, observed))) := rfl

private theorem runMemoBind {ε α β : Type} (action : ExceptT ε Id α)
    (continuation : α → ExceptT ε Id β) :
    (action >>= continuation).run = ExceptT.bindCont continuation action.run := rfl

private def MemoMatchesAt (builder : BalBuilder) (tx : TxState Id) (address : Address) : Prop :=
  ∀ value : Option Account, builder.indexStartAccounts[(builder.index, address)]? = some value →
    preTxAccount tx address = .ok value

private theorem memoizedAccountLookup (builder : BalBuilder) (tx : TxState Id) (address : Address)
    (value : Option Account) (after : BalBuilder)
    (success : (memoizedAccount builder tx address).run = .ok (value, after)) :
    after.index = builder.index ∧
      after.indexStartAccounts[(builder.index, address)]? = some value ∧
      (∀ key : U32 × Address, key ≠ (builder.index, address) →
        after.indexStartAccounts[key]? = builder.indexStartAccounts[key]?) ∧
      (MemoMatchesAt builder tx address → preTxAccount tx address = .ok value) := by
  unfold memoizedAccount at success
  dsimp only at success
  cases previous : builder.indexStartAccounts[(builder.index, address)]? with
  | some prior =>
    rw [previous] at success
    cases success
    exact ⟨rfl, previous, fun _ _ ↦ rfl, fun valid ↦ valid value previous⟩
  | none =>
    rw [previous, runMemoBind] at success
    change ExceptT.bindCont (fun account ↦ pure (account, { builder with
      indexStartAccounts := builder.indexStartAccounts.insert (builder.index, address) account }))
      ((preTxAccount tx address).mapError BalUpdateError.state) = _ at success
    cases read : preTxAccount tx address with
    | error error =>
      rw [read] at success
      cases success
    | ok account =>
      rw [read] at success
      cases success
      refine ⟨rfl, ?_, ?_, fun _ ↦ rfl⟩
      · simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, ite_true]
      · intro key other
        simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq,
          ite_eq_right (Ne.symm other)]

private theorem nonceKeepsAccountMemo (builder after : BalBuilder) (address : Address)
    (pre post : Account)
    (success : (updateNonce (m := Id) builder address pre post).run = .ok after) :
    after.index = builder.index ∧ after.indexStartAccounts = builder.indexStartAccounts := by
  by_cases same : pre.nonce = post.nonce
  · simp only [updateNonce, same, ite_true] at success
    cases success
    exact ⟨rfl, rfl⟩
  · simp only [updateNonce, same, ite_false] at success
    cases converted : U64.ofNat? post.nonce with
    | none =>
      rw [converted] at success
      cases success
    | some nonce =>
      rw [converted] at success
      cases success
      exact ⟨rfl, rfl⟩

private theorem accountWriteKeepsMemo (builder after : BalBuilder) (tx observed : TxState Id)
    (address : Address) (postValue : Option Account)
    (success : (accountWrite builder tx address postValue).run = .ok (after, observed)) :
    ∃ (value : Option Account) (memo : BalBuilder),
      (memoizedAccount builder tx address).run = .ok (value, memo) ∧
      after.index = memo.index ∧ after.indexStartAccounts = memo.indexStartAccounts ∧
        observed.block = tx.block ∧ observed.rev = tx.rev := by
  simp only [accountWrite, runMemoBind] at success
  cases original : (memoizedAccount builder tx address).run with
  | error error =>
    rw [original] at success
    cases success
  | ok pair =>
    obtain ⟨prior, memo⟩ := pair
    rw [original] at success
    let pre := prior.getD (emptyAccount tx.block.consts)
    let post := postValue.getD (emptyAccount tx.block.consts)
    let balance := if pre.balance = post.balance then memo.removeBalanceChange address memo.index
      else memo.addBalanceChange address memo.index post.balance
    have balanceFrame : balance.index = memo.index ∧
        balance.indexStartAccounts = memo.indexStartAccounts := by
      unfold balance
      split <;> exact ⟨rfl, rfl⟩
    change ExceptT.bindCont (fun edited : BalBuilder ↦
      (if pre.codeHash = post.codeHash then
        pure (edited.removeCodeChange address edited.index, tx)
      else do
        let (code, next) ← stateResult ((getCode post.codeHash).run tx).run
        pure (edited.addCodeChange address edited.index code, next) :
          ExceptT BalUpdateError Id (BalBuilder × TxState Id)))
      (updateNonce (m := Id) balance address pre post).run = _ at success
    cases nonce : (updateNonce (m := Id) balance address pre post).run with
    | error error =>
      rw [nonce] at success
      cases success
    | ok edited =>
      rw [nonce] at success
      have ⟨index, accounts⟩ := nonceKeepsAccountMemo _ _ _ _ _ nonce
      have editedIndex := index.trans balanceFrame.1
      have editedAccounts := accounts.trans balanceFrame.2
      change ((if pre.codeHash = post.codeHash then
        pure (edited.removeCodeChange address edited.index, tx)
      else do
        let (code, next) ← stateResult ((getCode post.codeHash).run tx).run
        pure (edited.addCodeChange address edited.index code, next) :
          ExceptT BalUpdateError Id (BalBuilder × TxState Id)).run) = _ at success
      by_cases same : pre.codeHash = post.codeHash
      · rw [ite_eq_left same] at success
        cases success
        exact ⟨prior, memo, rfl, editedIndex, editedAccounts, rfl, rfl⟩
      · rw [ite_eq_right same, runMemoBind] at success
        change ExceptT.bindCont (fun pair : ByteArray × TxState Id ↦
          (pure (edited.addCodeChange address edited.index pair.1, pair.2) :
            ExceptT BalUpdateError Id (BalBuilder × TxState Id)))
          (((getCode post.codeHash).run tx).run.mapError BalUpdateError.state) = _ at success
        cases read : ((getCode post.codeHash).run tx).run with
        | error error =>
          rw [read] at success
          cases success
        | ok pair =>
          obtain ⟨code, reached⟩ := pair
          rw [read] at success
          have frames := getCode_frames tx post.codeHash code reached read
          cases success
          exact ⟨prior, memo, rfl, editedIndex, editedAccounts, frames.1, frames.2.1⟩

private theorem memoizedStorageFrame (builder after : BalBuilder) (tx : TxState Id)
    (address : Address) (slot : Bytes32) (value : U256)
    (success : (memoizedStorage builder tx address slot).run = .ok (value, after)) :
    after.index = builder.index ∧ after.indexStartAccounts = builder.indexStartAccounts := by
  unfold memoizedStorage at success
  dsimp only at success
  cases previous : builder.indexStartStorage[(builder.index, address, slot)]? with
  | some prior =>
    rw [previous] at success
    cases success
    exact ⟨rfl, rfl⟩
  | none =>
    rw [previous, runMemoBind] at success
    change ExceptT.bindCont (fun answer ↦ pure (answer, { builder with
      indexStartStorage :=
        builder.indexStartStorage.insert (builder.index, address, slot) answer }))
      ((preTxStorage tx address slot).mapError BalUpdateError.state) = _ at success
    cases read : preTxStorage tx address slot with
    | error error =>
      rw [read] at success
      cases success
    | ok prior =>
      rw [read] at success
      cases success
      exact ⟨rfl, rfl⟩

private theorem visitSlotFrame (tx : TxState Id) (address : Address)
    (values : Std.ExtTreeMap Bytes32 U256) (builder after : BalBuilder) (slot : Bytes32)
    (success : (visitSlot tx address values builder slot).run = .ok after) :
    after.index = builder.index ∧ after.indexStartAccounts = builder.indexStartAccounts := by
  unfold visitSlot at success
  cases write : values[slot]? with
  | none =>
    rw [write] at success
    cases success
    exact ⟨rfl, rfl⟩
  | some post =>
    rw [write, runMemoBind] at success
    cases fetched : (memoizedStorage builder tx address slot).run with
    | error error =>
      rw [fetched] at success
      cases success
    | ok pair =>
      obtain ⟨prior, memo⟩ := pair
      rw [fetched] at success
      have frame := memoizedStorageFrame _ _ _ _ _ _ fetched
      change ((if prior = post then
          pure (memo.removeStorageWrite address (U256.ofNat slot.toNat) memo.index)
        else pure (memo.addStorageWrite address (U256.ofNat slot.toNat) memo.index post) :
          ExceptT BalUpdateError Id BalBuilder).run) = .ok after at success
      split at success <;> (cases success; exact frame)

private theorem storageFoldFrame {α : Type}
    (step : BalBuilder → α → ExceptT BalUpdateError Id BalBuilder)
    (one : ∀ before after item, (step before item).run = .ok after →
      after.index = before.index ∧ after.indexStartAccounts = before.indexStartAccounts)
    (items : List α) (before after : BalBuilder)
    (success : (items.foldlM step before).run = .ok after) :
    after.index = before.index ∧ after.indexStartAccounts = before.indexStartAccounts := by
  induction items generalizing before with
  | nil =>
    change Except.ok before = .ok after at success
    cases success
    exact ⟨rfl, rfl⟩
  | cons item rest ih =>
    rw [List.foldlM_cons, runMemoBind] at success
    cases selected : (step before item).run with
    | error error =>
      rw [selected] at success
      cases success
    | ok next =>
      rw [selected] at success
      obtain ⟨index, entries⟩ := one _ _ _ selected
      obtain ⟨lastIndex, lastEntries⟩ := ih next success
      exact ⟨lastIndex.trans index, lastEntries.trans entries⟩

private theorem visitStorageFrame (tx : TxState Id) (before after : BalBuilder) (address : Address)
    (success : (visitStorage tx before address).run = .ok after) :
    after.index = before.index ∧ after.indexStartAccounts = before.indexStartAccounts := by
  unfold visitStorage at success
  cases write : tx.rev.storageWrites[address]? with
  | none =>
    rw [write] at success
    cases success
    exact ⟨rfl, rfl⟩
  | some values =>
    rw [write] at success
    exact storageFoldFrame _ (fun b n slot h ↦ visitSlotFrame _ _ _ b n slot h) _ _ _ success

private theorem fixedBlockPreTxAccount (before after : TxState Id) (address : Address)
    (same : after.block = before.block) :
    preTxAccount after address = preTxAccount before address := by
  cases before
  cases after
  cases same
  rfl

private theorem accountWriteKeepsSelectedMemo (builder after : BalBuilder)
    (tx observed : TxState Id) (edited queried : Address) (postValue : Option Account)
    (valid : MemoMatchesAt builder tx queried)
    (success : (accountWrite builder tx edited postValue).run = .ok (after, observed)) :
    after.index = builder.index ∧ observed.rev = tx.rev ∧ MemoMatchesAt after observed queried ∧
      ((queried = edited ∨ (builder.indexStartAccounts[(builder.index, queried)]?).isSome = true) →
        (after.indexStartAccounts[(after.index, queried)]?).isSome = true) := by
  obtain ⟨prior, memo, filled, afterIndex, afterEntries, sameBlock, sameRev⟩ :=
    accountWriteKeepsMemo _ _ _ _ _ _ success
  obtain ⟨memoIndex, selected, others, selectedAnswer⟩ := memoizedAccountLookup _ _ _ _ _ filled
  refine ⟨afterIndex.trans memoIndex, sameRev, ?_, ?_⟩
  · intro value found
    rw [fixedBlockPreTxAccount _ _ _ sameBlock]
    rw [afterIndex, afterEntries, memoIndex] at found
    by_cases same : queried = edited
    · subst queried
      rw [selected] at found
      cases found
      exact selectedAnswer valid
    · have offKey : (builder.index, queried) ≠ (builder.index, edited) :=
        fun equal ↦ same (congrArg Prod.snd equal)
      rw [others _ offKey] at found
      exact valid value found
  · rw [afterIndex, afterEntries, memoIndex]
    intro present
    by_cases same : queried = edited
    · subst queried
      rw [selected]
      rfl
    · have offKey : (builder.index, queried) ≠ (builder.index, edited) :=
        fun equal ↦ same (congrArg Prod.snd equal)
      rw [others _ offKey]
      exact present.resolve_left same

private theorem visitKeepsSelectedMemo (running reached : BalBuilder × TxState Id)
    (edited queried : Address) (valid : MemoMatchesAt running.1 running.2 queried)
    (success : (visitAccount running edited).run = .ok reached) :
    reached.1.index = running.1.index ∧ reached.2.rev = running.2.rev ∧
      MemoMatchesAt reached.1 reached.2 queried ∧
      (((running.1.indexStartAccounts[(running.1.index, queried)]?).isSome = true ∨
        (queried = edited ∧ (running.2.rev.accountWrites[queried]?).isSome = true)) →
        (reached.1.indexStartAccounts[(reached.1.index, queried)]?).isSome = true) := by
  unfold visitAccount at success
  cases found : running.2.rev.accountWrites[edited]? with
  | none =>
    rw [found] at success
    cases success
    refine ⟨rfl, rfl, valid, ?_⟩
    rintro (present | ⟨same, present⟩)
    · exact present
    · subst queried
      rw [found] at present
      cases present
  | some post =>
    rw [found] at success
    obtain ⟨sameIndex, sameRev, afterValid, afterPresent⟩ :=
      accountWriteKeepsSelectedMemo _ _ _ _ _ _ _ valid success
    refine ⟨sameIndex, sameRev, afterValid, ?_⟩
    rintro (present | ⟨same, _⟩)
    · exact afterPresent (.inr present)
    · exact afterPresent (.inl same)

private theorem accountFoldKeepsSelectedMemo (running reached : BalBuilder × TxState Id)
    (queried : Address) (addresses : List Address)
    (valid : MemoMatchesAt running.1 running.2 queried)
    (success : (addresses.foldlM visitAccount running).run = .ok reached) :
    reached.1.index = running.1.index ∧ MemoMatchesAt reached.1 reached.2 queried ∧
      (((running.1.indexStartAccounts[(running.1.index, queried)]?).isSome = true ∨
        (queried ∈ addresses ∧ (running.2.rev.accountWrites[queried]?).isSome = true)) →
        (reached.1.indexStartAccounts[(reached.1.index, queried)]?).isSome = true) := by
  induction addresses generalizing running with
  | nil =>
    change Except.ok running = .ok reached at success
    cases success
    refine ⟨rfl, valid, ?_⟩
    rintro (present | ⟨inNil, _⟩)
    · exact present
    · cases inNil
  | cons first later ih =>
    rw [List.foldlM_cons, runMemoBind] at success
    cases step : (visitAccount running first).run with
    | error error =>
      rw [step] at success
      cases success
    | ok result =>
      rw [step] at success
      obtain ⟨nextIndex, sameRev, nextValid, nextPresent⟩ :=
        visitKeepsSelectedMemo _ _ _ _ valid step
      obtain ⟨afterIndex, afterValid, afterPresent⟩ := ih result nextValid success
      refine ⟨afterIndex.trans nextIndex, afterValid, ?_⟩
      rintro (present | ⟨listed, write⟩)
      · exact afterPresent (.inl (nextPresent (.inl present)))
      · rcases List.mem_cons.mp listed with selected | inLater
        · exact afterPresent (.inl (nextPresent (.inr ⟨selected, write⟩)))
        · have nextWrite : (result.2.rev.accountWrites[queried]?).isSome = true := by
            rw [sameRev]
            exact write
          exact afterPresent (.inr ⟨inLater, nextWrite⟩)

private theorem updateBuilderSuppliesSelectedValue (builder after : BalBuilder)
    (tx finalTx : TxState Id) (address : Address) (valid : MemoMatchesAt builder tx address)
    (listed : address ∈ tx.rev.accountOrder.toList)
    (write : tx.rev.accountWrites[address]?.isSome = true)
    (success : updateBuilderFromTx builder tx = .ok (after, finalTx)) :
    after.index = builder.index ∧
    ∃ (value : Option Account), after.indexStartAccounts[(builder.index, address)]? = some value ∧
      preTxAccount finalTx address = .ok value := by
  cases accounts : (tx.rev.accountOrder.toList.foldlM visitAccount (builder, tx)).run with
  | error error =>
    delta updateBuilderFromTx at success
    rw [accounts] at success
    cases success
  | ok pair =>
    obtain ⟨afterAccounts, reached⟩ := pair
    delta updateBuilderFromTx at success
    rw [accounts] at success
    change (match (reached.rev.storageAddressOrder.toList.foldlM
      (visitStorage reached) afterAccounts).run with
      | .error error => Except.error error
      | .ok finalBuilder => Except.ok (finalBuilder, reached)) = _ at success
    cases storage : (reached.rev.storageAddressOrder.toList.foldlM (visitStorage reached)
        afterAccounts).run with
    | error error =>
      rw [storage] at success
      cases success
    | ok finalBuilder =>
      rw [storage] at success
      obtain ⟨index, entries⟩ := storageFoldFrame _ (visitStorageFrame reached) _ _ _ storage
      obtain ⟨keptIndex, correct, present⟩ := accountFoldKeepsSelectedMemo _ _ _ _ valid accounts
      have recorded := present (.inr ⟨listed, write⟩)
      cases success
      have sameIndex := index.trans keptIndex
      refine ⟨sameIndex, ?_⟩
      rw [← sameIndex]
      cases actual : after.indexStartAccounts[(after.index, address)]? with
      | none =>
        rw [← index, ← entries, actual] at recorded
        cases recorded
      | some value =>
        refine ⟨value, rfl, correct value ?_⟩
        rw [← index, ← entries]
        exact actual

end UpdaterChecks

end STFSpec.Block
