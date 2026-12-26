/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Commit.Root
import STFSpec.State.MathState
import STFSpec.State.Apply
import STFSpec.StateCommit.Account
import STFSpec.StateCommit.Storage

/-!
# Mathematical state roots

Library `EthStateCommit`. Prepare storage and account leaves in ascending
raw key order, then use the canonical root on the prepared maps.
Spec guidance: `STFSpec/informal/modules/EthStateCommit.md` SC4, §§5 and 7.2.
-/

namespace STFSpec.StateCommit

open STFSpec.Base STFSpec.Commit STFSpec.Hash STFSpec.State

variable {m : Type → Type} [Monad m] [KeccakQuery m]

private abbrev Prepared := Std.ExtTreeMap Nibbles ByteArray

private def prepareSlots : List (Bytes32 × U256) → Prepared → m Prepared
  | [], prepared => pure prepared
  | (slot, value) :: rest, prepared =>
    if value = U256.zero then prepareSlots rest prepared
    else do
      let digest ← KeccakQuery.keccak slot.toBytes.toByteArray
      let path := bytesToNibbleList digest.toBytes.toByteArray
      prepareSlots rest (prepared.insert path (encodeStorage value))

/-- Prepare the selected address's nonzero slots in ascending slot order (Q100).
Repeated digest paths retain the later leaf. The source preparation is
EELS `src/ethereum/merkle_patricia_trie.py:407–475`. -/
def storageTrieMap (σ : MathState) (a : Address) : m (Std.ExtTreeMap Nibbles ByteArray) :=
  match σ.storage[a]? with
  | none => pure ∅
  | some slots => prepareSlots slots.toList ∅

/-- Compute the selected storage root using the caller's empty trie constant. -/
def storageRoot (consts : HashConsts) (σ : MathState) (a : Address) : m Hash32 := do
  let prepared ← storageTrieMap σ a
  mathRoot consts.emptyTrieRoot prepared

/-- The selected address's raw storage map, empty when the address has none,
with its zero values removed. -/
private abbrev nonzeroSlots (σ : MathState) (a : Address) : Std.ExtTreeMap Bytes32 U256 :=
  ((σ.storage[a]?).getD ∅).filter fun _ value ↦ decide (value ≠ U256.zero)

/-- A word as an optional storage entry. Zero is absent and every other value
is present. -/
private abbrev presentValue (value : U256) : Option U256 :=
  if value = U256.zero then none else some value

/-- Keeping an optional word only when it is nonzero gives the optional entry
of that word with zero as its default. -/
private theorem option_filter_nonzero (value : Option U256) :
    value.filter (fun word ↦ decide (word ≠ U256.zero)) = presentValue (value.getD U256.zero) := by
  cases value with
  | none => simp [presentValue]
  | some value => by_cases zero : value = U256.zero <;> simp [presentValue, zero]

/-- A lookup in the nonzero slot map is the optional entry of the selected
storage word. -/
private theorem nonzeroSlots_lookup (σ : MathState) (a : Address) (k : Bytes32) :
    (nonzeroSlots σ a)[k]? = presentValue (σ.storageAt a k) := by
  unfold nonzeroSlots
  rw [Std.ExtTreeMap.getElem?_filter', MathState.storageAt_eq_lookup]
  cases σ.storage[a]? with
  | none => simp [presentValue]
  | some slots => exact option_filter_nonzero slots[k]?

/-- Removing the zero-valued pairs from a slot list leaves its preparation
action unchanged. -/
private theorem prepareSlots_dropZero {m : Type → Type} [Monad m] [KeccakQuery m]
    (slots : List (Bytes32 × U256)) (prepared : Std.ExtTreeMap Nibbles ByteArray) :
    (show m (Std.ExtTreeMap Nibbles ByteArray) from prepareSlots slots prepared) =
      prepareSlots (slots.filter fun pair ↦ decide (pair.2 ≠ U256.zero)) prepared := by
  induction slots generalizing prepared with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨slot, value⟩
    by_cases zero : value = U256.zero <;> simp [prepareSlots.eq_2, zero, ih]

/-- Storage preparation for an address is slot preparation over the ascending
entries of its nonzero slot map, starting from the empty prepared map. -/
private theorem storageTrieMap_nonzeroSlots {m : Type → Type} [Monad m] [KeccakQuery m]
    (σ : MathState) (a : Address) :
    storageTrieMap (m := m) σ a = prepareSlots (nonzeroSlots σ a).toList ∅ := by
  have actual :
      storageTrieMap (m := m) σ a = prepareSlots (((σ.storage[a]?).getD ∅).toList) ∅ := by
    unfold storageTrieMap
    cases σ.storage[a]? <;> rfl
  rw [actual]
  unfold nonzeroSlots
  rw [Std.ExtTreeMap.toList_filter]
  exact prepareSlots_dropZero (((σ.storage[a]?).getD ∅).toList) ∅

private def prepareAccounts (storage : Address → m Hash32) :
    List (Address × Account) → Prepared → m Prepared
  | [], prepared => pure prepared
  | (address, account) :: rest, prepared => do
    let root ← storage address
    let leaf := encodeAccount account root
    let digest ← KeccakQuery.keccak address.toBytes.toByteArray
    let path := bytesToNibbleList digest.toBytes.toByteArray
    prepareAccounts storage rest (prepared.insert path leaf)

/-- Account preparation is unchanged when the storage callback is replaced by
one that agrees with it at every address in the account list. -/
private theorem prepareAccounts_congr_reached {m : Type → Type} [Monad m] [KeccakQuery m]
    (left right : Address → m Hash32) (accounts : List (Address × Account))
    (prepared : Std.ExtTreeMap Nibbles ByteArray)
    (same : ∀ a account, (a, account) ∈ accounts → left a = right a) :
    prepareAccounts left accounts prepared = prepareAccounts right accounts prepared := by
  induction accounts generalizing prepared with
  | nil => rfl
  | cons current rest ih =>
    rcases current with ⟨address, account⟩
    have first := same address account List.mem_cons_self
    have later (next : Std.ExtTreeMap Nibbles ByteArray) :=
      ih next (fun a ac member ↦ same a ac (List.mem_cons_of_mem _ member))
    simp only [prepareAccounts.eq_2, first, later]

/-- Prepare present accounts in ascending address order (Q100). Each account's
storage root precedes the address query, and the later leaf wins at a shared path.
The source callback is EELS `src/ethereum/state_mpt.py:113–118`. -/
def accountTrieMap (consts : HashConsts) (σ : MathState) : m (Std.ExtTreeMap Nibbles ByteArray) :=
  prepareAccounts (storageRoot consts σ) σ.accounts.toList ∅

/-- Compute the root of the prepared account map using the caller's empty trie constant. -/
def mathStateRoot (consts : HashConsts) (σ : MathState) : m Hash32 := do
  let prepared ← accountTrieMap consts σ
  mathRoot consts.emptyTrieRoot prepared

/-- Two states that agree on every optional account, and on every storage word
at the present accounts, have the same SC4 root action in any monad with
`KeccakQuery`. The code table and storage at absent accounts play no part. -/
private theorem mathStateRoot_congr_observers {m : Type → Type} [Monad m] [KeccakQuery m]
    (consts : HashConsts) (left right : MathState)
    (accounts : ∀ a, left.account? a = right.account? a)
    (storage : ∀ a account, left.account? a = some account →
      ∀ slot, left.storageAt a slot = right.storageAt a slot) :
    mathStateRoot (m := m) consts left = mathStateRoot (m := m) consts right := by
  have accountMaps : left.accounts = right.accounts := Std.ExtTreeMap.ext_getElem? accounts
  unfold mathStateRoot accountTrieMap
  rw [← accountMaps]
  rw [prepareAccounts_congr_reached (storageRoot consts left) (storageRoot consts right)
      left.accounts.toList ∅]
  intro address account member
  have found : left.account? address = some account :=
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have slotMaps : nonzeroSlots left address = nonzeroSlots right address := by
    apply Std.ExtTreeMap.ext_getElem?
    intro slot
    rw [nonzeroSlots_lookup, nonzeroSlots_lookup, storage address account found slot]
  unfold storageRoot
  rw [storageTrieMap_nonzeroSlots, storageTrieMap_nonzeroSlots, slotMaps]

end STFSpec.StateCommit

namespace STFSpec.StateCommit
open STFSpec.Base STFSpec.Codec STFSpec.Commit STFSpec.Hash STFSpec.State

private def securedSlot (key : Bytes32) : Nibbles :=
  bytesToNibbleList ((KeccakQuery.keccak (m := Id) key.toBytes.toByteArray).toBytes.toByteArray)

private def lastSlotEncoding (q : Nibbles) : List (Bytes32 × U256) → Option ByteArray
  | [] => none
  | (key, value) :: tail =>
      (lastSlotEncoding q tail).orElse fun _ ↦
        if value = U256.zero ∨ securedSlot key ≠ q then none else some (encodeStorage value)

private theorem prepareSlotsLookup (q : Nibbles) (slots : List (Bytes32 × U256))
    (initial : Prepared) :
    (Id.run (prepareSlots (m := Id) slots initial))[q]? =
      (lastSlotEncoding q slots).orElse (fun _ ↦ initial[q]?) := by
  induction slots generalizing initial with
  | nil => rfl
  | cons pair tail ih =>
      rcases pair with ⟨key, value⟩
      by_cases zero : value = U256.zero
      · simp only [prepareSlots, lastSlotEncoding, zero, true_or, ite_true]
        rw [ih]
        cases lastSlotEncoding q tail <;> rfl
      · simp only [prepareSlots, ite_eq_right zero]
        change (Id.run (prepareSlots (m := Id) tail
          (initial.insert (securedSlot key) (encodeStorage value))))[q]? = _
        rw [ih]
        simp only [lastSlotEncoding, zero, false_or, Std.ExtTreeMap.getElem?_insert,
          Std.compare_eq_iff_eq]
        cases lastSlotEncoding q tail <;> by_cases hit : securedSlot key = q <;> simp [hit]

private theorem lastSlotEncodingAppend (q : Nibbles) (head suffix : List (Bytes32 × U256)) :
    lastSlotEncoding q (head ++ suffix) =
      (lastSlotEncoding q suffix).orElse (fun _ ↦ lastSlotEncoding q head) := by
  induction head with
  | nil =>
      rw [List.nil_append]
      cases lastSlotEncoding q suffix <;> rfl
  | cons pair tail ih =>
      rcases pair with ⟨key, value⟩
      simp only [List.cons_append, lastSlotEncoding, ih]
      cases lastSlotEncoding q suffix <;> rfl

private theorem lastSlotEncodingNone (q : Nibbles) (slots : List (Bytes32 × U256))
    (unselected : ∀ key value, (key, value) ∈ slots → value = U256.zero ∨ securedSlot key ≠ q) :
    lastSlotEncoding q slots = none := by
  induction slots with
  | nil => rfl
  | cons pair tail ih =>
      rcases pair with ⟨key, value⟩
      rw [lastSlotEncoding, ih (fun k v mem ↦ unselected k v (List.mem_cons_of_mem _ mem))]
      change (if value = U256.zero ∨ securedSlot key ≠ q then none else
        some (encodeStorage value)) = none
      exact ite_eq_left (unselected key value (List.mem_cons_self ..))

private theorem preparedStorageLookup_last_contribution (σ : MathState)
    (addr : Address) (q : Nibbles) :
    (Id.run (storageTrieMap (m := Id) σ addr))[q]? =
      lastSlotEncoding q ((σ.storage[addr]?).getD ∅).toList := by
  change (Id.run (match σ.storage[addr]? with
    | none => pure ∅
    | some slots => prepareSlots (m := Id) slots.toList ∅))[q]? =
      lastSlotEncoding q ((σ.storage[addr]?).getD ∅).toList
  cases σ.storage[addr]? with
  | none => rfl
  | some slots =>
      change (Id.run (prepareSlots (m := Id) slots.toList ∅))[q]? =
        lastSlotEncoding q slots.toList
      rw [prepareSlotsLookup]
      cases lastSlotEncoding q slots.toList <;> simp

private theorem preparedStorage_selected_write (key : Bytes32) (value : U256)
    (head tail : List (Bytes32 × U256)) (nonzero : value ≠ U256.zero)
    (noLaterAlias : ∀ k v, (k, v) ∈ tail → v = U256.zero ∨ securedSlot k ≠ securedSlot key)
    (initial : Prepared) :
    (Id.run (prepareSlots (m := Id) (head ++ (key, value) :: tail) initial))[securedSlot key]? =
      some (encodeStorage value) := by
  simp [prepareSlotsLookup, lastSlotEncodingAppend, lastSlotEncoding,
    lastSlotEncodingNone _ _ noLaterAlias, nonzero, Option.orElse]

private abbrev RawSlots := Std.ExtTreeMap Bytes32 U256

private def contributes (q : Nibbles) (pair : Bytes32 × U256) : Bool :=
  decide (pair.2 ≠ U256.zero ∧ securedSlot pair.1 = q)

private theorem lastSlotEncodingFilter (q : Nibbles) (slots : List (Bytes32 × U256)) :
    lastSlotEncoding q (slots.filter (contributes q)) = lastSlotEncoding q slots := by
  induction slots with
  | nil => rfl
  | cons pair tail ih =>
      rcases pair with ⟨key, value⟩
      by_cases zero : value = U256.zero
      · simp [contributes, zero, ih, lastSlotEncoding]
      · by_cases hit : securedSlot key = q
        · simp [contributes, zero, hit, ih, lastSlotEncoding]
        · simp [contributes, hit, ih, lastSlotEncoding]

private theorem rawSlotsOrdered (slots : RawSlots) :
    slots.toList.Pairwise (fun a b ↦ a.1.toNat < b.1.toNat) :=
  (Std.ExtTreeMap.ordered_keys_toList (t := slots)).imp fun h ↦
    Nat.compare_eq_lt.mp ((FixedBytes.compare_toNat _ _) ▸ h)

private theorem retainedSlotsOther (before after : RawSlots) (key : Bytes32) (q : Nibbles)
    (untouched : securedSlot key ≠ q)
    (same : ∀ k : Bytes32, k ≠ key → before[k]? = after[k]?) :
    before.toList.filter (contributes q) = after.toList.filter (contributes q) := by
  have orderedBefore := (rawSlotsOrdered before).filter (contributes q)
  have orderedAfter := (rawSlotsOrdered after).filter (contributes q)
  have distinctBefore : (before.toList.filter (contributes q)).Nodup :=
    orderedBefore.imp (S := fun a b ↦ a ≠ b) fun h eq ↦ (Nat.lt_irrefl _) (eq ▸ h)
  have distinctAfter : (after.toList.filter (contributes q)).Nodup :=
    orderedAfter.imp (S := fun a b ↦ a ≠ b) fun h eq ↦ (Nat.lt_irrefl _) (eq ▸ h)
  apply List.Perm.eq_of_pairwise (le := fun (a b : Bytes32 × U256) ↦ a.1.toNat < b.1.toNat)
    (fun _ _ _ _ ab ba ↦ (Nat.lt_asymm ab ba).elim) orderedBefore orderedAfter
  apply (List.perm_ext_iff_of_nodup distinctBefore distinctAfter).2
  rintro ⟨k, v⟩
  simp only [List.mem_filter, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  by_cases target : k = key
  · subst k
    simp [contributes, untouched]
  · rw [same k target]

private theorem preparedAfterWriteAt (slots : RawSlots) (key : Bytes32) (value : U256)
    (present : slots[key]? = some value) (nonzero : value ≠ U256.zero)
    (noLaterAlias : ∀ k v, slots[k]? = some v → key.toNat < k.toNat →
      v = U256.zero ∨ securedSlot k ≠ securedSlot key) :
    (Id.run (prepareSlots (m := Id) slots.toList ∅))[securedSlot key]? =
      some (encodeStorage value) := by
  have member : (key, value) ∈ slots.toList :=
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr present
  obtain ⟨head, tail, split⟩ := List.append_of_mem member
  have ordered := rawSlotsOrdered slots
  rw [split] at ordered
  have follows := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1
  rw [split]
  apply preparedStorage_selected_write key value head tail nonzero
  intro k v h
  apply noLaterAlias k v _ (follows (k, v) h)
  apply Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp
  rw [split]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

private theorem preparedStorage_insert_at_sole_later_key (σ τ : MathState)
    (addr : Address) (key : Bytes32) (value : U256) (nonzero : value ≠ U256.zero)
    (selected : ((τ.storage[addr]?).getD ∅)[key]? = some value)
    (others : ∀ k : Bytes32, k ≠ key →
      ((σ.storage[addr]?).getD ∅)[k]? = ((τ.storage[addr]?).getD ∅)[k]?)
    (noLaterAlias : ∀ k v, ((σ.storage[addr]?).getD ∅)[k]? = some v →
      key.toNat < k.toNat → v = U256.zero ∨ securedSlot k ≠ securedSlot key) :
    Id.run (storageTrieMap (m := Id) τ addr) =
      (Id.run (storageTrieMap (m := Id) σ addr)).insert (securedSlot key)
        (encodeStorage value) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro q
  simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq,
    preparedStorageLookup_last_contribution]
  by_cases hit : securedSlot key = q
  · subst q
    rw [ite_eq_left rfl]
    have h := preparedAfterWriteAt ((τ.storage[addr]?).getD ∅) key value selected nonzero
      (fun k v lookup later ↦ noLaterAlias k v
        ((others k (fun eq ↦ (Nat.lt_irrefl _) (eq ▸ later))).trans lookup) later)
    rw [prepareSlotsLookup] at h
    cases result : lastSlotEncoding (securedSlot key) ((τ.storage[addr]?).getD ∅).toList
    · simp [result, Option.orElse] at h
    · simpa [result, Option.orElse] using h
  · rw [ite_eq_right hit]
    rw [← lastSlotEncodingFilter q ((σ.storage[addr]?).getD ∅).toList,
      ← lastSlotEncodingFilter q ((τ.storage[addr]?).getD ∅).toList,
      retainedSlotsOther _ _ key q hit others]

private theorem preparedStorage_erase_at_sole_key (σ τ : MathState) (addr : Address)
    (key : Bytes32)
    (selected : ((τ.storage[addr]?).getD ∅)[key]? = none)
    (others : ∀ k : Bytes32, k ≠ key →
      ((σ.storage[addr]?).getD ∅)[k]? = ((τ.storage[addr]?).getD ∅)[k]?)
    (noOtherAlias : ∀ k v, ((σ.storage[addr]?).getD ∅)[k]? = some v → k ≠ key →
      v = U256.zero ∨ securedSlot k ≠ securedSlot key) :
    Id.run (storageTrieMap (m := Id) τ addr) =
      (Id.run (storageTrieMap (m := Id) σ addr)).erase (securedSlot key) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro q
  simp only [Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq,
    preparedStorageLookup_last_contribution]
  by_cases hit : securedSlot key = q
  · subst q
    rw [ite_eq_left rfl]
    apply lastSlotEncodingNone
    intro k v h
    have lookup := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp h
    have other : k ≠ key := fun eq ↦ by
      subst k
      rw [selected] at lookup
      contradiction
    exact noOtherAlias k v ((others k other).trans lookup) other
  · rw [ite_eq_right hit]
    rw [← lastSlotEncodingFilter q ((σ.storage[addr]?).getD ∅).toList,
      ← lastSlotEncodingFilter q ((τ.storage[addr]?).getD ∅).toList,
      retainedSlotsOther _ _ key q hit others]

private theorem slotLookup_eq_bind (σ : MathState) (addr : Address) (key : Bytes32) :
    ((σ.storage[addr]?).getD ∅)[key]? = (σ.storage[addr]?).bind (fun slots ↦ slots[key]?) := by
  cases h : σ.storage[addr]? <;> simp

private theorem rawStorage_apply_other (σ : MathState) (d : BlockDiff)
    (addr : Address) (key : Bytes32) (uncleared : addr ∉ d.storageClears)
    (single : ∀ k : Bytes32, k ≠ key →
      (d.storageChanges[addr]?).bind (fun writes ↦ writes[k]?) = none) :
    ∀ k : Bytes32, k ≠ key →
      ((σ.storage[addr]?).getD ∅)[k]? = (((σ.apply d).storage[addr]?).getD ∅)[k]? := by
  intro k other
  simpa only [slotLookup_eq_bind, ite_eq_right uncleared] using
    (MathState.apply_storage_slot_of_no_write σ d addr k (single k other)).symm

/-- One explicit nonzero write at an uncleared address inserts its encoded value at
the slot's digest path in the prepared storage map. No other slot of the address may
be written, and no later raw slot with a nonzero value may share that path. Source:
`src/ethereum/state_mpt.py:133–161` and
`src/ethereum/merkle_patricia_trie.py:407–475` at `59c1473d`. -/
private theorem preparedStorage_apply_one_write (σ : MathState) (d : BlockDiff)
    (addr : Address) (key : Bytes32) (value : U256) (nonzero : value ≠ U256.zero)
    (uncleared : addr ∉ d.storageClears)
    (write : (d.storageChanges[addr]?).bind (fun writes ↦ writes[key]?) = some value)
    (single : ∀ k : Bytes32, k ≠ key →
      (d.storageChanges[addr]?).bind (fun writes ↦ writes[k]?) = none)
    (noLaterAlias : ∀ k v, ((σ.storage[addr]?).getD ∅)[k]? = some v →
      key.toNat < k.toNat → v = U256.zero ∨ securedSlot k ≠ securedSlot key) :
    Id.run (storageTrieMap (m := Id) (σ.apply d) addr) =
      (Id.run (storageTrieMap (m := Id) σ addr)).insert (securedSlot key)
        (encodeStorage value) := by
  apply preparedStorage_insert_at_sole_later_key σ (σ.apply d) addr key value nonzero _
    (rawStorage_apply_other σ d addr key uncleared single) noLaterAlias
  rw [slotLookup_eq_bind]
  exact MathState.apply_storage_slot_of_write_ne_zero σ d addr key value write nonzero

/-- One explicit zero write at an uncleared address erases the slot's digest path in
the prepared storage map. No other slot of the address may be written, and no other
raw slot with a nonzero value may share that path. Source:
`src/ethereum/state_mpt.py:133–161` and
`src/ethereum/merkle_patricia_trie.py:407–475` at `59c1473d`. -/
private theorem preparedStorage_apply_one_delete (σ : MathState) (d : BlockDiff)
    (addr : Address) (key : Bytes32) (uncleared : addr ∉ d.storageClears)
    (write : (d.storageChanges[addr]?).bind (fun writes ↦ writes[key]?) = some U256.zero)
    (single : ∀ k : Bytes32, k ≠ key →
      (d.storageChanges[addr]?).bind (fun writes ↦ writes[k]?) = none)
    (noOtherAlias : ∀ k v, ((σ.storage[addr]?).getD ∅)[k]? = some v → k ≠ key →
      v = U256.zero ∨ securedSlot k ≠ securedSlot key) :
    Id.run (storageTrieMap (m := Id) (σ.apply d) addr) =
      (Id.run (storageTrieMap (m := Id) σ addr)).erase (securedSlot key) := by
  apply preparedStorage_erase_at_sole_key σ (σ.apply d) addr key _
    (rawStorage_apply_other σ d addr key uncleared single) noOtherAlias
  rw [slotLookup_eq_bind]
  exact MathState.apply_storage_slot_of_write_zero σ d addr key write

private theorem canonicalStorageRoot_congr_prepared (consts : HashConsts) (σ : MathState)
    (addr : Address) (prepared : Prepared)
    (h : Id.run (storageTrieMap (m := Id) σ addr) = prepared) :
    Id.run (storageRoot (m := Id) consts σ addr) =
      Id.run (mathRoot (m := Id) consts.emptyTrieRoot prepared) := by
  change Id.run (mathRoot (m := Id) consts.emptyTrieRoot
    (Id.run (storageTrieMap (m := Id) σ addr))) = _
  rw [h]

/-- Under the premises of `preparedStorage_apply_one_write`, the canonical storage root
after the write is the root of the prepared map with the encoded value inserted. -/
private theorem storageRoot_apply_one_write (consts : HashConsts) (σ : MathState) (d : BlockDiff)
    (addr : Address) (key : Bytes32) (value : U256) (nonzero : value ≠ U256.zero)
    (uncleared : addr ∉ d.storageClears)
    (write : (d.storageChanges[addr]?).bind (fun writes ↦ writes[key]?) = some value)
    (single : ∀ k : Bytes32, k ≠ key →
      (d.storageChanges[addr]?).bind (fun writes ↦ writes[k]?) = none)
    (noLaterAlias : ∀ k v, ((σ.storage[addr]?).getD ∅)[k]? = some v →
      key.toNat < k.toNat → v = U256.zero ∨ securedSlot k ≠ securedSlot key) :
    Id.run (storageRoot (m := Id) consts (σ.apply d) addr) =
      Id.run (mathRoot (m := Id) consts.emptyTrieRoot
        ((Id.run (storageTrieMap (m := Id) σ addr)).insert (securedSlot key)
          (encodeStorage value))) :=
  canonicalStorageRoot_congr_prepared consts (σ.apply d) addr _
    (preparedStorage_apply_one_write σ d addr key value nonzero uncleared write single
      noLaterAlias)

/-- Under the premises of `preparedStorage_apply_one_delete`, the canonical storage root
after the deletion is the root of the prepared map with the slot's digest path erased. -/
private theorem storageRoot_apply_one_delete (consts : HashConsts) (σ : MathState) (d : BlockDiff)
    (addr : Address) (key : Bytes32) (uncleared : addr ∉ d.storageClears)
    (write : (d.storageChanges[addr]?).bind (fun writes ↦ writes[key]?) = some U256.zero)
    (single : ∀ k : Bytes32, k ≠ key →
      (d.storageChanges[addr]?).bind (fun writes ↦ writes[k]?) = none)
    (noOtherAlias : ∀ k v, ((σ.storage[addr]?).getD ∅)[k]? = some v → k ≠ key →
      v = U256.zero ∨ securedSlot k ≠ securedSlot key) :
    Id.run (storageRoot (m := Id) consts (σ.apply d) addr) =
      Id.run (mathRoot (m := Id) consts.emptyTrieRoot
        ((Id.run (storageTrieMap (m := Id) σ addr)).erase (securedSlot key))) :=
  canonicalStorageRoot_congr_prepared consts (σ.apply d) addr _
    (preparedStorage_apply_one_delete σ d addr key uncleared write single noOtherAlias)

private theorem lastSlotEncoding_eq_lastFiltered (q : Nibbles) (slots : List (Bytes32 × U256)) :
    lastSlotEncoding q slots =
      (List.getLast? (slots.filter (contributes q))).map (fun row ↦ encodeStorage row.2) := by
  induction slots with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨key, value⟩ := pair
    rw [lastSlotEncoding, ih]
    by_cases ignored : value = U256.zero ∨ securedSlot key ≠ q
    · have excluded : contributes q (key, value) = false := by
        simp only [contributes, decide_eq_false_iff_not]
        exact fun ⟨nonzero, atKey⟩ ↦ ignored.elim nonzero (fun different ↦ different atKey)
      simp only [ignored, ite_true, List.filter_cons, excluded, Bool.false_eq_true, ite_false]
      cases List.getLast? (tail.filter (contributes q)) <;> rfl
    · have included : contributes q (key, value) = true := by
        simp only [contributes, decide_eq_true_eq]
        exact ⟨fun zero ↦ ignored (Or.inl zero),
          Decidable.of_not_not fun other ↦ ignored (Or.inr other)⟩
      simp only [ite_eq_right ignored, List.filter_cons, included, ite_true, List.getLast?_cons]
      cases List.getLast? (tail.filter (contributes q)) <;> rfl

/-- A present prepared storage path holds the encoded value of the last contributing raw
slot in ascending order (Q100). That slot has a nonzero raw value, and the path is its
digest path. Source:
`src/ethereum/merkle_patricia_trie.py:325–338,407–475` at `59c1473d`. -/
private theorem preparedStorage_lookup_winner (σ : MathState) (addr : Address) (q : Nibbles)
    (wire : ByteArray) (present : (Id.run (storageTrieMap (m := Id) σ addr))[q]? = some wire) :
    ∃ (slot : Bytes32) (value : U256),
      List.getLast? (((σ.storage[addr]?).getD ∅).toList.filter (contributes q)) =
        some (slot, value) ∧
      ((σ.storage[addr]?).getD ∅)[slot]? = some value ∧ value ≠ U256.zero ∧
      securedSlot slot = q ∧ wire = encodeStorage value := by
  rw [preparedStorageLookup_last_contribution, lastSlotEncoding_eq_lastFiltered] at present
  obtain ⟨⟨slot, value⟩, last, wireEq⟩ := Option.map_eq_some_iff.mp present
  have member := List.mem_filter.mp (List.mem_of_getLast? last)
  have contributesHere : value ≠ U256.zero ∧ securedSlot slot = q := by
    simpa only [contributes, decide_eq_true_eq] using member.2
  exact ⟨slot, value, last, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member.1,
    contributesHere.1, contributesHere.2, wireEq.symm⟩

/-- A present prepared storage path has 64 nibbles, and its wire is nonempty. Source:
`src/ethereum/merkle_patricia_trie.py:438–446` at `59c1473d`. -/
private theorem preparedStorage_lookup_widths (σ : MathState) (addr : Address) (q : Nibbles)
    (wire : ByteArray) (present : (Id.run (storageTrieMap (m := Id) σ addr))[q]? = some wire) :
    q.size = 64 ∧ wire ≠ ByteArray.empty := by
  obtain ⟨slot, value, _, _, _, key, exactWire⟩ :=
    preparedStorage_lookup_winner σ addr q wire present
  refine ⟨?_, exactWire.symm ▸ encodeStorage_ne_empty value⟩
  rw [← key, securedSlot, size_bytesToNibbleList, Bytes.size_toByteArray, Hash32.size_toBytes]

private theorem prepareAccounts_lookup (oracle : ByteArray → Hash32) (storage : Address → Hash32)
    (q : Nibbles) (rows : List (Address × Account)) (initial : Prepared) :
    letI : KeccakQuery Id := ⟨oracle⟩
    (Id.run (prepareAccounts (m := Id) storage rows initial))[q]? =
      ((List.getLast? (rows.filter (fun row ↦ decide
        (bytesToNibbleList (oracle row.1.toBytes.toByteArray).toBytes.toByteArray = q)))).map
        (fun row ↦ encodeAccount row.2 (storage row.1))).orElse (fun _ ↦ initial[q]?) := by
  induction rows generalizing initial with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨address, account⟩ := row
    letI : KeccakQuery Id := ⟨oracle⟩
    show (Id.run (prepareAccounts (m := Id) storage rest
      (initial.insert (bytesToNibbleList (oracle address.toBytes.toByteArray).toBytes.toByteArray)
        (encodeAccount account (storage address)))))[q]? = _
    rw [ih]
    by_cases found :
      bytesToNibbleList (oracle address.toBytes.toByteArray).toBytes.toByteArray = q
    · simp only [List.filter_cons, found, decide_true, ite_true, List.getLast?_cons,
        Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]
      cases List.getLast? (rest.filter (fun row ↦ decide
        (bytesToNibbleList (oracle row.1.toBytes.toByteArray).toBytes.toByteArray = q))) <;> rfl
    · simp only [List.filter_cons, found, decide_false, Bool.false_eq_true, ite_false,
        Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]

private theorem accountTrieMap_lookup_last (consts : HashConsts) (σ : MathState) (q : Nibbles) :
    (Id.run (accountTrieMap (m := Id) consts σ))[q]? =
      (List.getLast? (σ.accounts.toList.filter (fun row ↦ decide (bytesToNibbleList
        (keccak256 row.1.toBytes.toByteArray).toBytes.toByteArray = q)))).map
        (fun row ↦ encodeAccount row.2 (Id.run (storageRoot (m := Id) consts σ row.1))) := by
  change (Id.run (prepareAccounts (m := Id) (storageRoot consts σ) σ.accounts.toList ∅))[q]? = _
  rw [prepareAccounts_lookup keccak256 (storageRoot (m := Id) consts σ)]
  cases List.getLast? (σ.accounts.toList.filter (fun row ↦ decide (bytesToNibbleList
    (keccak256 row.1.toBytes.toByteArray).toBytes.toByteArray = q))) <;> rfl

/-- A present prepared account path holds the encoded account of the last matching raw
address in ascending order (Q100), with its concrete storage root. The path is the
address's digest path. Source:
`src/ethereum/state_mpt.py:113–118` and
`src/ethereum/merkle_patricia_trie.py:325–338,407–475` at `59c1473d`. -/
private theorem preparedAccounts_lookup_winner (consts : HashConsts) (σ : MathState) (q : Nibbles)
    (wire : ByteArray) (present : (Id.run (accountTrieMap (m := Id) consts σ))[q]? = some wire) :
    ∃ (address : Address) (account : Account),
      List.getLast? (σ.accounts.toList.filter (fun row ↦ decide (bytesToNibbleList
        (keccak256 row.1.toBytes.toByteArray).toBytes.toByteArray = q))) =
          some (address, account) ∧
      σ.accounts[address]? = some account ∧
      bytesToNibbleList (keccak256 address.toBytes.toByteArray).toBytes.toByteArray = q ∧
      wire = encodeAccount account (Id.run (storageRoot (m := Id) consts σ address)) := by
  rw [accountTrieMap_lookup_last] at present
  obtain ⟨⟨address, account⟩, last, exactWire⟩ := Option.map_eq_some_iff.mp present
  have found := List.mem_filter.mp (List.mem_of_getLast? last)
  exact ⟨address, account, last, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp found.1,
    by simpa only [decide_eq_true_eq] using found.2, exactWire.symm⟩

/-- A present prepared account path has 64 nibbles, and its wire is nonempty. Source:
`src/ethereum/merkle_patricia_trie.py:438–446` at `59c1473d`. -/
private theorem preparedAccounts_lookup_widths (consts : HashConsts) (σ : MathState) (q : Nibbles)
    (wire : ByteArray) (present : (Id.run (accountTrieMap (m := Id) consts σ))[q]? = some wire) :
    q.size = 64 ∧ wire ≠ ByteArray.empty := by
  obtain ⟨address, account, _, _, key, exactWire⟩ :=
    preparedAccounts_lookup_winner consts σ q wire present
  refine ⟨?_, exactWire.symm ▸ encodeAccount_ne_empty account _⟩
  rw [← key, size_bytesToNibbleList, Bytes.size_toByteArray, Hash32.size_toBytes]

private theorem shortByteWire_size_le (bytes : ByteArray) (bound : bytes.size ≤ 32) :
    Rlp.encodedSize (.bytes bytes) ≤ 33 := by
  rw [← Rlp.size_encode, Rlp.encode_bytes, Rlp.size_encodeBytes]
  have short : bytes.size < 56 := by omega
  rw [ite_eq_left short]
  split <;> omega

private theorem storageWire_size_le (value : U256) : (encodeStorage value).size ≤ 33 := by
  have raw : value.toBeBytes.toByteArray.size ≤ 32 := by
    simpa only [Bytes.size_toByteArray] using U256.size_toBeBytes_le value
  rw [encodeStorage, ← Rlp.encode_bytes, Rlp.size_encode]
  exact shortByteWire_size_le _ raw

private theorem accountWire_size_le (account : Account) (root : Hash32)
    (nonceFits : account.nonce < 2 ^ 256) : (encodeAccount account root).size ≤ 134 := by
  have nonceWidth : (Uint.toBeBytes account.nonce).toByteArray.size ≤ 32 := by
    rw [Bytes.size_toByteArray]
    exact (Uint.size_toBeBytes_le_iff account.nonce 32).mpr nonceFits
  have balanceWidth : account.balance.toBeBytes.toByteArray.size ≤ 32 := by
    simpa only [Bytes.size_toByteArray] using U256.size_toBeBytes_le account.balance
  have rootWidth : root.toBytes.toByteArray.size ≤ 32 := by
    simp only [Bytes.size_toByteArray, Hash32.size_toBytes, Nat.le_refl]
  have hashWidth : account.codeHash.toBytes.toByteArray.size ≤ 32 := by
    simp only [Bytes.size_toByteArray, Hash32.size_toBytes, Nat.le_refl]
  let fields := [Rlp.ofNat account.nonce, .bytes account.balance.toBeBytes.toByteArray,
    .bytes root.toBytes.toByteArray, .bytes account.codeHash.toBytes.toByteArray]
  have payload : (Rlp.encodePayloadModel fields).length ≤ 132 := by
    rw [Rlp.length_encodePayloadModel]
    have nonce := shortByteWire_size_le _ nonceWidth
    change Rlp.encodedSize (Rlp.ofNat account.nonce) ≤ 33 at nonce
    have balance := shortByteWire_size_le _ balanceWidth
    have rootSize := shortByteWire_size_le _ rootWidth
    have code := shortByteWire_size_le _ hashWidth
    simp only [fields, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  rw [encodeAccount_eq]
  change (Rlp.encode (.list fields)).size ≤ 134
  rw [Rlp.size_encode_list]
  have digits : (Uint.toBeBytes (Rlp.encodePayloadModel fields).length).size ≤ 1 :=
    (Uint.size_toBeBytes_le_iff _ 1).mpr (by omega)
  split <;> omega

/-- A present prepared storage wire has at most 33 bytes. Source:
`src/ethereum/merkle_patricia_trie.py:252–269` at `59c1473d`. -/
private theorem preparedStorage_lookup_wire_size_le (σ : MathState) (addr : Address) (q : Nibbles)
    (wire : ByteArray) (present : (Id.run (storageTrieMap (m := Id) σ addr))[q]? = some wire) :
    wire.size ≤ 33 := by
  obtain ⟨_, value, _, _, _, _, exactWire⟩ :=
    preparedStorage_lookup_winner σ addr q wire present
  rw [exactWire]
  exact storageWire_size_le value

/-- A present prepared account wire has at most 134 bytes when the account of the last
matching raw address has a nonce below `2 ^ 256`. Source:
`src/ethereum/merkle_patricia_trie.py:193–210` at `59c1473d`. -/
private theorem preparedAccounts_lookup_wire_size_le (consts : HashConsts) (σ : MathState)
    (q : Nibbles) (wire : ByteArray)
    (present : (Id.run (accountTrieMap (m := Id) consts σ))[q]? = some wire)
    (nonceFits : ∀ (address : Address) (account : Account),
      List.getLast? (σ.accounts.toList.filter (fun row ↦ decide (bytesToNibbleList
        (keccak256 row.1.toBytes.toByteArray).toBytes.toByteArray = q))) =
          some (address, account) →
      account.nonce < 2 ^ 256) :
    wire.size ≤ 134 := by
  obtain ⟨address, account, last, _, _, exactWire⟩ :=
    preparedAccounts_lookup_winner consts σ q wire present
  rw [exactWire]
  exact accountWire_size_le _ _ (nonceFits address account last)

/-- Every stored entry of a prepared map has a 64-nibble path and a nonempty wire of at
most `maxWireSize` bytes. -/
private abbrev PreparedMapBounds (entries : Prepared) (maxWireSize : Nat) : Prop :=
  ∀ (path : Nibbles) (wire : ByteArray), entries[path]? = some wire →
    path.size = 64 ∧ wire.size ≤ maxWireSize ∧ wire ≠ ByteArray.empty

/-- At every stored path of the prepared account map, the retained account has a nonce
below `2 ^ 256`. The retained account is the account of the last matching raw address in
ascending order (Q100). -/
private abbrev RetainedAccountNoncesFit (consts : HashConsts) (σ : MathState) : Prop :=
  ∀ (path : Nibbles) (wire : ByteArray),
    (Id.run (accountTrieMap (m := Id) consts σ))[path]? = some wire →
    ∀ (address : Address) (account : Account),
      List.getLast? (σ.accounts.toList.filter (fun row ↦ decide (bytesToNibbleList
        (keccak256 row.1.toBytes.toByteArray).toBytes.toByteArray = path))) =
          some (address, account) →
      account.nonce < 2 ^ 256

/-- Every stored entry of a prepared storage map has a 64-nibble path and a nonempty wire
of at most 33 bytes. Source: `src/ethereum/merkle_patricia_trie.py:252–269,438–446` at
`59c1473d`. -/
private theorem preparedStorage_bounds (σ : MathState) (addr : Address) :
    PreparedMapBounds (Id.run (storageTrieMap (m := Id) σ addr)) 33 := by
  intro path wire present
  obtain ⟨width, nonempty⟩ := preparedStorage_lookup_widths σ addr path wire present
  exact ⟨width, preparedStorage_lookup_wire_size_le σ addr path wire present, nonempty⟩

/-- Every stored entry of the prepared account map has a 64-nibble path and a nonempty wire
of at most 134 bytes when every retained account nonce is below `2 ^ 256`. Source:
`src/ethereum/merkle_patricia_trie.py:193–210,438–446` at `59c1473d`. -/
private theorem preparedAccounts_bounds (consts : HashConsts) (σ : MathState)
    (nonceFits : RetainedAccountNoncesFit consts σ) :
    PreparedMapBounds (Id.run (accountTrieMap (m := Id) consts σ)) 134 := by
  intro path wire present
  obtain ⟨width, nonempty⟩ := preparedAccounts_lookup_widths consts σ path wire present
  exact ⟨width,
    preparedAccounts_lookup_wire_size_le consts σ path wire present (nonceFits path wire present),
    nonempty⟩

/-- A nonce bound on every present raw account implies the bound on every retained account,
because each retained account is present in the raw account map. -/
private theorem retainedAccountNoncesFit_of_present (consts : HashConsts) (σ : MathState)
    (nonceFits : ∀ (address : Address) (account : Account), σ.accounts[address]? = some account →
      account.nonce < 2 ^ 256) : RetainedAccountNoncesFit consts σ := by
  intro path wire present address account last
  obtain ⟨_, _, winner, stored, _, _⟩ :=
    preparedAccounts_lookup_winner consts σ path wire present
  rw [winner] at last
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj last)
  exact nonceFits _ _ stored

/-- If one present slot holds a nonzero value and every other present slot holds zero,
the prepared storage map is the singleton from that slot's digest path to its storage
wire. Source: `src/ethereum/merkle_patricia_trie.py:325–338,407–475` at `59c1473d`. -/
private theorem preparedStorage_one_nonzero (σ : MathState) (addr : Address) (key : Bytes32)
    (value : U256) (present : ((σ.storage[addr]?).getD ∅)[key]? = some value)
    (nonzero : value ≠ U256.zero)
    (otherZero : ∀ (other : Bytes32) (otherValue : U256), other ≠ key →
      ((σ.storage[addr]?).getD ∅)[other]? = some otherValue → otherValue = U256.zero) :
    Id.run (storageTrieMap (m := Id) σ addr) =
      (∅ : Prepared).insert (securedSlot key) (encodeStorage value) := by
  have selected : (Id.run (storageTrieMap (m := Id) σ addr))[securedSlot key]? =
      some (encodeStorage value) := by
    cases stored : σ.storage[addr]? with
    | none =>
      simp only [stored, Option.getD_none, Std.ExtTreeMap.getElem?_empty] at present
      contradiction
    | some slots =>
      rw [storageTrieMap, stored]
      simp only [stored, Option.getD_some] at present otherZero
      apply preparedAfterWriteAt slots key value present nonzero
      intro other otherValue found later
      exact Or.inl (otherZero other otherValue (by
        intro same
        subst other
        exact Nat.lt_irrefl _ later) found)
  apply Std.ExtTreeMap.ext_getElem?
  intro query
  simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  by_cases matching : securedSlot key = query
  · subst query
    simpa only [ite_true] using selected
  · rw [ite_eq_right matching, Std.ExtTreeMap.getElem?_empty]
    cases found : (Id.run (storageTrieMap (m := Id) σ addr))[query]? with
    | none => rfl
    | some wire =>
      obtain ⟨other, otherValue, _, stored, otherNonzero, path, _⟩ :=
        preparedStorage_lookup_winner σ addr query wire found
      have different : other ≠ key := fun same ↦ matching (same ▸ path)
      exact False.elim (otherNonzero (otherZero other otherValue different stored))

/-- Under the premises of `preparedStorage_one_nonzero`, the storage root is the hash of
the single leaf node with the compact digest path and the storage wire. Source:
`src/ethereum/merkle_patricia_trie.py:213–249,478–504,531–539` at `59c1473d`. -/
private theorem storageRoot_one_nonzero (consts : HashConsts) (σ : MathState) (addr : Address)
    (key : Bytes32) (value : U256) (present : ((σ.storage[addr]?).getD ∅)[key]? = some value)
    (nonzero : value ≠ U256.zero)
    (otherZero : ∀ (other : Bytes32) (otherValue : U256), other ≠ key →
      ((σ.storage[addr]?).getD ∅)[other]? = some otherValue → otherValue = U256.zero) :
    Id.run (storageRoot (m := Id) consts σ addr) =
      keccak256 (Rlp.encode (.list
        [.bytes (nibbleListToCompact (securedSlot key) true), .bytes (encodeStorage value)])) := by
  let path := securedSlot key
  let wire := encodeStorage value
  let entries := (∅ : Prepared).insert path wire
  have one : entries.size = 1 := by
    rw [Std.ExtTreeMap.size_insert]
    simp
  have found : entries[path]? = some wire := by
    simp only [entries, Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, ite_true]
  obtain ⟨member, stored⟩ := Std.ExtTreeMap.getElem?_eq_some_iff.mp found
  have constructed : patricialize (m := Id) entries 0 (PatricializeDomain.zero entries) =
      some (.leaf path (.bytes wire)) := by
    rw [patricialize_singleton _ _ _ one path member, Nibbles.drop_zero, stored]
    rfl
  change mathRoot (m := Id) consts.emptyTrieRoot (Id.run (storageTrieMap (m := Id) σ addr)) = _
  rw [preparedStorage_one_nonzero σ addr key value present nonzero otherZero]
  change mathRoot (m := Id) consts.emptyTrieRoot entries = _
  rw [mathRoot_id, one, ite_eq_right (by decide : (1 : Nat) ≠ 0), constructed,
    assembleInternalNode_leaf]

/-- If every present slot holds zero, the prepared storage map is empty. Source:
`src/ethereum/merkle_patricia_trie.py:325–338,407–475` at `59c1473d`. -/
private theorem preparedStorage_all_zero (σ : MathState) (addr : Address)
    (allZero : ∀ (key : Bytes32) (value : U256),
      ((σ.storage[addr]?).getD ∅)[key]? = some value → value = U256.zero) :
    Id.run (storageTrieMap (m := Id) σ addr) = ∅ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro query
  rw [Std.ExtTreeMap.getElem?_empty]
  cases found : (Id.run (storageTrieMap (m := Id) σ addr))[query]? with
  | none => rfl
  | some wire =>
    obtain ⟨key, value, _, stored, nonzero, _, _⟩ :=
      preparedStorage_lookup_winner σ addr query wire found
    exact False.elim (nonzero (allZero key value stored))

/-- If every present slot holds zero, the storage root is the supplied empty trie
constant. Source: `src/ethereum/merkle_patricia_trie.py:478–504` at `59c1473d`. -/
private theorem storageRoot_all_zero (consts : HashConsts) (σ : MathState) (addr : Address)
    (allZero : ∀ (key : Bytes32) (value : U256),
      ((σ.storage[addr]?).getD ∅)[key]? = some value → value = U256.zero) :
    Id.run (storageRoot (m := Id) consts σ addr) = consts.emptyTrieRoot := by
  change mathRoot (m := Id) consts.emptyTrieRoot (Id.run (storageTrieMap (m := Id) σ addr)) = _
  rw [preparedStorage_all_zero σ addr allZero]
  exact mathRoot_empty consts.emptyTrieRoot _ Std.ExtTreeMap.size_empty

end STFSpec.StateCommit
