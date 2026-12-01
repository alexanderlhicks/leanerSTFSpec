/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockAccessList
import STFSpec.Block.BlockError
import Std.Data.ExtTreeSet.Lemmas

/-!
# Block access list gas limit

Library `EthBlock`. Count raw entries with a fresh storage-key union per entry.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.8, 2.11, 5 and 7 (Q101).
-/

namespace STFSpec.Block

open STFSpec.Base

private abbrev StorageKeys := Std.ExtTreeSet U256 compare

private def insertKeys (initial : StorageKeys) (keys : List U256) : StorageKeys :=
  keys.foldl (fun seen key ↦ seen.insert key) initial

private theorem mem_insertKeys (key : U256) (keys : List U256) (initial : StorageKeys) :
    key ∈ insertKeys initial keys ↔ key ∈ initial ∨ key ∈ keys := by
  induction keys generalizing initial with
  | nil => simp [insertKeys]
  | cons first rest ih =>
    unfold insertKeys
    rw [List.foldl_cons]
    change (key ∈ insertKeys (initial.insert first) rest) ↔ _
    rw [ih]
    simp only [Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq, List.mem_cons]
    simp [or_assoc, or_comm, or_left_comm, eq_comm]

private def accountKeys (account : AccountChanges) : StorageKeys :=
  let written : StorageKeys :=
    account.storageChanges.foldl (fun seen change ↦ seen.insert change.slot) ∅
  insertKeys written account.storageReads

private theorem mem_accountKeys (account : AccountChanges) (key : U256) :
    key ∈ accountKeys account ↔
      key ∈ account.storageChanges.map SlotChanges.slot ∨ key ∈ account.storageReads := by
  unfold accountKeys
  rw [mem_insertKeys]
  have written : account.storageChanges.foldl
      (fun (seen : StorageKeys) change ↦ seen.insert change.slot) ∅ =
      insertKeys ∅ (account.storageChanges.map SlotChanges.slot) := by
    simp only [insertKeys, List.foldl_map]
  rw [written, mem_insertKeys]
  simp

private def itemCount (bal : BlockAccessList) : Nat :=
  bal.foldl (fun total account ↦ total + (1 + (accountKeys account).size)) 0

private theorem countFrom (accounts : List AccountChanges) (initial : Nat) :
    accounts.foldl (fun total account ↦ total + (1 + (accountKeys account).size)) initial =
      initial + (accounts.map (fun account ↦ 1 + (accountKeys account).size)).sum := by
  induction accounts generalizing initial with
  | nil => simp
  | cons account rest ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem itemCount_eq (bal : BlockAccessList) :
    itemCount bal = (bal.toList.map (fun account ↦ 1 + (accountKeys account).toList.length)).sum := by
  rw [itemCount, ← Array.foldl_toList, countFrom]
  simp

/-- Check the raw BAL item count against the allowance at the supplied positive price.
EELS `src/ethereum/forks/amsterdam/block_access_lists.py:859–892`. -/
def validateBlockAccessListGasLimit (bal : BlockAccessList) (blockGasLimit : Nat)
    (itemPrice : Nat) (positive : 0 < itemPrice) : Except BlockError Unit :=
  let _ := positive
  let items := itemCount bal
  let allowance := blockGasLimit / itemPrice
  if allowance < items then .error (.balGasLimitExceeded items allowance) else .ok ()

private theorem completeResult (bal : BlockAccessList) (blockGasLimit itemPrice : Nat)
    (positive : 0 < itemPrice) :
    validateBlockAccessListGasLimit bal blockGasLimit itemPrice positive =
      if itemCount bal ≤ blockGasLimit / itemPrice then .ok ()
      else .error (.balGasLimitExceeded (itemCount bal) (blockGasLimit / itemPrice)) := by
  by_cases fits : itemCount bal ≤ blockGasLimit / itemPrice
  · simp [validateBlockAccessListGasLimit, fits, Nat.not_lt.mpr fits]
  · simp [validateBlockAccessListGasLimit, fits, Nat.lt_of_not_ge fits]

end STFSpec.Block
