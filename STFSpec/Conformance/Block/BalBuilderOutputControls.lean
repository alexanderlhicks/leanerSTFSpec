/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.State.BlockInitialization

/-!
# Block access list materialization controls

Library `EthConformance`. Use both public Block materialization operations.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4 (R-BAL).
-/

namespace STFSpec.Conformance.Block

open STFSpec.Base STFSpec.Block

private def emptyBlock : State.BlockState (fun _ => Unit) :=
  State.BlockState.new ⟨fun _ => (), fun _ _ => (), fun _ => (), fun _ => ()⟩ HashConsts.literals

#guard Codec.Rlp.encodeOf BalBuilder.empty.build.toList == ByteArray.mk #[0xc0]
#guard Codec.Rlp.encodeOf (buildBlockAccessList BalBuilder.empty emptyBlock).toList ==
  ByteArray.mk #[0xc0]

private def writeRemoval : Bool :=
  let address := Address.ofNat 1
  let slot := U256.ofNat (2^255)
  let early := U32.one
  let late := U32.ofNat (2^32 - 1)
  let builder := BalBuilder.empty
    |>.addStorageRead address slot
    |>.addStorageWrite address slot late (U256.ofNat 43)
    |>.addStorageWrite address slot early (U256.ofNat 41)
  let oneWrite := builder.removeStorageWrite address slot early
  let noWrites := oneWrite.removeStorageWrite address slot late
  match oneWrite.build.toList, noWrites.build.toList with
  | [before], [after] =>
    before.address == address && before.storageReads.isEmpty &&
      (match before.storageChanges with
       | [change] =>
         change.slot == slot &&
           change.changes.map (fun entry => (entry.blockAccessIndex, entry.newValue)) ==
             [(late, U256.ofNat 43)]
       | _ => false) &&
      after.address == address && after.storageChanges.isEmpty &&
      after.storageReads == [slot] && after.balanceChanges.isEmpty &&
      after.nonceChanges.isEmpty && after.codeChanges.isEmpty
  | _, _ => false

#guard writeRemoval

private def mergeReads : Bool :=
  let first := Address.ofNat 1
  let second := Address.ofNat 2
  let third := Address.ofNat 3
  let shared := U256.ofNat (2^256 - 1)
  let key : Bytes32 := FixedBytes.ofNat (2^256 - 1)
  let builder := BalBuilder.empty.addStorageWrite second shared U32.zero U256.zero
  let block := {
    emptyBlock with
    accountReads := (emptyBlock.accountReads.insert third).insert second
    storageReads := (emptyBlock.storageReads.insert (second, key)).insert (first, key)
  }
  match (buildBlockAccessList builder block).toList with
  | [firstEntry, secondEntry, thirdEntry] =>
    firstEntry.address == first && firstEntry.storageReads == [shared] &&
      secondEntry.address == second && secondEntry.storageReads.isEmpty &&
      secondEntry.storageChanges.map SlotChanges.slot == [shared] &&
      thirdEntry.address == third && thirdEntry.storageReads.isEmpty &&
      thirdEntry.storageChanges.isEmpty
  | _ => false

#guard mergeReads

end STFSpec.Conformance.Block
