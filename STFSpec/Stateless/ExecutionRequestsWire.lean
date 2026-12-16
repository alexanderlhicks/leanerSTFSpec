/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Fork.Amsterdam.RequestTags
import STFSpec.Stateless.ExecutionRequests

/-!
# Execution request group wire encoding

Library `EthStateless`. Encode the fixed request items in their engine-API groups.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` L-requests.
-/

namespace STFSpec.Stateless

open STFSpec.Base
open STFSpec.Fork.Amsterdam (requestTags)

private def u64le (value : U64) : ByteArray :=
  value.toLeBytes8.toBytes.toByteArray

private def depositBytes (item : DepositRequest) : ByteArray :=
  item.pubkey.toBytes.toByteArray ++ item.withdrawalCredentials.toBytes.toByteArray ++
    u64le item.amount ++ item.signature.toBytes.toByteArray ++ u64le item.index

private def withdrawalBytes (item : WithdrawalRequest) : ByteArray :=
  item.sourceAddress.toBytes.toByteArray ++ item.validatorPubkey.toBytes.toByteArray ++
    u64le item.amount

private def consolidationBytes (item : ConsolidationRequest) : ByteArray :=
  item.sourceAddress.toBytes.toByteArray ++ item.sourcePubkey.toBytes.toByteArray ++
    item.targetPubkey.toBytes.toByteArray

private def builderDepositBytes (item : BuilderDepositRequest) : ByteArray :=
  item.pubkey.toBytes.toByteArray ++ item.withdrawalCredentials.toBytes.toByteArray ++
    u64le item.amount ++ item.signature.toBytes.toByteArray

private def builderExitBytes (item : BuilderExitRequest) : ByteArray :=
  item.sourceAddress.toBytes.toByteArray ++ item.pubkey.toBytes.toByteArray

private def group {α : Type} (tag : UInt8) (encode : α → ByteArray) (items : Array α) :
    Option ByteArray :=
  if items.isEmpty then none else
    some (items.foldl (fun buffer item => buffer ++ encode item) (ByteArray.mk #[tag]))

private def groupModel {α : Type} (tag : UInt8) (encode : α → ByteArray) (items : Array α) :
    Option (List UInt8) :=
  if items.isEmpty then none else
    some (tag :: (items.toList.map fun item => (encode item).data.toList).flatten)

private theorem foldGroupList_model {α : Type} (encode : α → ByteArray) (items : List α)
    (initial : ByteArray) :
    (items.foldl (fun buffer item => buffer ++ encode item) initial).data.toList =
      initial.data.toList ++ (items.map fun item => (encode item).data.toList).flatten := by
  induction items generalizing initial with
  | nil => simp
  | cons item rest ih =>
    simp only [List.foldl_cons, ih, ByteArray.toList_data_append, List.map_cons,
      List.flatten_cons, List.append_assoc]

private theorem group_model {α : Type} (tag : UInt8) (encode : α → ByteArray) (items : Array α) :
    (group tag encode items).map (fun packed => packed.data.toList) = groupModel tag encode items := by
  unfold group groupModel
  split
  · rfl
  · simp only [Option.map_some, ← Array.foldl_toList, foldGroupList_model]
    rfl

/-- Emit one tagged group per nonempty request array in tag order.
EELS `src/ethereum/forks/amsterdam/execution_engine/requests.py:148–170`. -/
def encodeExecutionRequests (requests : ExecutionRequests) : Array ByteArray :=
  (#[group requestTags.deposit depositBytes requests.deposits,
     group requestTags.withdrawal withdrawalBytes requests.withdrawals,
     group requestTags.consolidation consolidationBytes requests.consolidations,
     group requestTags.builderDeposit builderDepositBytes requests.builderDeposits,
     group requestTags.builderExit builderExitBytes requests.builderExits]).filterMap id

private theorem encodeExecutionRequests_model (requests : ExecutionRequests) :
    (encodeExecutionRequests requests).toList.map (fun packed => packed.data.toList) =
      [groupModel requestTags.deposit depositBytes requests.deposits,
       groupModel requestTags.withdrawal withdrawalBytes requests.withdrawals,
       groupModel requestTags.consolidation consolidationBytes requests.consolidations,
       groupModel requestTags.builderDeposit builderDepositBytes requests.builderDeposits,
       groupModel requestTags.builderExit builderExitBytes requests.builderExits].filterMap
        id := by
  have packModel (groups : List (Option ByteArray)) :
      (groups.filterMap id).map (fun packed => packed.data.toList) =
        (groups.map fun entry => entry.map (fun packed => packed.data.toList)).filterMap id := by
    rw [List.map_filterMap, List.filterMap_map]
    rfl
  simp only [encodeExecutionRequests, Array.toList_filterMap, packModel, List.map_cons,
    List.map_nil, group_model]

/-- With the selected Amsterdam tags, `encodeExecutionRequests` is the literal tag action
with tags 0 to 4. -/
private theorem encodeExecutionRequests_selectedTags (requests : ExecutionRequests) :
    encodeExecutionRequests requests =
      (#[group 0 depositBytes requests.deposits,
        group 1 withdrawalBytes requests.withdrawals,
        group 2 consolidationBytes requests.consolidations,
        group 3 builderDepositBytes requests.builderDeposits,
        group 4 builderExitBytes requests.builderExits]).filterMap id :=
  rfl

end STFSpec.Stateless
