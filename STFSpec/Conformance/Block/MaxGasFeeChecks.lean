/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Maximum execution gas fee checks

Library `EthConformance`. Private facade clients check the full products on raw
transactions. Interpreted controls compare complete results from pinned EELS
for all five variants and four supplied limits.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–4 and 7.
-/

namespace STFSpec.Conformance.Block.MaxGasFeeChecks

open STFSpec.Base STFSpec.Block

private theorem legacyFee (tx : LegacyTransaction) (gasLimit : Nat) :
    calculateMaxGasFee (.legacy tx) gasLimit = gasLimit * tx.gasPrice := rfl

private theorem accessListFee (tx : AccessListTransaction) (gasLimit : Nat) :
    calculateMaxGasFee (.accessList tx) gasLimit = gasLimit * tx.gasPrice := rfl

private theorem feeMarketFee (tx : FeeMarketTransaction) (gasLimit : Nat) :
    calculateMaxGasFee (.feeMarket tx) gasLimit = gasLimit * tx.maxFeePerGas := rfl

private theorem blobFee (tx : BlobTransaction) (gasLimit : Nat) :
    calculateMaxGasFee (.blob tx) gasLimit = gasLimit * tx.maxFeePerGas := rfl

private theorem setCodeFee (tx : SetCodeTransaction) (gasLimit : Nat) :
    calculateMaxGasFee (.setCode tx) gasLimit = gasLimit * tx.maxFeePerGas := rfl

private theorem zeroLimitFee (tx : Transaction) : calculateMaxGasFee tx 0 = 0 := by
  simp [calculateMaxGasFee]

private def storedGas : Nat := 2 ^ 258 + 6
private def gasPrice : Nat := 2 ^ 270 + 3
private def priorityFee : Nat := 2 ^ 270 + 4
private def maxFee : Nat := 2 ^ 271 + 5

private def legacy : Transaction :=
  .legacy (LegacyTransaction.mk U256.zero gasPrice storedGas none U256.zero Bytes.empty
    U256.zero U256.zero U256.zero)

private def accessList : Transaction :=
  .accessList (AccessListTransaction.mk U64.zero U256.zero gasPrice storedGas none U256.zero
    Bytes.empty #[] U256.zero U256.zero U256.zero)

private def feeMarket : Transaction :=
  .feeMarket (FeeMarketTransaction.mk U64.zero U256.zero priorityFee maxFee storedGas none
    U256.zero Bytes.empty #[] U256.zero U256.zero U256.zero)

private def blob : Transaction :=
  .blob (BlobTransaction.mk U64.zero U256.zero priorityFee maxFee storedGas (Address.ofNat 0)
    U256.zero Bytes.empty #[] (U256.ofNat (2 ^ 250 + 12)) #[] U256.zero U256.zero U256.zero)

private def setCode : Transaction :=
  .setCode (SetCodeTransaction.mk U64.zero U64.zero priorityFee maxFee storedGas (Address.ofNat 0)
    U256.zero Bytes.empty #[] #[] U256.zero U256.zero U256.zero)

private def limits : List Nat := [0, 1, 2 ^ 258 + 11, 2 ^ 300]

private def expectedGasPriceFees : List Nat :=
  [0,
    1897137590064188545819787018382342682267975428761855001222473056385648716020711427,
    878694100496718043517683302282418331810487718418343092402491322775749527474920844574683410926464545777147953731869391797707810856663946085120725852096510820385,
    3864537523017258344695351890931987344298927329706434998657235251451519142289560430647301695585380836767800681259636660331770259658851739564164256736610980038707099365015552]

private def expectedMaxFeeFees : List Nat :=
  [0,
    3794275180128377091639574036764685364535950857523710002444946112771297432041422853,
    1757388200993436087035366604564836663620975436836686184804982645551499054949841688686198464903664309860011967428987152182335683050765636012411115672540503081015,
    7729075046034516689390703781863974688597854659412869997314470502903038284579120859257567414836275587267155674109895159612072125651767228492188064118840660314077492546633728]

#guard limits.map (calculateMaxGasFee legacy) == expectedGasPriceFees
#guard limits.map (calculateMaxGasFee accessList) == expectedGasPriceFees
#guard limits.map (calculateMaxGasFee feeMarket) == expectedMaxFeeFees
#guard limits.map (calculateMaxGasFee blob) == expectedMaxFeeFees
#guard limits.map (calculateMaxGasFee setCode) == expectedMaxFeeFees

end STFSpec.Conformance.Block.MaxGasFeeChecks
