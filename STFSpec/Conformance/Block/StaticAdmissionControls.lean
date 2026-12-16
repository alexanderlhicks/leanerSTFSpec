/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Fork.Amsterdam

/-!
# Static transaction admission controls

Library `EthConformance`. Check complete results through the Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4 (Q113).
-/

namespace STFSpec.Conformance

open STFSpec.Base STFSpec.Block STFSpec.Vm.Core

private def emptyTable : PrecompileTable Id where
  lookup _ := none
  addresses := ∅
  lookup_iff _ := by simp only [Option.isSome_none, Bool.false_eq_true, Std.ExtTreeSet.not_mem_empty]
  meter_law _ _ _ _ impossible := by contradiction

private def config (cap : Nat := 200) (blobLimit : Nat := 2) : BlockConfig Id where
  gas := { STFSpec.Fork.Amsterdam.gasCosts with
    txBase := 19
    txDataTokenStandard := 3
    txDataTokenFloor := 11
    createAccess := 5
    codeInitPerWord := 7
    executionPerAuthBaseCost := 7
    txMaxTotalGasLimit := 200
    txMaxGasLimit := cap }
  stateGas := STFSpec.Fork.Amsterdam.stateGasCosts
  block := STFSpec.Fork.Amsterdam.blockParams
  tx := { STFSpec.Fork.Amsterdam.txParams with blobCountLimit := blobLimit }
  system := STFSpec.Fork.Amsterdam.systemAddrs
  depositEventSignatureHash := Hash32.ofBytes32 (FixedBytes.ofNat 5)
  precompiles := emptyTable
  limits := { STFSpec.Fork.Amsterdam.vmLimits with maxInitCodeSize := 2 }
  requestTags := ⟨97, 0, 193, 5, 97⟩

private def sender : Address := Address.ofNat 0
private def data : Bytes := Bytes.ofList [255]
private def authorization : Authorization :=
  ⟨U256.zero, sender, U64.one, U8.ofNat 2, U256.ofNat 3, U256.ofNat 4⟩
private def zeroAuthorization : Authorization :=
  ⟨U256.zero, sender, U64.zero, U8.ofNat 0, U256.zero, U256.zero⟩
private def validHash : VersionedHash := Hash32.ofBytes32 (FixedBytes.ofNat 0x1000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e)
private def otherValidHash : VersionedHash := Hash32.ofBytes32 (FixedBytes.ofNat 0x11e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100)
private def badHash : VersionedHash := Hash32.ofBytes32 (FixedBytes.ofNat 0x102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f)

private def legacy : LegacyTransaction :=
  ⟨U256.ofNat 7, 17, 80, some sender, U256.zero, data,
    U256.ofNat 27, U256.ofNat 5, U256.ofNat 6⟩
private def access : AccessListTransaction :=
  ⟨U64.one, U256.ofNat 7, 17, 80, some sender, U256.zero, data, #[],
    U256.one, U256.ofNat 5, U256.ofNat 6⟩
private def fee : FeeMarketTransaction :=
  ⟨U64.one, U256.ofNat 7, 3, 3, 80, some sender, U256.zero, data, #[],
    U256.one, U256.ofNat 5, U256.ofNat 6⟩
private def blob : BlobTransaction :=
  ⟨U64.one, U256.ofNat 7, 3, 3, 80, sender, U256.zero, data, #[],
    U256.ofNat 19, #[validHash], U256.one, U256.ofNat 5, U256.ofNat 6⟩
private def setCode : SetCodeTransaction :=
  ⟨U64.one, U64.ofNat 7, 3, 3, 80, sender, U256.zero, data, #[], #[authorization],
    U256.one, U256.ofNat 5, U256.ofNat 6⟩

private def observe (cfg : BlockConfig Id) (tx : Transaction) : String × Nat × Nat :=
  match validateTransaction cfg tx sender with
  | .ok cost => ("ok", cost.execution, cost.calldataFloor)
  | .error .nonceOverflow => ("NonceOverflowError", 0, 0)
  | .error .initCodeTooLarge => ("InitCodeTooLargeError", 0, 0)
  | .error .transactionGasLimitExceeded => ("TransactionGasLimitExceededError", 0, 0)
  | .error .priorityFeeGreaterThanMaxFee => ("PriorityFeeGreaterThanMaxFeeError", 0, 0)
  | .error .noBlobData => ("NoBlobDataError", 0, 0)
  | .error .blobCountExceeded => ("BlobCountExceededError", 0, 0)
  | .error .invalidBlobVersionedHash => ("InvalidBlobVersionedHashError", 0, 0)
  | .error .emptyAuthorizationList => ("EmptyAuthorizationListError", 0, 0)
  | .error (.insufficientTransactionGas reason) => ("InsufficientTransactionGasError", reason.val, 0)
  | .error _ => ("unexpected error", 0, 0)
-- legacy
#guard observe (config) (.legacy legacy) ==
  ("ok", 31, 52)
-- access
#guard observe (config) (.accessList access) ==
  ("ok", 31, 52)
-- fee equality
#guard observe (config) (.feeMarket fee) ==
  ("ok", 31, 52)
-- blob
#guard observe (config) (.blob blob) ==
  ("ok", 31, 52)
-- set code
#guard observe (config) (.setCode setCode) ==
  ("ok", 38, 52)
-- nonce before init and total
#guard observe (config) (.legacy { legacy with nonce := U256.ofNat (2^64-1), to := none, data := Bytes.ofList [49, 50, 51], gas := 201 }) ==
  ("NonceOverflowError", 0, 0)
-- last accepted legacy nonce
#guard observe (config) (.legacy { legacy with nonce := U256.ofNat (2^64-2) }) ==
  ("ok", 31, 52)
-- first over-width legacy nonce
#guard observe (config) (.legacy { legacy with nonce := U256.ofNat (2^64) }) ==
  ("NonceOverflowError", 0, 0)
-- set code nonce before fee and auth
#guard observe (config) (.setCode { setCode with nonce := U64.ofNat (2^64-1), maxFeePerGas := 2, authorizations := #[] }) ==
  ("NonceOverflowError", 0, 0)
-- last accepted set code nonce
#guard observe (config) (.setCode { setCode with nonce := U64.ofNat (2^64-2) }) ==
  ("ok", 38, 52)
-- init before total
#guard observe (config) (.legacy { legacy with to := none, data := Bytes.ofList [49, 50, 51], gas := 201 }) ==
  ("InitCodeTooLargeError", 0, 0)
-- init length equality
#guard observe (config) (.legacy { legacy with to := none, data := Bytes.ofList [0, 0], gas := 150 }) ==
  ("ok", 37, 90)
-- large calldata on noncreation
#guard observe (config) (.legacy { legacy with data := Bytes.ofList [0, 0, 0], gas := 150 }) ==
  ("ok", 28, 118)
-- total before priority
#guard observe (config) (.feeMarket { fee with gas := 201, maxFeePerGas := 2 }) ==
  ("TransactionGasLimitExceededError", 0, 0)
-- total equality
#guard observe (config) (.feeMarket { fee with gas := 200 }) ==
  ("ok", 31, 52)
-- priority before blob count
#guard observe (config) (.blob { blob with maxFeePerGas := 2, blobVersionedHashes := #[] }) ==
  ("PriorityFeeGreaterThanMaxFeeError", 0, 0)
-- empty before zero maximum
#guard observe (config 200 0) (.blob { blob with blobVersionedHashes := #[] }) ==
  ("NoBlobDataError", 0, 0)
-- count before bad version
#guard observe (config) (.blob { blob with blobVersionedHashes := #[badHash, badHash, badHash] }) ==
  ("BlobCountExceededError", 0, 0)
-- count equality and suffix variation
#guard observe (config) (.blob { blob with blobVersionedHashes := #[validHash, otherValidHash] }) ==
  ("ok", 31, 52)
-- bad version after valid hash
#guard observe (config) (.blob { blob with blobVersionedHashes := #[validHash, badHash] }) ==
  ("InvalidBlobVersionedHashError", 0, 0)
-- authorization presence before gas
#guard observe (config) (.setCode { setCode with gas := 0, authorizations := #[] }) ==
  ("EmptyAuthorizationListError", 0, 0)
-- one truthy authorization with zero fields
#guard observe (config) (.setCode { setCode with authorizations := #[zeroAuthorization] }) ==
  ("ok", 38, 52)
-- execution versus gas before remaining checks
#guard observe (config 29) (.legacy { legacy with gas := 30 }) ==
  ("InsufficientTransactionGasError", 0, 0)
-- floor versus gas before cap
#guard observe (config 30) (.legacy { legacy with gas := 51 }) ==
  ("InsufficientTransactionGasError", 1, 0)
-- execution versus cap before floor versus cap
#guard observe (config 30) (.legacy { legacy with gas := 52 }) ==
  ("InsufficientTransactionGasError", 2, 0)
-- floor versus cap after admitted execution
#guard observe (config 51) (.legacy { legacy with gas := 52 }) ==
  ("InsufficientTransactionGasError", 3, 0)
-- both equalities
#guard observe (config 52) (.legacy { legacy with gas := 52 }) ==
  ("ok", 31, 52)

end STFSpec.Conformance
