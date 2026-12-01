/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Transaction envelope controls

Library `EthConformance`. Check the complete operation for all five variants.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4 (R-TX-ENC).
-/

namespace STFSpec.Conformance.Block

open STFSpec.Base STFSpec.Block

private def legacyView (tx : LegacyTransaction) :
    Nat × Nat × Nat × Option Address × Nat × ByteArray × Nat × Nat × Nat :=
  (tx.nonce.toNat, tx.gasPrice, tx.gas, tx.to, tx.value.toNat, tx.data.toByteArray,
   tx.v.toNat, tx.r.toNat, tx.s.toNat)

-- legacy-zero
private def legacyZero : Transaction := .legacy {
  data := Bytes.ofByteArray (ByteArray.mk #[])
  gas := 0
  gasPrice := 0
  nonce := U256.ofNat 0
  r := U256.ofNat 0
  s := U256.ofNat 0
  to := none
  v := U256.ofNat 0
  value := U256.ofNat 0
}

#guard match encodeTransaction legacyZero with
  | .legacy tx =>
    legacyView tx ==
      (0, 0, 0, none, 0, ByteArray.mk #[], 0, 0, 0)
  | .typed _ => false

-- accessList-zero
private def accessListZero : Transaction := .accessList {
  accessList := #[]
  chainId := U64.ofNat 0
  data := Bytes.ofByteArray (ByteArray.mk #[])
  gas := 0
  gasPrice := 0
  nonce := U256.ofNat 0
  r := U256.ofNat 0
  s := U256.ofNat 0
  to := none
  value := U256.ofNat 0
  yParity := U256.ofNat 0
}

#guard match encodeTransaction accessListZero with
  | .legacy _ => false
  | .typed bytes => bytes ==
    ByteArray.mk #[1, 203, 128, 128, 128, 128, 128, 128, 128, 192, 128, 128, 128]

-- feeMarket-zero
private def feeMarketZero : Transaction := .feeMarket {
  accessList := #[]
  chainId := U64.ofNat 0
  data := Bytes.ofByteArray (ByteArray.mk #[])
  gas := 0
  maxFeePerGas := 0
  maxPriorityFeePerGas := 0
  nonce := U256.ofNat 0
  r := U256.ofNat 0
  s := U256.ofNat 0
  to := none
  value := U256.ofNat 0
  yParity := U256.ofNat 0
}

#guard match encodeTransaction feeMarketZero with
  | .legacy _ => false
  | .typed bytes => bytes ==
    ByteArray.mk #[2, 204, 128, 128, 128, 128, 128, 128, 128, 128, 192, 128, 128, 128]

-- blob-zero
private def blobZero : Transaction := .blob {
  accessList := #[]
  blobVersionedHashes := #[]
  chainId := U64.ofNat 0
  data := Bytes.ofByteArray (ByteArray.mk #[])
  gas := 0
  maxFeePerBlobGas := U256.ofNat 0
  maxFeePerGas := 0
  maxPriorityFeePerGas := 0
  nonce := U256.ofNat 0
  r := U256.ofNat 0
  s := U256.ofNat 0
  to := Address.ofNat 0x0000000000000000000000000000000000000000
  value := U256.ofNat 0
  yParity := U256.ofNat 0
}

#guard match encodeTransaction blobZero with
  | .legacy _ => false
  | .typed bytes => bytes ==
    ByteArray.mk #[3, 226, 128, 128, 128, 128, 128, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 128, 128, 192, 128, 192, 128, 128, 128]

-- setCode-zero
private def setCodeZero : Transaction := .setCode {
  accessList := #[]
  authorizations := #[]
  chainId := U64.ofNat 0
  data := Bytes.ofByteArray (ByteArray.mk #[])
  gas := 0
  maxFeePerGas := 0
  maxPriorityFeePerGas := 0
  nonce := U64.ofNat 0
  r := U256.ofNat 0
  s := U256.ofNat 0
  to := Address.ofNat 0x0000000000000000000000000000000000000000
  value := U256.ofNat 0
  yParity := U256.ofNat 0
}

#guard match encodeTransaction setCodeZero with
  | .legacy _ => false
  | .typed bytes => bytes ==
    ByteArray.mk #[4, 225, 128, 128, 128, 128, 128, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 128, 128, 192, 192, 128, 128, 128]

private theorem legacy_exact (tx : LegacyTransaction) :
    encodeTransaction (.legacy tx) = .legacy tx := rfl

end STFSpec.Conformance.Block
