/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Effective gas-price controls

Library `EthConformance`. Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4 (Q106).
-/

namespace STFSpec.Conformance

open STFSpec.Base STFSpec.Block

private def target : Address := Address.ofU256Masked (U256.ofNat 23)

private def legacyTx (price : Nat) : Transaction :=
  .legacy ⟨U256.ofNat 17, price, 29, some target, U256.ofNat 31, Bytes.empty,
    U256.ofNat 27, U256.ofNat 37, U256.ofNat 41⟩

private def accessListTx (price : Nat) : Transaction :=
  .accessList ⟨U64.ofNat 43, U256.ofNat 47, price, 53, none, U256.ofNat 59,
    Bytes.empty, #[⟨target, #[]⟩], U256.ofNat 1, U256.ofNat 61, U256.ofNat 67⟩

private def feeMarketTx (priority cap : Nat) : Transaction :=
  .feeMarket ⟨U64.ofNat 71, U256.ofNat 73, priority, cap, 79, none, U256.ofNat 83,
    Bytes.empty, #[], U256.ofNat 0, U256.ofNat 89, U256.ofNat 97⟩

private def blobTx (priority cap : Nat) : Transaction :=
  .blob ⟨U64.ofNat 101, U256.ofNat 103, priority, cap, 107, target, U256.ofNat 109,
    Bytes.empty, #[], U256.ofNat 113, #[], U256.ofNat 1, U256.ofNat 127, U256.ofNat 131⟩

private def setCodeTx (priority cap : Nat) : Transaction :=
  .setCode ⟨U64.ofNat 137, U64.ofNat 139, priority, cap, 149, target, U256.ofNat 151,
    Bytes.empty, #[], #[], U256.ofNat 0, U256.ofNat 157, U256.ofNat 163⟩

private inductive ObservedPrice where
  | price (fee : Nat)
  | plainFailure
  | cappedFailure (maxFee baseFee : Nat)
  deriving BEq

private def observePrice (tx : Transaction) (baseFee : Nat) : ObservedPrice :=
  match calculateEffectiveGasPrice tx baseFee with
  | .ok fee => .price fee
  | .error .gasPriceBelowBaseFee => .plainFailure
  | .error (.insufficientMaxFeePerGas maxFee baseFee) => .cappedFailure maxFee baseFee

private def wideFee : Nat := 2 ^ 300 + 29
private def maximumGuestFee : Nat := 2 ^ 256 - 1

private def plainCases : List (Nat × Nat × ObservedPrice) :=
  [(0, 0, .price 0),
   (2, 3, .plainFailure),
   (3, 3, .price 3),
   (4, 3, .price 4),
   (wideFee, wideFee + 1, .plainFailure),
   (wideFee, wideFee, .price wideFee),
   (wideFee + 1, wideFee, .price (wideFee + 1))]

private def cappedCases : List (Nat × Nat × Nat × ObservedPrice) :=
  [(0, 0, 0, .price 0),
   (811, 4, 5, .cappedFailure 4 5),
   (811, 5, 5, .price 5),
   (0, 17, 5, .price 5),
   (3, 17, 5, .price 8),
   (12, 17, 5, .price 17),
   (13, 17, 5, .price 17),
   (0, maximumGuestFee - 1, maximumGuestFee,
    .cappedFailure (maximumGuestFee - 1) maximumGuestFee),
   (wideFee + 2, wideFee, wideFee + 1, .cappedFailure wideFee (wideFee + 1)),
   (7, wideFee + 11, wideFee, .price (wideFee + 7)),
   (wideFee, wideFee + 11, wideFee, .price (wideFee + 11))]

private def plainControls (tx : Nat → Transaction) : Bool :=
  plainCases.all fun (price, baseFee, expected) => observePrice (tx price) baseFee == expected

private def cappedControls (tx : Nat → Nat → Transaction) : Bool :=
  cappedCases.all fun (priority, cap, baseFee, expected) =>
    observePrice (tx priority cap) baseFee == expected

#guard plainControls legacyTx
#guard plainControls accessListTx
#guard cappedControls feeMarketTx
#guard cappedControls blobTx
#guard cappedControls setCodeTx

private def indexedPriceError (index : Nat) : EffectiveGasPriceError → BlockError
  | .gasPriceBelowBaseFee => .gasPriceBelowBaseFee index
  | .insufficientMaxFeePerGas maxFee baseFee =>
    .invalidTransaction index (.insufficientMaxFeePerGas maxFee baseFee)

private theorem indexedPlain (index : Nat) :
    indexedPriceError index .gasPriceBelowBaseFee = .gasPriceBelowBaseFee index := rfl

private theorem indexedCapped (index maxFee baseFee : Nat) :
    indexedPriceError index (.insufficientMaxFeePerGas maxFee baseFee) =
      .invalidTransaction index (.insufficientMaxFeePerGas maxFee baseFee) := rfl

end STFSpec.Conformance
