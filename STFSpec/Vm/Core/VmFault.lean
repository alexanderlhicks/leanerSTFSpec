/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.StateError

/-!
# Nominal VM fault carriers

Library `EthVmCore`: named non-frame fault values with complete supplied payloads.
These carriers implement no fault producer, propagation adapter or outcome projection.
Failure-ledger classification and freezing remain separate obligations (B14).
Spec guidance: `STFSpec/informal/modules/EthVmCore.md` §§2.6/3/4/5/7/10.
-/

namespace STFSpec.Vm.Core

/-- The named VM-local unsigned conversion sites (R-EXC-2). -/
inductive OverflowSite where
  /-- The checked BLOBBASEFEE price conversion after payment. -/
  | blobBaseFee
  /-- A top-level refund-counter conversion; the actual checks remain unimplemented. -/
  | refundCounter
  /-- The effective transaction gas-price conversion in GASPRICE. -/
  | gasPrice
  /-- The current block base-fee conversion in BASEFEE. -/
  | baseFee
  /-- The entry program-counter conversion in PC after payment. -/
  | pc
  /-- The paid execution-balance conversion in GAS. -/
  | gasLeft
  /-- The block number conversion in NUMBER after payment. -/
  | blockNumber
  /-- The block gas-limit conversion in GASLIMIT after payment. -/
  | blockGasLimit

/-- Nominal non-frame faults, distinct from exceptional halts and internal failures. -/
inductive VmFault where
  /-- Retain the complete supplied state failure, including any nested witness error. -/
  | state (e : STFSpec.State.StateError)
  /-- Retain the raw supplied ancestor offset, without an admissibility premise. -/
  | ancestorHashUnavailable (offset : Nat)
  /-- Retain the supplied unsigned conversion site. -/
  | u256Overflow (site : OverflowSite)
  /-- A reached authorization entry with the creation flag set (Q121). -/
  | authorizationInCreation
  /-- A zero selected BLOBBASEFEE update fraction after payment (Q134). -/
  | blobBaseFeeDenominatorZero

end STFSpec.Vm.Core
