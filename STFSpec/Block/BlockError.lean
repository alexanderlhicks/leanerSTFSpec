/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes
import STFSpec.Base.U64
import STFSpec.Block.DepositData
import STFSpec.Block.HeaderError
import STFSpec.Codec.RlpItem
import STFSpec.State.StateError
import STFSpec.Vm.Core.VmFault
import STFSpec.Vm.Runner.Checked

/-!
# Block errors

Library `EthBlock`. Nominal block, transaction and arithmetic errors and
the D8 and F14 adapters used to transport them.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§2.12/5/7.
-/

namespace STFSpec.Block

open Base Codec State Vm.Core Vm.Runner

/-- Meter dimension identified by a transaction gas-limit rejection. -/
inductive GasDim where
  | execution
  | state

/-- Named arithmetic sites from EthBlock §§2.12 and 5. -/
inductive ArithFault where
  | chainIdOverflow
  | excessBlobGasOverflow
  /-- Reserved. The R29 State adapter carries reached balance overflow. -/
  | balanceOverflow
  | negativeRefund

/-- Transaction admission tags with the complete guided diagnostic payloads. -/
inductive TxError where
  | wrongChainId (expected actual : U64)
  | transactionTypeContractCreation
  | blobGasLimitExceeded
  | insufficientMaxFeePerBlobGas
  | insufficientMaxFeePerGas (maxFee baseFee : Nat)
  | invalidBlobVersionedHash
  | noBlobData
  | blobCountExceeded
  | priorityFeeGreaterThanMaxFee
  | emptyAuthorizationList
  | initCodeTooLarge
  | transactionGasLimitExceeded
  | invalidSender
  | invalidSignature
  | insufficientBalance
  | nonceMismatch (tooLow : Bool)
  | gasUsedExceedsLimit (d : GasDim)
  | insufficientTransactionGas (reason : Fin 4)
  | nonceOverflow

/-- Transaction decoding diagnostics specified by R-TX-DEC. -/
inductive TxDecodeError where
  | empty
  | unsupported (byte : UInt8)
  | reservedFF
  | rlp (e : RlpError)

/-- Typed block errors (D8 and D14), with the payloads of the reached boundary. -/
inductive BlockError where
  | invalidTransaction (index : Nat) (e : TxError)
  | txDecode (index : Nat) (e : TxDecodeError)
  | header (e : HeaderError)
  | rlpSizeExceeded
  | ommersNotEmpty
  | gasPriceBelowBaseFee (index : Nat)
  | missingParentHash
  | systemContractNoCode (a : Address)
  | systemContractFailed (a : Address)
  | deposit (e : DepositError)
  | balGasLimitExceeded (items limit : Nat)
  /-- Raw diagnostic for a reached BAL nonce conversion. -/
  | balNonceOverflow (address : Address) (nonce : Nat)
  | gasUsedMismatch
  | transactionsRootMismatch
  | stateRootMismatch
  | receiptRootMismatch
  | bloomMismatch
  | withdrawalsRootMismatch
  | blobGasUsedMismatch
  | requestsHashMismatch
  | blockAccessListHashMismatch
  | witness (e : WitnessError)
  | state (e : StateError)
  | vmFault (e : VmFault)
  | arith (f : ArithFault)

/-- Route a State witness error to the Block witness channel and retain
every other State error in the Block state constructor (D8, D14). -/
def BlockError.ofStateError : StateError → BlockError
  | .witness error => .witness error
  | other => .state other

/-- Route a wrapped State error through the State adapter. Retain every
other VM fault in the Block VM fault constructor (D14, F14). -/
def BlockError.ofVmFault : VmFault → BlockError
  | .state error => ofStateError error
  | other => .vmFault other

/-- Block specialization of F14's checked transformer. Its outer result
is the internal channel and its inner result is the typed Block channel. -/
abbrev BlockM (m : Type → Type) := CheckedT BlockError m

end STFSpec.Block
