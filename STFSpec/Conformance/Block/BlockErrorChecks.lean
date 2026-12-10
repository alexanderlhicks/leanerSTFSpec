/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block
import STFSpec.Vm.Runner

/-!
# Block error checks

Library `EthConformance`. Check payload retention and F14 channels through
the public Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4.
-/

namespace STFSpec.Conformance.Block.BlockErrorChecks

open STFSpec.Base STFSpec.Block STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Runner

private def reconstruct : BlockError → BlockError
  | .invalidTransaction index e => .invalidTransaction index e
  | .txDecode index e => .txDecode index e
  | .header e => .header e
  | .rlpSizeExceeded => .rlpSizeExceeded
  | .ommersNotEmpty => .ommersNotEmpty
  | .gasPriceBelowBaseFee index => .gasPriceBelowBaseFee index
  | .missingParentHash => .missingParentHash
  | .systemContractNoCode addr => .systemContractNoCode addr
  | .systemContractFailed addr => .systemContractFailed addr
  | .deposit e => .deposit e
  | .balGasLimitExceeded items limit => .balGasLimitExceeded items limit
  | .balNonceOverflow address nonce => .balNonceOverflow address nonce
  | .gasUsedMismatch => .gasUsedMismatch
  | .transactionsRootMismatch => .transactionsRootMismatch
  | .stateRootMismatch => .stateRootMismatch
  | .receiptRootMismatch => .receiptRootMismatch
  | .bloomMismatch => .bloomMismatch
  | .withdrawalsRootMismatch => .withdrawalsRootMismatch
  | .blobGasUsedMismatch => .blobGasUsedMismatch
  | .requestsHashMismatch => .requestsHashMismatch
  | .blockAccessListHashMismatch => .blockAccessListHashMismatch
  | .witness e => .witness e
  | .state e => .state e
  | .vmFault e => .vmFault e
  | .arith e => .arith e

private theorem reconstruct_eq (error : BlockError) : reconstruct error = error := by
  cases error <;> rfl

private def nestedDecode : BlockError → Option (Nat × String)
  | .txDecode index (.rlp (.nonCanonical why)) => some (index, why)
  | _ => none

private theorem nestedDecode_eq (index : Nat) (why : String) :
    nestedDecode (.txDecode index (.rlp (.nonCanonical why))) = some (index, why) := rfl

private def nestedChain : BlockError → Option (Nat × U64 × U64)
  | .invalidTransaction index (.wrongChainId expected actual) => some (index, expected, actual)
  | _ => none

private theorem nestedChain_eq (index : Nat) (expected actual : U64) :
    nestedChain (.invalidTransaction index (.wrongChainId expected actual)) =
      some (index, expected, actual) := rfl

private theorem routeState (error : StateError) :
    BlockError.ofStateError error =
      match error with
      | .witness payload => .witness payload
      | .balanceUnderflow => .state .balanceUnderflow
      | .balanceOverflow => .state .balanceOverflow
      | .storageOnMissingAccount => .state .storageOnMissingAccount := by
  cases error <;> rfl

private theorem routeVm (fault : VmFault) :
    BlockError.ofVmFault fault =
      match fault with
      | .state error => BlockError.ofStateError error
      | .ancestorHashUnavailable offset => .vmFault (.ancestorHashUnavailable offset)
      | .u256Overflow site => .vmFault (.u256Overflow site)
      | .authorizationInCreation => .vmFault .authorizationInCreation
      | .blobBaseFeeDenominatorZero => .vmFault .blobBaseFeeDenominatorZero := by
  cases fault <;> rfl

private theorem retainsAuthorizationInCreation (world : VmWorld Id) :
    runVmChecked (throw .authorizationInCreation : VmM Id (Except InternalError Unit)) world =
      .ok (.error .authorizationInCreation) ∧
    BlockError.ofVmFault .authorizationInCreation = .vmFault .authorizationInCreation := by
  constructor
  · simp only [runVmChecked_eq]
    rfl
  · rfl

private theorem retainsBlobBaseFeeDenominatorZero (world : VmWorld Id) :
    runVmChecked (throw .blobBaseFeeDenominatorZero : VmM Id (Except InternalError Unit)) world =
      .ok (.error .blobBaseFeeDenominatorZero) ∧
    BlockError.ofVmFault .blobBaseFeeDenominatorZero = .vmFault .blobBaseFeeDenominatorZero := by
  constructor
  · simp only [runVmChecked_eq]
    rfl
  · rfl

private theorem routeBalUpdate (error : BalUpdateError) :
    BlockError.ofBalUpdateError error =
      match error with
      | .state stateError => BlockError.ofStateError stateError
      | .nonceOverflow address nonce => .balNonceOverflow address nonce := by
  cases error <;> rfl

private theorem routeBalState (error : StateError) :
    BlockError.ofBalUpdateError (.state error) =
      match error with
      | .witness payload => .witness payload
      | .balanceUnderflow => .state .balanceUnderflow
      | .balanceOverflow => .state .balanceOverflow
      | .storageOnMissingAccount => .state .storageOnMissingAccount :=
  routeState error

private theorem retainsWideBalNonce (address : Address) :
    BlockError.ofBalUpdateError (.nonceOverflow address (2^90 + 5)) =
      .balNonceOverflow address (2^90 + 5) := rfl

private theorem retainsWitness (payload : WitnessError) :
    (BlockError.ofStateError (.witness payload), BlockError.ofVmFault (.state (.witness payload))) =
      (.witness payload, .witness payload) := rfl

private theorem reservedBalanceSite (error : StateError) :
    BlockError.ofVmFault (.state error) ≠ .arith .balanceOverflow := by
  cases error <;> intro impossible <;> cases impossible

private def wrap {m : Type → Type} {α : Type}
    (result : m (CheckedResult BlockError α)) : BlockM m α :=
  ExceptT.mk (ExceptT.mk result)

private theorem retainsBase {m : Type → Type} {α : Type}
    (result : m (CheckedResult BlockError α)) : (wrap result).run.run = result := rfl

private def channels : CheckedResult BlockError Unit → Nat × Nat × Nat
  | .error (.fuelExhausted depth) => (0, depth, 0)
  | .ok (.error (.balGasLimitExceeded items limit)) => (1, items, limit)
  | .ok (.ok ()) => (2, 0, 0)
  | .ok (.error _) => (3, 0, 0)

#guard channels ((wrap (m := Id) (.error (.fuelExhausted (2^200 + 1)))).run.run)
  == (0, 2^200 + 1, 0)
#guard channels ((wrap (m := Id) (.ok (.error (.balGasLimitExceeded (2^180 + 7) 4)))).run.run)
  == (1, 2^180 + 7, 4)
#guard channels ((wrap (m := Id) (.ok (.ok ()))).run.run) == (2, 0, 0)

end STFSpec.Conformance.Block.BlockErrorChecks
