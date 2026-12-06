/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.State.AccountDefault
import STFSpec.State.Code
import STFSpec.Vm.Core.Environments
import STFSpec.Vm.Core.StateLift
import STFSpec.Vm.Instructions.DelegationDesignator
import STFSpec.Vm.Runner.Environment
import STFSpec.Vm.Runner.RecoverAuthority

/-!
# Authorization validation

Library `EthVmRunner`. Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` R-AUTH-2.
-/

namespace STFSpec.Vm.Runner

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.Vm.Core STFSpec.Vm.Instructions

/-- Check the chain and nonce, recover the authority, then warm it before reading its account and code.
EELS `src/ethereum/forks/amsterdam/vm/eoa_delegation.py:191–228`. -/
def validateAuthorization {m : Type → Type} [Monad m] [KeccakQuery m]
    (_env : RunnerEnv m) (be : BlockEnvironment) (warmAuth : AddrSet) (a : Authorization) :
    VmM m (Option Address × AddrSet) := do
  if a.chainId.toNat ≠ be.chainId.toNat ∧ a.chainId ≠ U256.zero then
    return (none, warmAuth)
  if U64.max.toNat ≤ a.nonce.toNat then return (none, warmAuth)
  let .ok authority ← StateT.lift (ExceptT.lift (recoverAuthority a)) | return (none, warmAuth)
  let warmed := warmAuth.insert authority
  let current ← liftState (getAccount authority)
  let code ← liftState (getCode current.codeHash)
  if !code.isEmpty && !isValidDelegation (Bytes.ofByteArray code) then return (none, warmed)
  if current.nonce ≠ a.nonce.toNat then return (none, warmed)
  return (some authority, warmed)

end STFSpec.Vm.Runner
