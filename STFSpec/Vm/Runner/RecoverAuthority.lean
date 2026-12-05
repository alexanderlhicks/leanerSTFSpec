/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.ValueRecords
import STFSpec.Codec.RlpAddress
import STFSpec.Codec.RlpNarrowUnsigned
import STFSpec.Codec.RlpU256
import STFSpec.Curve.Secp256k1Recovery
import STFSpec.Field.Moduli
import STFSpec.Hash.KeccakQuery

/-!
# Authorization authority recovery

Library `EthVmRunner`. Spec guidance: `STFSpec/informal/modules/EthVmRunner.md` R-AUTH-1.
-/

namespace STFSpec.Vm.Runner

open STFSpec.Base STFSpec.Codec STFSpec.Curve STFSpec.Hash

private def signingInput (auth : Authorization) : ByteArray :=
  ⟨#[0x05]⟩ ++ Rlp.encode (.list [
    RlpEncode.toRlp auth.chainId,
    RlpEncode.toRlp auth.address,
    RlpEncode.toRlp auth.nonce])

/-- Recover the EIP-7702 authority after the parity, `r` and low-`s` checks.
EELS `src/ethereum/forks/amsterdam/vm/eoa_delegation.py:112–152`. -/
def recoverAuthority {m : Type → Type} [Monad m] [KeccakQuery m]
    (auth : Authorization) : m (Except SignatureError Address) := do
  if 1 < auth.yParity.toNat then return .error .malformed
  if auth.r.toNat = 0 ∨ Field.Secp256k1.n ≤ auth.r.toNat then return .error .malformed
  if auth.s.toNat = 0 ∨ Field.Secp256k1.n / 2 < auth.s.toNat then return .error .malformed
  let digest ← KeccakQuery.keccak (signingInput auth)
  match Secp256k1.recover auth.r auth.s (auth.yParity.toNat == 1) digest with
  | .error error => return .error error
  | .ok key =>
    let answer ← KeccakQuery.keccak key.toBytes.toByteArray
    return .ok (Address.ofNat answer.toNat)

end STFSpec.Vm.Runner
