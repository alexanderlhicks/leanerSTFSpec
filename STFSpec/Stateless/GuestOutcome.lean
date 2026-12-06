/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Stateless.InputDecode
import STFSpec.Stateless.Output
import STFSpec.Stateless.PayloadError
import STFSpec.Stateless.SchemaIdentifiers

/-!
# Guest outcomes

Library `EthStateless`. Header-chain and payload diagnostics and the projection
from a guest outcome to its output record.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` §§3, 5 and 7.
-/

namespace STFSpec.Stateless

open Base Codec

/-- Witness header-chain diagnostics for the checks in `stateless.py:219–252` at the pin. -/
inductive HeaderError where
  | tooMany (n : Nat)
  | undecodable (i : Nat) (amsterdam prev : RlpError)
  | notContiguous (i : Nat)

/-- Failures inside the validation phase of `stateless.py:266–295` at the pin. -/
inductive StatelessError where
  | headers (e : HeaderError)
  | missingParentHeader
  | payload (e : PayloadError)
  | block (e : Block.BlockError)

/-- The decoded request root and chain ID survive both outcomes of validation. -/
inductive GuestOutcome where
  | decodeFailed (e : DecodeError)
  | invalid (root : Hash32) (chainId : U64) (e : StatelessError)
  | valid (root : Hash32) (chainId : U64)

/-- Project to the output fields of the outer handler in `stateless_guest.py:53–64`
and the validation result in `stateless.py:293–302` at the pin. -/
def GuestOutcome.toResult : GuestOutcome → StatelessValidationResult
  | .decodeFailed _ => zeroSentinel
  | .invalid root chainId _ => ⟨root, false, chainId, schemaId⟩
  | .valid root chainId => ⟨root, true, chainId, schemaId⟩

end STFSpec.Stateless
