/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockError

/-!
# Payload errors

Library `EthStateless`. The constructors carry the payload diagnostics in R7.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` §§3 and 5.
-/

namespace STFSpec.Stateless

/-- Payload rejection tags with the supplied transaction indices and Block decode diagnostics. -/
inductive PayloadError where
  | emptyTransaction (i : Nat)
  | invalidBlockHash
  | invalidVersionedHashes (cause : Option (Nat × Block.TxDecodeError))
  | legacyDecode (i : Nat) (e : Block.TxDecodeError)

end STFSpec.Stateless
