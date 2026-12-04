/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Stateless

/-!
# Payload error controls

Check the constructor order and complete diagnostic payloads through the Stateless facade.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` §§4 and 5.
-/

namespace STFSpec.Conformance.Stateless.PayloadErrorControls

open STFSpec.Stateless

private def observe : PayloadError → Nat × Option Nat × Option Block.TxDecodeError
  | .emptyTransaction i => (0, some i, none)
  | .invalidBlockHash => (1, none, none)
  | .invalidVersionedHashes cause => (2, cause.map Prod.fst, cause.map Prod.snd)
  | .legacyDecode i e => (3, some i, some e)

private theorem observe_in_constructor_order (error : PayloadError) :
    observe error =
      PayloadError.rec (motive := fun _ => Nat × Option Nat × Option Block.TxDecodeError)
        (fun i => (0, some i, none))
        (1, none, none)
        (fun cause => (2, cause.map Prod.fst, cause.map Prod.snd))
        (fun i e => (3, some i, some e))
        error := by
  cases error <;> rfl

#guard match observe (.emptyTransaction (2 ^ 80 + 17)) with
  | (0, some i, none) => i == 2 ^ 80 + 17
  | _ => false

#guard match observe .invalidBlockHash with
  | (1, none, none) => true
  | _ => false

#guard match observe (.invalidVersionedHashes none) with
  | (2, none, none) => true
  | _ => false

#guard match observe (.invalidVersionedHashes (some (11, .unsupported 254))) with
  | (2, some i, some (.unsupported byte)) => i == 11 && byte == 254
  | _ => false

#guard match observe (.invalidVersionedHashes (some (23, .rlp (.nonCanonical "length")))) with
  | (2, some i, some (.rlp (.nonCanonical why))) => i == 23 && why == "length"
  | _ => false

#guard match observe (.legacyDecode 31 .empty) with
  | (3, some i, some .empty) => i == 31
  | _ => false

#guard match observe (.legacyDecode 41 .reservedFF) with
  | (3, some i, some .reservedFF) => i == 41
  | _ => false

#guard match observe (.legacyDecode (2 ^ 96 + 43) (.rlp (.shape "field count"))) with
  | (3, some i, some (.rlp (.shape context))) => i == 2 ^ 96 + 43 && context == "field count"
  | _ => false

end STFSpec.Conformance.Stateless.PayloadErrorControls
