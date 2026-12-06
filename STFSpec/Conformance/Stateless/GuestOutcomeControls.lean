/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Stateless

/-!
# Guest outcome controls

Check the diagnostic payloads and complete output projection through the Stateless facade.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` §§4 and 7.
-/

namespace STFSpec.Conformance.Stateless.GuestOutcomeControls

open STFSpec.Base STFSpec.Codec STFSpec.Stateless

private def observeHeader : HeaderError → Nat × Nat × Option (RlpError × RlpError)
  | .tooMany n => (0, n, none)
  | .undecodable i a p => (1, i, some (a, p))
  | .notContiguous i => (2, i, none)

private theorem observe_header_order (error : HeaderError) :
    observeHeader error =
      HeaderError.rec (motive := fun _ ↦ Nat × Nat × Option (RlpError × RlpError))
        (fun n ↦ (0, n, none)) (fun i a p ↦ (1, i, some (a, p))) (fun i ↦ (2, i, none))
        error := by
  cases error <;> rfl

private def observeStateless :
    StatelessError → Nat × Option HeaderError × Option PayloadError × Option Block.BlockError
  | .headers e => (0, some e, none, none)
  | .missingParentHeader => (1, none, none, none)
  | .payload e => (2, none, some e, none)
  | .block e => (3, none, none, some e)

private theorem observe_stateless_order (error : StatelessError) :
    observeStateless error =
      StatelessError.rec
        (motive := fun _ ↦ Nat × Option HeaderError × Option PayloadError × Option Block.BlockError)
        (fun e ↦ (0, some e, none, none)) (1, none, none, none)
        (fun e ↦ (2, none, some e, none)) (fun e ↦ (3, none, none, some e)) error := by
  cases error <;> rfl

private def observeOutcome :
    GuestOutcome → Option DecodeError × Option (Hash32 × U64 × Option StatelessError)
  | .decodeFailed e => (some e, none)
  | .invalid r c e => (none, some (r, c, some e))
  | .valid r c => (none, some (r, c, none))

private theorem observe_outcome_order (outcome : GuestOutcome) :
    observeOutcome outcome =
      GuestOutcome.rec
        (motive := fun _ ↦ Option DecodeError × Option (Hash32 × U64 × Option StatelessError))
        (fun e ↦ (some e, none)) (fun r c e ↦ (none, some (r, c, some e)))
        (fun r c ↦ (none, some (r, c, none))) outcome := by
  cases outcome <;> rfl

private theorem decode_result (e : DecodeError) :
    (GuestOutcome.decodeFailed e).toResult = zeroSentinel := rfl

private theorem invalid_result (root : Hash32) (chainId : U64) (e : StatelessError) :
    (GuestOutcome.invalid root chainId e).toResult = ⟨root, false, chainId, schemaId⟩ := rfl

private theorem valid_result (root : Hash32) (chainId : U64) :
    (GuestOutcome.valid root chainId).toResult = ⟨root, true, chainId, schemaId⟩ := rfl

#guard observeHeader (.tooMany (2 ^ 80 + 17)) == (0, 2 ^ 80 + 17, none)
#guard observeHeader (.undecodable 37 (.nonCanonical "length") (.shape "field count")) ==
  (1, 37, some (.nonCanonical "length", .shape "field count"))
#guard observeHeader (.notContiguous (2 ^ 96 + 19)) == (2, 2 ^ 96 + 19, none)

#guard match observeStateless (.headers (.notContiguous 47)) with
  | (0, some (.notContiguous i), none, none) => i == 47
  | _ => false
#guard match observeStateless .missingParentHeader with
  | (1, none, none, none) => true
  | _ => false
#guard match observeStateless (.payload (.legacyDecode 53 (.unsupported 17))) with
  | (2, none, some (.legacyDecode i (.unsupported tag)), none) => i == 53 && tag == 17
  | _ => false
#guard match observeStateless (.block (.balGasLimitExceeded 29 11)) with
  | (3, none, none, some (.balGasLimitExceeded items limit)) => items == 29 && limit == 11
  | _ => false

private def root : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat
  0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20)

private def chain : U64 := U64.ofNat 0x0123456789abcdef

#guard match observeOutcome (.decodeFailed (.unsupportedSchema 0x1602)) with
  | (some (.unsupportedSchema id), none) => id == 0x1602
  | _ => false
#guard match observeOutcome (.invalid root chain (.headers (.tooMany 257))) with
  | (none, some (r, c, some (.headers (.tooMany n)))) => r == root && c == chain && n == 257
  | _ => false
#guard match observeOutcome (.valid root chain) with
  | (none, some (r, c, none)) => r == root && c == chain
  | _ => false

private def outputBytes (outcome : GuestOutcome) : List UInt8 :=
  (serializeStatelessOutput outcome.toResult).data.toList

private def expectedBytes (valid : UInt8) : List UInt8 :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30, 31, 32, valid, 239, 205, 171, 137, 103, 69, 35, 1, 1, 21]

#guard outputBytes (.decodeFailed .missingSchemaId) == List.replicate 43 0
#guard outputBytes (.decodeFailed (.unsupportedSchema 0x1602)) == List.replicate 43 0
#guard outputBytes (.valid root chain) == expectedBytes 1
#guard ([.headers (.notContiguous 47), .missingParentHeader, .payload .invalidBlockHash,
    .block .stateRootMismatch] : List StatelessError).all fun e ↦
  outputBytes (.invalid root chain e) == expectedBytes 0

end STFSpec.Conformance.Stateless.GuestOutcomeControls
