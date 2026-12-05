/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Runner

/-!
# Authorization recovery controls

Library `EthConformance`. Compare complete authority results and ordered
Keccak preimages with the pinned EELS R-AUTH-1 controls. The scripted
oracle also checks a supplied signing digest and authority digest.
-/

namespace STFSpec.Conformance.Vm.Runner.RecoverAuthorityControls

open STFSpec.Base STFSpec.Curve STFSpec.Hash STFSpec.Vm.Runner

private structure OracleState where
  trace : List (List UInt8)
  answers : List Hash32

private local instance : KeccakQuery (StateM OracleState) where
  keccak input state :=
    let next := { state with trace := input.data.toList :: state.trace }
    match state.answers with
    | [] => (KeccakQuery.keccak (m := Id) input, next)
    | answer :: rest => (answer, { next with answers := rest })

private def sameResult : Except SignatureError Address → Except SignatureError (List UInt8) → Bool
  | .ok addr, .ok expected => addr.toBytes.toList == expected
  | .error .notOnCurve, .error .notOnCurve => true
  | .error .malformed, .error .malformed => true
  | .error .recoveredInfinity, .error .recoveredInfinity => true
  | .error .invalid, .error .invalid => true
  | _, _ => false

private def check (auth : Authorization) (result : Except SignatureError (List UInt8))
    (trace : List (List UInt8)) (answers : List Hash32 := []) : Bool :=
  let (actual, state) := (recoverAuthority (m := StateM OracleState) auth).run ⟨[], answers⟩
  sameResult actual result && state.trace.reverse == trace && state.answers.isEmpty

private def authorization (chain nonce parity r s : Nat) : Authorization :=
  ⟨U256.ofNat chain, Address.ofNat 0x000406080a0c0e10121416181a1c1e2022242628, U64.ofNat nonce,
    U8.ofNat parity, U256.ofNat r, U256.ofNat s⟩

private def fullFields (parity r s : Nat) := authorization (2 ^ 256 - 1) (2 ^ 64 - 1) parity r s

private def n := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

-- The two scalar faults and the parity fault each precede signing.
#guard check (fullFields 2 0 n) (.error .malformed) []
#guard check (fullFields 1 0 0) (.error .malformed) []
#guard check (fullFields 0 n n) (.error .malformed) []
#guard check (fullFields 0 1 0) (.error .malformed) []
#guard check (fullFields 1 1 (n / 2 + 1)) (.error .malformed) []

private def fullSigningInput : List UInt8 :=
  [0x05, 0xf8, 0x3f, 0xa0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0x94, 0x00, 0x04, 0x06, 0x08, 0x0a, 0x0c, 0x0e, 0x10, 0x12, 0x14, 0x16,
   0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x24, 0x26, 0x28, 0x88, 0xff, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

private def shortSigningInput : List UInt8 :=
  [0x05, 0xd7, 0x80, 0x94, 0x00, 0x04, 0x06, 0x08, 0x0a, 0x0c, 0x0e, 0x10,
   0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x1e, 0x20, 0x22, 0x24, 0x26, 0x28,
   0x25]

private def publicKey : List UInt8 :=
  [0x2f, 0xa2, 0x10, 0x4d, 0x6b, 0x38, 0xd1, 0x1b, 0x02, 0x30, 0x01, 0x05,
   0x59, 0x87, 0x91, 0x24, 0xe4, 0x2a, 0xb8, 0xdf, 0xef, 0xf5, 0xff, 0x29,
   0xdc, 0x9c, 0xda, 0xdd, 0x4e, 0xca, 0xcc, 0x3f, 0x02, 0xde, 0x10, 0x68,
   0x29, 0x5d, 0xd8, 0x65, 0xb6, 0x45, 0x69, 0x33, 0x5b, 0xd5, 0xdd, 0x80,
   0x18, 0x1d, 0x70, 0xec, 0xfc, 0x88, 0x26, 0x48, 0x42, 0x3b, 0xa7, 0x6b,
   0x53, 0x2b, 0x7d, 0x67]

private def authority : List UInt8 :=
  [0x3b, 0xc8, 0x28, 0x7f, 0x1d, 0x87, 0x2d, 0xf4, 0x21, 0x72, 0x83, 0xb7,
   0x92, 0x0d, 0x36, 0x3f, 0x13, 0xcf, 0x39, 0xd8]

-- The exact half-order belongs to the provider's domain.
#guard check (fullFields 1 35 (n / 2)) (.error .notOnCurve) [fullSigningInput]

private def fullSignature : Authorization :=
  fullFields 1
    0xeeb555954a410e91364969576cfcd04cbce74d83814a4ba9938b290431f614da
    0x42aef40761d9b9ae1e715e330d4af064d3c8d454d23ae425644909631699ba2d

private def shortSignature : Authorization :=
  authorization 0 37 1
    0xfc8c7d28a7f4cdb3537d8fce496d10aa53c9e777cd4aea7c05157a4fa39061c5
    0x450bdd7f2d168f2d2ddce30f2d9b3267adfde7cd039867d8f02b26823ad87df6

#guard check fullSignature (.ok authority) [fullSigningInput, publicKey]
#guard check shortSignature (.ok authority) [shortSigningInput, publicKey]

private def hash (value : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat value)

-- Even generator parity, r = G.x, s = 1 and signing digest 1 recover infinity.
#guard check (fullFields 0
    0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798 1)
  (.error .recoveredInfinity) [fullSigningInput] [hash 1]

-- The second answer supplies the address, including its leading zero.
#guard check fullSignature
  (.ok [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19])
  [fullSigningInput, publicKey]
  [hash 0x13cefc1ce2040be2c16fa1a52b6eaa47b92c84242d23e213fdab303b57b1fb4a,
   hash 0xffeeddccbbaa998877665544000102030405060708090a0b0c0d0e0f10111213]

end STFSpec.Conformance.Vm.Runner.RecoverAuthorityControls
