/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Precompiles

/-!
# P256VERIFY entry controls

Library `EthConformance`. Check the nominal halt, complete paid meter and
every output byte through the Precompiles facade.
-/

namespace STFSpec.Conformance.Precompiles

open STFSpec.Base STFSpec.Hash STFSpec.Precompiles STFSpec.Vm.Core

private def config := STFSpec.Fork.Amsterdam.vmConfig

private def word (n : Nat) : Bytes := (FixedBytes.ofNat (n := 32) n).toBytes

private def input (digest r s x y : Nat) : Bytes :=
  word digest ++ word r ++ word s ++ word x ++ word y

private def p : Nat := STFSpec.Field.P256.p
private def n : Nat := STFSpec.Field.P256.n

private def gx : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
private def gy : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

private def valid : Bytes := input 0 gx gx gx gy

private def meter (grant : Nat) : GasMeter :=
  ⟨grant, 2 ^ 259 + 13, 11, -19, 17, 2 ^ 257 + 23⟩

private def observes (cfg : VmConfig) (data : Bytes) (grant : Nat)
    (expected : Option (Nat × List UInt8)) : Bool :=
  let initial := meter grant
  match p256verify (m := Id) cfg data initial, expected with
  | .halt .outOfGas, none => true
  | .ok paid output, some (remaining, bytes) =>
    paid.gasLeft == remaining &&
      paid.stateGasLeft == initial.stateGasLeft &&
      paid.stateGasBaseline == initial.stateGasBaseline &&
      paid.refundCounter == initial.refundCounter &&
      paid.stateGasSpilled == initial.stateGasSpilled &&
      paid.stateGasCommittedSpill == initial.stateGasCommittedSpill &&
      output.toList == bytes
  | _, _ => false

private def expectedOne : List UInt8 := List.replicate 31 0 ++ [1]

#guard observes config (valid.extract 0 159) 6899 none
#guard observes config (valid.extract 0 159) 6900 (some (0, []))
#guard observes config (valid ++ Bytes.ofList [0]) 6901 (some (1, []))
#guard observes config valid 6900 (some (0, expectedOne))
#guard observes config (input 0 0 gx gx gy) 6900 (some (0, []))
#guard observes config (input 0 n gx gx gy) 6900 (some (0, []))
#guard observes config (input 0 gx 0 gx gy) 6900 (some (0, []))
#guard observes config (input 0 gx n gx gy) 6900 (some (0, []))
#guard observes config (input 0 gx gx 0 0) 6900 (some (0, []))
#guard observes config (input 0 gx gx gx (gy + 1)) 6900 (some (0, []))
#guard observes config (input 1 1 1 gx (p - gy)) 6900 (some (0, []))

-- Only the canonical coordinates of each verified key reach the raw verifier.
private def xPair (coordinate : Nat) : Bytes :=
  input
    0x31ce0b00fa8dd61ef28c7dc5f839c78cf70d60e625e0670bf9c9fce25e89d99f
    0xfa19cbe154513ba348f2db951afb6e135bac5bd8891282781a032103c3f1289
    0xd9abf5c4e61098a6e653f265770bdba36ecc8073cef99548d89fe2c39a7afa9b
    coordinate
    0xba6dbc4555a7e7fa016ec431667e8521ee35afc49b265c3accbea3f7cdb70433

private def yPair (coordinate : Nat) : Bytes :=
  input
    0x65b0e03e7a27e6f9f4989c72486fcaf0a3ecf3ef60d14f1c11fb5bf071a8fd1b
    0xb0cc9e314e4180fe18d205010dd1c4410632d472cc4e7ab56cbc04091abe006
    0x8d12c4f19ac41d7877705453a247ab96394e7c093f57ec073a9d150cde6b68c6
    0x9e78d4ef60d05f750f6636209092bc43cbdd6b47e11a9de20a9feb2a50bb96c
    coordinate

#guard observes config (xPair 5) 6911 (some (11, expectedOne))
#guard observes config (xPair (p + 5)) 6911 (some (11, []))
#guard observes config (yPair 1) 6911 (some (11, expectedOne))
#guard observes config (yPair (p + 1)) 6911 (some (11, []))

private def rawConfig (price : Nat) : VmConfig :=
  { config with costs := { config.costs with
      precompileP256Verify := price
      opcodeCodeCopyBase := 2 ^ 273 + 41 } }

#guard observes (rawConfig 0) valid 0 (some (0, expectedOne))
#guard observes (rawConfig 7300) valid 7299 none
#guard observes (rawConfig 7300) valid 7301 (some (1, expectedOne))

private def retainsQueryCounter (data : Bytes) (grant : Nat) : Bool :=
  letI : KeccakQuery (StateM Nat) := ⟨fun _ ↦ do
    modify (· + 1)
    pure (Hash32.ofBytes32 (FixedBytes.ofNat 0))⟩
  let (_, counter) := (p256verify (m := StateM Nat) config data (meter grant)).run 73
  counter == 73

#guard retainsQueryCounter valid 6899
#guard retainsQueryCounter valid 6900
#guard retainsQueryCounter (xPair (p + 5)) 6900

end STFSpec.Conformance.Precompiles
