/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Precompiles

/-!
# Standalone ECRECOVER controls

Library `EthConformance`. Check the complete query argument, digest suffix,
payment and returned meter through the Precompiles facade.
-/

namespace STFSpec.Conformance.Precompiles

open STFSpec.Base STFSpec.Hash STFSpec.Precompiles STFSpec.Vm.Core

private def amsterdam := STFSpec.Fork.Amsterdam.vmConfig
private def order := STFSpec.Field.Secp256k1.n
private def generatorX := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
private def generatorY := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

private def input (message v r s : Nat) : Bytes :=
  ((FixedBytes.ofNat (n := 32) message).toBytes ++
    (FixedBytes.ofNat (n := 32) v).toBytes ++
    (FixedBytes.ofNat (n := 32) r).toBytes ++
    (FixedBytes.ofNat (n := 32) s).toBytes)

private def valid : Bytes := input 0 27 generatorX generatorX

private def queryBytes : List UInt8 :=
  ((FixedBytes.ofNat (n := 32) generatorX).toBytes ++
    (FixedBytes.ofNat (n := 32) generatorY).toBytes).toList

private def queryAnswer : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat
  0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f)

private def expectedAddress : List UInt8 :=
  List.replicate 12 0 ++ [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31]

private def meter (gasLeft : Nat) : GasMeter :=
  ⟨gasLeft, 2^259 + 13, 11, -19, 17, 2^257 + 23⟩

private def check (cfg : VmConfig) (data : Bytes) (budget : Nat)
    (expected : Option (Nat × List UInt8)) (query : Bool) : Bool :=
  letI : KeccakQuery (StateM (List (List UInt8))) := ⟨fun bytes ↦ do
    modify (· ++ [bytes.data.toList])
    pure queryAnswer⟩
  let entryMeter := meter budget
  let (result, trace) := (ecrecover (m := StateM (List (List UInt8))) cfg data entryMeter).run [[0xa5]]
  trace == (if query then [[0xa5], queryBytes] else [[0xa5]]) &&
    match result, expected with
    | .ok charged output, some (gasLeft, expectedBytes) =>
      charged.gasLeft == gasLeft &&
        charged.stateGasLeft == entryMeter.stateGasLeft &&
        charged.stateGasBaseline == entryMeter.stateGasBaseline &&
        charged.refundCounter == entryMeter.refundCounter &&
        charged.stateGasSpilled == entryMeter.stateGasSpilled &&
        charged.stateGasCommittedSpill == entryMeter.stateGasCommittedSpill &&
        output.toList == expectedBytes
    | .halt .outOfGas, none => true
    | _, _ => false

#guard check amsterdam valid 2999 none false
#guard check amsterdam valid 3000 (some (0, expectedAddress)) true
#guard check amsterdam (input 0 28 generatorX (order - generatorX)) 3011
  (some (11, expectedAddress)) true
#guard check amsterdam (valid ++ Bytes.ofList [0xff, 0x55]) 3000
  (some (0, expectedAddress)) true

private def short : Bytes := (input (order + 256 - generatorX) 27 generatorX 256).extract 0 127
#guard check amsterdam short 3000 (some (0, expectedAddress)) true

#guard check amsterdam (input 0 283 generatorX generatorX) 3000 (some (0, [])) false
#guard check amsterdam (input 0 27 order generatorX) 3000 (some (0, [])) false
#guard check amsterdam (input 0 27 generatorX order) 3000 (some (0, [])) false
#guard check amsterdam (input 0 27 0 generatorX) 3000 (some (0, [])) false
#guard check amsterdam (input 0 27 generatorX 0) 3000 (some (0, [])) false
#guard check amsterdam (input 0 27 5 1) 3000 (some (0, [])) false
#guard check amsterdam (input 1 27 generatorX 1) 3000 (some (0, [])) false

private def raw : VmConfig :=
  { amsterdam with costs := { amsterdam.costs with
      precompileEcrecover := 41, opcodeCodeCopyBase := 2^273 + 19 } }

#guard check raw valid 40 none false
#guard check raw valid 42 (some (1, expectedAddress)) true

private def concreteAddress : Bytes := (FixedBytes.ofNat (n := 32)
  0x7e5f4552091a69125d5dfcb7b8c2659029395bdf).toBytes

#guard match ecrecover (m := Id) amsterdam valid (meter 3000) with
  | .ok _ output => output.toList == concreteAddress.toList
  | .halt _ => false

end STFSpec.Conformance.Precompiles
