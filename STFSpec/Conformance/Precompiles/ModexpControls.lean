/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Precompiles

/-!
# MODEXP action controls

Library `EthConformance`. Check the standalone facade through the complete
meter and output, including the configured price and the ordered raw failures.
-/

namespace STFSpec.Conformance.Precompiles.ModexpControls

open STFSpec.Base STFSpec.Hash STFSpec.Precompiles STFSpec.Vm.Core

private def amsterdam := STFSpec.Fork.Amsterdam.vmConfig
private def meter (grant : Nat) : GasMeter := ⟨grant, 17, 29, -7, 37, 43⟩
private def zeros (width : Nat) : Bytes := Bytes.ofList (List.replicate width 0)
private def word (n : Nat) : Bytes := (FixedBytes.ofNat (n := 32) n).toBytes

private def input (baseWidth exponentWidth modulusWidth : Nat) (operands : Bytes := Bytes.empty) :
    Bytes := word baseWidth ++ word exponentWidth ++ word modulusWidth ++ operands

private def checkResult (result : PrecompileResult) (initial : GasMeter)
    (expected : Except ExceptionalHalt (Nat × Bytes)) : Bool :=
  match result, expected with
  | .halt (.precompileHalt actual), .error (.precompileHalt reason) => actual == reason
  | .halt .outOfGas, .error .outOfGas => true
  | .ok paid output, .ok (remaining, bytes) =>
    paid.gasLeft == remaining && paid.stateGasLeft == initial.stateGasLeft &&
      paid.stateGasBaseline == initial.stateGasBaseline &&
      paid.refundCounter == initial.refundCounter &&
      paid.stateGasSpilled == initial.stateGasSpilled &&
      paid.stateGasCommittedSpill == initial.stateGasCommittedSpill &&
      output.toList == bytes.toList
  | _, _ => false

private def check (cfg : VmConfig) (data : Bytes) (grant : Nat)
    (expected : Except ExceptionalHalt (Nat × Bytes)) : Bool :=
  checkResult (modexp (m := Id) cfg data (meter grant)) (meter grant) expected

private def reprice (tariffs : ModexpGasCosts) : VmConfig :=
  { amsterdam with costs := { amsterdam.costs with modexp := tariffs } }

private def noFloor : ModexpGasCosts := { amsterdam.costs.modexp with minimum := 0 }

private def sample : Bytes := input 1 1 1 (Bytes.ofList [2, 3, 5])
private def sampleResult : Bytes := Bytes.ofList [3]

#guard check amsterdam (input 1025 1026 1027) 0
  (.error (.precompileHalt "Mod-exp base length is too large"))
#guard check amsterdam (input 1024 1025 1026) 0
  (.error (.precompileHalt "Mod-exp exponent length is too large"))
#guard check amsterdam (input 1024 1024 1025) 0
  (.error (.precompileHalt "Mod-exp modulus length is too large"))
#guard check amsterdam (Bytes.ofList [1]) (2^257)
  (.error (.precompileHalt "Mod-exp base length is too large"))
#guard check (reprice ⟨0, 0, 0, 0, 0⟩) (input 1025 0 0) 0
  (.error (.precompileHalt "Mod-exp base length is too large"))

#guard check amsterdam Bytes.empty 499 (.error .outOfGas)
#guard check amsterdam Bytes.empty 500 (.ok (0, Bytes.empty))
#guard check amsterdam (input 0 1024 0) 253951 (.error .outOfGas)
#guard check amsterdam (input 0 1024 0) 253953 (.ok (1, Bytes.empty))
#guard check amsterdam (input 1 0 1024) 32768 (.ok (0, zeros 1024))

private def shortHead : Bytes := input 33 2 1 (zeros 33 ++ Bytes.ofList [0x80])
#guard check amsterdam shortHead 749 (.error .outOfGas)
#guard check amsterdam shortHead 750 (.ok (0, zeros 1))

#guard check amsterdam sample 501 (.ok (1, sampleResult))
#guard check amsterdam (input 1 1 3 (Bytes.ofList [2, 3])) 500 (.ok (0, zeros 3))
#guard check amsterdam (input 0 0 3 (Bytes.ofList [0, 0, 1])) 500 (.ok (0, zeros 3))
#guard check amsterdam (input 0 0 3 (Bytes.ofList [0, 0, 5])) 500 (.ok (0, Bytes.ofList [0, 0, 1]))
#guard check amsterdam (input 1 1 2 (Bytes.ofList [5, 3, 0, 12])) 500
  (.ok (0, Bytes.ofList [0, 5]))

#guard check (reprice { amsterdam.costs.modexp with minimum := 600 }) sample 599 (.error .outOfGas)
#guard check (reprice { amsterdam.costs.modexp with minimum := 600 }) sample 600
  (.ok (0, sampleResult))
#guard check (reprice { amsterdam.costs.modexp with minimum := 2^257 }) sample (2^257 + 1)
  (.ok (1, sampleResult))
#guard check (reprice { noFloor with shortComplexity := 19 }) sample 18 (.error .outOfGas)
#guard check (reprice { noFloor with shortComplexity := 19 }) sample 19 (.ok (0, sampleResult))
#guard check (reprice { noFloor with shortWidthLimit := 0 }) sample 2 (.ok (0, sampleResult))

private def limitWidth : Bytes := input 32 1 1 (zeros 31 ++ Bytes.ofList [2, 3, 5])
#guard check (reprice { noFloor with shortComplexity := 19 }) limitWidth 18 (.error .outOfGas)
#guard check (reprice { noFloor with shortComplexity := 19 }) limitWidth 19
  (.ok (0, sampleResult))
#guard check (reprice { noFloor with shortWidthLimit := 0, longComplexityFactor := 3 }) sample 3
  (.ok (0, sampleResult))

private def wideExponent : Bytes := input 1 33 1
  (Bytes.ofList [2] ++ zeros 32 ++ Bytes.ofList [3, 5])

#guard check (reprice noFloor) wideExponent 256 (.ok (0, sampleResult))
#guard check (reprice { noFloor with exponentTailFactor := 3 }) wideExponent 47 (.error .outOfGas)
#guard check (reprice { noFloor with exponentTailFactor := 3 }) wideExponent 48
  (.ok (0, sampleResult))
#guard check (reprice { noFloor with shortWidthLimit := 0 }) wideExponent 32
  (.ok (0, sampleResult))
#guard check (reprice ⟨0, 0, 0, 0, 0⟩) wideExponent 0 (.ok (0, sampleResult))

private def differentIdentity : VmConfig :=
  { amsterdam with costs := { amsterdam.costs with precompileIdentityBase := 2^257 } }

#guard check differentIdentity sample 501 (.ok (1, sampleResult))

private instance : KeccakQuery (StateM Nat) where
  keccak _ := do
    modify (· + 1)
    pure (Hash32.ofBytes32 (FixedBytes.ofNat 0))

private def checkNoQuery (data : Bytes) (grant : Nat)
    (expected : Except ExceptionalHalt (Nat × Bytes)) : Bool :=
  let (result, queries) := (modexp (m := StateM Nat) amsterdam data (meter grant)).run 0
  queries == 0 && checkResult result (meter grant) expected

#guard checkNoQuery sample 500 (.ok (0, sampleResult))
#guard checkNoQuery sample 499 (.error .outOfGas)
#guard checkNoQuery (input 1 1025 1026) 0
  (.error (.precompileHalt "Mod-exp exponent length is too large"))

end STFSpec.Conformance.Precompiles.ModexpControls
