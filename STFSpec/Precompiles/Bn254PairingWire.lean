/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.IntegerBytes
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.GasMeter

/-!
# BN254 pairing wire and charge

Library `EthPrecompiles`. Charge for the raw input, check its width, and expose
its packed point pairs and the final Boolean result word.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§2.3 and 3–7.
-/

namespace STFSpec.Precompiles.Bn254PairingWire

open STFSpec.Base STFSpec.Vm.Core

/-- Packed input bytes whose size is a whole number of 192-byte pairs. -/
private abbrev Admitted := { bytes : Bytes // bytes.size % 192 = 0 }
/-- Packed bytes whose size is exactly `width`. -/
private abbrev WireField (width : Nat) := { bytes : Bytes // bytes.size = width }

/-- The packed G1 and G2 windows of one pair, at widths 64 and 128. -/
private structure PairFields where
  g1 : WireField 64
  g2 : WireField 128

/-- The execution charge for `length` input bytes: `perPoint` for each complete 192-byte
pair, plus `base`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:209–215`. -/
private def quote (base perPoint length : Nat) : Nat := perPoint * (length / 192) + base

/-- Charge the floor pair count before rejecting an incomplete pair.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:206–219`. -/
private def prepareWithPrices (base perPoint : Nat) (data : Bytes) (entry : GasMeter) :
    Except ExceptionalHalt (GasMeter × Admitted) :=
  match chargeGas entry (quote base perPoint data.size) with
  | .error problem => .error problem
  | .ok charged =>
    if width : data.size % 192 = 0 then .ok (charged, ⟨data, width⟩)
    else .error .outOfGas

/-- `prepareWithPrices` at the configured `precompileEcPairingBase` and
`precompileEcPairingPerPoint` prices. -/
private def prepare (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    Except ExceptionalHalt (GasMeter × Admitted) :=
  prepareWithPrices cfg.costs.precompileEcPairingBase cfg.costs.precompileEcPairingPerPoint
    data entry

/-- Gas below the quote halts with `.outOfGas` at any input width. -/
private theorem prepareDenied (base perPoint : Nat) (data : Bytes) (entry : GasMeter)
    (short : entry.gasLeft < quote base perPoint data.size) :
    prepareWithPrices base perPoint data entry = .error .outOfGas := by
  simp only [prepareWithPrices, (chargeGas_eq_error_iff _ _ _).2 ⟨short, rfl⟩]

/-- With the quote paid, a width that is not a multiple of 192 halts with `.outOfGas`. -/
private theorem preparePaidWrongWidth (base perPoint : Nat) (data : Bytes) (entry : GasMeter)
    (enough : quote base perPoint data.size ≤ entry.gasLeft) (wrong : data.size % 192 ≠ 0) :
    prepareWithPrices base perPoint data entry = .error .outOfGas := by
  simp only [prepareWithPrices, chargeGas_of_le _ _ enough, dite_eq_right wrong]

/-- With the quote paid and a width that is a multiple of 192, the result is the entry meter
with only `gasLeft` debited by the quote, together with the original bytes. -/
private theorem preparePaid (base perPoint : Nat) (data : Bytes) (entry : GasMeter)
    (enough : quote base perPoint data.size ≤ entry.gasLeft) (width : data.size % 192 = 0) :
    prepareWithPrices base perPoint data entry =
      .ok ({ entry with gasLeft := entry.gasLeft - quote base perPoint data.size },
        ⟨data, width⟩) := by
  simp only [prepareWithPrices, chargeGas_of_le _ _ enough, dite_eq_left width]

/-- Each admitted pair consists of the original 64-byte G1 window and 128-byte G2 window.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:220–224`. -/
private def pairFields (input : Admitted) (index : Fin (input.val.size / 192)) : PairFields :=
  let start := 192 * index.val
  have complete : start + 192 ≤ input.val.size := by
    have bound := Nat.mul_div_le input.val.size 192
    have indexBound := index.isLt
    dsimp only [start]
    omega
  { g1 := ⟨input.val.extract start (start + 64), by
      rw [Bytes.size_extract, Nat.min_eq_left (by omega : start + 64 ≤ input.val.size)]
      omega⟩
    g2 := ⟨input.val.extract (start + 64) (start + 192), by
      rw [Bytes.size_extract, Nat.min_eq_left complete]
      omega⟩ }

/-- The G1 window holds the 64 bytes from `192 * index`, and the G2 window holds the next
128 bytes. -/
private theorem pairFields_toList (input : Admitted) (index : Fin (input.val.size / 192)) :
    let fields := pairFields input index
    let start := 192 * index.val
    fields.g1.val.toList = (input.val.toList.drop start).take 64 ∧
      fields.g2.val.toList = (input.val.toList.drop (start + 64)).take 128 := by
  simp only [pairFields, Bytes.toList_extract, Nat.add_sub_cancel_left,
    Nat.add_sub_add_left, Nat.reduceSub, and_self]

/-- The Boolean pairing result as a 32-byte big-endian word.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:234–237`. -/
private def pairingOutput (accepted : Bool) : Bytes :=
  (U256.ofNat accepted.toNat).toBeBytes32.toBytes

/-- The result word has 32 bytes. -/
private theorem pairingOutput_size (accepted : Bool) : (pairingOutput accepted).size = 32 :=
  FixedBytes.size_toBytes _

/-- The result word is 31 zero bytes followed by `accepted.toNat` as one byte. -/
private theorem pairingOutput_toList (accepted : Bool) : (pairingOutput accepted).toList =
    List.replicate 31 0 ++ [UInt8.ofNat accepted.toNat] := by
  cases accepted <;> decide

/-! ## Controls -/

/-- Control helper: a meter with `gas` execution gas and distinct values in the other five
fields. -/
private def entry (gas : Nat) : GasMeter := ⟨gas, 13, 17, -19, 23, 29⟩

/-- Control helper: whether `prepareWithPrices` halts with `.outOfGas` on `length` zero bytes
from `entry gas`. -/
private def isOutOfGas (base perPoint length gas : Nat) : Bool :=
  match prepareWithPrices base perPoint (Bytes.generate length (fun _ ↦ 0)) (entry gas) with
  | .error .outOfGas => true
  | _ => false

#guard [0, 1, 191, 192, 193, 383, 384, 385].map (quote 45000 34000) ==
  [45000, 45000, 45000, 79000, 79000, 79000, 113000, 113000]
#guard isOutOfGas 45000 34000 0 44999
#guard isOutOfGas 45000 34000 191 45001
#guard isOutOfGas 45000 34000 192 78999
#guard isOutOfGas 45000 34000 193 78999
#guard isOutOfGas 45000 34000 193 79003
#guard isOutOfGas 45000 34000 383 79003
#guard isOutOfGas 45000 34000 385 113004
#guard isOutOfGas 7 11 193 17
#guard isOutOfGas 7 11 193 19

/-- Control helper: whether `meter` has `gas` execution gas left and the other five fields of
`entry`. -/
private def hasPaidMeter (meter : GasMeter) (gas : Nat) : Bool :=
  meter.gasLeft == gas && meter.stateGasLeft == 13 && meter.stateGasBaseline == 17 &&
    meter.refundCounter == -19 && meter.stateGasSpilled == 23 && meter.stateGasCommittedSpill == 29

#guard
  match prepareWithPrices 45000 34000 Bytes.empty (entry 45000) with
  | .error _ => false
  | .ok (meter, input) => hasPaidMeter meter 0 && input.val.size == 0 &&
      (pairingOutput true).toList == List.replicate 31 0 ++ [1]

#guard
  let bytes := Bytes.generate 192 (fun _ ↦ 0)
  match prepareWithPrices 7 11 bytes (entry 19) with
  | .error _ => false
  | .ok (meter, input) => hasPaidMeter meter 1 && input.val.toList == bytes.toList

/-- Control helper: two pairs of marker bytes, 0 up to 191 in the first pair, then 255 down
to 64. -/
private def sentinel : Bytes :=
  Bytes.generate 192 UInt8.ofNat ++ Bytes.generate 192 (fun i ↦ UInt8.ofNat (255 - i))

/-- Control helper: the sentinel has 384 bytes, two whole pairs. -/
private theorem sentinel_size : sentinel.size = 384 := by
  simp only [sentinel, Bytes.size_append, Bytes.size_generate]

#guard
  let input : Admitted := ⟨sentinel, by rw [sentinel_size] <;> decide⟩
  let first := pairFields input
    ⟨0, by change 0 < sentinel.size / 192; rw [sentinel_size] <;> decide⟩
  let second := pairFields input
    ⟨1, by change 1 < sentinel.size / 192; rw [sentinel_size] <;> decide⟩
  first.g1.val.toList == (List.range' 0 64).map UInt8.ofNat &&
    first.g2.val.toList == (List.range' 64 128).map UInt8.ofNat &&
    second.g1.val.toList == (List.range' 0 64).map (fun i ↦ UInt8.ofNat (255 - i)) &&
    second.g2.val.toList == (List.range' 64 128).map (fun i ↦ UInt8.ofNat (255 - i))

#guard (pairingOutput false).toList == List.replicate 32 0

end STFSpec.Precompiles.Bn254PairingWire
