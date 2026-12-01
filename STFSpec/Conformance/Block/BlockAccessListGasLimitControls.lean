/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Block access list gas-limit controls

Library `EthConformance`. Check the complete result through the Block facade.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4 (Q101).
-/

namespace STFSpec.Conformance

open STFSpec.Base STFSpec.Block

private def slot (n : Nat) : U256 := U256.ofNat n

private def row : AccountChanges :=
  ⟨Address.ofNat 0, [⟨slot 1, []⟩, ⟨slot 2, []⟩], [slot 1, slot 3], [], [], []⟩

private def decoratedRow : AccountChanges :=
  { row with
    storageChanges := [
      ⟨slot 1, [⟨U32.ofNat 5, slot 7⟩, ⟨U32.ofNat 11, slot 13⟩]⟩,
      ⟨slot 2, []⟩,
      ⟨slot 1, [⟨U32.ofNat 17, slot 19⟩]⟩]
    storageReads := [slot 3, slot 1, slot 3]
    balanceChanges := [⟨U32.ofNat 23, slot 29⟩]
    nonceChanges := [⟨U32.ofNat 31, U64.ofNat 37⟩]
    codeChanges := [⟨U32.ofNat 41, ByteArray.mk #[43, 47, 53]⟩] }

private inductive Observation where
  | accepted
  | rejected (items allowance : Nat)
  deriving BEq

private def observes (bal : BlockAccessList) (gas price : Nat) (positive : 0 < price)
    (expected : Observation) : Bool :=
  match validateBlockAccessListGasLimit bal gas price positive with
  | .ok () => Observation.accepted == expected
  | .error (.balGasLimitExceeded items allowance) => Observation.rejected items allowance == expected
  | .error _ => false

private def thresholdControls (price : Nat) (positive : 0 < price) : Bool :=
  observes #[] 0 price positive .accepted &&
  observes #[] 1 price positive .accepted &&
  observes #[row] (4 * price - 1) price positive (.rejected 4 3) &&
  observes #[row] (4 * price) price positive .accepted &&
  observes #[row] (4 * price + 1) price positive .accepted &&
  observes #[row, row] (8 * price - 1) price positive (.rejected 8 7) &&
  observes #[row, row] (8 * price) price positive .accepted &&
  observes #[row, row] (8 * price + 1) price positive .accepted

#guard thresholdControls 1 (by decide)
#guard thresholdControls 7 (by decide)
#guard thresholdControls 2000 (by decide)
#guard thresholdControls (2^256 + 1) (by decide)

#guard observes #[decoratedRow] 0 7 (by decide) (.rejected 4 0)
#guard observes #[decoratedRow] 27 7 (by decide) (.rejected 4 3)
#guard observes #[row, decoratedRow] 55 7 (by decide) (.rejected 8 7)
#guard observes #[row, decoratedRow] 56 7 (by decide) .accepted

private def tracedRow (address : Address) (writes reads : List U256) (copies : Nat) : AccountChanges :=
  let index := U32.ofNat 7
  ⟨address, writes.map (fun key ↦ ⟨key, [⟨index, slot 31⟩]⟩), reads,
    List.replicate copies ⟨index, slot 95⟩,
    List.replicate copies ⟨index, U64.ofNat 201⟩,
    List.replicate copies ⟨index, ByteArray.mk #[0, 0x9d, 0xff]⟩⟩

private def tracedRows : BlockAccessList :=
  let a := Address.ofNat 0x491
  let b := Address.ofNat 0x3b
  let k₁ := slot 1
  let k₂ := slot (2^255 + 13)
  let k₃ := slot (2^256 - 11)
  #[tracedRow a [k₁, k₁, k₂] [k₂, k₃, k₃] 1,
    tracedRow a [] [k₁, k₁] 2, tracedRow b [] [] 3]

#guard observes tracedRows 90 13 (by decide) (.rejected 7 6)
#guard observes tracedRows 91 13 (by decide) .accepted
#guard observes tracedRows 92 13 (by decide) .accepted
#guard observes tracedRows 13999 2000 (by decide) (.rejected 7 6)
#guard observes tracedRows 14000 2000 (by decide) .accepted
#guard observes tracedRows (7 * 2^140) (2^140) (by decide) .accepted
#guard observes tracedRows (7 * 2^140 - 1) (2^140) (by decide) (.rejected 7 6)
#guard observes #[] 3 13 (by decide) .accepted

end STFSpec.Conformance
