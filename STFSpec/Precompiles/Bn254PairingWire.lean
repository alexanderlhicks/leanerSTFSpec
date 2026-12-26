/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import Init.Data.List.FinRange
import STFSpec.Base.IntegerBytes
import STFSpec.Vm.Core.Config
import STFSpec.Vm.Core.GasMeter
import STFSpec.Vm.Core.Precompile

/-!
# BN254 pairing wire and charge

Library `EthPrecompiles`. Charge for the raw input, check its width, and expose
its packed point pairs and the final Boolean result word. The private pair loop
uses supplied point and pairing operations in the pinned source order.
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

/-! ## Ordered pairing fold -/

/-- The number of complete 192-byte pairs in an admitted input. -/
private abbrev count (input : Admitted) := input.val.size / 192

/-- The supplied operations of the pair loop. They are the G1 and G2 point readers, the two
subgroup predicates, the accumulator identity, the multiplication by one pair contribution and
the final identity predicate. -/
private structure Providers (ε P Q Product : Type) where
  decodeG1 : WireField 64 → Except ε P
  decodeG2 : WireField 128 → Except ε Q
  subgroupG1 : P → Bool
  subgroupG2 : Q → Bool
  one : Product
  accumulate : Product → Q → P → Product
  equalsOne : Product → Bool

/-- One stage of a pair check. The constructors follow the order in which the pinned source
reaches the stages. -/
private inductive Stage where
  | g1
  | g2
  | subgroupG1
  | subgroupG2
  | pairing

/-- Decidable equality on stages, so that the controls can compare visited prefixes. -/
private local instance : DecidableEq Stage := fun left right ↦ by
  cases left <;> cases right
  all_goals first | exact isTrue rfl | exact isFalse (fun same ↦ nomatch same)

/-- A visited stage together with the index of its pair. -/
private abbrev Visit := Nat × Stage

/-- A pair-loop result: a value or an exceptional halt. -/
private abbrev Read (α : Type) := Except ExceptionalHalt α

/-- A pair-loop result together with the visited stages in order. -/
private abbrev Checked (α : Type) := Read α × List Visit

/-- Decode G1 and G2, check both subgroups, then multiply the pair contribution.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:220–232`. -/
private def step {ε P Q Product : Type} (p : Providers ε P Q Product) (product : Product)
    (pair : PairFields) : Read Product :=
  match p.decodeG1 pair.g1 with
  | .error _ => .error .outOfGas
  | .ok point₁ =>
    match p.decodeG2 pair.g2 with
    | .error _ => .error .outOfGas
    | .ok point₂ =>
      if p.subgroupG1 point₁ then
        if p.subgroupG2 point₂ then .ok (p.accumulate product point₂ point₁)
        else .error .outOfGas
      else .error .outOfGas

/-- `step` for pair index `i` that also records the stages it reaches. A failure records the
failed stage last, and a success records all five stages. -/
private def observedStep {ε P Q Product : Type} (p : Providers ε P Q Product) (product : Product)
    (pair : PairFields) (i : Nat) : Checked Product :=
  match p.decodeG1 pair.g1 with
  | .error _ => (.error .outOfGas, [(i, .g1)])
  | .ok point₁ =>
    match p.decodeG2 pair.g2 with
    | .error _ => (.error .outOfGas, [(i, .g1), (i, .g2)])
    | .ok point₂ =>
      if p.subgroupG1 point₁ then
        if p.subgroupG2 point₂ then
          (.ok (p.accumulate product point₂ point₁),
            [(i, .g1), (i, .g2), (i, .subgroupG1), (i, .subgroupG2), (i, .pairing)])
        else (.error .outOfGas, [(i, .g1), (i, .g2), (i, .subgroupG1), (i, .subgroupG2)])
      else (.error .outOfGas, [(i, .g1), (i, .g2), (i, .subgroupG1)])

/-- Without its visited stages, `observedStep` is `step`. -/
private theorem stepErases {ε P Q Product : Type} (p : Providers ε P Q Product) (product : Product)
    (pair : PairFields) (i : Nat) : (observedStep p product pair i).1 = step p product pair := by
  cases first : p.decodeG1 pair.g1 with
  | error problem => simp only [observedStep, step, first]
  | ok point₁ =>
    cases second : p.decodeG2 pair.g2 with
    | error problem => simp only [observedStep, step, first, second]
    | ok point₂ =>
      simp only [observedStep, step, first, second]
      cases p.subgroupG1 point₁ with
      | false => rfl
      | true => cases p.subgroupG2 point₂ <;> rfl

/-- Run `observedStep` over the given pair indices from `init`. The fold stops at the first
failure and concatenates the stages that each reached pair visits. -/
private def observedFold {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted) :
    List (Fin (count input)) → Product → Checked Product
  | [], init => (.ok init, [])
  | i :: later, init =>
    match observedStep p init (pairFields input i) i.val with
    | (.error failure, reached) => (.error failure, reached)
    | (.ok next, reached) =>
      let (reply, rest) := observedFold p input later next
      (reply, reached ++ rest)

/-- Without its visited stages, `observedFold` is the monadic left fold of `step` over the same
indices. -/
private theorem observedFoldErases {ε P Q Product : Type} (p : Providers ε P Q Product)
    (input : Admitted) (indices : List (Fin (count input))) (init : Product) :
    (observedFold p input indices init).1 =
      indices.foldlM (fun product i ↦ step p product (pairFields input i)) init := by
  induction indices generalizing init with
  | nil => rfl
  | cons i later ih =>
    simp only [observedFold, List.foldlM_cons, ← stepErases p init (pairFields input i) i.val]
    generalize observedStep p init (pairFields input i) i.val = observed
    obtain ⟨error | product, events⟩ := observed
    · rfl
    · exact ih product

/-- The fold over `prior ++ later` folds `prior` first. A failure in `prior` is the result.
Otherwise the fold continues over `later` from the reached product and appends its stages. -/
private theorem observedFoldAppend {ε P Q Product : Type} (p : Providers ε P Q Product)
    (input : Admitted) (prior later : List (Fin (count input))) (init : Product) :
    observedFold p input (prior ++ later) init =
      match observedFold p input prior init with
      | (.error failure, atFailure) => (.error failure, atFailure)
      | (.ok product, reached) =>
        let (reply, rest) := observedFold p input later product
        (reply, reached ++ rest) := by
  induction prior generalizing init with
  | nil =>
    simp only [List.nil_append, observedFold]
  | cons i prior ih =>
    simp only [List.cons_append, observedFold]
    generalize observedStep p init (pairFields input i) i.val = observed
    obtain ⟨error | product, reached⟩ := observed
    · rfl
    · dsimp only
      rw [ih product]
      cases observedFold p input prior product with
      | mk reply priorTrace =>
        cases reply with
        | error failure => rfl
        | ok value =>
          cases observedFold p input later value
          simp only [List.append_assoc]

/-- Suppose that the fold over `prior` reaches `product` and that pair `i` then fails. Then the
fold over `prior ++ i :: later` returns that failure. Its visited stages are those of `prior`
followed by those of pair `i`, and no pair of `later` is visited. -/
private theorem firstPairFailure {ε P Q Product : Type} (p : Providers ε P Q Product)
    (input : Admitted) (prior later : List (Fin (count input))) (i : Fin (count input))
    (init product : Product) (failure : ExceptionalHalt) (earlierEvents events : List Visit)
    (reached : observedFold p input prior init = (.ok product, earlierEvents))
    (failed : observedStep p product (pairFields input i) i.val = (.error failure, events)) :
    observedFold p input (prior ++ i :: later) init =
      (.error failure, earlierEvents ++ events) := by
  rw [observedFoldAppend, reached]
  simp only [observedFold, failed]

/-- Check every admitted pair in index order, starting from the accumulator identity. -/
private def foldPairs {ε P Q Product : Type} (p : Providers ε P Q Product) (input : Admitted) :
    Read Product :=
  Fin.foldlM (count input) (fun product i ↦ step p product (pairFields input i)) p.one

/-- Without its visited stages, the observed fold over all pair indices is `foldPairs`. -/
private theorem foldPairsModel {ε P Q Product : Type} (p : Providers ε P Q Product)
    (input : Admitted) :
    (observedFold p input (List.finRange (count input)) p.one).1 = foldPairs p input := by
  rw [foldPairs, Fin.foldlM_eq_foldlM_finRange]
  exact observedFoldErases p input _ _

/-- Map a pair-loop result to a precompile result. A halt passes through. A product gives the
paid meter and the Boolean word of `isOne`. -/
private def complete {Product : Type} (paid : GasMeter) (isOne : Product → Bool) :
    Read Product → PrecompileResult
  | .error failure => .halt failure
  | .ok product => .ok paid (pairingOutput (isOne product))

/-- The pairing check with supplied providers. Charge for and admit the input. With no pairs,
return the paid one word. Otherwise fold every pair and encode whether the product is one.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/alt_bn128.py:206–237`. -/
private def route {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (data : Bytes) (entry : GasMeter) : PrecompileResult :=
  match prepare cfg data entry with
  | .error failure => .halt failure
  | .ok (paid, input) =>
    if count input = 0 then .ok paid (pairingOutput true)
    else complete paid p.equalsOne (foldPairs p input)

/-- `route` that also returns the stages that the pair fold visits. A rejected input and an
input with no pairs visit no stage. -/
private def observedRoute {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (data : Bytes) (entry : GasMeter) : PrecompileResult × List Visit :=
  match prepare cfg data entry with
  | .error failure => (.halt failure, [])
  | .ok (paid, input) =>
    if count input = 0 then (.ok paid (pairingOutput true), [])
    else
      let (reply, visits) := observedFold p input (List.finRange (count input)) p.one
      (complete paid p.equalsOne reply, visits)

/-- Without its visited stages, `observedRoute` is `route`. -/
private theorem routeRefinesOrdered {ε P Q Product : Type} (p : Providers ε P Q Product)
    (cfg : VmConfig) (data : Bytes) (entry : GasMeter) :
    (observedRoute p cfg data entry).1 = route p cfg data entry := by
  cases admitted : prepare cfg data entry with
  | error failure => simp only [observedRoute, route, admitted]
  | ok returned =>
    obtain ⟨paid, input⟩ := returned
    simp only [observedRoute, route, admitted]
    split
    · rfl
    · change complete paid p.equalsOne
          (observedFold p input (List.finRange (count input)) p.one).1 = _
      rw [foldPairsModel]

/-- The quote for an empty input is the base price. -/
private theorem quoteEmpty (base perPoint : Nat) :
    quote base perPoint Bytes.empty.size = base := by
  change perPoint * 0 + base = base
  simp only [Nat.mul_zero, Nat.zero_add]

/-- For any providers and at least the base price, the empty input returns the one word. It
debits only the base price from the meter and visits no stage. -/
private theorem routeEmpty {ε P Q Product : Type} (p : Providers ε P Q Product) (cfg : VmConfig)
    (entry : GasMeter) (paid : cfg.costs.precompileEcPairingBase ≤ entry.gasLeft) :
    observedRoute p cfg Bytes.empty entry =
      (.ok { entry with gasLeft := entry.gasLeft - cfg.costs.precompileEcPairingBase }
        (pairingOutput true), []) := by
  let price :=
    quote cfg.costs.precompileEcPairingBase cfg.costs.precompileEcPairingPerPoint Bytes.empty.size
  have enough : price ≤ entry.gasLeft := by simpa only [price, quoteEmpty] using paid
  let admissible : Admitted := ⟨Bytes.empty, by decide⟩
  have admitted : prepare cfg Bytes.empty entry =
      .ok ({ entry with gasLeft := entry.gasLeft - price }, admissible) :=
    preparePaid _ _ _ _ enough (by decide)
  have zero : count admissible = 0 := by
    change Bytes.empty.size / 192 = 0
    rw [Bytes.size_empty, Nat.zero_div]
  simp only [observedRoute, admitted, zero, ite_true, price, quoteEmpty]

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

/-- Control helper: test providers whose readers return the first byte of each field and whose
accumulator lists each pair as its G1 and G2 bytes. With `rejectSecond`, the G2 reader rejects a
field that starts with 191. -/
private def testPoint (rejectSecond : Bool) :
    Providers Unit UInt8 UInt8 (List (UInt8 × UInt8)) where
  decodeG1 field := .ok (field.val.toList.headD 0)
  decodeG2 field :=
    let byte := field.val.toList.headD 0
    if rejectSecond && byte == 191 then .error () else .ok byte
  subgroupG1 := fun _ ↦ true
  subgroupG2 := fun _ ↦ true
  one := []
  accumulate points q p := points ++ [(p, q)]
  equalsOne := fun _ ↦ true

#guard
  let input : Admitted := ⟨sentinel, by rw [sentinel_size] <;> decide⟩
  match foldPairs (testPoint false) input with
  | .ok points => points == [(0, 64), (255, 191)]
  | .error _ => false

#guard
  let input : Admitted := ⟨sentinel, by rw [sentinel_size] <;> decide⟩
  let (result, visits) := observedFold (testPoint true) input (List.finRange (count input)) []
  match result with
  | .error .outOfGas => decide (visits =
      [(0, .g1), (0, .g2), (0, .subgroupG1), (0, .subgroupG2), (0, .pairing), (1, .g1), (1, .g2)])
  | _ => false

end STFSpec.Precompiles.Bn254PairingWire
