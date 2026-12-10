/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Vm.Core

/-!
# Nominal VM fault facade clients

Library `EthConformance`: private exact-type, exhaustive elimination, injectivity,
disjointness and complete-value controls through the public Core facade.
No opcode, tracker, runner or guest action is executed by these clients.
Spec guidance: `STFSpec/informal/modules/EthVmCore.md` §§3/4/5/7.
-/

namespace STFSpec.Conformance.Vm.Core.VmFaultCallerProofs

open STFSpec.Base STFSpec.State STFSpec.Vm.Core

universe u

private def blobSite : OverflowSite := OverflowSite.blobBaseFee
private def refundSite : OverflowSite := OverflowSite.refundCounter
private def gasPriceSite : OverflowSite := OverflowSite.gasPrice
private def baseFeeSite : OverflowSite := OverflowSite.baseFee
private def pcSite : OverflowSite := OverflowSite.pc
private def gasLeftSite : OverflowSite := OverflowSite.gasLeft
private def blockNumberSite : OverflowSite := OverflowSite.blockNumber
private def blockGasLimitSite : OverflowSite := OverflowSite.blockGasLimit
private def stateConstructor : StateError → VmFault := VmFault.state
private def ancestorConstructor : Nat → VmFault := VmFault.ancestorHashUnavailable
private def overflowConstructor : OverflowSite → VmFault := VmFault.u256Overflow
private def authorizationInCreationConstructor : VmFault := VmFault.authorizationInCreation
private def blobBaseFeeDenominatorZeroConstructor : VmFault := VmFault.blobBaseFeeDenominatorZero

private def eliminateSite {P : OverflowSite → Sort u}
    (blob : P .blobBaseFee) (refund : P .refundCounter) (gasPrice : P .gasPrice) (baseFee : P .baseFee)
    (pc : P .pc) (gasLeft : P .gasLeft) (blockNumber : P .blockNumber)
    (blockGasLimit : P .blockGasLimit) (site : OverflowSite) : P site :=
  match site with
  | .blobBaseFee => blob
  | .refundCounter => refund
  | .gasPrice => gasPrice
  | .baseFee => baseFee
  | .pc => pc
  | .gasLeft => gasLeft
  | .blockNumber => blockNumber
  | .blockGasLimit => blockGasLimit

private def eliminateFault {P : VmFault → Sort u}
    (state : ∀ e, P (.state e)) (ancestor : ∀ offset, P (.ancestorHashUnavailable offset))
    (overflow : ∀ site, P (.u256Overflow site))
    (authorization : P .authorizationInCreation) (zeroDenominator : P .blobBaseFeeDenominatorZero)
    (fault : VmFault) : P fault :=
  match fault with
  | .state e => state e
  | .ancestorHashUnavailable offset => ancestor offset
  | .u256Overflow site => overflow site
  | .authorizationInCreation => authorization
  | .blobBaseFeeDenominatorZero => zeroDenominator

private def reconstruct : VmFault → VmFault
  | .state e => .state e
  | .ancestorHashUnavailable offset => .ancestorHashUnavailable offset
  | .u256Overflow site => .u256Overflow site
  | .authorizationInCreation => .authorizationInCreation
  | .blobBaseFeeDenominatorZero => .blobBaseFeeDenominatorZero

private theorem reconstruct_eq (fault : VmFault) : reconstruct fault = fault := by
  cases fault <;> rfl

private theorem state_injective (a b : StateError) (h : VmFault.state a = .state b) :
    a = b := by
  cases h
  rfl

private theorem ancestor_injective (a b : Nat)
    (h : VmFault.ancestorHashUnavailable a = .ancestorHashUnavailable b) : a = b := by
  cases h
  rfl

private theorem overflow_injective (a b : OverflowSite)
    (h : VmFault.u256Overflow a = .u256Overflow b) : a = b := by
  cases h
  rfl

private theorem sites_distinct : OverflowSite.blobBaseFee ≠ .refundCounter := by
  intro h
  cases h

private theorem fee_sites_distinct : OverflowSite.gasPrice ≠ .baseFee := by
  intro h
  cases h

private theorem machine_sites_distinct : OverflowSite.pc ≠ .gasLeft := by
  intro h
  cases h

private theorem block_sites_distinct : OverflowSite.blockNumber ≠ .blockGasLimit := by
  intro h
  cases h

private theorem tags_distinct (e : StateError) (offset : Nat) (site : OverflowSite) :
    VmFault.state e ≠ .ancestorHashUnavailable offset ∧
    VmFault.state e ≠ .u256Overflow site ∧
    VmFault.ancestorHashUnavailable offset ≠ .u256Overflow site := by
  exact ⟨VmFault.noConfusion, VmFault.noConfusion, VmFault.noConfusion⟩

private theorem authorization_tag_distinct (e : StateError) (offset : Nat) (site : OverflowSite) :
    VmFault.authorizationInCreation ≠ .state e ∧
    VmFault.authorizationInCreation ≠ .ancestorHashUnavailable offset ∧
    VmFault.authorizationInCreation ≠ .u256Overflow site := by
  exact ⟨VmFault.noConfusion, VmFault.noConfusion, VmFault.noConfusion⟩

private theorem zero_denominator_tag_distinct (e : StateError) (offset : Nat) (site : OverflowSite) :
    VmFault.blobBaseFeeDenominatorZero ≠ .state e ∧
    VmFault.blobBaseFeeDenominatorZero ≠ .ancestorHashUnavailable offset ∧
    VmFault.blobBaseFeeDenominatorZero ≠ .u256Overflow site ∧
    VmFault.blobBaseFeeDenominatorZero ≠ .authorizationInCreation := by
  exact ⟨VmFault.noConfusion, VmFault.noConfusion, VmFault.noConfusion, VmFault.noConfusion⟩

-- Complete observations retain every outer/nested tag and every hash byte.
private def witnessValue : WitnessError → Nat × Nat × List Nat
  | .missing (.node h) => (0, 0, h.toBytes.toList.map UInt8.toNat)
  | .missing (.code h) => (0, 1, h.toBytes.toList.map UInt8.toNat)
  | .missing .leaf => (0, 2, [])
  | .malformed (.node h) => (1, 0, h.toBytes.toList.map UInt8.toNat)
  | .malformed (.code h) => (1, 1, h.toBytes.toList.map UInt8.toNat)
  | .malformed .leaf => (1, 2, [])
  | .unresolved h => (2, 3, h.toBytes.toList.map UInt8.toNat)

private def stateValue : StateError → Nat × Option (Nat × Nat × List Nat)
  | .witness e => (0, some (witnessValue e))
  | .balanceUnderflow => (1, none)
  | .balanceOverflow => (2, none)
  | .storageOnMissingAccount => (3, none)

private def siteValue : OverflowSite → Nat
  | .blobBaseFee => 0
  | .refundCounter => 1
  | .gasPrice => 2
  | .baseFee => 3
  | .pc => 4
  | .gasLeft => 5
  | .blockNumber => 6
  | .blockGasLimit => 7

private def observe : VmFault →
    Sum (Nat × Option (Nat × Nat × List Nat)) (Sum Nat (Sum Nat Bool))
  | .state e => .inl (stateValue e)
  | .ancestorHashUnavailable offset => .inr (.inl offset)
  | .u256Overflow site => .inr (.inr (.inl (siteValue site)))
  | .authorizationInCreation => .inr (.inr (.inr false))
  | .blobBaseFeeDenominatorZero => .inr (.inr (.inr true))

private def payloadHash (bytes : List Nat) : Hash32 :=
  Hash32.ofBytes32 (FixedBytes.ofNat (bytes.foldl (fun acc byte ↦ 256 * acc + byte) 0))

private def hashCases : List (List Nat) :=
  [List.replicate 32 0, List.replicate 32 255,
   (List.range 32).map (fun i ↦ (i * 37 + 129) % 256)] ++
  (List.range 32).flatMap (fun pos ↦
    [(List.range 32).map (fun i ↦ if i == pos then 255 else 0),
     (List.range 32).map (fun i ↦ if i == pos then 0 else 255)])

private def payloadControls (bytes : List Nat) : Bool :=
  let h := payloadHash bytes
  let cases : List (StateError × (Nat × Option (Nat × Nat × List Nat))) :=
    [(.witness (.missing (.node h)), (0, some (0, 0, bytes))),
     (.witness (.missing (.code h)), (0, some (0, 1, bytes))),
     (.witness (.malformed (.node h)), (0, some (1, 0, bytes))),
     (.witness (.malformed (.code h)), (0, some (1, 1, bytes))),
     (.witness (.unresolved h), (0, some (2, 3, bytes)))]
  cases.all (fun (e, expected) ↦ observe (stateConstructor e) == .inl expected)

#guard hashCases.length == 67
#guard hashCases.all payloadControls
#guard observe (stateConstructor .balanceUnderflow) == .inl (1, none)
#guard observe (stateConstructor .balanceOverflow) == .inl (2, none)
#guard observe (stateConstructor .storageOnMissingAccount) == .inl (3, none)
#guard observe (stateConstructor (.witness (.missing .leaf))) == .inl (0, some (0, 2, []))
#guard observe (stateConstructor (.witness (.malformed .leaf))) == .inl (0, some (1, 2, []))
#guard observe (overflowConstructor blobSite) == .inr (.inr (.inl 0))
#guard observe (overflowConstructor refundSite) == .inr (.inr (.inl 1))
#guard observe (overflowConstructor gasPriceSite) == .inr (.inr (.inl 2))
#guard observe (overflowConstructor baseFeeSite) == .inr (.inr (.inl 3))
#guard observe (overflowConstructor pcSite) == .inr (.inr (.inl 4))
#guard observe (overflowConstructor gasLeftSite) == .inr (.inr (.inl 5))
#guard observe (overflowConstructor blockNumberSite) == .inr (.inr (.inl 6))
#guard observe (overflowConstructor blockGasLimitSite) == .inr (.inr (.inl 7))
#guard observe authorizationInCreationConstructor == .inr (.inr (.inr false))
#guard observe blobBaseFeeDenominatorZeroConstructor == .inr (.inr (.inr true))
#guard ([0, 1, 255, 256, 257, 2^64, 2^256, 2^4096] : List Nat).all
  (fun offset ↦ observe (ancestorConstructor offset) == .inr (.inl offset))

end STFSpec.Conformance.Vm.Core.VmFaultCallerProofs
