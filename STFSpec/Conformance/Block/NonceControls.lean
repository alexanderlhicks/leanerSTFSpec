/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Transaction nonce checks

Library `EthConformance`. Private facade clients cover the three complete results
and all five nonce carriers. Interpreted controls include carrier limits and a
sender nonce wider than either carrier.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–4 and 7.
-/

namespace STFSpec.Conformance.Block.NonceControls

open STFSpec.Base STFSpec.Block

private def transactionNonce : Transaction → Nat
  | .legacy tx => U256.toNat tx.nonce
  | .accessList tx => U256.toNat tx.nonce
  | .feeMarket tx => U256.toNat tx.nonce
  | .blob tx => U256.toNat tx.nonce
  | .setCode tx => U64.toNat tx.nonce

private theorem checkNonce_eq (tx : Transaction) (sender : Nat) :
    checkNonce tx sender =
      if transactionNonce tx < sender then .error (.nonceMismatch true)
      else if sender < transactionNonce tx then .error (.nonceMismatch false)
      else .ok () := by
  cases tx <;> rfl

private theorem checkNonce_low (tx : Transaction) (sender : Nat)
    (low : transactionNonce tx < sender) :
    checkNonce tx sender = .error (.nonceMismatch true) := by
  simp [checkNonce_eq, low]

private theorem checkNonce_high (tx : Transaction) (sender : Nat)
    (high : sender < transactionNonce tx) :
    checkNonce tx sender = .error (.nonceMismatch false) := by
  simp [checkNonce_eq, high, Nat.not_lt_of_ge (Nat.le_of_lt high)]

private theorem checkNonce_equal (tx : Transaction) :
    checkNonce tx (transactionNonce tx) = .ok () := by
  simp [checkNonce_eq]

private def resultTag : Except TxError Unit → Option (Option Bool)
  | .ok () => some none
  | .error (.nonceMismatch tooLow) => some (some tooLow)
  | .error _ => none

private def address : Address := Address.ofNat 19
private def data : Bytes := Bytes.ofList [5, 0]

private def legacy (nonce : Nat) : Transaction :=
  .legacy ⟨U256.ofNat nonce, 59, 23, some address, U256.ofNat 29, data, U256.ofNat 27,
    U256.ofNat 31, U256.ofNat 37⟩

private def accessList (nonce : Nat) : Transaction :=
  .accessList ⟨U64.ofNat 41, U256.ofNat nonce, 61, 23, some address, U256.ofNat 29, data,
    #[], U256.ofNat 1, U256.ofNat 31, U256.ofNat 37⟩

private def feeMarket (nonce : Nat) : Transaction :=
  .feeMarket ⟨U64.ofNat 41, U256.ofNat nonce, 43, 47, 23, some address, U256.ofNat 29, data,
    #[], U256.ofNat 1, U256.ofNat 31, U256.ofNat 37⟩

private def blob (nonce : Nat) : Transaction :=
  .blob ⟨U64.ofNat 41, U256.ofNat nonce, 43, 47, 23, address, U256.ofNat 29, data,
    #[], U256.ofNat 67, #[], U256.ofNat 1, U256.ofNat 31, U256.ofNat 37⟩

private def setCode (nonce : Nat) : Transaction :=
  .setCode ⟨U64.ofNat 41, U64.ofNat nonce, 43, 47, 23, address, U256.ofNat 29, data,
    #[], #[], U256.ofNat 1, U256.ofNat 31, U256.ofNat 37⟩

private def checkCases (makeTx : Nat → Transaction) (width : Nat) : Bool :=
  let largeSender := 2 ^ 300 + 73
  let check (nonce : Nat) (cases : List (Nat × Option Bool)) :=
    cases.all fun (sender, expected) =>
      resultTag (checkNonce (makeTx nonce) sender) == some expected
  let checkPositive (nonce : Nat) :=
    check nonce [(nonce, none), (nonce + 1, some true), (largeSender, some true),
      (nonce - 1, some false)]
  check 0 [(0, none), (1, some true), (largeSender, some true)] &&
    checkPositive 1 &&
    checkPositive (2 ^ (width - 1) + 17) &&
    checkPositive (2 ^ width - 1)

#guard checkCases legacy 256
#guard checkCases accessList 256
#guard checkCases feeMarket 256
#guard checkCases blob 256
#guard checkCases setCode 64

end STFSpec.Conformance.Block.NonceControls
