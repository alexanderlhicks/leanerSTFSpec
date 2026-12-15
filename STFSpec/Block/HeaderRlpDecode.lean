/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.HeaderRlp
import STFSpec.Codec.RlpAddress
import STFSpec.Codec.RlpFixedBytes
import STFSpec.Codec.RlpHash32
import STFSpec.Codec.RlpNarrowUnsigned
import STFSpec.Codec.RlpU256

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Typed header RLP readers

Library `EthBlock`. Check the complete record arity before reading typed
fields, and reuse the previous-fork field prefix for Amsterdam. The named
dictionaries preserve the current Codec diagnostics.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` R-HDR and §§5 and 7 (Q141).
Reference: pinned `ethereum_rlp/rlp.py:217–229`, Amsterdam `blocks.py:72–270`,
and `src/ethereum/forks/bpo5/blocks.py:71–247`.
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Codec

private def readData (x : RlpItem) : Except RlpError Bytes :=
  (Rlp.toBytes x).map Bytes.ofByteArray

private def headerField {n : Nat} (fields : Vector RlpItem n) (fit : 21 ≤ n)
    (index : Fin 21) : RlpItem := fields[(Fin.castLE fit index).val]

private def readPrefix {n : Nat} (fields : Vector RlpItem n) (fit : 21 ≤ n) : Except RlpError PrevHeader := do
    let parentHash ← RlpDecode.ofRlp (headerField fields fit 0)
    let ommersHash ← RlpDecode.ofRlp (headerField fields fit 1)
    let coinbase ← RlpDecode.ofRlp (headerField fields fit 2)
    let stateRoot ← RlpDecode.ofRlp (headerField fields fit 3)
    let transactionsRoot ← RlpDecode.ofRlp (headerField fields fit 4)
    let receiptRoot ← RlpDecode.ofRlp (headerField fields fit 5)
    let bloom ← RlpDecode.ofRlp (headerField fields fit 6)
    let difficulty ← RlpDecode.ofRlp (headerField fields fit 7)
    let number ← RlpDecode.ofRlp (headerField fields fit 8)
    let gasLimit ← RlpDecode.ofRlp (headerField fields fit 9)
    let gasUsed ← RlpDecode.ofRlp (headerField fields fit 10)
    let timestamp ← RlpDecode.ofRlp (headerField fields fit 11)
    let extraData ← readData (headerField fields fit 12)
    let prevRandao ← RlpDecode.ofRlp (headerField fields fit 13)
    let nonce ← RlpDecode.ofRlp (headerField fields fit 14)
    let baseFeePerGas ← RlpDecode.ofRlp (headerField fields fit 15)
    let withdrawalsRoot ← RlpDecode.ofRlp (headerField fields fit 16)
    let blobGasUsed ← RlpDecode.ofRlp (headerField fields fit 17)
    let excessBlobGas ← RlpDecode.ofRlp (headerField fields fit 18)
    let parentBeaconBlockRoot ← RlpDecode.ofRlp (headerField fields fit 19)
    let requestsHash ← RlpDecode.ofRlp (headerField fields fit 20)
    return {
      parentHash
      ommersHash
      coinbase
      stateRoot
      transactionsRoot
      receiptRoot
      bloom
      difficulty
      number
      gasLimit
      gasUsed
      timestamp
      extraData
      prevRandao
      nonce
      baseFeePerGas
      withdrawalsRoot
      blobGasUsed
      excessBlobGas
      parentBeaconBlockRoot
      requestsHash }

private def readVectorAmsterdam (fields : Vector RlpItem 23) : Except RlpError Header := do
    let old ← readPrefix fields (by decide)
    let blockAccessListHash ← RlpDecode.ofRlp fields[21]
    let slotNumber ← RlpDecode.ofRlp fields[22]
    return {
      parentHash := old.parentHash
      ommersHash := old.ommersHash
      coinbase := old.coinbase
      stateRoot := old.stateRoot
      transactionsRoot := old.transactionsRoot
      receiptRoot := old.receiptRoot
      bloom := old.bloom
      difficulty := old.difficulty
      number := old.number
      gasLimit := old.gasLimit
      gasUsed := old.gasUsed
      timestamp := old.timestamp
      extraData := old.extraData
      prevRandao := old.prevRandao
      nonce := old.nonce
      baseFeePerGas := old.baseFeePerGas
      withdrawalsRoot := old.withdrawalsRoot
      blobGasUsed := old.blobGasUsed
      excessBlobGas := old.excessBlobGas
      parentBeaconBlockRoot := old.parentBeaconBlockRoot
      requestsHash := old.requestsHash
      blockAccessListHash
      slotNumber }

private def previousFromFields (item : RlpItem) : Except RlpError PrevHeader := do
  let fields ← Rlp.toFields 21 item
  readPrefix fields (Nat.le_refl _)

private def amsterdamFromFields (item : RlpItem) : Except RlpError Header := do
  let fields ← Rlp.toFields 23 item
  readVectorAmsterdam fields

/-- Select the Amsterdam RLP reader without registering a global instance. -/
@[instance_reducible] def Header.rlpDecode : RlpDecode Header :=
  ⟨amsterdamFromFields⟩

/-- Select the BPO5 RLP reader without registering a global instance. -/
@[instance_reducible] def PrevHeader.rlpDecode : RlpDecode PrevHeader :=
  ⟨previousFromFields⟩

/- The list specifications and their helpers are used only by the graph proof. -/
private noncomputable def readPrevious : RlpItem → Except RlpError PrevHeader
  | .list [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10,
      x11, x12, x13, x14, x15, x16, x17, x18, x19, x20] => do
    let parentHash ← RlpDecode.ofRlp x0
    let ommersHash ← RlpDecode.ofRlp x1
    let coinbase ← RlpDecode.ofRlp x2
    let stateRoot ← RlpDecode.ofRlp x3
    let transactionsRoot ← RlpDecode.ofRlp x4
    let receiptRoot ← RlpDecode.ofRlp x5
    let bloom ← RlpDecode.ofRlp x6
    let difficulty ← RlpDecode.ofRlp x7
    let number ← RlpDecode.ofRlp x8
    let gasLimit ← RlpDecode.ofRlp x9
    let gasUsed ← RlpDecode.ofRlp x10
    let timestamp ← RlpDecode.ofRlp x11
    let extraData ← readData x12
    let prevRandao ← RlpDecode.ofRlp x13
    let nonce ← RlpDecode.ofRlp x14
    let baseFeePerGas ← RlpDecode.ofRlp x15
    let withdrawalsRoot ← RlpDecode.ofRlp x16
    let blobGasUsed ← RlpDecode.ofRlp x17
    let excessBlobGas ← RlpDecode.ofRlp x18
    let parentBeaconBlockRoot ← RlpDecode.ofRlp x19
    let requestsHash ← RlpDecode.ofRlp x20
    return {
      parentHash
      ommersHash
      coinbase
      stateRoot
      transactionsRoot
      receiptRoot
      bloom
      difficulty
      number
      gasLimit
      gasUsed
      timestamp
      extraData
      prevRandao
      nonce
      baseFeePerGas
      withdrawalsRoot
      blobGasUsed
      excessBlobGas
      parentBeaconBlockRoot
      requestsHash }
  | _ => .error (.shape "previous header fields")

private noncomputable def readAmsterdam : RlpItem → Except RlpError Header
  | .list [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10,
      x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, bal, slot] => do
    let old ← readPrevious (.list [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10,
      x11, x12, x13, x14, x15, x16, x17, x18, x19, x20])
    let blockAccessListHash ← RlpDecode.ofRlp bal
    let slotNumber ← RlpDecode.ofRlp slot
    return {
      parentHash := old.parentHash
      ommersHash := old.ommersHash
      coinbase := old.coinbase
      stateRoot := old.stateRoot
      transactionsRoot := old.transactionsRoot
      receiptRoot := old.receiptRoot
      bloom := old.bloom
      difficulty := old.difficulty
      number := old.number
      gasLimit := old.gasLimit
      gasUsed := old.gasUsed
      timestamp := old.timestamp
      extraData := old.extraData
      prevRandao := old.prevRandao
      nonce := old.nonce
      baseFeePerGas := old.baseFeePerGas
      withdrawalsRoot := old.withdrawalsRoot
      blobGasUsed := old.blobGasUsed
      excessBlobGas := old.excessBlobGas
      parentBeaconBlockRoot := old.parentBeaconBlockRoot
      requestsHash := old.requestsHash
      blockAccessListHash
      slotNumber }
  | _ => .error (.shape "Amsterdam header fields")

private theorem okBind {α β : Type} (action : Except RlpError α)
    (next : α → Except RlpError β) (target : β) :
    (action >>= next) = .ok target ↔ ∃ middle, action = .ok middle ∧ next middle = .ok target := by
  cases action <;> simp [bind, Except.bind]

private theorem mapOk {α β : Type} (action : Except RlpError α) (next : α → β) (target : β) :
    action.map next = .ok target ↔ ∃ middle, action = .ok middle ∧ next middle = target := by
  cases action <;> simp [Except.map]

private theorem fixedItem {width : Nat} (item : RlpItem) (value : FixedBytes width)
    (observed : RlpDecode.ofRlp item = .ok value) : item = .bytes value.toBytes.toByteArray :=
  (Rlp.toFixed_eq_ok_item_iff width item value).mp observed

private theorem hashItem (item : RlpItem) (value : Hash32)
    (observed : RlpDecode.ofRlp item = .ok value) : item = .bytes value.toBytes.toByteArray := by
  change (Rlp.toFixed 32 item).map Hash32.ofBytes32 = .ok value at observed
  obtain ⟨buffer, decoded, rfl⟩ := (mapOk _ _ _).mp observed
  exact (Rlp.toFixed_eq_ok_item_iff 32 item buffer).mp decoded

private theorem addressItem (item : RlpItem) (value : Address)
    (observed : RlpDecode.ofRlp item = .ok value) : item = .bytes value.toBytes.toByteArray := by
  change (Rlp.toBytes item).bind (fun bytes => (Address.ofBytes? (Bytes.ofByteArray bytes)).elim
    (.error (.shape "fixed bytes length")) Except.ok) = .ok value at observed
  cases leaf : Rlp.toBytes item with
  | error problem => simp [leaf, Except.bind] at observed
  | ok bytes =>
    simp only [leaf, Except.bind] at observed
    cases decoded : Address.ofBytes? (Bytes.ofByteArray bytes) with
    | none => simp [decoded, Option.elim] at observed
    | some address =>
      simp only [decoded, Option.elim, Except.ok.injEq] at observed
      subst address
      have raw := (Address.ofBytes?_eq_some_iff.mp decoded).2
      rw [(Rlp.toBytes_eq_ok_iff _ _).mp leaf, raw, Bytes.toByteArray_ofByteArray]

private theorem natItem (item : RlpItem) (value : Nat) (observed : RlpDecode.ofRlp item = .ok value) :
    item = Rlp.ofNat value := (Rlp.toNat_eq_ok_iff item value).mp observed

private theorem word64Item (item : RlpItem) (value : U64)
    (observed : RlpDecode.ofRlp item = .ok value) : item = Rlp.ofNat value.toNat := by
  change (Rlp.toNatBounded 8 item).map U64.ofNat = .ok value at observed
  obtain ⟨n, decoded, rfl⟩ := (mapOk _ _ _).mp observed
  obtain ⟨wire, width⟩ := (Rlp.toNatBounded_eq_ok_item_iff _ _ _).mp decoded
  rw [U64.toNat_ofNat_of_lt width]
  exact wire

private theorem word256Item (item : RlpItem) (value : U256)
    (observed : RlpDecode.ofRlp item = .ok value) : item = Rlp.ofNat value.toNat := by
  change (Rlp.toNatBounded 32 item).map U256.ofNat = .ok value at observed
  obtain ⟨n, decoded, rfl⟩ := (mapOk _ _ _).mp observed
  obtain ⟨wire, width⟩ := (Rlp.toNatBounded_eq_ok_item_iff _ _ _).mp decoded
  rw [U256.toNat_ofNat_of_lt width]
  exact wire

private theorem bytesItem (item : RlpItem) (value : Bytes) (observed : readData item = .ok value) :
    item = .bytes value.toByteArray := by
  unfold readData at observed
  obtain ⟨bytes, leaf, rfl⟩ := (mapOk _ _ _).mp observed
  exact (Rlp.toBytes_eq_ok_iff _ _).mp leaf

private theorem previousItem (item : RlpItem) (header : PrevHeader)
    (observed : readPrevious item = .ok header) : item = RlpEncode.toRlp header := by
  unfold readPrevious at observed
  split at observed
  · simp only [okBind, pure, Except.pure, Except.ok.injEq] at observed
    obtain ⟨_, parent, _, ommers, _, address, _, state, _, tx, _, receipt, _, bloom,
      _, difficulty, _, number, _, limit, _, used, _, time, _, extra, _, randao, _, nonce,
      _, fee, _, withdrawals, _, blob, _, excess, _, beacon, _, requests, rfl⟩ := observed
    rw [hashItem _ _ parent, hashItem _ _ ommers, addressItem _ _ address,
      hashItem _ _ state, hashItem _ _ tx, hashItem _ _ receipt, fixedItem _ _ bloom,
      natItem _ _ difficulty, natItem _ _ number, natItem _ _ limit, natItem _ _ used,
      word256Item _ _ time, bytesItem _ _ extra, fixedItem _ _ randao, fixedItem _ _ nonce,
      natItem _ _ fee, hashItem _ _ withdrawals, word64Item _ _ blob, word64Item _ _ excess,
      hashItem _ _ beacon, hashItem _ _ requests]
    rfl
  · cases observed

private noncomputable def appendItems (leadingFields : RlpItem) (bal slot : RlpItem) : RlpItem :=
  match leadingFields with
  | .list items => .list (items ++ [bal, slot])
  | .bytes _ => leadingFields

private theorem amsterdamItem (item : RlpItem) (header : Header)
    (observed : readAmsterdam item = .ok header) : item = RlpEncode.toRlp header := by
  unfold readAmsterdam at observed
  split at observed
  · rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
    simp only [okBind, pure, Except.pure, Except.ok.injEq] at observed
    obtain ⟨previous, prefixResult, newBal, bal, newSlot, slot, rfl⟩ := observed
    change appendItems (.list [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10,
      x11, x12, x13, x14, x15, x16, x17, x18, x19, x20]) x21 x22 =
        appendItems (RlpEncode.toRlp previous) (.bytes newBal.toBytes.toByteArray) (Rlp.ofNat newSlot.toNat)
    rw [previousItem _ _ prefixResult, hashItem _ _ bal, word64Item _ _ slot]
  · cases observed

private theorem fixedRound {width : Nat} (value : FixedBytes width) :
    RlpDecode.ofRlp (.bytes value.toBytes.toByteArray) = .ok value :=
  (Rlp.toFixed_eq_ok_item_iff width _ value).mpr rfl

private theorem hashRound (value : Hash32) :
    RlpDecode.ofRlp (.bytes value.toBytes.toByteArray) = .ok value := by
  have decoded := fixedRound value.toBytes32
  change Rlp.toFixed 32 (.bytes value.toBytes32.toBytes.toByteArray) = .ok value.toBytes32 at decoded
  change (Rlp.toFixed 32 (.bytes value.toBytes.toByteArray)).map Hash32.ofBytes32 = .ok value
  rw [← Hash32.toBytes_toBytes32, decoded]
  exact congrArg Except.ok (Hash32.ofBytes32_toBytes32 value)

private theorem addressRound (value : Address) :
    RlpDecode.ofRlp (.bytes value.toBytes.toByteArray) = .ok value := by
  simp only [RlpDecode.ofRlp, Rlp.toBytes, Except.bind, Bytes.ofByteArray_toByteArray,
    Address.ofBytes?_toBytes, Option.elim]

private theorem natRound (value : Nat) :
    RlpDecode.ofRlp (Rlp.ofNat value) = .ok value := Rlp.toNat_ofNat value

private theorem word64Round (value : U64) :
    RlpDecode.ofRlp (Rlp.ofNat value.toNat) = .ok value := by
  change (Rlp.toNatBounded 8 (Rlp.ofNat value.toNat)).map U64.ofNat = .ok value
  rw [(Rlp.toNatBounded_eq_ok_item_iff _ _ _).mpr ⟨rfl, U64.toNat_lt value⟩]
  exact congrArg Except.ok (U64.ofNat_toNat value)

private theorem word256Round (value : U256) :
    RlpDecode.ofRlp (Rlp.ofNat value.toNat) = .ok value := by
  change (Rlp.toNatBounded 32 (Rlp.ofNat value.toNat)).map U256.ofNat = .ok value
  rw [(Rlp.toNatBounded_eq_ok_item_iff _ _ _).mpr ⟨rfl, U256.toNat_lt value⟩]
  exact congrArg Except.ok (U256.ofNat_toNat value)

private theorem bytesRound (value : Bytes) :
    readData (.bytes value.toByteArray) = .ok value := by
  simp only [readData, Rlp.toBytes, Except.map, Bytes.ofByteArray_toByteArray]

private theorem previousRound (value : PrevHeader) :
    readPrevious (RlpEncode.toRlp value) = .ok value := by
  cases value
  simp only [RlpEncode.toRlp, readPrevious, hashRound, fixedRound, addressRound, natRound,
    word64Round, word256Round, bytesRound, bind, Except.bind, pure, Except.pure]

private noncomputable def asPrevious (value : Header) : PrevHeader :=
  ⟨value.parentHash, value.ommersHash, value.coinbase, value.stateRoot, value.transactionsRoot,
    value.receiptRoot, value.bloom, value.difficulty, value.number, value.gasLimit,
    value.gasUsed, value.timestamp, value.extraData, value.prevRandao, value.nonce,
    value.baseFeePerGas, value.withdrawalsRoot, value.blobGasUsed, value.excessBlobGas,
    value.parentBeaconBlockRoot, value.requestsHash⟩

private theorem readAmsterdam_appended (old : PrevHeader) (bal : Hash32) (slot : U64) :
    readAmsterdam (appendItems (RlpEncode.toRlp old) (.bytes bal.toBytes.toByteArray) (Rlp.ofNat slot.toNat)) =
      .ok ⟨old.parentHash, old.ommersHash, old.coinbase, old.stateRoot, old.transactionsRoot,
        old.receiptRoot, old.bloom, old.difficulty, old.number, old.gasLimit, old.gasUsed,
        old.timestamp, old.extraData, old.prevRandao, old.nonce, old.baseFeePerGas, old.withdrawalsRoot,
        old.blobGasUsed, old.excessBlobGas, old.parentBeaconBlockRoot, old.requestsHash, bal, slot⟩ := by
  have accepted := previousRound old
  simp only [RlpEncode.toRlp] at accepted
  simp only [appendItems, RlpEncode.toRlp, List.cons_append, List.nil_append, readAmsterdam, accepted,
    hashRound, word64Round, bind, Except.bind, pure, Except.pure]

set_option maxRecDepth 1024 in
private theorem amsterdamRound (value : Header) :
    readAmsterdam (RlpEncode.toRlp value) = .ok value := by
  change readAmsterdam (appendItems (RlpEncode.toRlp (asPrevious value))
    (.bytes value.blockAccessListHash.toBytes.toByteArray) (Rlp.ofNat value.slotNumber.toNat)) = .ok value
  rw [readAmsterdam_appended]
  cases value
  rfl

private theorem previousGraph (item : RlpItem) (value : PrevHeader) :
    readPrevious item = .ok value ↔ item = RlpEncode.toRlp value :=
  ⟨previousItem item value, fun same => same ▸ previousRound value⟩

private theorem amsterdamGraph (item : RlpItem) (value : Header) :
    readAmsterdam item = .ok value ↔ item = RlpEncode.toRlp value :=
  ⟨amsterdamItem item value, fun same => same ▸ amsterdamRound value⟩

private theorem vector21_list (fields : Vector RlpItem 21) :
    fields.toList = [fields[0], fields[1], fields[2], fields[3], fields[4], fields[5], fields[6], fields[7],
        fields[8], fields[9], fields[10], fields[11], fields[12], fields[13], fields[14], fields[15],
        fields[16], fields[17], fields[18], fields[19], fields[20]] := by
  calc
    _ = (Vector.ofFn (fun index : Fin 21 => fields[index.val])).toList :=
      congrArg Vector.toList (Vector.ofFn_getElem (xs := fields)).symm
    _ = _ := by
      rw [Vector.toList_ofFn]
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl

private theorem vector23_list (fields : Vector RlpItem 23) :
    fields.toList = [fields[0], fields[1], fields[2], fields[3], fields[4], fields[5], fields[6], fields[7],
        fields[8], fields[9], fields[10], fields[11], fields[12], fields[13], fields[14], fields[15],
        fields[16], fields[17], fields[18], fields[19], fields[20], fields[21], fields[22]] := by
  calc
    _ = (Vector.ofFn (fun index : Fin 23 => fields[index.val])).toList :=
      congrArg Vector.toList (Vector.ofFn_getElem (xs := fields)).symm
    _ = _ := by
      rw [Vector.toList_ofFn]
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl

private theorem previousVector_eq (fields : Vector RlpItem 21) :
    readPrefix fields (Nat.le_refl _) = readPrevious (.list fields.toList) := by
  rw [vector21_list]
  rfl

private theorem amsterdamVector_eq (fields : Vector RlpItem 23) :
    readVectorAmsterdam fields = readAmsterdam (.list fields.toList) := by
  rw [vector23_list]
  rfl

private theorem previousFromFields_eq (item : RlpItem) :
    previousFromFields item = (do
      let fields ← Rlp.toFields 21 item
      readPrevious (.list fields.toList)) := by
  simp only [previousFromFields, previousVector_eq]

private theorem amsterdamFromFields_eq (item : RlpItem) :
    amsterdamFromFields item = (do
      let fields ← Rlp.toFields 23 item
      readAmsterdam (.list fields.toList)) := by
  simp only [amsterdamFromFields, amsterdamVector_eq]

private theorem typedFieldsGraph {α : Type} [RlpEncode α] (n : Nat)
    (reader : RlpItem → Except RlpError α)
    (graph : ∀ item value, reader item = .ok value ↔ item = RlpEncode.toRlp value)
    (fits : ∀ value : α, ∃ fields, Rlp.toFields n (RlpEncode.toRlp value) = .ok fields)
    (item : RlpItem) (value : α) :
    ((do let fields ← Rlp.toFields n item; reader (.list fields.toList)) : Except RlpError α) =
      .ok value ↔ item = RlpEncode.toRlp value := by
  rw [okBind]
  constructor
  · intro observed
    obtain ⟨fields, arity, accepted⟩ := observed
    exact ((Rlp.toFields_eq_ok_iff n _ fields).mp arity).trans ((graph _ _).mp accepted)
  · intro encoded
    obtain ⟨fields, arity⟩ := fits value
    exact ⟨fields, encoded ▸ arity, (graph _ _).mpr ((Rlp.toFields_eq_ok_iff n _ fields).mp arity).symm⟩

private theorem previousFromFields_graph (item : RlpItem) (value : PrevHeader) :
    previousFromFields item = .ok value ↔ item = RlpEncode.toRlp value := by
  rw [previousFromFields_eq]
  apply typedFieldsGraph 21 readPrevious previousGraph
  intro header
  simp only [RlpEncode.toRlp, Rlp.toFields, List.length_cons, List.length_nil]
  exact ⟨_, rfl⟩

private theorem amsterdamFromFields_graph (item : RlpItem) (value : Header) :
    amsterdamFromFields item = .ok value ↔ item = RlpEncode.toRlp value := by
  rw [amsterdamFromFields_eq]
  apply typedFieldsGraph 23 readAmsterdam amsterdamGraph
  intro header
  simp only [RlpEncode.toRlp, Rlp.toFields, List.length_cons, List.length_nil]
  exact ⟨_, rfl⟩

/-- The Amsterdam reader accepts exactly the complete forward item of the result. -/
theorem Header.rlpDecode_ofRlp_eq_ok_iff (item : RlpItem) (value : Header) :
    Header.rlpDecode.ofRlp item = .ok value ↔ item = RlpEncode.toRlp value :=
  amsterdamFromFields_graph item value

/-- The BPO5 reader accepts exactly the complete forward item of the result. -/
theorem PrevHeader.rlpDecode_ofRlp_eq_ok_iff (item : RlpItem) (value : PrevHeader) :
    PrevHeader.rlpDecode.ofRlp item = .ok value ↔ item = RlpEncode.toRlp value :=
  previousFromFields_graph item value

end STFSpec.Block
