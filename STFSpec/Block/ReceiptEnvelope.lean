/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockConfig
import STFSpec.Block.BlockError
import STFSpec.Block.BlockOutput
import STFSpec.Block.DepositData
import STFSpec.Block.ReceiptRlp
import STFSpec.Block.Transaction
import STFSpec.Codec.RlpAddress
import STFSpec.Codec.RlpFixedBytes
import STFSpec.Codec.RlpHash32
import STFSpec.Codec.RlpList
import STFSpec.Commit.Trie

/-!
# Receipt envelope codecs

Library `EthBlock`. The transaction variant selects the receipt envelope.
Decoding retains the legacy record or checks one complete typed RLP payload.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §2.1 and §§3–5, 7.
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Codec

/-- Keep a legacy receipt or prefix the receipt RLP with the typed transaction's byte.
Pinned EELS `src/ethereum/forks/amsterdam/blocks.py:394–414`. -/
def encodeReceipt (transaction : Transaction) (receipt : Receipt) : EncodedReceipt :=
  match transaction with
  | .legacy _ => .legacy receipt
  | .accessList _ => .typed (ByteArray.mk #[1] ++ Rlp.encodeOf receipt)
  | .feeMarket _ => .typed (ByteArray.mk #[2] ++ Rlp.encodeOf receipt)
  | .blob _ => .typed (ByteArray.mk #[3] ++ Rlp.encodeOf receipt)
  | .setCode _ => .typed (ByteArray.mk #[4] ++ Rlp.encodeOf receipt)

private def logOfModel : RlpItem → Except RlpError Vm.Core.Log
  | .list [address, topics, bytes] => do
    let address ← RlpDecode.ofRlp (α := Address) address
    let topics ← RlpDecode.ofRlp (α := List Hash32) topics
    let data ← Rlp.toBytes bytes
    pure ⟨address, topics.toArray, Bytes.ofByteArray data⟩
  | _ => .error (.shape "log")

private local instance : RlpDecode Vm.Core.Log where
  ofRlp := logOfModel

private def receiptOfModel : RlpItem → Except RlpError Receipt
  | .list [status, cumulativeGas, bloomItem, logsItem] => do
    let succeeded ← Rlp.toBool status
    let cumulativeGasUsed ← Rlp.toNat cumulativeGas
    let bloom ← Rlp.toFixed 256 bloomItem
    let logs ← RlpDecode.ofRlp (α := List Vm.Core.Log) logsItem
    pure ⟨succeeded, cumulativeGasUsed, bloom, logs.toArray⟩
  | _ => .error (.shape "receipt")

private def fromReceiptWire (wire : ByteArray) : Except RlpError Receipt :=
  (Rlp.decode wire).bind receiptOfModel

/-- Keep the legacy receipt or decode one complete RLP payload after a supported tag.
EELS `src/ethereum/forks/amsterdam/blocks.py:417–436`. -/
def decodeReceipt : EncodedReceipt → Option Receipt
  | .legacy receipt => some receipt
  | .typed wire =>
    match wire[0]? with
    | none => none
    | some tag =>
      if tag ∈ ([1, 2, 3, 4] : List UInt8) then
        (fromReceiptWire (wire.extract 1 wire.size)).toOption
      else none

private def logModel (log : Vm.Core.Log) : RlpItem :=
  .list [RlpEncode.toRlp log.address, RlpEncode.toRlp log.topics.toList,
    .bytes log.data.toByteArray]

private local instance : RlpEncode Vm.Core.Log where
  toRlp := logModel

private theorem address_model_inverse (address : Address) :
    RlpDecode.ofRlp (RlpEncode.toRlp address) = (.ok address : Except RlpError Address) := by
  simp only [RlpEncode.toRlp, RlpDecode.ofRlp, Rlp.toBytes, Except.bind,
    Bytes.ofByteArray_toByteArray, Address.ofBytes?_toBytes, Option.elim]

private theorem hash_model_inverse (hash : Hash32) :
    RlpDecode.ofRlp (RlpEncode.toRlp hash) = (.ok hash : Except RlpError Hash32) := by
  change (Rlp.toFixed 32 (.bytes hash.toBytes.toByteArray)).map Hash32.ofBytes32 = .ok hash
  have decoded : Rlp.toFixed 32 (.bytes hash.toBytes.toByteArray) = .ok hash.toBytes32 := by
    apply (Rlp.toFixed_eq_ok_item_iff 32 _ hash.toBytes32).mpr
    rw [Hash32.toBytes_toBytes32]
  rw [decoded]
  exact congrArg Except.ok (Hash32.ofBytes32_toBytes32 hash)

private theorem log_model_inverse (log : Vm.Core.Log) : logOfModel (logModel log) = .ok log := by
  have topics := Rlp.ofRlp_toRlp_list log.topics.toList (fun x _ => hash_model_inverse x)
  simp only [logModel, logOfModel]
  rw [address_model_inverse log.address]
  simp only [bind, Except.bind, topics, Rlp.toBytes,
    Bytes.ofByteArray_toByteArray, pure, Except.pure]

private theorem bool_model_inverse (b : Bool) : Rlp.toBool (RlpEncode.toRlp b) = .ok b := by
  apply (Rlp.toBool_eq_ok_iff _ b).mpr
  cases b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem receipt_model_inverse (receipt : Receipt) :
    receiptOfModel (RlpEncode.toRlp receipt) = .ok receipt := by
  have logs := Rlp.ofRlp_toRlp_list receipt.logs.toList (fun x _ => log_model_inverse x)
  have bloom := (Rlp.toFixed_eq_ok_item_iff 256 _ receipt.bloom).mpr rfl
  change receiptOfModel (.list [RlpEncode.toRlp receipt.succeeded,
    Rlp.ofNat receipt.cumulativeGasUsed, .bytes receipt.bloom.toBytes.toByteArray,
    RlpEncode.toRlp receipt.logs.toList]) = .ok receipt
  simp only [receiptOfModel]
  rw [bool_model_inverse, Rlp.toNat_ofNat, bloom]
  simp only [bind, Except.bind, logs, pure, Except.pure]

private theorem receipt_wire_inverse (receipt : Receipt)
    (encodable : Rlp.Encodable (RlpEncode.toRlp receipt)) :
    fromReceiptWire (Rlp.encodeOf receipt) = .ok receipt := by
  unfold fromReceiptWire Rlp.encodeOf
  rw [Rlp.decode_encode _ encodable]
  exact receipt_model_inverse receipt

private theorem read_single_tag_then_exact_payload (tag : UInt8) (payload : ByteArray) :
    let wire := ByteArray.mk #[tag] ++ payload
    wire[0]? = some tag ∧ wire.extract 1 wire.size = payload := by
  dsimp only
  constructor
  · have inWire : 0 < (ByteArray.mk #[tag] ++ payload).size := by
      rw [ByteArray.size_append]
      change 0 < 1 + payload.size
      omega
    rw [getElem?_pos (ByteArray.mk #[tag] ++ payload) (0 : Nat) inWire,
      ByteArray.getElem_append_left (Nat.zero_lt_succ 0)]
    rfl
  · exact ByteArray.extract_append_eq_right rfl ByteArray.size_append

private theorem produced_tag_inverse (tag : UInt8) (allowed : tag ∈ ([1, 2, 3, 4] : List UInt8))
    (receipt : Receipt) (encodable : Rlp.Encodable (RlpEncode.toRlp receipt)) :
    decodeReceipt (.typed (ByteArray.mk #[tag] ++ Rlp.encodeOf receipt)) = some receipt := by
  have split := read_single_tag_then_exact_payload tag (Rlp.encodeOf receipt)
  simp only [decodeReceipt, split.1, ite_eq_left allowed, split.2,
    receipt_wire_inverse receipt encodable, Except.toOption]

private theorem decodeReceipt_encodeReceipt (legacy : LegacyTransaction)
    (access : AccessListTransaction) (fee : FeeMarketTransaction) (blob : BlobTransaction)
    (code : SetCodeTransaction) (receipt : Receipt) :
    decodeReceipt (encodeReceipt (.legacy legacy) receipt) = some receipt ∧
    (Rlp.Encodable (RlpEncode.toRlp receipt) →
      decodeReceipt (encodeReceipt (.accessList access) receipt) = some receipt ∧
      decodeReceipt (encodeReceipt (.feeMarket fee) receipt) = some receipt ∧
      decodeReceipt (encodeReceipt (.blob blob) receipt) = some receipt ∧
      decodeReceipt (encodeReceipt (.setCode code) receipt) = some receipt) := by
  refine ⟨rfl, fun encodable => ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    exact produced_tag_inverse _ (by decide) receipt encodable

/-- Interpret the optional receipt envelope for trie preparation.
EELS `src/ethereum/forks/amsterdam/blocks.py:394–414` and
`src/ethereum/merkle_patricia_trie.py:252–269,429–439`. -/
@[instance_reducible] def EncodedReceipt.trieValue : Commit.TrieValue (Option EncodedReceipt) where
  encode
    | none => ByteArray.empty
    | some (.legacy receipt) => Rlp.encodeOf receipt
    | some (.typed bytes) => bytes
  Valid
    | none => False
    | some (.legacy _) => True
    | some (.typed bytes) => bytes ≠ ByteArray.empty
  encode_ne_empty
    | none, valid => False.elim valid
    | some (.legacy _), _ => by
      intro empty
      have size := congrArg ByteArray.size empty
      change (Rlp.encode (.list _)).size = 0 at size
      rw [Rlp.size_encode_list] at size
      split at size <;> omega
    | some (.typed _), valid => valid

/-- Encode a legacy receipt once and retain the complete supplied typed bytes. -/
theorem EncodedReceipt.trieValue_encode (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.encode value =
      (match value with
       | none => ByteArray.empty
       | some (.legacy receipt) => Rlp.encodeOf receipt
       | some (.typed bytes) => bytes) := by
  cases value with
  | none => rfl
  | some value => cases value <;> rfl

/-- Preparation requires a present legacy record or nonempty typed bytes. -/
theorem EncodedReceipt.trieValue_valid (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.Valid value ↔
      (match value with
       | none => False
       | some (.legacy _) => True
       | some (.typed bytes) => bytes ≠ ByteArray.empty) := Iff.rfl

/-- Certify the complete ordered trie values of produced receipts with assembled RLP bounds.
The wires are exactly the trie values of an ordered list of transaction and receipt pairs,
and every receipt in the list satisfies the assembled `Rlp.Encodable` bound (Q47). The
predicate does not state chronology, which the receipt producer must establish. EELS
`src/ethereum/forks/amsterdam/fork.py:1072–1084` sets one receipt per transaction in order.
`src/ethereum/forks/amsterdam/blocks.py:394–414` gives the stored value, and
`src/ethereum/merkle_patricia_trie.py:252–269` gives the bytes of a legacy receipt. -/
def ProducedReceiptValues (wires : Array ByteArray) : Prop :=
  ∃ receipts : List (Transaction × Receipt),
    wires.toList = receipts.map (fun entry ↦
      EncodedReceipt.trieValue.encode (some (encodeReceipt entry.1 entry.2))) ∧
    ∀ entry ∈ receipts, Rlp.Encodable (RlpEncode.toRlp entry.2)

/-- Decode a stored receipt value. A first byte from 1 to 4 selects the typed envelope. Any
other first byte reads the wire as a legacy RLP receipt, and an empty wire gives `none`.
EELS `decode_receipt` (`src/ethereum/forks/amsterdam/blocks.py:432–436` at the pin)
receives the legacy receipt object from the trie and returns it unchanged, so it never
decodes a legacy wire. -/
private def decodeReceiptValue (wire : ByteArray) : Option Receipt :=
  match wire[0]? with
  | some tag =>
    if tag ∈ ([1, 2, 3, 4] : List UInt8) then decodeReceipt (.typed wire)
    else (fromReceiptWire wire).toOption
  | none => none

/-- The first byte of a byte array is the head of its byte list. -/
private theorem firstByteFromModel (wire : ByteArray) :
    wire[0]? = wire.data.toList.head? := by
  rw [List.head?_eq_getElem?, Array.getElem?_toList]
  simp only [getElem?_def]
  rfl

/-- The encoding of an encodable RLP list starts with a byte of at least 192. -/
private theorem firstListTag (children : List RlpItem)
    (encodable : Rlp.Encodable (.list children)) :
    ∃ tag, (Rlp.encode (.list children))[0]? = some tag ∧ 192 ≤ tag.toNat := by
  rw [firstByteFromModel, Rlp.toList_encode_list]
  let length := (Rlp.encodePayloadModel children).length
  change ∃ tag, (Rlp.lengthPrefixModel 192 247 length ++ _).head? = some tag ∧ _
  by_cases short : length < 56
  · rw [Rlp.lengthPrefixModel_short _ _ _ short]
    refine ⟨_, rfl, ?_⟩
    rw [Rlp.short_tag_toNat _ _ (by change 192 + length < 256; omega)]
    change 192 ≤ 192 + length
    omega
  · rw [Rlp.lengthPrefixModel_long _ _ _ (Nat.le_of_not_gt short)]
    refine ⟨_, rfl, ?_⟩
    have tag := Rlp.encodable_list_tag children encodable
    change (UInt8.ofNat (247 + (Uint.toBeBytes length).size)).toNat =
      247 + (Uint.toBeBytes length).size at tag
    change 192 ≤ (UInt8.ofNat (247 + (Uint.toBeBytes length).size)).toNat
    rw [tag]
    omega

/-- The RLP encoding of an encodable receipt decodes back to it as a legacy value. -/
private theorem decodeReceiptValue_legacy (receipt : Receipt)
    (encodable : Rlp.Encodable (RlpEncode.toRlp receipt)) :
    decodeReceiptValue (Rlp.encodeOf receipt) = some receipt := by
  obtain ⟨tag, first, large⟩ := firstListTag _ encodable
  have notTyped : tag ∉ ([1, 2, 3, 4] : List UInt8) := by
    intro member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> contradiction
  change (Rlp.encodeOf receipt)[0]? = some tag at first
  simp only [decodeReceiptValue, first, notTyped, ↓reduceIte,
    receipt_wire_inverse receipt encodable, Except.toOption]

/-- A tag from 1 to 4 followed by the RLP encoding of an encodable receipt decodes back to
the receipt. -/
private theorem decodeReceiptValue_typed (tag : UInt8)
    (tagged : tag ∈ ([1, 2, 3, 4] : List UInt8))
    (receipt : Receipt) (encodable : Rlp.Encodable (RlpEncode.toRlp receipt)) :
    decodeReceiptValue (⟨#[tag]⟩ ++ Rlp.encodeOf receipt) = some receipt := by
  have first := (read_single_tag_then_exact_payload tag (Rlp.encodeOf receipt)).1
  simp only [decodeReceiptValue, first, ite_eq_left tagged,
    produced_tag_inverse tag tagged receipt encodable]

/-- Every produced trie value of an encodable receipt decodes back to that receipt, for every
transaction type. -/
private theorem decodeReceiptValue_produced (tx : Transaction) (receipt : Receipt)
    (encodable : Rlp.Encodable (RlpEncode.toRlp receipt)) :
    decodeReceiptValue (EncodedReceipt.trieValue.encode (some (encodeReceipt tx receipt))) =
      some receipt := by
  cases tx
  · exact decodeReceiptValue_legacy receipt encodable
  all_goals exact decodeReceiptValue_typed _ (by decide) receipt encodable

/-- Append the extracted deposit data of every log from `depositContract` whose first topic
is `eventTopic`, in log order, and stop at the first extraction error. EELS
`src/ethereum/forks/amsterdam/requests.py:295–302` at the pin. -/
private def collectDepositFields (depositContract : Address) (eventTopic : Hash32)
    (logs : Array STFSpec.Vm.Core.Log) (prefixBytes : ByteArray) :
    Except DepositError ByteArray :=
  logs.foldlM (fun bytes log ↦
    if log.address == depositContract && log.topics[0]? == some eventTopic then do
      let request ← extractDepositData log.data.toByteArray
      pure (bytes ++ request)
    else pure bytes) prefixBytes

/-- The produced trie value of a transaction and receipt pair. -/
private def receiptValueOf (entry : Transaction × Receipt) : ByteArray :=
  EncodedReceipt.trieValue.encode (some (encodeReceipt entry.1 entry.2))

/-- Collect the deposit data of the original receipts in chronological order, starting from
`initial`. -/
private def scanOriginalReceipts (depositContract : Address) (eventTopic : Hash32)
    (entries : List (Transaction × Receipt)) (initial : ByteArray) :
    Except DepositError ByteArray :=
  entries.foldlM (fun requestBytes entry ↦
    collectDepositFields depositContract eventTopic entry.2.logs requestBytes) initial

/-- Every wire of certified produced receipt values decodes to some receipt. -/
private theorem producedReceiptValue_decodes (wires : Array ByteArray)
    (produced : ProducedReceiptValues wires) :
    ∀ wire ∈ wires.toList, ∃ receipt, decodeReceiptValue wire = some receipt := by
  obtain ⟨receipts, ordered, fits⟩ := produced
  intro wire member
  rw [ordered] at member
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
  exact ⟨entry.2, decodeReceiptValue_produced entry.1 entry.2 (fits entry present)⟩

/-- Decode each covered wire in order and collect its deposit data. The coverage proof rules
out the undecodable branch. EELS `src/ethereum/forks/amsterdam/requests.py:291–302` at the pin. -/
private def scanCertifiedReceipts (depositContract : Address) (eventTopic : Hash32) :
    (wires : List ByteArray) → ByteArray →
      (∀ wire ∈ wires, ∃ receipt, decodeReceiptValue wire = some receipt) →
      Except DepositError ByteArray
  | [], reached, _ => .ok reached
  | wire :: later, reached, covered =>
    match decoded : decodeReceiptValue wire with
    | none => False.elim (by
      obtain ⟨receipt, present⟩ := covered wire List.mem_cons_self
      rw [decoded] at present
      cases present)
    | some receipt => do
      let next ← collectDepositFields depositContract eventTopic receipt.logs reached
      scanCertifiedReceipts depositContract eventTopic later next
        (fun item member ↦ covered item (List.mem_cons_of_mem _ member))

/-- Scan the certified receipt wires as a list, starting from empty bytes. -/
private def parseDepositList (depositContract : Address) (eventTopic : Hash32)
    (wires : Array ByteArray) (produced : ProducedReceiptValues wires) :
    Except DepositError ByteArray :=
  scanCertifiedReceipts depositContract eventTopic wires.toList ByteArray.empty
    (producedReceiptValue_decodes wires produced)

/-- Scan the covered receipt wires by ordinal from `index`, collecting deposit data in order.
The coverage proof rules out the undecodable branch. -/
private def scanReceiptArray (depositContract : Address) (eventTopic : Hash32)
    (wires : Array ByteArray)
    (covered : ∀ wire ∈ wires.toList, ∃ receipt, decodeReceiptValue wire = some receipt)
    (index : Nat) (reached : ByteArray) : Except DepositError ByteArray :=
  if inBounds : index < wires.size then
    let wire := wires[index]
    match decoded : decodeReceiptValue wire with
    | none => False.elim (by
      have member : wire ∈ wires.toList := by
        let bound : index < wires.toList.length := by
          simpa only [Array.length_toList] using inBounds
        rw [show wire = wires.toList[index]'bound from rfl]
        exact List.getElem_mem bound
      obtain ⟨receipt, present⟩ := covered wire member
      rw [decoded] at present
      cases present)
    | some receipt => do
      let next ← collectDepositFields depositContract eventTopic receipt.logs reached
      scanReceiptArray depositContract eventTopic wires covered (index + 1) next
  else .ok reached
termination_by wires.size - index
decreasing_by omega

/-- The list scan depends only on the wire list, not on the coverage proof. -/
private theorem scanCertifiedReceipts_congr (depositContract : Address) (eventTopic : Hash32)
    (left right : List ByteArray) (same : left = right) (reached : ByteArray)
    (coversLeft : ∀ wire ∈ left, ∃ receipt, decodeReceiptValue wire = some receipt)
    (coversRight : ∀ wire ∈ right, ∃ receipt, decodeReceiptValue wire = some receipt) :
    scanCertifiedReceipts depositContract eventTopic left reached coversLeft =
      scanCertifiedReceipts depositContract eventTopic right reached coversRight := by
  subst right
  rfl

/-- The array scan from `index` equals the list scan over the wires from `index`. -/
private theorem scanReceiptArray_eq_listSuffix (depositContract : Address) (eventTopic : Hash32)
    (wires : Array ByteArray)
    (covered : ∀ wire ∈ wires.toList, ∃ receipt, decodeReceiptValue wire = some receipt)
    (index : Nat) (reached : ByteArray) :
    scanReceiptArray depositContract eventTopic wires covered index reached =
      scanCertifiedReceipts depositContract eventTopic (wires.toList.drop index) reached
        (fun wire mem ↦ covered wire (List.mem_of_mem_drop mem)) := by
  rw [scanReceiptArray]
  by_cases inBounds : index < wires.size
  · rw [dite_eq_left inBounds]
    have listBound : index < wires.toList.length := by
      simpa only [Array.length_toList] using inBounds
    have suffix := List.drop_eq_getElem_cons listBound
    cases decoded : decodeReceiptValue wires[index] with
    | none =>
      have member := List.getElem_mem listBound
      obtain ⟨receipt, present⟩ := covered wires.toList[index] member
      rw [Array.getElem_toList, decoded] at present
      cases present
    | some receipt =>
      dsimp only
      split
      next impossible => rw [decoded] at impossible; cases impossible
      next selected selectedAt =>
        have same := Option.some.inj (decoded.symm.trans selectedAt)
        subst selected
        rw [Array.getElem_toList] at suffix
        have tailCovered : ∀ wire ∈ wires.toList.drop (index + 1),
            ∃ receipt, decodeReceiptValue wire = some receipt :=
          fun wire mem ↦ covered wire (List.mem_of_mem_drop mem)
        have consCovered : ∀ wire ∈ wires[index] :: wires.toList.drop (index + 1),
            ∃ receipt, decodeReceiptValue wire = some receipt :=
          fun wire mem ↦ covered wire (List.mem_of_mem_drop (suffix.symm ▸ mem))
        have suffixResult :
            scanCertifiedReceipts depositContract eventTopic (wires.toList.drop index) reached
                (fun wire mem ↦ covered wire (List.mem_of_mem_drop mem)) =
              (do
                let next ← collectDepositFields depositContract eventTopic receipt.logs reached
                scanCertifiedReceipts depositContract eventTopic
                  (wires.toList.drop (index + 1)) next tailCovered) := by
          rw [scanCertifiedReceipts_congr depositContract eventTopic _ _ suffix reached _
            consCovered]
          simp only [scanCertifiedReceipts]
          split
          next impossible => rw [decoded] at impossible; cases impossible
          next selected selectedAt =>
            have same := Option.some.inj (decoded.symm.trans selectedAt)
            subst selected
            rfl
        rw [suffixResult]
        cases collectDepositFields depositContract eventTopic receipt.logs reached with
        | error error => rfl
        | ok next =>
          exact scanReceiptArray_eq_listSuffix depositContract eventTopic wires covered
            (index + 1) next
  · rw [dite_eq_right inBounds]
    have pastEnd : wires.toList.length ≤ index := by rw [Array.length_toList]; omega
    have suffix : wires.toList.drop index = [] := List.drop_eq_nil_of_le pastEnd
    rw [scanCertifiedReceipts_congr depositContract eventTopic _ [] suffix reached _ (by simp)]
    rfl
termination_by wires.size - index
decreasing_by omega

/-- Scan produced receipt bytes by ordinal and concatenate the extracted deposit data of each
matching log, stopping at the first extraction error.
EELS `src/ethereum/forks/amsterdam/requests.py:274–304` at the pin. -/
private def parseDepositArray (depositContract : Address) (eventTopic : Hash32)
    (wires : Array ByteArray) (produced : ProducedReceiptValues wires) :
    Except DepositError ByteArray :=
  scanReceiptArray depositContract eventTopic wires (producedReceiptValue_decodes wires produced) 0
    ByteArray.empty

/-- The array scan of certified wires equals the list scan. -/
private theorem parseDepositArray_eq (depositContract : Address) (eventTopic : Hash32)
    (wires : Array ByteArray) (produced : ProducedReceiptValues wires) :
    parseDepositArray depositContract eventTopic wires produced =
      parseDepositList depositContract eventTopic wires produced := by
  rw [parseDepositArray, scanReceiptArray_eq_listSuffix, parseDepositList]
  exact scanCertifiedReceipts_congr depositContract eventTopic _ _ List.drop_zero _ _ _

/-- On the produced values of encodable receipts, the certified scan equals the
chronological scan of the original receipts. -/
private theorem scanCertifiedReceipts_produced (depositContract : Address) (eventTopic : Hash32)
    (entries : List (Transaction × Receipt)) (initial : ByteArray)
    (encodable : ∀ entry ∈ entries, Rlp.Encodable (RlpEncode.toRlp entry.2))
    (covered : ∀ wire ∈ entries.map receiptValueOf,
      ∃ receipt, decodeReceiptValue wire = some receipt) :
    scanCertifiedReceipts depositContract eventTopic (entries.map receiptValueOf) initial
        covered =
      scanOriginalReceipts depositContract eventTopic entries initial := by
  induction entries generalizing initial with
  | nil => rfl
  | cons first later ih =>
    have decoded : decodeReceiptValue (receiptValueOf first) = some first.2 :=
      decodeReceiptValue_produced first.1 first.2 (encodable first List.mem_cons_self)
    have laterFits : ∀ entry ∈ later, Rlp.Encodable (RlpEncode.toRlp entry.2) :=
      fun entry mem ↦ encodable entry (List.mem_cons_of_mem _ mem)
    simp only [List.map_cons, scanCertifiedReceipts, scanOriginalReceipts, List.foldlM_cons]
    split
    next impossible => rw [decoded] at impossible; cases impossible
    next chosen found =>
      have same := Option.some.inj (decoded.symm.trans found)
      subst chosen
      generalize collectDepositFields depositContract eventTopic first.2.logs initial = reached
      cases reached with
      | error error => rfl
      | ok bytes =>
        exact ih bytes laterFits (fun wire mem ↦ covered wire (List.mem_cons_of_mem _ mem))

/-- The complete certified array result equals the chronological fold over
the produced receipts, including the first reached extraction error. -/
private theorem parseDepositArray_produced (depositContract : Address) (eventTopic : Hash32)
    (wires : Array ByteArray) (produced : ProducedReceiptValues wires) :
    ∃ entries : List (Transaction × Receipt),
      wires.toList = entries.map receiptValueOf ∧
      (∀ entry ∈ entries, Rlp.Encodable (RlpEncode.toRlp entry.2)) ∧
      parseDepositArray depositContract eventTopic wires produced =
        scanOriginalReceipts depositContract eventTopic entries ByteArray.empty := by
  have evidence : ∃ entries : List (Transaction × Receipt),
      wires.toList = entries.map receiptValueOf ∧
      ∀ entry ∈ entries, Rlp.Encodable (RlpEncode.toRlp entry.2) := produced
  obtain ⟨entries, ordered, encodable⟩ := evidence
  refine ⟨entries, ordered, encodable, ?_⟩
  rw [parseDepositArray_eq, parseDepositList]
  have covered : ∀ wire ∈ entries.map receiptValueOf,
      ∃ receipt, decodeReceiptValue wire = some receipt := fun wire mem ↦
    producedReceiptValue_decodes wires produced wire (ordered.symm ▸ mem)
  exact (scanCertifiedReceipts_congr depositContract eventTopic _ _ ordered _ _ covered).trans
    (scanCertifiedReceipts_produced depositContract eventTopic entries _ encodable covered)

/-- Scan the block's produced receipt values in stored order using the
configured deposit address and first event topic. Return the concatenated
deposit data or the first extraction error in the Block channel. Stored order
is transaction order once the receipt producer establishes chronology.
EELS `src/ethereum/forks/amsterdam/requests.py:274–304` at the pin. -/
def parseDepositRequests {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (out : BlockOutput) (produced : ProducedReceiptValues out.receiptValues) :
    Except BlockError ByteArray :=
  (parseDepositArray cfg.system.depositContract cfg.depositEventSignatureHash
    out.receiptValues produced).mapError BlockError.deposit

/-- On the certified wires, the configured scan is the chronological scan of
the original receipts, with its first error mapped to the Block channel. -/
private theorem parseDepositRequests_produced {m : Type → Type} [Monad m] (cfg : BlockConfig m)
    (out : BlockOutput) (produced : ProducedReceiptValues out.receiptValues) :
    ∃ entries : List (Transaction × Receipt),
      out.receiptValues.toList = entries.map receiptValueOf ∧
      (∀ entry ∈ entries, Rlp.Encodable (RlpEncode.toRlp entry.2)) ∧
      parseDepositRequests cfg out produced =
        (scanOriginalReceipts cfg.system.depositContract cfg.depositEventSignatureHash
          entries ByteArray.empty).mapError BlockError.deposit := by
  obtain ⟨entries, ordered, encodable, exactScan⟩ :=
    parseDepositArray_produced cfg.system.depositContract cfg.depositEventSignatureHash
      out.receiptValues produced
  refine ⟨entries, ordered, encodable, ?_⟩
  unfold parseDepositRequests
  rw [exactScan]

end STFSpec.Block
