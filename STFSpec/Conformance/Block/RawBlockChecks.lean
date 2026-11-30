/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Raw block carrier checks

Library `EthConformance`. Private facade clients check the exact field types, readback,
reconstruction and independent updates. Interpreted guards compare complete observations
of the six source cases in EthBlock §4.
-/

namespace STFSpec.Conformance.Block.RawBlockChecks

open STFSpec.Base STFSpec.Block

private def constructorType : Header → Array BlockTx → Array Header → Array Withdrawal → Block :=
  Block.mk
private def headerType : Block → Header := Block.header
private def transactionsType : Block → Array BlockTx := Block.transactions
private def ommersType : Block → Array Header := Block.ommers
private def withdrawalsType : Block → Array Withdrawal := Block.withdrawals

private def fields (block : Block) :
    Header × Array BlockTx × Array Header × Array Withdrawal :=
  (block.header, block.transactions, block.ommers, block.withdrawals)

private theorem constructor_fields (header : Header) (transactions : Array BlockTx)
    (ommers : Array Header) (withdrawals : Array Withdrawal) :
    fields (Block.mk header transactions ommers withdrawals) =
      (header, transactions, ommers, withdrawals) := rfl

private theorem reconstruct (block : Block) :
    Block.mk block.header block.transactions block.ommers block.withdrawals = block := rfl

private theorem fields_determine (a b : Block) : fields a = fields b ↔ a = b := by
  constructor
  · intro equalFields
    cases a
    cases b
    cases equalFields
    rfl
  · exact congrArg fields

private theorem update_header (block : Block) (header : Header) :
    fields { block with header := header } =
      (header, block.transactions, block.ommers, block.withdrawals) := rfl

private theorem update_transactions (block : Block) (transactions : Array BlockTx) :
    fields { block with transactions := transactions } =
      (block.header, transactions, block.ommers, block.withdrawals) := rfl

private theorem update_ommers (block : Block) (ommers : Array Header) :
    fields { block with ommers := ommers } =
      (block.header, block.transactions, ommers, block.withdrawals) := rfl

private theorem update_withdrawals (block : Block) (withdrawals : Array Withdrawal) :
    fields { block with withdrawals := withdrawals } =
      (block.header, block.transactions, block.ommers, withdrawals) := rfl

private inductive Field where
  | word (value : Nat)
  | bytes (value : List UInt8)
  deriving BEq

private def observeHeader (h : Header) : List Field :=
  [.bytes h.parentHash.toBytes.toList, .bytes h.ommersHash.toBytes.toList,
    .bytes h.coinbase.toBytes.toList, .bytes h.stateRoot.toBytes.toList,
    .bytes h.transactionsRoot.toBytes.toList, .bytes h.receiptRoot.toBytes.toList,
    .bytes h.bloom.toBytes.toList, .word h.difficulty, .word h.number, .word h.gasLimit,
    .word h.gasUsed, .word h.timestamp.toNat, .bytes h.extraData.toList,
    .bytes h.prevRandao.toBytes.toList, .bytes h.nonce.toBytes.toList, .word h.baseFeePerGas,
    .bytes h.withdrawalsRoot.toBytes.toList, .word h.blobGasUsed.toNat, .word h.excessBlobGas.toNat,
    .bytes h.parentBeaconBlockRoot.toBytes.toList, .bytes h.requestsHash.toBytes.toList,
    .bytes h.blockAccessListHash.toBytes.toList, .word h.slotNumber.toNat]

private def observeTransaction : BlockTx → Bool × List Field
  | .legacy tx =>
      (true, [.word tx.nonce.toNat, .word tx.gasPrice, .word tx.gas,
        .bytes ((tx.to.map (fun address ↦ address.toBytes.toList)).getD []),
        .word tx.value.toNat, .bytes tx.data.toList, .word tx.v.toNat,
        .word tx.r.toNat, .word tx.s.toNat])
  | .typed bytes => (false, [.bytes bytes.data.toList])

private def observeWithdrawal (w : Withdrawal) : List Field :=
  [.word w.index.toNat, .word w.validatorIndex.toNat, .bytes w.address.toBytes.toList,
    .word w.amount.toNat]

private abbrev Observation :=
  List Field × List (Bool × List Field) × List (List Field) × List (List Field)

private def observe (block : Block) : Observation :=
  (observeHeader block.header, block.transactions.toList.map observeTransaction,
    block.ommers.toList.map observeHeader, block.withdrawals.toList.map observeWithdrawal)

private def pattern (seed width : Nat) : List UInt8 :=
  (List.range width).map fun index ↦ UInt8.ofNat (seed * index)

private def patternNat (seed width : Nat) : Nat :=
  (pattern seed width).foldl (fun acc byte ↦ 256 * acc + byte.toNat) 0

private def sampleHash (seed : Nat) : Hash32 :=
  Hash32.ofBytes32 (FixedBytes.ofNat (patternNat seed 32))

private def sampleHeader (seed : Nat) : Header where
  parentHash := sampleHash seed
  ommersHash := sampleHash (seed + 1)
  coinbase := Address.ofNat (patternNat (seed + 2) 20)
  stateRoot := sampleHash (seed + 3)
  transactionsRoot := sampleHash (seed + 4)
  receiptRoot := sampleHash (seed + 5)
  bloom := FixedBytes.ofNat (patternNat (seed + 6) 256)
  difficulty := 2 ^ 258 + seed
  number := 2 ^ 257 + seed
  gasLimit := seed
  gasUsed := 2 ^ 260 + seed
  timestamp := U256.ofNat (2 ^ 256 - seed)
  extraData := Bytes.ofList (pattern (seed + 7) 41 ++ [0])
  prevRandao := FixedBytes.ofNat (patternNat (seed + 8) 32)
  nonce := FixedBytes.ofNat (patternNat (seed + 9) 8)
  baseFeePerGas := 2 ^ 259 + seed
  withdrawalsRoot := sampleHash (seed + 10)
  blobGasUsed := U64.ofNat (2 ^ 64 - seed)
  excessBlobGas := U64.ofNat seed
  parentBeaconBlockRoot := sampleHash (seed + 11)
  requestsHash := sampleHash (seed + 12)
  blockAccessListHash := sampleHash (seed + 13)
  slotNumber := U64.ofNat (seed * 11)

private def sampleLegacy (seed : Nat) (recipient : Option Address) : BlockTx :=
  .legacy (LegacyTransaction.mk (U256.ofNat (2 ^ 256 - seed)) (2 ^ 267 + seed)
    (2 ^ 268 + seed) recipient (U256.ofNat (seed + 1))
    (Bytes.ofList ([0, 0x80] ++ pattern seed 6 ++ [0]))
    (U256.ofNat (seed + 2)) (U256.ofNat (seed + 3)) (U256.ofNat (seed + 4)))

private def typed (bytes : List UInt8) : BlockTx := .typed bytes.toByteArray

private def sampleTransactions : Array BlockTx :=
  let first := sampleLegacy 7 none
  let second := sampleLegacy 17 (some (Address.ofNat (patternNat 67 20)))
  let repeated := typed [2, 0, 0x80, 0xff, 0]
  #[first, typed [], repeated, second, typed [0xff], repeated, first,
    typed [5, 0], typed [2], typed (pattern 1 256)]

private def low : Withdrawal :=
  Withdrawal.mk (U64.ofNat 7) U64.max (Address.ofNat (patternNat 31 20)) U64.zero

private def high : Withdrawal :=
  Withdrawal.mk U64.max U64.zero (Address.ofNat (patternNat 37 20)) U64.max

private def emptyBlock : Block := Block.mk (sampleHeader 3) #[] #[] #[]

private def mixedBlock : Block :=
  Block.mk (sampleHeader 3) sampleTransactions
    #[sampleHeader 51, sampleHeader 41, sampleHeader 51] #[high, low, high]

private def headerUpdate : Block := { mixedBlock with header := sampleHeader 19 }
private def transactionsUpdate : Block := { mixedBlock with transactions := sampleTransactions.reverse }
private def ommersUpdate : Block :=
  { mixedBlock with ommers := #[sampleHeader 41, sampleHeader 51, sampleHeader 51] }
private def withdrawalsUpdate : Block := { mixedBlock with withdrawals := #[low, high, high] }

private def expectedHeader (seed : Nat) : List Field :=
  [.bytes (pattern seed 32), .bytes (pattern (seed + 1) 32), .bytes (pattern (seed + 2) 20),
    .bytes (pattern (seed + 3) 32), .bytes (pattern (seed + 4) 32),
    .bytes (pattern (seed + 5) 32), .bytes (pattern (seed + 6) 256),
    .word (2 ^ 258 + seed), .word (2 ^ 257 + seed), .word seed, .word (2 ^ 260 + seed),
    .word (2 ^ 256 - seed), .bytes (pattern (seed + 7) 41 ++ [0]),
    .bytes (pattern (seed + 8) 32), .bytes (pattern (seed + 9) 8), .word (2 ^ 259 + seed),
    .bytes (pattern (seed + 10) 32), .word (2 ^ 64 - seed), .word seed,
    .bytes (pattern (seed + 11) 32), .bytes (pattern (seed + 12) 32),
    .bytes (pattern (seed + 13) 32), .word (seed * 11)]

private def expectedLegacy (seed : Nat) (recipient : List UInt8) : Bool × List Field :=
  (true, [.word (2 ^ 256 - seed), .word (2 ^ 267 + seed), .word (2 ^ 268 + seed),
    .bytes recipient, .word (seed + 1), .bytes ([0, 0x80] ++ pattern seed 6 ++ [0]),
    .word (seed + 2), .word (seed + 3), .word (seed + 4)])

private def expectedTransactions : List (Bool × List Field) :=
  let first := expectedLegacy 7 []
  let second := expectedLegacy 17 (pattern 67 20)
  let repeated := (false, [Field.bytes [2, 0, 0x80, 0xff, 0]])
  [first, (false, [.bytes []]), repeated, second, (false, [.bytes [0xff]]), repeated, first,
    (false, [.bytes [5, 0]]), (false, [.bytes [2]]), (false, [.bytes (pattern 1 256)])]

private def expectedLow : List Field :=
  [.word 7, .word (2 ^ 64 - 1), .bytes (pattern 31 20), .word 0]

private def expectedHigh : List Field :=
  [.word (2 ^ 64 - 1), .word 0, .bytes (pattern 37 20), .word (2 ^ 64 - 1)]

private def expectedOmmers : List (List Field) :=
  [expectedHeader 51, expectedHeader 41, expectedHeader 51]

private def expectedWithdrawals : List (List Field) := [expectedHigh, expectedLow, expectedHigh]

#guard observe emptyBlock == (expectedHeader 3, [], [], [])
#guard observe mixedBlock == (expectedHeader 3, expectedTransactions, expectedOmmers,
  expectedWithdrawals)
#guard observe headerUpdate ==
  (expectedHeader 19, expectedTransactions, expectedOmmers, expectedWithdrawals)
#guard observe transactionsUpdate ==
  (expectedHeader 3, expectedTransactions.reverse, expectedOmmers, expectedWithdrawals)
#guard observe ommersUpdate ==
  (expectedHeader 3, expectedTransactions, [expectedHeader 41, expectedHeader 51, expectedHeader 51],
    expectedWithdrawals)
#guard observe withdrawalsUpdate ==
  (expectedHeader 3, expectedTransactions, expectedOmmers, [expectedLow, expectedHigh, expectedHigh])

end STFSpec.Conformance.Block.RawBlockChecks
