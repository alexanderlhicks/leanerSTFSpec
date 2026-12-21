/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Header
import STFSpec.Block.HeaderError
import STFSpec.Block.BlockError
import STFSpec.Block.HeaderRlp
import STFSpec.Block.HeaderRlpDecode
import STFSpec.Block.ChainContext
import STFSpec.Block.GasLimit
import STFSpec.Block.BaseFee
import STFSpec.Block.Receipt
import STFSpec.Block.ReceiptRlp
import STFSpec.Block.ReceiptEnvelope
import STFSpec.Block.ReceiptProduction
import STFSpec.Block.Withdrawal
import STFSpec.Block.WithdrawalRlp
import STFSpec.Block.WithdrawalSsz
import STFSpec.Block.WithdrawalTrieValue
import STFSpec.Block.LogsBloom
import STFSpec.Block.RequestsHash
import STFSpec.Block.DepositData
import STFSpec.Block.CalldataTokens
import STFSpec.Block.IntrinsicGasCost
import STFSpec.Block.IntrinsicPricing
import STFSpec.Block.StaticAdmission
import STFSpec.Block.BlockParams
import STFSpec.Block.TxParams
import STFSpec.Block.SystemAddrs
import STFSpec.Block.BlockConfig
import STFSpec.Block.BlockAccessList
import STFSpec.Block.BalBuilder
import STFSpec.Block.BalErrorAdapter
import STFSpec.Block.BlockAccessListRlp
import STFSpec.Block.BlockAccessListHash
import STFSpec.Block.BlockAccessListGasLimit
import STFSpec.Block.BlockOutput
import STFSpec.Block.BlockAcc
import STFSpec.Block.ApplyBody
import STFSpec.Block.ExecuteBlock
import STFSpec.Block.Access
import STFSpec.Block.Transaction
import STFSpec.Block.TransactionEnvelope
import STFSpec.Block.Block
import STFSpec.Block.BlockChain
import STFSpec.Block.MaxGasFee
import STFSpec.Block.Nonce
import STFSpec.Block.EffectiveGasPrice

/-!
# STFSpec.Block

Transactions, headers, receipts, validation, `processTransaction`, `applyBody`, `executeBlock`, block access lists, bloom, requests, withdrawals.

Library `EthBlock`. Its allowed dependencies are listed in `scripts/boundaries.toml` (see
`STFSpec/informal/ARCHITECTURE.md` §3). The calldata token, fixed deposit extraction,
ordered request commitment and logs bloom helpers, raw block and transaction parameters and
system address/budget records, raw receipts and their envelope variants, raw headers
and common parent projections are supplied.
The raw withdrawal carrier has a forward RLP model, certified SSZ dictionary and
named trie byte dictionary.
`Receipt`, `Header`, `PrevHeader` and `ParentHeader` have forward RLP models.
`Header` and `PrevHeader` also supply named RLP decoder dictionaries.
`encodeReceipt` builds the envelope for each decoded transaction variant.
`makeReceipt` produces it from the supplied frame error, cumulative gas and logs.
The standalone header gas-limit check and base-fee calculation use the selected policy.
The block access list carriers have six forward RLP models and a typed hash.
The BAL builder supplies index and table updates and ordered materialization.
The raw block output and accumulator are supplied.
The transaction access entry, five decoded transaction records and two
transaction sums are supplied.
`encodeTransaction` builds envelopes for the five decoded variants.
`decodeTransaction` selects the wire schema and preserves the complete Codec error.
The transaction signing and full hashes query Keccak on their complete preimages.
The raw Amsterdam block carrier, standalone intrinsic pricing and static admission are supplied.
The raw block chain, recent hash helper and raw chain context are supplied.
The body owner supplies the private indexed transaction scan.
The execute-block owner supplies the private post-body commitment checks.
The remaining pipeline is scaffolding.
Spec guidance: `STFSpec/informal/modules/EthBlock.md`.
-/
