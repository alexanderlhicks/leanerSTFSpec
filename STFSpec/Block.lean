/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Header
import STFSpec.Block.HeaderError
import STFSpec.Block.BlockError
import STFSpec.Block.HeaderRlp
import STFSpec.Block.GasLimit
import STFSpec.Block.Receipt
import STFSpec.Block.ReceiptRlp
import STFSpec.Block.ReceiptEnvelope
import STFSpec.Block.Withdrawal
import STFSpec.Block.WithdrawalRlp
import STFSpec.Block.WithdrawalSsz
import STFSpec.Block.WithdrawalTrieValue
import STFSpec.Block.LogsBloom
import STFSpec.Block.RequestsHash
import STFSpec.Block.DepositData
import STFSpec.Block.CalldataTokens
import STFSpec.Block.IntrinsicGasCost
import STFSpec.Block.BlockParams
import STFSpec.Block.TxParams
import STFSpec.Block.SystemAddrs
import STFSpec.Block.BlockConfig
import STFSpec.Block.BlockAccessList
import STFSpec.Block.BlockAccessListRlp
import STFSpec.Block.BlockAccessListHash
import STFSpec.Block.BlockOutput
import STFSpec.Block.Access
import STFSpec.Block.Transaction
import STFSpec.Block.TransactionEnvelope
import STFSpec.Block.Block
import STFSpec.Block.MaxGasFee
import STFSpec.Block.Nonce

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
`encodeReceipt` builds the envelope for each decoded transaction variant.
The standalone header gas-limit check uses the selected adjustment factor and minimum.
The block access list carriers have six forward RLP models and a typed hash.
The raw block output, transaction access entry, five decoded transaction records and two
transaction sums are supplied.
`encodeTransaction` builds envelopes for the five decoded variants.
`decodeTransaction` selects the wire schema and preserves the complete Codec error.
The transaction signing and full hashes query Keccak on their complete preimages.
The raw Amsterdam block carrier is supplied.
The remaining pipeline is scaffolding.
Spec guidance: `STFSpec/informal/modules/EthBlock.md`.
-/
