# `EthBlock`: block, transaction and receipt semantics; block execution

*Status: informal specification, draft.
Raw receipts and headers with their forward RLP models are supplied, along with receipt envelope variants, withdrawals and parameter records.
The nominal header and block error carriers, Block error adapters and F14 alias are supplied. Registered sender recovery is supplied on the admitted chain-ID domain.
Withdrawal has a certified SSZ dictionary, forward RLP model and named trie byte dictionary.
Block access list records have forward RLP models and a typed hash. The BAL builder initializer, index update, raw table mutations, standalone updater and materialization are supplied.
The raw block output, accumulator, raw block chain, recent hash helper and raw chain context are supplied. The transaction access entry, five decoded transaction records and two transaction sums are supplied.
The raw block configuration with the F8 deposit event topic and request tags, runner environment projection and raw intrinsic gas cost carrier are supplied. The Q141 typed header readers, Q144 produced-receipt certificate and configured deposit parser are supplied.
Calldata token count, deposit extraction, requests hash, logs bloom, both execution gas-fee calculations and the standalone header gas-limit and base-fee helpers are supplied.
Standalone intrinsic pricing, static admission, receipt production and envelope codecs, the nonce check, access-list classification, and transaction envelope codecs and hashes are supplied. Private checked entry and commitment composition is supplied around a caller-supplied body. The private transaction entry supplies R-PT steps 1–3 and retains the receipt certificate. Complete block execution remains open.
Date: 2026-12-22. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: interface findings F1, F2, F8, F14, F20 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: D3, D5, D8, D14, D18, D22, D23, D24, D25, D26, D27 · questions: B1, B8 (Q1), B14 (Q2), Q3, Q8, Q9, Q46, Q47, Q53, Q54, Q69, Q83, Q96, Q97, Q98, Q99, Q101, Q103, Q104, Q106, Q110, Q111, Q112, Q113, Q114, Q118, Q119, Q121, Q125, Q134, Q141, Q144.*

Conventions. Line references are to `src/ethereum/forks/amsterdam/` unless another path is given. **[V]** means read in the pinned source; **[I]** means an inference that has not been checked by running code. EELS `Uint` is `Nat`; `U64`, `U256`, `U32` are the `EthBase` fixed-width types. In `ethereum-types` 0.4.1, fixed-width constructors, `+` and `*` **raise `OverflowError`** when out of range, and every unsigned `-` raises when the result would be negative (`ethereum_types/numeric.py:44–47, 103–128`) [V]. Nothing wraps unless it calls `wrapping_*`. Where such a raise is reachable, this spec names it as an explicit constructor (§2.12). EELS `file:line` citations are at `59c1473d` except where marked and those listed in `STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0` (`tests-zkevm@v21.0.0`); verified observations are at `e1a316a0` unless marked as at `59c1473d` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthBlock` is layer L5 (ARCHITECTURE §2). It specifies the block-level types (headers, blocks, the five transaction types, receipts, logs, withdrawals, execution requests, block access lists), their signing and hashing, static and state-dependent transaction validity, header validation against the parent, and the block pipeline `executeBlock → applyBody → processTransaction`, including system calls, withdrawals, EIP-7685 requests, gas settlement and fee payment, receipts, the logs bloom, the transaction/receipt/withdrawal tries and the EIP-7928 block access list (BAL). It provides the seam `executeBlock {m} [Monad m] [KeccakQuery m] : … → PreState m → … → m (CheckedResult BlockError BlockDiff)` (§5), run in `BlockM m := CheckedT BlockError m` (F14; `CheckedT` is owned by `EthVmRunner`). Under the broad D5 scope every keccak here (signing and transaction hashes, sender addresses, the parent-header hash, the bloom, the BAL hash, the transaction/receipt/withdrawal trie roots and `emptyOmmerHash`) goes through `KeccakQuery`. The concrete reference uses `m := Id`. The concrete witness runtime instantiates the same seam at the internal F6 carrier (EthStateless R5). It is **fork-parametric**: every Amsterdam constant it needs arrives in a `BlockConfig` record (§5). `EthFork` supplies the Amsterdam value and the precompile table. It also defines the generic `stateTransition` over a state carrier, which `EthConformance` instantiates with the full-state backend for `blockchain_tests`.

## 2. Requirements

Each requirement has an identifier (R-…) so that tests and proofs can cite it. "Raises X" means the spec returns `.error` with the constructor listed in §5 for X. The first failing check decides the error (CONTRACT §4, failure precedence), so **check order is normative**.

### 2.1 Types and codecs

- **R-HDR.** `Header` must have the 23 Amsterdam fields, in RLP order (`blocks.py:72–270`): `parentHash`, `ommersHash`, `coinbase`, `stateRoot`, `transactionsRoot`, `receiptRoot`, `bloom : Bloom`, `difficulty : Nat`, `number : Nat`, `gasLimit : Nat`, `gasUsed : Nat`, `timestamp : U256`, `extraData : Bytes`, `prevRandao : Bytes32`, `nonce : Bytes8`, `baseFeePerGas : Nat`, `withdrawalsRoot`, `blobGasUsed : U64`, `excessBlobGas : U64`, `parentBeaconBlockRoot`, `requestsHash : Hash32`, `blockAccessListHash : Hash32` (EIP-7928), `slotNumber : U64` (EIP-7843). `PrevHeader` (bpo5, `forks/bpo5/blocks.py:71`) is the first 21 of these fields [V, by `diff`]. `ParentHeader := amsterdam Header | bpo5 PrevHeader` carries the parent everywhere EELS types `Header | PreviousHeader` (`fork.py:149, 425`). Its `rlp` must re-encode the variant it came from, because `validateHeader` hashes it (`fork.py:476`).
- **R-HDR typed readers (Q141).** Check the outer list shape and complete arity
  with `Rlp.toFields` before reading fields in the R-HDR order. Read the 21 common
  fields in one private helper. Amsterdam checks arity 23 before reading that
  prefix, then reads the BAL hash and slot number. Preserve the existing typed
  Codec shape, arity and first-field diagnostics. The readers retain arbitrary
  `extraData` and the complete raw field values. Ordinary header validation is
  R-VH. EthStateless R4 owns variant selection and the witness-chain effects.
- **R-BLK.** `Block = {header, transactions : Array BlockTx, ommers : Array Header, withdrawals : Array Withdrawal}` (`blocks.py:276`). `BlockTx := legacy LegacyTransaction | typed ByteArray` gives one entry of `Tuple[Bytes | LegacyTransaction, …]` (`blocks.py:308`). `Withdrawal = {index : U64, validatorIndex : U64, address, amount : U64}` (Gwei) (`blocks.py:38`).
- **R-TX.** The five transaction structures have exactly the EELS fields in source order (`transactions.py:89–490`). Q104 fixes the decoded payload and sequence types in §5. Legacy stores `v : U256` and each typed record stores `yParity : U256`. Blob and SetCode require an `Address` recipient. The other three use `Option Address` for `Bytes0 | Address`. SetCode uses `nonce : U64` and the other four use `nonce : U256`. SetCode stores `Array Authorization` with the `EthBase` field types, including its own `yParity : U8` (`fork_types.py:87`, G1).
- **R-TX-ENC.** `encodeTransaction` (`transactions.py:535`): legacy is returned as the structure (RLP-encoded where bytes are needed); type *k* ∈ {1,2,3,4} is `[k] ++ rlp tx`.
- **R-TX-DEC.** `decodeTransaction` (`:557`) on `typed b`: `b[0] ∈ {1,2,3,4}` decodes `b[1:]` as that type; `0xC0 ≤ b[0] ≤ 0xFE` decodes the whole of `b` as legacy; any other first byte in `0x00…0xBF` raises `TransactionTypeError b[0]`. Two branches are not EthereumExceptions: `b[0] = 0xFF` fails an `assert` (`:579`), and `b = []` fails with `IndexError` (`tx[0]`). The decoder gives both explicit `TxDecodeError` constructors [V]. A failed raw RLP parse or schema (`rlp.DecodingError` in the source) retains its Codec error locally. The Block caller attaches the index through `BlockError.txDecode`. **Scope of these errors.** On the complete guest path, an empty transaction is rejected first at `execution_engine/new_payload.py:104` (O6), and every other deterministic payload-transaction decode failure is consumed by `is_valid_versioned_hashes` (`new_payload.py:55–63`), which returns `False` and so gives O6 before `execute_block` runs; legacy payload bytes are also pre-decoded when the block is built (`validation_helpers.py:88–97`, G6). A **standalone** `executeBlock` (for example `blockchain_tests` through `stateTransition`) still raises its own decode errors (`TransactionTypeError` was reproduced), so the `txDecode` constructors are live and must not be removed. A host-resource failure (`RecursionError`, `MemoryError`) during `execute_block`'s repeated decode (`fork.py:827`) is not excluded by the first decode's success; it belongs to O12/DISC-001, not here.
- **R-RCPT.** `Receipt` stores an independent `Bool`, `Nat`, `Base.Bloom` and ordered `Array Vm.Core.Log` in §5 field order (`blocks.py:363–391`, D27). Q99 fixes the forward Receipt RLP model (§7). `EncodedReceipt` retains a complete legacy receipt or arbitrary typed bytes. `encodeReceipt tx r` (`blocks.py:394–414`) must return `[k] ++ rlp r` for a typed transaction of type *k* and the bare receipt for legacy. The only required caller of `decodeReceipt` (`blocks.py:417–436`) is `parseDepositRequests`. It decodes receipts this module produced. The standalone decoder checks one complete typed RLP payload or returns the original legacy record (§7).
- **R-HASH.** `getTransactionHash` is `keccak (rlp tx)` for legacy and `keccak bytes` for typed (`:1102`). The six signing hashes (`:942–1099`) must hash exactly these tuples:
  - pre-155: `(nonce, gasPrice, gas, to, value, data)`;
  - EIP-155: that tuple plus `(chainId, 0, 0)`;
  - EIP-2930: `0x01 ++ rlp (chainId, nonce, gasPrice, gas, to, value, data, accessList)`;
  - EIP-1559: `0x02 ++ …` with `maxPriorityFeePerGas, maxFeePerGas` in place of `gasPrice`;
  - EIP-4844: the 1559 tuple plus `(maxFeePerBlobGas, blobVersionedHashes)` under `0x03`;
  - EIP-7702: the 1559 tuple plus `authorizations` under `0x04`.

### 2.2 Signatures and senders

- **R-SIG.** `recoverSender tx` checks `0 < r < SECP256K1N` first and `0 < s ≤ SECP256K1N / 2` second. A failed check raises `invalidSignature`. It then selects the signing hash and recovery parity for the transaction type (`transactions.py:878–937`, [V at `59c1473d`]):
  - Legacy `v ∈ {27, 28}` uses `signingHashPre155 tx` and parity `v − 27`.
  - Other legacy values enter the protected branch. EELS asserts `v ≥ 35`, then computes `c := U64((v − 35) >> 1)` and parity `(v − 35) & 1` from the transaction's `v`. It uses `signingHash155 tx c`. R-PT admits the chain ID before block execution reaches this branch. Direct calls outside that domain are covered by §10.
  - Typed transactions require `yParity ∈ {0, 1}` before computing the transaction type's signing hash (R-HASH). Other parity values raise `invalidSignature`.
- **R-SENDER.** After R-SIG, recover the unprefixed 64-byte `x ‖ y` key. The source maps a failed curve-coordinate check or the recovery binding's `ValueError` to `InvalidSignatureError`. On success return `keccak(publicKey)[12:32]` through `KeccakQuery` (D5). The registered worker supplies the indexed error refinement on the admitted chain-ID domain. Section 10 records the open direct-call domain. EELS `crypto/elliptic_curve.py:26–76` and `transactions.py:939` [V at `59c1473d`].
- **R-CHAINID.** `chainId tx` reads the transaction chain ID for the separate admission step R-PT 3. For legacy, `v ∈ {27, 28}` gives `none`. For other `v < 35`, the source raises `InvalidSignatureError("bad v")`. For `v ≥ 35`, it returns `U64((v − 35) >> 1)` and raises `OverflowError` if the quotient is at least 2⁶⁴ ([V at `59c1473d`], from the checked `U64` constructor). The spec names this `BlockError.arith .chainIdOverflow`. Typed transactions return `some tx.chainId`. EELS `transactions.py:860–875`.

### 2.3 Intrinsic gas (R-IG, `calculate_intrinsic_cost`, `transactions.py:687–796`)

Read the raw destination, unsigned value and data for every transaction.
Legacy, access-list and fee-market transactions can carry the creation
marker. Blob and set-code destinations are addresses. Use the gas schedule
from `cfg.gas` and the access-list token counts from `cfg.tx`. EthFork R-F4
owns the Amsterdam gas schedule values. R-F3 owns the Amsterdam floor-token
counts.

- In a creation, the recipient charge is `CREATE_ACCESS` and the init-code
  charge is `initCodeCost cfg.runnerEnv.vm data.size`.
- A self-transfer has zero recipient and init-code charges. Another call
  pays `COLD_ACCOUNT_ACCESS` and adds `TX_VALUE_COST` when its value is
  nonzero. Its init-code charge is zero.
- The base is `TX_BASE` plus the recipient charge. Execution calldata
  counts each zero byte once and each nonzero byte four times
  (`:799–808`). Multiply the token count by the selected
  `TX_DATA_TOKEN_STANDARD`.
- Count each access-list address occurrence and each slot occurrence for
  both the execution prices and the independent floor-token counts.
  The four typed formats carry access lists. Multiply the summed floor
  tokens by the selected `TX_DATA_TOKEN_FLOOR` to obtain the access data
  surcharge. Add the surcharge to both results.
- Each set-code authorization occurrence contributes the supplied
  `EXECUTION_PER_AUTH_BASE_COST` to execution. The other formats have
  zero authorization charge. These zero branches and the empty sums use
  literal zero.
- Execution adds the base, init-code charge, calldata charge, execution
  access-list charge, access data surcharge and authorization charge.
  The calldata floor adds the base, `len(data) · TX_DATA_TOKEN_STANDARD ·
  TX_DATA_TOKEN_FLOOR` and the access data surcharge. At the pinned
  Amsterdam prices the calldata product specializes to `len(data) · 4 · 16`.

Q111 gives the full raw equation in §7. Source correspondence under
repricing uses the same live selectors as the supplied fields.
New-account state gas and delegation writes are charged in the top frame (G4).

### 2.4 Static validity (R-VT, `validate_transaction`, `transactions.py:587–684`)

Q113 is defined on every raw transaction and configuration of the types in §5.
Use the supplied sender. Check the following conditions in order.

1. `nonce.toNat ≥ 2^64 - 1` raises `nonceOverflow`. Use the full
   `U256` nonce for types 0–3 and the full `U64` nonce for set-code.
2. A creation with `data.size > cfg.limits.maxInitCodeSize` raises
   `initCodeTooLarge`. The pinned `MAX_INIT_CODE_SIZE` is 131072 bytes
   (`vm/interpreter.py:81`).
3. `gas > cfg.gas.txMaxTotalGasLimit` raises
   `transactionGasLimitExceeded`. The Amsterdam total cap is `2^32 - 1`.
4. For types 2–4, `maxFeePerGas < maxPriorityFeePerGas` raises
   `priorityFeeGreaterThanMaxFee`.
5. For blob transactions, an empty hash array raises `noBlobData`.
   A count above `cfg.tx.blobCountLimit` raises `blobCountExceeded`.
   Read the first byte of each supplied hash in array order. A byte
   other than `0x01` raises `invalidBlobVersionedHash`.
6. The source checks the blob and set-code recipient class at this point.
   The corresponding Lean carriers require an `Address`, so this guard
   is unreachable on their values. The existing
   `transactionTypeContractCreation` tag records the source error.
7. For set-code, an empty authorization array raises
   `emptyAuthorizationList`. Every typed source authorization is
   truthy, including an all-zero authorization, so `not any(auths)`
   tests emptiness.
8. Compute `calculateIntrinsicCost cfg tx sender` once. Compare the
   returned execution and calldata floor with the transaction gas and
   the separate `cfg.gas.txMaxGasLimit` in the following order. The
   Amsterdam execution cap is `2^24`. The four strict exceedances
   select these `insufficientTransactionGas` reasons.

   | Reason | Failing comparison |
   |---|---|
   | 0 | `gas < cost.execution` |
   | 1 | `gas < cost.calldataFloor` |
   | 2 | `cfg.gas.txMaxGasLimit < cost.execution` |
   | 3 | `cfg.gas.txMaxGasLimit < cost.calldataFloor` |

If every check passes, return the original complete pricing result.
Section 7 specifies the complete result and the successful bounds.

### 2.5 Inclusion checks (R-CT, `check_transaction`, `fork.py:481–625`), in order

1. Obtain the sender (R-SIG and R-SENDER, `fork.py:538`). The private registered entry uses `recoverAdmittedSender` with the chain-ID equation from R-PT.
2. Call `validateTransaction cfg tx sender` with the selected configuration.
3. A fresh `TxState` over the block state (`EthState`).
4. Compute the requested blob gas with the checked U64 calculation in
   EELS `vm/gas.py:936–954`. Propagate any failure before calling
   `checkBlockGasCapacity` (Q110, EthVmCore §§5 and 7). Supply `cfg.gas`, the selected U64 blob
   maximum, the block environment, the three exact counters from the
   output and the transaction's gas amounts. Provide the three local
   subtraction proofs from the counter transitions (§7). The caller maps
   rejection at the actual transaction index (§2.12). EELS reaches this
   check after the fresh transaction state and before the sender account
   read (`fork.py:538–546`).
5. `getAccount sender`. This is an observed read, and it can fail with `WitnessError` (O4).
6. Call `calculateEffectiveGasPrice tx baseFee` (Q106, §7). The caller maps either local error at the current transaction index (§2.12). The source reaches this step after the sender read and before the maximum fee and nonce checks (`fork.py:546–567`).
7. Compute `calculateMaxGasFee tx tx.gas` for the maximum execution gas fee (§7). For type 3, `check_max_fee_per_blob_gas` (`gas.py:1001`) raises `insufficientMaxFeePerBlobGas` if `maxFeePerBlobGas < blobGasPrice(header.excessBlobGas)`; then `maxGasFee += blobGas · maxFeePerBlobGas`. Lean caps the quote at `maxFeePerBlobGas + 1` for this strict comparison.
8. `checkNonce tx account.nonce` (`transactions.py:850–857`) returns `.error (.nonceMismatch true)` when the account nonce exceeds the transaction nonce. It returns `.error (.nonceMismatch false)` when the account nonce is smaller and `.ok ()` when they are equal.
9. `balance < maxGasFee + value` raises `insufficientBalance`.
10. `getCode` of the sender (observed code read; may fail with O4). If `codeHash ≠ EMPTY_CODE_HASH` and the code is not a valid EIP-7702 delegation (`vm/eoa_delegation.py:42`), it raises `invalidSender` (EIP-3607).
11. `allocate_evm_gas` (`gas.py:1105`); the access-list address and slot sets; `authorizations`. For a creation, `recipient = compute_contract_address sender account.nonce`. `accountsWithPaidWrites = {sender} ∪ ({recipient} if creation or value > 0)`. `txHash = keccak(encode tx)`. The result is `TransactionEnvironment` (G4 type).

Only a decoded set-code transaction contributes authorizations. Its
recipient is an `Address`, so environment assembly sets `isCreate` to
false on that branch. A creation with no authorizations remains admitted
at this boundary (Q121). EELS `transactions.py:448` and `fork.py:589–623`.

### 2.6 Header validation (R-VH, `validate_header`, `fork.py:424–478`), in order

1. `number < 1` raises `header .numberZero`.
2. `excessBlobGas ≠ calculate_excess_blob_gas parent` (`gas.py:886`) raises `header .excessBlobGas`. The helper reads `excessBlobGas`, `blobGasUsed` and `baseFeePerGas` from **either** parent variant. Its U64 arithmetic (`excess + used`, `used · (MAX − TARGET)`) can raise `OverflowError` on an adversarial parent, which is `BlockError.arith .excessBlobGasOverflow`. Lean caps the Taylor quote at the selected base-price comparison bound and proves the same checked result (§7, DISC-002).
3. `gasUsed > gasLimit` raises `header .gasUsedExceedsGasLimit`.
4. Call `calculateBaseFeePerGas` with `cfg.gas`, `cfg.block`, the
   child gas limit, parent gas limit, parent gas usage and parent fee.
   The caller supplies the four Q114 proofs in §5. The helper computes
   the parent target and then calls the Q103 limit check. A false check
   gives `BlockError.header .gasLimit` before the usage branches.
   Section 7 gives the complete calculation. On success, compare that
   fee with the child's supplied base fee and raise `header .baseFee`
   on a mismatch. EELS `fork.py:387–421,455–462`.
5. `timestamp ≤ parent.timestamp` raises `header .timestamp`.
6. `number ≠ parent.number + 1` raises `header .number`.
7. `len extraData > 32` raises `header .extraData`.
8. `difficulty ≠ 0` raises `header .difficulty`; `nonce ≠ 0⁸` raises `header .nonce`; `ommersHash ≠ EMPTY_OMMER_HASH` (`= keccak(rlp [])`, a `HashConsts` field) raises `header .ommersHash`.
9. `parentHash ≠ keccak(rlp parent)` raises `header .parentHash`, with the hash queried through `KeccakQuery` (D5). This is the CONTRACT §7 anchor.

`validateHeader` checks nothing else (Gaps: slot number, fork activation, timestamp upper bound).

### 2.7 Block execution (R-EB, `execute_block`, `fork.py:267–358`), in order

`executeBlock cfg consts` is the kernel: its caller supplies the constants record (F20), and the kernel neither calls `HashConsts.query` nor uses literals. `executeBlockStandalone` calls `HashConsts.query` once on entry, builds the pre-state with `mkPre consts`, then runs steps 1–9 below. The provider factory must use that same record and oracle interpretation. Each wrapper run acquires independently, without caching the record. A run that fails in steps 1–3 has still made the constant queries and called its factory.

`stateTransition cfg toPre apply chain block` first derives the parent header and block hashes, then calls `executeBlockStandalone` with the provider factory `fun consts ↦ pure (toPre chain.state consts)`.

1. `len (rlp block) > cfg.block.maxRlpBlockSize` [8 388 608] raises `rlpSizeExceeded` (EIP-7934).
2. `validateHeader cfg consts ctx.parentHeader header`.
3. `ommers ≠ []` raises `ommersNotEmpty`.
4. Build the `BlockState` over `preState` and `consts`. The block environment takes the chain ID and complete ordered history from `ctx` and its other nine fields from the header. Carry state and a fresh `BalBuilder` in the body accumulator.
5. Start `applyBody` with the empty block output from R-AB. Pass the final BAL index bound from admission to the body.
6. `diff := extractBlockDiff`. Compute `stateRoot := preState.stateRoot diff` (O4 errors propagate here, **before any root comparison**).
7. Compute the transaction root, receipt root, bloom, withdrawals root, requests hash and BAL hash.
8. Compare `max(blockGasUsed, blockStateGasUsed)` with `gasUsed` first (EIP-7778/8037). Then compare `transactionsRoot`, `stateRoot`, `receiptRoot`, `bloom`, `withdrawalsRoot`, `blobGasUsed`, `requestsHash` and `blockAccessListHash` in that order. Each has its own `…Mismatch` constructor.
9. Return `diff`.

The private `executeBlockThrough` composes admission with a supplied
body and the existing result checker (§7). Admission rejection ends
the action before the body. The body receives the prepared environment,
accumulator and final BAL bound. Each reached body error retains its
F14 layer (§2.12). Only body success runs the result checker, once, on
the returned accumulator. The receipt-certified body entry gives the
supplied body the initial receipt production proof, zero cumulative gas
and the environment's gas-limit equation. The production body and
public callers remain open.

### 2.8 Body (R-AB, `apply_body`, `fork.py:783–852`), in order

Initialize the block output before the first system call (`fork.py:813–819`).
Start the four gas counters at zero, with empty transaction, receipt and
withdrawal value arrays, an empty log rope, and empty requests and BAL.
The arrays represent the source's empty unsecured tries and empty receipt-key
tuple (`vm/__init__.py:98–114`).

1. `processUncheckedSystemTransaction beaconRoots parentBeaconBlockRoot` (EIP-4788), at BAL index 0.
2. `processUncheckedSystemTransaction historyStorage blockHashes.last` (EIP-2935). An empty `blockHashes` is `IndexError` in EELS; the spec names it `missingParentHash`. It is unreachable on the guest path, where O3a precedes it.
3. For each `i`, **decode transaction `i` lazily and then process it**. EELS uses `map`, so a decode failure of transaction `i` occurs after transactions `< i` have executed.
4. Set the BAL index to `n + 1`.
5. `processWithdrawals`.
6. `processGeneralPurposeRequests`.
7. `bal := buildBlockAccessList builder blockState`.
8. Call `validateBlockAccessListGasLimit bal blockEnv.blockGasLimit
   cfg.gas.blockAccessListItem positive`. The body caller supplies
   `positive : 0 < cfg.gas.blockAccessListItem` (Q101). The block environment
   gets this limit from the header in R-EB. EELS
   `src/ethereum/forks/amsterdam/fork.py:306,842–850`.

**System calls** (`:665–780`). An unchecked call runs `process_top_level` with `origin = cfg.system.systemAddress` (source `SYSTEM_ADDRESS`, F8), value 0, `gasLimit = executionGrant = cfg.system.txGas` [30 M], state reservoir `STORAGE_SET · 16` [97 920 · 16], zero floor, no access lists, no paid writes, `effectiveGasPrice = baseFee`, `indexInBlock = txHash = none`. It invokes `processTopLevelChecked cfg.runnerEnv`, supplying the same configured address to the emitter context for system and user calls (F8). It then incorporates its state into the block (BAL update, then merge). No gas is added to block counters; no nonce is changed and no fee is charged. A checked call first reads the target's code through a throwaway, never-incorporated `TxState`, so that code deployed earlier in the same block is visible (`:689–701`). Empty code raises `systemContractNoCode addr`. It then makes the unchecked call, and any frame error raises `systemContractFailed addr`.

### 2.9 Transaction processing (R-PT, `process_transaction`, `:1004–1093`), in order

1. The BAL index is set to `i + 1`.
2. `trieSet txTrie (rlp i) (encode tx)`.
3. Compute `chainId tx` (R-CHAINID). Propagate an extraction failure. If it returns `some actual` and `actual ≠ blockEnv.chainId`, raise `wrongChainId expected actual`, where `expected = blockEnv.chainId`. EELS `fork.py:1044–1049`.
4. Run `checkTransaction` (R-CT). The BAL index and trie writes therefore precede chain-ID admission, and every failure in step 3 precedes sender recovery. EELS `fork.py:1034–1051`.
5. `updateSenderState` (`:924`): the nonce is incremented and `balance := balance − gas·effectivePrice − blobFee`, where `blobFee = blobGas · blobGasPrice(excess)`. The **actual** blob price is charged, not the cap.
6. `processTopLevelChecked cfg.runnerEnv` (G4 runner, with the precompile table, three-field VmConfig and `cfg.system.systemAddress`, F8).
7. `settle_transaction_gas` (`gas.py:1163`, G4): `before = gas − gasLeft − stateGasLeft`; `refund = min(before / 5, refundCounter)`; `gasUsed = max(before − refund, floor)`; `stateUsed = max(0, stateGasUsed)`; `execUsed = max(before − stateUsed, floor)`; `gasLeft' = gas − gasUsed`.
8. `disburseGasFees` (`:965`): `createEther origin (gasLeft' · price)` and then `createEther coinbase (gasUsed · (price − baseFee))`. Both are applied even when the amount is 0. [I] This is a touch whose BAL/state effect is `EthState`'s `create_ether` contract.
9. `blockGasUsed += execUsed` (pre-refund, EIP-7778); `blockStateGasUsed += stateUsed`; `blobGasUsed += blobGas`; `cumulativeGasUsed += gasUsed` (post-refund).
10. Produce the receipt with `makeReceipt tx error cumulativeGasUsed logs` (§§3–5 and 7),
    using the runner's frame error and the post-settlement cumulative gas.
    Derive `receiptKey := rlp i` and append it to the receipt key sequence.
    Then run `trieSet receiptTrie receiptKey receipt`. EELS `fork.py:1072–1084`.
11. `blockLogs ++= logs`.
12. Each address in `accountsToDelete` gets `clearAccountPreservingBalance` (EIP-6780/8246).
13. `updateBuilderFromTx`, then `incorporateTxIntoBlock` (§8 seam; this order is required).

### 2.10 Withdrawals, requests, bloom, tries

The ascending wire tag order and literal tag bytes in R-RQ describe the
selected Amsterdam source behavior.

- **R-WD** (`:1096–1115`). One `TxState` covers all withdrawals. For each `i`, `trieSet wdTrie (rlp i) (rlp wd)` and `createEther wd.address (amount · 10⁹)`. Then incorporate once, at BAL index `n + 1`.
- **R-RQ** (EIP-7685, `:855–921`; `requests.py`). The requests are built in ascending type order:
  1. deposits: scan the receipts **in the recorded receipt_keys order (transaction order, not sorted RLP keys)**, decoding each (Q144), for logs whose `address = cfg.system.depositContract` and whose `topics[0] = DEPOSIT_EVENT_SIGNATURE_HASH`. Each such log gives `extractDepositData data`, and the results are concatenated. They are appended as `0x00 ++ concat` only if non-empty;
  2. four checked system calls with empty calldata: withdrawal requests `0x01` (EIP-7002), consolidations `0x02` (EIP-7251), builder deposits `0x03` and builder exits `0x04` (**EIP-8282, present at the pin**). Each appends `type ++ returnData` if the return data is non-empty.

  The raw F8 action preserves semantic group order for every supplied
  tag record. The deposit scan reads `cfg.system.depositContract` and
  `cfg.depositEventSignatureHash` for its address and first-topic tests.
  Append a nonempty deposit result with `cfg.requestTags.deposit`. Run the
  four checked calls with empty calldata in withdrawal, consolidation,
  builder-deposit and builder-exit order. Use `cfg.requestTags.withdrawal`,
  `cfg.requestTags.consolidation`, `cfg.requestTags.builderDeposit` and
  `cfg.requestTags.builderExit` respectively. After each successful call,
  append one tag byte and its complete nonempty return body before the
  next call. Preserve preexisting entries and any earlier appends. An
  empty result still reaches later calls. A deposit or checked-call
  failure stops the sequence at that point. EELS `requests.py:274–304`
  and `fork.py:870–920`.

  `extractDepositData` (`requests.py:170`) raises `deposit .length` unless `len = 576`. Then it checks the five head offsets against `160, 256, 320, 384, 512` and the five length words against `48, 32, 8, 96, 8`, in that order, each with its own `deposit` constructor. It returns `pubkey ++ wc ++ amount ++ sig ++ index` (192 bytes). `computeRequestsHash rs = sha256 (concat (map sha256 rs))` (`:307–328`), using every complete 32-byte inner digest in supplied list order. The standalone hash does not filter, sort, deduplicate or validate request prefixes; those production rules belong to the caller. Empty requests are retained. The existing pure `EthHash.sha256` provider applies; D5 adds no SHA query effect. All finite inputs use Q46's total extension; source/FIPS agreement separately requires every inner `8 * request.size < 2^64` and outer `8 * (32 * rs.length) < 2^64`, plus host/API premises, with no new runtime guard.
- **R-BLOOM** (`bloom.py:29–87`). For each log, add its address and then each topic. For each entry `h = keccak e` and each `j ∈ {0, 2, 4}`: `b = be16(h[j..j+2]) & 0x7FF`, then set bit `7 − (i mod 8)` of byte `i / 8`, where `i = 0x7FF − b`.
- **R-TRIE.** Transaction, receipt and withdrawal roots are the **unsecured** MPT roots (`EthCommit`) of `rlp i ↦ value`. All three source tries have default `None` (`vm/__init__.py:101–111`), distinct from empty Bytes. EthBlock owns the Q53 value interpretations (Q97 and Q125): `encodeTransaction` leaves legacy records for one RLP encoding and returns typed envelopes as Bytes (`transactions.py:535–554`); receipts likewise use legacy records or typed Bytes (`blocks.py:394–414`, `fork.py:628–662,1073–1084`); withdrawals actually enter the trie as already-RLP Bytes (`fork.py:1106–1111`). C10 returns every actual Bytes value unchanged, including typed envelopes and withdrawal encodings, so no extra RLP layer is added. Dense arrays (§5–§6) store these final encodings once. Their root composition uses EthCommit's existing `root`/`mathRoot` with the stored context's F20 empty root; typed calls supply lawful byte keys, `secured = false` and stored-value `PrepareSafe` (Q53), not just default inequality.

### 2.11 Block access list (R-BAL, EIP-7928, `block_access_lists.py`)

- **Raw builder mutations** (Q112, `:351–622`). Each storage write,
  balance, nonce or code change and each corresponding removal takes its
  own `U32` index. It can differ from the current index stored in the
  builder. A storage read takes an address and slot. A touched-account
  update takes an address. Every mutation preserves the stored index
  and both memos.
  Section 7 specifies the selected map changes and untouched entries.
- **Builder updates** (Q118, `update_builder_from_tx`, `:765–824`).
  They run before incorporation, at the builder's current index `idx`:
  index 0 for the system calls, `i + 1` for transaction `i`, and `n + 1`
  for withdrawals and request calls. Several incorporations can share an
  index. Pass `idx` explicitly to the Q112 indexed mutations. The first
  use of an account or slot at that index captures the pre-value from
  the unmerged block overlay and supplied State reads. Reuse that memo
  on later visits, including a captured absent account or zero slot.
  Process accounts in recorded order. For each account, handle balance,
  then the changed nonce with checked U64 conversion, then code.
  Code lookup on a change supplies both the bytes and the observed
  transaction state. Process storage after the account visits, using the
  recorded address and live slot orders. Section 7 gives the raw lookup
  and first-failure contract and the source correspondence premises.
- **Build** (`:827`). Add every block-level storage read (`addStorageRead`), then every account read as touched. Then `build` (`:625`). Each account has storage changes sorted by slot, each slot's changes sorted by index, **storage reads minus written slots** sorted ascending, and balance, nonce and code changes each sorted by index. Accounts are sorted by address, compared as bytes, lexicographically.
- **Hash.** Query Keccak once on the complete typed RLP bytes (`:850–856`, §3).
- **Gas limit.** Count each outer entry once. For each entry, also count each
  key in the union of its storage-change keys and its storage-read keys once.
  Start a fresh union for each entry, including repeated addresses. Compare
  the resulting count with the allowance at the selected positive price
  (Q101, §7). EELS
  `src/ethereum/forks/amsterdam/block_access_lists.py:859–892`.
- The BAL is **checked only through its hash** against `header.blockAccessListHash`. On the stateless path, that hash is `keccak(payload.block_access_list)` (`execution_engine/validation_helpers.py:79`, G6). EELS never decodes the supplied BAL.

### 2.12 Failure mapping

Classification follows the first reference handler that consumes the failure (D14; CONTRACT §4):
- **Admission.** Every `InvalidTransaction` raised by admission (R-VT, R-CT, R-PT 3) is fatal to the block (`BlockError.invalidTransaction i e`): O7.
- **Invalid block.** Every `InvalidBlock` raise site is its own `BlockError` constructor: O6.
- **Effective gas price (Q106).** The R-CT caller attaches the actual
  transaction index `i`. Map `.gasPriceBelowBaseFee` to
  `BlockError.gasPriceBelowBaseFee i` (O6). Map
  `.insufficientMaxFeePerGas maxFee baseFee` to
  `BlockError.invalidTransaction i (TxError.insufficientMaxFeePerGas maxFee baseFee)`
  (O7). These map the source's plain `InvalidBlock` and typed
  `InsufficientMaxFeePerGasError`, respectively. The premise for reaching
  the typed capped exception is in §7. The EEST label is warning-only (§10, Q9).
- **Block gas capacity (Q110).** At the actual index `i`, map `.executionLimit`
  and `.stateLimit` to `BlockError.invalidTransaction i` with
  `TxError.gasUsedExceedsLimit .execution` and
  `TxError.gasUsedExceedsLimit .state`, respectively. Map `.blobLimit` to
  `BlockError.invalidTransaction i TxError.blobGasLimitExceeded`. These
  are the ordinary O7 outcomes. Reachability and O13 classification of a
  raw subtraction fault remain open.
- **Transaction decoding** (`BlockError.txDecode`, R-TX-DEC): on the guest path every deterministic decode failure is consumed earlier and is O6; on a standalone `executeBlock` the constructors are live (scope in R-TX-DEC).
- **Frames.** Reverts and halts are data (O8/O9), never errors.
- **Witness.** `WitnessError` from `PreState` lookups or the root is `BlockError.witness` (O4, D8).
- **BAL incorporation (Q119).** The pure adapter maps a reached
  Q118 nonce failure to `BlockError.balNonceOverflow address nonce` and
  passes a local State error through `BlockError.ofStateError`. The
  checked nonce conversion follows balance and precedes code. An error
  stops incorporation before the State merge and reset. The caller
  still owes the adapter use, nonce reachability and CONTRACT O13
  classification. EELS `src/ethereum/forks/amsterdam/block_access_lists.py:765–824`
  and `src/ethereum/forks/amsterdam/state_tracker.py:823–858`.
- **Deterministic Python runtime faults** raised during block execution and consumed by the inner catch-all (`OverflowError`, `IndexError`, `AssertionError`) are **CONTRACT O13** members: the output is the existing `(root, false, chain_id, 0x1501)`, and each reachable site has its own named constructor: `arith .chainIdOverflow` (`transactions.py:873`, probe-witnessed), `arith .excessBlobGasOverflow` (`vm/gas.py:916, 930`, argued reachable), `state .balanceOverflow` (`state_tracker.py:644, 668`, argued reachable), and, through `vmFault`, `ancestorHashUnavailable` (`vm/instructions/block.py:58`, fixture-witnessed) and `u256Overflow .blobBaseFee` (`vm/instructions/environment.py:607`, argued reachable). `missingParentHash` is unreachable on the guest path (O3a precedes it) but live for a standalone `executeBlock`. There is no catch-all constructor; an unlisted site is a gap (B14).
- **Host resources** (`RecursionError`, `MemoryError`) are O12, not O13, and remain unresolved (DISC-001).

**Pinned blob final-addition bound.** In EELS `vm/gas.py:916–930`, let `x` and `y` be the U64 parent excess and used gas. A successful initial sum gives `x + y < 2^64`. At the pinned schedule, `21 − 14 = 7`; after the checked product succeeds, `floor(7*y/21) ≤ y`, so `x + floor(7*y/21) ≤ x + y < 2^64`. The final addition at `:929` therefore cannot itself overflow after that successful prefix. The initial sum at `:916` and the intermediate product at `:930` can still overflow, and the product is checked before division.

## 3. EELS source map

Parameter constants of `fork.py`, `transactions.py` and `requests.py`, together with `apply_fork` and `FORK_CRITERIA`, are claimed by `EthFork` (their Amsterdam values); `EthBlock` consumes them through `BlockConfig`. The exception classes of `forks/amsterdam/exceptions.py` and the shared `exceptions.py` become `TxError`/`BlockError` constructors (§5).

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `forks/amsterdam/fork.py::EMPTY_OMMER_HASH` | 102 | `HashConsts.emptyOmmerHash` (`EthBase`) | `keccak256 (rlp [])`, supplied by the caller under F20 (D5, F2); the literal `1dcc4de8…9347` (computed at pin) is its `Id` value, checked by `#guard` |
| `forks/amsterdam/fork.py::GWEI_TO_WEI` | 113 | private `WithdrawalScale` in `STFSpec/Block/ApplyBody.lean` | Caller-supplied `U256` factor whose value is exactly 10^9. It converts withdrawal amounts. |
| `forks/amsterdam/fork.py::ChainContext` | 138–150 | `ChainContext` | Supplied raw chain ID, ordered block hashes and parent variant (§§3–7). |
| `forks/amsterdam/fork.py::BlockChain` | 155–163 | `BlockChain σ` | Supplied raw full-state driver data with a class-free state carrier (§§3–7). |
| `forks/amsterdam/fork.py::get_last_256_block_hashes` | 188–225 | `getLast256BlockHashes` | Supplied ordered parent-hash suffix and one latest header hash. An empty history returns an empty array without a query (§§4 and 7). |
| `forks/amsterdam/fork.py::state_transition` | 228 | `stateTransition` | full-state path only (blockchain_tests) |
| `forks/amsterdam/fork.py::execute_block` | 267–358 | Private `executeBlockThrough` and `executeBlockThroughReceiptEntry` in `STFSpec/Block/ExecuteBlock.lean` | Supplies admission and fresh state, the prepared body input, a supplied body action at :319–323 and the existing result checker at :324–358. Preserves both checked result layers. The production body and public entries remain open. See §§4 and 7. |
| R-EB/R-AB body entry | `fork.py:301–323,813–819`, `vm/__init__.py:43–61,98–114` and `block_access_lists.py:305–333` | Private `blockEnvironmentAtEntry`, `initialBodyAccumulator`, `prepareBlockBody` and `prepareReceiptBody` in `STFSpec/Block/ExecuteBlock.lean` | Pure body entry supplies all eleven environment fields, the admitted state, the empty output and index-zero builder, and the admitted final BAL index proof. The receipt-certified body entry also carries its initial receipt and gas proofs (§§4 and 7). |
| R-EB final commitments | `fork.py:324–358` | Private `checkBlockExecutionResultWithRoot` and `checkBlockExecutionResult` in `STFSpec/Block/ExecuteBlock.lean` | Extracts the exact reached diff, runs the installed root action through the wrapper, then computes and checks the remaining commitments. The state-backed equation returns the state reached by the action (§7). |
| R-AB system calls, transaction loop and suffix | `fork.py:815–850` | Private `applyReceiptBodyThrough` in `STFSpec/Block/ApplyBody.lean` | Uses the unchecked system action and the existing lazy scan. Carries the certificate from the supplied transaction action to the withdrawal, request and BAL suffix (§7). |
| R-AB final index, withdrawals and BAL | `fork.py:830–850` | Private `finishBodyThrough` in `STFSpec/Block/ApplyBody.lean` | Accepts the supplied final-index bound and positive BAL price. Stores the complete withdrawal encodings, proceeds through R-RQ and validates the BAL from the reached accumulator. |
| R-RQ ordered execution requests | `fork.py:855–920` and `requests.py:274–304` | Private `processRequestsWith` and `processGeneralPurposeRequestsThrough` in `STFSpec/Block/ApplyBody.lean` | Scans the certified receipt array before the four checked system actions with empty calldata. Appends the configured tag and exact bytes for each nonempty group. |
| `forks/amsterdam/fork.py::calculate_base_fee_per_gas` | 361–421 | `calculateBaseFeePerGas` | Supplied Q114 two-record helper with the four local proof arguments. The Lean equation follows the source by computing the target before the Q103 limit check. It returns `BlockError.header .gasLimit` on its false result. |
| `forks/amsterdam/fork.py::validate_header` | 424–478 | `validateHeader`, `HeaderError` | The private Amsterdam-domain validator in `STFSpec/Block/ExecuteBlock.lean` checks R-VH in order, preserving the gas-limit rejection at `:389` and the checked blob arithmetic in `vm/gas.py:886–934`. Private block admission calls it after the size check. |
| `forks/amsterdam/fork.py::check_transaction` | 481–625 | Private `beginTransactionAdmission` for lines 538–540 | The prefix consumes the R-PT chain-ID proof and runs the supplied recovery once. It maps the first static rejection at the transaction index or returns the admitted sender and intrinsic cost with fresh transaction state. The private `checkCapacityThenRead` covers lines 542–546. It maps the first capacity rejection at the same index and reads the sender only after capacity succeeds. Section 7 gives both complete branch equations and their local bounds. The private `priceAndCheckPayer` covers lines 548–570. It selects the effective price, checks the blob fee cap against the blob gas price when applicable, then checks the nonce and the balance. The private `beginAdmissionThroughPricing` carries the reached account and tracker through success (§§4 and 7). The private `checkPayerCode` covers lines 571–575, and the reached code check precedes allocation and environment construction. The private `buildAdmittedTransactionEnvironment` covers lines 577–624. The private `checkRegisteredTransaction` returns the environment, initial paid writes and reached tracker (§§4 and 7). The private `buildCertifiedTransactionEnvironment` also carries the selected gas limit, effective price, calldata floor and state gas reservoir, and erasure preserves the complete action (§7). |
| `forks/amsterdam/fork.py::make_receipt` | 628–662 | `makeReceipt` | Supplied standalone receipt production from the frame error, cumulative gas and logs (§§4 and 7). The private settlement worker certifies the produced bytes at `:1072–1075`. The actual runner and scan still need their bounds. |
| `forks/amsterdam/fork.py::process_checked_system_transaction` | 665–721 | `processCheckedSystemTransaction` in `STFSpec/Block/ApplyBody.lean` | Private action with a throwaway code precheck, followed by the unchecked action on the original accumulator (§§4 and 7). The private R-RQ specialization calls it for all four configured request contracts. |
| `forks/amsterdam/fork.py::process_unchecked_system_transaction` | 724–780 | `processUncheckedSystemTransaction` in `STFSpec/Block/ApplyBody.lean` | Private action over a supplied checked runner. It builds the system transaction context, updates the BAL before merging state, and returns the complete nominal output and unchanged block output (§§4 and 7). The actual runner binding remains open. |
| `forks/amsterdam/fork.py::apply_body` | 783–852 | `BlockAcc`, `applyBody` | The private `applyBodyPrefix` in `STFSpec/Block/ApplyBody.lean` supplies the order at :815–828. `finishBodyThrough` supplies the final index, withdrawals, requests and BAL stages at :830–850. The complete caller, which connects the prepared accumulator, actual runner and receipt certificate to these stages, remains open. |
| `forks/amsterdam/fork.py::process_general_purpose_requests` | 855–920 | Private `processGeneralPurposeRequestsThrough` in `STFSpec/Block/ApplyBody.lean` | EIP-7685 and EIP-8282. The supplied runner gets the configured checked calls in order after the certified deposit scan. |
| `forks/amsterdam/fork.py::update_sender_state` | 924–962 | Private `prepareRegisteredDebitId` and `debitPricedPayer` in `STFSpec/Block/ApplyBody.lean` | The concrete registered path builds the environment and rereads the admitted payer. It increments the nonce before deducting execution and blob fees. The call site in `process_transaction` is lines 1051–1053 (§§4 and 7). The private `fundAfterPayerChecks` runs the environment queries of lines 577–624 before the supplied certified payer reread and debit. Success carries the original balance and three local settlement bounds (§§4 and 7). |
| `forks/amsterdam/fork.py::disburse_gas_fees` | 965 | `disburseGasFees` |  |
| `forks/amsterdam/fork.py::process_transaction` | 1034–1049,1055–1093 | Private `prepareIndexedTransaction`, `prepareIndexedReceiptTransaction`, `executeReachedRegistered`, `settleReachedRegistered` and `processRegisteredAtState` in `STFSpec/Block/ApplyBody.lean` | Registration sets the index and appends the dense transaction value before the chain-ID guard. The receipt form carries the certificate and successful chain-ID equation. The checked handoff runs a supplied executor from the funded tracker and settles on the reached tracker. The production body still needs the actual executor and proofs of its reached bounds (§§4 and 7). |
| `forks/amsterdam/fork.py::process_withdrawals` | 1096–1115 | `processWithdrawals` and private `applyWithdrawalBatch` | The private worker supplies ordered withdrawal values and credits, one BAL update at the supplied index, and one incorporation. The private suffix supplies the bounded index `n + 1` and attaches the encoded array. The complete body caller supplies the scale and index bound (§§4 and 7). |
| `forks/amsterdam/fork.py::check_gas_limit` | 1118 | `STFSpec.Block.checkGasLimit` | Discharged on the Q103 positive-factor domain. See the source-to-Lean row below. |
| `forks/amsterdam/blocks.py::Withdrawal` | 38–66 | `Withdrawal` | raw carrier, forward RLP model and certified SSZ dictionary supplied below |
| `forks/amsterdam/blocks.py::Header` | 72 | `Header` | raw 23-field carrier supplied below |
| `forks/amsterdam/blocks.py::Block` | 276–324 | `Block` | The four raw fields use the supplied `Header`, `BlockTx` and `Withdrawal` carriers. |
| `forks/amsterdam/blocks.py::Log` | 330 | `Vm.Core.Log` | reused in `Receipt` (D27) |
| `forks/amsterdam/blocks.py::Receipt` | 363–391 | `Receipt` | raw carrier supplied below |
| `forks/amsterdam/blocks.py::encode_receipt` | 394–414 | `encodeReceipt` in `STFSpec/Block/ReceiptEnvelope.lean`, exported by Block | Supplies all five envelopes on raw decoded transactions and receipts. See §7 for the exact result and §4 for the complete controls. |
| `forks/amsterdam/blocks.py::decode_receipt` | 417–436 | `decodeReceipt` in `STFSpec/Block/ReceiptEnvelope.lean`, exported by Block | Supplied pure envelope inverse on produced receipts (Q47 for the typed wire). The configured deposit parser reads produced values through the private `decodeReceiptValue`, which uses this inverse on typed wires and the legacy RLP reader on legacy wires. The private request stage calls the configured parser. The producer's receipt certificate proof remains open. See §§4 and 7. |
| `forks/bpo5/blocks.py::Withdrawal` | 37 | — | unused: only the bpo5 `Header` is decoded (`stateless.py:227`) |
| `forks/bpo5/blocks.py::Header` | 71 | `PrevHeader` | raw 21-field parent carrier supplied below |
| `forks/bpo5/blocks.py::Block` | 253 | — | unused: only the bpo5 `Header` is decoded (`stateless.py:227`) |
| `forks/bpo5/blocks.py::Log` | 307 | — | unused: only the bpo5 `Header` is decoded (`stateless.py:227`) |
| `forks/bpo5/blocks.py::Receipt` | 340 | — | unused: only the bpo5 `Header` is decoded (`stateless.py:227`) |
| `forks/bpo5/blocks.py::encode_receipt` | 370 | — | unused: only the bpo5 `Header` is decoded (`stateless.py:227`) |
| `forks/bpo5/blocks.py::decode_receipt` | 393 | — | unused: only the bpo5 `Header` is decoded (`stateless.py:227`) |
| `forks/amsterdam/transactions.py::IntrinsicGasCost` | 43–55 | `IntrinsicGasCost` | Raw carrier supplied below. |
| `forks/amsterdam/transactions.py::VERSIONED_HASH_VERSION_KZG` | 64 | `versionedHashVersionKzg` | `0x01` |
| `forks/amsterdam/transactions.py::LegacyTransaction` | 89–143 | `STFSpec.Block.LegacyTransaction` | Raw nine-field carrier supplied below |
| `forks/amsterdam/transactions.py::Access` | 152–166 | `STFSpec.Block.Access` | Raw two-field carrier supplied below |
| `forks/amsterdam/transactions.py::AccessListTransaction` | 172–236 | `STFSpec.Block.AccessListTransaction` | Raw eleven-field carrier supplied below |
| `forks/amsterdam/transactions.py::FeeMarketTransaction` | 245–314 | `STFSpec.Block.FeeMarketTransaction` | Raw twelve-field carrier supplied below |
| `forks/amsterdam/transactions.py::BlobTransaction` | 323–403 | `STFSpec.Block.BlobTransaction` | Raw fourteen-field carrier supplied below |
| `forks/amsterdam/transactions.py::SetCodeTransaction` | 412–487 | `STFSpec.Block.SetCodeTransaction` | Raw thirteen-field carrier supplied below |
| `forks/amsterdam/transactions.py::encode_transaction` | 535–554 | `encodeTransaction` | Supplied legacy identity and tags 1–4 with one complete typed RLP body. |
| `forks/amsterdam/transactions.py::decode_transaction` | 557–584 | `decodeTransaction` in `STFSpec/Block/TransactionEnvelope.lean`, exported by Block | Supplied legacy identity, raw dispatch and private typed schemas. See §7 for error order and §4 for controls. |
| `forks/amsterdam/transactions.py::validate_transaction` | 587–684 | `validateTransaction` | Supplied Q113 operation with the ordered complete result and local success bounds (§7). |
| `forks/amsterdam/transactions.py::calculate_intrinsic_cost` | 687–796 | `calculateIntrinsicCost` | The pure Q111 helper and its single complete result law are supplied. Q113 calls it for static admission. Inclusion integration remains open. |
| `forks/amsterdam/transactions.py::count_tokens_in_data` | 799–809 | `countTokensInData : ByteArray → Nat` | Supplied on every finite input; whole result law and validation below |
| `forks/amsterdam/transactions.py::calculate_effective_gas_price` | 811–837 | `calculateEffectiveGasPrice` (Q106) | Supplied through the Block facade. Section 7 gives the whole result law. The inclusion caller maps any local price error at the actual index (§2.12). |
| `forks/amsterdam/transactions.py::calculate_max_gas_fee` | 840–847 | `calculateMaxGasFee : Transaction → Nat → Nat` | **Discharged.** Accept every raw decoded variant and supplied natural execution gas limit. Return the exact limit times the selected cap, with no state effects or failure. Private whole-result equations and complete pinned comparisons are in §§4 and 7. R-CT passes the stored gas as the limit at `fork.py:551`. |
| `forks/amsterdam/transactions.py::check_nonce` | 850–857 | `checkNonce : Transaction → Nat → Except TxError Unit` | **Discharged.** Pure comparison on every raw transaction and supplied sender nonce. The exact ordered results are in §7 and the private equations and source comparisons in §4. R-CT passes the sender account nonce after fee checks at `fork.py:567`. |
| `forks/amsterdam/transactions.py::chain_id` | 860–875 | Private `transactionChainIdAt` in `STFSpec/Block/ApplyBody.lean` | The reached R-PT reader includes the checked U64 conversion and indexed extraction error. The standalone `chainId` remains open. |
| `forks/amsterdam/transactions.py::recover_sender` | 878–939 | Private `recoverAdmittedSender` in `STFSpec/Block/ApplyBody.lean` | Checks scalars and parity in source order. The registered continuation uses the admitted chain and the actual index. The transaction-only `recoverSender` domain remains open (§10). |
| `forks/amsterdam/transactions.py::signing_hash_pre155` | 942–963 | `signingHashPre155` | Supplied R-HASH. See §§4 and 7. |
| `forks/amsterdam/transactions.py::signing_hash_155` | 966–989 | `signingHash155` | Supplied R-HASH. See §§4 and 7. |
| `forks/amsterdam/transactions.py::signing_hash_2930` | 992–1015 | `signingHash2930` | Supplied R-HASH. See §§4 and 7. |
| `forks/amsterdam/transactions.py::signing_hash_1559` | 1018–1042 | `signingHash1559` | Supplied R-HASH. See §§4 and 7. |
| `forks/amsterdam/transactions.py::signing_hash_4844` | 1045–1071 | `signingHash4844` | Supplied R-HASH. See §§4 and 7. |
| `forks/amsterdam/transactions.py::signing_hash_7702` | 1074–1099 | `signingHash7702` | Supplied R-HASH. See §§4 and 7. |
| `forks/amsterdam/transactions.py::get_transaction_hash` | 1102–1115 | `getTransactionHash` | Supplied R-HASH. See §§4 and 7. |
| `forks/amsterdam/transactions.py::has_access_list` | 1118–1129 | `hasAccessList` | Supplied. Classify the raw decoded variant by whether its format carries an access-list field. The source union is at `:505–510`. |
| `forks/amsterdam/bloom.py::add_to_bloom` | 29 | private `addToBloom` in `LogsBloom.lean` | packed 256-byte builder; full ordinary refinement below |
| `forks/amsterdam/bloom.py::logs_bloom` | 62 | `logsBloom` | complete generic action, empty and sequential-append laws supplied below |
| `DEPOSIT_EVENT_SIGNATURE_HASH` ([EthFork §3](EthFork.md#3-eels-source-map)) | 60–62 | `cfg.depositEventSignatureHash` | F8 selects the field. EthFork supplies the value and complete byte proof. The private R-RQ action uses it through the configured parser. |
| Execution request identifiers ([EthFork §3](EthFork.md#3-eels-source-map)) | 71, 78, 86, 93, 100 | `cfg.requestTags` | F8 selects the raw record and field. R-RQ owns omission and the ordered append action. |
| `forks/amsterdam/requests.py::DEPOSIT_EVENT_LENGTH` | 108 | literal `576` in `extractDepositData`; no public declaration | 576 |
| `forks/amsterdam/requests.py::PUBKEY_OFFSET` | 114 | literal `160` in `extractDepositData`; no public declaration | 160 |
| `forks/amsterdam/requests.py::WITHDRAWAL_CREDENTIALS_OFFSET` | 120 | literal `256` in `extractDepositData`; no public declaration | 256 |
| `forks/amsterdam/requests.py::AMOUNT_OFFSET` | 126 | literal `320` in `extractDepositData`; no public declaration | 320 |
| `forks/amsterdam/requests.py::SIGNATURE_OFFSET` | 131 | literal `384` in `extractDepositData`; no public declaration | 384 |
| `forks/amsterdam/requests.py::INDEX_OFFSET` | 136 | literal `512` in `extractDepositData`; no public declaration | 512 |
| `forks/amsterdam/requests.py::PUBKEY_SIZE` | 141 | literal `48` in `extractDepositData`; no public declaration | 48 |
| `forks/amsterdam/requests.py::WITHDRAWAL_CREDENTIALS_SIZE` | 147 | literal `32` in `extractDepositData`; no public declaration | 32 |
| `forks/amsterdam/requests.py::AMOUNT_SIZE` | 153 | literal `8` in `extractDepositData`; no public declaration | 8 |
| `forks/amsterdam/requests.py::SIGNATURE_SIZE` | 158 | literal `96` in `extractDepositData`; no public declaration | 96 |
| `forks/amsterdam/requests.py::INDEX_SIZE` | 163 | literal `8` in `extractDepositData`; no public declaration | 8 |
| `forks/amsterdam/requests.py::extract_deposit_data` | 170–271 | `extractDepositData : ByteArray → Except DepositError ByteArray` | Supplied on every finite input; eleven ordered checks, R-RQ; complete result/size laws below |
| `forks/amsterdam/requests.py::parse_deposit_requests` | 274–304 | `parseDepositRequests` in `STFSpec/Block/ReceiptEnvelope.lean` | The Q144 predicate relates the complete ordered wires to produced receipts. The parser uses the supplied deposit address and first-topic hash, and maps the first extraction error to the Block channel. The private request stage calls this parser before the checked calls. The producer proof remains open. See §§4, 5 and 7. |
| `forks/amsterdam/requests.py::compute_requests_hash` | 307–328 | `computeRequestsHash : List ByteArray → Hash32` | Supplied ordered complete SHA-256-of-digests result law; no request validation; Q46/host limits below |
| `forks/amsterdam/block_access_lists.py::StorageChange` | 34 | `StorageChange` | raw carrier supplied below |
| `forks/amsterdam/block_access_lists.py::BalanceChange` | 61 | `BalanceChange` | raw carrier supplied below |
| `forks/amsterdam/block_access_lists.py::NonceChange` | 88 | `NonceChange` | raw carrier supplied below |
| `forks/amsterdam/block_access_lists.py::CodeChange` | 115 | `CodeChange` | raw carrier supplied below |
| `forks/amsterdam/block_access_lists.py::SlotChanges` | 142 | `SlotChanges` | raw carrier supplied below |
| `forks/amsterdam/block_access_lists.py::AccountChanges` | 167 | `AccountChanges` | raw carrier supplied below |
| `forks/amsterdam/block_access_lists.py::AccountData` | 244 | `AccountData` | builder payload (§6) |
| `forks/amsterdam/block_access_lists.py::BlockAccessListBuilder` | 285 | `BalBuilder`, `BalBuilder.empty` | Private ExtTreeMap fields and index (§§3, 5–7) |
| `forks/amsterdam/block_access_lists.py::ensure_account` | 337 | `BalBuilder.addToAccount` | Private preparation for additions, including a touched account. A missing account starts with empty data before the edit. |
| `forks/amsterdam/block_access_lists.py::add_storage_write` | 351 | `BalBuilder.addStorageWrite` | Supplied Q112 write at the selected slot and index. Last value wins. |
| `forks/amsterdam/block_access_lists.py::add_storage_read` | 388 | `BalBuilder.addStorageRead` | Supplied Q112 read-set insertion, preserving an overlapping pending write. |
| `forks/amsterdam/block_access_lists.py::add_balance_change` | 402 | `BalBuilder.addBalanceChange` | Supplied Q112 balance upsert at the selected index. |
| `forks/amsterdam/block_access_lists.py::add_nonce_change` | 439 | `BalBuilder.addNonceChange` | Supplied Q112 maximum at the selected index. |
| `forks/amsterdam/block_access_lists.py::add_code_change` | 476 | `BalBuilder.addCodeChange` | Supplied Q112 code upsert at the selected index. |
| `forks/amsterdam/block_access_lists.py::remove_storage_write` | 516 | `BalBuilder.removeStorageWrite` | Supplied Q112 erasure at the selected slot and index. Erase an emptied slot. |
| `forks/amsterdam/block_access_lists.py::remove_balance_change` | 543 | `BalBuilder.removeBalanceChange` | Supplied Q112 balance erasure at the selected index. |
| `forks/amsterdam/block_access_lists.py::remove_nonce_change` | 564 | `BalBuilder.removeNonceChange` | Supplied Q112 nonce erasure at the selected index. |
| `forks/amsterdam/block_access_lists.py::remove_code_change` | 585 | `BalBuilder.removeCodeChange` | Supplied Q112 code erasure at the selected index. |
| `forks/amsterdam/block_access_lists.py::add_touched_account` | 606 | `BalBuilder.addTouchedAccount` | Supplied Q112 account-domain insertion, preserving existing contents. |
| `forks/amsterdam/block_access_lists.py::_build_from_builder` | 625–687 | `BalBuilder.build` | Supplied ordered materialization, excluding each account’s written slots from its reads. |
| `forks/amsterdam/block_access_lists.py::_get_pre_tx_account` | 690–705 | `preTxAccount` | Standalone read supplied by EthState §3. |
| `forks/amsterdam/block_access_lists.py::_get_pre_tx_storage` | 708–724 | `preTxStorage` | Standalone read supplied by EthState §3. |
| `forks/amsterdam/block_access_lists.py::_index_start_account` | 727–744 | `BalBuilder.memoizedAccount`, private `updateBuilderSuppliesSelectedValue` | First-use account memo, including captured absence, with the selected-account value proved under the concrete premises in §7. |
| `forks/amsterdam/block_access_lists.py::_index_start_storage` | 747–762 | `BalBuilder.memoizedStorage` | Private first-use storage memo, including captured zero (Q118, §7). |
| `forks/amsterdam/block_access_lists.py::update_builder_from_tx` | 765–824 | `updateBuilderFromTx`, `BalUpdateError` | Supplied standalone Q118 replay and local failures (§§4–5 and 7–8). Incorporation wiring remains open. |
| `forks/amsterdam/block_access_lists.py::build_block_access_list` | 827–847 | `buildBlockAccessList` | Supplied pure storage-read and account-read folds, then materialization. |
| `forks/amsterdam/block_access_lists.py::hash_block_access_list` | 850 | `hashBlockAccessList` | supplied typed hash, see below |
| `forks/amsterdam/block_access_lists.py::validate_block_access_list_gas_limit` | 859–892 | `validateBlockAccessListGasLimit` | Supplied Q101 validator with a fresh slot union per raw entry and the complete quotient result. R-AB supplies the selected positive price. |
| `forks/amsterdam/exceptions.py::WrongChainIdError` | 15 | `TxError.wrongChainId` |  |
| `forks/amsterdam/exceptions.py::WrongChainIdError.__init__` | 23 | (constructor fields) | fields carried as constructor arguments |
| `forks/amsterdam/exceptions.py::TransactionTypeError` | 29 | `TxDecodeError.unsupported` (via `BlockError.txDecode`) | an `InvalidTransaction` subclass, but raised only by `decode_transaction`; one constructor for the one site |
| `forks/amsterdam/exceptions.py::TransactionTypeError.__init__` | 41 | (constructor fields) | fields carried as constructor arguments |
| `forks/amsterdam/exceptions.py::TransactionTypeContractCreationError` | 46 | `TxError.transactionTypeContractCreation` |  |
| `forks/amsterdam/exceptions.py::TransactionTypeContractCreationError.__init__` | 56 | (constructor fields) | fields carried as constructor arguments |
| `forks/amsterdam/exceptions.py::BlobGasLimitExceededError` | 64 | `TxError.blobGasLimitExceeded` |  |
| `forks/amsterdam/exceptions.py::InsufficientMaxFeePerBlobGasError` | 70 | `TxError.insufficientMaxFeePerBlobGas` |  |
| `forks/amsterdam/exceptions.py::InsufficientMaxFeePerGasError` | 76 | `EffectiveGasPriceError.insufficientMaxFeePerGas` (Q106) | The caller attaches the index and preserves both operands in `TxError.insufficientMaxFeePerGas` (§2.12). |
| `forks/amsterdam/exceptions.py::InsufficientMaxFeePerGasError.__init__` | 91–99 | (constructor fields) | The source formats both operands before assigning the fields (§7). |
| `forks/amsterdam/exceptions.py::InvalidBlobVersionedHashError` | 102 | `TxError.invalidBlobVersionedHash` |  |
| `forks/amsterdam/exceptions.py::NoBlobDataError` | 108 | `TxError.noBlobData` |  |
| `forks/amsterdam/exceptions.py::BlobCountExceededError` | 114 | `TxError.blobCountExceeded` |  |
| `forks/amsterdam/exceptions.py::PriorityFeeGreaterThanMaxFeeError` | 120 | `TxError.priorityFeeGreaterThanMaxFee` |  |
| `forks/amsterdam/exceptions.py::EmptyAuthorizationListError` | 126 | `TxError.emptyAuthorizationList` |  |
| `forks/amsterdam/exceptions.py::InitCodeTooLargeError` | 132 | `TxError.initCodeTooLarge` |  |
| `forks/amsterdam/exceptions.py::TransactionGasLimitExceededError` | 138 | `TxError.transactionGasLimitExceeded` |  |
| `forks/amsterdam/exceptions.py::BlockAccessListGasLimitExceededError` | 148 | `BlockError.balGasLimitExceeded` |  |
| `exceptions.py::EthereumException` | 6 | (root; no constructor) |  |
| `exceptions.py::InvalidBlock` | 13 | `BlockError` (each raise site its own constructor) |  |
| `exceptions.py::StateWithEmptyAccount` | 19 | none (not raised in Amsterdam at the pin) |  |
| `exceptions.py::InvalidTransaction` | 25 | `TxError` (wrapped as `BlockError.invalidTransaction`) |  |
| `exceptions.py::InvalidSenderError` | 31 | `TxError.invalidSender` |  |
| `exceptions.py::InvalidSignatureError` | 38 | `TxError.invalidSignature` |  |
| `exceptions.py::InsufficientBalanceError` | 44 | `TxError.insufficientBalance` |  |
| `exceptions.py::NonceMismatchError` | 51 | `TxError.nonceMismatch` |  |
| `exceptions.py::GasUsedExceedsLimitError` | 58 | `TxError.gasUsedExceedsLimit` |  |
| `exceptions.py::InsufficientTransactionGasError` | 65 | `TxError.insufficientTransactionGas` |  |
| `exceptions.py::NonceOverflowError` | 72 | `TxError.nonceOverflow` |  |

**External semantics.** `EthBlock` must specify the behaviour it relies on from:
- `ethereum_rlp` (`rlp.encode`, `rlp.decode_to` for the five transaction types, the receipt and `Uint`, with canonical-integer, no-trailing-bytes and union-variant rules). These are owned by `EthCodec`; this module states only which structures are encoded and in what field order.
- `ethereum_types` numeric semantics: the non-wrapping, raising arithmetic described above. It is the basis of the `arith` constructors, and each reachable site is listed in §2 and §10.
- `hashlib.sha256`, in `compute_requests_hash` (`EthHash`).
- `slotted_freezable`/dataclass truthiness (`any(authorizations)`, R-VT 7).
- `Bytes0` as the creation marker, which is `Option Address` here.

The review reproducer now uses `uv.lock`, including `ethereum-rlp` 0.1.6; see [REVIEW](../REVIEW.md). Earlier experiments using 0.1.7 remain historical evidence and must be rerun when load-bearing.

### Clarified root-input seam (Q53)

| Exact pinned EELS source | Planned declaration/domain | Success/effects | Ordered failure/domain boundary | Required model/composition law | Required validation |
|---|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/vm/__init__.py:101–111`; `transactions.py:535–554`; `blocks.py:394–414`; `fork.py:1038–1042,1073–1084,1106–1111,326–329` | The withdrawal dictionary is supplied below. Q125 supplies the two named optional transaction and receipt dictionaries. Dense composition remains open | Unsecured/default-None inputs; legacy RLP once, Bytes identity; RLP ordinal byte keys and supplied F20 empty root; C8 effects retained | `none` means default deletion; nondefault empty Bytes is unsafe, not silently deleted; no new preparation error/O-row; source-schema/assembled `Encodable` and host premises remain caller obligations | Arrays equal the encoded prepared map of the corresponding safe typed trie; existing EthCommit `root`/`mathRoot` equation, no second root API | Legacy and each typed transaction (0x01–0x04), legacy/typed receipts, withdrawal already-RLP, ordinal keys 0/1/127/128/256, empty/nonempty blocks and nonliteral empty constants; proof-only consumer clients |

### Supplied raw block

`STFSpec/Block/Block.lean`, exported by `STFSpec.Block`, supplies the four
R-BLK fields in source order.

| Exact pinned EELS source and domain | Lean declaration and types | Effects and failures | Local contract and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/blocks.py:276–324`. Every value of the four field types in §5. | `Block : Type`, `Block.mk : Header → Array BlockTx → Array Header → Array Withdrawal → Block` and the four projections | Pure field storage | Private facade clients check exact types, complete readback, reconstruction, equality from all four fields and independent replacements. Six interpreted cases observe complete fields and match the pinned source constructor (§4). |

### Supplied block chain history

`STFSpec/Block/BlockChain.lean` supplies both declarations through the
Block facade. The chain stores the supplied block array, state and chain ID.

| Exact pinned EELS source and domain | Lean declaration | Complete result and effects | Validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/fork.py:155–163`. Every supplied history, state and `U64` chain ID. | `BlockChain σ`, its constructor and three projections in §5 | Pure field storage. | Private ordinary facade clients give complete readback and reconstruction. |
| `src/ethereum/forks/amsterdam/fork.py:188–225`. Every raw supplied chain. Standard source wire agreement requires Q47 for the reached whole header, typed source observations and host operations, and concrete Keccak. | `getLast256BlockHashes` in §5 | Use the last at most 255 stored parent hashes and append one oracle answer for the latest header's direct RLP. An empty history uses no query. | Private ordinary facade clients give the complete action on arbitrary input and the suffix size (§7). Section 4 records typed source comparisons. |

### Supplied withdrawal trie byte dictionary (Q97)

`STFSpec/Block/WithdrawalTrieValue.lean`, exported by `STFSpec.Block`, supplies
`Withdrawal.encodedTrieValue` and the two complete model laws in §5. Use the value
explicitly or bind it locally for calls that require a `Commit.TrieValue`.

| Exact pinned source / domain | Lean declaration | Effect and domain | Local contract and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/fork.py:1106–1111` and `src/ethereum/merkle_patricia_trie.py:252–269,325–338,429–439,451–475`, for the supplied already-encoded withdrawal byte values | `Withdrawal.encodedTrieValue : Commit.TrieValue (Option Base.Bytes)` | Pure packed-byte projection on `some`, including empty bytes. The mathematical total encoding of `none` gives an empty buffer. The source preparation path rejects a stored `None` before encoding and an exact empty encoding afterward | `encodedTrieValue_encode` and `encodedTrieValue_valid` cover every optional input. The class's nonempty proof uses the Base packed-buffer inverse. Private facade clients verify the law types, binding, raw storage and preparation (§4) |

For the default-`none` trie the generic setter erases `none` and retains
`some Bytes.empty`. Stored empty bytes and stored `none` fail the dictionary's
validity predicate. The supplied dictionary adds no runtime check or error.

### Supplied raw block access list (Q96)

`STFSpec/Block/BlockAccessList.lean`, exported by `STFSpec.Block`, supplies the
six nominal R-BAL records and the outer alias in §5.

| Exact pinned EELS source / domain | Lean declaration | Effects / failures | Local contract and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/block_access_lists.py:34–216`; `src/ethereum/forks/amsterdam/fork_types.py:25`; independently supplied fields of the nominal source types | `StorageChange`, `BalanceChange`, `NonceChange`, `CodeChange`, `SlotChanges`, `AccountChanges` and `BlockAccessList` | Pure field storage | All fields retain their whole values in source order. The nested tuples correspond to the ordered Lean lists and the outer list to the ordered array view. Private public-facade clients establish exact constructor and projection types, complete construction and reconstruction, and independent updates of every field. The interpreted controls observe complete nested values (§4). |

The supplied declarations impose no shape or ordering premise beyond their
field types. §6 describes the invariants the builder must establish.

### Supplied block access list forward RLP (Q98)

`STFSpec/Block/BlockAccessListRlp.lean`, exported by `STFSpec.Block`, supplies the
six nominal `RlpEncode` instances in §5. Each method produces the entire ordered
RLP item through the existing Codec instances. Numeric fields use minimal
unsigned bytes. Code and address fields retain the complete bytes. Lists retain
all entries, including duplicates and unsorted entries.

| Pinned EELS source and domain | Lean declaration | Complete model |
|---|---|---|
| `src/ethereum/forks/amsterdam/block_access_lists.py:34–55` | `StorageChange.instRlpEncode` | Index and new `U256` value |
| `src/ethereum/forks/amsterdam/block_access_lists.py:61–82` | `BalanceChange.instRlpEncode` | Index and post-change `U256` balance |
| `src/ethereum/forks/amsterdam/block_access_lists.py:88–109` | `NonceChange.instRlpEncode` | Index and new `U64` nonce |
| `src/ethereum/forks/amsterdam/block_access_lists.py:115–136` | `CodeChange.instRlpEncode` | Index and original code byte string |
| `src/ethereum/forks/amsterdam/block_access_lists.py:142–161` | `SlotChanges.instRlpEncode` | `U256` slot and ordered storage changes |
| `src/ethereum/forks/amsterdam/block_access_lists.py:167–214` | `AccountChanges.instRlpEncode` | Fixed address, then ordered storage changes, reads, balances, nonces and code changes |

The outer route `Rlp.encodeOf bal.toList` uses the generic ordered List model
(Q69) and the supplied array order (`block_access_lists.py:216`). The models are
pure and total on the Lean carriers. Standard source-wire correspondence uses
locked `ethereum_rlp/rlp.py:66–135` (0.1.6) and requires the complete assembled
`Rlp.Encodable` condition, including the joined payload bound, together with
source typed dispatch, conversions and host completion (Q47). Private clients
check each whole model and the outer List assembly. Interpreted controls
compare complete wire bytes (§4).

### Implemented block access list hash

`STFSpec/Block/BlockAccessListHash.lean`, exported by `STFSpec.Block`, supplies
the typed hash in §5.

| Pinned EELS source and domain | Lean declaration | Complete action and failures | Evidence |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/block_access_lists.py:850–856`, `src/ethereum/crypto/hash.py:62–76`, locked `ethereum_rlp/rlp.py:66–135` (0.1.6). Every finite raw Lean `BlockAccessList`. Source agreement uses the assembled Q47 and source premises above and the concrete Keccak interpretation. | `hashBlockAccessList {m} [Monad m] [KeccakQuery m] : BlockAccessList → m Hash32` | Return exactly `KeccakQuery.keccak (Rlp.encodeOf bal.toList)`. Retain every occurrence in array order and pass through the complete supplied action, including any underlying effects or failures. There is no local failure or handler. | Private facade clients prove the complete action, its concrete `Id` equation and the recording instance's complete result and trace on arbitrary inputs. These local equations are discharged without `LawfulMonad`. §4 records complete finite source controls. |

### Supplied block access list gas-limit validator (Q101)

| Pinned EELS source | Lean declaration | Domain and result | Laws and controls |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/block_access_lists.py:859–892` | `validateBlockAccessListGasLimit` in `STFSpec/Block/BlockAccessListGasLimit.lean`, exported by Block | Any raw BAL and Nat gas limit at the supplied positive Nat price. Return unit or the exact item count and quotient in `BlockError.balGasLimitExceeded`. | Private slot-union, count and complete result equations (§7), with complete facade and pinned source controls (§4). |

### Supplied BAL builder initialization and index update

`STFSpec/Block/BalBuilder.lean` supplies the carrier and first two operations
from §5 through the Block facade. The fields and constructor are private.

| Pinned EELS source | Lean declaration | Complete local result and controls |
|---|---|---|
| `src/ethereum/forks/amsterdam/block_access_lists.py:285–334` | `BalBuilder`, `BalBuilder.empty` | Initialize the `U32` index to zero and the three tables in §6 to empty. The private field equation fixes the complete initial value. |
| `src/ethereum/forks/amsterdam/fork.py:831,1034` | `BalBuilder.setIndex` | Replace the access index with the supplied `U32` and preserve all three tables. The ordinary private equation covers all builder values and indices. The controls retain a captured absent account and distinguish it from a missing lookup (§4). |

### Supplied raw BAL builder mutations (Q112)

`STFSpec/Block/BalBuilder.lean` supplies the ten raw table updates
through the Block facade. The implementation uses the existing ordered
map and set providers. The private equations give the complete selected
and unrelated lookups, retain the stored index and both memos, and
preserve the nonempty-inner-slot invariant. The focused observations
in §4 compare the complete raw builder fields. The Q118 updater below
captures the first-use memos. The Block incorporation caller remains open.

### Supplied BAL updater (Q118)

`STFSpec/Block/BalBuilder.lean` supplies the standalone operation and
its local error through the Block facade. The implementation uses
the raw Q112 mutations, private index-start memos and actual State
pre-account, pre-storage and code actions. It runs the account fold
before the storage-address and slot folds. Those folds read the raw
maps at each recorded occurrence. Private equations specify the
literal action and the selected local branches in §7. Q119 supplies
the pure error adapter, and EthState §7.5 supplies the State incorporation
stage. Actual caller propagation and G3 composition remain open.

| Exact pinned EELS source and domain | Lean declaration | Complete local behavior | Validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/block_access_lists.py:690–824`, `src/ethereum/forks/amsterdam/state_tracker.py:228–259`. Raw supplied builder and transaction. | `updateBuilderFromTx`, `BalUpdateError` | Replay recorded account, storage-address and participating slot lists, with the live map lookups and memo policy in §7. Return the complete provider error or the reached nonce overflow payload, or the successful builder and observed transaction state. | Private ordinary equations use only `Monad`. Complete focused controls check first-use memo behavior, selected order, success results and local failures (§4). |

### Supplied BAL materialization

`STFSpec/Block/BalBuilder.lean` supplies both operations through the
Block facade. EELS `src/ethereum/forks/amsterdam/block_access_lists.py:625–687,827–847`
governs the complete result. `BalBuilder.build` visits every account,
including touched-only entries, and retains every change and code byte.
It orders addresses by their full bytes, slots by unsigned value and
changes by unsigned access index. It omits reads at slots written at
the same account. `buildBlockAccessList` first inserts the raw block
storage reads after lossless big-endian conversion, then inserts the
block account reads as touches. It depends only on the two read sets.
Both operations return the typed array. Hashing and body integration
remain separate. Sections 4, 6 and 7 give controls, traversal costs
and the private equations.

### Supplied raw receipt and envelope

`STFSpec/Block/Receipt.lean` supplies both carriers through `STFSpec.Block`.
`Receipt` reuses `Base.Bloom` and `Vm.Core.Log` (D27).

| Exact pinned EELS source and domain | Lean declaration and types | Effects and failures | Local contract and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/blocks.py:363–391`. Each field admits every value of its type. | `Receipt : Type`, `Receipt.mk : Bool → Nat → Base.Bloom → Array Vm.Core.Log → Receipt`, and the four projections in §5 | Pure field storage | The private facade clients check the exact types, complete arbitrary construction and reconstruction, and each independent field update. Interpreted guards compare every field, including all bloom and log bytes (§4). |
| `src/ethereum/forks/amsterdam/blocks.py:394–436` uses a union of receipt records and bytes. The raw Lean constructors accept every receipt and byte array. | `EncodedReceipt : Type`, `EncodedReceipt.legacy : Receipt → EncodedReceipt`, `EncodedReceipt.typed : ByteArray → EncodedReceipt` | Pure tagged storage | The private facade clients check the exact types, both complete payloads, reconstruction and variant distinction. Interpreted guards compare the full legacy record and both empty and nonempty typed bytes (§4). |
### Supplied raw block output (D27)

`STFSpec/Block/BlockOutput.lean`, exported by `STFSpec.Block`, supplies the
ten-field record in §5.

| Exact pinned EELS source / domain | Lean declaration | Effects / failures | Local contract and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/vm/__init__.py:66–114`; independently supplied fields of the §5 representation | `BlockOutput`, its constructor and its ten projections | Pure field storage | The three source tries correspond to separate arrays of encoded values in ordinal order (§6), with receipt keys implicit in that representation. The log tuple has the chronological `LogRope` model. The request list uses an ordered array of byte buffers. The raw BAL uses the §5 carrier. Private facade clients check complete construction, readback, reconstruction and single-field updates (§4). |

### Supplied raw block accumulator

`STFSpec/Block/BlockAcc.lean` supplies the product in §5 through the
Block facade. EELS creates the state and builder for the block
environment, then uses both alongside the block output during body
execution. The Lean product carries those three values explicitly.
EELS `src/ethereum/forks/amsterdam/fork.py:301–321,813–852`.
The source carriers are defined in
`src/ethereum/forks/amsterdam/vm/__init__.py:66–114`,
`src/ethereum/forks/amsterdam/state_tracker.py:44–73` and
`src/ethereum/forks/amsterdam/block_access_lists.py:285–334`.
The local contract covers any supplied values (§7).

### Supplied receipt forward RLP model

`STFSpec/Block/ReceiptRlp.lean` supplies the forward body model through the Block
facade (Q99). The instance reuses Codec's Bool and Nat models. Its private
`logItem` uses the complete byte observers of the existing Base and Core fields.

| Exact pinned EELS source and domain | Lean declaration and type | Effects and failures | Model and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/blocks.py:330–391,394–414` and locked `ethereum_rlp/rlp.py:66–135` (0.1.6). Every raw Receipt has a model. Pinned wire agreement uses the premises in §7. | `Receipt.instRlpEncode : Codec.RlpEncode Receipt` | Pure and total, with no rejection. | The local whole-model and Codec wire-model equations are discharged by private facade clients. Lean checks the complete trees and wires against 17 frozen cases. Pinned EELS agrees on all 7,417 wire bytes in each mode (§4). |

### Supplied transaction receipt production

`STFSpec/Block/ReceiptProduction.lean` supplies `makeReceipt` through the Block
facade. The caller supplies the settled cumulative gas explicitly. EthVmRunner
owns the frame error field `TransactionOutput.error` (§§3 and 5).

| Exact pinned EELS source and domain | Lean declaration | Complete result and effects | Validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/fork.py:628–662`, `src/ethereum/forks/amsterdam/bloom.py:29–87`. Every raw supplied transaction, optional frame error, cumulative Nat gas and ordered log array. | `makeReceipt` in §5 | Compute `logsBloom` on the supplied logs, then `encodeReceipt` on the full receipt. Success is error absence. The action retains the cumulative gas, every supplied log and the full hash query order. | Private ordinary facade clients give the complete action on arbitrary inputs under lawful sequencing (§7). Section 4 records typed source comparisons. |

### Supplied raw withdrawal

`STFSpec/Block/Withdrawal.lean`, exported by `STFSpec.Block`, supplies the
four independent R-BLK fields in source order. Every value of the existing Base
provider types is admitted. The amount remains in Gwei.

| Exact pinned EELS source / domain | Lean declaration and types | Effects / failures | Local contract and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/blocks.py:38–66`; all canonical `Base.U64` and `Base.Address` values, independently supplied | `Withdrawal : Type`; `Withdrawal.mk : Base.U64 → Base.U64 → Base.Address → Base.U64 → Withdrawal`; `index`, `validatorIndex`, `amount : Withdrawal → Base.U64`; `address : Withdrawal → Base.Address` | Pure field storage; no effects or failures | **supplied:** private public-facade `WithdrawalCallerProofs.lean` clients check complete constructor/projection types, arbitrary construction, reconstruction, equality determined by all four fields and each independent update preserving the other three. `WithdrawalGuards.lean` checks complete unsigned values and all twenty address bytes. |

This carrier has no defaults, derived instances, admission predicate, error or
additional public helper/law family. The SSZ dictionary is supplied separately
below, as is the forward RLP model. The private batch converts the amount
using its supplied scale (§7). Q53 withdrawal root-input composition and the
`processWithdrawals` caller remain open. Static field reading and interpreted
storage controls supply no source-runtime, fixture, execution or resource result.

### Supplied withdrawal forward RLP model

`STFSpec/Block/WithdrawalRlp.lean`, exported by `STFSpec.Block`, supplies exactly
`Withdrawal.instRlpEncode : Codec.RlpEncode Withdrawal`. Its method directly
returns the complete public reference model in §7. It has no proof premise,
effect, failure or amount conversion. The existing `Codec.Rlp.encodeOf` wrapper
encodes that model without an additional Withdrawal encoder.

| Exact pinned source / domain | Lean declaration / operation | Effects / failures | Model and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/blocks.py:38–66`; locked `ethereum_rlp/rlp.py:66–135` (0.1.6) and `ethereum_types/numeric.py:477–484` (0.4.1); every raw Withdrawal with canonical Base fields | `Withdrawal.instRlpEncode`; direct four-child `RlpEncode.toRlp` in source order | Pure; no errors, admission, hashing or Gwei scaling | §7 complete public reference model; private `WithdrawalRlpCallerProofs.lean` clients prove arbitrary field/model preservation, minimal words, all-input `Encodable`, complete payload/wire equations and tight size/tag bounds through public Base/Codec laws |
| `src/ethereum/forks/amsterdam/fork.py:1106–1111`; isolated value encoding only | existing `Codec.Rlp.encodeOf w` at the actual instance | One raw RLP encoding of the model | `WithdrawalRlpControls.lean` compares 50 complete independently calculated inputs, all 200 raw/encoded fields, joined payloads and all 2198 wire bytes; private raw Codec inverse client supplies no typed Withdrawal decoder |

The three words are minimal unsigned big-endian, with empty zero payloads. The
address retains every one of its twenty bytes, including leading zeros, and the
amount remains in Gwei. An encoded word field has width 1–9; the address has
width 21. The joined payload has width 24–48 and the complete wire has width
25–49, with short-list tag 0xd8–0xf0. Both wire bounds are attained. All additional
model/domain/wire/size clients remain private. No arbitrary outer-list or block
`Encodable` premise follows from a bound on one Withdrawal.

Source correspondence retains ordinary dataclass order and exact integer/byte
observations, the locked dispatch/conversion behavior, successful reflection and
`astuple` conversion, and source/runtime/host premises. Static source reading and
mathematical controls supply no EELS, dependency or guest execution result. The
Q53 consumer must use ordinal key `i`, rather than `withdrawal.index`, and retain
already-RLP Bytes unchanged through trie preparation. That consumer, population,
root composition, Gwei-to-wei processing, raw/typed decoding and SSZ layout reuse
are outside this adapter.

### Certified withdrawal SSZ dictionary (Q81)

`STFSpec/Block/WithdrawalSsz.lean`, exported by `STFSpec.Block`, supplies exactly
`Withdrawal.instSszSchema : Codec.SszSchema Withdrawal` and the three external
certificates in §7. Widths count bytes. Its five fields are concrete in §5.

| Exact pinned EELS source / typed domain | Lean declaration / operation | Effects / Option behaviour | Certification and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/blocks.py:38–66`; `src/ethereum/utils/ssz.py:174–253`; actual ordinary Withdrawal source views with successful schema/name/reflection and exact integer/byte observations | `Withdrawal.instSszSchema`; ordinary `.container [.uint 8, .uint 8, .byteVector 20, .uint 8]`; names `["index", "validator_index", "address", "amount"]` | Pure metadata; `valid := fun _ ↦ True` admits all canonical Base field values for the wire domain | `ssz_type_wellFormed`; private facade checks retain exact descriptor/names/validity and actual instance identity |
| `src/ethereum/utils/ssz.py:258–291`; all canonical Withdrawal values | actual `toValue : Withdrawal → Codec.SszValue`, retaining every unsigned observation and all address bytes in source order | Pure complete conversion; amount stays in Gwei | `ssz_ofValue_toValue` retains the validity premise and proves complete roundtrip plus WT; arbitrary private clients and 44 complete positive controls |
| `src/ethereum/utils/ssz.py:294–320`; typed raw source views under those same exact-observation and successful-reflection premises | actual `ofValue? : Codec.SszValue → Option Withdrawal`; private exact four-child reconstruction uses three `Base.U64.ofNat?` checks and `Base.Address.ofBytes? (Base.Bytes.ofByteArray b)` | Pure Option reconstruction; unmatched shapes return none locally. No wrapping, truncation, padding, scaling or extra validity condition | `ssz_toValue_ofValue` retains WT plus success and returns validity plus the entire raw value; 34 private malformed-value regressions assert no public off-WT policy or Option error priority |
| `src/ethereum/utils/ssz.py:124–126` through the generic Codec wrapper, under the typed source-view premises above | `Codec.SszSchema.encodeBytes` at the actual dictionary and separately derived actual Serializable support | Three little-endian words and unchanged address bytes, at intervals [0,8), [8,16), [16,36), [36,44) | private public-law clients derive Serializable, CountRecoverable, fixed44 and the complete layout through `Ssz.encode_eq` and `SszSchema.encodeBytes_eq`; all 1936 independently calculated positive-control bytes are compared |

The certificates concern this named dictionary. They do not certify arbitrary
metadata or supply operation support automatically. Every support/layout/count
helper and proof-only client stays private. Source correspondence here concerns
actual typed source views under the stated premises. Arbitrary Python objects or
coercions, overridden behaviour, backing/cache/host failures and source-runtime
agreement remain outside this result. No raw-byte decoder, diagnostic, public
image/rejection guarantee, root law, RLP conversion or execution validity follows.

### Supplied raw chain context

`STFSpec/Block/ChainContext.lean` supplies `ChainContext` through the Block
facade. Each field retains its complete independently supplied value.

| Exact pinned EELS source and domain | Lean declaration | Complete result and effects | Validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/fork.py:138–150`. Every supplied `U64`, ordered hash array and parent variant. | `ChainContext`, constructor and three projections in §5 | Pure field storage, retaining the supplied array order, every occurrence and the complete parent. | Private ordinary facade clients give exact types, complete readback and reconstruction and each single-field replacement. Section 4 records typed source comparisons. |

EthStateless owns witness authentication and the guest's bounded history
(§2 R4 and §§7–8). R-EB owns the execution and VM environment handoff.

### Supplied raw headers

`STFSpec/Block/Header.lean`, exported by `STFSpec.Block`, supplies the exact
R-HDR `Header`, `PrevHeader`, `ParentHeader` and nine named common getters.
Construction retains every field without defaults, checks or additional
instances. The five `Nat` fields are unbounded; the timestamp is `U256`, and
blob gas, excess blob gas and slot number are `U64`. Base owns the nominal
`Hash32`/`Bytes32` distinction and the `Root := Hash32` alias.

| Pinned EELS source / domain | Lean declaration | Effects / failures | Reduction and validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/blocks.py:72–270`; arbitrary well-typed fields | `Header` | pure storage; none | 23 positional field equations, complete reconstruction and independent updates in private `HeaderCallerProofs` |
| `src/ethereum/forks/bpo5/blocks.py:71–247`; arbitrary well-typed fields | `PrevHeader` | pure storage; none | 21 positional field equations, complete reconstruction and independent updates in the same private clients |
| `src/ethereum/forks/amsterdam/fork.py:149,425`; either source class | `ParentHeader.amsterdam`, `ParentHeader.bpo5` | pure variant storage; none | private constructor/type, exhaustive reconstruction and distinct-variant clients |
| `src/ethereum/forks/amsterdam/blocks.py:163` and `src/ethereum/forks/bpo5/blocks.py:162`; both variants | `ParentHeader.gasLimit` | pure projection; none | two private arbitrary-parent projection equations; complete runtime getter values |
| `src/ethereum/forks/amsterdam/blocks.py:179` and `src/ethereum/forks/bpo5/blocks.py:176`; both variants | `ParentHeader.gasUsed` | pure projection; none | two private arbitrary-parent projection equations; complete runtime getter values |
| `src/ethereum/forks/amsterdam/blocks.py:204` and `src/ethereum/forks/bpo5/blocks.py:201`; both variants | `ParentHeader.baseFeePerGas` | pure projection; none | two private arbitrary-parent projection equations; complete runtime getter values |
| `src/ethereum/forks/amsterdam/blocks.py:184` and `src/ethereum/forks/bpo5/blocks.py:181`; both variants | `ParentHeader.timestamp` | pure projection; none | two private arbitrary-parent projection equations; complete runtime getter values |
| `src/ethereum/forks/amsterdam/blocks.py:158` and `src/ethereum/forks/bpo5/blocks.py:157`; both variants | `ParentHeader.number` | pure projection; none | two private arbitrary-parent projection equations; complete runtime getter values |
| `src/ethereum/forks/amsterdam/blocks.py:108` and `src/ethereum/forks/bpo5/blocks.py:107`; both variants | `ParentHeader.stateRoot` | pure projection; none | two private arbitrary-parent projection equations; complete runtime getter values |
| `src/ethereum/forks/amsterdam/blocks.py:227` and `src/ethereum/forks/bpo5/blocks.py:224`; both variants | `ParentHeader.excessBlobGas` | pure projection; none | two private arbitrary-parent projection equations; complete runtime getter values |
| `src/ethereum/forks/amsterdam/blocks.py:219` and `src/ethereum/forks/bpo5/blocks.py:216`; both variants | `ParentHeader.blobGasUsed` | pure projection; none | two private arbitrary-parent projection equations; complete runtime getter values |
| `src/ethereum/forks/amsterdam/blocks.py:78` and `src/ethereum/forks/bpo5/blocks.py:77`; both variants | `ParentHeader.parentHash` | pure projection; none | two private arbitrary-parent projection equations; complete runtime getter values |

These are structure/match reductions, with no authored public law family. The
private clients import the public facade and check exact constructor order and
field types. The input-only recipe `header_carrier_cases.py` retains 2,798 frozen
cases across direct and parent construction of both variants. Complete native
and interpreted observations preserve all 61,638 field values and 12,591 common
getter values, including duplicate record positions. The strict reader compares
every ordered value with independently derived identity/projection expectations.

The same frozen inputs and expectations were checked against the pinned original
source classes in ordinary and optimized Python. This is finite raw-constructor
and attribute agreement. Source `Header | PreviousHeader` is adapted to the Lean
sum; EELS has neither this enum nor these nine named methods. Python aliases
`Hash32` and `Bytes32`, while Lean retains the guided nominal distinction.
`Root` aliases `Hash32` in both. The dependency bridge uses checked typed numeric
and exact-width byte construction, dataclass field stores, slot attribute reads,
`int` and `bytes` observations (`ethereum_types/numeric.py:44–48,321–322,539–540,611–612`;
`ethereum_types/bytes.py:29–37,165`; `ethereum_types/frozen.py:78–82`). Builtin
conversion, interpreter/native-library behavior, import-time constant hashing,
allocation and other host resources remain premises. The retained source
observations are out-of-tree evidence, not a public source replay driver.
The forward RLP models below supply the latest-header query input for
`getLast256BlockHashes`. The Q141 typed readers supply header decoding (§§3,
5 and 7). The private R-VH `validateHeader` supplies validation and parent-hash
authentication inside private `prepareBlockEntry`. The public block caller and
complete block execution remain open.

### Supplied nominal header errors

`STFSpec/Block/HeaderError.lean` supplies the twelve nullary
`HeaderError` constructors through the Block facade. Their order
follows the header rejection sites in R-VH. EELS uses the same
`InvalidBlock` class for these checks, including the gas-limit
rejection inside the base-fee helper.
EELS `src/ethereum/forks/amsterdam/fork.py:387–389,445–478`.
The private conformance client checks exhaustive case analysis and
constructor order (§4). The block error carrier below retains each
`HeaderError` payload. The private `validateHeader` supplies
validation, and private `prepareBlockEntry` calls it. Outcome
routing and the public block caller remain open (§10).

### Supplied nominal block errors

`STFSpec/Block/BlockError.lean` exports the five carriers, two explicit
adapters and class-free `BlockM` alias through the Block facade.

| Provenance | Lean boundary | Supplied scope |
|---|---|---|
| R-TX-DEC, R-VT, R-CT and R-PT 3 | `GasDim`, `TxError`, `TxDecodeError` | Keep the complete guided constructor payloads, including the charge dimension, expected and actual chain IDs, and codec error. |
| R-VH, R-EB, R-BAL and §2.12 | `ArithFault`, `BlockError` | Keep the full typed failures, including transaction indexes, the nominal header tag, both BAL quantities and each provider error. `ArithFault.balanceOverflow` remains reserved. |
| Project routing under D8 and D14 | `BlockError.ofStateError`, `BlockError.ofVmFault` | Apply the exact constructor routes in §7. |
| Project transformer specialization under F14 | `BlockM` | Use Runner's supplied `CheckedT BlockError m` with its existing result nesting. |

The cited requirements identify EELS rejection sites. The Lean adapters
and checked channels follow the project contracts. Section 10 records
the remaining decoder and rejection routing in callers.

`STFSpec/Block/BalErrorAdapter.lean` exports the pure Q119 handoff
through the Block facade. The raw constructor is in `BlockError.lean`.

| Exact pinned EELS source | Supplied Lean adapter | Local contract |
|---|---|---|
| `src/ethereum/forks/amsterdam/block_access_lists.py:765–824`, `src/ethereum/forks/amsterdam/state_tracker.py:823–858` | `BlockError.ofBalUpdateError`, `BlockError.balNonceOverflow` (Q119) | Convert the complete Q118 error as in §7. The caller supplies and routes the reached error. |

### Supplied header forward RLP models

`STFSpec/Block/HeaderRlp.lean`, exported by `STFSpec.Block`, supplies exactly
`Header.instRlpEncode`, `PrevHeader.instRlpEncode` and
`ParentHeader.instRlpEncode`. Their bodies are intentionally public semantic
models. Each record maps directly to the ordered RLP list in R-HDR: 23 fields
for Amsterdam and 21 for bpo5. The five Nat fields use `Rlp.ofNat` directly;
timestamp and the U64 fields use `Rlp.ofNat` on their full `toNat` values.
Every fixed byte field uses `toBytes.toByteArray`; extraData uses
`Bytes.toByteArray`. Leading, internal and trailing zeros remain significant.
Parent dispatch forwards the actual variant without a tag or suffix conversion.

| Pinned source / domain | Lean declaration | Effects / failures | Private clients and controls |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/blocks.py:72–270`; locked `ethereum_rlp/rlp.py:66–135` (0.1.6); every raw Header | `Header.instRlpEncode : Codec.RlpEncode Header` | pure model; none | complete arbitrary 23-field model, arity, wire/size/domain and conditional raw inverse; complete literal controls |
| `src/ethereum/forks/bpo5/blocks.py:71–247`; same RLP body; every raw PrevHeader | `PrevHeader.instRlpEncode : Codec.RlpEncode PrevHeader` | pure model; none | complete arbitrary 21-field model and the same wire/domain clients and controls |
| `src/ethereum/forks/amsterdam/fork.py:149,425,476`; either supplied parent variant | `ParentHeader.instRlpEncode : Codec.RlpEncode ParentHeader` | pure dispatch; none | both whole-model and whole-wire equations, distinct arities, conditional distinct wires and raw inverse |

All five Nats and arbitrary extraData remain admitted. Encoding performs no
header validation, capping, padding of integers, amount conversion or hash.
The complete assembled `Rlp.Encodable` predicate is a local premise for standard
wire/source agreement and the raw Codec inverse. It includes both every child
and the joined encoded payload bound; child bounds alone do not suffice.
Q47 owns the total encoder completion outside that domain. There is no all-raw
Encodable, typed decoder, unconditional inverse or source-host equivalence claim.

`HeaderRlpCallerProofs.lean` imports the public Block/Codec facades and checks the
actual dictionaries, all ordered field models, variant dispatch, complete wire
and size equations and the conditional raw inverse. Public byte/size laws give
the fixed bpo5 contribution 586, actual payload minima 595/629 and wire minima
598/632 for bpo5/Amsterdam. Both outer lists always use long form. All clients
and arithmetic support are private; no public helper or law family is added.

`HeaderRlpControls.lean` retains 133 complete independently prepared mathematical
inputs, all 2,931 ordered fields and all 357,572 expected wire bytes. Strictly
decoded lowercase hex strings transport every literal byte, and a guard requires
each to decode to a non-empty list; every byte was compared with the frozen
expectations independently of the target. Checked Base constructors
build actual records. Each interpreted guard compares every actual field value,
the entire ordered leaf model and every direct/parent output byte. Section 4
owns the boundary coverage. These controls execute the adapter through the
existing packed `Rlp.encodeOf`; expectations do not call a target encoder.

Static source reading establishes the dataclass field order and the
unsigned-minimal and fixed-byte dispatch. Consulted types wheel members are
lock-digest authenticated. The installed RLP body has local RECORD
self-consistency. The existing header lane compares complete native and
interpreted forward RLP for six source-admitted inputs through the direct
and matching parent dictionaries (§4). General source reflection,
conversion and host allocation remain premises. The history observer uses
the direct Amsterdam encoding for its latest header. The typed readers are
supplied here (Q141), and EthStateless R4 supplies the ordered fallback.
The private R-VH `validateHeader` supplies validation and parent-hash
authentication inside private `prepareBlockEntry`. The public block and guest
callers remain open. Cost obligations also remain open.

### Supplied typed header RLP readers (Q141)

The Block facade exports the two named dictionaries and their exact raw
graph laws from `STFSpec/Block/HeaderRlpDecode.lean` (§§5 and 7). The readers
use the forward header models and the EthCodec typed operations. A caller can
choose a dictionary with local `letI` for `Rlp.decodeTo`. Facade import leaves
instance search for both carriers unset.

| EELS operation | Lean declaration | Domain, result and checks | Evidence |
|---|---|---|---|
| Amsterdam `blocks.py:72–270`, `forks/bpo5/blocks.py:71–247` and typed `ethereum_rlp/rlp.py:162–171,217–229` (0.1.6) | `Header.rlpDecode` and `PrevHeader.rlpDecode` | Check the complete arity with `Rlp.toFields`, then read typed fields in order. Both readers share the 21-field prefix. Amsterdam then reads the BAL hash and slot number. Preserve the existing raw Codec diagnostics and all admitted values. | The two complete raw graph laws (§7) cover both variants. Out-of-tree facade and source comparisons are recorded in §4. |

EELS `src/ethereum/forks/amsterdam/stateless.py:219–227` uses both source
schemas for fallback. EthStateless R4 supplies the ordered Lean fallback
and owns the chain effects. Q47 governs the assembled encoded-wire inverse.

### Implemented header gas-limit check

| EELS operation | Lean declaration | Domain, result and checks | Evidence |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/fork.py:1118–1155` at `59c1473d`, with `ethereum-types` 0.4.1 `Uint` | `STFSpec.Block.checkGasLimit` (§5) in `STFSpec/Block/GasLimit.lean`, exported by `STFSpec.Block` | Discharged for a positive selected factor and arbitrary Nat child limit, parent limit and minimum. It returns a Bool with no state effects. After the parent quotient it rejects the upper endpoint and above, the lower endpoint and below, then a child below the minimum. EELS consumes false in the base-fee caller at `fork.py:388–389`. The supplied base-fee helper uses the selected factor proof and propagates rejection. EELS raises on a zero divisor at `fork.py:1147`, outside the helper domain. | The two private equations in §7 check the whole result and two-field congruence. Section 4 covers pinned endpoint equalities and adjacent accepted limits, the configured minimum, and synthetic schedules. |

### Supplied base-fee calculation (Q114)

`STFSpec/Block/BaseFee.lean` supplies the class-free helper through the
Block facade. EELS `src/ethereum/forks/amsterdam/fork.py:387–421` at
`59c1473d` computes the fee from four selected fields. Q103 reads
the adjustment factor and minimum in `GasCosts`. The fee calculation
reads elasticity and the change denominator in `BlockParams`.
Sections 5 and 7 give the exact signature and result. Private equations
give the complete ordered result and four-field dependence. The header
caller still needs to supply the proofs and compare the returned fee
(`:455–462`).

### Implemented calldata token count

| EELS operation/domain | Lean definition | Ordinary law | Tests / limits |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/transactions.py:799–808` at `59c1473d`, every finite bytes value with an unbounded `Uint` result | `STFSpec/Block/CalldataTokens.lean`, `countTokensInData : ByteArray → Nat` | `countTokensInData_eq` gives zeros + 4·(size − zeros). A private equality relates the packed fold to the reference definition. | `STFSpec/Conformance/Block/CalldataTokensCallerProofs.lean` uses the public law for empty input, concatenation and size bounds. `CalldataTokensGuards.lean` checks small complete results. `scripts/CalldataTokensNativeTests.lean` emits 266 complete input/result rows from the preimplementation catalogue, including all 256 singletons and 10 KiB cases. The optional source mode of `count_tokens_differential.py` matched all 266 Lean rows against EELS at `59c1473d` in normal and optimized Python. `scripts/test_count_tokens_output_parser.py` checks both modes for malformed, duplicate, missing or extra rows and keys, malformed hex, wrong results, booleans and floats in integer fields, the old pin and the old function line. The source comparison covers the recorded inputs, interpreter and imported modules. Universal runtime authentication, host-resource limits, cost, use of R-IG in admission and guest agreement remain open. |

### Supplied raw intrinsic gas cost

| Pinned EELS layout | Lean declaration | Domain and validation |
|---|---|---|
| `src/ethereum/forks/amsterdam/transactions.py:43–55` declares `execution` followed by `calldata_floor`, both `ExecutionGas`. `src/ethereum/forks/amsterdam/fork_types.py:37` gives `ExecutionGas = NewType("ExecutionGas", Uint)`. | `STFSpec/Block/IntrinsicGasCost.lean` supplies `STFSpec.Block.IntrinsicGasCost` through the public Block facade. Its two `Nat` fields preserve the source order. | Raw storage accepts every pair of natural numbers. Section 4 checks both values through public construction and projections. The local calculation and static admission are supplied below. Inclusion and settlement remain open. |

### Supplied intrinsic gas calculation (Q111)

EELS `src/ethereum/forks/amsterdam/transactions.py:687–796` at `59c1473d`
computes both intrinsic gas costs and calls `init_code_cost` for creation
(`vm/gas.py:864–882`). The Q111 interface admits all raw transaction and
configuration records of the types in §5. Section 7 gives the sole
public result law. `STFSpec/Block/IntrinsicPricing.lean` supplies both
declarations through the Block facade. The implementation uses one
array fold to collect the access execution charge and floor-token count.
The private ordinary fold equality identifies both occurrence sums (§7).
The source reads Amsterdam selectors. A repriced comparison must bind
the live gas prices and access-list floor-token counts to the supplied
values. Section 4 records the compared inputs. Inclusion and settlement
remain open.

### Supplied static transaction admission (Q113)

`STFSpec/Block/StaticAdmission.lean` supplies the R-VT operation and its
two ordinary laws through the Block facade. EELS
`src/ethereum/forks/amsterdam/transactions.py:587–684` at `59c1473d`
checks the raw decoded transaction, calls pricing once and returns its
complete result on success. Sections 2.4 and 7 give the ordered
diagnostics and the successful cost and bounds. The typed recipient
domain comes from the five carriers in §5. The packed blob byte test
agrees with the head predicate in the complete law. Source comparisons
use matching selected limits and Q111 pricing selectors (§4).

### Supplied raw block parameters

`STFSpec.Block.BlockParams` is exported through `STFSpec.Block`, with exactly the
three independent Nat fields in §5 order. This guided runtime abstraction is not
an EELS record. EthFork retains all five R-F1 source-quantity obligations:
`fork.py:100–101` supply the denominator and elasticity; `:130–131` are private
Fork-owned `MAX_BLOCK_SIZE` and `SAFETY_MARGIN` operands; `:132` supplies their
subtraction as the third public field ([EthFork §3](EthFork.md#3-eels-source-map)).
There are no `maxBlockSize` or `safetyMargin` fields or public operand accessors.

| Guided provider / source context | Lean declaration and domain | Effects / failures | Law / validation / status |
|---|---|---|---|
| §5; EELS `fork.py:100–101,130–132` parameter context, all values owned by EthFork | `STFSpec.Block.BlockParams : Type`; `BlockParams.mk : Nat → Nat → Nat → BlockParams`; projections `baseFeeMaxChangeDenominator`, `elasticityMultiplier`, `maxRlpBlockSize : BlockParams → Nat` | Every raw Nat triple, including zero, unrelated and arbitrarily large values; exact stored inputs, no effects, errors or proof premises | **supplied:** ordinary structure construction/projections. Private `Conformance/Block/BlockParamsCallerProofs.lean` clients check exact public types, all arbitrary projections, complete reconstruction and every single-field update preserving both other fields; complete zero/distinct/large guards. No extra public law, default, instance or WF/coherence predicate. |

Within the fork module, the source reads only the derived RLP limit in `fork.py:292`,
elasticity in `:387` and the denominator in `:400,414`. The raw record supplies none of the size or
base-fee operations, their errors, division safety or complete configuration.
EthFork §3 maps and checks the two actual private operands as well as all three
actual public projections, retaining the subtraction rather than a literal.

### Supplied raw transaction access entry

| EELS record and domain | Lean declaration | Contract and evidence |
|---|---|---|
| `src/ethereum/forks/amsterdam/transactions.py:152–166` at `59c1473d`, with an `Address` and a finite `Tuple[Bytes32, ...]` | `STFSpec/Block/Access.lean`, exported by `STFSpec.Block`. `Access.mk : Address → Array Bytes32 → Access`, with projections `Access.account` and `Access.slots` in source field order. | The array retains every supplied slot at its original position. The fields admit every well-typed pair, including empty slot arrays and repeated slots. Ordinary structure reductions give the complete contract in §7. The private facade clients and two full byte controls are in §4. |

### Supplied raw transactions (Q104)

`STFSpec/Block/Transaction.lean` supplies the five R-TX records and their
decoded sum at EELS `transactions.py:493–499`, along with the R-BLK entry
sum. The Block facade exports the seven types in §5.
The records use the Base providers for unsigned words,
addresses, bytes, versioned hashes and authorizations. The access lists use
the Block `Access` provider. EELS `fork_types.py:32,87` gives the hash alias and
authorization fields. The observations in §4 exercise storage. The source
boundary with encode and decode is at EELS `transactions.py:535–585`.

### Supplied access-list classification

`STFSpec/Block/Transaction.lean` supplies `hasAccessList` through the Block
facade. EELS `src/ethereum/forks/amsterdam/transactions.py:505–510,1118–1129`
at `59c1473d` tests membership in the four access-list-capable formats.
The classification depends only on the decoded variant. It includes
typed records with empty access lists.

### Supplied transaction envelope encoding (R-TX-ENC)

`STFSpec/Block/TransactionEnvelope.lean` exports `encodeTransaction`
through the Block facade. The legacy arm returns the complete record.
The access-list, fee-market, blob and set-code arms return tags 1–4
followed by one RLP encoding of the source-ordered record.
The typed models are private. They use the existing unsigned,
fixed-byte and ordered List encodings, retain all packed data, and
preserve every sequence occurrence. EELS
`src/ethereum/forks/amsterdam/transactions.py:89–554` and
`src/ethereum/forks/amsterdam/fork_types.py:32,87–97` give the
types and order. The whole-item Q47 and source premises are in §7.

### Supplied transaction envelope decoding (R-TX-DEC)

`STFSpec/Block/TransactionEnvelope.lean` exports `decodeTransaction` through
the Block facade. The input may be a structured legacy record or raw bytes.
Tags 1–4 select their source schemas over the suffix, and tags 192–254
select the legacy schema over the whole input. The private schemas use
EthCodec's raw-first decoder, exact field counts and ordered child decoders.
Section 7 specifies the complete local result, and §2.12 owns its caller routing.

### Supplied transaction hashes (R-HASH)

`STFSpec/Block/TransactionEnvelope.lean` exports the seven R-HASH operations
through the Block facade. The signing operations use the nominal transaction
types in §5 and share the private field models with the envelope codec.
EIP-155 takes a supplied `U64` after the legacy record. The full hash
queries the signed legacy RLP or the complete supplied typed bytes.
Each operation returns one `KeccakQuery` action. EELS
`src/ethereum/forks/amsterdam/transactions.py:942–1115`.

### Supplied effective gas price (Q106)

| EELS source at `59c1473d` | Lean declaration | Domain and result | Laws and controls |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/transactions.py:811–837` | `STFSpec/Block/EffectiveGasPrice.lean`, exported by the Block facade | All five raw variants and any Nat base fee. Compare the selected price or cap before the admitted calculation. Return the complete fee or local error. | `calculateEffectiveGasPrice_eq` is the complete ordinary law (§7). Private facade controls exercise all variants and the future indexed mappings (§4). |

### Supplied raw transaction parameters

`STFSpec.Block.TxParams` is exported through `STFSpec.Block`; its three independent
fields are `Nat`, in the §5 order. This is the guided parameter abstraction, not
an EELS transaction class. EthFork retains source-inventory ownership of the
three Amsterdam constants and supplies their value ([EthFork §3](EthFork.md#3-eels-source-map)).

| Guided provider / source context | Lean declaration and domain | Effects / failures | Law / validation / status |
|---|---|---|---|
| §5; EELS `transactions.py:59,69,77` parameter context, values owned by EthFork | `STFSpec.Block.TxParams : Type`; `TxParams.mk : Nat → Nat → Nat → TxParams`; projections `blobCountLimit`, `accessListAddressFloorTokens`, `accessListStorageKeyFloorTokens : TxParams → Nat` | Every raw Nat triple, including zero, unrelated and arbitrarily large values; exact stored inputs, no state effects, errors or proof premises | **supplied:** ordinary structure construction/projections. Private `Conformance/Block/TxParamsCallerProofs.lean` clients check exact public types, all arbitrary projections, complete reconstruction and each single-field update preserving both other fields; zero/distinct/large guards. No extra public law or WF predicate. |

The floor inputs count tokens per access-list occurrence, before multiplication
by the separate VM floor-token gas price (`transactions.py:747–764`). Blob admission
reads the current module global (`:648–654`). Future consumer/source correspondence
must bind those original globals and dependency interpretation; constructing this
record implements neither admission nor intrinsic costing.

### Supplied raw system addresses and budgets

`STFSpec.Block.SystemAddrs` is exported through `STFSpec.Block`, with the exact
§5 order: eight independent `EthBase` `Address` fields followed by two independent
`Nat` fields. This is the guided runtime parameter abstraction; EELS has no
corresponding record. EthFork retains R-F2 source-constant and concrete-value
ownership ([EthFork §2–§3](EthFork.md#2-requirements)).

| Guided provider / source context | Lean declaration and domain | Effects / failures | Law / validation / status |
|---|---|---|---|
| §5; EELS `fork.py:103–129` and `requests.py:49–51` parameter context, values owned by EthFork | `STFSpec.Block.SystemAddrs : Type`; `SystemAddrs.mk` takes eight `Address` arguments and two `Nat` arguments; exact §5 projections | Every well-typed ten-field record, including equal/zero/unrelated addresses and zero or arbitrarily large independent budgets; exact stored inputs, no effects, errors or proof premises | **supplied:** ordinary structure construction/projections. Private `Conformance/Block/SystemAddrsCallerProofs.lean` clients check the complete constructor/projection types, every arbitrary projection, complete reconstruction and all ten single-field updates preserving all nine unrelated fields. Complete nominal-address and twenty-byte-list observations cover zero, distinct field markers and large independent budgets. No extra public law, default, instance or WF predicate. |

EthFork §3 supplies the concrete R-F2 value and its full-field controls.
The raw Block projection forwards the supplied address below. Selected
Fork assembly, request consumers, actual runner callers, context
inheritance and source coherence remain open (F8). The future
producers pass the context address to `emitTransferLog` after the
Frame (EthVmCore §§3 and 7).

### Supplied block configuration and runner projection

| Source context | Lean declarations | Domain and result | Checks |
|---|---|---|---|
| EELS `src/ethereum/forks/amsterdam/fork.py:103–129`, `src/ethereum/forks/amsterdam/requests.py:49–51` and `src/ethereum/forks/amsterdam/vm/gas.py:39–254` provide parameter provenance. F8 and Q83 specify the project assembly. | `BlockConfig m` and `BlockConfig.runnerEnv` in `STFSpec/Block/BlockConfig.lean`, exported by the Block facade. | Retain all nine supplied fields, including the deposit event topic and request tags, under the table's `Monad m` premise. Construct `VmConfig` from the complete gas, state gas and limits fields. Forward the original certified table and the selected system address directly. | Private complete constructor and runner projection equations, table certificates and finite controls (§§4 and 7). |

The transport uses the existing `RunnerEnv m` constructor. EthFork supplies
concrete prices and addresses. The selected Fork configuration and table
construction, validity premises and actual runner callers remain open.

The supplied nine-field configuration and five-field `RequestTags` record
in `STFSpec/Block/BlockConfig.lean` retain the approved F8 fields in §5 order.
The topic and tag record are stored independently of the original fields.
`BlockConfig.runnerEnv` reads the supplied table, VM inputs and system
address. EthFork supplies the selected topic and tag values. The private
R-RQ action uses them in the deposit parser and ordered appends. The
configured Block entry remains open.

### Implemented fixed deposit extraction

| EELS operation/domain | Lean definition | Ordinary laws | Tests / limits |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/requests.py:170–271`, every finite bytes value | `STFSpec/Block/DepositData.lean`: existing eleven-tag `DepositError`; `extractDepositData : ByteArray → Except DepositError ByteArray` | `extractDepositData_eq`: complete length/offset/size priority and all successful bytes through public Base Bytes and Uint models; `size_extractDepositData`: success implies size 192 | `DepositDataCallerProofs.lean` privately checks the exact full public-law type, length-first and offset-before-size consequences and size; `DepositDataGuards.lean` checks all eleven constructor identities and complete zero-field output. `scripts/DepositDataNativeTests.lean` emits complete inputs and results for the independently frozen 142-case `deposit_cases.json`. `deposit_data_differential.py` checks complete bytes and tags. Its optional source mode checks the original `InvalidBlock` class, arguments and eleven messages at `59c1473d`. `scripts/test_deposit_data_output_parser.py` checks malformed framing, keys and types, every successful output byte position, wrong error identities and messages, and source pin admission in normal and optimized Python. The catalogue includes the default 576-byte EELS log described below, eleven single corruptions, empty/575/577 lengths, high word bits, simultaneous failure priority and ignored nonzero padding. No EVM/fixture/guest execution pass, source allocation/resource equivalence or runtime authentication follows. |

The standalone helper supplies the existing R-RQ extraction only. Its constants
are local literals, not a new `DepositLayout` public API. The readable definition
uses public packed slices and unbounded Uint reads directly; no separate fast path,
representation substitution or additional public helper is introduced. Each word
window has at most 32 bytes, and each assembled output buffer has at most
192 bytes; these per-buffer bounds make no total allocation-volume claim. The independently sealed
source observations retain interpreter/installed-RECORD/native-library/host trust
limits; the committed parser checks their observation projection, not the seal.

The frozen catalog identity is SHA-256
`1d1388e3d29c39e373fbcb7c423e744d3badfd97de7facb5e4593c571c717b85`.
Its `pinned_test_default_log` is the complete default log in EELS
`tests/prague/eip6110_deposits/test_modified_contract.py:48–75`, emitted at
`:142–155`. Independent literal PUSH/MSTORE/LOG inspection matched every byte to
the `tests-zkevm@v21.0.0` fixture archive member
`fixtures/blockchain_tests/for_amsterdam/prague/eip6110_deposits/modified_contract/extra_logs.json`
(SHA-256 `eb0633cedf46233f7e577721f85f18b676fbcd29a1a000aa145cace5ca0d57a8`),
test `test_extra_logs` with `include_deposit_event_True` and
`extra_event_type_no_topics`. The original helper was called on that exact payload;
the inspection did not execute the fixture transaction or EVM.

At `59c1473d`, the original helper used `ethereum-types` 0.4.1 for `Uint`
and `ulen`. Its observations matched all 142 complete Lean rows in normal
and optimized Python on the original frozen catalogue [V].

### Implemented ordered execution-request commitment

| EELS operation/domain | Lean definition | Ordinary law | Tests / limits |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/requests.py:307–328`, every finite ordered list of finite bytes | `STFSpec/Block/RequestsHash.lean`: `computeRequestsHash : List ByteArray → Hash32`; pure value, no failure channel/consumer; **discharged for provider composition** | `computeRequestsHash_eq` identifies every ordered inner SHA digest byte, the exact concatenated outer preimage, outer SHA and `Hash32.ofBytes32`; private packed/List equality | `RequestsHashCallerProofs.lean` privately checks the whole facade law and derives full output bytes, empty/singleton/pair equations and exact model preimage size via public providers. `RequestsHashGuards.lean` checks complete empty/one-empty/two-empty/three-empty/abc anchor digests. `scripts/RequestsHashNativeTests.lean` emits all ordered request byte strings and all 32 actual output bytes for 298 independently frozen cases. `requests_hash_differential.py` checks complete rows and optionally couples both original-source modes at `59c1473d`. `scripts/test_requests_hash_output_parser.py` checks for altered digest bytes, request bytes/order/length, omitted/extra/duplicate rows, malformed framing/keys/hex, wrong types including bool-as-int counts, and source pin admission, in normal and optimized Python. Source/environment/seal authentication is separate from observation admission. |

The catalog `STFSpec/Conformance/Block/requests-hash-cases.json` has SHA-256
`98796c0f42b6672d35b706372f4af409e0197ea98f1fa35bda8660ac23e43be2`.
Its expected bytes were frozen before EELS or Lean observations, using separate
OpenSSL CLI inner/outer composition and fixed empty/abc anchors. The CLI and
Python hashlib share OpenSSL; this supplies no independent cryptographic
implementation claim. Both exact original-source observation projections are
checked separately from their packet/interpreter/native-library authentication.

At `59c1473d`, the original helper used OpenSSL-backed `hashlib.sha256` in
the observed interpreter. Its observations matched all 298 complete Lean rows
in normal and optimized Python on the original frozen catalogue [V].

Cases retain empty and repeated requests, reverse order, every singleton prefix,
unknown prefixes, split-boundary contrasts, inner lengths at the 55/56 and 64 SHA-256
padding boundaries and outer count 256. These are finite observations, not a universal
host/source equivalence proof.

The private packed builder reserves `32 * requests.length` and emits all 32 bytes
of each inner digest through public byte folds. Its ordinary equality identifies
the readable private List model. Assembly pushes each inner byte once without
repeated whole-prefix copying. The materialized preimage has exactly 32 bytes per
request; this analytical storage statement is separate from EELS's incremental
hashlib API and from SHA provider working storage, total allocation volume,
compiled ownership, throughput and C1–C4 cost claims. No public helper, hash seam,
carrier instance, validator, prefix guard or Keccak query is added.

### Implemented ordered logs bloom

| EELS operation/domain | Lean definition and effects/failures | Ordinary laws / status | Validation and limits |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/bloom.py:29–87`; every finite array of existing `Core.Log`, with arbitrary topic counts and duplicates | `STFSpec/Block/LogsBloom.lean`: `logsBloom {m} [Monad m] [KeccakQuery m] (logs : Array Core.Log) : m Bloom`; query each exact 20-byte address, then its exact ordered 32-byte topics, once per occurrence; ignore data; underlying failures stop traversal and retain the supplied monad's effects without translation, retries or queries after failure | `logsBloom_eq` identifies the complete flattened ordered query/fold action and all 256 result bytes; `logsBloom_empty` and `logsBloom_append` give zero/no-query and same-context sequential composition. All three ordinary laws are discharged under `LawfulMonad` for sequencing normalization; the operation needs only `Monad`. Private packed-size/bit-update/Hash32-selector/full-action reference equality is discharged; no oracle purity/stability/concrete-answer premise | `LogsBloomCallerProofs.lean` privately checks each complete facade type and derives data irrelevance and the address-only action through public providers. `LogsBloomGuards.lean` checks 74 interpreted controls (72 synthetic/effect controls, concrete empty and the complete single-log known answer) and eight archived two-receipt bloom controls (§4); `scripts/LogsBloomNativeTests.lean` emits all 112 complete frames described below, retaining synthetic answers and complete state/error/query observations. All 20 frozen cases retain every input byte, 85 ordered complete preimages/digests and complete 256-byte results; `logs_bloom_differential.py --check-target` strictly checks exact full native rows against the frozen catalogue; it imports no EELS and runs no source observations. `scripts/test_logs_bloom_output_parser.py` rejects malformed framing/schema/types, duplicate/omitted/extra/order/value changes in normal and optimized Python. Tests and finite source coupling do not establish generic oracle interpretation coupling or host/crypto/resource equivalence. |

The independent 20-case source catalog has SHA-256
`c71977a78af98659336dc051fbcb00c6d9df0856a289eeb1d4d7d0dea70aa940`.
It is retained unchanged as `source_catalogue` within
`STFSpec/Conformance/Block/logs_bloom_cases.json`; the complete combined file has
SHA-256 `6fe020501102507a348d249da59332a822f691a867279e1153f092249a91160a`.
The combined catalog freezes 112 complete target frames: 20 actual `Id` runs,
20 recording-State runs whose oracle delegates to `KeccakQuery Id`, and 72
synthetic/effect controls. Frames retain each actual call's complete inputs, result,
query preimages/digests, cursor and forwarding state. The `logs-bloom-v1` header
binds count 112, source count 20, source query count 85 and synthetic count 72;
the footer binds the complete catalog identity and frame count. Its synthetic inputs,
answers and full expected frames were frozen before the conformance engineer read
or executed the new operation. The source catalog's full inputs, complete expected
outputs, digests and bit positions were prepared
before reading/invoking original Bloom source or new Lean Bloom code. Expectations
use integer bitset composition and PyCryptodome Keccak; the actual original source
uses mutable-byte updates and observed OpenSSL Keccak dispatch. The independent
composition and distinct observed backend dispatches do not prove cryptographic
correctness. Original-source/runtime authentication is a separate evidence gate
from strict admission of those observation projections. The source-catalogue
preparation, the original-source runs and their authentication are out of tree: in
this repository, `logs_bloom_differential.py --check-target` compares the native
output with the frozen catalogue only.

Production threads one fixed-size packed byte buffer through log/topic array
folds. Each answer selects byte pairs 0/1, 2/3 and 4/5, masks to eleven bits and
performs three byte OR updates; exact index bounds and big-endian orientation
are proved with public Base/Hash32 contracts. Final checked fixed-byte construction
is proved successful at size 256. List and growing-Nat bitset models stay outside
the production call path. The code and generated C expose bounded buffer updates
and array traversal; they establish no compiled uniqueness, allocation-volume,
peak-space, source-host failure, timing or C1–C4 claim. Receipt/header/BlockOutput
integration, F20 coherence, full block execution and guest/EEST readiness remain
separate obligations.

### Supplied transaction and receipt trie-value dictionaries (Q125)

| Exact pinned source | Supplied Lean declarations | Complete value contract |
|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:252–269,325–338,429–439` and Amsterdam `transactions.py:535–554,1102–1115`, `blocks.py:394–414`, `fork.py:1038–1042,1073–1084` | `BlockTx.trieValue` in `TransactionEnvelope.lean` and `EncodedReceipt.trieValue` in `ReceiptEnvelope.lean` | The pure interpretation encodes legacy RLP and preserves every supplied typed byte. The complete §5 laws describe the absent case and stored-value validity. The transaction hash retains its existing action. |

## 4. Tests

- **Q125 controls.** `TrieValueControls.lean` uses the Block facade
  and checks the four complete laws, local dictionary selection and
  absence of global inference. It checks all legacy fields, both
  absent cases and complete raw typed bytes, including empty and
  leading-zero buffers. Private ordinary proofs cover every output
  of both envelope producers and the complete shared-preimage
  hash action. Both pinned Python modes agree on the six complete
  transaction and receipt pairs and the raw source preparation
  checks. Dense block integration is a separate gate.

- **Block chain history.** `BlockChainControls.lean` checks the complete
  result and query through the Block facade for histories of length 0, 1,
  255, 256, 257 and 512. The tests use deliberately non-linked headers,
  repeated hashes, a nontrivial latest header, state and body changes and
  an oracle that records and propagates a failure. The typed differential
  controls call Amsterdam's actual helper under both Python modes and
  compare every selected hash, every queried header byte and the error
  observations in two suites of nine cases. EELS
  `src/ethereum/forks/amsterdam/fork.py:188–225` at `59c1473d`.

- **Registered sender.** Eighteen out-of-tree controls check complete
  sender results and Keccak inputs for both legacy forms, all four typed
  forms, and reached signature or chain-ID failures. Four further
  controls use the registered entry and check the complete reached hash
  and payer inputs. Both pinned Python modes distinguish the chain-ID
  rejection, the scalar rejection, the static gas rejection and the first
  payer read. The repository does not commit these controls. EELS
  `src/ethereum/forks/amsterdam/transactions.py:860–939` and
  `src/ethereum/forks/amsterdam/fork.py:538–546,1034–1049` at `59c1473d`.

- **Indexed settlement (R-PT).** Three out-of-tree Lean controls run
  settlement through the receipt worker. They cover the complete
  successful state and stopped credit or clear actions. An out-of-tree
  comparison against both pinned EELS modes checks all 265 receipt bytes,
  three gas counters and both balance credits. The repository does not
  commit these controls. EELS
  `src/ethereum/forks/amsterdam/fork.py:965–1001,1057–1093` at `59c1473d`.

- **Receipt production (R-PT).** `ReceiptProductionControls.lean` checks the
  complete action through the Block facade. The interpreted controls cover all
  five transaction variants, success, revert, exceptional halt, empty logs and
  repeated logs and topics mixed with distinct entries. For each of the 20
  cases, the controls decode the receipt returned by `makeReceipt`. They compare
  the success flag, cumulative gas, bloom and every address, topic and data byte
  of the ordered logs. Prior pinned differential controls in both source modes
  compare 25 complete results, including the legacy receipt fields, all 11,785
  wire bytes and all 155 ordered Keccak query inputs. A raw exceptional halt
  with supplied nonempty logs keeps those logs and their queries. EELS
  `src/ethereum/forks/amsterdam/fork.py:628–662` at `59c1473d`.
- **Signed STOP receipt (R-PT).** `GoldenStopTransactionControls.lean`
  checks the complete 269-byte typed receipt and the receipt-root hash for the
  Amsterdam EEST `test_existing_account_no_refund` transaction. It uses the
  actual local settlement and receipt producer, then the unsecured trie root
  at the RLP encoding of ordinal zero. The sender credit and the zero beneficiary
  credit run in order, and the latter retains the absent account's tombstone and
  storage clear. EELS `src/ethereum/forks/amsterdam/fork.py:327,965–1001,1057–1084`
  at `59c1473d`. This control does not execute a Lean block or guest.
- **Transition receipts (R-PT).** `TransitionReceiptControls.lean` decodes
  and re-encodes each signed envelope, checks its archived transaction hash,
  and settles the supplied frame observations before producing its receipt. It compares all 804 receipt bytes,
  cumulative gas and each singleton receipt root against the three accepted
  BPO2-to-Amsterdam records. Legacy and type-4 receipts report failure, and
  the type-1 receipt reports success. The logs are empty in all three. The
  frame gas, refund and error observations are test inputs, not Lean execution
  results. EELS `src/ethereum/forks/amsterdam/vm/gas.py:1163–1228`,
  `src/ethereum/forks/amsterdam/fork.py:628–662,1055–1084` and
  `src/ethereum/forks/amsterdam/blocks.py:394–414` at `59c1473d`.

  Each control uses `blocks[1]` from the pinned archive. The member paths
  below are relative to `fixtures/blockchain_tests/for_bpo2toamsterdamattime15k/`.
  The SHA-256 values identify the complete `statelessInputBytes`.
  The expected fields come from `receipts[0].rlp`, `receipts[0].transactionHash`,
  `blockHeader.gasUsed` and `blockHeader.receiptTrie`.

  | Archive member | Input SHA-256 |
  |---|---|
  | `amsterdam/eip7997_deterministic_factory_contract/keyless_deployment/keyless_deployment_after_fork.json` | `a9147e3d299b88a51759421e2401ba36210bee713bbb564d9847c9362ef69b18` |
  | `amsterdam/eip7981_increase_access_list_cost/fork_transition/access_list_intrinsic_across_amsterdam_transition.json` | `287d85045c0156eeee8b038297965b6852c4b5711e0d37770cffdce5b9adba29` |
  | `amsterdam/eip8038_state_access_gas_cost_increase/fork_transition/auth_intrinsic_at_transition.json` | `380d5da83d8b8067fa1c7ba1a893665ff64d906187f1c3f385a720d8de8bdb75` |

- **Logged Amsterdam transfer receipt (R-PT, F8, F20).**
  `TransferReceiptControls.lean` checks the signed transaction bytes and hash.
  It passes the source-recovered sender and the decoded recipient and value to
  `emitTransferLog`, using the Amsterdam system address and the queried F20
  topic. It checks the complete log, all 256 bloom bytes and the same four
  ordered query inputs separately for `logsBloom` and `makeReceipt`. Those
  traces exclude F20 acquisition, transaction hashing and trie hashing. The
  guard checks all 426 receipt bytes and both singleton trie roots at `rlp(0)`.
  The supplied frame observations give cumulative receipt gas of 204,600 and
  state-dominant header gas of 183,600. The Lean control neither recovers the
  sender nor executes the transfer, state updates, frame or guest.

  The accepted `blocks[0]` record is
  `test_simple_transfer_emits_log[fork_Amsterdam-blockchain_test_from_state_test]`
  in `fixtures/blockchain_tests/for_amsterdam/amsterdam/eip7708_eth_transfer_logs/transfer_logs/simple_transfer_emits_log.json`.
  Its `statelessInputBytes` SHA-256 is
  `3fc6c201f248322f3914ea2f70065c31b46b03316a102b71137adc44075431e7`.
  Both pinned Python modes supplied the same sender and frame observations and
  agreed with the archived log, receipt and header commitments. The expected
  query order follows the source traversal of the archived log. EELS
  `tests/amsterdam/eip7708_eth_transfer_logs/test_transfer_logs.py:48–67`,
  `src/ethereum/forks/amsterdam/vm/__init__.py:35–38,247–283`,
  `src/ethereum/forks/amsterdam/vm/gas.py:1163–1228`,
  `src/ethereum/forks/amsterdam/fork.py:628–662,1038–1084`,
  `src/ethereum/forks/amsterdam/blocks.py:394–414` and
  `src/ethereum/forks/amsterdam/bloom.py:29–87` at `59c1473d`.

- **Raw chain context.** `ChainContextControls.lean` checks the three
  fields through the Block facade and proves arbitrary independent
  replacements. The interpreted cases cover both parent variants with
  empty histories, duplicate hashes in an unlinked history, and 263 entries. The typed
  differential controls call the pinned constructor in both Python modes
  and compare the complete chain ID, every hash, parent variant and its
  complete standard RLP bytes in six cases. EELS
  `src/ethereum/forks/amsterdam/fork.py:138–150` at `59c1473d`.

- **BAL updater (Q118).** `BalUpdaterControls.lean` calls the actual
  Block facade. Raw Lean controls cover missing, repeated and omitted
  order keys, absent slot metadata, orphan slot metadata, retained
  zero writes and repeated code reads with different complete answers.
  Private ordinary equations in `BalBuilder.lean` give the whole
  action, cached absence and zero, skipped entries and the changed-only
  nonce check. A private ordinary theorem proves the exact optional
  account memo at the active index for one selected address under §7's
  premises. The pinned differential ran 15 programs with 17 updater
  calls in both Python modes. On success it checked the complete BAL
  wire, provider trace and code-read observations. It checked the
  first reached failure and full local payload on errors, without
  comparing a partial Python builder to a returned Lean value.
  Cases cover same-index memo reuse, new index capture, block account
  tombstones, block slot and clear priorities, code overlays, maximum
  changed nonce, unchanged wide nonce and competing lookup failures at
  the account, storage-address and slot visits. Source order uses the
  enumeration premises in §7. EELS
  `src/ethereum/forks/amsterdam/block_access_lists.py:690–824` and
  `src/ethereum/forks/amsterdam/state_tracker.py:228–259` at `59c1473d`.

- **Maximum execution gas fee (R-CT).** `MaxGasFeeChecks.lean` uses the Block
  facade. Private clients prove the complete product on every raw record and
  zero for a zero supplied limit. Twenty interpreted cases match the pinned EELS
  results, with all five transaction variants at four limits. The limits are
  zero, one, five above the stored gas and `2^300`. The cases distinguish the
  execution fee cap from the priority fee and blob fee, and include products
  wider than 256 bits. EELS `src/ethereum/forks/amsterdam/transactions.py:840–847`
  at `59c1473d`.

- **Transaction nonce (R-CT).** `NonceControls.lean` checks the complete
  result through the Block facade. Private proofs give the selected nonce and
  all three comparison branches for arbitrary inputs. Seventy-five interpreted
  cases cover all five constructors, zero, one, a set high bit and the maximum
  carrier nonce. The sender cases include equality, adjacent values, values
  beyond the carrier maximum and a 301-bit value. The pinned comparison
  checks both exact exception messages and the complete equality result.
  EELS `src/ethereum/forks/amsterdam/transactions.py:850–857` at `59c1473d`.

- **Admission through the first sender read (R-CT).** Nine out-of-tree
  controls run `beginAdmissionThroughCapacity` and compare the complete
  payer response and observed read sequence with both pinned EELS modes.
  The repository does not commit these controls. EELS
  `src/ethereum/forks/amsterdam/fork.py:538–546` at `59c1473d`.

- **Reached payer code and environment (R-CT).** Six out-of-tree code
  cases exercise the reserved empty hash, delegation, invalid sender code
  and reached provider errors. Five out-of-tree controls compare the
  complete transaction environment, initial paid-write set and ordered
  Keccak inputs in both pinned EELS modes. Further out-of-tree Lean
  controls exercise the registered entry and check its account and code
  observations. The repository does not commit these controls. EELS
  `src/ethereum/forks/amsterdam/fork.py:571–624` at `59c1473d`.

- **Upfront debit (R-CT).** Six out-of-tree controls compare the reached
  payer, nonce update, balance write and account, code and storage
  observations with both pinned EELS modes. The cases include legacy,
  access-list, creation, blob, set-code and a balance exactly equal to the
  fee. The repository does not commit these controls. EELS
  `src/ethereum/forks/amsterdam/fork.py:924–962,1051–1053` at `59c1473d`.

- **Funded continuation (R-CT).** Out-of-tree controls run
  `fundAfterPayerChecks` on creation and non-creation, exact and capped
  payments, blob fees, and reached reread or debit failures. They compare
  the observations and complete query preimages with both pinned EELS
  modes. The repository does not commit these controls. EELS
  `src/ethereum/forks/amsterdam/fork.py:577–624,947–962` at `59c1473d`.

- **Checked execution and settlement handoff (R-PT).** Four out-of-tree
  Lean controls prove complete result equations for supplied preparation
  failure, internal runner failure, typed runner failure and settlement
  after a runner result. Every equation includes the reached state. The
  settlement equation uses the transaction tracker returned by the executor.
  The repository does not commit these controls. EELS
  `src/ethereum/forks/amsterdam/fork.py:1055–1093` at `59c1473d`.

- **Payer pricing (R-CT).** Nine out-of-tree pricing controls compare the
  full selected fees and indexed failures in both pinned EELS modes.
  A further out-of-tree Lean control runs the admission action through
  pricing and retains the reached account observation. The out-of-tree
  `TransactionBlobQuoteControls.lean` checks the maximum at fee-cap equality
  and above the quote, the indexed failure below the quote, maximum-width
  input and the empty-list skip at a zero divisor. Its rejection law uses
  the exact quote. The repository does not commit these controls. EELS
  `src/ethereum/forks/amsterdam/fork.py:546–570` at `59c1473d`.

- **Capacity and first sender read (R-CT, Q110).** Seven out-of-tree Lean
  controls run the supplied static and capacity workers. They cover the
  execution, state and blob rejection order and a successful first sender
  read. Pinned EELS observations in both interpreter modes compare the
  ordered capacity checks and the first sender read, with a supplied
  sender recovery and account provider. The repository does not commit
  these controls or observations. EELS
  `src/ethereum/forks/amsterdam/fork.py:542–546` at `59c1473d`.

- **Effective gas price (Q106).** `EffectiveGasPriceControls.lean` checks
  47 complete results through the Block facade. Both plain variants cover
  rejection, equality and success above the base fee. The three capped
  variants cover both rejection operands, cap equality and priority below,
  equal to and above the residual cap. The controls include the maximum
  guest base fee and wider raw Nat prices. Private clients verify both
  indexed mappings at an arbitrary index. Pinned source comparison uses
  the reached host premise in §7. Inclusion controls still need to check
  the ordered call after the sender read and before the later checks.

- **Block gas capacity (Q110).** Check all three indexed ordinary
  rejections at an actual transaction index. Verify that blob-gas
  calculation precedes helper entry and capacity rejection precedes the
  sender account read. Construct the exact three Core counters from
  BlockOutput and prove the local bounds along the actual transitions.
  EthVmCore §4 owns the complete standalone result controls.

- **Raw intrinsic gas cost.** `IntrinsicGasCostChecks.lean` imports only the
  Block facade. Private clients check the constructor and projection types,
  ordered projection of both arbitrary inputs and reconstruction of the record.
  Four interpreted guards compare both fields for unequal positive values, two
  zeros and a value above `2^256` in either field with zero in the other.

- **Intrinsic gas calculation (Q111).** `IntrinsicPricingControls.lean`
  checks 20 complete results through the Block facade. The controls
  cover all five variants, 33-byte creation, self-transfer with value,
  another recipient with zero and high unsigned value, and repeated
  accesses, slots and authorizations. They vary both calldata prices,
  including zero and a standard price distinct from four, and cover
  a distinct configured zero field and results above 256 bits. The
  focused comparison checked both returned fields in 207 cases
  against pinned EELS `transactions.py:687–796` at `59c1473d`
  in normal and optimized Python with matching selected schedules.
  Actual inclusion, failure order, state effects and settlement are
  separate.

- **Static transaction admission (Q113).** `StaticAdmissionControls.lean`
  checks 27 complete results through the Block facade. The focused
  source matrices compare 27 and 40 typed results with pinned EELS
  in normal and optimized Python. The cases cover all five carriers,
  full nonce widths, creation size, both gas limits, fees, blob count
  and first-byte order, and authorization presence. Competing failures
  check the four `Fin 4` reasons and the preliminary order. The source
  traces check whether pricing ran and confirm return of the original
  successful cost. Both typed matrices compare the complete result.
  The source-only malformed blob and set-code inputs locate the
  recipient guard outside the typed domain.

- **Block configuration.** `BlockConfigChecks.lean` checks every raw field,
  complete reconstruction and the exact runner environment through the
  Block facade. It reuses the table's lookup-domain and meter certificates
  on arbitrary actions under `Monad`. It checks independence from the
  raw block and transaction parameters and other system values. A finite
  control forwards a synthetic caller address, zero and large policy
  inputs, and a certified entry that returns the complete meter and bytes.

- **Request configuration (F8).** The Block facade and
  `BlockConfigChecks.lean` check full constructor and projection order,
  independent updates and reconstruction of both records. Controls vary
  the full topic and each tag independently of the address and runner
  policy, including repeated, zero and nonmonotone raw tags. The migrated
  pricing, static admission and signed STOP controls keep their existing
  observations. Out-of-tree controls of the configured deposit parser test
  independent topic and address selection. The out-of-tree R-RQ controls
  below check sparse groups, complete returned bodies and reached failures.

- **Header blob price comparison (R-VH).** The out-of-tree
  `HeaderBlobQuoteControls.lean` checks `calculateExcessBlobGas` at equality
  and below the scaled-price comparison bound. It also checks zero price,
  zero bound, maximum-width excess and checked-sum overflow. Its complete
  action law compares the result with the exact Taylor calculation.

- **Header gas limit (Q103).** `GasLimitControls.lean` calls the Block facade and
  compares 19 whole Bool results. It uses the actual Amsterdam gas schedule for
  both endpoint equalities, the adjacent accepted limits, and children at and
  below the minimum. Synthetic schedules vary the minimum and factor independently.
  They check the empty interval, the first positive quotient, a rounded-down
  quotient, factor one, and both endpoints and adjacent accepted limits for a
  parent above 2¹⁷⁰. The private equations in §7 apply to arbitrary admitted
  inputs. The Q114 controls below cover the standalone base-fee result.

- **Base-fee calculation (Q114).** `BaseFeeControls.lean` checks 16
  complete results through the Block facade. The focused comparisons
  check 16 root cases and 20 independent author cases in both pinned
  Python modes. They cover strict Q103 endpoints, the inclusive minimum,
  equal usage, minimum increase, rounded and nonzero decreases,
  selected repricing and a wide parent fee. Rejected limits and
  accepted equality include unused zero divisors. Source-only cases
  locate the reached zero divisions at `fork.py:387,397,400,414,1147`.
  Actual header admission controls still need to check limit rejection
  before fee mismatch and suppression of later checks.

- **Block errors.** `BlockErrorChecks.lean` uses the Block facade to
  reconstruct every `BlockError` and to check exact routing for every
  State and VM error. Private proofs preserve arbitrary witness
  payloads, both chain IDs with their index, and nested RLP diagnostics.
  They distinguish the reserved arithmetic balance-overflow tag from
  the reached State error. An arbitrary-action proof checks both
  transformer runs, and interpreted guards distinguish internal
  failure, typed failure and success with complete fuel depth and BAL
  quantities. A private Q121 client checks the complete result of
  `runVmChecked` on a supplied fault and its generic Block mapping.
  Actual authorization and decoded caller wiring remain open.
  A separate Q134 client checks that both adapters retain the payload-free
  paid zero-denominator fault as a VM fault, not as an internal failure or
  a block arithmetic error.

- **BAL Block error adapter (Q119).** `BlockErrorChecks.lean` extends
  exhaustive reconstruction with the new case and proves both complete
  adapter branches through the Block facade. It checks every State error
  case, including an arbitrary witness payload, and a nonce above the
  U64 range. Source correspondence at the reached conversion uses the
  Q118 controls above. The caller proof owns the full incorporation order.

- **Header errors.** `HeaderErrorChecks.lean` uses the public Block
  facade to check exhaustive elimination, all twelve constructor
  positions and the ordered source-site correspondence. Thirty-two
  source probes per Python mode check each rejection site and
  acceptance for Amsterdam and bpo5 parents. Paired failures check
  precedence, including gas-limit rejection before fee mismatch
  and an ommers failure that suppresses the parent query. The
  reached queries retain the complete encoded parent.

- **Block access list gas limit (Q101).** `BlockAccessListGasLimitControls.lean`
  checks 44 complete results through the Block facade. The source cases cover
  both threshold sides, exact fit, empty input, repeated addresses, duplicate
  high-bit keys and read/write overlap at selected positive prices, including
  a price above the word width. Other cases check zero allowance and changes
  to unrelated payloads. Pinned checks in both Python modes compare both
  rejected numbers. Separate source cases observe that item counting precedes
  zero-price division. Body composition still needs to check that the validator
  receives the built BAL and the environment's gas limit after requests and
  that an earlier failure suppresses the call.

- **BAL builder initialization and index update.** Private equations in
  `BalBuilder.lean` check all four fields. The interpreted controls compare
  the empty value and replacement at zero, at the `U32` maximum, below the
  previous index and at the same index with nonempty tables. The memo lookup
  checks distinguish a captured absent account from a missing key. Pinned
  source controls exercise initialization and these index replacements in both
  Python modes.

- **Raw BAL builder mutations (Q112).** The private control in
  `BalBuilder.lean` checks last storage value, unsigned nonce maximum,
  final-write erasure, preserved reads, and retained index and memos.
  The focused pinned comparison used 46 complete raw snapshots in
  each Python mode and checked the same raw results with the
  implementation's private fields. These include all ten operations,
  selected indices that differ from the stored one, zero and maximal
  U32 indices, same-index overwrite, smaller and equal nonce inputs,
  absent removals, repeated reads and touched accounts. Each comparison
  includes the stored index, both memos and all raw ordered account
  data. Rendering, memo capture and incorporation have separate
  controls. EELS
  `src/ethereum/forks/amsterdam/block_access_lists.py:351–622`.

- **BAL materialization.** `BalBuilderOutputControls.lean` checks both
  empty outputs, a touched-only entry from the block account reads,
  lossless high storage keys, writes excluding only the same account’s
  read, and a retained read reappearing after the last write is removed.
  The focused pinned comparisons check all fields and 1,664 RLP bytes
  across both operations on ten typed inputs in each Python mode.
  The inputs also cover full address order, unsigned slot and access-index
  order, empty code, code with zero bytes, and repeated changes.
  EELS `src/ethereum/forks/amsterdam/block_access_lists.py:625–687,827–847`.

- **Raw transaction access entry.** `AccessControls.lean` imports the Block
  facade. Private clients check the exact constructor and projection types,
  both projections together on arbitrary inputs, complete reconstruction and
  independent replacement of each field. Two interpreted guards compare every
  address byte and every slot byte in an empty sequence and an unsorted sequence
  with its first slot repeated. The byte samples include leading zeros and high
  bits.

- **Raw transactions (Q104).** `TransactionCarrierChecks.lean` checks complete
  projections and reconstruction on arbitrary fields through the Block
  facade. The private sum clients check exact payload equality and distinguish
  variants. Ten interpreted controls compare every field against pinned EELS
  record observations, including absent versus zero-address recipients, all
  nested bytes and ordered duplicates of accesses, slots, blob hashes and
  authorizations. The transaction gas limit and fee fields of source type
  `Uint` exceed the U256 bound. Separate guards check both `BlockTx` arms, including empty
  typed bytes and bytes with embedded zeros or unrecognized leading bytes.

- **Access-list classification.** `TransactionCarrierChecks.lean`
  checks all five results on arbitrary raw payloads through the Block
  facade. Its 26 concrete comparisons cover both legacy destination
  cases and all four typed formats with empty, repeated and reordered
  access-list entries. Distinct slots and repeated keys remain in the
  inputs. The pinned source comparisons use normal and optimized Python.
  EELS `src/ethereum/forks/amsterdam/transactions.py:505–510,1118–1129`
  at `59c1473d`.

- **Transaction envelope (R-TX-ENC).** `TransactionEnvelopeControls.lean`
  checks all five variant results through the Block facade, including
  arbitrary legacy identity. The focused source comparisons use the
  actual Amsterdam dataclasses. Normal and optimized Python agree on
  two complete legacy records and all 2,221 bytes of eleven typed
  envelopes. The cases cover absent recipients, a present zero address,
  required addresses, packed data at 55 and 56 bytes, wide unsigned
  fields, and ordered repeats in access lists, slots, blob hashes and
  authorizations. EELS
  `src/ethereum/forks/amsterdam/transactions.py:89–554` and
  `src/ethereum/forks/amsterdam/fork_types.py:32,87–97`.

- **Transaction envelope decoding (R-TX-DEC).** `TransactionDecodeControls.lean`
  checks the Block facade's arbitrary structured legacy identity, dispatch and
  complete Codec diagnostics. The pinned source comparisons cover 30 cases
  in each mode, with every field of ten accepted inputs checked in Lean.
  The remaining 20 cases exercise rejected dispatch, raw and typed shapes.
  Thirteen additional malformed cases check the first source field failure
  and the corresponding full Codec result, including arity, leading zeros,
  numeric bounds, recipient shape and ordered nested fields. The optimized
  source drops the assertion at 255. The local decoder follows the guided
  reserved-byte result. EELS `src/ethereum/forks/amsterdam/transactions.py:557–584`.

- **Transaction hashes (R-HASH).** `TransactionHashControls.lean` checks
  the Block facade with a recording oracle and the concrete Id interpretation.
  The focused checks cover 38 complete pinned source comparisons in both
  modes and eight transactions extracted from the authenticated EEST archive.
  Each comparison retains the complete query trace, preimage and digest.
  The source cases include independent chain IDs, distinct outer signatures,
  ordered repeated embedded authorizations and arbitrary typed bytes. The
  archive cases exercise both legacy parities with and without EIP-155,
  and all four typed variants. They check signing and full hashes over the
  actual transaction bytes. Sender recovery and whole-fixture execution remain
  separate. EELS `src/ethereum/forks/amsterdam/transactions.py:942–1115`.

- **Raw block.** `RawBlockChecks.lean` checks the four-field contract in §7
  through the Block facade. Six interpreted controls compare complete observations
  with the constructor at `59c1473d` in isolated normal and optimized Python.
  They cover empty arrays, both transaction arms, repeated transactions,
  empty and malformed typed buffers, nonempty ordered ommers and unsorted
  repeated withdrawals. Four cases replace one field and compare the three
  siblings. Every control compares all nested fields and bytes in order.

- **Raw block access list.** `BlockAccessListControls.lean` imports only the
  Block facade. Private clients check the six constructor types, each
  projection type, the outer alias, complete construction and reconstruction,
  and independent updates of all sixteen fields. Four interpreted guards compare
  the complete observations of an empty array, an account with empty lists, an
  account with repeated and unsorted nested entries, and an array with the same
  account in two positions. The controls retain all twenty address bytes, both
  empty and 64-byte code, leading zeros, zero and maximum indices, nonces,
  slots, balances and storage values.

- **Block access list forward RLP.** `BlockAccessListRlpControls.lean` imports
  the Block facade. Private proofs check all six complete models and the ordered
  outer List model on arbitrary inputs. Complete wire guards cover each record,
  full-width addresses, zero and maximum unsigned values, numeric zero versus
  a zero code byte, and string and list payloads at 55 and 56 bytes. Outer
  controls cover an empty array, one account, ordered distinct entries and a
  repeated account. Nested controls retain unsorted duplicates and overlapping
  read and written slots.

- **Withdrawal trie byte dictionary.** `WithdrawalTrieValueControls.lean` checks
  the exact dictionary and law types through the Block facade. It checks that
  importing the facade and opening the Block and Withdrawal namespaces leave
  instance search unchanged. A local choice selects the named dictionary.
  Seven interpreted guards check complete short and 64-byte payloads, leading
  zeros, empty and absent encodings, concrete empty retention, default deletion,
  and the complete prepared map for valid input. Private proofs check invalid
  stored cases and the safety premise for actual preparation.
- **Block access list hash.** `BlockAccessListHashControls.lean` imports the
  Block facade and is built through `STFSpec.Conformance`. Its three interpreted
  guards compare the complete query preimage and all 32 concrete digest bytes
  with locked EELS observations. The inputs are an empty array, one account with
  empty changes, and a raw unsorted array with a repeated account, repeated
  nested entries and opaque code. A recording oracle checks one query before an
  existing trace and retention of a supplied answer for every control.
- **Raw receipts.** `ReceiptCallerProofs.lean` checks arbitrary values through the
  Block facade as described in §3. `ReceiptGuards.lean` contains nine interpreted
  guards. They cover both status values, zero gas and gas above `2^256`, all 256
  bloom bytes, empty and ordered duplicate logs, every address, topic and data byte,
  and each independent field update. The envelope guards compare a complete legacy
  receipt and empty and nonempty typed payloads, including an unknown prefix and
  embedded and trailing zero bytes.
- **Raw block output.** `BlockOutputControls.lean` imports only the Block facade.
  Private clients check the constructor and projection types, complete readback and
  reconstruction, and an update of each of the ten fields with all siblings retained.
  Two interpreted guards compare all fields of an all-empty/zero case and a populated
  case with independent gas values, unequal-length arrays, empty and repeated byte
  entries, complete logs and repeated BAL accounts with nested changes. A third
  guard checks the supplied rope shape and all its log values.

- **Raw block accumulator.** `BlockAccControls.lean` imports the Block
  facade and checks construction, all three complete projections and
  reconstruction for an arbitrary type constructor. The client needs
  no monad instance and checks that instance search cannot infer one.

- **Lazy transaction scan (R-AB).** Out-of-tree interpreted controls cover an
  empty scan, mixed structured and typed wire entries, a reached decode
  failure and both earlier processor failure channels. They follow all three
  accumulator components, and check the same complete tag-2 wire in Lean and
  pinned EELS. The two interpreter modes observe the same ordered loop with a
  supplied processor, including the absence of a later decode after its
  failure. The repository does not commit these controls.

- **System prelude and body prefix (R-AB).** Out-of-tree interpreted controls
  check both complete target and payload values, the last of two history
  hashes, missing history after the beacon action, and checked failures at
  either system call. Both pinned interpreter modes agree on the reached
  system and transaction actions of the composed prefix with stubbed
  processors. Successful callbacks pass their reached accumulator through to
  the transaction scan at index zero. A nominal returned frame halt does not
  end the prefix. The repository does not commit these controls.

- **Certified body composition (R-AB).** Out-of-tree Lean controls compare
  nine cases with both pinned EELS modes, using supplied transaction and
  system runner replies. The two successes compare complete transaction,
  receipt, withdrawal, request and BAL bytes, including repeated typed
  receipts. The other cases check the reached action sequence for decode
  and callback failures, a deposit scan failure, BAL rejection and missing
  history after the beacon call. A Lean-only control checks the reached
  sequence on an internal processor failure. The repository does not commit
  these controls.

- **Header validation (R-VH).** An out-of-tree observer compares the exact
  Lean owner with pinned EELS in both interpreter modes on 68 cases with
  Amsterdam and bpo5 parents. Each variant exercises every individual
  rejection and adjacent rejection pair, as well as both reached U64 overflow
  sites, the base-fee target branches and the blob-price branches.
  Observations include every parent and child wire, 18 complete ordered
  parent hash queries with 11,250 preimage bytes, and 50 zero-query results.
  A separate out-of-tree Lean control reaches the below-target exit with both
  unused blob divisors zero. The repository does not commit the observer or
  this control.

- **Withdrawal batch (R-AB).** Out-of-tree controls compare the private
  batch with pinned EELS in both interpreter modes. The cases cover an empty
  batch, repeated credits to one address, a zero credit to an absent account,
  and a first witness failure before a later credit. They compare complete
  encoded values, balances, BAL observations at the supplied index and reached
  account reads. The repository does not commit these controls. The private
  `withdrawalWei_exact` proves the conversion exact for every amount.

- **Ordered requests and final body suffix (R-RQ, R-AB).** Out-of-tree controls
  compare the four ordered calls and complete request groups with pinned EELS
  in both interpreter modes. Out-of-tree Lean controls exercise empty and
  nonempty return bodies, repeated and descending supplied tags, and both
  checked failure channels at each call. The private deposit-error law
  covers the prior extraction failure. Out-of-tree suffix controls check the
  complete withdrawal encoding, credit at the exact final index, withdrawal
  and request failure priority, and rejection of the materialized BAL above
  the selected limit. An out-of-tree legacy deposit integration uses the
  same suffix with separately staged transaction preparation and a supplied
  runner. The native and interpreted runs agree with the archived result and
  both pinned source modes, including the complete receipt, request and BAL
  bytes. The repository does not commit these controls or the integration.

- **Block RLP size (R-EB).** An out-of-tree comparison checks the size and
  complete encoded block of 12 authenticated Amsterdam payloads against pinned
  EELS in both interpreter modes. These cover 9,829 wire bytes, nine legacy
  and five typed transactions, and two withdrawals. Out-of-tree controls
  exercise typed byte-string prefix boundaries, acceptance at the exact size
  limit and rejection one byte over it. The repository does not commit this
  comparison or these controls.

- **Indexed transaction entry (R-PT steps 1–3).** Eighteen out-of-tree
  controls match both pinned EELS modes before `check_transaction`.
  They compare the full registered wire, the positional key, prior
  value retention, the successor BAL index and the exact admission
  result. Cases exercise both legacy parity encodings with and without a
  chain ID, malformed legacy `v`, the maximum U64 chain ID and its first
  overflow, and matching and mismatched chain IDs for all four typed
  variants. These probes stop before sender recovery. The repository
  does not commit the observer or these controls.

  The certified entry's projection law transfers the complete raw
  result. Out-of-tree focused controls cover matching and mismatched
  typed chain IDs, the successor BAL index, the appended transaction
  value and the unchanged incoming receipts. The receipt values may
  already be populated before the entry. The repository does not
  commit these controls.

- **Block admission and initialization (R-EB).** An out-of-tree observer
  compares five Lean and pinned EELS results in both interpreter modes.
  The cases reach fresh state, nonempty ommers, a parent-hash mismatch,
  an early header error and an oversized block. The controls compare all
  three reached parent-hash preimages in full and the two empty query traces.
  A separate out-of-tree Lean control checks the fresh state with supplied
  synthetic constants and exercises all four retained provider operations
  after admission. The repository does not commit the observer or this
  control.

- **Block environment and body entry (R-EB/R-AB).** An out-of-tree observer
  compares three admitted Lean blocks with pinned EELS in both interpreter
  modes before the first system call. It checks all eleven fields, including
  ordered, duplicate and empty history, and all four zero counters. It checks
  the empty output collections, builder and complete prior header-query
  preimage. Out-of-tree EELS controls also check the source trie defaults and
  empty receipt keys. Out-of-tree Lean controls check the retained state and
  all four provider operations, the final BAL index proof, and a raw 258-entry
  history preserved in order. The repository does not commit the observer or
  these controls.

- **Checked block composition (R-EB).** Out-of-tree controls exercise
  admission failures, both reached body error layers, and one result
  check after body success. The successful body supplies an updated
  state and output. The controls compare the reached diff, root call
  and local query order, including witness and commitment failures.
  The body is supplied by the control. The receipt-certified body entry has
  a definitional complete-action erasure law,
  `executeBlockThroughReceiptEntry_erases` in `STFSpec/Block/ExecuteBlock.lean`.

- **Post-body commitments (R-EB).** Five out-of-tree archived body
  projections check the complete implied header and BAL wire bytes, all 45
  checked fields and the ordered local Keccak inputs and answers with the
  archived state-root result supplied. Out-of-tree direct controls check the
  exact extracted diff received by the root provider, including a deletion
  tombstone, its recorded order and a complete code write. The repository
  does not commit these controls. The private `checkBlockExecutionResult`
  laws prove that a root failure stops before local queries and that reached
  local commitments precede a gas mismatch (§7).

- **Unchecked system action.** Out-of-tree interpreted controls compare the
  complete system environment, nominal transaction output and reached State
  and BAL observations with both pinned EELS modes. The supplied runner
  exercises successful execution, a nominal halt and a reached failure. A
  provider failure during the BAL update stops before state incorporation.
  The out-of-tree Lean controls also check the outer internal failure and the
  unchanged block output. They use a supplied top-level action. The
  repository does not commit these controls.

- **Checked system action.** Out-of-tree interpreted controls compare
  the target account and code reads, reached runner calls, and complete
  returned bytes or selected error with pinned EELS in both interpreter
  modes. They cover empty or missing code, provider failures and a nominal
  frame halt after incorporation. Out-of-tree Lean controls check visibility
  of code deployed earlier in the block, the discarded precheck reads and both
  checked runner failure channels. They supply the top-level runner. The
  repository does not commit these controls.

- **Receipt RLP.** `ReceiptRlpControls.lean` imports only the Block facade.
  Its private clients identify the named instance, prove the §7 whole-model
  and wire-model equations and check that `logItem` is private and that instance
  search for `Codec.RlpEncode Vm.Core.Log` fails. Its 17 interpreted controls
  compare the complete ordered tree and 7,417 wire bytes with frozen independent
  expectations. The EELS encoder at `59c1473d` matched the same 17 complete frozen wires
  in each of normal and `-O` mode. The cases cover both status values, gas zero
  and gas above `2^512`, complete 256-byte blooms, empty logs and payloads,
  significant leading and trailing zeros, and ordered duplicates among logs and
  topics. Payloads exercise singleton tags, 31/32/33, 55/56, 63/64/65 and 255/256
  byte lengths. A nested log crosses the 55/56 joined-byte prefix boundary.
  The tests exercise the receipt body on the admitted source inputs in §7.

- **Receipt envelope.** `ReceiptEnvelopeControls.lean` uses the Block facade.
  The private equations cover each complete result and arbitrary changes to
  fields of the same transaction variant. The complete wire check exercises
  all five variants, with a receipt that repeats both logs and topics. Pinned
  source comparisons in normal and optimized Python cover 15 results from
  three receipts, including wide gas and 55- and 56-byte log data. They compare
  the legacy tag and the separate RLP observation of its record, or all typed
  bytes including the prefix. The source probe checks legacy record identity.
  The decoder guards compare complete fields for all five produced variants and
  for four independently fixed tagged wires. Other guards check empty inputs,
  unsupported tags, trailing bytes and invalid receipt and log models. At
  `59c1473d`, complete interpreted observations match both pinned Python modes on
  15 produced receipts, including wide gas and an independently supplied bloom.
  Another 23 raw inputs check the Lean rejections without treating Python
  exceptions or optimized acceptance of an unknown tag as equivalence.

- **Raw Withdrawal.** `WithdrawalCallerProofs.lean` imports only the public Block
  facade and checks the complete arbitrary four-field contract in §3.
  `WithdrawalGuards.lean` has 30 interpreted complete-value guards: zero/max words,
  distinct word positions, ascending/reversed asymmetric addresses, all twenty
  independent address-byte positions with high-bit markers and each field update.
  Every guard observes all three complete words and all twenty address bytes.
  These controls introduce no native runner or source-runtime comparison claim.

- **Withdrawal RLP.** `WithdrawalRlpCallerProofs.lean` imports the public Block
  facade and raw Codec inverse provider. Private proofs retain the complete
  arbitrary four-field model, minimal unsigned digits, every address byte,
  all-input Encodable, full payload/wire equations, tight size/tag bounds and the
  raw RLP inverse. `WithdrawalRlpControls.lean` compares all 50 frozen complete
  inputs and all 2198 expected wire bytes, plus each raw field, encoded field and
  joined payload. Cases cover 0/1/127/128/255/256/2^63/max in independent word
  slots, significant address zeros, all twenty address positions and asymmetric
  field order. These are interpreted mathematical controls without a source
  execution or typed Withdrawal inverse claim. No new native producer is added.

- **Withdrawal SSZ.** `WithdrawalSszControls.lean` imports the public Block facade
  and the Codec count-recovery provider. Private clients check the exact metadata,
  all three complete theorem types for the actual dictionary, arbitrary complete
  roundtrip/WT, word bounds, and separately derived actual Serializable and
  CountRecoverable. Public constructor/wrapper equations prove the complete wire
  layout. The 44 interpreted positive controls compare complete recovered records,
  forward raw values, roundtrips and all 44 output bytes against independent
  mathematical literals prepared before implementation. They cover zero/max,
  distinct words, independent word changes at 0/1/255/256/2^63/2^64−1, leading and
  trailing zero bytes and every address position. The 34 negative controls cover
  all four wrong outer tags, arities 0/1/3/5, every wrong child tag at each position,
  each overflowing word at 2^64 and 2^64+1, addresses of length 0/19/21 and combined
  malformed fields. They test the local implementation without a public off-WT
  contract or a source malformed-input comparison. No runner or generator gate is
  added. Raw-byte decoding, roots and guest/resource results remain separate.

- **Raw headers.** `HeaderCallerProofs.lean` checks arbitrary constructor types,
  all 44 positional field projections, both complete reconstructions and every
  independent field update, together with all 18 parent-getter cases. The runtime
  input recipe varies every byte of every fixed-width field independently,
  preserves leading zeros, zero/max bounded values, five independent natural
  values above 4,096 bits, extra data through 1,025 bytes and duplicate records.
  Matching common fields in the two parent variants retain distinct variant
  observations. `HeaderCarriersNativeTests.lean` constructs the actual records,
  reads all fields, eliminates the actual parent sum and calls all nine getters.
  `header_carriers_differential.py` checks complete native/interpreted streams;
  `test_header_carriers_output_parser.py` exercises changed values, nominal labels,
  field/getter order and cardinality, framing, duplicate keys and exact JSON
  types, including Boolean/float rejection under ordinary and optimized Python.
  These are raw typed-carrier controls; no fixture or header-admission result follows.

- **Typed header RLP readers (Q141).** Out-of-tree focused Block facade
  clients use the actual dictionaries and both complete raw graph laws. Two
  complete accepted pinned wires retain all fields, including 321 bytes of
  `extraData`. Out-of-tree source controls run 145 interpreted checks over all
  44 field positions, outer shape, arity before the first field, two wrong
  fields, canonical integer zero, leading-zero and width failure order.
  Rejected fields compare exact Lean diagnostics and the corresponding first
  source rejection in both Python assertion modes. These are bounded reader
  controls. The repository does not commit these clients or controls.
  EthStateless §4 owns witness-chain order tests.

- **Header forward RLP.** The private public-facade clients and complete 133
  interpreted controls are recorded in §3. Five independent Nats cover
  0/1/127/128/255/256, boundaries around 2^64 and 2^256, and 4,097-bit values.
  Bounded timestamp/U64 values include zero, singleton-prefix transitions and
  maxima. Distinct fields and fixed-width zero/high-bit/indexed byte patterns
  check nominal types, field order and complete zero preservation. Extra data
  covers lengths 0/1/31/32/33/55/56/255/256/4096, including singleton 00/7f/80/ff.
  Both variants cover exact outer payload lengths 65,535 and 65,536. Matching
  common fields with zero Amsterdam suffix still produce distinct models/wires.
  Values outside header-validation limits still forward. The raw Codec inverse
  returns an `RlpItem` on complete `Encodable`.
  The existing native and interpreted header lane also compares 12 complete
  wires, one direct and one matching parent observation for each of six
  source-admitted typed inputs. They cover both header shapes, both 33-byte
  extra-data cases, the maximum Amsterdam slot and a 96-byte previous-header
  gas-limit integer. `header_forward_rlp_vectors.json` records the typed fields
  and all expected bytes. `header_forward_rlp_source.py` produces that file. It
  builds each input as the pinned EELS `Header` dataclass of its fork, encodes
  it with ethereum-rlp 0.1.6 and requires the same bytes from both Python
  assertion modes. `header_forward_rlp_source.py --eels EELS --check` rebuilds
  the file in memory from a clean pinned clone with its frozen `.venv` and
  compares it byte for byte with the committed file. `--write` replaces the
  file. `scripts/test_header_forward_rlp_source.py` checks the rendering, the
  stream admission, the worker authentication and the worker modes without
  EELS. The target receives only the fields and the checker compares all 7,880
  emitted wire bytes with the frozen source observations. Parser controls reject
  missing, changed, malformed and misrouted wire observations. Typed header
  decoding and host-wide agreement remain open.
  EELS `src/ethereum/forks/amsterdam/blocks.py:72–270` and
  `src/ethereum/forks/bpo5/blocks.py:71–247`.

- **Raw BlockParams.** The private public-facade clients in §3 quantify all three arbitrary Nat fields, reconstruct the complete record and update each field independently. Complete zero/distinct/large controls retain the unrestricted domain. All five R-F1 quantity controls and the actual subtraction expression belong to EthFork §3–§4.

**F8 runner-entry controls (unimplemented).** Vary cfg.system.systemAddress
independently of the F20 topic and check the exact runnerEnv projection and complete
logs at both user and unchecked-system entries. The checked-system path must use
the same delegated environment after its existing code check, preserving first
failures and effect order.

- **Raw SystemAddrs.** The complete private public-facade clients and zero/distinct/large controls in §3 preserve all eight nominal addresses, all twenty bytes of each address, and both independent budgets; each update observes every unrelated field. Concrete R-F2 value controls are supplied by EthFork §3; consumer controls remain separate.
- **Raw TxParams.** The private public-facade clients and complete zero/distinct/large controls in §3 preserve the unrestricted raw domain. Amsterdam literal controls belong to EthFork §3–§4.

Q53's root-input seam remains unimplemented. Require complete bytes for legacy and all
typed transaction/receipt forms, already-RLP withdrawal identity and keys
`80/01/7f/8180/820100` for ordinals `0/1/127/128/256`. Prove validity/nonempty
encoding once and the dense-array/prepared-map equation through public owner contracts.
Distinguish absent `none` from unsafe nondefault empty bytes. Empty roots must use a
synthetic nonliteral context constant without acquisition or a new local query; nonempty
roots preserve C8's original errors and prior state. Authenticated source comparisons
retain exact schema/dispatch, complete `Encodable`, F20 coherence and host premises.
These are future consumer checks; the guidance clarification claims no new conformance.

- **Ordered Amsterdam receipts (EIP-7778).** `ReceiptSequenceControls.lean`
  decodes and re-encodes the two signed transactions in each of two accepted
  exact-limit cases. Legacy and type-2 transactions occur in both orders. The
  control settles independently observed pinned EELS frames. It does not
  execute the frames or derive gas inputs from the expected receipts. The
  storage clear reaches the refund cap. Receipt cumulative gas is 108,840
  and then 123,840, while the pre-refund header gas is 151,050. Both receipts
  succeed with empty logs in each case. The controls compare all settlement
  fields, all 397 signed transaction bytes and four digests, all 1,074 receipt
  bytes, and both ordered receipt and transaction roots at `rlp(0)` and `rlp(1)`.
  They reject marginal or header gas in the second receipt, reversed or
  non-RLP keys, altered receipt bytes and incorrect digests or roots. EELS
  `src/ethereum/forks/amsterdam/vm/gas.py:1163–1228` and
  `src/ethereum/forks/amsterdam/fork.py:1051–1084` at `59c1473d`.

  Both cases use `blocks[0]` in the archive member
  `fixtures/blockchain_tests/for_amsterdam/amsterdam/eip7778_block_gas_accounting_without_refunds/transaction_types/trailing_tx_admission_all_transaction_types.json`.
  They are the `typed_head_tx` and `typed_trailing_tx` variants of
  `test_trailing_tx_admission_all_transaction_types` for type 2,
  `RefundTypes.STORAGE_CLEAR` and `exact_block_gas_limit`. The SHA-256 values
  of `statelessInputBytes` are `7832291cd4b697d30781bd95f014677fd47d63cb818f7d1d29da408bc852f88f`
  and `ca31b77b6f8bd4228da20e7b92e372931ea3e0280c0a6f10115efeaf538d8f6a`, respectively.

- **EEST fixture areas** (`STFSpec/informal/eest-fixture-index.txt`, in both `blockchain_tests` and `blockchain_tests_engine`, under `for_amsterdam` and the transition `for_bpo2toamsterdamattime15k`):
  - Amsterdam: `eip2780_reduce_intrinsic_tx_gas` (61), `eip7778_block_gas_accounting_without_refunds` (9), `eip7843_slotnum` (10), `eip7928_block_level_access_lists` (211/213), `eip7976_increase_calldata_floor_cost` (21), `eip7981_increase_access_list_cost` (19), `eip8037_state_creation_gas_cost_increase` (270, for block gas and settlement), `eip8246_selfdestruct_no_burn` (9), `eip8282_builder_execution_requests` (22), `eip8025_optional_proofs` (96: chain id, versioned hashes; the public-key hint cases are gone at v21.0.6);
  - Prague: `eip6110_deposits`, `eip7002_el_triggerable_withdrawals`, `eip7251_consolidations`, `eip7685_general_purpose_el_requests`, `eip7623_increase_calldata_cost`, `eip7702_set_code_tx` (86), `eip2935_historical_block_hashes_from_state`;
  - Cancun: `eip4788_beacon_root`, `eip4844_blobs` (42), `eip7516_blobgasfee`, `eip6780_selfdestruct`;
  - Osaka: `eip7825_transaction_gas_limit_cap`, `eip7918_blob_reserve_price`, `eip7934_block_rlp_limit`, `eip7594_peerdas`;
  - Shanghai `eip4895_withdrawals`, `eip3860_initcode`; London `eip1559_fee_market_change`, `validation`; Frontier `validation`, `eip2681_limit_account_nonce`; Istanbul `eip1344_chainid`; Berlin `eip2930_access_list`; `ported_static/stTransactionTest`, `stEIP1559`, `stEIP3607`, `stEIP4844_blobtransactions`, `stRefundTest`, `stLogTests`.
- **EELS unit tests** (pinned checkout, `tests/json_loader/`): `test_get_last_256_block_hashes.py` (Frontier), `test_transaction_codec.py` (legacy transaction as bytes), `test_fork_blob_schedule.py`, and the G6-owned `test_execution_requests.py` / `test_withdrawal_codec.py` for the payload codecs that feed R-RQ and R-WD. The spec-level test sources (`tests/amsterdam/eip7928_…/test_block_access_lists_invalid.py`, `…/eip7778_…/test_gas_accounting.py`, `…/eip8282_…`) are the generators of the fixtures above, not Python unit tests of `fork.py`.
- **`core` `#guard` cases to write.**
  - Intrinsic gas: one value for each branch of R-IG (creation with 33-byte init code, self-transfer with value, 2 addresses × 3 slots, 1 and 2 authorizations), plus the floor exceeding the execution cost for a 10 KiB zero calldata.
  - Base fee from an Amsterdam parent below its adjustment factor (EthFork).
    Use the Q114 complete-result controls above for the three usage branches.
  - Bloom (supplied locally): the independently frozen complete single-log known answer
    `zero_address_zero_topic` in `logs_bloom_cases.json`: one all-zero 20-byte
    address, one all-zero 32-byte topic, empty data. The complete 256-byte expected
    result, both full preimages/digests and all six bit positions are retained.
    This replaces the unsupported phrase “the EIP known-answer vector for one log”,
    which identified no EIP, input or output. A bounded primary-source search did
    not identify its intended literal; historical EIP attribution remains unknown.
    EIP-2481's ReceiptsPacket illustration has an all-zero Bloom for a nonempty
    log and explicitly tests RLP message encoding; it is not used as a Bloom KAT.
    No published-EIP vector or broader EIP coverage is claimed. The independent
    complete case and normal fixture/pinned-source authority are retained.
    Synthetic controls cover bits 0/1/7/8/2047, all three selectors, eleven-bit
    masking, equal selectors and irrelevant digest bytes 6–31. Stateful duplicate
    answers and same-context append distinguish restarting, deduplication and
    reordering. Failures at each address/topic query preserve complete original
    errors, exact prefixes and no later query across both transformer orders and
    forwarding layers. Interpreted and native controls are required alongside the
    complete 20-case source catalog, without inferring universal coupling from tests.
  - Archived block bloom (R-EB). `LogsBloomGuards.lean` supplies the four
    recorded logs from two receipts to `logsBloom` in receipt order. The
    guard compares all 256 bytes of the archived `blockHeader.bloom` and all
    ten ordered Keccak preimage and digest pairs. Running
    `run_stateless_guest` on the archived input in both pinned Python modes
    reached the same logs, queries and guest output. Three controls reject
    the complete observation for each single receipt and for the reversed
    receipt order. A fourth rejects the expected trace with its repeated
    queries removed. Three bloom-only controls show that omitting either
    receipt changes the bloom and that the reversed order keeps it. The Lean
    guard starts from the recorded logs.

    The accepted `blocks[0]` entry is the
    `single_builder_deposit_and_exit_request` case in
    `fixtures/blockchain_tests/for_amsterdam/amsterdam/eip8282_builder_execution_requests/eip_mainnet/eip_8282.json`.
    Its `statelessInputBytes` SHA-256 is
    `8fbd223828a0bb0364f55f13671427925aa919641bb7d47d727918158d0a79ab`.
    EELS `src/ethereum/forks/amsterdam/fork.py:328,347–348,1072–1086`,
    `src/ethereum/forks/amsterdam/bloom.py:29–87` and
    `src/ethereum/forks/amsterdam/stateless_guest.py:53–64` at `59c1473d`.
  - `HashConsts.query` at `Id`: `emptyOmmerHash = 1dcc4de8…9347`.
  - `computeRequestsHash`: complete ordered request/digest native rows, empty-list versus one-empty, duplicates, order reversals, arbitrary prefixes, split boundaries, inner lengths at the 55/56 and 64 SHA-256 padding boundaries and count 256; private facade-law clients and strict normal/optimized parser controls as in §3. Source coupling compares both original-source modes, separately from authenticated packet/host provenance.
  - `extractDepositData`: supplied complete 142-case catalog and interpreted controls in §3, including the pinned default 576-byte test/fixture literal payload and all eleven corruptions; actual whole-fixture execution remains open.
  - **Produced receipt values (Q144).** Out-of-tree Block facade clients
    derive the empty certificate, extend it through the receipt producer
    under assembled Q47 and recover the exact wire and receipt bound at an
    ordinal. Four out-of-tree scanner controls compare legacy and typed
    receipts in both orders, incompatible addresses and topics, the first
    reached deposit length failure and empty input. Both pinned Python
    modes agree on the complete case bytes. The repository does not commit
    these clients or controls. The actual R-PT certificate producer remains open.
  - **Configured deposit parser (Q144, R-RQ).** An out-of-tree control
    checks all 962 bytes of the actual produced legacy receipt and all 192
    extracted bytes against the authenticated input observed in both source
    modes. Two controls change the configuration's address and first-topic
    hash independently. The changed selection and the empty receipt array
    return empty data. A reached malformed matching log gives
    `.deposit .length` before a later valid log. The repository does not
    commit these controls.
  - **Archived deposit request commitment (R-RQ).**
    `DepositCommitmentControls.lean` starts with two logs from the captured
    legacy receipt of block 0 in `extra_logs.json` (`_info.hash` begins
    `36eabe2c3b2d`). The first log has the deposit address and no topics.
    The selected log carries the complete 576-byte event. The control checks
    all 192 extracted bytes through the complete 193-byte type-zero group
    and compares its commitment with the archived header. The control's own
    log filter mirrors the source loop, so the control checks the request
    commitment independently of `parseDepositRequests`. The filter skips a
    matching topic in the second position and a wrong emitter. An earlier
    selected malformed event reaches `extractDepositData` and fails on its
    length.
  - BAL `build`: out-of-order inserts; reads that overlap writes; nonce-maximum versus balance-last-wins in one index; a write reverted to its pre-value (removed); two incorporations in index `n + 1`.
  - Signing hashes against EEST transaction vectors. Recover senders for legacy pre-EIP-155 and protected signatures with both parities, and for all four typed transaction variants. Compare the signing digest, parity and complete sender address.
- **Adversarial transactions:**
  - `s = N/2 + 1`, `r = 0`, `r = N`. Combine invalid `r`, invalid `s` and bad typed parity to check the R-SIG order before any signing or sender-address hash.
  - On the block path, pair an invalid signature scalar with each of malformed legacy `v` (for example 29 or 34), a protected legacy chain ID different from the block's, and the first `v` that overflows the checked chain ID (`2⁶⁵ + 35`). Check the BAL index and trie writes, the winning chain-ID failure and the absence of sender recovery. The preceding value gives the largest U64 chain ID and parity one.
  - In direct EELS recovery calls, exercise malformed legacy `v` with invalid `r`, invalid `s` and both scalars valid. Record the first failure in both normal and optimized execution (§10).
  - typed `yParity = 2`; type bytes `0x00`, `0x05`, `0xBF` (`txDecode .unsupported`), `0xFF` (`txDecode .reservedFF`), and the empty byte string;
  - a legacy transaction wrapped as a typed byte string starting with `0xC0` (decoded as legacy);
  - blob transactions with 0 and 7 blobs and a hash starting with 0x02; type 4 with no authorizations;
  - `nonce = 2⁶⁴ − 1`; `gas = 2³²`; `maxPriority > maxFee`;
  - a legacy transaction with `gasPrice < baseFee` (**`BlockError`, not `TxError`**);
  - a sender with non-delegation code.
- **Adversarial headers:**
  - each R-VH check failing alone, and pairs failing together (order);
  - a bpo5 parent (the transition fixtures);
  - a parent with `excessBlobGas + blobGasUsed ≥ 2⁶⁴` (`arith`);
  - `extraData` of 33 bytes; `gasLimit = 4999`; `timestamp = parent`;
  - a BAL-hash-only mismatch; `gasUsed` equal to the execution total when the state total is larger;
  - 0 transactions with withdrawals only; a block exactly at `maxRlpBlockSize`.
- **Property and differential checks.** Codec round-trips; `rlp (rlp⁻¹ b) = b` for canonical transaction bytes; BAL output sorted and deduplicated for random builder traces; replaying the EELS order of `add/remove` on random traces against the Python builder (bug-finding only, CONTRIBUTING §1).
- **F20 composition cases to implement.** Use a synthetic oracle whose four constant
  answers each differ from the literals:
  - Run the standalone wrapper with both full-state and witness provider factories; its query trace follows §2.7 and each factory receives the acquired record.
  - Fail the size, header and ommer checks individually and together. Check their R-EB precedence and confirm that acquisition and the factory call precede each validation failure.
  - Run the kernel directly. Check that it stores the supplied record at step 4 and makes no acquisition.
  - Change the stored fields; body and state consumers observe the corresponding empty-root, empty-code and transfer-topic values.
  - Use a provider factory or kernel that substitutes literals for the acquired record;
    its empty-root or empty-code observations differ from the synthetic oracle-derived
    record. The required coherence premise cannot be established; no runtime coherence
    check or new rejection is introduced.
  - Run the wrapper twice; each run acquires independently. Ordinary later queries of a constant preimage remain ordinary queries, not record acquisitions.
  - Raise a provider fault or internal/fuel error; it stays in the inner or outer checked channel, respectively.

- **Calldata token count:** empty, zero/nonzero and mixed inputs, every UInt8 singleton, all-byte and all-nonzero sequences, 10 KiB zero/nonzero buffers, alternating and asymmetric endpoint cases. Compare every actual input byte and the complete result with the independent 266-case catalog and, separately, the original pinned function in isolated normal/optimized locked Python. Strict-reader negative controls remain effective under `-O`.

## 5. Interface

EthVmCore supplies the nominal `OverflowSite` and `VmFault` values
with complete `StateError` payloads. The block carriers and adapters
below accept those supplied values. Actual system-call propagation and
O4/O13 projection remain open.

Reference field order, widths and inherited records are catalogued in [REFERENCE-RECORDS](../REFERENCE-RECORDS.md), generated from the exact pin. Wire-schema owners must use those layouts and prove their codec instances. Runtime records may use the explicit abstraction below; omitted fields or `…` remain implementation blockers, not implicit freedom to choose semantics.

The raw `BlockOutput` record below is supplied. All ten fields may be constructed
and updated independently, with no length, gas, ordering or encoding premise.

All items are public unless marked (internal). Namespace `STFSpec.Block`.

```lean
-- configuration (types here; the Amsterdam value is EthFork's)
structure BlockParams where
  baseFeeMaxChangeDenominator elasticityMultiplier maxRlpBlockSize : Nat
structure TxParams where
  blobCountLimit accessListAddressFloorTokens accessListStorageKeyFloorTokens : Nat
structure SystemAddrs where
  systemAddress beaconRoots historyStorage withdrawalRequests consolidationRequests
    builderDeposits builderExits depositContract : Address
  txGas maxSstoresPerCall : Nat
-- Supplied request configuration (F8).
structure RequestTags where
  deposit : UInt8
  withdrawal : UInt8
  consolidation : UInt8
  builderDeposit : UInt8
  builderExit : UInt8
structure BlockConfig (m : Type → Type) [Monad m] where
  gas : Vm.Core.GasCosts
  stateGas : Vm.Core.StateGasCosts
  block : BlockParams
  tx : TxParams
  system : SystemAddrs
  depositEventSignatureHash : Base.Hash32
  precompiles : Vm.Core.PrecompileTable m
  limits : Vm.Core.VmLimits
  requestTags : RequestTags

def BlockConfig.runnerEnv {m : Type → Type} [Monad m] (cfg : BlockConfig m) : RunnerEnv m :=
  { precompiles := cfg.precompiles
    vm := ⟨cfg.gas, cfg.stateGas, cfg.limits⟩
    systemAddress := cfg.system.systemAddress }

-- Q83: transport the same Monad-only table through runnerEnv, without an observer parameter.
-- Generic table construction remains open. EthVmRunner §7 supplies the local Q138 precompile
-- adapter (R-LOOP-3). Its composition into the checked caller remains open.

-- types (§2.1)
structure Withdrawal where
  index : Base.U64
  validatorIndex : Base.U64
  address : Base.Address
  amount : Base.U64                 -- Gwei

-- Supplied forward RLP reference model, without admission or amount scaling.
instance Withdrawal.instRlpEncode : Codec.RlpEncode Withdrawal
-- toRlp w := .list [Codec.Rlp.ofNat w.index.toNat, Codec.Rlp.ofNat w.validatorIndex.toNat,
--   .bytes w.address.toBytes.toByteArray, Codec.Rlp.ofNat w.amount.toNat]

-- Supplied named dictionary (Q97). Callers select it explicitly or locally.
@[instance_reducible] def Withdrawal.encodedTrieValue : Commit.TrieValue (Option Base.Bytes)
theorem Withdrawal.encodedTrieValue_encode (value : Option Base.Bytes) :
    Withdrawal.encodedTrieValue.encode value =
      (match value with
       | none => ByteArray.empty
       | some bytes => bytes.toByteArray)
theorem Withdrawal.encodedTrieValue_valid (value : Option Base.Bytes) :
    Withdrawal.encodedTrieValue.Valid value ↔
      (match value with
       | none => False
       | some bytes => bytes ≠ Base.Bytes.empty)

-- Supplied actual SSZ dictionary (Q81), in namespace Withdrawal.
instance Withdrawal.instSszSchema : Codec.SszSchema Withdrawal
-- type := .container [.uint 8, .uint 8, .byteVector 20, .uint 8]
-- fieldNames := ["index", "validator_index", "address", "amount"]
-- valid := fun _ ↦ True
-- toValue := fun a ↦ .container [.uint a.index.toNat, .uint a.validatorIndex.toNat,
--   .bytes a.address.toBytes.toByteArray, .uint a.amount.toNat]
-- ofValue? := private exact four-child checked reconstruction described in §3.

structure Header where
  parentHash : Hash32
  ommersHash : Hash32
  coinbase : Address
  stateRoot : Root
  transactionsRoot : Root
  receiptRoot : Root
  bloom : Bloom
  difficulty : Nat
  number : Nat
  gasLimit : Nat
  gasUsed : Nat
  timestamp : U256
  extraData : Bytes
  prevRandao : Bytes32
  nonce : Bytes8
  baseFeePerGas : Nat
  withdrawalsRoot : Root
  blobGasUsed : U64
  excessBlobGas : U64
  parentBeaconBlockRoot : Root
  requestsHash : Hash32
  blockAccessListHash : Hash32
  slotNumber : U64
structure PrevHeader where
  parentHash : Hash32
  ommersHash : Hash32
  coinbase : Address
  stateRoot : Root
  transactionsRoot : Root
  receiptRoot : Root
  bloom : Bloom
  difficulty : Nat
  number : Nat
  gasLimit : Nat
  gasUsed : Nat
  timestamp : U256
  extraData : Bytes
  prevRandao : Bytes32
  nonce : Bytes8
  baseFeePerGas : Nat
  withdrawalsRoot : Root
  blobGasUsed : U64
  excessBlobGas : U64
  parentBeaconBlockRoot : Root
  requestsHash : Hash32
inductive ParentHeader | amsterdam (h : Header) | bpo5 (h : PrevHeader)
def ParentHeader.gasLimit : ParentHeader → Nat
def ParentHeader.gasUsed : ParentHeader → Nat
def ParentHeader.baseFeePerGas : ParentHeader → Nat
def ParentHeader.timestamp : ParentHeader → U256
def ParentHeader.number : ParentHeader → Nat
def ParentHeader.stateRoot : ParentHeader → Root
def ParentHeader.excessBlobGas : ParentHeader → U64
def ParentHeader.blobGasUsed : ParentHeader → U64
def ParentHeader.parentHash : ParentHeader → Hash32
-- supplied intentionally public semantic models, exactly the R-HDR field order:
instance Header.instRlpEncode : Codec.RlpEncode Header
instance PrevHeader.instRlpEncode : Codec.RlpEncode PrevHeader
instance ParentHeader.instRlpEncode : Codec.RlpEncode ParentHeader
-- Supplied Q141 exports. A caller selects either dictionary locally.
@[instance_reducible] def Header.rlpDecode : RlpDecode Header
@[instance_reducible] def PrevHeader.rlpDecode : RlpDecode PrevHeader

theorem Header.rlpDecode_ofRlp_eq_ok_iff (item : RlpItem) (value : Header) :
    Header.rlpDecode.ofRlp item = .ok value ↔ item = RlpEncode.toRlp value

theorem PrevHeader.rlpDecode_ofRlp_eq_ok_iff (item : RlpItem) (value : PrevHeader) :
    PrevHeader.rlpDecode.ofRlp item = .ok value ↔ item = RlpEncode.toRlp value
-- supplied raw transaction access entry in source field order
structure Access where
  account : Address
  slots : Array Bytes32

-- supplied raw transaction records and sums (Q104)
structure LegacyTransaction where
  nonce : U256
  gasPrice : Nat
  gas : Nat
  to : Option Address
  value : U256
  data : Base.Bytes
  v : U256
  r : U256
  s : U256

structure AccessListTransaction where
  chainId : U64
  nonce : U256
  gasPrice : Nat
  gas : Nat
  to : Option Address
  value : U256
  data : Base.Bytes
  accessList : Array Access
  yParity : U256
  r : U256
  s : U256

structure FeeMarketTransaction where
  chainId : U64
  nonce : U256
  maxPriorityFeePerGas : Nat
  maxFeePerGas : Nat
  gas : Nat
  to : Option Address
  value : U256
  data : Base.Bytes
  accessList : Array Access
  yParity : U256
  r : U256
  s : U256

structure BlobTransaction where
  chainId : U64
  nonce : U256
  maxPriorityFeePerGas : Nat
  maxFeePerGas : Nat
  gas : Nat
  to : Address
  value : U256
  data : Base.Bytes
  accessList : Array Access
  maxFeePerBlobGas : U256
  blobVersionedHashes : Array VersionedHash
  yParity : U256
  r : U256
  s : U256

structure SetCodeTransaction where
  chainId : U64
  nonce : U64
  maxPriorityFeePerGas : Nat
  maxFeePerGas : Nat
  gas : Nat
  to : Address
  value : U256
  data : Base.Bytes
  accessList : Array Access
  authorizations : Array Authorization
  yParity : U256
  r : U256
  s : U256

inductive Transaction where
  | legacy (tx : LegacyTransaction)
  | accessList (tx : AccessListTransaction)
  | feeMarket (tx : FeeMarketTransaction)
  | blob (tx : BlobTransaction)
  | setCode (tx : SetCodeTransaction)

inductive BlockTx where
  | legacy (tx : LegacyTransaction)
  | typed (bytes : ByteArray)

structure Block where
  header : Header
  transactions : Array BlockTx
  ommers : Array Header
  withdrawals : Array Withdrawal

structure Receipt where
  succeeded : Bool
  cumulativeGasUsed : Nat
  bloom : Base.Bloom
  logs : Array Vm.Core.Log

-- Supplied forward model (Q99). Section 7 gives the complete method.
instance Receipt.instRlpEncode : Codec.RlpEncode Receipt

inductive EncodedReceipt where
  | legacy (r : Receipt)
  | typed (b : ByteArray)

-- Supplied raw carrier (§3).
structure IntrinsicGasCost where
  execution : Nat
  calldataFloor : Nat

structure ChainContext where
  chainId : U64
  blockHashes : Array Hash32
  parentHeader : ParentHeader

-- errors (§2.12); one constructor per EELS class / raise site
inductive GasDim | execution | state
-- Supplied nominal HeaderError (R-VH).
inductive HeaderError | numberZero | excessBlobGas | gasUsedExceedsGasLimit | gasLimit
  | baseFee | timestamp | number | extraData | difficulty | nonce | ommersHash | parentHash
inductive DepositError | length | pubkeyOffset | wcOffset | amountOffset | signatureOffset
  | indexOffset | pubkeySize | wcSize | amountSize | signatureSize | indexSize
inductive ArithFault | chainIdOverflow | excessBlobGasOverflow   -- O13 members (§2.12)
  | balanceOverflow    -- reserved: the create_ether/move_ether sites surface as .state .balanceOverflow (EthState R29)
  | negativeRefund     -- consumed from G4's U256(refund_counter); :279 unreachable, :312 unresolved (Gaps)
inductive EffectiveGasPriceError where
  | gasPriceBelowBaseFee
  | insufficientMaxFeePerGas (maxFee baseFee : Nat)
inductive TxError
  | wrongChainId (expected actual : U64)
  | transactionTypeContractCreation | blobGasLimitExceeded | insufficientMaxFeePerBlobGas
  | insufficientMaxFeePerGas (maxFee baseFee : Nat) | invalidBlobVersionedHash | noBlobData
  | blobCountExceeded | priorityFeeGreaterThanMaxFee | emptyAuthorizationList
  | initCodeTooLarge | transactionGasLimitExceeded | invalidSender | invalidSignature
  | insufficientBalance | nonceMismatch (tooLow : Bool) | gasUsedExceedsLimit (d : GasDim)
  | insufficientTransactionGas (reason : Fin 4) | nonceOverflow
inductive TxDecodeError | empty | unsupported (byte : UInt8) | reservedFF | rlp (e : RlpError)
inductive BlockError
  | invalidTransaction (index : Nat) (e : TxError)
  | txDecode (index : Nat) (e : TxDecodeError) -- RLP DecodingError / 0xFF assert / empty bytes
  | header (e : HeaderError) | rlpSizeExceeded | ommersNotEmpty
  | gasPriceBelowBaseFee (index : Nat)    -- InvalidBlock raised inside tx admission
  | missingParentHash | systemContractNoCode (a : Address) | systemContractFailed (a : Address)
  | deposit (e : DepositError) | balGasLimitExceeded (items limit : Nat)
  | balNonceOverflow (address : Address) (nonce : Nat) -- raw incorporation diagnostic (Q119)
  | gasUsedMismatch | transactionsRootMismatch | stateRootMismatch | receiptRootMismatch
  | bloomMismatch | withdrawalsRootMismatch | blobGasUsedMismatch | requestsHashMismatch
  | blockAccessListHashMismatch
  | witness (e : WitnessError)            -- D8, O4
  | state (e : StateError) | vmFault (e : VmFault) -- explicit adapters; retain non-EVM faults
  | arith (f : ArithFault)                -- reachable OverflowError sites (O13)

def BlockError.ofStateError : StateError → BlockError
def BlockError.ofVmFault : VmFault → BlockError
-- Supplied pure Q119 handoff (§7).
def BlockError.ofBalUpdateError : BalUpdateError → BlockError
abbrev BlockM (m : Type → Type) := CheckedT BlockError m -- class-free F14 alias

-- Everything that hashes or reads the pre-state is generic in the oracle monad (D5):
variable {m : Type → Type} [Monad m] [KeccakQuery m]

-- codecs and hashes
-- Supplied R-TX-ENC envelope encoding (§7).
def encodeTransaction : Transaction → BlockTx
-- Supplied R-TX-DEC envelope decoding (§7).
def decodeTransaction : BlockTx → Except TxDecodeError Transaction
-- Supplied R-HASH operations (§7), using the Monad and KeccakQuery arguments above.
def getTransactionHash : BlockTx → m Hash32
def signingHashPre155 : LegacyTransaction → m Hash32
def signingHash155 : LegacyTransaction → U64 → m Hash32
def signingHash2930 : AccessListTransaction → m Hash32
def signingHash1559 : FeeMarketTransaction → m Hash32
def signingHash4844 : BlobTransaction → m Hash32
def signingHash7702 : SetCodeTransaction → m Hash32
-- Supplied R-RCPT envelope codecs (§7).
def encodeReceipt : Transaction → Receipt → EncodedReceipt
def decodeReceipt : EncodedReceipt → Option Receipt

-- Supplied Q125 named optional dictionaries.
@[instance_reducible] def BlockTx.trieValue : Commit.TrieValue (Option BlockTx)
@[instance_reducible] def EncodedReceipt.trieValue : Commit.TrieValue (Option EncodedReceipt)

theorem BlockTx.trieValue_encode (value : Option BlockTx) :
    BlockTx.trieValue.encode value =
      (match value with
       | none => ByteArray.empty
       | some (.legacy tx) => Rlp.encode (.list [
           RlpEncode.toRlp tx.nonce, RlpEncode.toRlp tx.gasPrice, RlpEncode.toRlp tx.gas,
           (match tx.to with | none => .bytes ByteArray.empty | some address => RlpEncode.toRlp address),
           RlpEncode.toRlp tx.value, .bytes tx.data.toByteArray,
           RlpEncode.toRlp tx.v, RlpEncode.toRlp tx.r, RlpEncode.toRlp tx.s])
       | some (.typed bytes) => bytes)

theorem BlockTx.trieValue_valid (value : Option BlockTx) :
    BlockTx.trieValue.Valid value ↔
      (match value with
       | none => False
       | some (.legacy _) => True
       | some (.typed bytes) => bytes ≠ ByteArray.empty)

theorem EncodedReceipt.trieValue_encode (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.encode value =
      (match value with
       | none => ByteArray.empty
       | some (.legacy receipt) => Rlp.encodeOf receipt
       | some (.typed bytes) => bytes)

theorem EncodedReceipt.trieValue_valid (value : Option EncodedReceipt) :
    EncodedReceipt.trieValue.Valid value ↔
      (match value with
       | none => False
       | some (.legacy _) => True
       | some (.typed bytes) => bytes ≠ ByteArray.empty)
-- Supplied raw format classification (§7).
def hasAccessList : Transaction → Bool
-- senders
def chainId : Transaction → Except BlockError (Option U64)
def recoverSender : Transaction → m (Except BlockError Address)
-- gas and validity
def countTokensInData : ByteArray → Nat
-- Supplied Q111 operation (§7).
def calculateIntrinsicCost {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) : Transaction → Address → IntrinsicGasCost
def validateTransaction {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) : Transaction → Address → Except TxError IntrinsicGasCost
def calculateEffectiveGasPrice (tx : Transaction) (baseFee : Nat) :
    Except EffectiveGasPriceError Nat
def calculateMaxGasFee (tx : Transaction) (gasLimit : Nat) : Nat
def checkNonce (transaction : Transaction) (senderNonce : Nat) : Except TxError Unit
def checkGasLimit (costs : GasCosts) (gasLimit parentGasLimit : Nat)
    (positive : 0 < costs.limitAdjustmentFactor) : Bool
-- Supplied Q114 base-fee helper (§7).
def calculateBaseFeePerGas
    (costs : GasCosts) (params : BlockParams) (gasLimit parentLimit parentUsage parentFee : Nat)
    (elasticityPositive : 0 < params.elasticityMultiplier)
    (factorPositive : 0 < costs.limitAdjustmentFactor)
    (aboveTargetPositive :
      checkGasLimit costs gasLimit parentLimit factorPositive = true →
        parentLimit / params.elasticityMultiplier < parentUsage →
        0 < parentLimit / params.elasticityMultiplier)
    (unequalDenominatorPositive :
      checkGasLimit costs gasLimit parentLimit factorPositive = true →
        parentUsage ≠ parentLimit / params.elasticityMultiplier →
        0 < params.baseFeeMaxChangeDenominator) : Except BlockError Nat
def validateHeader (cfg) (consts : HashConsts) : ParentHeader → Header → BlockM m Unit   -- parent hash queried
-- bloom, requests
def logsBloom {m : Type → Type} [Monad m] [KeccakQuery m] : Array Vm.Core.Log → m Bloom
def extractDepositData : ByteArray → Except DepositError ByteArray
-- Supplied Q144 local certificate (§7).
def ProducedReceiptValues : Array ByteArray → Prop
private def parseDepositArray (depositContract : Address) (eventTopic : Hash32)
    (wires : Array ByteArray) (produced : ProducedReceiptValues wires) :
    Except DepositError ByteArray
-- Supplied configured wrapper.
def parseDepositRequests {m : Type → Type} [Monad m] (cfg : BlockConfig m) (out : BlockOutput)
    (produced : ProducedReceiptValues out.receiptValues) : Except BlockError ByteArray
def computeRequestsHash : List ByteArray → Hash32
-- BAL (§6)
structure StorageChange where
  blockAccessIndex : Base.U32
  newValue : Base.U256
structure BalanceChange where
  blockAccessIndex : Base.U32
  postBalance : Base.U256
structure NonceChange where
  blockAccessIndex : Base.U32
  newNonce : Base.U64
structure CodeChange where
  blockAccessIndex : Base.U32
  newCode : ByteArray
structure SlotChanges where
  slot : Base.U256
  changes : List StorageChange
structure AccountChanges where
  address : Base.Address
  storageChanges : List SlotChanges
  storageReads : List Base.U256
  balanceChanges : List BalanceChange
  nonceChanges : List NonceChange
  codeChanges : List CodeChange
abbrev BlockAccessList := Array AccountChanges
instance StorageChange.instRlpEncode : RlpEncode StorageChange
instance BalanceChange.instRlpEncode : RlpEncode BalanceChange
instance NonceChange.instRlpEncode : RlpEncode NonceChange
instance CodeChange.instRlpEncode : RlpEncode CodeChange
instance SlotChanges.instRlpEncode : RlpEncode SlotChanges
instance AccountChanges.instRlpEncode : RlpEncode AccountChanges
-- Outer forward encoding uses the ordered List instance: Rlp.encodeOf bal.toList.
structure BalBuilder
structure BlockOutput where
  blockGasUsed blockStateGasUsed cumulativeGasUsed : Nat
  transactionValues receiptValues withdrawalValues : Array ByteArray
  blockLogs : LogRope
  blobGasUsed : U64
  requests : Array ByteArray
  blockAccessList : BlockAccessList
-- Dense array position i denotes the reference trie key RLP(i); receiptKeys = range size.
def BalBuilder.empty : BalBuilder
def BalBuilder.setIndex (builder : BalBuilder) (index : U32) : BalBuilder
-- Supplied Q112 raw mutations (§7).
def BalBuilder.addStorageWrite :
    BalBuilder → Address → U256 → U32 → U256 → BalBuilder
def BalBuilder.addStorageRead : BalBuilder → Address → U256 → BalBuilder
def BalBuilder.addBalanceChange : BalBuilder → Address → U32 → U256 → BalBuilder
def BalBuilder.addNonceChange : BalBuilder → Address → U32 → U64 → BalBuilder
def BalBuilder.addCodeChange : BalBuilder → Address → U32 → ByteArray → BalBuilder
def BalBuilder.removeStorageWrite :
    BalBuilder → Address → U256 → U32 → BalBuilder
def BalBuilder.removeBalanceChange : BalBuilder → Address → U32 → BalBuilder
def BalBuilder.removeNonceChange : BalBuilder → Address → U32 → BalBuilder
def BalBuilder.removeCodeChange : BalBuilder → Address → U32 → BalBuilder
def BalBuilder.addTouchedAccount : BalBuilder → Address → BalBuilder
-- Supplied R-BAL materialization (§7).
def BalBuilder.build : BalBuilder → BlockAccessList
-- Supplied standalone BAL updater (Q118).
inductive BalUpdateError where
  | state (error : StateError)
  | nonceOverflow (address : Address) (nonce : Nat)

def updateBuilderFromTx {m : Type → Type} [Monad m]
    (builder : BalBuilder) (tx : TxState m) :
    m (Except BalUpdateError (BalBuilder × TxState m))
def buildBlockAccessList {m : Type → Type} : BalBuilder → BlockState m → BlockAccessList
-- Supplied typed hash returns one query action on the complete outer encoding.
def hashBlockAccessList : BlockAccessList → m Hash32
-- Supplied Q101 validator (§7).
def validateBlockAccessListGasLimit (bal : BlockAccessList) (blockGasLimit : Nat)
    (itemPrice : Nat) (positive : 0 < itemPrice) : Except BlockError Unit
-- Supplied raw product for the body pipeline.
abbrev BlockAcc (m : Type → Type) := BlockOutput × BlockState m × BalBuilder
-- pipeline (the seam)
def checkTransaction (cfg) : BlockEnvironment → BlockAcc m → Transaction → Nat
    → m (Except BlockError (TransactionEnvironment × TxState m))
def processTransaction (cfg) : BlockEnvironment → BlockAcc m → Transaction → Nat
    → BlockM m (BlockAcc m)
def processUncheckedSystemTransaction (cfg) : BlockEnvironment → BlockAcc m → Address
    → ByteArray → BlockM m (TransactionOutput × BlockAcc m)
def processCheckedSystemTransaction (cfg) : BlockEnvironment → BlockAcc m → Address
    → ByteArray → BlockM m (TransactionOutput × BlockAcc m)
def updateSenderState (cfg) : BlockEnvironment → TransactionEnvironment → Transaction
    → StateM m Unit
def disburseGasFees : BlockEnvironment → TransactionEnvironment → TransactionGasSettlement
    → Address → StateM m Unit
def makeReceipt {m : Type → Type} [Monad m] [KeccakQuery m]
    (tx : Transaction) (error : Option Vm.Core.FrameError) (gas : Nat)
    (logs : Array Vm.Core.Log) : m EncodedReceipt
def processWithdrawals (cfg) : BlockEnvironment → BlockAcc m → Array Withdrawal → BlockM m (BlockAcc m)
def processGeneralPurposeRequests (cfg) : BlockEnvironment → BlockAcc m → BlockM m (BlockAcc m)
def applyBody (cfg) : BlockEnvironment → Array BlockTx → Array Withdrawal
    → BlockState m → BlockM m (BlockAcc m)
def executeBlockM (cfg : BlockConfig m) (consts : HashConsts) (block : Block) (preState : PreState m)
    (ctx : ChainContext) : BlockM m BlockDiff
def executeBlock (cfg : BlockConfig m) (consts : HashConsts) (block : Block) (preState : PreState m)
    (ctx : ChainContext) : m (CheckedResult BlockError BlockDiff)
    := (executeBlockM cfg consts block preState ctx).run.run
-- standalone caller: acquisition precedes provider construction and all validation (F20)
def executeBlockStandalone (cfg : BlockConfig m) (mkPre : HashConsts → m (PreState m))
    (block : Block) (ctx : ChainContext) :
    m (CheckedResult BlockError BlockDiff) := do
  let consts ← HashConsts.query
  let preState ← mkPre consts
  executeBlock cfg consts block preState ctx
-- full-state driver (instantiated by EthConformance, at m := Id)
structure BlockChain (σ : Type) where
  blocks : Array Block
  state : σ
  chainId : U64
def getLast256BlockHashes {m : Type → Type} [Monad m] [KeccakQuery m] {σ : Type}
    (chain : BlockChain σ) : m (Array Hash32)
def stateTransition (cfg) (toPre : σ → HashConsts → PreState m) (apply : σ → BlockDiff → σ)
    : BlockChain σ → Block → m (CheckedResult BlockError (BlockChain σ))
```

Constants-consuming entry and header helpers use `consts : HashConsts` and local EELS notation (CONTRIBUTING §7.2, F20). `validateHeader` takes the record explicitly because it runs before `BlockState.new`. Body, transaction, BAL and state consumers project `BlockState.consts` through their existing accumulator, state or world arguments. Construction and validation order follow R-EB (§2.7); the provider factory's type alone does not prove coherence.

**Typed root inputs (Q53).** EthBlock supplies the withdrawal byte dictionary
above. Q125 supplies the two named optional envelope dictionaries and
their four complete laws in this section. The named values can be
used directly or bound as local dictionaries. Production source
agreement retains the exact schema, dispatch, Q47 and host premises. Lawful optional value equality must agree with
Python for default comparisons; lawful RLP-index byte keys satisfy EthCommit's
injective byte-lex `KeyBytes` contract. If those concrete keys use the existing
Base `Bytes`, the conditional EthCommit adapter uses Q54's supplied
EthBase order/export laws (EthBase §5/§7; EthCommit §7.0.3). Compare the actual
RLP ordinal bytes, not their numeric indices: zero is `[128]`, one is `[1]`, so
zero's key follows one's. This provider choice supplies none of EthBlock's value
encoding, source equality/schema, safety, F20 or host premises. No context-free
Account instance is introduced.

`BlockOutput` retains dense `Array ByteArray` values. The planned public composition
equation identifies `i ↦ values[i]` under key `bytesToNibbleList (rlp i)` with
`prepareTrieModel` of the corresponding default-None, unsecured, safe typed trie.
Every dense encoded entry must be nonempty; a typed bridge proves the corresponding
`PrepareSafe`. Existing `mathRoot` consumes this already encoded map, or the existing
typed `root emptyRoot t unsecured safe` composes it with preparation. Both use the
same empty root projected from the caller's existing context, using F20 notation.
Serialize envelopes/withdrawals once; no additional root API or validity runtime guard
is implied. Equality to a separately sequenced preparation reference needs
`LawfulMonad`, as specified by EthCommit §7.0.3.

Execution threads `BlockState`, transaction observations and `BalBuilder` explicitly. Pure admission and codec checks use their stated result types. Functions that hash return in `m`. Functions enclosing a runner call run in `BlockM m`, retaining the outer `InternalError` through system calls, body execution and stateful drivers. `runVmChecked` returns `m (CheckedResult …)` (F14); its `VmFault` is mapped through `BlockError.ofVmFault` into the inner channel, and an internal error passes through unchanged (see COMPOSITION.md). No global `IO` or mutable reference is used. Decoding (`decodeTransaction`, `decodeReceipt`, `extractDepositData`) stays pure.

**Supplied calldata-token law.** `countTokensInData_eq data` states the whole result
`zeros + 4 * (data.size - zeros)`, where `zeros` is the length of
`data.data.toList.filter (fun byte => byte == 0)`. It has no domain premise.
The implementation uses the public Base packed fold; references, zero counting
and derived clients are private. No transaction/configuration/error carrier is
introduced by this helper.

**Supplied deposit laws.** `extractDepositData_eq data` states the entire ordered
result on every finite byte array: length 576 first; five complete 32-byte BE
offsets 160/256/320/384/512; then sizes 48/32/8/96/8; then the concatenated
windows `[192:240]`, `[288:320]`, `[352:360]`, `[416:512]`, `[544:552]`.
`size_extractDepositData data result h` concludes `result.size = 192` when
`h : extractDepositData data = .ok result`. No carrier instances or convenience
API are supplied; private clients use the public laws.

**Supplied execution-request commitment law.** `computeRequestsHash_eq requests`
states the entire result as `Hash32.ofBytes32` of the outer SHA of the ordered
flattened complete inner digest byte lists. The equation has no domain premise.
`Hash32.toBytes_ofBytes32` preserves the exact digest bytes. Q46's all-finite
total extension does not establish FIPS/pinned-host agreement above either inner
or outer bound in R-RQ. No new error/result/guard is introduced; production,
filtering, BlockOutput/header/BlockError and guest integration remain separate.

## 6. Data structures

| Type | Representation | Model | Abstraction / invariant | Persistence | Cost |
|---|---|---|---|---|---|
| `BlockParams` | three unrestricted `Nat` fields in §5 order | itself | none beyond field types | read-only, shared freely | O(1) projection/update |
| `SystemAddrs` | eight `Address` fields and two unrestricted `Nat` fields in §5 order | itself | none beyond field types | read-only, shared freely | O(1) projection/update |
| `RequestTags` | five independent octets in §5 order | itself | none beyond field types | read-only, shared freely | O(1) projection/update |
| `Withdrawal` | four required independent fields in §5 order | itself | none beyond provider types | read-only, shared freely | O(1) projection/update |
| Header, transactions, receipts | structures of `EthBase` types | themselves | none beyond field types | read-only, shared freely | codec linear in size |
| `ChainContext` | three raw fields in §5 order | itself | independent field values | immutable record | constant field storage and projection |
| `BlockChain σ` | supplied block array, state and chain ID | itself | the three raw fields are independent | read-only when observing hashes | the hash helper slices and maps at most 255 blocks, then encodes and queries the latest header |
| `BlockOutput` counters | three `Nat` fields and `blobGasUsed : U64` | themselves | `blockGasUsed ≤ gasLimit`, `blockStateGasUsed ≤ gasLimit`, `blobGasUsed ≤ MAX_BLOB_GAS` after every successful `processTransaction` [C] | linear (threaded once per block) | O(1) |
| Transaction, receipt and withdrawal tries | an `Array ByteArray` of values in index order, built linearly; the root is computed once by `EthCommit` over `rlp i ↦ v` | finite map `Nat ⇀ Bytes` with domain `[0, n)` | α = `fun a i => a[i]?`; invariant: dense | linear-only (`Array`), never snapshotted | O(1) amortised append; root O(n log n) or better (EthCommit) |
| `receiptKeys` | implicit (`0…n−1`) | list of `rlp i` | α = `(List.range n).map rlp` | — | — |
| `blockLogs` and per-transaction logs | **rope** (D24, owned by `EthState`/`EthVmCore`); flattened once, per receipt and for the bloom, by the linear traversal of ARCHITECTURE §5.3 | `List Log` | rope → list | persistent, O(1) concat | flatten O(total) |
| Bloom builder | fixed 256-byte `ByteArray`, latest-owner byte updates | private positional Nat bitset and ordered `m Bloom` action | exact size and complete action equality; three selected bits per answer | threaded linearly; compiled uniqueness unclaimed | O(entries), excluding oracle/provider costs; no measured C gate |
| `BalBuilder` | `accounts : Std.ExtTreeMap Address AccountData`; `AccountData = {storageChanges : ExtTreeMap U256 (ExtTreeMap U32 U256), storageReads : ExtTreeSet U256, balance : ExtTreeMap U32 U256, nonce : ExtTreeMap U32 U64, code : ExtTreeMap U32 ByteArray}`; memo tables `ExtTreeMap (U32 × Address) (Option Account)` and `ExtTreeMap (U32 × Address × Bytes32) U256`; `index : U32` | `Address ⇀ (slot ⇀ idx ⇀ value) × Set slot × (idx ⇀ bal) × (idx ⇀ nonce) × (idx ⇀ code)` | α forgets the tree structure; invariant: Std's `Ordered`/WF, **no empty inner storage map** (matching `:539`), and memo entries equal the pre-values at their index | linear (threaded once through the block; never inside a call snapshot) | Add and remove use O(log n) table updates. Build uses O(N) ordered traversal and read/write merge. The block read folds use their separate table-update costs. |
| Raw `BlockAccessList` | `Array AccountChanges` and the nested lists in §5 | ordered account entries with all nested entries intact | construction preserves supplied order, duplicates and read/write overlap. Builder output has strictly increasing addresses and, per account, strictly increasing slots, strictly increasing reads disjoint from written slots and strictly increasing indices in every change list | read-only | hash target O(size) |

EELS keeps change *lists* and sorts at the end (`:649–685`). A map keyed by index gives the same result, because EELS itself keeps at most one entry per index: replace-in-place, or maximum for nonces. It is also sorted by construction. The equivalence is a [C] lemma (§7). The builder is not reachable from a call snapshot (it is touched only at incorporation), so ARCHITECTURE §5.0 permits a `HashMap`. The ordered tree is chosen so that `build` needs no sort and its output order follows from `ordered_keys_toList` (ARCHITECTURE §5.6). `ofList`/`union` are not used on the hot path (ARCHITECTURE §5.0 caveat); per-transaction updates are single inserts.

## 7. Contract and laws

For an arbitrary type constructor `m`, the `BlockAcc m` product
retains the complete `BlockOutput`, `BlockState m` and `BalBuilder`
values in that order. Its projections read those values, and
reconstructing a product from the three projections gives the original
accumulator. These operations need no monad instance or validity premise.

**System prelude and body prefix (R-AB steps 1–3).** The private
`runBodySystemPrelude` calls the supplied system action at `beaconRoots`
with the complete parent beacon root. After success it takes the last
block hash and calls the same action at `historyStorage` with that
complete hash. An empty history returns `.missingParentHash` after the
beacon call. Both nominal results are discarded. The next step uses the
full accumulator from the reached successful call. The private
`applyBodyPrefix` starts the existing scan at zero on prelude success.
The two complete `Id` laws carry typed block and internal failures
through the reached branch. Neither system call runs after an earlier
checked failure, and the scan starts only after both calls succeed.
The private `applyReceiptBodyThrough` uses that prefix with
`processReceiptSystemTransaction`, which keeps the receipt array and its
proof through the actual unchecked system operation. The supplied R-PT
action takes and returns the accumulator with its certificate. The private
`receiptBodyPrefix_map` gives equality of the whole projected action for
pointwise agreement of the supplied transaction actions under a lawful
monad. It covers both error channels and every reached action. After
prefix success the body passes the reached certificate to
`finishBodyThrough`. EELS `fork.py:815–850`.

**Unchecked system action.** The private
`processUncheckedSystemTransaction` in `STFSpec/Block/ApplyBody.lean`
starts from a fresh `TxState` over the supplied block state. It builds
the system transaction environment in §2.8 and runs the supplied checked
action once. An outer internal failure retains its payload. A reached VM
fault is routed through `ofVmFault`. A nominal runner result proceeds to
`updateBuilderFromTx` even when its output carries a frame error.
A BAL failure is routed through `ofBalUpdateError`. On success, the
action incorporates the updater's returned transaction state, and returns
the original nominal output, the complete original `BlockOutput`, the
merged state and the reached builder. The private whole-action equation
gives this result in the supplied monad. EELS `fork.py:724–780` and
`state_tracker.py:804–858`.

**Checked system action.** The private `processCheckedSystemTransaction`
first runs `getAccount` and then `getCode` in a fresh `TxState` over the
accumulator's block state. It forwards a reached State fault through
`ofStateError` and rejects empty code with `systemContractNoCode target`.
With nonempty code it discards that `TxState` and passes the original
accumulator to the unchecked action. Both failure channels of that
action retain their payload. After a nominal result with a frame error,
it returns `systemContractFailed target`. On success it returns the
unchecked action's complete output and accumulator. The private
whole-action equation gives the exact bind order in the supplied monad.
EELS `fork.py:665–721`.

**Withdrawal batch (R-AB step 5).** The private `applyWithdrawalBatch`
in `STFSpec/Block/ApplyBody.lean` takes the certified Gwei-to-wei factor and a
builder already set to the caller's index. Its conversion equation covers
every U64 amount. The worker starts one fresh `TxState` and folds the ordered
withdrawals in `StateM`, appending each full RLP value before its credit.
The array fold equals the ordered list action. Zero amounts still reach
`createEther`. A State failure routes through `ofStateError` and ends the
fold before BAL work. Success runs `updateBuilderFromTx` once. A BAL failure
routes through `ofBalUpdateError`. After BAL success the worker incorporates
the returned observed transaction once and returns the complete encoded
values, merged block and reached builder. The complete checked action
equation needs only `Monad`. Installing the index and attaching the encoded
array to the output remain caller steps. EELS `fork.py:113,1096–1115` and
`state_tracker.py:804–858`.

**Produced receipt values (Q144).** `ProducedReceiptValues` supplies the
local proposition for the complete dense receipt array. The wire list
equals an ordered list of transaction and receipt pairs mapped
through `encodeReceipt` and `EncodedReceipt.trieValue.encode` on
present receipts. It separately requires assembled Q47 for every
receipt in that list, including legacy. R-AB initialization must
supply the empty certificate. The R-PT caller must prove assembled Q47 for
each reached receipt and preserve the certificate when appending it.
The private `parseDepositArray` takes the supplied deposit address,
first-topic hash and certified array. It decodes the wire at each reached
ordinal and processes that receipt's logs in order before advancing. Each
matching log contributes all bytes from `extractDepositData`. The first
reached extraction error ends the scan through `DepositError`. Empty input
returns empty bytes. The private `parseDepositArray_produced` law equates
the entire result to the chronological fold over any supplied ordered
transaction and receipt witness with exact stored wires and assembled Q47,
including the first reached extraction failure.
`parseDepositRequests` reads `cfg.system.depositContract` and
`cfg.depositEventSignatureHash` and maps that same error through
`BlockError.deposit`. The private `parseDepositRequests_produced` law takes
its witness from the supplied certificate and uses the array law for the
complete chronological result in the Block channel.
The actual producer proof and source relation from recorded ordinal keys
to trie values remain open. EELS `blocks.py:394–436`,
`fork.py:1072–1084`, `requests.py:274–304`.

**Lazy transaction scan (R-AB step 3).** The private
`foldBlockTransactions` in `STFSpec/Block/ApplyBody.lean` starts at a supplied
index. It uses the actual decoder and calls the supplied transaction action
with the current accumulator, decoded transaction and exact ordinal. A
successful call passes its complete accumulator to the next iteration.
The private `Id` laws give the complete result at the end of the array and
for one reached iteration. Decode failure returns `.txDecode i e` and skips
the processor. The outer internal failure and inner block error of a reached
processor retain their payloads and each ends the scan. The remaining array
length decreases on every recursive step. The body prefix starts the scan
at zero after the system prelude. The actual R-PT action remains caller
work. EELS `fork.py:827–828`.

**Request configuration and production (F8, R-RQ).** The private record
laws retain every supplied field and recover the original record from its
projections. Changing the topic and tag fields preserves the runner
environment and intrinsic pricing. The request stage uses the configured
address and topic when selecting logs. Its private action law preserves the
full reached result through both checked layers. On success it starts from the
supplied request list and appends complete groups in semantic order with the
configured octets. Arbitrary topic and tag values, including repeated or
descending tags, impose no raw validity premise. Every finite return body is
in the append domain. Agreement with the pinned stage uses the selected Fork
values and the reached source actions. Host-side schema and item decoding
conditions belong to EthConformance R10. The private `processRequestsWith`
deposit-error and deposit-success laws identify the complete action. The
error stops before any system call. The success law identifies the tagged
append and all four sequenced calls. The checked specialization uses
`processCheckedSystemTransaction` with the supplied runner.
`finishBodyThrough` sets the builder index before the withdrawal batch,
stores the complete withdrawal values, then runs the checked request stage
and builds the BAL from the reached state and builder. Its local width law
gives the exact `U32` index `n + 1`. The limit check compares the BAL item
count with the quotient of the supplied block gas limit by the selected
positive price. The body caller must supply the receipt certificate,
final-index bound, scale and runner. Source agreement with the pinned stage
and the production caller remain open. EELS `fork.py:830–920`,
`requests.py:274–304`.

**Header validation (R-VH).** The private `validateHeader` uses the caller's
F20 constants and supplied GasCosts and BlockParams. EthFork supplies the
Amsterdam values. The local base-fee proofs require positive elasticity
and limit factors. After gas-limit admission, they require a positive
parent target for above-target usage and a positive change denominator for
unequal usage. Elasticity at most the adjustment factor suffices for the
target proof. The blob price requires a positive Taylor denominator once
the fitting total reaches the target. `calculateExcessBlobGas` uses the
capped Taylor helper to decide the strict scaled-price comparison. Its
private action law equates the complete result with the exact Taylor
calculation, including zero prices and zero comparison bounds. The weighted
quotient requires a positive schedule maximum after the high-price branch
and successful checked difference and product. The quotient law preserves
the full numeric value. The two parent variants supply the same named fields to
the checked U64 blob calculation and existing base-fee helper. The validator
returns the first reached typed error. Its ordinary action laws return an
earlier error without a query and run one Keccak on the complete untagged
parent RLP after the preceding checks succeed. The parent digest comparison
uses that answer. EELS `fork.py:424–478`, `vm/gas.py:886–934,957–976`.

**Block RLP size (R-EB step 1).** The private `blockRlpSize` counts the
four outer fields and enclosing RLP list prefix. Legacy records contribute
the length of the existing signed transaction wire as nested list items.
Typed records contribute their framed byte-string width. The operation
folds the transaction, ommer and withdrawal arrays. It constructs one
legacy wire at a time and uses numeric width calculations for the enclosing
lists. Its exact law gives the byte length of the complete block RLP model
for every raw `Block`. The private `checkBlockRlpSize` returns
`.rlpSizeExceeded` precisely above the supplied limit. Each transaction
contributes at least one byte, so an accepted block has a fitting final
BAL index when the limit's successor fits U32. Amsterdam's 8,388,608-byte
cap supplies that premise. EELS `fork.py:292–293`, `blocks.py:276–324`.

**Block admission and initialization (R-EB steps 1–3 and start of step 4).**
Private `prepareBlockEntry` first checks the encoded size. On acceptance it
validates the header with the supplied constants and local arithmetic
premises, then checks that the ommer list is empty. Success returns
`BlockState.new` with the supplied provider and constants, plus the bound
for the final BAL index. The index proof uses the accepted size and the
bound on the configured size limit. Two ordinary action laws cover size
rejection and the complete accepted-size continuation under bare `Monad`.
The continuation preserves the first reached header or ommer error.
EELS `fork.py:292–301`.

The private `prepareBlockEntry_keeps_state` shows that every reply in
`StateM` retains the starting state if the Keccak query on the encoded
parent header retains that state at the supplied start. Size and early
header rejections precede the query. The remaining entry checks retain
the state reached by the query.

**Block environment and initial accumulator (R-EB/R-AB).** The private
`blockEnvironmentAtEntry_eq` gives the complete eleven-field projection.
`prepareBlockBody_eq` gives the whole result from the supplied entry. It keeps
`entry.state`, installs the empty output and `BalBuilder.empty`, and carries
`entry.finalBalIndexFits` for `block.transactions.size + 1 < 2 ^ 32`. Both
equations are definitional. Construction needs no monad instance and makes no
provider or hash call. The private checked entry passes the result to the
supplied body. The production body owns the subsequent actions.
EELS `fork.py:301–323,813–819`.

The private `prepareReceiptBody` carries the proof that the prepared
receipt sequence is produced, that its cumulative gas is zero, and that
the prepared environment's gas limit equals the block header's gas limit.
These follow from the same initial accumulator and environment
definitions. `ReceiptBodyEntry` states no width bound on `gasLimit : Nat`.
On the guest path the execution payload supplies one
(`execution_engine/types.py:58`).

**Indexed transaction entry (R-PT steps 1–3).** The private
`registerTransaction_eq` gives the whole registered accumulator and the
exact successor ordinal at the local U32 bound. `prepareIndexedTransaction`
prepares that accumulator before reading and comparing the chain ID.
`prepareIndexedTransaction_eq` gives the whole result. The first admission
error is returned without the accumulator, and success returns the
registered accumulator. `prepareIndexedTransaction_ok` states the success
case as an equivalence. `prepareIndexedReceiptTransaction` reuses that
result with the existing Q144 certificate. It returns the same
failure or the registered receipt accumulator with the successful
chain-ID equation. Erasure gives the whole raw result, and success
preserves the complete ordered receipt array. `IndexedReceipt` carries
`transactionValues.size = index` at each reached scan position. The
registration appends the transaction at key `rlp(index)` and passes
the new position and chain-ID evidence to the supplied processor.
`foldIndexedReceiptTransactions` derives the U32 bound in the reached
decode branch from the final index bound. The system prelude preserves
the starting position. `applyIndexedReceiptBodyThrough` uses that scan
and supplies the reached receipt sequence to the existing body suffix.
Its erasure law assumes that the supplied processors agree after
projection at every index, accumulator, transaction and bound,
including on errors. Installing the R-CT and paid continuation in the
maintained block caller remains open.
EELS `fork.py:815–850,1034–1049` and `transactions.py:860–875`.

**Block commitments after body execution (R-EB steps 6–9).** The private
`checkBlockExecutionResult` supplies the reached accumulator's installed
pre-state root action to `checkBlockExecutionResultWithRoot`. The private
worker extracts the exact block diff and passes it to that action. A
reached root error returns the existing witness diagnostic. On success it
computes the other six commitments in R-EB order, then makes all nine
comparisons in the specified order. It returns the extracted diff on
success. The worker's state-backed equation retains the state reached by a
failed root action and starts commitment collection from the state reached
by a successful root action. Each positional array fold agrees with the
List model of the same encoded values at their RLP ordinal keys. The
state-root and gas-mismatch laws expose the preceding actions. The
successful pure comparison requires equality at every checked field. EELS
`fork.py:324–358`.

**Checked block composition (R-EB).** `executeBlockThrough` runs the
existing admission action with its local arithmetic and size premises.
The rejection equation returns the admission error in the inner layer
before the supplied body is called. The accepted-entry equation gives
the whole body continuation on the prepared input. An internal body
failure remains outer. A typed body failure remains inner. Body success
runs `checkBlockExecutionResult` exactly once on the reached accumulator
and wraps its result in the inner layer. The operation needs `Monad`
and `KeccakQuery`. Its three ordinary action equations use `LawfulMonad`
to discharge the corresponding pure binds. Source correspondence uses
a production body that retains the admitted provider and F20 constants
in the reached state. The production body and
public entries remain open. EELS `fork.py:292–358`.

The private `executeBlockThroughWith_at` equation gives the complete
checked reply and reached state for `StateM`. A failed admission or body
returns its reached state. On body success the final check runs on the
reached accumulator and state, and its reply carries the final state.

`executeBlockThroughReceiptEntry` passes the receipt-certified body entry to
the supplied body after the same admission. Erasure of that proof-bearing
entry recovers the complete original checked action by definition.

**Transaction and receipt trie values (Q125).** Each dictionary
accepts every optional input. At `none` the mathematical encoder
returns empty bytes and validity is false. At `some` legacy it returns
one RLP encoding and validity is true for the total Lean byte model.
At `some` typed it returns the supplied bytes and validity is exactly
nonemptiness. The source erases the supplied default in the setter.
Preparation rejects a directly stored `None` before the encoder and
rejects an empty interpretation after encoding. A present empty typed
buffer remains distinct from absence up to that boundary.

Private facade clients prove nonempty interpreted bytes for every
output of both supplied envelope producers. Each legacy list has a
positive prefix size and each typed result begins with its selected
tag. The dense-array caller must transport these facts to its
stored values. The concrete legacy source interpretation still needs
the complete schema, Q47 assembled `Encodable` and host premises.

The transaction interpreter and `getTransactionHash` share a
private preimage expression. The existing hash entry is one direct
`KeccakQuery.keccak` action on the full preimage for any supplied
`Monad` and `KeccakQuery`. The typed branch includes an empty raw input
with the same hash action despite its preparation invalidity.
The facade client checks the complete action privately. The four public laws in §5
cover the two pure dictionaries. Source hashing coherence and the
later prepared-root composition retain their own premises.

The block error constructors retain their complete payloads. The State
adapter maps `.witness e` to `.witness e` and every other State error `e`
to `.state e`. The VM adapter sends `.state e` through that same State
adapter and retains any other VM fault `f` as `.vmFault f`. Reached State
balance overflow thus carries `.state .balanceOverflow`.

The Q119 adapter takes every raw `BalUpdateError`. For
`.state error` it returns `BlockError.ofStateError error`. For
`.nonceOverflow address nonce` it returns `.balNonceOverflow address nonce`.
Both clauses retain the complete supplied payload. It has no transaction
index and performs no State action. Actual use and outcome routing belong
to the enclosing Block caller.

The Q121 outer fault follows the existing checked VM adapter and
`BlockError.ofVmFault` retains it as `.vmFault .authorizationInCreation`.
The actual decoded caller must prove
`te.authorizations.isEmpty = false → te.isCreate = false` from the exact
fields copied in §2.5. This proves that the decoded caller cannot reach
the fault. The raw runner's outer fault and the `InternalError` channel
retain their F14 routes. CONTRACT O13 owns guest classification.

The Q134 raw denominator fault follows the same checked VM route.
`BlockError.ofVmFault` retains it as `.vmFault .blobBaseFeeDenominatorZero`.
The existing adapter also retains the distinct `.u256Overflow .blobBaseFee`.
This does not change the Block carrier or give the denominator fault a
guest outcome. EthVmCore R-EXC-2 owns the caller obligation.

For every base type constructor `m`, `BlockM m α` is
`CheckedT BlockError m α`. Its two runs expose
`m (Except InternalError (Except BlockError α))` and retain the complete
base action. The check of this reduction and the checks of constructor
routing are private. Actual consumers must still propagate these
channels under §2.12 and F14.

The raw `IntrinsicGasCost` stores two independent natural numbers. Its
projections return the two constructor inputs in order. Construction from
both projections returns the original record. The private facade clients in
§4 check these structure reductions for arbitrary values.

The raw `Access` stores the supplied `Address` and the complete `Array Bytes32`
independently. Construction projects both inputs, and reconstruction from those
projections returns the original record. Replacing either field preserves the
other. These reductions apply to every finite slot array and retain order,
duplicates and all bytes. The private clients in §4 prove them through the Block
facade.

**Raw transactions (Q104).** Construction stores every well-typed field
independently. Projecting the fields in §5 order returns the original
inputs. Reconstructing from those projections returns the whole record.
Each sum arm retains the entire value supplied to it. Each typed block
entry retains all bytes, including the empty array. All nested sequences
retain every occurrence in its supplied position. These storage properties
require only the field types.

**Raw chain context.** The constructor retains the supplied `chainId`,
complete `blockHashes` and complete `parentHeader` independently. Projection
returns each original field, reconstruction returns the record, and
replacing one field preserves both others. The hash array keeps every
occurrence in order and admits empty, repeated and oversized inputs.
The parent keeps its Amsterdam or BPO5 variant and all fields. The
private ordinary checks use the Block facade (§4). Authenticated history
and its length bound belong to the guest's EthStateless contract.
EELS `src/ethereum/forks/amsterdam/fork.py:138–150` at `59c1473d`.

**Block chain history (supplied).** Constructor projections return
the supplied blocks, state and chain ID, and reconstruction returns the
complete record. An empty history returns `pure #[]`. Otherwise take the
last at most 255 supplied blocks and retain their stored parent hashes in
array order. Query `KeccakQuery.keccak (Codec.Rlp.encodeOf newest.header)`
once and append the returned hash. The action forwards oracle effects
and failures. Every field of the latest header contributes to its direct
RLP. The caller owns link and number checks. Body fields, state and
chain ID play no part. The private
ordinary action equation identifies the bounded slice with the corresponding
list suffix under plain `Monad`. For a successful nonempty history the
result has `min 255 blocks.size + 1` entries. Q47 retains the reached
whole-header wire premise. EELS
`src/ethereum/forks/amsterdam/fork.py:155–163,188–225` at `59c1473d`.

**Access-list classification.** `hasAccessList` returns false for every
legacy record and true for every access-list, fee-market, blob and
set-code record. All fields are irrelevant to this result, including
the access list's length, ordering and duplicates. Private equations
check the five complete outcomes through the Block facade.

**Transaction envelope (R-TX-ENC).** The private complete equation
returns `.legacy tx` for every legacy input. Each typed arm returns
`.typed` with its tag followed by `Rlp.encode` of the complete
record item. An absent optional recipient is the empty byte string.
A present recipient contributes all 20 bytes, including a zero address.
Slot keys and blob hashes retain their full 32 bytes. The field lists
retain all supplied unsigned values and encode zero as an empty
numeric payload. Access entries and authorizations use their nested
record schemas in source order. The encoder is total on all raw typed
inputs, using Q47 completion. Standard pinned wire correspondence
requires Q47 `Rlp.Encodable` on the **whole assembled item**, including
the joined payload, plus source type, conversion and host premises.
The caller still owns legacy encoding where bytes are needed and
Q53 trie value placement.

**Transaction envelope decoding (R-TX-DEC).** A structured legacy record
returns `.ok (.legacy tx)` with its original payload. A raw empty input
returns `.error .empty`. The first byte 255 returns `.error .reservedFF`.
Tags 1–4 decode their corresponding schema over the suffix, and first
bytes 192–254 decode legacy over the whole input. Every other first byte
returns `.error (.unsupported byte)` with the original byte.

The selected schema runs after the complete raw RLP parse succeeds
(EthCodec Q68). It checks list shape and field count before decoding fields
in source order, including nested dataclass fields and ordered list
occurrences. A failed parse or schema returns the exact Codec diagnostic
inside `.error (.rlp error)`. On success the record retains every field.
Legacy, access-list and fee-market recipients allow either the empty byte
string or an exact address. Blob and set-code recipients require exact
addresses. The numeric instances preserve the source unbounded or fixed
width domain, including the U64 set-code nonce and U8 authorization parity.
All packed bytes and ordered occurrences remain in the returned record.
The Block and guest callers still own index attachment and outcome routing
(§2.12).

**Transaction hashes (R-HASH).** Each operation returns the one query
`KeccakQuery.keccak preimage` with the complete byte preimage. Its answer,
effects and failures are those of the supplied oracle. All six signing
preimages use the field lists in §2.1. The legacy EIP-155 suffix is the
supplied chain ID and two zero numeric fields. The typed lists keep
their tags, all ordered fields and the complete embedded set-code
authorization signatures. Changing the outer signature leaves the
signing action unchanged.

The full legacy hash uses all nine legacy fields, including `v`, `r`
and `s`. The typed full hash uses every supplied byte, including
an empty or unrecognized envelope. It requires no schema interpretation.
The other preimages use the assembled Q47 `Rlp.Encodable` and source
conversion and host premises for standard pinned wire agreement.
Concrete digest comparison additionally uses the Id Keccak interpretation.
The generic interface relies on no particular oracle answer.
Q125 supplies the transaction trie-value dictionary. Sender recovery,
caller validity and dense trie placement remain separate.

**Raw block (R-BLK).** Construction retains the four supplied fields
independently. All four fields determine equality, and reconstruction from the
projections returns the original block. Each field replacement preserves all
three siblings. The three arrays retain their supplied order and multiplicity.
Every transaction entry retains its variant and whole payload, and every
ommer and withdrawal retains its complete record. R-EB owns ommer admission.

**Precompile routing (Q83).** The supplied raw projection forwards the complete
Core table to `RunnerEnv m`. Its lookup and both certificates are the original
stored fields. A private client applies them to arbitrary supplied actions
under `Monad m`. Generic table construction and Runner lift, dispatch and
settlement proofs remain open.

**Receipt RLP (Q99).** The following model applies to every raw receipt. The
inner model is local to EthBlock.

```lean
logItem (entry : Vm.Core.Log) :=
  .list [.bytes entry.address.toBytes.toByteArray,
    .list (entry.topics.toList.map fun hash => .bytes hash.toBytes.toByteArray),
    .bytes entry.data.toByteArray]

Receipt.instRlpEncode.toRlp receipt =
  .list [Codec.RlpEncode.toRlp receipt.succeeded,
    Codec.Rlp.ofNat receipt.cumulativeGasUsed,
    .bytes receipt.bloom.toBytes.toByteArray,
    .list (receipt.logs.toList.map logItem)]
```

The status payload is empty for false and is `01` for true. Gas is minimal
unsigned big-endian with empty zero and no fixed-width bound. The model retains
all 256 bloom bytes, all twenty address bytes, all thirty-two bytes of every
topic and all data bytes. Log and topic lists retain their supplied order and
multiplicity. The existing `Codec.Rlp.encodeOf` gives the Codec wire model for
this item on every raw input.

For standard RLP and pinned wire agreement the caller supplies Q47's
`Codec.Rlp.Encodable` on the complete assembled item. This bounds each byte
payload and each list's concatenated encoded children, including the enclosing
receipt list. The source call must dispatch the exact EELS Receipt and Log records
as dataclasses. Its conversion must preserve the four receipt fields and three
log fields in order. It must preserve the exact `bool` and `Uint` classes,
the complete byte values for `Bloom`, `Address`, `Hash32` and `Bytes`, and
the nested tuples of logs and topics. The source encoder must complete
successfully on the host. The Lean model and its Codec equation hold on all raw
inputs.

**Receipt envelope (R-RCPT).** For every raw receipt `r`, `encodeReceipt`
returns `.legacy r` on a legacy transaction. On access-list, fee-market,
blob and set-code transactions it returns `.typed` with bytes
`ByteArray.mk #[tag] ++ Codec.Rlp.encodeOf r` and tags `1`, `2`, `3` and `4`
in that order. The private equations give these whole results and identify
equal outputs for any two payloads of the same transaction variant. The
typed source comparison uses the corresponding nominal EELS transaction
class and the Q47 and Q99 premises above for the receipt RLP. The legacy
branch carries the original receipt record through the envelope. EELS
`src/ethereum/forks/amsterdam/blocks.py:394–414` at `59c1473d`.

`decodeReceipt` returns `some` of the original legacy record without parsing it.
For typed bytes, it accepts tags `1`–`4`, strips one tag, and decodes the complete
remaining RLP item against the Q99 receipt and log models. A missing or invalid
tag, an incomplete item, trailing bytes or a field mismatch returns `none`.
The decoder retains the supplied bloom without recomputing it from the logs.
Private ordinary laws invert the complete receipt model and then the whole wire
under Q47. The five producer equations require no premise for legacy and use
whole-item `Rlp.Encodable` locally for each typed result. Pinned source agreement
is scoped to the required produced receipts under Q99 and the typed wire and
host premises above. Raw Lean rejection is not a claim about Python exceptions
or about decoding arbitrary bytes under `-O`, where the prefix assertion is
absent. EELS `src/ethereum/forks/amsterdam/blocks.py:417–436` at `59c1473d`.

**Transaction receipt production (R-PT, supplied).** Run `logsBloom logs`
and use its answer as the bloom in the receipt. The other fields are the absence
of a frame error, the supplied cumulative gas and the complete ordered logs.
Then use `encodeReceipt tx` on that record. The complete private ordinary action
equation reuses the `logsBloom` law under lawful sequencing, with every query
and its effects in the same position. An empty log array produces a zero bloom
with no query. Replacing one present frame error with another preserves the
whole action. Q47 and Q99 retain their receipt wire premises. EELS
`src/ethereum/forks/amsterdam/fork.py:628–662,1072–1075` at `59c1473d`.

The supplied raw `Withdrawal` retains exactly the four independent R-BLK fields
in §5 order, including the complete Address and the amount in Gwei. Construction
projects each supplied field, reconstruction returns the original record, and
all four fields determine equality. Each record update preserves the other three
fields. The private complete facade clients in §3 prove these structure reductions
on every well-typed input. No wire schema or processing premise restricts this raw
carrier.

The supplied Withdrawal RLP instance directly implements this complete public
reference model for every `w : Withdrawal`:

```lean
Codec.RlpEncode.toRlp w = Codec.RlpItem.list
  [Codec.Rlp.ofNat w.index.toNat, Codec.Rlp.ofNat w.validatorIndex.toNat,
   Codec.RlpItem.bytes w.address.toBytes.toByteArray, Codec.Rlp.ofNat w.amount.toNat]
```

The model is independent of the SSZ dictionary and its fixed44 little-endian
layout. The private clients in §3 prove the complete all-input domain and wire
facts through public provider laws. The raw `Rlp.decode (Rlp.encodeOf w)` client
returns this whole model, not a typed Withdrawal. No decoder, inverse/image policy,
additional public helper or theorem family is supplied.

The supplied actual Withdrawal SSZ dictionary has exactly these three external
certificates, with `s := Withdrawal.instSszSchema`:

```lean
theorem Withdrawal.ssz_type_wellFormed : s.type.WellFormed
theorem Withdrawal.ssz_ofValue_toValue (a : Withdrawal) (h : s.valid a) :
  s.ofValue? (s.toValue a) = some a ∧ Codec.SszValue.WellTyped s.type (s.toValue a)
theorem Withdrawal.ssz_toValue_ofValue (v : Codec.SszValue) (a : Withdrawal)
    (h : Codec.SszValue.WellTyped s.type v ∧ s.ofValue? v = some a) :
  s.valid a ∧ s.toValue a = v
```

The forward proof uses the public checked Base constructor inverses and exact
range/length laws. The reverse proof recovers every integer observation and the
complete address bytes from checked constructor success. WT remains in the public
reverse premise. Descriptor WF follows from the ordinary nonempty container and
its admitted leaf widths. Private support clients apply the public Codec laws
separately: four fixed fields emit no offsets, and the complete encoder equation
concatenates 8+8+20+8 bytes with little-endian words. These facts add no public
support or off-WT image theorem and prove no decoder or source-runtime claim.

The supplied raw headers retain exactly their required R-HDR fields in constructor
order. Construction and independent record updates preserve every other field;
reconstruction returns the original record. Each common parent getter projects
the corresponding field from its supplied variant. These are direct structure and
match reductions, checked by the private complete facade clients in §3. The
history action above consumes the latest Amsterdam header. The private R-VH
`validateHeader` supplies header validation and parent-hash authentication
inside private `prepareBlockEntry`. The public block and guest callers remain
open.
The three forward RLP instances in §3 expose their complete ordered models.
Their private clients compose public Codec wire/size laws and retain complete
assembled Encodable for the raw inverse. The unconditional forward model
admits every raw value and imposes no validation premise.

The two Q141 graph laws state exact raw item equality in both directions.
On success each scalar inverse reconstructs its original field item and the
reader reconstructs the complete ordered list. In the reverse direction, the
reader admits every field of the corresponding forward model. Amsterdam reuses
the previous-fork field argument and checks the two suffix fields. These raw
laws have no wire-size or R-VH premise. Derive wire round trips for complete
assembled `Rlp.Encodable` items under Q47. For a wire the typed decoder accepts,
combine its raw item law with canonical raw decoding to recover the exact
input bytes. Source and host correspondence retain their separate premises.

The supplied raw `BlockParams`, `TxParams` and `SystemAddrs` have ordinary structure
reduction and reconstruction; §3 records private arbitrary-input projection/update clients for
every field. No additional public law package or global configuration predicate is supplied.

**System-address transport (F8).** The complete runner environment contains
`cfg.system.systemAddress` and the VM policy constructed from `cfg.gas`,
`cfg.stateGas` and `cfg.limits`. Varying `cfg.block`, `cfg.tx` or the other
system fields preserves the result at a fixed system address. The raw
records admit arbitrary supplied inputs. Private clients check these
equations and complete reconstruction (§4).

The private `processUncheckedSystemTransaction` passes this environment
to its supplied runner and uses the same address for the transaction origin.
The user transaction action and checked-system caller remain open,
along with the actual top-level runner binding and source coherence.

Per operation (model-based, D25):

- **Maximum execution gas fee (R-CT).** For legacy and access-list records,
  multiply the supplied `gasLimit` by `gasPrice`. For fee-market, blob and
  set-code records, multiply it by `maxFeePerGas`. The result is the exact
  natural-number product on every raw input. The private equations in §4
  give the whole product for each variant. The inclusion caller supplies
  `tx.gas` as the limit. R-CT places the blob surcharge in the caller after
  the execution fee. The pinned source uses unbounded `Uint` multiplication.
  EELS `src/ethereum/forks/amsterdam/transactions.py:840–847` and
  `src/ethereum/forks/amsterdam/fork.py:548–562` at `59c1473d`. [R][T]

- **Transaction nonce (R-CT).** Read the transaction nonce as a natural
  number with `U256.toNat` for legacy, access-list, fee-market and blob
  transactions or `U64.toNat` for set-code. With the selected nonce `n` and
  supplied sender nonce `s`, check `n < s` first and return
  `.error (.nonceMismatch true)` on success of that comparison. Then check
  `s < n` and return `.error (.nonceMismatch false)` when it holds.
  Equality returns `.ok ()`, including at the raw carrier maximum. The
  operation is pure and admits every supplied sender `Nat`. The two
  payloads correspond to the source messages `nonce too low` and
  `nonce too high`, respectively. The R-CT caller obtains the sender nonce
  and owns the ordered inclusion checks. EELS
  `src/ethereum/forks/amsterdam/transactions.py:850–857` and
  `src/ethereum/forks/amsterdam/fork.py:560–570` at `59c1473d`. [R][T]

**Effective gas price (Q106).** The Block facade supplies the type and helper
in §5. The single complete ordinary law is

```lean
theorem calculateEffectiveGasPrice_eq (tx : Transaction) (baseFee : Nat) :
    calculateEffectiveGasPrice tx baseFee =
      let plain : Nat → Except EffectiveGasPriceError Nat := fun gasPrice =>
        if gasPrice < baseFee then .error .gasPriceBelowBaseFee else .ok gasPrice
      let capped : Nat → Nat → Except EffectiveGasPriceError Nat := fun priority maxFee =>
        if maxFee < baseFee then .error (.insufficientMaxFeePerGas maxFee baseFee)
        else .ok (baseFee + min priority (maxFee - baseFee))
      match tx with
      | .legacy t => plain t.gasPrice
      | .accessList t => plain t.gasPrice
      | .feeMarket t => capped t.maxPriorityFeePerGas t.maxFeePerGas
      | .blob t => capped t.maxPriorityFeePerGas t.maxFeePerGas
      | .setCode t => capped t.maxPriorityFeePerGas t.maxFeePerGas
```

The capped test precedes the subtraction. The raw Lean model carries all
supplied Nat values, including both actual operands on capped rejection.
EELS `src/ethereum/forks/amsterdam/transactions.py:811–837` at the pin.

Concrete pinned Python correspondence assumes completion of the arithmetic
and exception construction that the input reaches. On capped rejection,
`InsufficientMaxFeePerGasError` formats both fee operands before assigning
its typed payload. A failed conversion can raise `ValueError` before the
payload exists. The plain branch raises `InvalidBlock` directly. Admitted
branches return the computed fee. EELS
`src/ethereum/forks/amsterdam/exceptions.py:76–100` at the pin.

On the source guest path, the decoded SSZ uint256 base fee passes unchanged
through the reconstructed header and block environment to the price
helper. Capped rejection has `maxFee < baseFee`, which bounds both formatted
operands to 78 decimal digits. On the validated CPython host, any enabled
decimal conversion limit is at least 640 digits. This suffices for both
conversions at that site. Guest correspondence still depends on the
remaining caller proofs. CONTRACT O12 and §6 and DISC-001 own the
interpretation of host limits. EELS
`src/ethereum/forks/amsterdam/execution_engine/types.py:62`,
`src/ethereum/forks/amsterdam/execution_engine/validation_helpers.py:75` and
`src/ethereum/forks/amsterdam/fork.py:303–310,548–550` at the pin.

- **Calldata tokens (supplied).** `countTokensInData_eq` gives the complete zeros + 4·(size − zeros) equation on every finite `ByteArray`. The private ordinary packed/reference equality relates a linear packed weighted fold to a structural list reference; the reference formula identifies the exact source expression. Filter length ≤ input length discharges the source `Uint` subtraction, and `Nat` preserves its unbounded result. Private public-law clients establish empty = 0, concatenation additivity and size ≤ tokens ≤ 4·size. This helper's zero-sensitive token count does not change the separate all-bytes calldata-floor rule in R-IG. [R][T]

- **Deposit extraction (supplied).** `extractDepositData_eq` preserves the first reached constructor among the eleven source guards and every successful output byte, without a domain premise. Full unbounded BE reads reject high-bit corruptions. All offsets are admitted before size checks, so fixed size/data windows equal the source's reached dynamic offsets. `size_extractDepositData` derives exact 192-byte output from success and the admitted 576-byte length using public slice/append/export laws. No ignored-padding or field-content check is added. Source intermediate slice allocation/failure and O12 host resources remain separate. [R][T]

- **Execution-request commitment (supplied).** `computeRequestsHash_eq` identifies the complete ordered SHA-of-SHA result through the existing pure SHA provider and exact `Hash32.ofBytes32` bridge. A private ordinary packed/List equality proves that reservation and per-digest byte emission preserve the entire outer preimage. Empty requests and duplicates are retained; no request typing, order normalization or content validation occurs. Private facade clients derive complete output-byte, empty/singleton/pair and exact model-preimage-size consequences using public contracts only. Source/FIPS agreement retains each inner and outer Q46 bound and host/API/native premises; source streaming storage and crypto binding are separate. [R][T]
- **BAL gas limit (Q101, supplied).** Let `items` be the sum of one
  plus the storage-key union size over all raw outer entries. A private
  membership equation identifies each union with the storage-change keys
  and storage-read keys of that entry. A private count equation equates
  the array fold with the sum of those cardinalities and entry charges.
  Let `limit` be the Nat quotient `blockGasLimit / itemPrice`. The complete
  private result equation returns `.ok ()` when `items ≤ limit` and
  `.error (.balGasLimitExceeded items limit)` otherwise. The count depends
  on the outer entries and their storage keys. Balance, nonce, code and the
  payloads of storage changes leave it unchanged. The result applies to
  raw BALs, including duplicates and read/write overlap, at every positive
  Nat price. EthFork §7 owns the positivity of the supplied Amsterdam
  value. The generic body caller must establish or carry the selected-price
  proof at the R-AB step. Caller admission and proof transport remain open.
- **BAL builder initialization and index update (supplied).** The private
  initialization equation gives index zero and three empty tables. The
  private index-update equation gives the supplied `U32` index and preserves
  the account table and both memo tables on every builder. The account memo
  stores `Option Account` values, so lookup distinguishes `some none` for
  captured absence from `none` for a missing key.
- **Raw BAL builder mutation contract (Q112).** The domain is the
  existing builder with the raw, typed arguments in §5. For each
  operation, retain the stored index and both memos and preserve every
  other account entry. Inside the selected account, the operations have
  these finite-map results.

  - Every addition ensures the selected account is present. Storage
    writes insert or replace the value at the selected slot and index.
    Balance and code changes insert or replace the complete selected
    index value.
  - Nonce changes insert at an absent index. When the index already has
    a nonce, retain the maximum of the two full unsigned `U64` values.
  - Removals erase only the selected entry when present. Erasing a
    storage index keeps the slot entry exactly when its resulting map
    is nonempty. The account remains present, and its read set stays
    intact. A removal at a missing account or storage slot leaves the
    builder as supplied.
  - Storage reads insert the selected slot in the account's read set,
    including a slot with a pending write. Build computes the disjoint
    read output separately. A touched-account update ensures the
    address is present and preserves any existing contents.

  The ordinary private equations give the selected and unrelated
  lookups and preserve the nonempty inner-slot invariant. The source
  relation uses the existing well-shaped builder image with at most
  one change per index in each map. Memo capture, incorporation and
  the actual callers have separate contracts.

- **BAL updater (Q118).** Use `WriteOrder.toList` on
  `tx.rev.accountOrder` and on `tx.rev.storageAddressOrder`. At each
  recorded account key look up `tx.rev.accountWrites` and visit each
  present occurrence, including a present tombstone. Skip absent keys
  and unrecorded writes. After the account visits, look up each recorded
  storage address in `tx.rev.storageWrites`. For each reached present
  patch, read its `tx.rev.storageSlotOrder` entry through the same observer,
  with an absent index giving `[]`. Look up every recorded slot in
  that patch and visit each present occurrence, including a zero value.
  Skip absent slots and unrecorded slots. Slot metadata outside a
  reached present patch has no effect. The §5 signature admits
  every raw metadata record.

  For every visited account or slot, use the memo at the builder's
  current index and the exact address or address and slot. At a miss,
  bind the appropriate `preTxAccount` or `preTxStorage` (§8) once and
  store its successful value before continuing. `preTxAccount` selects
  the unmerged block account entry, including a tombstone, before a
  provider lookup. `preTxStorage` selects a present unmerged block
  slot, including zero, then a block clear, then the provider.
  A captured absent account and captured zero storage are memo hits.
  Later visits at that index reuse the captured values.

  In concrete `Id`, successful replay retains the active index and
  supplies the exact optional `preTxAccount` value of the returned
  transaction for a selected address. The address must occur in the
  recorded account order and have a raw account write, including a
  tombstone. If an entering memo entry already exists at that key, it
  must agree with the entering `preTxAccount` result. The proof uses
  that reached code reads preserve the block and reversible state and
  the storage fold preserves the account memo. The value can come
  from an existing memo or a block overlay, so the statement concerns
  the returned value alone.

  At a visited account, use zero balance, zero nonce and
  `tx.block.consts.emptyCodeHash` for absence. Compare pre and post
  balance first. Add the changed balance or remove that index's
  balance change on equality. Then compare the raw Nat nonces.
  On change, use the checked U64 conversion of the post-nonce before
  adding the Q112 nonce change. A changed post-nonce at least `2^64`
  returns `.nonceOverflow address postNonce` at that point. On nonce
  equality remove the selected nonce change.
  Then compare code hashes. On change, bind `getCode` for the
  post-code hash and use the exact bytes and returned transaction
  state for the next step. On equality remove the selected code change.
  Keep the existing Q112 last balance and code and maximum nonce rules.
  For each visited storage slot after all accounts, get the memoized
  pre-word and convert the fixed `Bytes32` slot to `U256` losslessly in
  big-endian order. Compare the pre-word with the raw post-word.
  Add the changed word or erase the indexed change on equality.

  A reached State read failure returns `.state error` with its whole
  payload and stops later steps. A reached nonce conversion failure
  stops before that account's code check and all later visits. Success returns
  the whole updated builder and transaction state. A local failure returns
  only its diagnostic. Effects from earlier provider calls follow the
  supplied monad. The caller proof must account for those effects and the
  partial mutations observed by the Python failure probes. The private
  whole-action equation uses literal binds under plain `Monad`. The State
  error lift binds the
  actual State action, then returns its result with the error constructor
  mapped. The account fold threads the transaction state from each
  successful code action. The storage fold returns that state.
  Trace checks use the recording state monad and supplied providers.
  The local field checks follow the State code action contract
  (EthState §7.1). Source agreement also needs complete,
  duplicate-free enumeration at all participating maps in source
  dictionary insertion order, the unmerged block view and coherent
  supplied constants. Producer first-write and nonce reachability,
  actual caller propagation, CONTRACT O13 and R25/G3 composition remain open.
  EELS `src/ethereum/forks/amsterdam/block_access_lists.py:690–824`
  at `59c1473d`.

- **BAL materialization (supplied).** A private ordinary equation
  gives the complete output in the account map’s order, with each
  nested sequence from its map. Private proofs give strict account,
  slot and access-index order. The tail-recursive read/write merge
  equals filtering the ordered reads by absent write membership.
  For an account, a slot occurs in the output reads exactly when
  it belongs to its input reads and has no write entry at that address.
  The block read folds preserve every existing read and include exactly
  the selected block storage keys for each address. Their fixed-width
  big-endian conversion is exact and injective. The whole outer
  result depends on the block only through both raw read sets.
  Relate arbitrary incorporated source traces to the builder model
  when the incorporation caller is supplied. [C]
- **Logs bloom (supplied).** `logsBloom_eq` gives the complete `m Bloom` action:
  flatten each address-byte preimage followed by its ordered topic-byte preimages,
  fold left from Nat zero, bind exactly one `KeccakQuery.keccak` per entry, and
  OR the accumulator with `2^((h.toNat / 2^240) % 2048)`,
  `2^((h.toNat / 2^224) % 2048)` and `2^((h.toNat / 2^208) % 2048)`;
  return `(FixedBytes.ofNat result : Bloom)`. The private packed/reference theorem
  proves this full result/action equality for all inputs. `logsBloom_empty` is
  `logsBloom #[] = pure (FixedBytes.ofNat 0 : Bloom)`. Under lawful sequencing,
  `logsBloom_append` is `logsBloom (a ++ b) = do let ba ← logsBloom a;
  let bb ← logsBloom b; pure (FixedBytes.ofNat (ba.toNat ||| bb.toNat) : Bloom)`.
  Both calls share the same evolving oracle context. `LawfulMonad` is used only by
  these ordinary sequencing-normalization proofs; the operation remains under
  plain `Monad`. No oracle law, stable answer or reset is assumed. Duplicates and
  arbitrary topic counts remain observable, and data is irrelevant. [R][T]
- **Receipts and settlement.** The receipt at ordinal `i` includes the
  cumulative gas `Σ_{j≤i} gasUsed_j`. `settleIndexed` carries the ordinal
  and appends the certified wire after crediting the payer and coinbase.
  The local gas, fee, blob and receipt bounds justify the arithmetic and
  encoding. Ordered account clears precede the BAL update and
  incorporation. `settleIndexed_erases` gives the same complete action
  after erasing the ordinal proof. The actual caller must supply the
  runner bounds and thread the resulting certificate through the scan.
  EELS `src/ethereum/forks/amsterdam/fork.py:965–1001,1057–1093`. [C]
- **Tries (Q53; unimplemented).** Each root is `mathRoot emptyRoot` of the dense encoded ordinal map specified in §5, equal to EthCommit's typed `root emptyRoot t unsecured safe` by its pure preparation equation. EthBlock establishes value validity, lawful byte keys (conditionally using Q54 providers when choosing existing Bytes), source equality/encoding and complete schema/assembled `Encodable` premises, and supplies the coherent F20 context root. The stateless-path header derives it from the same bytes, so for canonical encodings the comparison is [I] a tautology. [C, once the required provider/consumer and EthCodec round-trip laws exist]
- **Arithmetic safety.** Each lemma discharges an EELS `-` that would raise:
  - `updateSenderState` never underflows after `checkTransaction` succeeds, since `maxGasFee ≥ gas·price + blobFee`;
  - `priorityFee = price − baseFee ≥ 0`;
  - the Q114 base-fee subtraction uses the decrease bound below;
  - Q110 requires `blockGasUsed ≤ env.blockGasLimit`,
    `blockStateGasUsed ≤ env.blockGasLimit` and
    `blobGasUsed.toNat ≤ blobMaximum.toNat` at the actual R-CT call.
    Initialization and each counter transition must establish these
    bounds. The B8 schedule adapter supplies the selected U64 maximum.
    These caller proofs remain open.
  
  Each is [T]: it justifies computing with `Nat` truncated subtraction where EELS would raise.
- **Header gas limit (Q103).** Let `factor = costs.limitAdjustmentFactor`
  and `delta = parentGasLimit / factor`. For `0 < factor`, the whole Bool
  is true exactly when `parentGasLimit − delta < gasLimit`,
  `gasLimit < parentGasLimit + delta` and `costs.limitMinimum ≤ gasLimit`.
  The source tests the upper bound, lower bound and minimum in that order
  (`fork.py:1147–1155`).
  The private `checkGasLimit_eq_decide` proves equality with the decision
  of this conjunction. The quotient is at most the parent limit
  (`Nat.div_le_self`), which justifies the source subtraction. A parent below
  the factor has `delta = 0` and admits no child. The private
  `checkGasLimit_congr` proves equality of the whole Bool for two schedules with
  the same factor and minimum, each with its own positivity proof. The helper
  admits every minimum and both arbitrary Nat limits. [R][T]
- **Base-fee division (Q114).** The supplied helper takes four local
  proofs. The branch requirements and the decrease bound appear below.
  A passing limit gives `factor ≤ parentGasLimit`. Together with positive
  elasticity at most the factor, this implies a positive target. EthFork
  owns the Amsterdam values. The actual header caller must transport the
  reached premises. [T]
- **Registered static admission (R-CT steps 1–3).** The private
  `beginTransactionAdmission_eq` gives the complete recovery and static
  admission action. The supplied recovery consumes the chain-ID equation
  from R-PT. A reached recovery error ends the action. The next check is
  `validateTransaction`, whose rejection carries the current transaction
  index. `finishStaticAdmission_ok` identifies the recovered sender and
  `TxState.new` on the original block. The returned `AcceptedIntrinsic`
  carries the exact static validation result. EELS
  `src/ethereum/forks/amsterdam/fork.py:538–540`. [R][T]
- **Capacity and first sender read (Q110).** Successful blob admission
  bounds the count. The caller supplies the two schedule width bounds
  for the count and product. `admittedGasRequests` certifies the exact
  checked U64 conversion and multiplication. The other transaction
  variants request zero blob gas. The private capacity action takes the
  three counter bounds and the selected maximum. Its rejection equation
  returns the exact indexed capacity error. Its success equation reaches
  the first account read and retains the returned account and tracker.
  Successful capacity bounds the prior blob gas plus the checked request
  by the selected U64 maximum. The successful state-threaded read
  returns that request, giving the cumulative blob width used by settlement.
  EELS `src/ethereum/forks/amsterdam/fork.py:542–546`. [R][T]
- **Admission through the first sender read.** Private
  `beginAdmissionThroughCapacity` composes the supplied recovery, static
  admission, capacity check and payer read in that order. Its complete
  action law and the two rejection laws preserve the transaction index.
  The continuation carries the admitted sender and intrinsic certificate,
  checked blob gas, read account and reached tracker. EthBlock §4 records
  the out-of-tree controls. EELS
  `src/ethereum/forks/amsterdam/fork.py:538–546` at `59c1473d`. [R][T]
- **Payer pricing after the reached read.** `priceAndCheckPayer` selects
  the effective execution price and derives the maximum fee. For a blob
  transaction with a nonempty hash list it checks the blob fee cap
  against the blob gas price and adds the capped fee request to the
  maximum. The private `maximumFeeWithBlob` law equates the complete
  result with the exact Taylor comparison. The out-of-tree controls cover
  equality, admission above the quote, indexed rejection, a maximum-width
  quote input, and the empty-list skip with a zero divisor. The debit
  still uses the exact price. The payer check then checks the nonce and
  requires the balance to cover the maximum and value. The positive
  blob divisor premise applies when a blob transaction has a nonempty
  hash list. `beginAdmissionThroughPricing`
  returns any earlier static admission, capacity or payer-read error
  unchanged, or runs those checks before handing back the reached
  account, tracker and fees. The reached payer-code check and debit
  remain separate. EELS `src/ethereum/forks/amsterdam/fork.py:546–570`
  at `59c1473d`. [R][T]
- **Payer code and environment after admission.** `checkPayerCode`
  passes through the reached provider error. It checks the reserved
  empty hash and the delegation designator before environment
  construction. `allocateAdmittedTransaction` supplies the two
  gas-allocation bounds from static admission. The environment
  builder prepares the access sets and paid writes. If the transaction
  creates a contract, it first queries the address from the payer
  nonce. All variants then query the exact signed transaction wire.
  `checkRegisteredTransaction` selects `recoverAdmittedSender` with the
  registered ordinal and preserves the tracker from the admitted reads.
  For fixed remaining inputs and valid local bounds,
  `checkAdmittedTransaction_eq_of_capacity` gives equality of the complete
  action when the execution, state and blob gas counters are equal. The
  law covers the reached rejection or the exact environment, paid set and
  tracker returned before the debit. EELS
  `src/ethereum/forks/amsterdam/fork.py:571–624` at `59c1473d`. [R][T]
- **Upfront payer debit.** `prepareRegisteredDebitId` selects the exact
  registered counters and the admitted payer. The Id reread preserves the
  reached account and tracker. The pricing certificate and equality of the
  admitted and reread balances justify both subtractions and preserve the
  resulting balance through conversion to U256. A reread fault stops before
  the nonce and balance writes. A successful reread increments the nonce
  first, then deducts gas at the effective price plus the actual blob fee.
  EELS `src/ethereum/forks/amsterdam/fork.py:947–962,1051–1053` at
  `59c1473d`. [R][T]
- **Funded transaction continuation.** The private environment certificate
  records the actual gas limit, effective price, calldata floor and reservoir.
  `fundAfterPayerChecks` runs the existing environment action before
  invoking the caller’s certified payer reread. On success it carries the
  reached tracker, initial paid writes, original payer balance and checked
  blob gas. The execution debit fits that balance, the effective price
  covers the base fee, and the calldata floor fits the gas limit. Both
  ordinary erasure equations preserve the complete monadic action.
  Under concrete pure Keccak, `buildCertifiedTransactionEnvironment_pure`
  proves that environment construction leaves the outer state untouched.
  Given the actual certified reread result and reached state,
  `fundAfterPayerChecks_of_reached_read` equates the complete funding reply
  and final state with funding from that state using the same reread
  reply. EELS `src/ethereum/forks/amsterdam/fork.py:577–624,947–962` at
  `59c1473d`. [R][T]
- **Checked execution and settlement handoff.** The private indexed adapter
  gives the supplied preparation worker the registered transaction and its
  chain-ID admission equation. Preparation failure stops before execution.
  The checked executor starts from the funded tracker and the reached
  preparation state. An internal error stays in the outer channel and a
  typed runner fault becomes a Block error. Both retain the reached state.
  A runner result passes its output and world tracker to indexed settlement
  at that state. The caller supplies local bounds for the reached refund,
  returned gas, positive state usage, blob counter and receipt encoding.
  `executeReachedRegistered_internalError_iff` characterizes an outer
  internal error by the actual funded runner returning the same error and
  reached state. `settleReachedRegistered_lawfulTyped` identifies settlement
  as the outer success projection of a typed action in the same lawful monad.
  That action includes the fees, receipt, ordered clearing and BAL update.
  `settleReachedRegistered_returnsTyped` specializes the law to a reached
  `StateM` execution.
  Installation of the production executor and proofs of its reached bounds
  remain open. EELS `src/ethereum/forks/amsterdam/fork.py:1055–1093` at
  `59c1473d`. [R][T]
- **Order.** `validateHeader` returns the error of the first failing check in R-VH order, and similarly for R-VT, R-CT and R-EB. State these as equations that unfold one check at a time. The private R-PT entry supplies the BAL index and dense trie value before chain-ID admission, and its whole-result equation gives the first chain-ID failure. The production continuation to R-CT and order through settlement remain open. [R]
- **Registered sender recovery.** The private whole-action equation checks
  `r`, low `s` and parity in order. The protected legacy chain follows from
  the reached admission proof. The selected signing action runs once, then
  the curve recovery runs on its digest. Success hashes the complete
  unprefixed 64-byte key and keeps the address suffix. The registered
  entry maps signature failure at the reached index. General source
  agreement retains signing-encoding, oracle and curve premises. The
  transaction-only domain and witness caller installation remain open. [C][R][T]
- **Seam.** `executeBlock cfg consts b ps ctx` depends on `ps` only through the `PreState m` operations. At `m := Id`, a **successful witness execution** over `ps` is simulated by a progressive full backend of σ, assuming `Models ps σ`, code authenticity, reachable caller invariants, and agreement on every successful answer; the post-state root agrees or yields a named hash collision. This is the directional block-level agreement obligation for EthSecurity (COMPOSITION §5), not equality of success and failure for arbitrary `Models` providers. [R][S] The oracle coupling at generic `m` is open (D5).
- **Constants lifetime (F20).** Private block admission passes the supplied record to `BlockState.new`. The standalone wrapper's acquisition and provider-factory order law, and the law that context consumers read the stored fields (including under synthetic constants that differ from the Id literals), are unimplemented. Generic oracle and backend coupling remains D5/X7. [R]
- **Determinism and totality.** Every function here is total. The only recursion is structural over the transaction, withdrawal, log and BAL arrays, apart from the runner calls, whose totality is `EthVmRunner`'s obligation (O11). [T]
- **Conservation** (generic, a hypothesis on `cfg`; discharged for Amsterdam in `EthFork`): the sum of balance changes over sender, coinbase and burn in one transaction is 0 when the frame's value transfers are counted. [C] The strategy is open (Gaps).

### Intrinsic gas calculation (Q111)

The helper returns both Nat costs as an ordinary value under the
existing `Monad m` binder for `BlockConfig m`. The private ordinary
access-fold equality proves both occurrence sums. The following
equation is the sole public law.

```lean
theorem calculateIntrinsicCost_eq {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (sender : Address) :
    calculateIntrinsicCost cfg tx sender =
      let fields : Option Address × U256 × Bytes × Array Access × Nat :=
        match tx with
        | .legacy t => (t.to, t.value, t.data, #[], 0)
        | .accessList t => (t.to, t.value, t.data, t.accessList, 0)
        | .feeMarket t => (t.to, t.value, t.data, t.accessList, 0)
        | .blob t => (some t.to, t.value, t.data, t.accessList, 0)
        | .setCode t => (some t.to, t.value, t.data, t.accessList, t.authorizations.size)
      let (to, value, data, accesses, authorizationCount) := fields
      let gas := cfg.gas
      let base := gas.txBase + (match to with
        | none => gas.createAccess
        | some destination =>
          if destination = sender then 0
          else gas.coldAccountAccess + (if value = U256.zero then 0 else gas.txValueCost))
      let init := if to.isNone then initCodeCost cfg.runnerEnv.vm data.size else 0
      let dataCost := countTokensInData data.toByteArray * gas.txDataTokenStandard
      let accessCost := (accesses.toList.map (fun entry =>
        gas.txAccessListAddress + entry.slots.size * gas.txAccessListStorageKey)).sum
      let accessTokens := (accesses.toList.map (fun entry =>
        cfg.tx.accessListAddressFloorTokens +
          entry.slots.size * cfg.tx.accessListStorageKeyFloorTokens)).sum
      let accessData := accessTokens * gas.txDataTokenFloor
      let authCost := gas.executionPerAuthBaseCost * authorizationCount
      { execution := base + init + dataCost + accessCost + accessData + authCost
        calldataFloor := base + data.size * gas.txDataTokenStandard * gas.txDataTokenFloor + accessData }
```

Source correspondence uses the same selected values and the typed raw
inputs in §2.3. Sender recovery, R-VT admission, capacity checks and the
top-frame charges have their own contracts.

### Static transaction admission (Q113)

The complete result equation specifies the preliminary guards, the single
Q111 pricing result and the four final comparisons. The proof equates
the packed blob version test with the head predicate below on every
`VersionedHash`. The two laws use the existing `Monad m` binder for
`BlockConfig m`.

```lean
theorem validateTransaction_eq {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (sender : Address) :
    validateTransaction cfg tx sender = (
      let common : Nat → Option Address → Nat → Nat → Except TxError Unit :=
        fun nonce to size gas => do
          if 2^64 - 1 ≤ nonce then throw .nonceOverflow
          if to.isNone && decide (cfg.limits.maxInitCodeSize < size) then throw .initCodeTooLarge
          if cfg.gas.txMaxTotalGasLimit < gas then throw .transactionGasLimitExceeded
      let compareFees : Nat → Nat → Except TxError Unit := fun priority fee => do
        if fee < priority then throw .priorityFeeGreaterThanMaxFee
      let checkBlobs : Array VersionedHash → Except TxError Unit := fun hashes => do
        if hashes.size = 0 then throw .noBlobData
        if cfg.tx.blobCountLimit < hashes.size then throw .blobCountExceeded
        if !hashes.toList.all (fun hash => hash.toBytes.toList.head? == some 0x01) then
          throw .invalidBlobVersionedHash
      let checked : Except TxError Unit := match tx with
        | .legacy t => common t.nonce.toNat t.to t.data.size t.gas
        | .accessList t => common t.nonce.toNat t.to t.data.size t.gas
        | .feeMarket t => do
          common t.nonce.toNat t.to t.data.size t.gas
          compareFees t.maxPriorityFeePerGas t.maxFeePerGas
        | .blob t => do
          common t.nonce.toNat (some t.to) t.data.size t.gas
          compareFees t.maxPriorityFeePerGas t.maxFeePerGas
          checkBlobs t.blobVersionedHashes
        | .setCode t => do
          common t.nonce.toNat (some t.to) t.data.size t.gas
          compareFees t.maxPriorityFeePerGas t.maxFeePerGas
          if t.authorizations.size = 0 then throw .emptyAuthorizationList
      let gas := match tx with
        | .legacy t => t.gas
        | .accessList t => t.gas
        | .feeMarket t => t.gas
        | .blob t => t.gas
        | .setCode t => t.gas
      do
        checked
        let cost := calculateIntrinsicCost cfg tx sender
        if gas < cost.execution then .error (.insufficientTransactionGas 0)
        else if gas < cost.calldataFloor then .error (.insufficientTransactionGas 1)
        else if cfg.gas.txMaxGasLimit < cost.execution then .error (.insufficientTransactionGas 2)
        else if cfg.gas.txMaxGasLimit < cost.calldataFloor then .error (.insufficientTransactionGas 3)
        else .ok cost)
```

The success law gives the exact computed result and four local bounds under
one successful call.

```lean
theorem validateTransaction_ok_bounds {m : Type → Type} [Monad m]
    (cfg : BlockConfig m) (tx : Transaction) (sender : Address) (cost : IntrinsicGasCost) :
    let gas := match tx with
      | .legacy t => t.gas
      | .accessList t => t.gas
      | .feeMarket t => t.gas
      | .blob t => t.gas
      | .setCode t => t.gas
    validateTransaction cfg tx sender = .ok cost →
      calculateIntrinsicCost cfg tx sender = cost ∧
        cost.execution ≤ gas ∧ cost.calldataFloor ≤ gas ∧
        cost.execution ≤ cfg.gas.txMaxGasLimit ∧ cost.calldataFloor ≤ cfg.gas.txMaxGasLimit
```

Use the execution-versus-transaction and execution-versus-cap bounds
for R-CT allocation (Q65). The existing settlement helper takes
floor-versus-transaction (Q66). Floor-versus-cap records the fourth
R-VT check and is available for later execution-dimension accounting.

### Base-fee calculation (Q114)

The private complete equation follows the branches below. A private
congruence equation states dependence on the four selected fields,
and the private decrease bound gives the safe subtraction.

The Lean equation and pinned source compute the target from the parent
limit and elasticity before the Q103 gas-limit check. The generated C
evaluates the pure target division on the Q103 success branch.
Unconditional elasticity positivity makes the division safe on the
approved domain. If the check is false, return `.error (.header .gasLimit)`.
Otherwise compare `parentUsage` to `target` in this order.

1. For equal usage, return `.ok parentFee`.
2. Above target, let `difference := parentUsage - target` and
   `change := (parentFee * difference / target) / params.baseFeeMaxChangeDenominator`.
   Return `.ok (parentFee + max change 1)`.
3. Below target, let `difference := target - parentUsage` and use the
   same left-associated divisions for `change`. Return
   `.ok (parentFee - change)`.

The interface requires the elasticity and Q103 factor proofs for every
call. After a successful limit check, the above-target
branch needs its local target-positivity proof. Strictly below target,
`parentUsage < target` gives target positivity. The unequal-usage proof
gives a positive fee-change denominator for both branches.
A rejected limit or equal usage leaves the later divisions unused.

In the decrease branch, `difference ≤ target`, so
`parentFee * difference / target ≤ parentFee` by monotonic natural
division and positive target. Dividing by the positive denominator
gives `change ≤ parentFee / params.baseFeeMaxChangeDenominator ≤ parentFee`.
This establishes that the final subtraction matches EELS `Uint`
subtraction. The inputs and intermediate products are unbounded naturals.
Only the four selected provider fields affect the result. For Amsterdam,
the Q103 success implies a positive adjustment quotient. The selected
elasticity 2 fits the adjustment factor 1024, which gives a positive
target on the accepted above-target branch. Actual header caller
transport remains open. EELS
`src/ethereum/forks/amsterdam/fork.py:387–421,1147–1155`.

### Informal correctness argument

**Claim.** The ordered block pipeline reproduces validation, transaction/system execution, receipts, requests, BAL and final commitments, provided the runner/backend contracts and error adapters hold.

**Premises.** Exact record schemas and check order; well-formed fork configuration; runner fuel sufficiency; reachable state invariants; backend successful-answer/root agreement and data availability; checked arithmetic rather than silently widened reference values.

**Argument.** Induct over pipeline stages and then over transactions, maintaining the accumulated diff, gas counters, receipt sequence and BAL builder relation. The R-PT chain-ID guard supplies the reachable legacy recovery domain. Use R-SIG and R-SENDER with signing-hash and curve-adapter agreement to obtain the sender for R-CT. Admission establishes sender balance/nonce and intrinsic-gas premises before execution. Settlement updates fees and receipts using the runner's distinction between success, revert and halt. Update BAL from the unmerged transaction and block views before incorporation: first-index pre-values remain fixed, balance/code keep the last change and nonce the maximum. Ordered dense trie inputs reproduce index-keyed transaction/receipt/withdrawal roots. System calls omit user gas counters; unchecked calls ignore FrameError but propagate backend faults and InternalError. Finish by computing requests and asking the backend for the ordered diff root, then perform the reference's commitment checks.

**Open obligations.** Instantiate every schema, arithmetic failure and ordered adapter; prove BAL read side effects and index bounds; establish backend-parametric trace simulation. Success against an unanchored supplied parent is not a statement of accepted-chain validity.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Depends on:** `EthVmRunner`, `EthCodec`, `EthCommit`
- **Used by:** `EthFork` (instantiation), then `EthStateless` and `EthConformance` through it. `EthConformance` also instantiates `stateTransition` with `EthStateFull`.
- **Seams consumed.**
  - `PreState m` and `ModelsLookups` (EthState, D9; stated at `PreState Id`), assumed and not checked: every `PreState` passed in satisfies `Models` for the property statements, while execution works for any `PreState m`.
  - `HashConsts` (EthBase) and `HashConsts.query`, `KeccakQuery` with its `ExceptT`/`StateT` lifts (EthHash).
  - `CheckedT`, `runVmChecked` (EthVmRunner, F14).
  - `BlockState`/`TxState` operations and observers from `EthState`: `getAccount`, `getCode`, `incrementNonce`, `setAccountBalance`, `createEther`, `clearAccountPreservingBalance`, `incorporateTxIntoBlock`, `extractBlockDiff`.
  - `processTopLevel`, `TransactionEnvironment`, `BlockEnvironment`, `LogRope`, `settleTransactionGas`, `allocateEvmGas`, the blob-gas helpers and `isValidDelegation` from `EthVmCore`/`EthVmRunner`/instructions. `BlockOutput` belongs to `EthBlock` (D27).
  - `secp256k1Recover` through `EthVmRunner`'s transitive closure (`EthCurve`).
  - EthCommit's existing `root`/`mathRoot` over the safe typed/prepared dense maps (§5, Q53), with caller context empty root and lawful byte keys; EthBlock supplies its concrete validity/encoding bridges. RLP from `EthCodec`; keccak (`KeccakQuery`) and SHA-256 from `EthHash`.
- **Dependency inversion (required).** EELS's `incorporate_tx_into_block` (`state_tracker.py:823–828`, G3) calls `update_builder_from_tx`, but `EthState` must not see the BAL. The spec therefore splits it:
  1. `EthBlock` calls `updateBuilderFromTx` **first**, using the unmerged block view (Q118).
  2. On success it passes the returned transaction state to `EthState.incorporateTxIntoBlock`.

  The private unchecked system action uses the pure Q119
  `ofBalUpdateError` adapter on a reached update failure. The other caller
  wiring and CONTRACT O13 classification remain open.
  
  EthState §§3/7.2 supplies the read-only `preTxAccount` and `preTxStorage`
  actions, and its §3 supplies the block-level read-set observers for
  `buildBlockAccessList`. R-BAL specifies when the index-start memo layer
  must capture each pre-value. EthState §7.5 supplies the State incorporation
  stage. G3 still requires the whole-action law for the paired update and
  incorporation.
- **Precompile table.** The runner needs the table (`vm/interpreter.py:167, 432` also uses its key set to warm addresses), and `EthBlock` may not import `EthPrecompiles`. It is therefore a field of `BlockConfig`, filled by `EthFork`.
- **Guaranteed to callers.** On `.ok (.ok diff)`, the header's commitments equal the recomputed ones; `diff` is the block diff whose root is `header.stateRoot`, via `ModelsRoot`.

## 9. Open decisions

- **D3** (accepted): Amsterdam only. `PrevHeader` is the one bpo5 artefact, and exists because parents may be pre-fork.
- Q141 selects the two named typed header dictionaries and raw graph laws in
  §§3, 5 and 7. EthStateless R4 owns the witness-header caller.
- **D8**: `WitnessError` is carried as `BlockError.witness`, kept separate from invalidity inside the spec, although the output collapses them.
- **D5** (provisional, broad): every keccak goes through `KeccakQuery`; signatures are monad-parametric; the keccak-derived constants (`emptyOmmerHash` here) are `HashConsts`.
- **D14** (accepted): the constructors in §5 refine O4–O7; the reachable deterministic Python runtime faults are CONTRACT O13 members with named constructors (§2.12). Error types are frozen once this module's entries in the failure ledger (maintained outside this repository) close (DECISIONS B14); several implicit sites are still unresolved.
- **D2**: BAL sorting requires `compare` on `Address` to be big-endian lexicographic, and `U256` to be numeric.
- **D22/D23/D24/D25**: persistence of `BlockState`, observation sets outside the snapshot, logs as a rope, and model-based BAL laws.
- **D13/D17**: `processTopLevel` is consumed only through the runner.
- **D18** (accepted): no debt entry needed yet.
- **D26/D27** (accepted): sender and authority recovery reach `EthCurve` through `EthVmRunner`; `Log` is in `EthVmCore`, `BlockOutput` here.
- Parameter values: resolved, DECISIONS B8 (Q1): types here, values in `EthFork`.
- Named runtime-fault constructors: resolved, DECISIONS B14 (Q2) and CONTRACT O13: named constructors, no `runtimeFault` catch-all.
- Blob-price feasibility: tracked as DISC-002 (Q3).
- Q53: typed root input/default/validity and key contracts follow R-TRIE/§5. Q125 selects the two optional transaction and receipt interpretations.
  Q97 supplies the withdrawal byte dictionary. Q125 supplies the transaction
  and receipt trie-value dictionaries. Dense-map composition remains open.
- Q96 owns the raw block access list representation in §5. Q98 owns the forward
  RLP interface in §§3–5. Q101 selects the item-price input and local
  positivity proof for the gas-limit validator (§§5 and 7).
- Q99 owns the disposition on the visibility of the embedded receipt log model. The supplied model is in §§3, 5 and 7.
- Q103 owns the disposition on the local domain and carrier of `checkGasLimit`.
  Sections 5 and 7 give its interface and private checks.
- Q104 owns the decoded transaction payload and sequence choices in §5.
- Q112 selects explicit U32 index arguments for the raw BAL builder
  mutations in §§2.11, 5 and 7.
- Q106 settles where effective-price failures acquire a transaction index.
  Sections 2.12, 5 and 7 give the caller mapping, local interface and law.
- Q110 settles the Core capacity helper's domain and inputs. R-CT owns
  the bound proofs, selected maximum and indexed error mapping.
- Q111 selects the complete public equation for raw intrinsic pricing.
  Sections 2.3, 5 and 7 give its inputs and both results.
- Q114 selects local division proofs and the two provider records for
  base-fee calculation. Sections 5 and 7 give the exact interface and result.
- Q118 selects the updater-local error and raw recorded-order replay.
  Sections 2.11, 5 and 7 own the standalone component contract.
- Q119 selects the direct Block diagnostic and the pure adapter in
  §§2.12, 5 and 7.

## 10. Gaps

- **BAL incorporation error routing (Q119).** The direct diagnostic and
  pure adapter are supplied (§§2.12, 3–5 and 7). The system, transaction
  and withdrawal callers still need to propagate the mapped error.
  Producer nonce reachability, CONTRACT O13 classification and the
  R25/G3 caller composition remain open.

- **Authorization creation caller (Q121).** Prove the existing recipient
  and authorization projections give call mode on the reached branch.
  Verify the generic fault route when wiring the raw runner (§7).

- **Effective gas price (Q106).** The local error, helper and complete law
  are supplied (§§3–5 and 7). The indexed caller mapping and inclusion-order
  proof remain open (§§2.5 and 2.12).

- **Block gas capacity (Q110).** The private R-CT action takes the
  selected U64 blob maximum (B8) and checks capacity after calculating
  the blob request and before the sender read. It maps rejection at the
  transaction index (§§2.5 and 2.12). The successful state-threaded read
  supplies the cumulative blob width (§7). Derive the three counter
  bounds at each reached registered entry and carry the admitted blob
  amount through funding to indexed settlement.
- **Static transaction admission (Q113).** The ordered R-VT operation,
  complete result law, conditional local success law and pinned controls
  are supplied (§§2.4, 3, 4 and 7). Transport of the bounds to R-CT
  allocation and settlement, actual inclusion and guest integration
  remain open.

- **Intrinsic gas (Q111).** The raw result carrier, standalone helper,
  sole complete public law and focused pinned comparisons are supplied
  (§§3–5 and 7). Sender recovery, inclusion and capacity caller wiring,
  runner inputs, source-host resource correspondence, settlement and
  guest composition remain open.
- **Header gas limit and base fee (Q103, Q114).** The standalone Bool
  check, base-fee helper, private equations and focused controls are
  supplied (§§3–5 and 7). The private header validator transports the four
  local premises and uses the reached gas-limit and base-fee results.
  The private admission call takes `ExcessBlobGasDivisors` and
  `HeaderBaseFeeDivisors` from its caller. The Amsterdam proof construction,
  environment assembly and a public configuration contract remain open.

- **Maximum execution gas fee (R-CT).** The standalone product and its private
  checks are supplied (§§3–5 and 7). The inclusion caller must integrate the
  execution fee and effective gas-price helpers, add the blob surcharge and
  preserve the surrounding failure order.

- **Transaction nonce (R-CT).** The standalone comparison and its private
  checks are supplied (§§3–5 and 7). The Block caller still needs to integrate
  the supplied `State.getAccount` and `State.incrementNonce` actions.
  Ordered inclusion and reachability remain open.

- **Raw transactions.** Q104 supplies the five raw records, decoded sum and
  outer entry sum with private facade clients and complete finite source
  comparisons (§§3–5 and 7). The raw access entry and the transaction
  collections, standalone access-list classifier, envelope codecs and R-HASH operations are supplied.
  Q125 supplies the transaction trie-value dictionary. Decoder caller routing,
  sender recovery, inclusion checks, state access conversion, dense Q53
  placement and source agreement remain open.

- **Raw block.** The four-field R-BLK carrier and private facade clients are
  supplied (§§3–5 and 7). The private `prepareBlockEntry` validates the
  header and rejects ommers. The receipt-certified body entry can supply the
  empty receipt provenance and initial cumulative gas proof. The production
  body, transport of these proofs through it, block codecs, Q53 root inputs
  and guest integration remain open.

- **Block chain history.** The raw carrier and recent hash action are
  supplied (§§3–7). Full-state transition wiring, history maintenance
  and ancestor authentication remain open.

- **Raw chain context.** The three-field carrier and its private field
  checks are supplied (§§3–5 and 7). The private R-EB composition uses
  this context for its supplied body. The production body and the
  EthStateless authenticated-history caller remain open.

- **Block access list:** the six raw records, outer array alias, six forward
  RLP models, typed hash and standalone Q101 gas-limit validator are supplied
  with private proofs and facade controls (§§3–5 and 7). The outer route uses
  the ordered List instance. General source correspondence retains assembled
  Q47, the source typed-dispatch, conversion and host premises, and the concrete
  Keccak interpretation for the hash. The BAL builder, empty initializer and
  standalone index update are supplied (§§3–5 and 7). The ten raw Q112 mutations
  and private finite-map equations are supplied (§§2.11 and 3–7). Both
  materialization operations supply ordered output and account-local read/write
  disjointness. Q118 supplies the standalone updater and first-use memos
  (§§2.11 and 3–8). First-write and nonce reachability, caller error mapping,
  CONTRACT O13 classification and R25/G3 caller composition remain open.
  Typed BAL decoding and access-index accounting remain open. R-AB still needs to supply the selected positive price and its
  proof and connect validation to the actual body sequence (§2.8).
  Block and guest composition remain open.

- **Withdrawal trie bytes:** the Q97 dictionary and its two local laws are
  supplied (§§3–5). Dense ordinal-map construction and its `PrepareSafe` proof,
  root composition, and full source equality, Q47, F20 and host correspondence
  at the block consumer remain open. The dictionary introduces no fixture,
  execution, resource or readiness result.

- **Receipts:** The R-RCPT carriers, forward RLP model, envelope codecs and
  standalone R-PT production are supplied (§§3–5 and 7). The R-PT call,
  Q53 receipt trie inputs and request integration remain open. The required
  decode path in R-RCPT consumes produced receipts. Section 7 distinguishes
  raw Lean rejection from pinned source agreement on those inputs.

- **Raw block output and accumulator:** the ten-field output record and
  three-component product are supplied with private facade clients
  (§§3–5 and 7). Source initialization, receipt integration, ordinal keys
  and dense root-input composition (Q53), accumulation and runner
  integration remain open.

- **Raw withdrawal:** the R-BLK four-field carrier and private complete facade
  proofs/interpreted controls, the forward RLP reference instance and the actual
  certified SSZ dictionary are supplied (§3–§5/§7). Supplementary RLP model/domain/
  wire/size clients and SSZ support/layout clients remain private. Raw/guest
  decoding, root laws, the `processWithdrawals` caller and Q53 withdrawal
  root-input composition remain unimplemented. Typed source-view
  scope supplies no arbitrary Python/coercion/cache/host or source-runtime result.
  Execution, resource/C1–C4, security and readiness gates remain open.

- **Nominal header errors.** The private fixed-Amsterdam validator supplies
  the predicates, order and header arithmetic (§§3–4 and 7). The private
  admission call preserves the reached error. Routing into guest outcomes
  remains open.

- **Raw headers:** R-HDR storage and the nine common parent projections are supplied
  with private complete arbitrary clients and finite native/interpreted/source
  observations (§3–§5/§7). The three forward RLP models, private complete
  wire/size/domain clients and 133 interpreted mathematical controls are supplied
  there. The existing header lane supplies bounded native and interpreted
  forward-wire comparisons for six source-admitted typed inputs (§4). The
  history observer supplies the latest-history-header hash. The two Q141 named
  typed readers and exact raw graph laws are supplied (§§3, 5 and 7). Their
  focused controls are out of tree (§4). EthStateless R4 supplies ordered
  previous-fork fallback. The private R-VH `validateHeader` supplies header
  validation and parent-hash authentication inside private `prepareBlockEntry`.
  The public block and guest callers remain open. General source and host
  correspondence, execution, resource and readiness also remain open.

- **Implemented bounded scope:** `countTokensInData`, `extractDepositData`, `computeRequestsHash` and `logsBloom`, with their complete all-finite result/action laws, extraction success-size law and lawful Bloom empty/sequential-append laws, are supplied (§3/§5/§7). Their 266-case, 142-case, 298-case and 20-case complete native/source observations supply finite coupling only. Bloom observations retain all 85 ordered query occurrences of its 20-case catalogue; the operation requires no oracle law or `LawfulMonad`, while the action laws use lawful sequencing. Its independent single-log test attribution repair is owned by §4. Actual receipt/block integration, generic oracle coupling, compiled ownership and all C1–C4 claims remain open. The request commitment retains each inner and outer Q46 bound for source/FIPS agreement, host/API/native premises, separate streaming/materialized-storage limits and no cryptographic binding claim. Original fixture literal provenance adds no fixture/EVM execution claim. Source/runtime authentication, intermediate allocation and host-resource guarantees, BlockError/request collection integration, composed intrinsic gas/floor and the remaining block pipeline remain open. No readiness or resource gate closes.

- **Checked control handoff.** §§3–5 and 7 supply the nominal block
  errors, the two explicit adapters and the F14 `BlockM` alias.
  Transaction decoder caller routing, actual use of the adapters with `runVmChecked`,
  internal-error propagation through system calls and block execution,
  and guest outcome classification remain open. The F11 producer proof
  and G2–G7 remain open.

- **Configuration and precompile table handoff (F8 and Q83):** §§3–5 and 7
  supply the raw Block configuration and its exact runner projection
  under `Monad`. Selected Fork assembly, the installed table and its
  producer proofs, composed call routing, wiring the local Q138 precompile
  adapter (EthVmRunner R-LOOP-3 and §7) into the checked caller and
  settlement remain open.

- **F8 request configuration migration.** The two raw BlockConfig fields and
  RequestTags record are supplied with constructor, projection, copy and
  runner-configuration controls (§§3–5 and 7). EthFork supplies the selected
  values. The ordered R-RQ action with its deposit-error and success laws
  is supplied (§§2.10 and 7). The complete body, which must supply the actual
  runner and receipt certificate, remains open.

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Block parameters:** the raw three-field `BlockParams` is supplied (§3), with all five R-F1 source quantities owned by EthFork. Actual block-size and header consumers, selected Fork configuration, coherence and index adequacy remain open.
- **System addresses and budgets:** the raw ten-field `SystemAddrs` and
  the private checked and unchecked actions with a supplied runner are
  available (§§3–4 and 7). Actual runner binding, use of the supplied F8
  projection at the user transaction runner entry and construction/source
  coherence remain open. The private request action uses the checked system
  action with the supplied runner. Controls must vary the
  supplied address independently of the F20 topic through user and
  unchecked/checked system paths.
- **Transaction parameters:** the raw three-field `TxParams` is supplied (§3); the Q111 helper reads the two access floor-token fields. Admission callers, selected Fork configuration and coherence and blob-budget premises remain open.
- **F20 implementation/refinement:** acquire and thread the F20 record, prove constructor/context preservation and wrapper effect order, and establish backend coherence. DECISIONS §6 records the design; these production obligations remain open.
- **Typed root consumers (Q53):** Q97 supplies the already-RLP withdrawal
  dictionary (§§3–5). Q125 supplies both named transaction and
  receipt dictionaries and all four §5 laws. Private clients check
  producer nonemptiness and the complete transaction hash action.
  Transport the producer bounds at the actual dense-array calls.
  RLP ordinal key preparation and dense-array/prepared-map equality remain
  open. The consumers
  still need stored-value validity, lawful byte keys, default-None semantics,
  the caller-context empty root and §4's exact-byte and public-client validation.
  The source-schema, assembled `Encodable`, equality, F20 and host premises
  remain in force.
- **Fork activation is not checked** (CONTRACT §5). `executeBlock` never compares the timestamp with an activation time; blocks are executed as Amsterdam unconditionally. This is an explicit exclusion that follows the reference, and the L1 consumer supplies activation outside this guest.
- **Slot number** (EIP-7843) is not validated against the parent or any rule in `validateHeader`. It is only passed to the environment. The same is true of `prevRandao`, `parentBeaconBlockRoot` and an upper bound on the timestamp. This follows the reference; whether it is intended is unconfirmed upstream.
- **Adversarial `excessBlobGas`, feasibility.** DISC-002 records the
  reference's growth for an unanchored parent. The private header validator
  evaluates the bounded Taylor quote for its strict comparison (§7). The
  complete-result law covers both below-cap and saturated quotes. A resource
  bound for arbitrary supplied tariffs and the reached guest resource
  classification remain open (O12).
- **O13 overflow sites** (evidence from the pinned EELS; sites shared with `EthState` and `EthVmCore`). The legacy-`v` `U64` overflow in `chainId` (`transactions.py:873`) is witnessed by a probe input. Out-of-tree raw-header probes exercise the parent-header `U64` overflows in `calculate_excess_blob_gas` (`vm/gas.py:916, 930`) for both parent variants. The `U256` balance overflow in `createEther`/`moveEther` (`state_tracker.py:644, 668`: a balance near 2²⁵⁶ plus a fee refund, coinbase fee or withdrawal) is argued reachable. All map to `(root, false, …)` through named constructors (§2.12).
- **Negative refund counter.** `U256(gas_meter.refund_counter)` (`vm/interpreter.py`, G4) raises if the counter is negative: the cast at `:279` is proved unreachable; the one at `:312` is unresolved. `negativeRefund` is reserved for it.
- **EEST exception labels.** Mapping `blockchain_tests` `expectException` strings to constructors (for example the legacy `gasPrice < baseFee`, which EELS raises as `InvalidBlock`, and `txDecode`) is warning-only; validity is decisive (DECISIONS Q9).
- **`TransactionTypeContractCreationError`** is believed unreachable after RLP decoding [I]. It needs an EthCodec lemma (`Address` cannot decode from the empty string).
- **Deposit receipt scan (Q144).** The produced-value predicate,
  configured parser and complete result law for the supplied ordered
  receipt witness are supplied (§§5 and 7). The private body transports the
  certificate from the supplied R-PT action to the request parser. The
  actual R-PT producer still needs to supply that certificate.
- **Certified body composition** (R-AB) binds the two ordered unchecked
  system operations, the lazy transaction scan starting at zero, and the
  withdrawal, request and BAL suffix (§§3–4 and 7). Bind this composition
  to the prepared accumulator at BAL index zero, the production R-PT action
  and the configured checked runner. Standalone and guest integration
  remain open.
- **Withdrawal batch** (R-AB step 5) supplies the private ordered credits,
  complete encoded values, BAL update and incorporation (§§3–4 and 7).
  The private suffix sets `n + 1` at the checked width and attaches the
  encoded array before general-purpose requests and final BAL validation.
  The complete body must supply the scale, the two local bounds, the reached
  receipt certificate and the checked runner.
- **`create_ether` of 0 to the coinbase and origin**: the BAL and state effects of a zero-amount touch depend on `EthState`'s `modify_state` and account-deletion rules, which were not re-read here.
- **The `SYSTEM_ADDRESS` in the BAL**: whether the system caller is recorded as touched depends on G4's `process_top_level` reads. It is not pinned down here and needs a fixture check (`test_block_access_lists_system_call_reads.py` is the likely generator).
- **Reference evidence:** rerun load-bearing historical codec experiments against locked 0.1.6; the review environment now matches the lock, but has not exhaustively validated transaction codecs.
- **Transition fixtures** `for_bpo2toamsterdamattime15k`: `blockchain_tests` over the full-state backend need bpo2 execution for pre-transition blocks, which D3 excludes. They are skipped and counted in the stateful runner until a bpo2 instantiation exists (DECISIONS Q8); only the stateless variants whose executed block is Amsterdam run.
- **The G3 dependency inversion** (§8) uses the read-only BAL views already listed in `EthState` §5. Their completeness for every builder input and the equivalence lemma with EELS's single `incorporate_tx_into_block` remain unproved; expand the views if the BAL implementation exposes a missing observation.
- **Conservation law** (§7): no proof strategy yet; it depends on G4's frame-level value-transfer and SELFDESTRUCT (EIP-8246) contracts.
- **Complexity**: the BAL build cost with `ExtTreeMap` is expected to be O(N log N), but no `Std` cost theorem exists (ARCHITECTURE §5.0). Trie roots are built from scratch per block (EthCommit's cost) and not measured.
- **Not specified here (owned elsewhere)**: EIP-7702 authorization processing (`set_delegation`, G4); settlement internals and the 2-D gas meter (G4); `NewPayloadRequest` → `Block` conversion, `is_valid_block_hash` and versioned-hash checks (G6); account and storage trie roots (G3).
- **Block RLP size (R-EB step 1).** The private size gate and final BAL
  index implication are supplied (§§3–4 and 7). Private block admission
  calls the gate before header validation and uses the accepted size for
  the final index proof. The packed fold materializes one legacy transaction
  wire at a time. Composed cost and host-resource evidence remain open.
- **Checked block composition (R-EB/R-AB).** The private composition
  passes the admitted state and final BAL index proof to a supplied
  body. It checks the reached accumulator only on body success
  (§§3–4 and 7). The private body suffix accepts the final-index proof.
  The indexed receipt scan and body suffix accept a supplied paid processor.
  Install that processor in the checked block composition.
  Source trie and witness-root correspondence, provider coherence and the
  public checked and guest entries remain open.
- **Sender recovery and block execution (P1, O5, X16).** The private R-PT
  entry registers each transaction and supplies the indexed chain-ID
  equation while retaining the reached receipt sequence (§§3–4 and 7).
  The private R-CT entry uses that equation to recover the sender before
  static admission. It then checks capacity and the reached payer's fee,
  nonce, balance and code before it builds the transaction environment.

  The private Id continuation supplies the upfront debit from the admitted
  price and payer reread. The private funded continuation carries the
  actual environment and local settlement facts after a supplied
  certified payer reread. The private checked handoff connects supplied
  preparation and execution to indexed settlement. Installing the witness
  reread and checked executor, and deriving the reached settlement
  bounds, remain open.

  The transaction-only D26 adapter and its diagnostic remain open. For a
  direct `recover_sender` call with `v < 35` outside `{27, 28}`, bad `r`
  or `s` still fails at its own guard. With valid scalars the source raises
  `AssertionError` in normal Python and `OverflowError` from checked
  subtraction with assertions disabled. R-PT 3 excludes these cases and
  rejects a legacy chain ID that overflows U64 before recovery.
  EELS `transactions.py:860–875,892–906` and `fork.py:1044–1051` at
  `59c1473d`.
- **Ancestor tracking (X16).** `apply_body` no longer calls `track_ancestor_access` after the EIP-2935 system call (PR #3657; EthState §10). R-AB gives the current call sequence.
