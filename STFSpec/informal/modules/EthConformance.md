# `EthConformance`: EEST runners, conformance tiers, replayable failures and differential oracles

*Status: informal specification, draft; fixture extraction and authentication supplied; guest runners unimplemented. Date: 2026-12-11. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: interface findings F16, F20 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: P1, P2, P4, D3, D10, D14, D18, D28 · questions: B14, Q7, Q8, Q9.*

**[V]** marks a claim checked against the pinned archive (`fixtures_zkevm.tar.gz`, sha256 `3a1051fb…5b73`, `tests-zkevm@v21.0.6`), the source (read at `e1a316a0` unless marked as at `59c1473d`), or by running EELS on fixture inputs; a claim marked **[V, v21.0.0]** was checked against the previous pin's archive (sha256 `44cfcb54…be1a`) and EELS @e1a316a0 and has not been rechecked (§10). **[I]** marks an inference. EELS `file:line` citations are at `59c1473d` except where marked and those listed in `STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthConformance` makes the golden rule (`CONTRIBUTING.md` §1) executable: it runs the spec against the pinned EEST zkevm corpus and reports, per record, whether `runStatelessGuestChecked statelessInputBytes = .ok statelessOutputBytes` byte for byte. It also runs the ordinary blockchain fixtures through the full-state backend (D10), provides the `core` `#guard` suites for the guest, the host-side codecs needed to build and inspect guest inputs, and the drivers for differential testing and fuzzing against external oracles, which find bugs but never decide behaviour (CONTRACT §6.4). It is the top of the core graph (`ARCHITECTURE.md` §3) and is checked as part of the core (`CONTRIBUTING.md` §4).

## 2. Requirements

**R1. Guest runner (decisive).** For every guest record (R2: a `blocks[i]` entry of `blockchain_tests/**.json` or an `engineNewPayloads[i]` entry of `blockchain_tests_engine/**.json` with fields `statelessInputBytes` and `statelessOutputBytes`), the runner must hex-decode both, call `EthStateless.runStatelessGuestChecked` (never the public projection), and report:
- **pass** iff the result is `.ok out` and `out` equals the expected bytes exactly (43 bytes);
- **mismatch** otherwise, with expected and actual decoded as `StatelessValidationResult` and the spec's `classify` outcome (the O-row and error constructor) for diagnosis;
- **spec bug** on `.error e` (O11; CONTRACT §4): never treated as a guest output, never retried with more fuel.

A mismatch is a failure of the spec (or of the pin), never of the fixture (P2). The runner must not consult `executionWitness` (debug-only, `reference.toml` `debug_only_fields`; guest handbook: "No host manipulation of these bytes is allowed") except to render diagnostics.

**R2. The fixture format consumed** [V, pinned archive]:
- 6,905 JSON files: `blockchain_tests` 3,450, `blockchain_tests_engine` 3,454, `.meta/index.json` 1 (`root_hash 0x6e4a461b…`, `test_count 53815`, forks `Amsterdam` and `BPO2ToAmsterdamAtTime15k`, per-test `fixture_hash`).
- A `blockchain_tests` file maps test ids (`tests/<fork>/<eip>/<file>.py::<test>[fork_…-blockchain_test…]`) to objects with `network`, `genesisBlockHeader`, `genesisRLP`, `pre`, `postState`, `lastblockhash`, `config{network, chainid, blobSchedule}`, `sealEngine`, `_info{hash, fixture-format, filling-transition-tool, …}` and `blocks`.
- A valid block entry has `blockHeader`, `transactions`, `uncleHeaders`, `withdrawals`, `rlp`, `blocknumber`, optionally `receipts`, and (for Amsterdam blocks) `executionWitness{state, codes, headers}`, `statelessInputBytes`, `statelessOutputBytes`, `blockAccessList`. An invalid block entry has `rlp`, `expectException`, optionally `rlp_decoded`, and optionally the three stateless fields (`packages/testing/src/execution_testing/fixtures/blockchain.py:890–971` [V]).
- **Where guest records sit.** A guest record is a container entry carrying both `statelessInputBytes` and `statelessOutputBytes`: a `blocks[i]` entry in `blockchain_tests`, or an `engineNewPayloads[i]` entry (next to `params`) in `blockchain_tests_engine`. Extraction reads both formats and counts every such entry, following upstream: `tests-zkevm@v21.0.1` added the pair to engine payloads ([execution-specs PR #3669](https://github.com/ethereum/execution-specs/pull/3669)), and its [release notes](https://github.com/ethereum/execution-specs/releases/tag/tests-zkevm%40v21.0.1) recommend that guests run `blockchain_test_engine` fixtures. An entry with neither field is recordless in either format; one field alone is malformed. Records are counted per entry; distinct inputs are counted separately. **At this pin both formats carry guest records:** 33,831 of the 34,052 block entries and 33,854 of the 34,097 payload entries give 67,685 records and 29,180 distinct inputs (29,157 among the block records, and all 29,180 among the payload records). Section 10 gives the recordless-entry counts. All 66 `executionWitnessMutated` payloads carry a pair. At `tests-zkevm@v21.0.0` all 29,030 records were in `blockchain_tests` and `blockchain_tests_engine` carried none. The engine format has `engineNewPayloads[]` entries with `params` = `[executionPayload (JSON, camelCase), versionedHashes, parentBeaconBlockRoot, executionRequests (wire-form list)]`, `newPayloadVersion "5"`, `forkchoiceUpdatedVersion "4"`, optional `validationError`/`errorCode`, and at this pin 33,896 `executionWitness` objects and 66 `executionWitnessMutated: true` flags; top-level keys replace `blocks`/`genesisRLP`/`sealEngine` by `engineNewPayloads`. The two formats are generated from the same test functions (ids differ only in the `-blockchain_test` / `-blockchain_test_engine` suffix), so they duplicate test *cases*; where both carry records, the inputs largely coincide. A record's identity is its archive-relative file, test id, zero-based entry index and `_info.hash`; the file's format directory determines the container, so equal inputs in the two formats keep distinct identities. `reference.toml` records the counts.
- Outputs [V]: block records 28,068 `(root, true, chain_id, 0x1501)`, 5,753 `(root, false, chain_id, 0x1501)` and 10 zero sentinels; payload records 28,068, 5,776 and 10. All 20 zero sentinels are from `eip8025_optional_proofs/stateless_input_bytes`. **29,180 distinct inputs** among the 67,685 records.
- **Guest records need not describe the fixture's block** [V, v21.0.0]. 138 records sit on block entries with `expectException` yet have `successful_validation = true` (85 `INVALID_BLOCK_ACCESS_LIST`, 49 `INVALID_REQUESTS`, 2 `INCORRECT_BLOCK_FORMAT`, 2 combined). In 60 of these checked, the payload `block_hash` in the decoded input differs from the hash of the fixture block's header, and EELS reproduces the recorded output. So a runner must **not** assert `successful_validation = ¬ expectException`, and must not reconstruct the guest input from the block. Conversely, 39 records on block entries without `expectException` have `false` (witness/public-key/chain-id/header mutation tests in `eip8025_optional_proofs`).
- At v21.0.0, 4,807 block entries had no guest record [V, v21.0.0]: 4,408 entries with `expectException` and 399 without, of which 162 are pre-activation blocks of the transition fixtures; the rest (mostly `cancun/eip4844_blobs`, 216) have not been explained (Gaps).

**R3. Stateful blockchain runner via `EthStateFull`.** For each `blockchain_tests` case: build the full state from `pre`, check `genesisRLP` and the genesis hash, then for each block entry decode `rlp` into a `Block` (`EthBlock`), run `executeBlockStandalone` with the provider factory `fun consts ↦ pure (fullState.toPreState consts)`, the chain's last 256 hashes and parent header, and apply the diff (`stateTransition` composes this path). A block with `expectException` must fail (the specific exception class is compared through a mapping table and a class mismatch is reported as a warning only, since EEST exception names are test-framework artefacts; DECISIONS Q9); a block without it must succeed. At the end `postState` (or `postStateHash`) and `lastblockhash` must match. These fixtures are decisive for *block validity and post-state* where they speak (P2), but they are a second test of the same `executeBlock`, not of the guest. Transition fixtures (`for_bpo2toamsterdamattime15k`) contain pre-activation BPO2 blocks that this Amsterdam-only spec cannot execute (D3): the runner must report them as **skipped (fork not instantiated)**, not as failures, and must still run the Amsterdam blocks after them if the pre-state can be obtained (it cannot without BPO2 execution unless the fixture's intermediate state is reconstructed; Gaps).

**R4. Engine runner.** For `blockchain_tests_engine`, convert each `params` into `NewPayloadRequest` (JSON → typed, with `decodeExecutionRequests` for the wire-form requests; `execution_engine/requests.py:173–218`), then run the stateful new-payload path `verifyAndNotifyNewPayload` (`execution_engine/new_payload.py:130–160`) over `EthStateFull`, which catches only `InvalidBlock` and keeps the last 255 blocks. For each request, first derive its chain context (`new_payload.py:137–141`), then acquire `consts ← HashConsts.query` once, build `fullState.toPreState consts`, and call `executeNewPayloadRequest consts req pre ctx` (`:147–148`; Lean acquisition boundary, F20). The provider and payload kernel receive the same record, and the kernel performs no acquisition. Runs acquire independently; later failures have still made the queries. The runner must report internal failures as spec bugs; the result/error adapter is an implementation gap (§10). `validationError` present ⇔ result `false`. This exercises `executeNewPayloadRequest`, the payload-to-block conversion and request decoding without the guest. Guest records carried by payload entries are R1 records (R2), run by the guest runner, not by R4; R4's own use is cross-checking the payload path and building extra *non-decisive* guest inputs (R7).

**R5. Tiers** (adopting the tiers of [kim-em/hex-dev](https://github.com/kim-em/hex-dev) @76780a50, `SPEC/testing.md`):
- **`core`** (every push, merge-gating): Lean-only `#guard`/`#guard_msgs` on committed inputs. For the guest: the zero-sentinel inputs (R2), the O3a record, one record per O-row reachable from fixtures (including the O13 BLOCKHASH fault, fixture `test_validation_headers_invalid_ancestor_chain[…-missing_oldest_blockhash_ancestor]` (`eip8025_optional_proofs/witness_validation_headers/validation_headers_invalid_ancestor_chain.json`; `validation_headers_missing_oldest_blockhash_ancestor` at v21.0.0)), the EELS unit-test inputs ported from `tests/json_loader/test_stateless_guest.py`, round trips of the host codecs, and hand-built adversarial inputs (EthStateless §4). No IO, no archive. `#guard`/`decide` cannot evaluate a term whose dependencies reach a `sorry` leaf, even on a path never taken (F16); schedule such cases after their dependencies are implemented. A `lean_exe` does not make evaluating a proof hole valid; core proof holes are banned.
- **`ci`** (per pull request): a **bounded, deterministic slice** of the corpus: all records under `eip8025_optional_proofs` (the guest-specific area) plus the first *k* records per fixture directory in sorted order (k chosen for a time budget), plus randomized differential checks with a logged seed against the available oracles. A missing optional oracle skips only its differential component; required fixtures never become optional.
- **`local`** (developer-run, weekly per P4): every guest record (`reference.toml` `guest_records`), the stateful and engine runners, and long fuzzing campaigns. Reports must state *executed* guest records separately from archive counts and from the distinct inputs (`distinct_guest_inputs`).

**R6. Replayable failures.** Every failure record must contain: fixture file path and test id, entry index (`blocks[i]` or `engineNewPayloads[i]`), `_info.hash`, the input bytes (or their sha256 and a path into the verified archive), expected and actual outputs, the `classify` outcome, the spec commit, the pin (tag, commit, archive sha256), the Lean toolchain, and, for differential or fuzz findings, the seed, the mutation chain, the oracle name, its version/commit and its output. A failure must be reproducible by one command from that record alone.

**R7. Differential oracles (bug-finding only).**
- **EELS** at the pin (`run_stateless_guest`, and `verify_and_notify_new_payload` for the stateful path), run in the locked Python environment (dependency versions in `reference.toml`; host OpenSSL recorded because `hashlib` supplies SHA-256, RIPEMD-160 and possibly keccak). It is the strongest oracle outside the corpus, but its *execution* is not the reference: disagreements are adjudicated by reading the pinned source, and host-dependent behaviour (O12) is logged under DISC-001. The guest-process recursion limit is 100,000 (py_ecc raises it; `import ethereum` alone gives 12,288), so each oracle run records its environment (Python version, dependency versions, OpenSSL version, `hashlib` capabilities, EELS keccak backend and recursion limits).
- **evm-sail's C build**, **SpecRef's executable** (while it exists), **native clients** (reth/ethrex stateless validators from `eth-act/ere-guests` built for the host; evmone/revm for EVM-level workloads). An oracle lacking Amsterdam semantics (2-D gas, BAL, EIP-8282) is used only on the components it implements.
- Every disagreement produces an R6 record and is settled by the fixtures or, where they are silent, by the pinned source and an upstream report (CONTRACT §6). No oracle output is ever committed as an expected value.

**R8. Fuzzing.** Two input classes:
- *byte/SSZ-level mutation* of corpus inputs (schema bytes, offsets, list lengths, witness nodes, headers, chain id, payload fields including transaction bytes). Use only oracles for expected output. The spec must never report O11.
- *new blocks*: generate a block by executing a fuzzed transaction list on a known pre-state with the full-state backend, then assemble a `StatelessInput` with `buildStatelessInput` specialized to `Id` (EELS `stateless_host.py:46`) from a witness produced by the **pinned EELS host** (`stateless_host_exec_witness.build_execution_witness`, run out of process). The Lean witness generator is excluded for now (`STFSpec/informal/EXCLUDED.md`).

**R9. Fixture pin verification.** Before any run the tooling must check: archive sha256 = `reference.toml` `release.fixtures.sha256`; archive size; JSON file count and guest-record count (`reference.toml` `json_files`, `guest_records`); `.meta/index.json` `test_count` and, per test, that `_info.hash` equals the index's `fixture_hash`. Archive integrity is checked by a script (Lean has no gzip); the extracted tree is then consumed by the Lean runner, which rechecks the counts. Passing verification proves nothing about conformance ([REVIEW §7](../REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks), "Report and implementation handoff").

**R10. Host-side codecs.** `serializeStatelessInput` (`stateless_host.py:32–38`) must be the exact inverse of `deserializeStatelessInput`; `deserializeStatelessOutput` (`:41–43`) the left inverse of `serializeStatelessOutput`.

`decodeExecutionRequests` follows the pinned engine decoder
(`execution_engine/requests.py:173–218`). Visit the wire blobs in order.
At each reached blob, require a type byte, then strict ascent from the
previous type, then a recognized type in `REQUEST_ITEM_TYPES`. Require
a positive body length and exact divisibility by that type's item size,
in that order. Decode each fixed-width item with the selected SSZ
container decoder. The first reached malformed blob determines the
`InvalidBlock` result. An empty wire array is valid and produces all five
empty request arrays.

**R11. Failure ledger (X1 tooling).** This module coordinates X1 (`STFSpec/informal/GAPS-CROSSCUTTING.md`; REVIEW §5). X1 is served by the failure ledger (maintained outside this repository): from a reviewed annotation input it generates a per-site report combining a static pass over the pinned EELS, a dynamic pass over the full fixture corpus and targeted deterministic probes, and it records a reproduction command. The recorded full-corpus run of EELS @e1a316a0 matches `statelessOutputBytes` on all 24,283 distinct inputs of the v21.0.0 corpus; it has not been rerun at this pin (§10). Its per-site counts and statuses are **provisional** and are being regenerated, so cite EELS `file:line`, not its entry IDs. Each module freezes its error types once its ledger entries close (DECISIONS B14). Promoting the tooling into this module's `lean_exe`/CI is outstanding.

## 3. EELS source map

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `forks/amsterdam/stateless_host.py::serialize_stateless_input` | 32–38 at `59c1473d` | `serializeStatelessInput` | schema-prefixed SSZ input bytes |
| `forks/amsterdam/stateless_host.py::deserialize_stateless_output` | 41–43 at `59c1473d` | `deserializeStatelessOutput` | implemented below, with both output directions of L-host-inverse (§7) and complete field and byte checks (§4) |
| `forks/amsterdam/stateless_host.py::build_stateless_input` | 46–120 at `59c1473d` | `buildStatelessInput` | host assembly from block data and supplied witness, requests, BAL and chain ID (L-build) |
| `forks/amsterdam/execution_engine/requests.py::decode_execution_requests` | 173 | `decodeExecutionRequests` | engine wire form → typed; outside the guest call closure (a name-based static call-graph pass from `run_stateless_guest`) |
| `forks/amsterdam/execution_engine/requests.py::REQUEST_ITEM_TYPES` | 119 at `59c1473d` | request-type table in `decodeExecutionRequests` (internal) | type byte → (item container, item size, name); replaces the five per-type decoders removed at v21.0.6 |
| `forks/amsterdam/execution_engine/requests.py::DEPOSIT_REQUEST_SIZE` | 32 | `depositRequestSize := 192` | |
| `forks/amsterdam/execution_engine/requests.py::WITHDRAWAL_REQUEST_SIZE` | 33 | `withdrawalRequestSize := 76` | |
| `forks/amsterdam/execution_engine/requests.py::CONSOLIDATION_REQUEST_SIZE` | 34 | `consolidationRequestSize := 116` | |
| `forks/amsterdam/execution_engine/requests.py::BUILDER_DEPOSIT_REQUEST_SIZE` | 35 | `builderDepositRequestSize := 184` | |
| `forks/amsterdam/execution_engine/requests.py::BUILDER_EXIT_REQUEST_SIZE` | 36 | `builderExitRequestSize := 68` | |
| `forks/amsterdam/execution_engine/new_payload.py::verify_and_notify_new_payload` | 130 | `verifyAndNotifyNewPayload` | engine runner over `EthStateFull` |

### Implemented host output decoder

`deserializeStatelessOutput` implements the R10 output codec. It checks the packed
size before reading the Boolean or copying field slices. The 43-byte layout carries
the 32-byte root, the 0/1 Boolean, the little-endian U64 chain ID and the
little-endian UInt16 schema ID. The raw decoder accepts every schema ID,
including zero with nonzero accompanying fields. EthStateless §3 and §7 own the
layout and encoder laws.

### Implemented fixture-tooling slice

The following local operations implement R2/R9 fixture handling. Field provenance is `packages/testing/src/execution_testing/fixtures/blockchain.py:890–971` at the pin; archive/index counts and identity keys are the R2 authenticated corpus format. Guest, stateful, engine, oracle, replay and public tier operations remain open.

| Local operation and type | Domain and observations | Ordered fixture failures | Status and evidence |
|---|---|---|---|
| `FixtureId`, `GuestRecord` | §5 fields, unchanged; raw byte pairs with the zero-based entry index in the file format's container (`blocks[]` or `engineNewPayloads[]`) | extraction checks expected length; no guest errors are represented | **implemented but unproved**; `STFSpec/Conformance/Fixtures/Types.lean`, field and byte guards in `Fixtures/Tests.lean` |
| `Internal.decodeHex : String → String → Except FixtureError ByteArray` | exact `0x`, even ASCII hex digits, including empty bytes; UTF-8 byte offsets in errors | prefix, odd length, first invalid nibble | **implemented but unproved**; upper/lower case, empty, odd/nonhex/whitespace/Unicode and dual-invalid guards |
| `Internal.extractGuestRecords : String → Json → Except FixtureError (Array GuestRecord)` | archive-relative blockchain/engine file label selecting the container (`blocks` or `engineNewPayloads`); tests in the raw object map's `toArray` order; relevant `_info`/container shapes; paired bytes at increasing original indices within each test; an entry with neither field is recordless; ignores validity labels, debug witness and `executionWitnessMutated` | file format, file/test object, `_info`/hash/string/hex/32-byte width, fixture-format, conflicting container shape, container array, entry object, paired presence, input string/hex, output string/hex/43-byte width | **discharged** for expected width, exact record membership and traversal order (L-extract-membership, L-extract-traversal) by `extractGuestRecords_width`, `extractGuestRecords_source`, `extractGuestRecords_mem_of_source` and `extractGuestRecords_traversal` in `STFSpec/Conformance/Fixtures/Extract.lean`. The order of test IDs stays open (§10). Guards cover direct bytes/identity in both formats, missing pairs, recordless payloads, malformed fields/containers/payloads, cross-format identity, mutated-witness and label independence |
| `Internal.parseGuestRecords : String → String → Except FixtureError (Array GuestRecord)` | Lean standard JSON parser followed by the projection above; duplicate-key rejection is host-owned | JSON syntax, then projection failures | **discharged** for expected width, exact record membership and traversal order (L-extract-membership, L-extract-traversal) by `parseGuestRecords_width`, `parseGuestRecords_source`, `parseGuestRecords_mem_of_source` and `parseGuestRecords_traversal` in `STFSpec/Conformance/Fixtures/Extract.lean`. The order of test IDs stays open (§10). Guards cover malformed/trailing JSON. The `scripts/FixtureRecordsMain.lean` batch executable checks original authenticated JSON files; its ordinary mode checks counts, while requested content mode emits actual identities/input/expected hex for host byte comparison |
| `Internal.sortedIndex` | lexicographic order on file, test ID, natural entry index and `_info.hash` | first adjacent repeated complete identity after sorting | **discharged** (L-sorted-index): the exact result and error, permutation, pairwise order and duplicate-free success are proved by `sortedIndex_firstAdjacentRepeat`, `sortedIndex_success_perm`, `sortedIndex_success_pairwise`, `sortedIndex_success_nodup` and `sortedIndex_success_iff_input_nodup` in `STFSpec/Conformance/Fixtures/Index.lean`. A guard compares the complete reported identity for multiple repeats |
| `Internal.boundedIndex` | a sorted identity is kept if fewer than the caller-supplied bound of earlier identities have the same containing directory, or its path has an `eip8025_optional_proofs` component | propagates the exact sort error before selection | **discharged** (L-bounded-index): the exact projection, sublist, exception retention and error propagation are proved by `boundedIndex_eq_boundedProjection`, `boundedIndex_sublist`, `boundedIndex_mem_of_isGuestProofPath` and `boundedIndex_error_of_sortedIndex_error` in `Index.lean`. Existing guards cover bounds, unsorted input and the path exception. These helpers do not implement `selectSlice` and execute no guest |
| `scripts/verify_fixture_archive.py` | authenticates a private snapshot size/SHA-256 before tar/JSON; strict JSON; safe unique JSON paths; full metadata test-count/hash/format/fork bijection; strict guest pairs; sorted index; optional Lean count checks and selected or full identity/byte-content comparisons; report identifies tracked source snapshot, selected parser artifact and requested/selected archive paths | authentication, archive/path/JSON, metadata/container/guest fields, metadata linkage, pinned file/record/distinct counts; optional Lean parse/count/content mismatch | **implemented but unproved**; `scripts/test_fixture_archive.py` regression cases, including dirty source/parser/selection provenance; archive counts and metadata links are tooling evidence only, semantic executions = 0 |
| `scripts/check_reference.py --fetch` | authenticates archive size/SHA-256 and uses the verifier's `scan_archive` for direct records and metadata links | authentication, then the scanner's path, JSON, fixture and metadata failures, then separate pinned file/record/distinct count diagnostics | **implemented but unproved**; `scripts/test_reference_checks.py` covers snapshot authentication, both fixture formats, nested fields, index mismatches and separate count diagnostics |
| `scripts/check_selected_guest_fixture.py` | authenticates the pinned archive, reads the member named by the selector, and compares all extracted identities and paired bytes in that member with `fixture-records` content mode; the selector fixes one complete `FixtureId` and the SHA-256 digest of each raw byte string | invalid selector, archive authentication and errors through the selected member, selected member missing, extraction or content mismatch, duplicate or absent identity, fingerprint mismatch | **implemented but unproved**; focused selector regressions and authenticated paired-byte comparison (§4), semantic executions = 0 |

For a raw object map with `Raw.WF`, Lean's TreeMap ordering law gives strictly increasing decoded `String` keys in `toArray.toList`. The pinned standard parser builds its object table by inserting decoded keys into an empty map. That parser source argument links the result to `Raw.WF` informally. The parser's recursive definitions are kernel-opaque, so the link is not proved (§10).

`FixtureError` is conformance-owned and contains named syntax, shape, hex, length, paired-field, file-format and duplicate-identity failures. It never substitutes for `InternalError`, `GuestOutcome` or a protocol rejection. The batch driver's IO failures are reported as tooling errors, separately from fixture records. No extra dependency is used.

`decodeHex` and `extractGuestRecords` are total over their typed inputs. Text parsing uses Lean's standard `Lean.Json.parse`, whose implementation uses partial definitions; it is not a text-totality proof. The standard parser accepts duplicate keys with last-value semantics and replaces lone surrogate escapes with U+FFFD, potentially collapsing distinct identifiers. The shared host strict parser rejects duplicate keys and lone surrogates before Lean comparison. The internal CLI alone does not establish authenticated or strict JSON acceptance. The host uses Python JSON parser nesting and decimal-digit resource limits; these are tooling limits, not guest protocol restrictions. Text-parser termination/resource adequacy remains unproved.

The host report qualifies `spec_commit` (HEAD) with an observed tracked-source manifest, digest, changed paths and dirty marker, including staged additions and explicit deletions. It reads content, kinds and modes independently of Git index flags; untracked/ignored files are excluded. Every tracked path is included. The host verifier and optional parser are identified by repository-relative path (or basename for external artifacts) and SHA-256. These identify evidence inputs without proving binary/source correspondence. The script docstring owns manifest encoding details. `lean_selection` records the count limit, requested and selected content paths and their union; `index_bound` is an independent per-directory identity limit. These do not implement R6 replay or guest execution.

The reference checker, extraction verifier and fixture index generator read tar data from the private temporary snapshot authenticated by size and digest in `scripts/fixture_archive.py` (R9), so a later in-place write to the original archive cannot substitute the bytes they parse. The index generator counts regular JSON members without parsing their bodies. The reference checker and extraction verifier share the direct record traversal, distinct-input counting and metadata-link checks in `scripts/verify_fixture_archive.py`. Each command compares the scan counts to the pin using its own diagnostics. The pair validator reads field names from `reference.toml`. The shared validator rejects archive links, special members, JSON-named directories, traversal paths and duplicate normalized JSON paths. It skips normal directory entries. No archive member is extracted to its own path.

Within each file projection, the host verifier validates each selected pair once. The index projection keeps the identity and input fingerprint. The content projection renders the decoded bytes without computing a fingerprint. This sharing does not combine archive verification with the later Lean content comparison. The host regressions check both projections on block and engine files, including recordless positions, custom field names and first failure order.

Metadata `format` and `fork` and fixture `network` must be present strings before the hash/format/fork linkage check; this does not impose an allowed-fork policy. Selected Lean content replies must match the exact JSON shape, value types, identities and canonical byte strings. Counts and block indices compare as integers, preserving arbitrary integer precision and rejecting booleans or floats that Python otherwise equates with them.

The internal `fixture-records` protocol is one JSON request array per stdin line: `[archiveRelativeName, localPath]` for counts or `[archiveRelativeName, localPath, "content"]` for bytes. Each reply is terminated by LF on stdout (LF is the only delimiter): `ok N`, the JSON object `{"count": N, "records": [{"id": {"file": ..., "testId": ..., "blockIndex": ..., "infoHash": ...}, "input": "0x...", "expected": "0x..."}, ...]}`, or `error ...`. `blockIndex` is the entry's position in the container that the file's format selects. Byte strings use lowercase hex. Error text is diagnostic and has no stable schema; rendered fixture diagnostics are quoted and escaped onto one LF-delimited line. Unicode line separators such as U+2028 remain data, so consumers must not use `splitlines()`. The host requires one terminated reply per request, no trailing stdout after EOF and a successful process exit. EOF ends the session, and any failed request makes the exit code nonzero. IO failures are separate `error IO: ...` replies. The executable's entry point is excluded from the library root, so downstream executables may define their own `main`.

**Decision on `stateless_host*.py`.** EthConformance owns the two host codecs and `buildStatelessInput` as future conformance tooling. The codecs supply the inverse operations in L-host-inverse. The builder assembles the payload from the block and BAL, puts the payload and requests into a `NewPayloadRequest`, and packages it with the supplied witness and chain ID (L-build). Concrete fuzzing and engine cross-check callers run the builder in `Id` with the standard Keccak instance. Callers can supply their own query monad for oracle tracing. `runStatelessGuest` receives the serialized input at its validation entry point. The pinned EELS host runs `stateless_host_exec_witness.py` out of process for fuzzing. The Lean witness generator remains deferred (DECISIONS Q7, §9, `STFSpec/informal/EXCLUDED.md`).

**External semantics.** In `stateless_host.py`: `ethereum_rlp.rlp` (`rlp.encode(header)` for the block hash, `rlp.encode(tx)` for legacy transactions, `rlp.encode(block_access_list)`), `ethereum_types` `Bytes`/`U64`; behaviour specified by `EthCodec`/`EthBase`. In `requests.py` decoders: `ethereum_types` `Bytes32/48/96`, `U64.from_le_bytes` (little-endian), `slotted_freezable` (no semantics). JSON parsing (`Lean.Json`, allowed as part of `Lean`) and hex decoding are local and must reject odd-length and non-hex strings as *fixture malformed*.

The selectable budget vocabulary's private clients, bounded guards, input-only
interpreted/native producer and independent mathematical parser controls are owned
by EthVmRunner §3/§4/§5/§7. They are imported through the Conformance facade; they make
no original-source budget execution or guest/EEST claim.

The nominal execution entry-kind carrier's private public-facade constructor,
exhaustive/dependent elimination, branch and ordered disjointness clients are owned
by EthVmRunner §3/§4/§5/§7 and imported through the Conformance facade. They establish
only the specified carrier shape, with no `Exec` relation or guest/EEST claim.

## 4. Tests

Private Field reference-power, canonical-sign, checked-byte-decoder and
graph-specified-inverse clients and complete finite controls are imported by
`STFSpec.Conformance`; their supplied semantics, source map and evidence boundaries are
owned by [EthField §3/§4/§7](EthField.md#supplied-natural-reference-powers), [the
canonical-sign slice](EthField.md#supplied-canonical-natural-reference-sign), [the
checked-decoder slice](EthField.md#supplied-checked-natural-reference-byte-decoder) and
[the inverse slice](EthField.md#supplied-graph-specified-natural-reference-inverse). The
inverse controls retain all 685 raw/p inputs under three metadata choices (2,055
complete cases) and public-only graph/nonunit/gcd/range/reduction/metadata clients;
their interpreted/native comparisons against original streams are out of tree. The
separate reference-division clients, 54 literal guards, input-only runtime producer,
complete 2,787-row interpreted/native checks and strict normal/optimized malformed CLI
controls are owned by [the division
slice](EthField.md#supplied-natural-reference-division). These Field controls supply no
field/backend/cost/curve/precompile/guest or EEST result. The evidence-only
interpreted/native adapter used for the power, sign, decoder and inverse comparisons in
EthField §4 is out of tree (not committed); the division producer is committed. Public
powMod, field hierarchy and guest conformance remain open.

- **Mathematical State block-view controls.** EthState §3/§4/§7.2 owns the two
  declarations and complete private clients/guards imported by EthConformance.
  Independent numerical/list models retain full account/storage/code payloads,
  present-empty inners, every key byte, arbitrary metadata/unused fields and
  retained parents/siblings. Full interpreted `#guard` comparisons establish
  finite mathematical composition, without an original Python view operation,
  EEST, witness or cost claim.

- **Raw State extraction controls (Q85).** EthState §3/§4/§7 owns the operation, seven laws and bounded complete-value corpus. Private facade clients and all-private guards are imported by EthConformance; numerical/list expectations retain every field, byte, optional tag and malformed metadata occurrence. Interpreted `#guard` comparison (no native runner is committed for this slice) supplies local functional evidence, without executing EEST, an original EELS malformed-index runtime, a tracker or backend.

- **Fixture areas.** All of `STFSpec/informal/eest-fixture-index.txt`: `blockchain_tests/**` (R1, R3) and `blockchain_tests_engine/**` (R4), both for `for_amsterdam` and `for_bpo2toamsterdamattime15k`.
- **EELS unit tests** to port as `core` cases: `tests/json_loader/test_stateless_guest.py` (host serializer round trip, `build_stateless_input` retaining the legacy transaction RLP in the payload for `invalid-signature` and `wrong-chain-id`, and legacy transaction RLP preserved through the payload round trip); `tests/json_loader/test_execution_requests.py` (wire-form round trip).
- **Host assembly controls (L-build, EELS `59c1473d` [V]).** The pinned
  builder and serializer produced complete inputs for three blocks. The first
  has an empty transaction list. The second has malformed typed bytes and a
  legacy record, with no blobs. The mixed case has a legacy record, malformed
  typed bytes and decoded typed transactions, including two blobs. The controls
  check the complete ordered versioned hash lists and payload byte lists, using
  RLP for legacy records. The malformed byte strings are empty bytes, `0xff` and `0x03c0`.
  The blobs have invalid signature fields, repeated hashes and an invalid version byte.
  All four hash occurrences appear in order. The controls also check the header
  hash, RLP of the supplied empty BAL, witness, chain ID and schema prefix.
  Normal and optimized Python agree on all observations and serialized input
  digests. Porting the controls to `core` and testing guest validation remain open.
- **Implementer guidance (F16).** Implement every dependency before running a guard or executable check. Core definitions may not contain `sorry`; evaluate only complete definitions. Prototype observations about proof-hole evaluation do not authorize executable stubs in the specification.
- **Extraction cases.** `STFSpec/Conformance/Fixtures/Tests.lean` is imported by the root and uses only complete definitions. Its constructor-specific and dual-failure guards and the host tests in `scripts/test_fixture_archive.py` check authentication-before-parse, metadata mismatch/missing/duplicate/count failures, strict JSON, shape and byte failures, identity order and explicit bounds. Engine cases cover payload records next to `params`, recordless payloads (bare or with `validationError`) that still advance the index, an `executionWitnessMutated` payload whose identity and bytes equal the unmutated one, equal bytes in both formats with distinct identities, mixed-format archive counts, and malformed payloads (non-object, lone field, bad hex, non-string, wrong output width) with `engineNewPayloads[i]` locations, in Lean and in the host and actual-driver tests. Host regressions also cover hidden Git content/mode changes, additions/deletions/symlink kinds, tracked scope, typed content replies and present string fork/network linkage. Run `lake build EthConformance fixture-records --wfail` and `uv run --no-project --python 3.12 python scripts/test_fixture_archive.py`. The `fixture-records` driver extracts bytes and reports counts or explicitly requested raw-byte content; it executes no guest. Ordinary full-file checks establish parsing/extraction counts, not byte agreement. `uv run --no-project --python 3.12 python scripts/verify_fixture_archive.py ARCHIVE --lean-parser .lake/build/bin/fixture-records --lean-content-file ARCHIVE_PATH` compares actual Lean identities/input/expected bytes to authenticated host extraction for the selected file; `--lean-content-all` checks every fixture file and is gated weekly in CI. This remains parser differential evidence, not guest conformance.
- **Selected fixture.** The host regressions check authentication, missing member, complete typed identity, duplicate identity, both fingerprints and exact Lean replies. They also check that the default and an explicit path select distinct records. Run `uv run --no-project --python 3.12 python scripts/check_selected_guest_fixture.py ARCHIVE --lean-parser .lake/build/bin/fixture-records` for the pinned `call_memory_expands_on_early_revert` member. Supply `--selector PATH` to select a different record with the same checks. The four transfer-log selectors in `scripts/fixtures/` identify nested successful CALLs, a reverting CALL, a CALL whose callee runs out of gas on memory expansion and successful CREATE followed by an outer revert. Each selector stores the complete identity and both fingerprints. Recheck those identities and byte strings against the new archive before rebinding the selectors to a new pin.
- **`core` cases (guest/codec cases unimplemented).** Runner self-tests: a synthetic fixture file with one passing, one mismatching and one malformed record, checking the verdicts and the R6 record fields; hex decoding edge cases. For `decodeExecutionRequests`, check the valid empty array, empty blob,
  all five type-only blobs, duplicate and descending types, unknown type `0x05`,
  a body one byte short and valid multiples of each item size. Check that a
  duplicate type-only blob reached after a valid blob of the same type fails
  the order check before the body-length check. Exercise both
  L-requests-roundtrip directions across all five types.
- **F20 engine cases to implement (R4, L-engine-constants).**
  - Fail chain-context formation, including the empty-chain parent lookup: no constants
    record is acquired. This failure precedes the engine's `InvalidBlock` handler
    (`new_payload.py:137–141,143`); it must not become a validation `false`.
  - Use a synthetic oracle whose four constant values differ from the literals. After
    context formation, acquire once before constructing the full-state provider or
    running a payload guard. The provider's empty-code and empty-root observations,
    both payload-header constructions and the block kernel use that same record.
  - Trace the actual `executeNewPayloadRequest` and shared block kernel: neither
    acquires another record. A substituted payload callback checks only the engine
    caller, not those kernels. Repeating an ordinary constant-preimage query during
    validation does not constitute another record acquisition.
  - Fail the empty-transaction, block-hash and versioned-hash guards separately:
    acquisition queries precede each failure and the first failing guard determines
    the error. An `InvalidBlock` result becomes `false` without applying a diff or
    appending a block; other faults such as `InvalidTransaction` propagate, and an
    `InternalError` is reported as a spec bug, never as `false` (§10).
  - Run two engine requests, including one after an `InvalidBlock` failure: each
    acquires independently. On success, apply the diff, append the block and retain
    the last 255 blocks in source order (`new_payload.py:155–160`).
  These trace and failure cases remain open until the engine implementation and
  its checked result/error adapter are available; documentation checks do not run them.
- **Host output decoder (R10).** `OutputDecodeGuards.lean` checks every field and
  every re-encoded byte for the sentinel, nonzero multibyte fields with distinct byte values,
  the maximum chain ID, an arbitrary schema ID and a zero schema ID with nonzero
  fields. The guards also check malformed lengths, malformed Boolean bytes and
  an input with both defects. Two pinned EELS runs, in normal and optimized
  Python, compare the full results against Lean on a 309-case decoder matrix.
  It covers every Boolean byte at width 43, 46 other widths and three inputs
  with both defects. The separate 373-case work-item run checks 3,010
  re-encoded bytes and the exact failure branches, including length precedence.
  The Lean guard for an input with both defects expects `.length`. The output
  codec was also checked on all 29,155 distinct outputs from the 67,685
  records in the pinned archive. Lean and pinned EELS in normal and
  optimized Python agreed on every field and all 43 re-encoded bytes.
  The codec comparison executed no guest.
- **Property checks.** `deserializeStatelessInput (serializeStatelessInput x) = .ok x` for generated well-formed `x`; `deserializeStatelessOutput (serializeStatelessOutput r) = .ok r`; `decodeExecutionRequests (encodeExecutionRequests rq) = .ok rq`.
- **Differential.** Run the R7 oracles on the `ci` slice and on fuzzed inputs. For the stateful-vs-stateless cross-check on engine fixtures, assemble an input from `params`, `executionWitness` and the fixture's chain ID. Compare `successful_validation` with `¬ validationError`. Report this as bug-finding only, since R2 shows that guest records and block validity can differ.

## 5. Interface

Namespace `STFSpec.Conformance`; public unless marked. IO drivers live in a `lean_exe` target, the rest in the library.

```lean
-- host codecs (public)
def serializeStatelessInput : StatelessInput → ByteArray
def deserializeStatelessOutput : ByteArray → Except SszError StatelessValidationResult
def buildStatelessInput {m : Type → Type} [Monad m] [KeccakQuery m]
    (blk : Block) (witness : ExecutionWitness) (rq : ExecutionRequests)
    (bal : BlockAccessList) (chainId : U64) : m StatelessInput
def decodeExecutionRequests : Array ByteArray → Except BlockError ExecutionRequests
def depositRequestSize : Nat := 192   -- and the other four sizes

-- fixtures (public)
structure FixtureId where file : String; testId : String; blockIndex : Nat; infoHash : String
structure GuestRecord where id : FixtureId; input : ByteArray; expected : ByteArray
inductive BlockEntry | valid (hdr : Json) (rlp : ByteArray) (guest : Option GuestRecord)
  | invalid (rlp : ByteArray) (expectException : String) (guest : Option GuestRecord)
structure BlockchainFixture where
  id : String; network : String; chainId : U64; pre : Json; genesisRlp : ByteArray
  blocks : Array BlockEntry; postState : Option Json; lastBlockHash : Hash32
structure EngineFixture where id : String; network : String; chainId : U64; pre : Json
  payloads : Array (Json × Option String × Option GuestRecord)  -- params, validationError, R2 record
def parseBlockchainFile : Json → Except FixtureError (Array BlockchainFixture)
def parseEngineFile : Json → Except FixtureError (Array EngineFixture)

-- verdicts (public)
inductive Verdict
  | pass
  | mismatch (expected actual : ByteArray) (outcome : GuestOutcome)
  | specBug (e : InternalError)
  | fixtureMalformed (e : FixtureError)
  | skipped (reason : SkipReason)                      -- e.g. fork not instantiated
def runGuestRecord (r : GuestRecord) : Verdict         -- R1, pure
def runBlockchainFixture (f : BlockchainFixture) : Array (Nat × Verdict)   -- R3, pure
def runEngineFixture (f : EngineFixture) : Array (Nat × Verdict)           -- R4, pure
def verifyAndNotifyNewPayload (chain : FullChain) (req : NewPayloadRequest) : Bool × FullChain
  -- result/error adapter unresolved: see §10; R4 requires checked failures to stay visible

-- tiers, replay, oracles (public; IO)
inductive Tier | core | ci | local
def selectSlice (tier : Tier) (index : Array FixtureId) : Array FixtureId   -- deterministic
structure FailureRecord where
  id : FixtureId; input : ByteArray; inputSha256 : Hash32
  expected : ByteArray; actual : Option ByteArray; outcome : Option GuestOutcome
  internalError : Option InternalError
  specCommit pinTag pinCommit archiveSha256 toolchain : String
  oracle : Option OracleRun; seed : Option UInt64; mutations : List Mutation
structure OracleRun where name version : String; output : ByteArray
def verifyPin (root : System.FilePath) : IO (Except PinError PinReport)       -- R9
def runTier (tier : Tier) (root : System.FilePath) : IO Report
def replay (r : FailureRecord) : IO Verdict
class Oracle (o : Type) where run : o → ByteArray → IO (Except String ByteArray)  -- out of process
```

## 6. Data structures

| Type | Representation | Model | Abstraction | Invariant | Persistence | Complexity |
|---|---|---|---|---|---|---|
| `GuestRecord` | `ByteArray` input and expected | pair of byte strings | identity | `expected.size = 43` (else `fixtureMalformed`) | linear-only, one per record, dropped after the verdict | O(input) decode + guest cost |
| `BlockchainFixture` | parsed `Json` plus decoded bytes | the fixture object | JSON field projection | keys as R2 | linear-only; a file is parsed, run, dropped | O(file size) parse |
| full chain state | `EthStateFull` backend plus last 255 blocks (`Array`) | `MathState × List Block` | `EthStateFull`'s | `Models` (from `EthStateFull`) | snapshot-reachable within a block (via `EthState` overlays); across blocks linear | per block: `executeBlock` cost |
| `Verdict`, `FailureRecord` | inductive/structure | as declared | identity | a `pass` carries no data | value | O(1) |
| slice selection | sorted `Array FixtureId` | a finite set | `toList` | sorted, deduplicated | value | O(n log n) once |

Large inputs (up to 8.4 MB) must be read into a `ByteArray` once and passed by ownership; JSON parsing of multi-megabyte hex strings must not be quadratic [I: `Lean.Json` parser performance on such strings is unmeasured].

## 7. Contract and laws

- [R] **L-golden**: for every `GuestRecord r` of the pinned corpus, `runGuestRecord r = .pass`. This is the conformance statement; it is checked by execution (`local` tier), not proved.
- [C] **L-verdict**: `runGuestRecord r = .pass ↔ runStatelessGuestChecked r.input = .ok r.expected`. In particular a `specBug` verdict never counts as a pass, and the public `runStatelessGuest` is not used.
- [C] **L-host-inverse**: `deserializeStatelessInput (serializeStatelessInput x) = .ok x` for `x.WF`; `deserializeStatelessOutput (serializeStatelessOutput r) = .ok r`. `deserializeStatelessOutput_serializeStatelessOutput` proves the output clause for every raw result.
  Conversely, `deserializeStatelessOutput w = .ok r` implies
  `serializeStatelessOutput r = w`. The private theorem
  `serializeStatelessOutput_of_deserializeStatelessOutput_eq_ok` proves exact
  re-encoding for every accepted wire input.
- [C] **L-requests-roundtrip**: `decodeExecutionRequests (encodeExecutionRequests rq) = .ok rq`.
  The exact accepted-wire inverse obligation is
  `decodeExecutionRequests w = .ok rq → encodeExecutionRequests rq = w`.
- [C] **L-build.** `buildStatelessInput` queries `KeccakQuery` on `rlp blk.header` and uses the returned hash as `blockHash` in its result in `m` (D5). It copies the payload fields from the header, takes withdrawals from the block and RLP-encodes the supplied BAL.
  - The payload contains one byte string for every transaction in block order. Encode each legacy record as RLP and copy each typed byte string unchanged.
  - If decoding a typed byte string fails, retain the original bytes and add no versioned hashes. For each decoded blob transaction, retain every supplied hash in order, including repeats. This includes hashes from transactions whose signatures or hash version bytes would fail guest validation. Concatenate the hash lists in block order.
  - Build the request from the payload, the ordered versioned hashes, the header's parent beacon block root and the supplied execution requests. Put the request, the supplied execution witness and the chain ID into `StatelessInput`. EELS `stateless_host.py:46–120` at `59c1473d` [V].
- [R] **L-engine-constants** (F20, pending implementation and proof): after R4's
  chain-context formation succeeds with `ctx`, its protected payload-validation action
  must satisfy this monadic equation, with `fullState` the chain's current state:

  ```lean
  validationBody fullState req ctx = do
    let consts ← HashConsts.query
    let pre := fullState.toPreState consts
    executeNewPayloadRequest consts req pre ctx
  ```

  `validationBody` denotes that action within the engine's `InvalidBlock` handler;
  context formation precedes the handler. The equation includes the query trace,
  not only the returned value: one record acquisition, followed by provider
  construction and the supplied-record payload kernel, without kernel reacquisition.
  The record and its observations are preserved through the provider, both payload
  headers, block validation and existing contexts. Context failures make no
  acquisition; later failures retain preceding queries. Only `InvalidBlock` becomes
  `false`; other faults propagate and `InternalError` stays a spec bug. Runs acquire
  independently, and successful state application follows R4. The §4 cases must
  execute these laws with a synthetic oracle. The engine implementation, ordinary
  equations and checked result/error adapter (§10) remain open; this sketch does not
  fix the adapter's type or claim a compiled theorem. Generic coherence remains D5/X7.
- [C] **L-extract-membership** (proved): for successful extraction,
  a record is present exactly when `RecordSource` witnesses its file label,
  test ID, `_info.hash` and zero-based index in the format's container, and
  decoding that entry's paired guest fields gives the complete recorded input
  and expected byte arrays. The text-wrapper laws refer to the exact JSON
  value returned by `Lean.Json.parse`.
- [C] **L-extract-traversal** (proved): the successful output is the
  concatenation of one piece for each row in the raw object map's
  `toArray.toList` order. Each record in a piece carries that row's test ID and
  hash. The piece's entry indices form a sublist of the original ascending range.
  The text-wrapper law identifies the same traversal for the parsed JSON value.
- [C] **L-sorted-index** (proved): the comparison follows file, test ID,
  natural entry index and `_info.hash`. The returned array is an ordered,
  distinct permutation of the exact input. Every input without a repeated
  identity succeeds. The exact error is the first identity that repeats
  adjacently after sorting.
- [C] **L-bounded-index** (proved): selection retains the sorted order. The
  count for a directory is the number of earlier sorted identities in that
  directory, including earlier identities retained by the path exception.
  Every identity with the `eip8025_optional_proofs` path component is retained.
  If sorting fails, selection returns the exact same error.
- [C] **L-slice-deterministic**: `selectSlice t idx` depends only on `t` and `idx`.
- [C] **L-replay**: `replay r` recomputes the verdict from `r` alone and equals the original for deterministic runners.
- [T] every runner function in the library is total; IO drivers may fail only on IO errors, reported separately from verdicts.

### Informal correctness argument

**Claim.** A verdict checks the specified observable bytes against the pinned fixture record, and a failure record contains enough information to reproduce that comparison.

**Premises.** Verified release/corpus pin, locked Python dependency versions, deterministic selection/replay, and exact guest output encoding. Stateful fixture execution additionally requires a valid reconstructed pre-state and all prior dependent blocks.

**Argument.** Guest records are evaluated independently from their containing block's expected validity: the raw input and expected 43 bytes define the comparison. A checked InternalError is a failing verdict even if an unchecked fallback matches the expected bytes. FailureRecord retains the raw input, expected/actual bytes and checked outcome; replay reruns the same pure comparison. For stateful tests, induction over blocks maintains the full-state invariant after successful transitions. A skipped pre-fork block breaks that induction, so dependent Amsterdam blocks must be skipped too unless their authenticated pre-state is independently reconstructed. Request encoding omits empty lists and emits the other types in ascending
order. R10 accepts only strictly ascending recognized types with positive,
whole-item bodies, including the empty wire array when there are no requests.
The typed proof must show that decoding an encoded request recovers the
original five lists. The accepted-wire proof must show that re-encoding
recovers every accepted wire array exactly, including order and all bytes.

**Open obligations.** Implement and prove L-engine-constants with its §4 trace and failure cases and the checked engine result/error adapter (§10). Complete full fixture/exception-label adapters, public tier policy, guest verdict/replay wiring, transition policy and semantic malformed-input cases. On success, the internal record extraction and text wrapper are proved to give 43-byte expected outputs, exact record membership and the raw object-map traversal order. The sorted and bounded index laws are proved (§7). The remaining extraction obligation is in §10. The host authentication and linkage checks have deterministic regression evidence. Passing fixtures provides differential evidence; it is not a proof of module laws or a substitute for adversarial cases absent from the corpus.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Depends on:** `EthStateless`, `EthStateFull`
- **Used by:** nothing in the core; CI workflows and developers; benchmark packages may reuse its fixture parser.
- **Seams consumed:** `runStatelessGuestChecked`, `classify`, `deserializeStatelessInput`, `serializeStatelessOutput`, `executeNewPayloadRequest`, `encodeExecutionRequests` (`EthStateless`); the full-state `PreState` and state application (`EthStateFull`); `HashConsts.query`, `KeccakQuery` (`EthHash`, transitively); `executeBlock`, `executeBlockStandalone`, `Block` RLP decoding, `decodeTransaction`, `getLast256BlockHashes`, `BlockChain` (`EthBlock`/`EthFork`, transitively). R3 uses the standalone wrapper and its provider factory. R4 owns the engine driver's acquisition. Guest acquisition follows EthStateless R5 (F20).
- **Invariants relied on:** the checked runner reports every internal failure as `.error` (never as an output); every full-state `PreState` built from `pre` satisfies `Models` (from `EthStateFull`). **Guaranteed:** no verdict is derived from an oracle; required fixtures are never skipped for lack of an oracle; skipped items are counted and reported.

## 9. Open decisions

- **P1**, **P2**: the pin and the authority order this module enforces. R2's corpus facts are tied to P1; a new pin reruns the counts.
- **P4**: the weekly corpus verification job is this module's `local` tier on CI.
- **D10** (full-state instance, accepted): R3 and R4.
- **D14** (accepted): the verdicts report `classify` outcomes, which depend on the D14 constructors, including the named O13 faults. Error types are frozen per module once its failure-ledger entries close (DECISIONS B14, R11).
- **D3**: transition fixtures' BPO2 blocks are skipped, not executed.
- **D18**: no debt expected; JSON performance may need a streaming parser.
- Lean-native witness generator: resolved, DECISIONS Q7 (EELS host out of process for now).
- Transition-fixture pre-state: resolved, DECISIONS Q8 (skip and count).
- EEST exception-name mapping: resolved, DECISIONS Q9 (warning-only).

## 10. Gaps

- **R9 host report schema.** The reference checker and extraction verifier share the record/count traversal (§3). Stabilizing the host report schema remains open. Any schema change must preserve metadata checks, pin field names, deterministic selection and extraction-only scope.
- **Source provenance and extraction cost.** The verification CLI authenticates one private snapshot. It rewinds the same open snapshot for the optional Lean scan, which starts after metadata and count checks. The standalone host and Lean checks each authenticate their input archive. Keep `verify_fixture_archive.source_provenance` for now. Its tracked-content manifest detects hidden content, mode and kind changes independently of Git index flags and makes the source digest recomputable. The digest covers all tracked worktree files. It is evidence of inputs, not of binary correspondence. EthConformance owns the follow-up to replace the `source_provenance` manifest with a smaller and equally reproducible schema, reduce duplicated selection lists and measure report size and I/O costs. Preserve the binding between the archive digest and parsed bytes, and retain the hidden-edit regressions. This retention claims neither a D18 approval nor a guest cost result.
- **Selected fixture execution.** The early CALL and four transfer-log selectors check extraction at the pin (§4). Maintained guest execution and proof replay for those fixtures remain open.

- **Engine result/error adapter.** R4 catches only EELS `InvalidBlock` (`execution_engine/new_payload.py:152–153`); `InvalidTransaction` has a separate base class (`src/ethereum/exceptions.py:13,25`). The informal `Bool × FullChain` result in §5 cannot yet express all propagated payload faults or `InternalError`. Expand its checked adapter and exception mapping before implementation; internal failures must be spec-bug verdicts, and other faults must retain the pinned handler behaviour rather than all becoming `false`.

- **F20 engine acquisition.** Implement and prove L-engine-constants, including the §4 synthetic-oracle, failure-trace and repeated-run cases against the actual payload and block kernels. The acquisition equation and cases are pending independently of the result/error adapter above; documentation checks establish neither.

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Engine payload records and tiers.** Extraction counts guest records in both formats (R2), and at this pin both carry them: most payload records repeat the input of the sibling block record (67,685 records, 29,180 distinct inputs). R5 does not yet say whether `ci` takes the first *k* records of each format's directory separately or deduplicates by input, nor how `local` reports per-format and distinct executions. Settle this with the tier policy; R6 identities already distinguish the formats.
- **Recordless fixture entries [V, v21.0.6].** The authenticated archive contains 221 recordless block entries and 243 recordless engine payload entries (R2). Of these, 43 block entries have `expectException` and 65 payload entries have `validationError`. In each format, 178 recordless entries lack the respective marker. Of those, 162 are in `BPO2ToAmsterdamAtTime15k` tests and have recorded timestamps below 15,000. The other 16 are in `Amsterdam` tests (14 in `eip8282_builder_execution_requests`, one in `eip7002_el_triggerable_withdrawals`, and one in `eip7251_consolidations`). These are counts of archive fields and labels, not validation results.

  Every JSON path that contains a recordless block entry at `tests-zkevm@v21.0.0` is present at the current pin. Both pins contain the same 42 JSON paths per format in `for_amsterdam/cancun/eip4844_blobs`. The earlier archive had 216 recordless block entries without `expectException` on those paths (R2). None of the current entries on those paths is recordless. The comparison does not match individual test entries across releases. No path named in the current archive's metadata is absent, but a present file can still have no guest pairs.

  At `tests-zkevm@v21.0.0`, 237 Amsterdam block entries were recordless and had no `expectException`. The 1,199 recorded non-sentinel `false` guest outputs at that pin have schema `0x1501`. They count guest results, not block entries marked `expectException` (EthStateless §4). In the source at `e1a316a0`, the filler returns `None` when request bytes cannot be decoded or the parent header is unavailable (`packages/testing/src/execution_testing/specs/blockchain_stateless.py:868–916` [V]), but which cause applies to these entries is not established. The archive census does not explain why any pair is absent.
- **Guest records versus fixture blocks.** 138 records [V, v21.0.0] describe a payload different from the invalid fixture block (R2). The filler's rules for which payload is recorded (canonical rebuild versus modified block) are not documented upstream; this matters for anyone reading fixture ids as guest-test descriptions.
- **External-filler trust path.** `build_amsterdam_stateless_artifacts_from_t8n` writes `successful_validation = True` without running the guest ("Temporary trust path for external benchmark filling until Geth emits both stateless byte fields", `blockchain_stateless.py:944–951` [V]). All 53,419 fixtures in this release record `filling-transition-tool: 2.19.0` [V], which is believed to be the EELS t8n [I]; that path runs `run_stateless_guest` and asserts consistency with block validity (`execution_testing/evm_tools/t8n/result.py:193–230` [V]). That no record came through the trust path is inferred from this, not verified per record.
- **Missing fixture categories for the guest.** None exercise: >1 witness header beyond ~10 (31 records have ≥10; none near 256); a witness cycle or deep acyclic chain (O12, DISC-001); O2; an unknown transaction type inside a payload; `extra_data` of exactly 32 bytes in a guest record [I]; the previous-fork header in a non-parent position; a payload before the activation timestamp (fork-activation exclusion); `chain_id` values other than 1 except the chain-id tests. Deterministic probe inputs run through the pinned EELS supply non-fixture evidence for some of these (for example an unknown transaction type, deep RLP nesting and the legacy-`v` chain-id overflow); they are not fixtures and are not decisive.
- **Transition fixtures.** 162 pre-activation BPO2 blocks cannot be executed statefully (D3), so the stateful runner cannot reach the post-transition Amsterdam blocks of those tests without a pre-state reconstruction; they are skipped and counted (DECISIONS Q8). The guest runner is unaffected: its 222 transition records are self-contained (186 of them with a previous-fork parent header [V]).
- **Request decoding round trip.** The Lean decoder and both L-requests-roundtrip
  proofs remain open. The authenticated Amsterdam EIP-7685 engine fixtures
  `invalid_multi_type_requests.json` and
  `invalid_multi_type_requests_engine.json` each contain a payload whose
  requests are the five type-only blobs. Both expected error labels include
  `BlockException.INVALID_REQUESTS`. These entries have no guest bytes.
  Whether the consensus layer emits such blobs remains unchecked.
- **Oracle availability.** No oracle other than EELS is known to implement all of Amsterdam at this pin (2-D gas, BAL, EIP-8282); evm-sail's and SpecRef's Amsterdam coverage is unknown; native stateless validators' input formats may differ from `statelessInputBytes` and need adapters.
- **EELS host environment.** The oracle's `hashlib`/OpenSSL (RIPEMD-160 availability, keccak source) and recursion limit are host-dependent and not pinned; each oracle run must record them (R7).
- **Public tier inputs.** R5 `core` membership requires a committed registry of sentinel/O-row/unit/adversarial inputs: `FixtureId` alone has no outcome or registry-membership field. R5 `ci` leaves *k* unspecified, and the granularity of "fixture directory" needs a policy before freezing `selectSlice`. The implemented internal helper takes an explicit bound and uses the file’s containing directory; it does not choose a tier or alter the public signature. Guest-only registries and the agreed CI time-budget policy remain outstanding.
- **Dependent runners and replay.** `BlockchainFixture`, `EngineFixture`, `Verdict`, `FailureRecord`, `runGuestRecord`, `verifyPin`, `runTier` and `replay` remain unimplemented pending their actual provider types and checked guest path. The internal host report/index is extraction evidence and provenance, not a replay record or a conformance report.
- **Extraction refinement.** `Lean.Json.parse` is built from partial definitions, which the kernel cannot unfold. No Lean proof can therefore show that its successful object result satisfies `Raw.WF`, which would make the test IDs of successive rows strictly increasing. Closing this needs, for example, a total parser, a host-side argument or an explicit order check in `extractGuestRecords`.
- **Performance of the runner itself.** Parsing 6,905 JSON files (inputs up to 8.4 MB of hex) with `Lean.Json` is unmeasured; there is no Lean gzip, so extraction is scripted and must be covered by the pin check.
- **Witness generator** excluded: fuzzing new blocks depends on the Python host; there is no Lean statement that the fixtures' witnesses are *minimal* or *sufficient* beyond the recorded outputs.
- **Exception-name mapping** is warning-only (DECISIONS Q9); the table itself is unwritten, so the stateful runner currently checks only validity.
- **No conformance statement for consumers.** evm-asm/pancaketh guests are not run by this module; running their ELFs on the same records is out of scope and has no owner.
- **Re-pin to `tests-zkevm@v21.0.6` (GAPS-CROSSCUTTING X16; line citations in this item are at `59c1473d` unless marked).** (a) **Request decoding.** `decode_execution_requests` now decodes through `REQUEST_ITEM_TYPES` and `SszContainer.decode_bytes` instead of five per-type decoders, and rejects an empty per-type payload (a type byte alone) with `InvalidBlock` (`execution_engine/requests.py:173–218`; execution-specs PRs #3658 and #3669). R10 records the pinned check order and type-only rejection. (b) **Corpus statistics.** The archive census above updates the recordless-entry counts without running EELS. The R2 comparisons between guest outputs and fixture blocks (138, 60 and 39 records), the R11 ledger run and the other historical corpus observations in EthStateless §4 and X5 remain at their stated pins. The execution comparisons and ledger still need pinned EELS runs over both formats. (c) **Differential evidence.** The re-stamping and regeneration of driver catalogues listed in X16 is owned here, together with each owning module's changed-target drivers.
- **Host assembly (X16).** L-build and the §4 source controls cover the pinned host builder under P1 and CONTRACT §2/O5. Implement the host builder and codecs and port the source controls to `core`.
