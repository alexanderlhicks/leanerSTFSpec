# `EthStateWitness`: the witness-state backend

*Status: draft. The private concrete read provider, code database, standalone code read and W6 replay on a supplied eligible order are supplied, with the fixed-context read-memo and recorded-root laws. Date: 2026-12-24. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: interface findings F1, F4, F6, F7, F20 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: D5, D8, D18, D19 · questions: B1 (Q29/Q36), B4 (Q37), B15 (Q35), F6, F7, Q55, Q57, Q90, Q105, Q133, Q139, Q145, Q146; DISC-001, DISC-004.*

`ws:` = `forks/amsterdam/witness_state.py`. "[executed]" = run against the pinned EELS; "[inference]" = argued only. EELS `file:line` citations are at `59c1473d` except where marked and those listed in `STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0` (`tests-zkevm@v21.0.0`); verified observations are at `e1a316a0` unless marked as at `59c1473d` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthStateWitness` implements `PreState` from an execution witness (ARCHITECTURE §5.4), mirroring EELS `WitnessState`: a node DB and a code DB built from the witness, the parent header's state root, eager decoding (D19) at the reference's trigger points, trie lookups and the post-state root over the partial trie. It proves `Models` up to a computable collision and a separate data-availability progress theorem. It is the backend of the stateless guest (`EthStateless`).

## 2. Requirements

- W1. **Construction** (`stateless.py:272–286`). The guest takes the last validated witness header as the parent. It builds the node DB from `witness.state` (`ws:28–30`), reads `parent_header.state_root`, and builds the code DB from `witness.codes` (`ws:33–35`), in that order. Both builders hash through `KeccakQuery` (D5/F4). `NodeDB.Authentic` and `CodeDB.Authentic` are separate predicates established for the builders at `m := Id`. EELS initializes an empty address-to-storage-root cache and an empty decoded-trie cache (`ws:75–81`). Construction decodes no trie (W11). The Lean backend carries the caller's `HashConsts` (`emptyTrieRoot`, `emptyCodeHash`) under EthStateless R5 (F20).
- W2. **Read acquisition** (F6, O4 and `ws:75–94`). Under the fixed concrete
  Keccak interpretation, account reads and reached nonempty storage reads use
  one read-trie memo, keyed by root. On a miss, run the complete Q55 decoder in secured
  mode with byte default `b""`. It eagerly processes all reachable available preimages and
  preserves unresolved children whose preimages are unavailable (EthCommit
  C13–C17 and Q90). Insert the acquired trie after successful decoding and
  before key hashing, path lookup or leaf decoding. A later path or leaf
  failure leaves the entry in place. A failed acquisition inserts nothing, so
  a later call may retry. A hit reuses the acquired trie, not an earlier lookup
  result. Equal read roots can share an entry across account and storage reads
  or across addresses. An empty account root still reaches acquisition. The
  decoder returns an empty trie without consulting the node database, and W3
  still hashes the address key (`incremental_mpt.py:366–371,1046–1053`). W4 gives
  the distinct empty-storage rule. Read keys hash through `KeccakQuery` (D5).
  W10 gives the
  memo scope, and W6 keeps replay acquisitions separate.
- W3. **Account read** (`get_account_optional a`, `ws:96–110`). Obtain the
  parent state root's trie through W2 before hashing `a`. A decode failure
  ends the read before the key hash. `mpt_get` hashes `a` even for an empty
  account trie and then walks the path (`incremental_mpt.py:366–402`,
  `EthCommit.lookup`). A reached unresolved stub raises `AssertionError`
  with assertions enabled (`incremental_mpt.py:375`, O4(c)). Apply Q145
  (§7) to a reached acquisition or path error using the parent state root.

  If the path is absent, record `EMPTY_TRIE_ROOT` for `a` in the address cache
  and return `none`. If a leaf is present, run `EthStateCommit.decodeAccountLeaf`
  (SC5). Forward a leaf error as returned. Record the storage root for `a`
  and return the account only after the leaf decodes successfully.
- W4. **Storage read** (`get_storage a k`, `ws:112–127`). If the address cache
  has no entry for `a`, finish W3 first. Forward any W3 error in full before
  selecting a storage root. If the cached root is `EMPTY_TRIE_ROOT`, return
  `0` before invoking the decoder wrapper or hashing `k`.

  Otherwise obtain the selected storage trie through W2 before `mpt_get`
  hashes `k` and walks its path. A decode failure skips key hashing, and a
  reached stub fails before leaf decoding (O4(c)). Apply Q145 (§7) to a
  reached acquisition or path error using the selected nonempty storage
  root. An absent slot returns `0`. For a present value return the complete
  result of `EthStateCommit.decodeStorageLeaf` (SC6, EELS `rlp.decode_to(U256, leaf)`).
- W5. **Code read** (`get_code h`, `ws:129–137`, Q133). If `h` equals the supplied `EMPTY_CODE_HASH` (`HashConsts.emptyCodeHash`), return empty bytes before consulting the code DB. Otherwise look up `h` once. A hit returns the complete stored bytes, even if they are empty. A miss returns `.error (.missing (.code h))` with the full key, corresponding to the source `KeyError` (O4(d), B2). The read does not acquire constants, hash, check authenticity, use a trie or alter the table.
- W6. **Root replay** (`compute_state_root d`, `ws:139–202`, Q139). EELS replays the complete block diff in this order. The planned Lean entry is `STFSpec.StateWitness.computeStateRoot` (§5).
  1. Traverse `storage_changes.items()`. A cleared address uses `EMPTY_TRIE_ROOT`. For an uncleared address, run `get_account_optional` if the address cache lacks an entry, then take the cached root with `EMPTY_TRIE_ROOT` as the fallback. For every entry, including an empty slot map, freshly decode a secured storage trie with default `U256(0)`. Use `mpt_set_storage_slots` to apply nonzero writes before zero deletions, preserving slot order within each group. Record the resulting storage root (`ws:151–169`, `incremental_mpt.py:445–463`).
  2. Freshly decode the secured account trie with default `None` (`ws:171–178`).
  3. Traverse the Python set union `set(storage_changes) | set(storage_clears)` in its iteration order. For each address without an explicit account change, read its original account through `get_account_optional`. If the account is present, rewrite its leaf with the root from step 1 or `EMPTY_TRIE_ROOT` for a pure clear (`ws:179–190`). F7 governs agreement with the source traversal (W8).
  4. Traverse `account_changes.items()` in first-write order (`EthState` R6). Select the root computed in step 1 if present, otherwise `EMPTY_TRIE_ROOT` for a clear, otherwise the address-cache entry with `EMPTY_TRIE_ROOT` as the fallback. This root selection makes no account read. Pass the value and selected root to `mpt_set`. A `None` value deletes the account (`ws:192–200`, `incremental_mpt.py:405–442`).
  5. Return the state root from `mpt_root(state_mpt)` (`ws:202`, `fork.py:325`).

  The replay acquisitions in steps 1 and 2 do not consult or mutate a read
  memo entry. Prerequisite or original-account reads in steps 1 and 3 use W3
  and the ordinary read memo, with the read interpretation distinct from both
  replay defaults. The selected Q139 receiver gives an uncleared cold replay
  the optional original account with its storage root. It records the empty
  root on successful absence and uses that root for the patch. The quiet
  lookup supplies existing entries and the step-4 fallback. Q146 projects
  the fresh decoder error at the root passed to the reached acquisition (§7).
- W7. **History condition.** Step 4's default means EELS's root depends on which addresses were looked up earlier. `EthState` guarantees every address in `accountChanges` was looked up (`AccountWritesLookedUp`, `EthState` R32). Under that condition, at concrete Id with its stable hash interpretation, looking the account up again (deterministic, and certain to succeed because it succeeded before) gives the same storage root; the Id prototype does so and needs no mutable cache. This is a reachable-value argument, not a generic stateful/failing-query effect equivalence (Q55).
- W8. **Order.** W6 steps 1 and 4 use the B1 storage-address and account
  first-write orders. Step 1 partitions the stored slot order into nonzero
  writes followed by zero writes and keeps the order within each group.

  The candidate for step 3 enumerates eligible addresses once in ascending
  order. Form the eligible set from the union of the outer storage-patch
  keys and clear keys, then remove every explicit account-change key.
  A present empty storage map contributes its address. An explicit
  tombstone excludes its address.

  For distinct complete eligible schedules, prove that the complete
  successful roots or the complete guest O4 outcomes agree on a named
  reached concrete `Id` domain with its local premises. The existing
  collision alternative identifies two distinct eligible addresses with
  distinct address preimages and the same Keccak digest. Its proved
  premises include Q105, an explicit account-change key for every clear,
  common successful ordered storage preparation and fresh account decode,
  complete duplicate-free eligible lists, and a common explicit suffix
  whose writes agree with the diff. W9 defines the reached setter diagnostic
  and CONTRACT O4 defines its guest classification.

  Under matching schedules, compare the exact first reached typed result
  at the corresponding stage using that stage's projection. Include a
  failed original W3 read-trie acquisition and the Q145 results. On matched
  preparation and the process's filtered order, compare the ordered
  address-key projection after successful original W3 read-trie acquisition.
  Retain the full traces and identify any
  additional reached queries for encoded trie nodes. Q55 still requires
  exact query occurrence, preimage, answer, order and first-failure fidelity
  within each reached Lean action. Q146 governs the fresh acquisitions in
  W6 steps 1 and 2. Q55 owns the separate generic oracle coupling.
  Production step-3 order remains open.
- W9. **Typed witness failures are O4** and become `false` (`stateless.py:294`): missing root preimage, malformed reachable node, stub on a lookup/update path or collapsing onto a stub, missing code, and leaf-decoding failures (`EthStateCommit` SC5–SC6). Underlying Q55 query-monad failures propagate in their original channel until the caller's owning adapter; no new O4/O11/O12 projection is supplied.
  On a raw setter failure, retain the exact missing or unresolved hash.
  A malformed setter failure uses `.malformed (.node requestedRoot)`.
  Step 1 uses the selected storage acquisition root. Steps 3 and 4 use the
  parent account acquisition root. After earlier writes, the mutated trie
  can have a different root. Forward any earlier typed read or acquisition
  failure in full. Project only the first reached failure and retain both
  reached read tables.
- W10. **Read-memo ownership** (F6 and ARCHITECTURE §7). One witness backend
  owns one initially empty memo. The root is sufficient as the key only with
  the same immutable node database, caller constants and stable secured
  byte-default interpretation. A different scope starts afresh. Keep the
  memo outside semantic State, observed State and reversible transaction
  scopes. A child rollback does not roll back the memo, and a memo hit does
  not imply EVM warmth. W7 concerns the separate address-to-storage-root cache.
  The concrete runtime carries the memo in outer pure `StateM` for the one
  reached witness execution, using the existing `PreState` fields at that
  internal monad. A reached `KeccakQuery` call evaluates concrete `keccak256`
  and leaves the memo state as it was. EthStateless R5 owns the initialization
  and result projection. `PreState Id` remains the mathematical observer for
  Q57 and full `Models`. The private provider carries the trie memo and
  address table together. EthStateless R5 still owes the actual execution
  run. Q55 owns the generic effect, lifetime and first-failure refinement.
- W11. **Decode timing** (B4, D19). Construction decodes no trie. At a W2
  miss or a W6 replay acquisition, decode eagerly at the reached trigger.
  A malformed available node reachable only from an untriggered storage root
  gives no witness error. If root computation reaches W6 step 2, it acquires
  the account trie even without an earlier account read (`fork.py:325`). Any
  alternative precomputation must preserve the reached errors, precedence and
  observations (B15) and measure its additional work. The historical account
  thunk and fresh storage decoding in §5 are comparison baselines, not the F6
  policy.

## 3. EELS source map

In `WitnessState.compute_state_root`, `witness_state.py:149–178` builds
`new_storage_roots` during preparation. The read at `witness_state.py:189`
selects the computed root or the empty root for a step-3 account rewrite.
The private computed-root and selection laws for `replayBlockDiffPrefix`
are in §7.

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `forks/amsterdam/witness_state.py::build_code_db` | 33–35 at `59c1473d` | `STFSpec.StateWitness.CodeDB`, `CodeDB.map`, `CodeDB.Authentic`, `CodeDB.build` | Implemented. The array fold queries each complete byte string in input order and inserts it under the returned key. A later equal answer replaces the earlier value. Empty input produces an empty table. The private transport and authenticity laws are in §7. |
| `forks/amsterdam/witness_state.py::WitnessState` | 67–81 at `59c1473d` | Private `ProviderReadCache` and `cachedProvider` in `STFSpec/StateWitness/WitnessBackend.lean` | The concrete provider takes the fixed read context, parent root and code database from its caller. The initial address and trie tables are empty. EthStateless R5 prepares the node and code databases for the selected parent. The handoff to the fixed cache and provider, and witness execution, remain open. |
| `forks/amsterdam/witness_state.py::WitnessState._get_decoded_secure_trie` | 83–94 at `59c1473d` | Private `acquireReadTrie` in `STFSpec/StateWitness/WitnessBackend.lean` | The fixed-context memo reuses a stored trie or performs a fresh secured acquisition. A successful miss inserts the complete trie. A failed miss preserves the memo and the decoder error. |
| `forks/amsterdam/witness_state.py::WitnessState.get_account_optional` | 96–110 at `59c1473d` | Private `readAccount` and `cachedProvider.getAccount?` in `STFSpec/StateWitness/WitnessBackend.lean` | Runs `readTriePath` at the parent root, projects the reached Q145 error and runs SC5 on a present leaf. Success records the storage root or the empty root for account absence. The provider returns the result and both reached tables. |
| `forks/amsterdam/witness_state.py::WitnessState.get_storage` | 112–127 at `59c1473d` | Private `readStorage` and `cachedProvider.getStorage` in `STFSpec/StateWitness/WitnessBackend.lean` | Completes the account prerequisite on an address-table miss. Returns zero at an empty storage root. At a nonempty root it runs `readTriePath`, projects the reached Q145 error and runs SC6 on a present leaf. The provider returns the result and both reached tables. |
| `forks/amsterdam/witness_state.py::WitnessState.get_code` | 129–137 at `59c1473d` | `CodeDB.getCode` in `STFSpec/StateWitness/CodeDB.lean` and private `cachedProvider.getCode` | Standalone W5 read supplied (Q133). The provider lifts its complete result and retains both tables. The successful-read authentication law is in §7. |
| `forks/amsterdam/witness_state.py::WitnessState.compute_state_root` | 139–202 at `59c1473d` | Private `replayBlockDiffPrefix` (151–178), `replaySuppliedImplicit` (179–190) and `finalizeBlockDiff` (192–202) in `STFSpec/StateWitness/WitnessBackend.lean`. `replaySuppliedRoot` composes the phases. Private `projectWitnessReplayError` and `replayRootWithError` supply the W9 typed result. | The caller supplies the eligible step-3 order. Private `tracedSuppliedImplicit` records each reached W3 address key after acquisition and projects to the existing complete replay result. On success it records exactly the supplied address keys in order (§7). The W9 run equation preserves the successful root and both reached tables. Out-of-tree controls cover missing and malformed fresh storage roots, unresolved collapse and a complete sibling witness. The repository does not commit these controls. Production order (F7), the root-only helper and provider binding (Q139) remain open. |

EthStateless owns the guest producer for W1. EthCommit owns `build_node_db` and the trie decoder and lookup used by W2–W4. EthStateCommit owns `_decode_account_from_leaf` and storage-leaf decoding (SC5–SC6).

**External semantics.** `ethereum_rlp.rlp` decodes leaves (`EthStateCommit`). Python dicts preserve insertion order in W6 steps 1 and 4. Step 3 follows the process's Python set order. W8 specifies how F7 compares that traversal with a candidate schedule.

The storage-input model in `WitnessBackend.lean` describes the results of
EELS `src/ethereum/forks/amsterdam/witness_state.py:151–169` at `59c1473d`.
It selects the original or empty root, applies the ordered slot edits, and
projects the optional storage-root table before the fresh parent
acquisition. The reached-prefix law gives the root selected at
`witness_state.py:189` (§7).

## 4. Tests

- **EEST fixture area:** `amsterdam/eip8025_optional_proofs` (96 files): `test_witness_validation_state.py` (missing storage proof node, missing absent-slot proof leaf, missing delete auxiliary node, missing sender, absent-account and failed-call-target account nodes, extra unused node, unsorted but complete), `test_witness_validation_codes.py` (missing codes incl. 7702 markers and system contracts; extra and unsorted codes), `test_witness_state_{reads,writes,deletes,replay_order}.py`, `test_witness_headers.py`. Every other `blockchain_tests` area runs through this backend when executed as zkevm stateless fixtures.
- **EELS unit tests:** `tests/json_loader/test_witness_state.py` (`TestBuildNodeDb`, `TestBuildCodeDb`, `TestGetAccountOptional`, `TestGetStorage`, `TestGetCode`, `TestComputeStateRoot`, `TestCanonicalSecureTrieValidation`).
- **Historical corpus observation (recorded 2026-09-29).** A full `tests-zkevm@v21.0.0` corpus run found 234 inputs that reached an unresolved stub in `_trie_lookup` (`ws:73`) [executed at `e1a316a0`].
- **Code database.** `STFSpec/Conformance/StateWitness/CodeDBCallerProofs.lean` checks complete map construction, reconstruction and replacement, the separate predicate and the bare `Monad`/`KeccakQuery` builder through the library facade. `CodeDBGuards.lean` checks six complete tables from the pinned EELS builder [executed at `59c1473d`]. The inputs include empty input, empty code, duplicate code and byte lengths of 136 and 137. A stateful oracle checks the complete query trace and the final table when distinct byte strings receive equal keys.
- **Standalone code read (W5).** `CodeDBGetCodeControls.lean` checks the exact facade type and 10 guards. The guards cover complete hit bytes, a shadowed nonempty value at the reserved key, both effects of changing the supplied sentinel, and an empty hit versus absence at the same nonreserved key. They check all 32 bytes of the typed miss. `CodeDB.getCode` returns a plain `Except`, so its type rules out hash queries and query-history changes. Out-of-tree comparisons exercise the actual read on pinned EELS direct cases and the authenticated matched archive hit/miss under a standalone EXTCODECOPY handler. They do not execute the Lean guest or supply the real witness provider.
  The private equations in §3 cover the empty-hit versus absence distinction for
  every raw table. At a nonreserved hash, success with given bytes is equivalent
  to presence of exactly those bytes. The missing-code result with the queried
  hash occurs exactly when that table entry is absent.
- **Archived code read inputs.** `CodeDBGuards.lean` binds the length and SHA-256
  of two complete matched Amsterdam fixture inputs before calling
  `deserializeStatelessInput`. `CodeDB.build` receives the decoded code arrays.
  The guards compare the complete ordered arrays and each input and answer in
  the build query trace. The pinned EXTCODECOPY traces supply one target hash
  per input for `CodeDB.getCode`. The read returns the complete `60425000` bytes
  or the exact typed missing-code hash and leaves the query trace unchanged.
- **`core` `#guard` cases:** a malformed storage trie never accessed (accepted); a malformed account-trie node off every path (rejected, even for a block that reads no account before root computation); a storage read of an account without storage (no decode); account-trie delete whose collapse needs a stub sibling, with the insertion ordered before and after it (W8 step 4); a pure storage clear of an untouched-account address (step 3); `getAccount?` failure surfacing first in `getStorage`; missing code; history condition: a root computation whose `accountChanges` address was never looked up (EELS uses `EMPTY_TRIE_ROOT`; documents why W7's precondition matters).
- **F7 comparisons (W8).** For matching schedules, record the reached preparation and the process's filtered step-3 order. Compare the exact first reached typed result at the corresponding stage and the ordered address-key projection after successful original W3 read-trie acquisition. Retain the full traces. For differing complete schedules, use the complete root or guest O4 outcome as the comparison on the stated reached domain.
- **W8 preparation and root observation.** A cleared storage patch with no
  slot writes skips the original-account read during preparation and
  leaves the address table empty. Its supplied implicit address
  contributes one complete key, and the empty parent root is returned.
  The same patch without the clear reads the account once and records the
  empty root. On a cache that already records that root it contributes no
  key. A missing parent stops during fresh acquisition and retains empty
  observations and read tables.
- **W6 computed roots.** The prefix guard checks the complete roots of a
  present empty patch and a patch that writes one slot. Pinned EELS in normal
  and optimized Python gives the same complete roots and no computed entry
  for the clear without a patch. The Lean guard also checks a raw patch left
  out of the stored address order. That address and the clear without a patch
  select the same complete empty root.
- **W8 address observation.** A control reads two absent accounts in their supplied order, compares both complete address keys and checks both recorded empty roots. A missing original parent stops at the first address before any key and keeps both initially empty tables.
- **Differential:** against `EthStateFull` on complete witnesses (identical roots); against EELS `WitnessState` on random pruned witnesses (bug-finding).

- **Raw memoized reads (W2/W10).** Out-of-tree checks use the actual private
  read helper and the shipped decoder and path walker. They exercise an
  empty root, retries after a missing root, rejection of malformed RLP,
  reuse after a reached lookup failure and a present two-byte leaf. The
  partial-root and present-leaf checks compare the complete 83- and 38-byte
  preimages and digests with pinned EELS. Out-of-tree EELS source probes
  record full hash preimages and memo keys on cold and warm reads. The
  repository does not commit these checks or probes.

- **Private W3/W4 controls (Q145).** Out-of-tree controls run the supplied
  readers twice on each of seven pinned EELS cases. They compare full error
  hashes, the address entry and every acquired trie key. The cases include
  distinct parent, storage and malformed descendant hashes, a missing root,
  an unresolved child and the empty-storage return. Pinned EELS observations
  give the ordered Keccak calls on the first attempt and retry. The
  repository does not commit these controls or observations.

  Further out-of-tree controls check malformed selected paths and SC5/SC6
  leaf failures. They compare the retained trie memo and address table,
  including W4 forwarding a failed SC5 before storage work. The repository
  does not commit these controls. Committed same-module controls remain to
  add for eager off-path acquisition failure in W3, in W4's account
  prerequisite and after W4 selects a nonempty storage root. They also
  remain to add for the requested-root projection on a malformed selected
  path and for `.malformed .leaf` on reached SC5 and SC6 failures. Committed
  controls also remain to add for the full hashes in missing-root and
  unresolved-path results, for the ordered Keccak calls and both caches
  through a retry, and for a successful W3 prerequisite in W4 that keeps its
  address entry when the storage stage fails. Their expected values come from
  the reached stages and observations of pinned EELS.

- **Recorded-root control (W7).** The parent is the empty trie, so a first
  storage read records the empty storage root of an absent account. A code
  read contributes no address, an account read of a second address records
  its root, and a repeated storage read of the first address follows. The
  control checks the recorded values of both visited addresses, which are
  equal, and that an unvisited address has no entry.

- **F6 implementation controls to add.** Check fresh-backend isolation, reuse of
  an equal read root across addresses and read kinds, and a failed acquisition
  retried before any key hash. Check that a successful acquisition stays recorded
  after a later lookup or leaf failure. Include an empty account acquisition and
  address hash, the account prerequisite and empty-storage bypass, and eager checks
  of available nodes with unresolved children retained. Keep W6's fresh replay
  controls distinct from ordinary account reads during replay. Test that child
  rollback preserves the read memo without supplying EVM warmth.

- **F6 carrier evidence.** Out-of-tree ordinary proofs compare the complete
  ordered account and storage results for every finite supplied read sequence
  starting with an empty cache. They compare the actual `PreState` account,
  storage and code fields against fresh `Id` reads, with the same supplied
  error adapters and the fixed-context invariant. Local proofs for the
  lifted snapshot restore and the certified precompile restore preserve the
  reached outer state. These checks cover read results and the indicated
  restore actions. Integrated call selection, the guest caller,
  W6 replay and whole-guest agreement remain open. The repository does not
  commit the out-of-tree proofs.

- **Private F6 provider controls.** Out-of-tree controls call the actual
  account, storage and code fields in pure `StateM`. They check the empty
  startup, a cold storage prerequisite, a warm retry, complete error
  results and both reached tables. The code controls check the reserved
  hash, full bytes on a hit and the exact missing hash. A supplied root
  action checks forwarding of its result and cache effect. The repository
  does not commit these controls.

- **Archived storage reads (W3/W4).** `StorageArchiveGuards.lean` deserializes
  three complete Amsterdam inputs and checks the ordered node database queries,
  reached account leaf and complete secure read traces. For the matched absent
  slot, the complete proof returns zero and the incomplete proof reaches an
  unresolved child after the slot hash. A third input reports the missing root
  before hashing the slot. A direct read of slot 24 using the complete proof
  checks the present leaf and all 32 decoded bytes. These checks use fresh
  calls to the shipped providers. The integrated account and storage memo
  controls above remain open.

- **Singleton storage replay (W6).** Seven derived writes use the three
  archived inputs. Each write targets one slot of a present account with
  empty account changes and storage clears. The supplied original account
  and storage root come from the fixture's checked read. Successful cases
  compare the complete storage and account roots with pinned EELS and check
  the rewritten account leaf. They include insertion with an off-path
  unresolved leaf and deletion of a proved-absent slot. After the storage
  commitment, the test decodes a fresh account mutation trie before rewriting
  the account. A selected missing leaf stops after its sole mutation query,
  and a missing root stops before the slot-key query. Both failure modes
  skip the fresh account mutation trie and rewrite. These direct calls leave
  witness replay integration, read memo behavior, F7 and S2 open.

- **Concrete replay preparation (W6 steps 1 and 2).**
  `StorageArchiveGuards.lean` calls the actual private prefix using the
  authenticated complete-witness input above. Derived successful cases
  compare all bytes of the computed storage root, the parent trie root and
  original account leaf, and check both reached read tables. The cases
  cover the same write with a cold or warm prerequisite, an empty patch,
  and a cleared empty patch with cold or warm tables. A finite slot-order
  guard checks that the two groups retain their relative order. The
  private laws in §7 cover the first reached failure symbolically.

- **Storage input model (W6).** `storagePatchInputModelControl` compares the
  actual prefix table and model table with complete roots from pinned EELS.
  With an empty parent witness, two addresses write the same nonzero slot.
  Only the uncleared address records the original empty root. A clear
  without a materialized patch selects the empty root. The guard checks
  both computed roots, the missing entry and the reached account records.

- **Concrete replay on a supplied order (W6 step 3 and composition).**
  `StorageArchiveGuards.lean` checks the complete final root and both read
  tables for a present account with a computed storage root and for a
  cleared present account with the empty-root fallback. These cases use
  the complete archived input above and the singleton eligible schedule.
  A separate empty-trie control checks that the original account's
  absence leaves the root unchanged and records that absence in the
  reached tables. The ordinary laws in §7 cover the first reached failure.

- **Archived mixed witness replay (W6).**
  The private control in `STFSpec/StateWitness/WitnessBackend.lean` uses the
  13 complete witness node preimages and reached diff of Amsterdam
  `test_max_stack` for SSTORE at block index zero. The pinned blockchain and
  engine records supply identical input bytes. Two supplied orders for
  the seven implicit accounts each reach the complete archived post-state
  root. Starting from an empty read memo, the control checks all seven
  recorded address roots and the sole retained parent read trie. The diff
  contains two explicit account writes and 21 ordered slots across seven
  storage patches. The control checks the supplied-order replay on that
  archive projection. F7 and the production provider binding remain open.

- **Concrete replay finalization (W6 steps 4 and 5).**
  `StorageArchiveGuards.lean` uses the complete archived input above to
  check the entire final root and both read tables. The successful cases
  cover a computed root after a clear, a clear with a recorded root,
  recorded and empty fallback, and an explicit tombstone. The prepared
  trie can be supplied directly for these cases because each touched
  address has an explicit account change. The private laws in §7 cover
  the first reached setter failure and the final commitment.

## 5. Interface

The displayed `WitnessBackend` and thunk contracts are historical concrete Id
comparison targets. They do not specify the representation or public API of
the F6 memo. `CodeDB` and its W5 read are supplied separately.

```lean
-- public
variable {m : Type → Type} [Monad m] [KeccakQuery m]      -- D5; the guest uses m := Id
structure CodeDB where
  map : Std.HashMap Hash32 ByteArray
def CodeDB.Authentic (H : ByteArray → Hash32) (db : CodeDB) : Prop :=   -- F4: a predicate, not a field
  ∀ h c, db.map[h]? = some c → H c = h
def CodeDB.build (codes : Array ByteArray) : m CodeDB       -- keys through the oracle; Authentic keccak256 at Id
def CodeDB.getCode (consts : HashConsts) (db : CodeDB) (h : Hash32) : Except WitnessError ByteArray

structure WitnessBackend where
  nodes : NodeDB
  codes : CodeDB
  stateRoot : Hash32
  consts : HashConsts
  accountTrie : Thunk (Except WitnessError Ref)   -- Id prototype only; Id.run decoder via the existing TrieError/WitnessError adapter obligation
  -- Historical storage baseline: Id.run decoder per query, without read sharing.
def WitnessBackend.build (nodes : NodeDB) (codes : CodeDB) (root : Hash32) (consts : HashConsts) : WitnessBackend
def WitnessBackend.WF (w : WitnessBackend) : Prop   -- Id; complete obligations specified below
-- WF requires both concrete DB authentication predicates, coherent consts and
-- accountTrie.get equality to the existing TrieError/WitnessError adaptation of
-- Id.run (decodeRoot w.consts.emptyTrieRoot w.nodes w.stateRoot) (Q55).
-- build must establish all these obligations; the adapter/decoder are unimplemented.
def WitnessBackend.toPreState (w : WitnessBackend) : PreState Id   -- displayed record is the Id prototype

-- the theorems are stated at m := Id (Models is at PreState Id, D5)
theorem WitnessBackend.models (w) (σ) (hwb : WitnessBackend.WF w) (hwf : MathState.WF σ) (hc : CodeAuthentic σ)
    (hr : mathStateRoot σ = w.stateRoot) :
    Models w.toPreState σ ∨ (StateCollision w.nodes w.codes.map.toList σ).isSome
theorem WitnessBackend.progress_lookup (w) (a) (hwb : WitnessBackend.WF w) : LookupAvailable w a → ∃ r, w.toPreState.getAccount? a = .ok r
theorem WitnessBackend.progress_root (w) (d) (hwb : WitnessBackend.WF w) : UpdatesAvailable w d → ∃ r, w.toPreState.stateRoot d = .ok r
theorem WitnessBackend.refines_eels : ...   -- under AccountWritesLookedUp, same results as WitnessState on the same call sequence
```

The provider factory receives `consts` from its caller (F20); it does not acquire it. `WitnessBackend.build` stores that record, and `toPreState`/root/lookup consumers read `w.consts` through their existing backend argument, with local EELS notation rather than an additional constants argument. Establishing DB authenticity and constants/oracle coherence is still W1, not a consequence of the factory parameter alone.

Q57 binds the contextual lookup agreement to `ModelsLookups w.consts w.toPreState σ`.
The binary full `Models` theorem retains EthStateCommit's concrete `constsId`
interpretation; `WitnessBackend.WF` supplies `w.consts = constsId` to rewrite its
lookup conjunct to the stored record. This does not weaken authentication, the
Id-run decoder/thunk premise, arbitrary structurally WF/code-authentic model
quantification, root agreement or the collision alternative.

The private read stage uses an outer pure `StateM` table for one fixed
node database and constants record. Its callers supply the read root and
complete key. They still own account and storage routing and leaf adapters.

The private F6 `cachedProvider` supplies `PreState (StateM ProviderReadCache)`.
It takes the fixed read context, selected parent root, code database and a
root action in the same monad. The existing fields and their result types
apply at that monad. EthStateless R5 owns the reached execution run. The
mathematical signatures and Q57 predicates above retain their `Id`
instantiation.

**Generic decoder action lifetime (Q55; unimplemented).** The displayed
`WitnessBackend` record is the historical Id prototype, not a representation of a
generic `PreState m`. Its full WF contract requires `NodeDB.Authentic keccak256 w.nodes`,
`CodeDB.Authentic keccak256 w.codes`, `w.consts = Id.run HashConsts.query`,
and the thunk equality after the
existing TrieError-to-WitnessError adaptation of
`Id.run (decodeRoot w.consts.emptyTrieRoot w.nodes w.stateRoot)`; success premises
use that explicit Id-run expression. Defining/proving the adapter remains open.
Whenever W2 reaches decoding, the generic backend must run the complete
decoder action, including all eligible pre-RLP occurrence queries. `Thunk (m (Except WitnessError Ref))` stores
an action value: forcing and running it again repeats effects, rather than caching
an executed result. Generic successful-result ownership, lifetime and first-failure
sequencing remain open. The concrete F6 choice supplies no such effect law.
Read caches are distinct from W6's fresh storage/account decodes. The caller's
existing constants record is threaded unchanged; no decoder acquires it.

The planned generic entry points are independent of the historical Id record.
The factory receiver and the helper argument `β` remain open. The latter can
depend on `m`.

```lean
-- {m : Type → Type} [Monad m] [KeccakQuery m]
WitnessBackend.toPreState : … → PreState m
STFSpec.StateWitness.computeStateRoot : β → BlockDiff → m (Except WitnessError Hash32)
```

Q139 selects the root helper and its direct `Id` specialization. The witness factory
sets `stateRoot := computeStateRoot backend` for the supplied helper argument.


## 6. Data structures

| Type | Representation | Invariant | Persistence | Complexity |
|---|---|---|---|---|
| `NodeDB`, `CodeDB` | `Std.HashMap`, built linearly | `NodeDB.Authentic`/`CodeDB.Authentic` (keys are hashes of values; separate predicates, F4) | read-only shared | build expected O(n) + one keccak per entry |
| read-trie memo (F6) | Private `HashMap Hash32 IncrementalMPT` in pure `StateM` for the supplied raw read stage. | A hit agrees with fresh secured byte-default acquisition in its fixed backend context | A fresh cache per reached witness execution (W10, EthStateless R5) | Relative costs and replacement checks open |
| `ProviderReadCache` (F6) | Private pair of the address table and the read-trie memo | Initially both tables are empty. W7 owns the address-history premise. | Outer pure `StateM` for the supplied `PreState` fields | Reads reuse the underlying tables. |
| historical read baseline | Account thunk and fresh storage decoding | Compare stable Id results with fresh acquisition | Not the selected F6 representation | Repeats reached storage decoding |
| root computation | `EthCommit.IncrementalMPT` per changed trie | as `EthCommit` | functional, linear use | O(u · d) node rebuilds for `u` updates |

The historical storage baseline repeats work that the source shares by root
(`ws:87–94`). It is a comparison point, not an adopted production cost exception.

## 7. Contract and laws

- [C] **Code database (W1).** `build_eq_reference` proves equality to the
  ordered list fold for every `Monad` and `KeccakQuery`. `build_map` transports
  the complete build action through a map that preserves pure values, bind
  and the Keccak query on every complete input. `authentic_build_pure` proves
  `CodeDB.Authentic` for every input array and fixed `Id` query function.
  `authentic_build_id` specializes this to `keccak256`. For a concrete build,
  `lookup_build_id` identifies the last input whose digest equals the queried
  key, or absence when no digest matches. These private proofs use the pure
  `NodeDB` model and its map laws.
  The executable fold uses `CodeDB` and its own query and insertion step.
- [C] **Code read (W5, Q133).** The pure read accepts any supplied constants
  and raw code table. The read itself needs no coherence, authenticity or
  availability premise. The private branch equations in §3 give the exact
  reserved result and the exact nonreserved lookup. `getCode_success_authentic`
  proves that a successful result hashes to the requested word under a fixed
  query function, given table authenticity and agreement of the supplied
  empty-code hash with that function on empty bytes. `getCode_after_pure_build`
  discharges those premises when the table and constants use the same fixed
  `Id` query. The eventual provider can lift the complete result with `pure`.
  Provider agreement and availability need the separate premises below.
- [C] **Root action (W6, Q139, planned).** The witness provider's `stateRoot` field uses the complete replay action of `computeStateRoot` with its backend argument. A successful replay returns the complete hash of W6 step 5. Preserve the first reached typed witness error and the original outer query action (W9, Q55). The same result type specializes to `Id`. Backend arguments, error adaptation and replay observations retain their separate obligations.
- [C] **Agreement up to collision.** Use `EthCommit.decode_agreement` for the
  account trie and each reached storage trie, and `EthStateCommit`'s leaf round
  trips. In the historical `WitnessBackend.models` form, `WitnessBackend.WF`
  supplies authentication, constants coherence and Id-run thunk agreement. The
  actual F6 backend must establish the read-acquisition invariant below in
  place of that thunk premise. `ModelsCode` follows from the separate code-DB
  authenticity clause. Q57's stored-record lookup conjunct uses the §5 coherence
  rewrite on the Models branch. The obligations apply to arbitrary backend
  values satisfying the premises, not only to values returned by `build`.
- [C] **Progress / data availability.** `LookupAvailable w a` requires
  successful eager account-root decoding (including off-path nodes) and a
  resolved lookup path. When the lookup returns a leaf, that leaf must decode
  successfully. Storage lookup additionally requires successful eager decoding
  of its triggered storage root and a resolved slot path. When the slot lookup
  returns a leaf, that leaf must decode successfully.
  `UpdatesAvailable w d` requires `BlockDiff.WF` and read-before-write. In the W6
  replay order, each reached replay or read trigger requires successful eager
  decoding (W6 and W2). Every reached lookup path, every insertion or deletion
  path and the remaining sibling of each collapsing branch must resolve, and
  every leaf value inspected must decode successfully.
  This includes the account lookups reached in W6 steps 1 and 3. An empty slot
  map in step 1 or a pure clear in step 3 can still lead to a stub. The lookup
  then fails before it can inspect a leaf or proceed to a mutation (W3 and W9).
  A resolved path alone is insufficient when eager decoding finds a malformed
  off-path node. Authenticated absence is success (ARCHITECTURE §5.3).
- [R] **Concrete Id refinement to EELS:** under concrete Id, coherent constants and pinned-host premises, for any sequence of provider calls made by `EthBlock` execution satisfying `AccountWritesLookedUp`, each call's result (value, or failure) equals EELS's; hence the guest's boolean is the same (W9, W11).
- [C] **Raw read-memo laws.** The private empty memo satisfies the fixed-context
  invariant. Acquisition preserves it and returns the same result as a fresh
  secured decode. A hit returns the original table. A failed miss keeps the
  complete acquisition error and table. The raw read runs the existing hash
  lift and lookup after acquisition. A successful miss retains exactly its
  inserted table through every reached path result. On a sound memo, the
  complete staged read result agrees with a fresh concrete decode and lookup.
- [C] **Witness read errors (W3–W4, Q145).** At either reached trie stage,
  project `TrieError` to `WitnessError` using these equations.

  | Reached `TrieError` | `WitnessError` |
  |---|---|
  | `.missingRoot key` | `.missing (.node key)` |
  | `.unresolved key` | `.unresolved key` |
  | `.malformed _` | `.malformed (.node requestedRoot)` |

  The malformed payload identifies the root requested for the reached
  acquisition. A malformed descendant can have a different hash or no
  independent hash. A reached Q90 failure uses the same projection (O4(b)).
  Apply the table to the first reached acquisition or selected-path error
  after running its action once. Forward the complete SC5 or SC6 result
  when the read reaches that decoder, including `.malformed .leaf` on failure
  (O4(e)). W3 supplies the parent state root. W4 uses the exact nonempty root
  selected from the address cache on its storage route and forwards its
  prerequisite W3 error in full.

  Preserve the selected read's successful values, ordered queries, ambient
  failures and resulting trie memo and address cache (W2–W4, W9). The same
  W3 rule applies to the ordinary account reads in W6.
- [C] **Fresh replay acquisition errors (W6 steps 1 and 2, Q146).**
  Apply the table above to the result of the fresh secured decoder.
  Step 1 supplies the selected storage root, which can be the empty root.
  Step 2 supplies the parent state root. Each reached acquisition runs the
  decoder once with the supplied constants and node database. A malformed
  node or Q90 path-length failure returns the requested root. Missing and
  unresolved results retain the decoder's exact hash. A decoder error
  stops before trie writes or root computation for that acquisition.
  Forward any earlier W3 failure in full and any ambient query failure in
  its original channel. W9 owns the typed failure outcome. Setter errors
  have a separate contract.
- [C] **Concrete supplied-order setter projection (W9, Q139).**
  `replayRootWithError` runs `replaySuppliedRoot` on the supplied order and
  uses `projectWitnessReplayError` for the first failure. Its run equation
  leaves a successful root and the complete reached cache as returned by
  the replay. The storage and account mutation stages use their own
  acquisition root when they project a malformed error. The original
  account-read and both fresh-acquisition errors pass through in full.
  Pinned EELS `src/ethereum/forks/amsterdam/witness_state.py:151–202` fixes
  the phase order. CONTRACT O4 fixes the guest outcome. The concrete
  comparison uses the reached error premises for that phase.
- [C] **Concrete replay preparation (W6 steps 1 and 2).**
  `replayBlockDiffPrefix` uses the caller's storage-address and slot orders.
  The Q105 domain gives complete, duplicate-free orders. Within each
  storage patch, a stable partition puts nonzero writes before zero
  deletions. A clear selects the supplied empty root before any read.
  An uncleared miss runs W3 and retains its reached tables. The patch
  then acquires its storage trie freshly, even when its slot list is
  empty. The reached setter failure retains the address, storage root,
  slot and raw `TrieError`. The storage fold stops on its first error.
  After all storage patches succeed, the action acquires the parent
  mutation trie freshly with the same reached tables. Both acquisitions
  use the concrete `Id` decoder and leave the read memo intact. The
  result identifies the reached prerequisite, storage acquisition,
  storage setter or parent acquisition on failure.
  `replayBlockDiffPrefix_sound` preserves cache soundness at the original
  parent on every reply. Root selection preserves it through W3 when a
  read is needed. The storage fold uses the invariant at each reached
  patch, and neither a fresh acquisition nor a trie write changes the
  reached cache (EELS `src/ethereum/forks/amsterdam/witness_state.py:149–178`).
  `replayBlockDiffPrefix_keepsUnpatchedRecord` preserves the recorded root
  of a key absent from `diff.storageChanges` on success and on the first
  failure. No storage patch names that key, and root selection for another
  address leaves its record in place.
- [C] **Computed root support (W6 steps 1–3).** After a successful
  `replayBlockDiffPrefix`, `replayBlockDiffPrefix_computedRootPresent` gives
  a computed root entry exactly at each materialized patch address. The
  stored address order determines materialization. A present empty patch
  can therefore have a computed root entry. The private
  `replayBlockDiffPrefix_unmaterializedRoot` and
  `replayBlockDiffPrefix_absentRoot` laws give the caller's empty root when
  there is no materialized patch or the address has no storage-change entry.
  `replayBlockDiffPrefix_selectedRootsAgree` reduces equality of two selected
  roots to equality whenever at least one of the addresses has a materialized
  patch. Establishing that premise for reached writes to the same trie
  path remains part of the F7 comparison.
- [C] **Concrete replay on a supplied order (W6 step 3 and composition).**
  `replaySuppliedImplicit` takes the trie from preparation and the caller's
  eligible order. Each address runs W3 against the original parent.
  Authenticated absence keeps the trie and continues with the reached
  read tables. A present account is rewritten with the computed root if
  present or the supplied empty root. The first W3 error or raw setter
  error returns its address, the complete error and both reached tables.
  An ordinary append equation retains an earlier failure or starts the
  later list on the successful prefix's trie and reached tables.
  `replaySuppliedRoot` runs preparation, these implicit rewrites and
  finalization in that order. Each failed phase stops the composition
  with its reached tables. F7 governs selection of the production order.

- [C] **Storage input model (W6 steps 1–3).**
  `chooseStorageReplayRoot_toOption_eq_model` identifies the requested root
  at a sound memo with the original-account root for an uncleared patch or
  the empty root for a clear. `replayOrderedStorage_toOption_eq_model`
  projects the complete optional storage-root table from those roots and
  the materialized slot sequences. On a successful preparation,
  `replayBlockDiffPrefix_root_eq_model` selects the computed root of the
  last materialized patch for an address or the empty root if there is no
  patch. Equal selected inputs give equal complete roots. This projection
  drops error detail. The replay action returns the exact first
  typed failure and the reached memo.

- [C] **Private complete W6 observation (W8).** `tracedReplayPreparation`
  records each cold original-account key after its read trie is acquired.
  A clear or recorded storage root skips that key. The subsequent fresh
  parent acquisition contributes no key. `tracedSuppliedRoot` appends the
  reached implicit keys and preserves the exact preparation, implicit or
  explicit result and both read tables. Their erasure laws give the
  maintained actions. Explicit finalization contributes no original-account
  read. EELS `src/ethereum/forks/amsterdam/witness_state.py:87–94,102–110,151–202`.
- [C] **Private ordered W3 address observation (W8).**
  `tracedSuppliedImplicit` records each key after successful
  original-parent read-trie acquisition. Erasing the keys gives the
  complete replay result and reached read tables. A failed prefix returns
  only its reached keys, error and tables. A successful prefix appends the
  remaining observations. A sound memo and a successful fresh parent
  acquisition give the exact key for that address. A successful rewrite also
  establishes that the original-account read acquired its trie. On success,
  `tracedSuppliedImplicit_success_keys` gives exactly the supplied address
  bytes in order, including an empty schedule and repeated addresses.
  `tracedSuppliedRoot_success_keys` prefixes them with the preparation keys
  when complete replay succeeds. Source correspondence still requires matching
  preparation, first reached typed results and the supplied schedule. Q55 owns
  the separate full query trace.

- [C] **Concrete replay finalization (W6 steps 4 and 5).**
  `finalizeBlockDiff` takes the trie and read tables reached after step 3.
  On the Q105 domain its selected edits enumerate the exact
  `accountChanges` entries in `accountOrder`, including tombstones. For
  a present account, use the computed root if present, the supplied empty
  root for a clear, or the recorded address root with the supplied empty
  root as fallback. A tombstone supplies deletion without selecting a
  storage root. This phase makes no original account read. The first
  failed setter returns its address and raw `TrieError` without executing
  later writes or committing a root. After all setters succeed, commit
  the resulting trie with the supplied empty root. The concrete `Id`
  action returns both read tables unchanged on success and failure.
- [C] **Supplied replay memo soundness (F6, W6).** `replaySuppliedRoot_sound`
  keeps both read tables sound at the original parent on success and failure.
  Preparation and each reached implicit rewrite preserve soundness.
  Finalization leaves the reached tables unchanged. The law takes the
  supplied schedule and an initially sound memo.
- [C] **Private W3 and W4 read laws.** `readAccount_run` finishes the result
  of `readTriePath` with the complete reached trie memo. The address table
  gains an entry only on account success or authenticated absence.
  From a sound cache, `accountRead_of_openedLeaf` uses the exact opened
  account path and the RLP encoding domain of a present leaf. The provider
  returns the selected mathematical account or its absence. It records
  the root from the leaf or the supplied empty root on absence. It keeps
  other address entries and the soundness of the reached cache.
  `readCachedAccountWithRoot` uses the same W3 path and table update.
  Projecting away the optional root gives the complete thin account result
  and both reached tables. For a cold uncleared storage replay,
  `chooseStorageReplayRoot` uses the returned root or the empty root on
  successful absence. Its cold-path law identifies the same complete result
  and tables as the thin account read followed by a quiet lookup.
  `readStorage_empty` returns zero with the original trie memo after an empty
  root is selected. `readStorage_forwards_account_failure` proves that a failed
  account prerequisite returns its full error and both reached tables.
- [C] **Private F6 provider projections.** `ProviderReadCache.empty_sound`
  gives an empty address table and a sound trie memo at startup.
  `cachedProvider_getAccount_run` and `cachedProvider_getStorage_run` return
  the reader's complete result and both reached tables.
  `cachedProvider_getCode_run` gives `CodeDB.getCode` with the caller's
  constants and keeps the cache. `cachedProvider_stateRoot` gives equality
  of the root field to the supplied action on the full `BlockDiff`.
- [C] **F6 read-memo refinement.** `ProviderReadCache.Sound` requires each
  remembered trie to equal a fresh successful acquisition in the same fixed
  context. It also requires each remembered address root to agree with the
  fresh parent-account path and leaf adapter. The provider starts sound.
  `providerAccount_sound`, `providerStorage_sound` and `providerCode_sound`
  keep that invariant through each reached read. In particular, acquisition
  can populate the trie memo before a later lookup or leaf error.
  `providerAccount_result` and `providerStorage_result` give the exact fresh
  concrete results, including the read-local errors. Storage reads use the
  same root on a hit as a fresh account prerequisite would supply.
  `cachedProvider_getCode_run` gives the complete code result and cache.
  A failed acquisition keeps the memo and precedes the key hash (W2). The
  historical account thunk can retain a failed acquisition.
  `exactReadObservations_fromEmpty` composes these laws for finite read
  programs from an empty cache. Each next request can depend on the complete
  preceding reply. The cached run and fresh run give the same final value
  and ordered request/reply list, and the reached cache stays sound. A hit
  can omit acquisition queries. Whole runtime composition remains open. W6
  replay acquisitions stay fresh, and its prerequisite and original-account
  reads still use W3. Q55 owns the generic query-effect comparison.
- [C] **Mathematical agreement for reached reads (F6, S2).**
  Private `fullCachedRead_observations_of_reached` compares the cached
  read program with the matching mathematical view. At each reached
  request, the witness read must succeed and the mathematical observer
  must return the same value. From a sound entry cache, the two runs
  return the same result and complete ordered observations, and the
  reached witness cache stays sound. Success-only `ModelsLookups` and
  success of the reached calls also imply this local premise.
- [C] **Recorded roots of a read program (W7).** For each address,
  `recordedReadProgramRoots` gives the reached cache entry. If the fresh
  run visited the address in an account or storage request and the fresh
  account read records a root, the cached run records that root. In all
  other cases the previous entry remains. From an empty cache,
  `recordedReadProgramRootsFromEmpty` gives the fresh account result's
  optional root at visited addresses and no entry elsewhere. A code request
  contributes no address. The proof uses fixed-context cache soundness and
  compares ordered read programs. The actual block still owes the
  connection between reached reads and explicit account writes.
- [C] **Recorded roots through implicit replay (W7).**
  `implicitKeepsUnlistedRecord` preserves the recorded storage root at each
  address outside the supplied implicit order. The law holds for any initial
  cache, whether replay succeeds or fails. `orderedExplicitRootAfterImplicit`
  gives the same storage-root selection before and after implicit replay at
  each listed explicit write. Its premise is that every address in the
  implicit order has no explicit account change. In EELS the premise holds
  by construction, because the implicit loop skips each address in
  `account_changes` (line 182). EELS records roots by address and uses the
  table as a fallback during explicit replay
  (`src/ethereum/forks/amsterdam/witness_state.py:102–110,180–200` at `59c1473d`).
- [C] **Order laws.** Prove the reached F7 comparison for step 3 under W8 and establish step-1 independence. Slot iteration uses the diff's stored order within the nonzero and zero groups.

### Informal correctness argument

**Claim.** On the reachable execution trace, successful witness answers and ordered root updates agree with the full-state model or yield an explicit collision, while unavailable data produces the reference failure.

**Premises.** Authenticated node/code dictionaries, coherent `HashConsts`, the
F6 read-acquisition invariant, initial root agreement, code authenticity of σ,
the full code/node preimage set, EthCommit lenient decoding laws, immutable
pre-state queries and read-before-write for changed accounts. The historical
`WitnessBackend.WF` form in §5 uses the thunk comparison instead.

**Argument.** Build node and code dictionaries in input order with the reference's duplicate-key policy. Lookup authenticates the relevant path and updates the account storage-root cache. On a reachable trace, read-before-write records a storage root for every explicitly changed account. When replay uses that cache entry, the concrete Id provider can repeat the successful immutable read to obtain the same root (W7). Root computation processes storage addresses in the order retained in BlockDiff, with nonzero writes before zero deletions and slot order preserved within each group. EELS decodes the account trie afresh, applies the storage-root-only rewrites in its set order and applies the explicit account changes in first-write order. W8 gives the proof standard for comparing step-3 schedules. Induct over these operations, applying the path/update agreement or extracting a collision. Preserve original raw encodings of unchanged nodes.

**Open obligations.** Prove the reached F7 comparison in W8 and compose the W9 diagnostics with the guest before selecting the production step-3 order. Complete cache-history reachability and implement the collision extractor including σ's code bytes. Canonical full-state agreement is conditional; witness availability and host-resource compatibility cannot be deduced from the root alone.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Depends on:** `EthStateCommit`
- **Used by:** `EthStateless` (and `EthSecurity` in the security package).
- **Relies on:** `EthState`'s `AccountWritesLookedUp`, `BlockDiff.WF` and first-write `accountOrder`; `EthCommit`'s decoding, update semantics and agreement theorem; `EthStateCommit`'s leaf decodings.
- **Guarantees:** a `PreState` with `Models` up to collision, progress under availability, and EELS-equal accept/reject.

## 9. Open decisions

- D5 (broad scope, monad-parametric): node and code DB builds, key hashing in lookups, and root updates go through `KeccakQuery`; complete decoding follows Q55; the displayed thunk/backend is Id only, while generic `PreState m` action/result ownership remains open; the theorems are stated at `m := Id`.
- D8 (accepted): authenticated absence versus missing data.
- D19 (accepted): eager decoding from the reference's trigger (W11).
- Q133 (accepted): supply the named standalone W5 read before the backend (§5).
- Q139 (accepted): use the named W6 root helper and bind the provider field directly (§§5 and 7). The backend argument, factory receiver and error adapter remain open.
- Q145 (accepted): use the requested root for reached malformed trie errors in W3 and W4 (§7).
- Q146 (accepted): use the requested root for a reached malformed fresh W6 acquisition (§7). Implementation is tracked in §10.
- NEW-STATE-1 (from `EthState`): resolved: DECISIONS B1 (Q29).
- NEW-WIT-1: resolved: DECISIONS B1 (Q36). F7 separately governs step 3.
- NEW-WIT-2: resolved: DECISIONS B4 (Q37): no construction-time decoding (W11).
- F6 selects the shared concrete read policy and the internal runtime carrier (W2/W10). The private provider is supplied. Integrated refinement remains open (§10).
- F7 (comparison scope approved): use the reached comparison in W8. Production step-3 order remains open.

## 10. Gaps

- **Backend construction and provider code access** (W1, W5). The local
  code build and successful-read authentication laws are supplied in §7.
  Compose the authenticated databases, parent state root and caller's
  constants into a backend and bind the private provider at R5. The private
  code field uses the supplied constants and code table. Agreement, provider
  availability and guest error classification remain open.
- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Witness step-3 order (F7, W8).** Prove the reached cross-schedule result for the ascending candidate and the matching-schedule typed result and observation comparison. Compose the supplied W9 diagnostic with the guest O4 outcome. Production order, step-1 independence and generic oracle coupling remain open. A minimal example establishes step-4 order dependence [executed at `e1a316a0`]. No fixture in `tests-zkevm@v21.0.0` tests it on the account trie.
- **Generic action lifetime (Q55).** Prove sequencing at reached W2 decoder calls, successful-result ownership and lifetime, first-failure behavior and
  the adapter. Stable Id results do not prove generic stateful or failing-query
  equivalence.
- **History condition (W7).** The finite read-program law identifies all
  recorded roots. Relate the actual block's read history to that program
  and prove that every reached explicit account write has a recorded root
  wherever finalization needs the fallback.
- **Read-memo integration and refinement (F6).** The private provider binds
  W3–W5 and takes a supplied root action. Connect it to the reached runtime
  execution with the selected W6 action. The local read laws give the fresh
  account and storage results and preserve the memo invariant. Finite
  response-dependent programs agree with the mathematical read view under
  the reached success and observation premises in §7. Prove those premises
  on reached runtime calls, including the rollback scope. Keep W6 replay
  acquisitions fresh. Outer runtime construction and projection, relative
  costs, replacement checks, backend availability and W1/S2 remain open.
- **Witness read error projection (W3–W4, Q145).** The private readers supply
  the projection and ordering in §7, including the complete SC5/SC6 results.
  X1 tracks the individual O4 failure sites in the guest.
- **Exponential decode on DAG witnesses** (`EthCommit` C17) remains a host-resource question (DISC-004, DISC-001, O12 unresolved). The single-node RLP-nesting probes exceed guest SSZ admission and establish no admitted-guest divergence (DISC-001). Deep chains of trie nodes no longer give the recorded recursion-output divergence once every decode here is secured (Q90, below; EthCommit C17); executable memory costs remain separate. Q55's total mathematical baseline and any unselected B15 memo remain unreconciled with the remaining host-resource behavior.
- **Witness root replay (W6, Q139).** The private concrete composition
  takes an eligible order as input. Implement the root-only helper and
  bind the existing provider field directly to its partial application
  (§§5 and 7). The private concrete receiver supplies the Q139 account
  and root together on a cold storage lookup. The private W9 adapter
  supplies the root-only result for a concrete supplied order. The generic
  backend argument, factory receiver, F6 integration, F7 order and Q55
  observations remain open.
- **Guest projection of fresh replay acquisition errors (Q146).** The
  concrete preparation supplies the §7 projection and first-failure order.
  The guest adapter still owes the W9 projection to O4(b) for a reached
  `.malformed .securedPathLength`. Q55 owns the generic query channel.
- **No fixtures** for malformed nodes, cycles, non-canonical encodings, malformed account or storage leaves, or balance overflow from witness data.
