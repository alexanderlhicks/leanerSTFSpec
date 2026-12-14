# `EthCommit`: Merkle Patricia tries over bytes — mathematical root, witness decoding, partial trie, incremental root

*Status: informal specification, draft; §3 lists the supplied declarations and §10 the remaining work. Date: 2026-11-22. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: interface findings F4, F5, F16, F19, F20 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: D4, D5, D16, D18, D19, D20, D25 · questions: B3 (Q32/Q34), B15 (Q33/Q35), Q48, Q49, Q50, Q51, Q52, Q53, Q54, Q55, Q59, Q60, Q90, Q140; DISC-001, DISC-003, DISC-004.*

Abbreviations: `mpt:` = `merkle_patricia_trie.py`, `inc:` = `forks/amsterdam/incremental_mpt.py`, `ws:` = `forks/amsterdam/witness_state.py`. "[verified]" = read in the pinned source; "[executed]" = additionally run against the pinned EELS with `ethereum_rlp`/`ethereum_types` from the pinned environment; "[inference]" = argued, not tested. EELS `file:line` citations are at `59c1473d` except where marked and those listed in `STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0` (`tests-zkevm@v21.0.0`); verified observations are at `e1a316a0` unless marked as at `59c1473d` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthCommit` is the commitment layer (ARCHITECTURE §2, L1). It defines the hexary Merkle Patricia trie **generic over encoded keys and values** (`ByteArray → ByteArray` maps): nibbles and hex-prefix encoding, node types and their encoding, the mathematical root (`mathRoot` with `patricialize`), a typed trie-with-default used by `EthBlock` for transaction/receipt/withdrawal roots, the read-only node database, **eager** witness decoding (D19), the partial trie with hashed stubs, lookup/update/delete, and the incremental root. It knows nothing about accounts (D16, D20): account and storage encodings and the state root are in `EthStateCommit`.

## 2. Requirements

### 2.1 Nibbles and hex-prefix

- C1. `bytesToNibbleList` splits each byte into high then low nibble (`mpt:395–404`).
- C2. `nibbleListToCompact x isLeaf` (`mpt:360–392`): flag nibble `2·isLeaf + parity`; even length → `[16·flag]` followed by nibble pairs; odd → first byte `16·(flag) + x[0]`, then pairs. Precondition: every element `< 16` (EELS does not check; the Lean type carries it).
- C3. `compactToNibbles` (`inc:852–882`) is the decoder used on witness data, and is **lenient** [executed]: it reads `isLeaf` from bit 1 and parity from bit 0 of the first nibble and **ignores bits 2–3**; for even parity it **ignores the low nibble** of the first byte; it raises `IndexError` on an empty input. So `0xf1 0x23` decodes to leaf path `[1,2,3]`, and `0x0f` to an empty extension path (which C14 then rejects). The Lean decoder must return exactly these results and fail exactly with `.malformed .compactEmpty` only on raw empty input (Q48). The later empty decoded extension path still belongs to `.malformed .pathEmpty` at `inc:952` (C14).
- C4. `commonPrefixLength` (`mpt:350–357`).

### 2.2 The mathematical root

- C5. `EMPTY_TRIE_ROOT = keccak256(rlp(b""))` = `0x56e8…b421` (`mpt:71–75`). In Lean it is `HashConsts.emptyTrieRoot` (`EthBase`; D5), acquired through the oracle at the caller-owned F20 boundary and passed to the operations that need it (`decodeRoot`, `rootHash`, `mathRoot`). The literal is its value at `m := Id` only (`HashConsts.literals`, `EthBase`), and `EthHash` checks that `HashConsts.query` at `Id` yields it (`EthHash` §7).
- C6. `encode_internal_node` (`mpt:213–249`): `none ↦ b""`; leaf `↦ (HP(rest, true), value)`; extension `↦ (HP(seg, false), subnode)`; branch `↦ 16 subnodes ++ [value]`; if `len(rlp(·)) < 32` the **unencoded structure** is returned (inlined in the parent), else `keccak256(rlp(·))`.
- C7. `patricialize obj level` (`mpt:507–581`): empty → `none`; one key → leaf with `key[level:]` (possibly **empty**: valid, e.g. below a branch at level 63 of a 64-nibble key); if all keys share a non-empty prefix from `level` → extension over the longest common prefix; else a branch whose value is the key ending at `level` (if any) and whose children are the recursive results at `level + 1`. EELS picks an arbitrary first key (`next(iter(obj))`); the result is independent of the choice (§7.3). The Lean definition takes an `ExtTreeMap Nibbles ByteArray` and an explicit
  `PatricializeDomain obj level` proof (Q50): every full key reaches `level` and
  every consumed prefix agrees. Every finite map starts at zero. Keys/values may
  be empty, lengths odd/arbitrarily finite and keys prefix-related. No behavior
  for a direct outside-domain helper call is selected.
- C8. `root` (`mpt:478–504`): `r = encode_internal_node (patricialize (prepare t) 0)`; if `len(rlp r) < 32` return `keccak256(rlp r)` else `r` (already the hash). The empty trie gives C5. Q50 separates the caller's F20 acquisition from
  local execution: `mathRoot emptyRoot ∅ = pure emptyRoot`, with no new local
  query or local oracle failure. Concrete Id/pinned-root equality requires
  coherent supplied constants plus complete assembled-node `Encodable` and
  host premises; it is not equality of the entire Python/local generic trace.
- C9. `_prepare_data` (`mpt:407–448`): encode each stored value once (`encode_node`, C10); stored `None` fails before encoding (`:435`), and exact empty encodings fail next (`:439`); only then hash a key if `secured` and convert it to nibbles. No stored default or invalid value is filtered. Q53 supplies the separate `Trie.PrepareSafe` proof from `TrieValue.Valid`; `NoDefault` does not supply it. The initial typed preparation/root domain is explicitly `secured = false`; secure traversal, collisions and source-history coupling remain open (§7).
- C10. `encode_node` (`mpt:252–269`) dispatches: `Account` → `encode_account` (owned by `EthStateCommit`, needs the per-address storage root/callback); `Bytes` → identity; otherwise `rlp.encode`. `TrieValue.encode` is total on Lean values, with source agreement only on concretely interpreted valid supported non-`None` values (§7.0.3). EthBlock owns its actual transaction/receipt/withdrawal encodings. A bare `Account` has no context-free instance supplied by this contract.
- C11. The typed trie (`mpt:274–347`): a map with `secured` and an arbitrary supplied `default`; `trie_set` compares by lawful value equality with that default and **erases** on equality, otherwise inserts without encoding, validity checks or hashing (`:334–338`). `trie_get` returns the default when absent; `copy_trie` is a shallow copy (identity on a persistent Lean map). Setters preserve `NoDefault` when it holds, but may retain invalid nondefault values; preservation of `PrepareSafe` has the exact iff in §7.0.3. EthBlock's three tries are unsecured with default `None` (`forks/amsterdam/vm/__init__.py:101–111`); their root calls (`fork.py:326–329`) must compose preparation with C8 using the supplied F20 empty root.

### 2.3 Node database and eager decoding (D19; CONTRACT O4)

- C12. `build_node_db` (`ws:28–30`) keys every witness entry by `keccak256(entry)`, folding in input order with **last entry wins**. In Lean `NodeDB.build` hashes through the oracle (monadic, D5/F4), so authenticity is the separate predicate `NodeDB.Authentic H db` (every entry `b` under `h` has `H b = h`), which `NodeDB.build` establishes at `m := Id` with `H := keccak256`. Repeated identical entries are harmless; different entries with the same digest must preserve last-write behaviour and yield a collision in the security proof. Extra entries are allowed (fixture `test_validation_state_extra_unused_trie_node`), subject to C16(f).
- C13. `decode_witness_to_mpt db r` (`inc:1016–1065`): if `r = EMPTY_TRIE_ROOT`, the empty trie **without consulting the DB** (`inc:1046–1051`); else `db[r]` (missing → `KeyError`, O4(a)) and decode it. Q55 makes complete decoding a generic `KeccakQuery` action: `decodeRoot emptyRoot db r`, with the caller's existing `HashConsts.emptyTrieRoot` (F20). Empty-root bypass returns `pure (.ok none)` without DB lookup or local query; missing root returns the existing typed error without a local query. The wrapper only packages a successful root with `secured`, preserving decoder effects and failures. Q90 (supplied at `59c1473d`, §3): with `secured := true`, after a successful complete decode, a decoded occurrence that fails a secured path-length check (`securedPathsOk`, `inc:987–1013`) returns `.malformed .securedPathLength`, with no query and every decoder effect retained; an unsecured decode is unchanged.
- C14. `_decode_witness_node bytes` (`inc:910–984`), in this order: compute `keccak256(bytes)` iff `len ≥ 32` (cached, C18; Q55 requires exactly one `KeccakQuery` on the complete newly entered raw preimage before whole RLP parsing, retaining its actual answer verbatim; an incoming DB key never supplies that answer); RLP-decode (failure → O4(b)); a byte string must be empty (→ empty node) else malformed; a list of length 2: first item must be a string (list → `.malformed .compactPathList` at `inc:939`, Q52), then `compactToNibbles` (C3); **leaf**, only after successful compact decoding with the leaf flag: the second item must be a string (list → `.malformed .leafValueList` at `inc:944`, Q52) (any value, including empty [executed]); **extension**: path must be non-empty, child resolved by C15 must be a branch **or an unresolved stub**; a list of length 17: resolve the 16 children, value = item 16 if it is a string, **otherwise the empty value** [executed]; require `occupied ≥ 2` where stubs count as occupied and the value counts iff non-empty; any other length is malformed.
  Whole RLP decoding at `inc:929` must succeed before either field-shape check; malformed second fields or trailing bytes therefore win over Q52. Raw empty compact bytes fail with `compactEmpty` before interpreting item 1, while an empty decoded extension path fails with `pathEmpty` before child resolution. A descendant failure propagates unchanged through `inc:953` before the parent child-kind check at `:954`. Branch item 16 remains lenient; `leafValueList` belongs only to a two-item leaf. The complete C14 dispatcher is implemented in §3; WitnessError/guest adapters remain unimplemented.
- C15. `_resolve_child_ref` (`inc:885–907`): an empty string → no child; a string of length ≠ 32 → malformed; a 32-byte string present in the DB → decode that entry (recursively, eager); absent → an **unresolved stub** `HashedNode h` (not an error); an inline list → decode `rlp.encode(list)`.
- C16. **Accepted non-canonical encodings** [executed; each reachable only with a trie that no canonical state produces]: (a) hex-prefix flag bits 2–3 set or a non-zero padding nibble (C3); (b) an inline child whose RLP is ≥ 32 bytes (it is then given a cached hash, C18); (c) a hash reference to a DB entry shorter than 32 bytes; (d) a branch value that is a list (read as empty); (e) a leaf with an empty value or a path whose length does not match its depth; (f) a child reference equal to `EMPTY_TRIE_ROOT`: if the DB contains the entry `0x80`, it decodes to **no child**, otherwise it is a stub — so adding the "unused" entry `0x80` can turn an accepted witness into a rejected one (occupancy drops below 2) [executed]. The Lean decoder must reproduce these outcomes exactly (P2), and the agreement theorem (§7.4) covers them through its collision disjunct.
- C17. **Cycles and sharing.** EELS recurses without a visited set: a reference cycle ends in `RecursionError`, caught as `false` (O12, classified O4 by CONTRACT); the Lean decoder tracks the hashes on the current path and returns `malformed` on a repeat. A DB built by C12 can contain a cycle only through a Keccak fixpoint chain, which cannot be ruled out in Lean without an assumption, so totality needs the check (ARCHITECTURE §5.4). A **shared** hash reached along two paths is decoded twice by EELS; on a DAG-shaped witness this is exponential in depth (16 identical children per level) [inference from `inc:885–907`]. Memoising completed, validated decodings must preserve mathematical decoding and raw encodings (§7.6). This is the DAG memo of DISC-004/B15, internal to one `decodeRoot`; it is not the backend read-trie memo of `EthStateWitness` (F6). Q55's mathematical traversal baseline has no completed-node memo: repeated sibling references are distinct occurrences. B15 does not select a memo here; effect suppression, shared stateful answers and path-dependent cached failures require explicit refinement premises. Its effect on host-resource acceptance requires D14/O12 treatment. Deep acyclic inputs can exceed Python's recursion limit in EELS (the guest-process limit is 100,000; py_ecc raises it, and 12,288 applies only after `import ethereum`). For chains of trie nodes the limit no longer decides the guest output: a chain beyond the secured bound (C13, Q90) is `.malformed .securedPathLength` here and `AssertionError` or `RecursionError` in EELS, all `false` at the guest. The current-path set is persistent: each level shares its parent's set and adds O(log d) nodes, so a chain of depth d costs O(d log d) memory rather than O(d²) (`scripts/DecoderDepthBench.lean`; DISC-001). The path check does not bound RLP nesting inside one node's branch value, but the recorded direct-decoder probes exceed guest SSZ admission and establish no admitted-guest divergence or guest depth-limit policy (DISC-001). Cross-node chains, DAG expansion and other host-resource questions remain separate (O12 unresolved). Measurements and the input-domain analysis are owned by DISC-001.
- C18. **Cached encodings.** A decoded node keeps its original bytes and, iff they are ≥ 32 bytes,
  their hash (`inc:925–927`, `:948–949`, `:960–961`, `:979–981`). Source child embedding
  (`inc:290–316`) uses empty bytes for none, the supplied hash for a stub, and an unmodified
  cached hash verbatim; otherwise it reencodes current fields with the C6 inline/hash rule.
  Nominal Enc omits source dirty state. Concrete source agreement therefore retains compatible
  dirty/cache/current-field premises; it is not arbitrary-source cache or generic-action equality
  (§6/§7.6).
- C19. **Visited nodes lose their cache.** Insert/delete invalidate every visited resolved node
  before dispatch (`inc:234–240`, `:483`, `:687`), including a mismatching no-op delete; off-path
  nodes retain their complete fields/caches. Invalidation clears `_hash` and `_rlp`, not `_dirty`.
  Reencoding visited current fields can change a noncanonical root even after a no-op delete
  [executed]. Functional rebuilding must preserve this semantic invalidation, but must use the
  actual source case constructor: matched insertion extensions and split suffixes are retained,
  not globally normalized through mkExt. Strict completion, lazy realization or private working
  state is internal under B15/Q33 (§6); an Id value relation does not prove equal source partial
  mutation/witness state or generic query/failure order. C24 states the literal no-change/dirty
  guard.

### 2.4 Lookup (guest path)

- C20. Q59 supplies a total `lookup` on every finite bare Ref/Nibbles input. An absent node returns absence. A reached stub returns `.unresolved h` before key exhaustion. A leaf returns its complete value, including empty as present, if its path equals the remaining key. An extension compares its path with the clipped key prefix and descends only on a match, including for empty paths and ext-to-leaf/ext. A terminal branch returns its nonempty value or absence before checking children. A nonterminal branch follows the selected child and drops one nibble. Only a reached out-of-range selected slot returns `.malformed (.branchIndex i children.size)`, where `i < 16` and `children.size ≤ i`. The walk ignores raw/cache fields. It checks only the selected slot and imposes no occupancy, arity, cache or WF invariant. Structural proper-child descent handles matched empty extensions (§3).

  The source comparison at `59c1473d` uses the bare walk in `mpt_get` (`inc:371–402`). It supplies an actual prehashed Hash32 to an unsecured carrier, which splits it into 64 nibbles. The source recorder skips dirty nodes (`inc:252–253`), so the driver can observe the bare walk on supplied raw/cache fields. Value and stub correspondence uses valid selected accesses and the source-class and host premises in §3. The Python `IndexError` at the selected list access (`inc:399`) tests the Q59 adaptation separately. Generalized odd and empty Nibbles keys are Lean equation cases.
- C21. The pinned `mpt_get` walks the carrier's tree and returns its encoded value or absence (`inc:352–402` at `59c1473d`). The carrier has fields for `secured`, `default`, `root_node` and `witness` (`inc:114–127`). On a secured carrier it hashes the key before the walk. It calls `_record_witness` at each reached ordinary node and asserts on a reached stub first. The recorder can compute cache fields and add a witness entry for a clean node (`inc:243–257,316–349`).

  The guest's `WitnessState` decodes and caches secured tries and handles leaf decoding and defaults (`ws:83–127`). The host also uses the wrapper to collect accessed nodes (`stateless_host_exec_witness.py:83,115`). The supplied Lean `lookup` covers the bare walk. Secured queries and witness/cache effects of the source wrapper require separate correspondence (§10).

### 2.5 Update, delete, root (guest path)

- C22. `mpt_set m key value storage_root` (`inc:405–442` at `59c1473d`) hashes the whole key if
  secured and converts the result, or the unsecured key, to nibbles before comparing the value
  with the default. Equality selects an empty encoding. Otherwise an Account requires the supplied
  storage root (`inc:427–429`), nondefault `None` raises `AssertionError` (`inc:430–431`), and
  other values use `encode_node` (C10). An empty encoding deletes and a nonempty encoding inserts.
  The already-encoded Lean API maps `none` and `some ByteArray.empty` to deletion after the same
  secured key query. Direct C23 insertion accepts empty bytes and inserts them. The
  `mptSet_emptyEncoding` action equation covers the nominal secured/root carrier (§7.0.10).
- C23. **Insert** (`inc:466–670`; Q60): empty → a leaf with the exact remaining path/value, even
  empty value; reached stub → `.unresolved h` at invalidation before exhaustion; equal leaf path →
  replace exact value; otherwise split into the source branch and optional common-prefix
  extension, with exhausted remainder stored as branch value. A matched extension recurses into
  its child and retains that extension constructor, including an empty path and leaf/ext child;
  split suffixes reuse the old child when one segment digit remains and otherwise wrap it in the
  source shorter extension (`inc:578–589,614–623`). No transitive/eager merging is imposed. A
  terminal branch stores the exact value before bounds. A nonterminal branch accesses only its
  actual selected digit: an in-bounds short/oversized array recurses and retains all other slots,
  while a missing slot yields `.malformed (.branchIndex digit children.size)` at that access
  (`inc:664`). Maximal common-prefix selection excludes the split collision on differing
  remainders (`inc:578,625–637`); the explicit raise at :637 survives `-O`; this is structural
  source reasoning, not a global WF admission. Complete Enc/cache realization is separate from
  these construction cases.
- C24. **Delete** (`inc:673–777`; Q60): empty → empty; reached stub → `.unresolved h` before
  exhaustion; leaf → removed iff its complete path equals the remainder, otherwise retained with
  visited-cache invalidation. Mismatching extension stops; matched extension recurses, drops a
  vanished child, or merges one immediate resulting leaf/ext segment; other children follow the
  actual source identity/dirty guard (`inc:735–737`, bypass `:738–739`), after immediate leaf/ext
  merging (`:721–732`). Terminal branch with already empty value returns before collapse; clearing
  a nonempty value enters collapse. Nonterminal branch checks only the selected actual slot
  (`inc:761`): missing yields `.malformed (.branchIndex digit children.size)`; in-bounds access
  recurses. Collapse is bypassed only when `new_child is old_child` AND that surviving child is
  not dirty (none has no dirty flag; guard `inc:769–771`, bypass `:772–773`), not when
  shapes/values merely agree. Otherwise retain the updated slot and enter C25. Nominal Enc does
  not represent `_dirty`: constructor/shape/source laws require an explicit compatible finite
  nonaliasing represented source-state/cache premise; arbitrary initially dirty source trees are
  not automatically covered.
- C25. **Reached collapse** (`inc:780–821`; Q60): count all actual non-None children and the
  nonempty terminal value, without renumbering or pruning slots. Zero occupancy yields `.malformed
  (.occupancy 0)` only when changed deletion actually calls collapse (`inc:786`); an already empty
  terminal branch or a source-guarded no-change branch skips it. With one child and empty value,
  first perform applicable source-staged witnessing (`inc:790`): stub → `.unresolved h`
  (`inc:248`), and any underlying query failure wins before index classification. After successful
  witnessing, actual survivor position ≥ 16 yields `.malformed (.collapseIndex index)`; 16–255
  adapts successful Python nonnibble paths, while ≥ 256 also covers its byte-constructor failure
  (`inc:791`). For index < 16, prepend that bounded digit to a leaf/ext path or create a one-digit
  extension over a branch, retaining source fields/children. No children plus nonempty value →
  empty-path leaf; otherwise retain the complete branch, including positions ≥ 16. Decoder C14
  occupancy < 2 is distinct. The original zero assertion is unreachable only under appropriate
  canonical progress premises, not all bare inputs. Collapsing onto a stub explains the existing
  auxiliary-sibling witness requirement; no eager arity 16/occupancy/WF guard or unconditional
  query-free collapseIndex equation is authorized.
- C26. **Order sensitivity.** C25 can fail when the sibling set has shrunk to a single stub; the
  success of a mixed sequence of inserts and deletes depends on order [executed:
  delete-then-insert fails, insert-then-delete succeeds on the same trie]. Whoever sequences
  updates (`EthStateWitness`) must reproduce EELS's order.
- C27. `mpt_root` (`inc:824–849`): empty → `EMPTY_TRIE_ROOT`; if the root's reference (C18) is bytes it is the root, else `keccak256(rlp ·)` of the inline structure — the same rule as C8.

### 2.6 Host-side items

- C28. `build_mpt`/`_build_mutable_tree` (`inc:130–231`) build a mutable tree from a full map exactly as `patricialize`. `buildMpt m` must satisfy `represents (buildMpt m) m` with no stubs. The source uses `Witness` and `_record_witness` to collect node preimages for the host (`inc:106–111,243–257`). The recorder skips dirty nodes. A clean node contributes an entry when its computed hash is present and the witness has no entry for that hash. The guest shares the recorder through lookup (C21) and collapse (C25). Correspondence of these effects remains open.

### Clean-entry mutation realization (C19/C24/C25; Q60)

Private workers may carry change metadata separately from the public Ref; the
supplied deletion realization is described in §3.
Treat supplied bare inputs as clean for dirty-guard purposes. Changed tracks the
source constructor/change event, not equality of node shape, values or Enc: insertion
replacement is still a change even when the new bytes equal the old bytes. A semantic
no-op preserves structural fields and the selected constructor and reports false,
but every visited resolved node still follows C19 cache invalidation/realization.
Off-path fields/caches remain untouched. No-op never licenses restoring visited raw/hash.

Deletion drops a vanished child and performs an immediate leaf/ext splice before
checking the extension no-change guard. Other extension results and branch child
returns use the private change indication. An already empty terminal or unchanged
child bypasses branch collapse; clearing a nonempty terminal or a changed child
enters reached mkBranch. Cache-only invalidation does not itself select collapse.
A precise correspondence theorem relates this clean-input realization to source
identity and dirty state; arbitrary initially dirty source trees/history are not covered.
Private working cache/timing choices under B15/Q33 remain explicit future obligations.

Before deletion passes a survivor to supplied mkBranch, its private realization
must preserve the source's consulted descendant encodings and query effects
(`inc:305–316`). Representing visited-cache invalidation merely as a hashless Enc
with empty raw on retained descendants does not establish that relation: the source
can recompute and hash a long descendant, while childRef uses its supplied Enc.
The B15/Q33 cache/dirty realization and its ordinary correspondence proof must account
for this before composing C24 with C25. Clean input or a no-change result alone is
insufficient. The supplied strict nominal completion and conditional finite source
controls are in §3; whole source-history correspondence remains open, with no new
mkBranch admission check.

The standalone public mkBranch witness realization treats its supplied survivor as
clean, matching `inc:243–257` before index classification. A stub fails first.
A resolved stored hash bypasses current fields. Hashless supplied raw of at least
32 bytes is queried without installing the answer. With shorter hashless raw,
reconstruct the current-field item; short reconstruction updates only the survivor's
top raw, while long reconstruction queries once and updates its top raw/hash.
Only after that action succeeds may collapseIndex be returned. Immediate leaf/ext
splice discards just that top Enc; a retained branch child keeps the witnessed top
Enc. This clean local contract is separate from future mutation dirty-state/witness
realization and supplies no public witness table or complete source mutable-state result.

### 2.7 Failure behaviour

- C29. Typed decoding, lookup and mutations use `TrieError`. Q60 explicitly extends prospective
  branchIndex/occupancy mutation emission sites and supplies the collapseIndex constructor without
  changing Q59 lookup or C14 decoding; local reached mkBranch and update/delete emission are supplied
  in §3, while frontend emission remains future. Fields are unrestricted
  Nat; reached bounds derive the actual key digit/arity, collapseIndex the actual survivor
  position. Only established reachable failures may be projected by a witness/guest adapter
  through WitnessError under CONTRACT O4/O13: bare diagnostics prove no block reachability, first
  handler or output. Unresolved-stub and downstream-leaf failures remain distinct. Underlying
  query-monad failures are forwarded unchanged, retaining preceding effects and stopping later
  actions; they are not converted to structural diagnostics. Mathematical-root premises remain
  proof-level. No host recursion limit or hash injectivity establishes totality (§7.1); no new
  host/resource/outcome policy follows.

Source failures at the reached mutation sites include IndexError at `inc:664/761`,
AssertionError at empty collapse `:786` and stub witnessing `:248`, and ValueError at
survivor byte construction `:791` for an index at least 256. Source-stage controls
run with assertions enabled. Under Python `-O`, the empty-collapse assertion is
removed and a stub witness can instead fail at attribute access; report those as
separate source observations. Normal/-O strict *parser* controls do not select
optimized-source behavior or change the approved typed bare diagnostics.

## 3. EELS source map

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `merkle_patricia_trie.py::EMPTY_TRIE_ROOT` | 71 | `HashConsts.emptyTrieRoot` (`EthBase`) | literal is the `Id` value (`HashConsts.literals`); `Id` check in `EthHash` (C5) |
| `merkle_patricia_trie.py::LeafNode` | 91 | `InternalNode.leaf` | |
| `merkle_patricia_trie.py::ExtensionNode` | 110 | `InternalNode.extension` | |
| `merkle_patricia_trie.py::BranchNode` | 165 | `InternalNode.branch` | |
| `merkle_patricia_trie.py::K` | 189 | type parameter of `Trie` | |
| `merkle_patricia_trie.py::V` | 190 | type parameter of `Trie` | |
| `merkle_patricia_trie.py::encode_internal_node` | 213 | `encodeInternalNode` | |
| `merkle_patricia_trie.py::encode_node` | 252 | `TrieValue.encode` | EthBlock §3 supplies Q97 for withdrawal bytes. Remaining Q53 bridges are open. EthStateCommit owns contextual Account encoding |
| `merkle_patricia_trie.py::Trie` | 274 | `Trie` | C11 storage discharged below |
| `merkle_patricia_trie.py::copy_trie` | 315 | `copyTrie` | C11 discharged; persistent identity |
| `merkle_patricia_trie.py::trie_set` | 325 | `trieSet` | C11 storage/safety discharged below |
| `merkle_patricia_trie.py::trie_get` | 341 | `trieGet` | C11 discharged |
| `merkle_patricia_trie.py::common_prefix_length` | 350 | `commonPrefixLength` | |
| `merkle_patricia_trie.py::nibble_list_to_compact` | 360 | `nibbleListToCompact` | |
| `merkle_patricia_trie.py::bytes_to_nibble_list` | 395 | `bytesToNibbleList` | |
| `merkle_patricia_trie.py::_prepare_data` | 407 | `prepareTrieModel` | pure unsecured fold discharged below; concrete value bridge remains conditional |
| `merkle_patricia_trie.py::_prepare_trie` | 451 | `prepareTrie` | pure safe/unsecured seam discharged below |
| `merkle_patricia_trie.py::root` | 478 | `root`, `mathRoot` | |
| `merkle_patricia_trie.py::patricialize` | 507 | `patricialize` | |
| `forks/amsterdam/incremental_mpt.py::*` | 50–1065 | `Node`, `Ref`, `IncrementalMPT`, `decodeWitnessToMpt`, `lookup`, `update`/`delete`/`mptSet`, `mptRoot`, `compactToNibbles`, proposed host helpers `buildMpt`/`Witness` | per-item mapping in §5 |
| `forks/amsterdam/incremental_mpt.py` `mpt_get` | 352–402 at `59c1473d` | `lookup` (bare walk, C20) | source comparison uses prehashed Hash32 keys, unsecured carriers and dirty ordinary nodes. C21 owns the source wrapper and open effects |
| `forks/amsterdam/incremental_mpt.py` `mpt_set` | 405–442 at `59c1473d` | `mptSet` (encoded setter, C22) | source frontend capture and conditional nominal comparison below |
| `forks/amsterdam/witness_state.py` `_trie_lookup` | 53–100 at `e1a316a0` | `lookup` (historical pure comparison) | removed at `tests-zkevm@v21.0.6` |
| `forks/amsterdam/witness_state.py::build_node_db` | 28 | `NodeDB.build` | |

### Supplied nominal partial-node carriers

`STFSpec/Commit/Node.lean` supplies exactly `Enc`, recursive `Node` with four
constructors, and `Ref := Option Node`, reexported by `STFSpec.Commit`. This is
**type-only support**, separate from nonrecursive encoded `InternalNode` and generic
`Trie`. Existing Nibbles/Hash32 and core ByteArray/Array/Option providers supply the
fields. No deriving, instance, default, hand-written public law or operation is added.
B3/NEW-COMMIT-1 keeps semantic adoption conditional on demonstrating DISC-003
provenance, failure and observation sufficiency; bare carrier clients discharge
none of that gate. Outstanding operation and admission obligations are owned by §10.

| Exact pinned EELS source | Declaration/domain and status | Fields/effects | Errors/admission boundary | Law/client evidence |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:53–86,290–349,925–961,978–981` | `Enc`, `Enc.mk`, `Enc.rlp`, `Enc.hash?`; **supplied carrier** for every finite ByteArray and optional Hash32 | Retain complete raw/cached values; no query/effect | No error or admission API; completed caches do not model every intermediate mutable Python cache state | Private arbitrary full-field projections and both cache-presence choices at widths 31/32/33; no threshold/provenance/hash theorem |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:53–103` | `Node.leaf/ext/branch/hashed`; **supplied recursive carrier** | Exact §5 fields, recursive Node child and Array (Option Node) children; no effect | Arbitrary arity/cache/path/child shape is expressible; constructors supply no decoder acceptance or Node.WF | Private variant discrimination, arbitrary complete-field matches, arities 0/15/16/17 and two-level recursive-array consumers |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:97–103,371–378,885–907` | `Ref := Option Node`; **supplied alias** | Absence, unresolved stub and present resolved node are distinct; ext child excludes absence | The alias itself supplies no operation/admission/error behavior; lookup and childRef are supplied separately | Private Ref consumers distinguish absence/stub/present empty-value leaf; ext-to-leaf/ext controls establish bare expressibility only |

`STFSpec/Conformance/Commit/NodeCallerProofs.lean` imports the public owning module;
all its hand-written support is private. Ordinary kernel proofs check full retention
and structural consumption without a new nested equality/printing instance or
independent executable trie traversal. The compiled declaration audit covers generated
nested-inductive support as well. Field correspondence is not whole source-runtime
refinement. No Python oracle is required for this item, which adds no executable trie
operation. Remaining provenance/admission/operation gates are owned by §10.

### Supplied pure completed-cache child references

`STFSpec/Commit/ChildRef.lean`, reexported by `STFSpec.Commit`, supplies the C18 pure observer for
every finite bare Ref. Stored hash presence wins immediately; otherwise reconstruct current
HP/value/child fields, preserving all actual branch slots in order and the whole ending value.
Enc.rlp is ignored: no parse, hash query, width/shape/arity guard, admission or fallback. HP
encoding rebuilds current fields. A cached parent bypasses descendants; a hashless incoherent long
item remains an inline list in this total representation observer. B15/Q33 and Q55 govern the
existing interface.

| Exact pinned EELS source | Declaration/domain and status | Success/effects/failures | Laws/reference | Ordinary/source/parser evidence |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:260–287,290–316`; C18/C16, B3/DISC-003 | `childRef : Ref → RlpItem`; **supplied**, all finite bare carriers | Empty/stub/cached hash bytes or complete current-field item; pure, no error/query/cache mutation | Five exact constructor equations (§7.0.7); private List/HP reference and ordinary all-input equality, public proper-child size/HP/Array contracts | ChildRefCallerProofs uses all five laws without production/provider unfolding; ChildRefGuards observes complete nested items/cache fields/all 32 hash bytes, arbitrary raw/arities/empty extensions; child_ref_differential.py distinguishes source-value domains and dirty/query boundaries; strict full recursive framing normal/-O |

The committed source driver supplies conditional differential evidence, distinct from private
ordinary List/HP equality. It compares actual absence and complete stub bytes; resolved clean
matching stored hashes shortcut without inspecting raw/descendants. Short reconstruction agreement
requires Enc.hash? = none, actual source class/Bytes/bounded paths/current fields, recursively
compatible child references and complete assembled encoded width below 32. A dirty short node with
a stale stored hash can diverge.

Inline reconstruction canonicalizes HP and uses the already interpreted C16 branch ending; it does
not return original noncanonical HP or list-ending raw bytes. Input Enc retains accepted raw
provenance, and a stored-hash shortcut returns the supplied hash unchanged. These scoped
observations are B3/DISC-003 evidence; they do not discharge the full adoption gate. Dirty cached-
long source-value agreement additionally needs relevant field/hash/child coherence and concrete
answers; source queries and cache writes remain distinct. Complete recursive Encodable covers
every field/child and joined payload, with actual class/finite acyclic host/hash premises. The
total Lean equations need none of these premises and add no public WF predicate.

### Supplied incremental-root commitment

`STFSpec/Commit/IncrementalRoot.lean`, reexported by `STFSpec.Commit`, supplies
rootHash and mptRoot with the caller's F20 emptyRoot. Absence returns that exact
parameter; a stub or any resolved stored hash returns its full Hash32 immediately,
bypassing raw/fields/descendants. A hashless resolved root forwards the original
query action on complete `Rlp.encode (childRef root)` once, at every width. There
is no top threshold, second digest, constant acquisition, parse, guard, fallback,
cache installation or descendant query. The wrapper forwards trie.root independently
of secured. All finite bare carriers remain admitted.

| Exact pinned EELS source | Declaration/type/domain and status | Success/effects/failures | Laws/reference | Complete-field/generic/source evidence |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:824–849,260–316`; C5/C18/C27/F20 | `rootHash : Hash32 → Ref → m Hash32`, `mptRoot : Hash32 → IncrementalMPT → m Hash32`; Monad/KeccakQuery; **supplied**, every finite bare input | Supplied absence constant or stored hash with zero queries; otherwise exact complete top query/actual answer, no added error/handler; original underlying failure/effects forward unchanged | Six plain-Monad literal constructor/wrapper equations (§7.0.9); private ordinary full-byte/action equality to total List-wire reference, using public childRef/RLP laws | IncrementalRootCallerProofs uses all public cases, raw/secured invariance, explicit lawful run/bind and complete Encodable domains; IncrementalRootGuards records complete fields/seeded state/arbitrary distinct answers/full preimages/zero-or-one queries and both failure transformer orders; authenticated incremental_root_differential.py observes actual original mpt_root/cache/dirty/query stages and strict parser normal/-O |

Source correspondence is conditional differential evidence, distinct from private
ordinary whole-action equality with the total RLP model. Absence needs a coherent
supplied constant. Clean matching stored hashes shortcut without raw/descendant
coherence: recursive short-embedding premises apply only where source encoding is
actually reached. A clean cached root can bypass a hashless 35-byte descendant.
Otherwise require actual source classes/Root/Bytes/full 32-byte hashes, bounded
paths/current fields, relevant recursively compatible child embedding, complete
assembly Encodable and concrete Id/hash/finite acyclic nonaliasing host/crypto
premises. Each accessed hashless non-root embedding must encode below 32 bytes;
a dirty stored hash separately needs current commitment compatibility, even for
value agreement. Hashless long descendants can change source embedding to a digest,
outside arbitrary bare inline projection. No public admission predicate is added.

For the pinned `IncrementalMPT` carrier (`inc:106–127`), the driver records the
supplied empty default and the witness entry count. The original `mpt_root` calls
`_encode_mutable_node_to_extended` (`inc:824–849,290–316`). The short root wrapper
and long root materialization each have a single query site. The driver checks
that descendant queries precede the top query and that the short wrapper leaves
`_hash` unchanged. The source keeps the dirty flag. A long dirty root can query on
repeated calls, while a long clean root can return the newly cached hash.

At `59c1473d`, 201 of the 205 complete comparisons returned equal root bytes. The
four expected differences cover stale dirty root hashes and long child embedding.
The driver recorded 165 source queries during root calls and four fixture setup
queries. Lean queried once in 155 cases and zero times in 50. The source records
include the complete before and after raw bytes, cached hashes and dirty flags,
along with call and exception stages and query preimages and answers. Value
agreement establishes equality of the returned root bytes only. Remaining whole
WF/map/mathRoot/W1/S2/R2/security/resource/guest obligations are owned by §10.

### Supplied completed immediate-extension construction

`STFSpec/Commit/Extension.lean`, reexported by `STFSpec.Commit`, supplies mkExt and
four literal case equations under plain Monad/KeccakQuery. Match the immediate
child once: leaf joins paths and rebuilds through public mkLeaf; extension joins
once and retains the whole grandchild; branch/stub retains the entire supplied
child. Only the immediate leaf/ext Enc is discarded. Empty prefix follows the
same cases, without an identity shortcut or transitive normalization. Strict fresh
own completion binds raw once, retains it, and makes no local query below 32 or one
full query at or above that threshold with the actual answer. There is no new public
append/helper/WF predicate, shape/cache admission, error or mutation policy.

| Exact pinned EELS source | Declaration/type/domain and status | Success/effects/failure | Laws/reference | Complete-field/generic/source evidence |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:712–743,788–812`, C18/C19/C24/C25; fresh completion `:319–349` | `mkExt : Nibbles → Node → m Node` under Monad/KeccakQuery; **supplied**, all finite bare inputs | One immediate splice; fresh own raw/hash completion; retained descendants unchanged; one own query iff complete raw ≥ 32; underlying failure forwards at that query | mkExt_leaf/ext/branch/hashed (§7.0.8); private packed-concat unconditional List equality and plain-Monad immediate List/wire equality through public mkLeaf/provider laws | ExtensionCallerProofs public-law/full-field/domain/StateT/ExceptT clients; ExtensionGuards full recursive fields/caches, seeded arbitrary/distinct answers, independent calls, both failure orders/no later query, all arities/empty paths/31–33 and field/joined-prefix boundaries; extension_differential.py compares complete Id node images from actual deletion/collapse/fresh stages; source witness/child/own queries and mutable after-state are recorded separately and strict recursive parser normal/-O |

Source correspondence is conditional differential evidence: actual returned new_child from
unstubbed deletion or post-witness collapse, matching bounded source paths/Bytes,
fresh or invalidated outer caches None, and the relevant retained-child embedding
premises of C18. Observe whole returned child and original mutable after-state,
not only a root digest. Witness/child helper queries and child cache writes are
separate from fresh own completion; immutable retained child fields do not promise
the mutable child's after-cache identity or generic action simulation. Standard
success retains concrete Id/hash/class, finite acyclic nonaliasing host/crypto and
complete final Encodable (HP/child/joined payload or merged leaf) premises. Stub
witness failure precedes collapse construction and adds no local mkExt error.
Q47 total model equality selects no outside-domain host outcome or Python 2^64 guard.

The committed source driver compares complete node images at Id; it does not export
Lean query traces. Recording-state/arbitrary-answer/transformer/first-failure guards are
separate effect evidence. Operational guards and source descriptors now exercise fresh
branch and immediate-extension encoding widths 31/32/33. Changed-branch deletion removes
one of three occupied children, retains two and reaches the parent join at inc:741–743.
Source agreement is derived from explicit retained-child embedding premises: a clean
stored hash shortcuts; a hashless current item must be short with recursively compatible
children; dirty stored hashes additionally require matching current materialization.
Long hashless retained children remain explicit boundaries, independent of descriptors.

### Supplied nominal incremental-trie carrier

`STFSpec/Commit/IncrementalMPT.lean` supplies exactly the §5 guest record
`IncrementalMPT { secured : Bool, root : Ref }`, reexported by `STFSpec.Commit`.
The root uses the existing nominal Ref; every supplied Bool/Ref is retained without
validation, hashing, normalization or a default constructor. This is the existing
§5 guest projection. Semantic representation adoption remains conditional on
B3/NEW-COMMIT-1/DISC-003 provenance, failure and observation sufficiency; field
retention establishes none of that obligation.

The pinned source carrier fields are listed in C21. Omitted `default` follows C22's
caller-owned default comparison and already-encoded Option policy
(`inc:425–433` at `59c1473d`). Omitted `witness` follows C28/C25: recorded contents are host
support, but collapse calls `_record_witness` (`inc:790`) and its stub assertion
(`inc:248`) remains a required future guest failure. This carrier implements no
such update, recording or collapse operation.

| Exact pinned EELS source | Declaration/domain and status | Fields/effects | Errors/admission boundary | Law/client evidence |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:114–127,1046–1065` at `59c1473d`; default C22 (`inc:425–433`), witness C21/C28/C25 (`:378/:790/:248`) | `IncrementalMPT`, `IncrementalMPT.mk`, `.secured`, `.root`; **supplied nominal carrier** | Exact supplied Bool and Ref; no query/effect | No operation/error/admission API; source default and witness fields are outside this guest projection | Private public-import signature and exact-field retention clients: constructor/projections/reconstruction, both flags, absence/stubs and all Node variants; arbitrary arity/raw/cache/ext-child and nested fields |

`STFSpec/Conformance/Commit/IncrementalMPTCallerProofs.lean` supplies ordinary
private full-field clients through the public owner. Only the structure's generated
constructor, projections, eliminators and equations accompany its declaration;
no deriving, instance, public helper or hand-written public law is added. Field
correspondence needs no Python oracle because this item implements no executable
trie operation. Remaining representation/admission/operation gates are owned by §10
and REVIEW §3.

### Supplied total bare insertion (C23/Q60)

`STFSpec/Commit/Update.lean`, reexported by `STFSpec.Commit`, supplies update on
all finite bare Ref, Nibbles and byte values, including direct empty insertion.
Only update and the existing approved update_branch_oob law are public. Private
freshExt/freshBranch preserve constructors, paths, entire children, actual arity
and terminal bytes. They never call the collapsing mkBranch or splicing mkExt.
Every fresh own encoding uses current fields and the complete total RLP wire:
no query below 32; one exact preimage query and its actual full answer at or above 32.

| Exact pinned EELS source | Public declaration/domain and status | Success/effects and ordered failures | Ordinary proof | Complete controls |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:466–670`, C19/C23/Q60 | `update : Ref → Nibbles → ByteArray → m (Except TrieError Ref)` under plain Monad/KeccakQuery; **supplied**, every finite nominal input | None/equal leaf rebuild; unequal leaf completes old side, new side, exactly 16 branch, optional preserving prefix; matched ext descends into original child even with empty path; split suffix 1 retains original child, longer suffix wraps it; terminal branch retains all actual slots; nonterminal bounds precede selected original-child recursion and fresh parent; reached stub/bounds return bare typed error; underlying query failure is forwarded | Private bounded packed offset scan, independent copying List/HP/RLP/CPS reference and all-input full literal action equality; proper-child structural totality, maximal-prefix digit distinction and nonempty extension split; no LawfulMonad/WF/source premise | UpdateCallerProofs uses only public update_branch_oob; UpdateGuards U01–31 observes full recursive fields/errors/raw/cache/preimages/answers/state, arbitrary actual arity, empty-extension descent, all own widths 31/32/33 and joined-prefix boundaries, seeded distinct/repeated/constant full 32-byte answers, each first-query failure in both transformer orders and Count 38 versus 27; direct private helper controls colocated in Update |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:661–670`, Q60 typed IndexError adaptation | `update_branch_oob` with actual bounded key digit and unrestricted supplied arity; **supplied** (§7.0.10) | Exact `.malformed (.branchIndex index arity)` at a reached root nonterminal missing slot, with no completion/query/continuation or extra bind | Ordinary literal equation under plain Monad/KeccakQuery | Generic public-import caller; complete bounds precedence and nonlawful pure-count 1 cases |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:495–565`, C23/Q60 | Private concrete `Id` cursor law for a reached leaf split with empty local common prefix, nonempty old and new suffixes and a rebuilt old leaf wire of at least 32 bytes | The continuation receives a 16-slot branch. Its old first-nibble slot contains the shortened old path, old payload, complete fresh wire and its concrete digest | `cursor_leaf_split_tracks_old_occurrence` follows the actual branch construction. Its last conjunct is a list identity on the old path: the inherited path, the old slot digit and the shortened old path recompose the inherited path followed by the old leaf path | Out-of-tree secured-account split control checks the actual slot, complete path, payload, wire and digest against pinned EELS (§4) |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:568–643,290–316`, C23/Q60 | Private `cursor_extension_split_tracks_old_child` at concrete `Id`, with a positive common prefix, at least two old remaining nibbles and at least one new remaining nibble | The continuation receives an extension over a 16-slot branch with an empty terminal. The old divergent slot holds a new extension with the old suffix after that nibble, the exact old child, the complete new wrapper wire and its concrete digest when the wire is at least 32 bytes. | The last conjunct is a list identity on the old path: the inherited path, common prefix, old slot digit and suffix recompose the inherited path followed by the old extension path, which is the original position of the child. | The out-of-tree control checks the new wrapper position and retained child against pinned EELS (§4). |

In the concrete `Id` interpretation, the private `update_replaces_present` proof
starts from a successful present lookup and a nonempty replacement. It proves
that `update` succeeds, that lookup returns the complete replacement bytes at
the selected key, and that every other key keeps its exact lookup result.
A separate proof, `successful_update_keeps_distinct_present`, covers any
successful update at a distinct key of the same width, including insertion at an
absent key. `successful_update_fold_keeps_distinct_present` extends this
preservation to a successful ordered fold (§7.2).

The offset worker retains the original key and offset while traversing branches,
scans only the bounded extension/leaf window, and copies suffix/prefix paths when
constructing fresh outputs. Recursion measures only original Node/Ref proper
children, including empty extensions with zero key consumption; fresh split trees
are never recursive inputs. The List reference copies tails and uses List.set;
its independent wire helpers use the public HP/RLP models and whole childRef
provider. Equality rewrites pure path/wire/set data and retains every CPS
continuation and bind parenthesis, so plain Monad suffices. No structural equality
serves as source changedness, and no origin/dirty metadata or provider is added.

The source driver `STFSpec/Conformance/Commit/update_differential.py` freezes a
complete concrete U01–31/O-A–G catalog and authenticates actual original/runtime/
wheel/class/callable/crypto inputs before observation. Original insertion and its
immediate invalidated/dirty/object-origin/first-exception image precede an explicitly
separate fresh own completion schedule, retaining every materialization and
consulted off-path before/after cache field. Original dirty-child embedding may
repeat queries; those traces are source observations, never generic strict Lean
history equivalence. Full concrete value/cache comparison needs finite acyclic
nonaliasing actual classes and bounded paths/offsets, represented non-None extension
children, complete assembled Encodable and actual Id/Keccak/finite-host premises.
At each consulted retained child, a cached hash must be clean; otherwise its
hashless current encoding is coherent short inline recursively. Full retained-cache
comparison additionally requires present matching source raw/hash fields. Missing/
stale raw, dirty cached hashes, hashless-long children, extension-None and aliases
are explicit boundary rows, without restricting the total nominal API.

The exact recursive reply grammar retains all diagnostic Nat payloads and complete
query/answer bytes; normal/-O controls reject Bool-as-Nat, floats, negative/nonfinite,
unknown/missing/duplicate/extra/truncated fields and absent extension children.
Catalogue preflight compares the complete decoded JSON values and their scalar
types. It rejects Boolean or floating-point replacements for the integer case
index. Both parser modes test this admission rule.
Per-row journals retain the original and Lean phases for an uninterrupted fresh run.
Resumption is unsupported; each invocation requires a fresh evidence destination. Reproduce with a fresh evidence destination outside both
repositories and the pinned raw dependency wheels:

```sh
uv run --no-project --python 3.12 python -I -B STFSpec/Conformance/Commit/update_differential.py --write-catalog CATALOG.json
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/update_differential.py \
  --preflight --catalog CATALOG.json --eels EELS --output PREFLIGHT.lean \
  --rlp-wheel RLP_WHEEL --types-wheel TYPES_WHEEL
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/update_differential.py \
  --catalog CATALOG.json --eels EELS --output EXTERNAL.lean \
  --rlp-wheel RLP_WHEEL --types-wheel TYPES_WHEEL
uv run --no-project --python 3.12 python -I -B STFSpec/Conformance/Commit/update_differential.py --self-test
uv run --no-project --python 3.12 python -I -B -O STFSpec/Conformance/Commit/update_differential.py --self-test
```

The bounded source protocol completed all 402 concrete rows: 400 complete nominal
Id/State frames, 351 successful whole-value/cache comparisons under the stated local
premises, 19 actual immediate AssertionError/stub and 26 IndexError/bounds adaptations,
four cache-boundary observations and two source-only extension-None/alias observations.
The 818 separately scheduled own materializations made 999 actual original queries;
immediate insertion made none. Full stage/query histories and before/after identities
are retained, with actual loaded runtime/source/crypto and focused inputs unchanged.
The ordinary proofs, U01–31 Lean controls, parser controls and identity-only preflight
are supplied. Static retained-root premise enumeration is conservative on failed
rows: parent off-path slots may never be consulted after a selected-child failure;
actual failure histories govern dynamic claims.
Interpreter/startup/frozen RECORD and
finite host remain trust inputs. Whole mutable history/partial heap/error state,
cache/WF/canonical/map/root/backend/witness/security/generic coupling/lifetime,
O12/C1–C4/W1/S2/R2/EEST and guest readiness remain open. Deletion and its two
equations and the encoded setter/remaining §7.0.10 equation are supplied separately below.

### Supplied total bare deletion (C24/C25/Q60)

`STFSpec/Commit/Delete.lean`, reexported by `STFSpec.Commit`, supplies only
`delete`, `delete_branch_oob` and `delete_terminal_clear_empty`. All finite bare
Ref/path/cache/actual-array inputs are accepted under plain Monad/KeccakQuery.
Private source-control metadata records same-origin and dirty case classification;
completion allocation and structural/Enc equality never determine changedness.

| Exact pinned EELS source | Public declaration/domain and status | Success/effects and ordered failures | Ordinary proof | Complete controls |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:673–777,780–821`, C19/C24/C25/Q60 | `delete : Ref → Nibbles → m (Except TrieError Ref)` under plain Monad/KeccakQuery; **supplied**, every finite nominal input | None disappears without query; leaf match removes, mismatch strictly completes; ext mismatch preserves whole child, matched ext follows original child even with empty path, drops absence or splices one immediate leaf/ext before the source guard; empty terminal bypasses collapse, nonempty terminal clears then collapses; actual missing selected slot and reached stub fail first; same-origin clean no-change propagates completed child caches and preserves the parent; changed collapse witnesses before actual survivor index and forwards underlying failure | Private bounded packed match/offset worker, independent List HP/RLP fresh-wire constructors, List-set/continuations/census reference and ordinary all-input full literal CPS action equality; original proper-child structural totality; no LawfulMonad/WF/source binder | DeleteGuards 01–32 regression/effect controls retain complete recursive fields, Enc, actual arity, error payloads, preimages, answers and state; an independent literal dirty-child collapse control pins all 89 result values and zero queries. The family map below distinguishes copied-reference regression checks, source cases and Lean-only effects; private metadata/helper guards stay in Delete |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:759–774`, Q60 | `delete_branch_oob` with actual selected bounded digit and supplied arity; **supplied** (§7.0.10) | Exact bare pure branchIndex(index,arity), before recursive query/completion or continuation | Ordinary literal root equation under plain Monad/KeccakQuery | Generic public-import client; bounds/stub precedence and nonlawful pure count 1 |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:753–757,783–786`, Q60 | `delete_terminal_clear_empty` with arbitrary supplied Enc and nonempty value; **supplied** (§7.0.10) | Clearing the terminal of the empty actual array returns exact bare pure `occupancy 0`; an already empty terminal instead preserves/completes its branch | Ordinary literal root equation under plain Monad/KeccakQuery; private reached-zero precheck precedes mkBranch forwarding bind | Generic public-import client; terminal-empty/no-change bypass and negative added-error-bind count 4 versus count 1 |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:673–821`, C24/C25/Q140 | Successful concrete `Id` `delete` with distinct equal-width deleted and retained keys and a present initial lookup at the retained key | The retained lookup returns the same complete bytes, including when a successful collapse splices a surviving child. Deletion of an absent key is within this domain | Private `successful_delete_keeps_distinct_present` reasons through the actual cursor and uses the Q140 Branch law on the reached slots after the selected write | Kernel replay checks the complete conditional statement. DeleteGuards exercises the existing mismatch, retained-branch and collapse behavior |

Every visited surviving node, including mismatch/already-empty/no-change, discards
its old own Enc and strictly completes current fields. Unvisited fields/caches are
retained whole. The parent no-change case installs its visited child's completed
value, which records source pointer-visible cache writes, while retaining source
control origin. No-op results are same-origin/clean; disappearance is changed/absent;
immediate merges are fresh/dirty; changed retained branches/extensions are
same-origin/dirty. Metadata stays private and imposes no public source admission.

The private reached collapse checks only zero present children with empty terminal,
returning bare `occupancy 0`. Otherwise it forwards the exact public mkBranch action,
including its existing bind parentheses, witness-first errors and every actual
slot/index. No-op/terminal-empty bypass never invokes this precheck. Sole stub or
underlying query failure wins before collapseIndex; indices 16–255 are the chosen
completion of unrepresentable successful Python paths, while ≥256 also covers
Python's byte-constructor failure. Nominal diagnostics do not claim Python payload
or guest-outcome equality.

The independent List reference uses copying tails, public HP/RLP models,
List.set and independently written parent continuations. It retains literal
public mkExt/mkBranch subactions and whole childRef providers. Equality rewrites
only pure path/wire/set terms and continuation functions, preserving every bind;
no lawful-monad reassociation is used. The executable path scan is bounded by
remaining key/path lengths and keeps the original packed key/offset. Recursion
uses only original proper children, never fresh merged/collapsed outputs.

`STFSpec/Conformance/Commit/delete_differential.py` freezes the complete catalog
for source families 01–28 and the typed local premise map, authenticates pinned
originals, actual loaded
classes/callables/runtime/crypto and raw locked wheels, and separately records
before inputs, immediate invalidation/origin/dirty/first errors/witnesses, detached
recursive returns and subsequent bottom-up materializations. It compares complete
concrete Id/cache images where the stated premises hold. Immediate witness queries
and dirty reentry histories remain source observations; they are not identified
with the strict nominal action. Its eight-field parser retains successful absence,
whole recursive fields and unrestricted diagnostic Nat payloads; normal/-O positive
checks execute and reject Bool-as-Nat, floats, negative/nonfinite, duplicate,
missing/extra/truncated/trailing fields and absent extension children.

The driver writes complete Id/State frames and source-stage summaries for its
frozen catalog. The dirty same-origin nested-branch case is included as a real
source operation: removing inner slot 0 must collapse the sole-child outer branch
to extension `[0]`, retain inner slots 1 and 2, and make no query. Its independent
89-Nat literal guard does not use the copied test reference. The other reference
comparisons in DeleteGuards are compiled regression pins; source-fidelity evidence
comes from the separately authenticated original campaign. Immediate witness and
later materialization histories remain distinct from nominal query histories.
Call/return/exception snapshots are actual source observations; premise-map guard
annotations are prospective model data, not guard-line trace events. Public-import
clients also check that private control instances do not install a Monad on the
public tuple carrier. These finite controls add no whole-history or guest-readiness
claim. Resumption is unsupported and rejected before output creation; every run
requires a fresh evidence destination.

The family IDs have one owner here. In the driver, each numeric suffix below
is prefixed with `D`. 01–28 label concrete source cases; the
corresponding Lean checks may also compare against the copied regression reference.
29–32 label Lean-only effects and are not extra source cases.

| Family | Control |
|---|---|
| 01 | Absent roots and reached hash stubs |
| 02 | Exact leaf removal |
| 03 | Leaf mismatch and strict completion |
| 04 | Discarded visited own-cache variations |
| 05 | Extension-prefix mismatch |
| 06 | Disappearance beneath an extension |
| 07 | Immediate leaf splice before the dirty guard |
| 08 | Immediate extension splice |
| 09 | Retained branch beneath an extension |
| 10 | Empty and nested empty extension segments |
| 11 | Empty terminal bypass at actual array arities |
| 12 | Nonempty terminal clear into empty collapse |
| 13 | Unchanged selected absence and off-path stubs |
| 14 | Missing actual selected slot |
| 15 | Valid selected slots in short arrays |
| 16 | Ordinary 16-slot arrays |
| 17 | Valid selected slots in oversized arrays |
| 18 | Same-origin no-change and inspected dirty-return boundaries |
| 19 | Sole resolved-sibling collapse |
| 20 | Sole hash-stub witness before index classification |
| 21 | High-survivor source-stage boundaries |
| 22 | Last-child deletion into empty collapse |
| 23 | Retained branch value or multiple surviving slots |
| 24 | Nested changed-child propagation, including the independent literal collapse |
| 25 | Immediate child merging before a parent's dirty guard |
| 26 | Own 31/32/33-byte and joined HP/RLP boundaries |
| 27 | Retained noncanonical cache variations |
| 28 | Witness-stage composition beneath an extension |
| 29 | Repeated, constant, distinct and full-width replies (Lean only) |
| 30 | Each first-query failure in both transformer orders (Lean only) |
| 31 | Immediate typed failure before any query (Lean only) |
| 32 | Nonlawful bind counts and negative reassociation controls (Lean only) |

Concrete correspondence requires finite acyclic nonaliasing represented native
classes and bounded paths, complete assembled Encodable and actual Id/Keccak/host
premises. A same-origin surviving no-op return must be clean only where its dirty
flag is actually inspected at a reached parent guard (`inc:735–737,769–771`). This
is a local source relation, not global initial cleanliness or runtime rejection.
Immediate leaf/ext merging precedes those guards. Dirty root no-op and dirty leaves
under immediate merge can remain eligible; dirty resolved off-path nodes and
hashed stubs are distinct native cases. Consulted retained cached hashes must be
clean; hashless inline embeddings must be coherent short current encodings with
eligible descendants. Full retained-cache comparison additionally requires present
matching raw/hash. Dirty survivor witness-skip, missing/stale/hashless-long retained
embedding, extension-None and aliases are recorded separate boundaries. Source
witness tables, partial mutable heaps and generic histories are not nominal fields.

Catalogue preflight compares the complete decoded JSON values and their scalar
types. Both parser modes verify that Boolean and floating-point values cannot
replace the integer case index.

Reproduce with fresh destinations, the pinned EELS environment and locked wheels:

```sh
uv run --no-project --python 3.12 python -I -B STFSpec/Conformance/Commit/delete_differential.py --write-catalog CATALOG.json
uv run --no-project --python 3.12 python -I -B STFSpec/Conformance/Commit/delete_differential.py --write-premises PREMISES.json
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/delete_differential.py \
  --preflight --catalog CATALOG.json --eels EELS --output PREFLIGHT.lean \
  --rlp-wheel RLP_WHEEL --types-wheel TYPES_WHEEL
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/delete_differential.py \
  --catalog CATALOG.json --eels EELS --output EXTERNAL.lean \
  --rlp-wheel RLP_WHEEL --types-wheel TYPES_WHEEL
uv run --no-project --python 3.12 python -I -B STFSpec/Conformance/Commit/delete_differential.py --self-test
uv run --no-project --python 3.12 python -I -B -O STFSpec/Conformance/Commit/delete_differential.py --self-test
```

Interpreter/startup/frozen RECORD/finite host remain trust inputs. No new native
target, public metadata/provider/domain/policy or generic source coupling is added.
Whole mutable history/partial failure, WF/cache/canonical/map/root/backend/witness/
security/lifetime, W1/S2/R2/O12/C1–C4/EEST and guest readiness remain open. The
encoded setter is supplied separately below; full frontend/default/history agreement remains open.

### Supplied encoded incremental setter (C22/Q60)

`STFSpec/Commit/Set.lean`, reexported by `STFSpec.Commit`, supplies only `mptSet`
and `mptSet_emptyEncoding`. The input is an already-encoded optional value and the
complete nominal secured/root carrier, under plain Monad/KeccakQuery. No source
value/default instance, contextual Account encoding or source admission predicate
is added.

| Exact pinned EELS source | Public declaration/domain and status | Complete action and failures | Ordinary proof and controls |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:405–442` at `59c1473d`, C22/Q60 | `mptSet : IncrementalMPT → ByteArray → Option ByteArray → m (Except TrieError IncrementalMPT)`; **supplied**, every finite nominal input | If secured, query the entire original key once before dispatch and expand all 32 answer bytes to 64 high-before-low nibbles; otherwise expand every supplied key byte. None/some-empty selects public delete, nonempty selects public update. Preserve the literal provider-result bind/pure/Except.map, complete returned root and original flag. Oracle failure prevents dispatch; provider errors are mapped without handlers | Private copying List-byte/path reference and ordinary all-input equality for arbitrary opaque provider actions, preserving bind syntax under plain Monad. Seven private byte/path/reference laws; private opaque-provider controls and public-only SetGuards observe whole recursive fields, actual arities, every diagnostic payload, complete preimages/answers, seeded state, both transformer failure orders and a private nonlawful Count structure. Concrete secure `SetGuards` decode a generated top branch and check the selected unresolved digest, retained sibling stub, complete post-root digest and post-root RLP against pinned EELS. |
| Same source/C22; §7.0.10 | `mptSet_emptyEncoding`; **supplied** | Complete equality of some-empty and None actions, including secure key query, deletion and final result map | Ordinary plain-Monad theorem; SetCallerProofs uses only public imports for arbitrary roots/both flags and public byte/path/full 32 interpretation laws |

The frozen finite controls contain 156 opaque-provider cases and 376 public
compositions. They retain all source-independent nominal fields, full 32 arbitrary
answers, all 256 singleton unsecured bytes, leading zeros/long keys, all error
variants with unrestricted Nat payloads, empty dispatch, direct-empty-update
contrast, bounds/stub/witness-first collapse order and each reached query failure.
These focused guards and public callers pass warning-fatal compilation; their
scoped declaration audit reports zero findings. The strict ten-field setter parser
checks the complete success, error, input, recording, query and answer fields in
normal and optimized Python (17 accepted and 2,019 rejected frames in each mode).
Catalogue validation also rejects changing the first case index from `0` to `false`.

`STFSpec/Conformance/Commit/set_differential.py` replays the 54 historical raw
inputs at `59c1473d`, with assertions enabled and the storage root passed directly.
The run compares 28 completed secured/root projections and 20 Q60 diagnostics.
All 48 nominal cases retain complete Id and recording results. The six source
frontend errors capture nondefault None, missing Account storage root and
unsupported encoding before any mutation. The two one-byte Account keys that
failed the earlier callback's Address conversion both encode with the supplied
storage root at this pin. These cases exercise the raw setter API.

The evidence records the 21 original full secured key preimages, answers and
paths, along with the source default, immediate root, witness, dirty flags,
origin, cache fields and partial failure states. Captured-return completions
have their own trace (18 completions and 13 queries). Completed-root agreement uses the clean supplied entries
and the update/delete consulted-embedding, retained-cache, Encodable, source-class,
concrete Id and finite-host premises. The Q60 controls retain source paths with
survivors at 16 and 255, source byte-construction failure at 256 and the earlier
stub witness failure. The two additional typed source controls exercise an
equal Account default without a root and encoding nondefault `U256(0)` as `80`.

A separate call to `mpt_set_storage_slots` (`inc:445–463` at `59c1473d`)
observes writes to slots 6, 3, 9 and 2 from input order 9, 6, 2 and 3.
It checks one full secured key query per write and encoded readback in input
order: absence, `18`, absence, `07`.

The historical catalogue at `e1a316a0` retains the flat `_data` and callback
inputs and the earlier 26 projections, eight frontend boundaries and 20
diagnostic controls. That run retained 21 original key queries, 11
own-completion queries and 16 captured-return completions.

The source driver uses fresh destinations and the pinned environment/locked wheels:

```sh
uv run --no-project --python 3.12 python -I -B STFSpec/Conformance/Commit/set_differential.py --write-catalog CATALOG.json
uv run --no-project --python 3.12 python -I -B STFSpec/Conformance/Commit/set_differential.py --write-historical-catalog HISTORICAL.json
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/set_differential.py \
  --preflight --catalog CATALOG.json --eels EELS --output PREFLIGHT.lean \
  --rlp-wheel RLP_WHEEL --types-wheel TYPES_WHEEL
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/set_differential.py \
  --catalog CATALOG.json --eels EELS --output EXTERNAL.lean \
  --rlp-wheel RLP_WHEEL --types-wheel TYPES_WHEEL
uv run --no-project --python 3.12 python -I -B STFSpec/Conformance/Commit/set_differential.py --self-test
uv run --no-project --python 3.12 python -I -B -O STFSpec/Conformance/Commit/set_differential.py --self-test
```

### Supplied reached-branch construction

`STFSpec/Commit/Branch.lean`, reexported by `STFSpec.Commit`, supplies only mkBranch. Every finite
bare Array Ref and value is accepted, without an arity, shape, cache, availability or WF admission
check. Count actual present slots: zero/empty returns reached occupancy 0; zero/nonempty
constructs a completed empty-path leaf. Multiple children or a nonempty terminal with at least one
present child retain every slot in a completed branch. A sole empty-terminal survivor is witnessed
before checking its actual position. Stub unresolved and underlying query failure precede
collapseIndex at position ≥ 16. A valid position constructs a single-prefix extension through the
supplied mkExt, with its immediate splice and retained grandchildren. This worker is the reached
collapse site; supplied delete dispatch and its no-change guard are described above.
Supplied insertion uses the preserving completions described above.

| Exact pinned EELS source | Declaration/type/domain and status | Success/effects/failure | Reference/proofs | Complete-field/generic/source controls |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:243–257,319–349,780–821`, C18/C19/C25/Q60 | `mkBranch : Array Ref → ByteArray → m (Except TrieError Ref)` under plain Monad/KeccakQuery; **supplied**, all finite bare inputs | Reached census/terminal dispatch, witness-before-index, strict fresh completion; actual query answers retained; no public witness table or partial mutable-state result | Private all-input ordinary Array/List census and complete List-wire literal action equality beside the operation. The public Q140 theorem `mkBranch_observes_selected_present` is supplied (§7.0.11). Census, splice, encoding and witness support stay private. | BranchCallerProofs ordinary public-import clients, including the Q140 selected lookup; BranchGuards zero occupancy at arity 16, sole survivors with trailing empty slots, complete recursive fields/raw/cache, arbitrary seeded answers, repeated calls, both transformer failure orders and a nonlawful Monad bind-shape control; branch_differential.py full typed original images, staged source observations and strict full-frame parser normal/-O |

The nominal witnessing action uses supplied raw/hash, then current fields when its cache gates
require them. A present hash bypasses all current fields. Hashless supplied raw ≥ 32 is queried without
installing the answer; hashless short raw reconstructs the current node and updates its survivor
top raw/hash. Retained branch-child collapse keeps that updated top Enc; leaf/ext splice discards
only the immediate top Enc. CPS continuations preserve exact query/preimage/answer/failure order
under plain Monad, without using lawful rewriting or memoizing repeated answers. Fresh own
completion retains its complete raw and has zero queries below 32 or one at ≥ 32.

`branch_differential.py` supplies conditional differential evidence, separate from the all-input
ordinary literal reference equality. Start with a finite acyclic nonaliasing clean source entry
image interpreting each supplied raw/hash field, and require compatible embedding only at
actually consulted descendants. At a reached source witness/compute gate
(`inc:243–257,319–349`), a consulted stored hash additionally requires present source `_rlp`
matching the supplied raw: source checks `_rlp is not None` before its stored-hash shortcut.
Nominal Enc does not distinguish absent source raw from present empty bytes. A touched hashless
current reconstruction must have no source stored hash and compatible raw-presence/current-field
interpretation; clean alone does not supply these premises. For terminal/multiple retained
branch completion, the original parent top raw/hash must both be absent, independently of dirty
(fresh construction or C19 invalidation). Immediate source collapse and subsequent strict
completion are separately named stages; fresh source dirty state is not nominal Enc metadata.
Source indices 16–255 can successfully construct an unbounded byte path outside Nibbles; a later
HP completion can fail independently, while index ≥ 256 can fail byte construction at collapse.
These observations do not change the approved bare collapseIndex completion. Complete assembly
Encodable, actual classes/Id/hash/finite-host premises remain explicit. Cached-long hashless
retained descendants, initially dirty shapes, aliases, descendant/history observers, heap writes
before a failure and arbitrary generic source-action coupling are not closed by equal completed
values. The Q140 theorem covers the selected present lookup on a successful
concrete construction (§7.0.11). Whole mutation, WF/cache/map/root/witness/security/
resource/cost/EEST/guest gates remain open.

### Implemented pure path operations

The following operations and their public model laws are implemented on the stated typed domains
in `STFSpec/Commit/Nibbles.lean`; compact decoding, internal-node encoding, raw
NodeDB construction and recursive C7/C8 construction are documented below. The remaining
source-map items are open. `Nibbles` has private packed storage and a byte-range
invariant, with public `size`, `get`, `toList` and `ofList` (§5/§6; F19). Ordinary model
equations specify their observations (D25).

| Exact pinned EELS source | Lean declaration/public type and domain | Success/effects | Ordered failures/handler | Model law | Deterministic/differential evidence |
|---|---|---|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:395–404` | `STFSpec.Commit.bytesToNibbleList : ByteArray → Nibbles`; every finite byte array | High then low nibble; length `2*n`; pure | None on this domain; no O-row | `toList_bytesToNibbleList`; `size_bytesToNibbleList`; `get_bytesToNibbleList_high/low`; `highNibble_mul_add_lowNibble` | `NibblesGuards.allByteSplits` (all 256); empty/zero/ff/long buffers; authenticated driver |
| `src/ethereum/merkle_patricia_trie.py:360–392` | `STFSpec.Commit.nibbleListToCompact : Nibbles → Bool → ByteArray`; every finite bounded path and leaf flag; `Nibbles` supplies the range premise | Four flag combinations, even zero padding/odd first digit, ordered pairs; pure, nonempty `n/2+1` bytes | None on this domain; invalid Python nibble values are outside it, not a new runtime error API | `nibbleListToCompact_eq_model`; `size_nibbleListToCompact`; `nibbleListToCompact_nonempty/pair/header/flag/first/empty` | `NibblesGuards.allCompactFlags` (all ordered pairs/both flags and singleton flags); empty/odd/even/long paths; authenticated driver |
| `src/ethereum/merkle_patricia_trie.py:350–357` | `STFSpec.Commit.commonPrefixLength : Nibbles → Nibbles → Nat`; every pair of finite bounded paths | Stops at first mismatch or either end; pure | None on this domain; no O-row | `commonPrefixLength_eq_model`; `_le_left/right`, `_symm`, `_self`, `_take_iff`, `_equal_prefixes`, `_maximal` | Empty/proper prefixes in both orders, first/end mismatch and 4096-digit common prefix; authenticated driver |

`STFSpec/Conformance/Commit/NibblesGuards.lean` owns deterministic value guards; `STFSpec/Conformance/Commit/NibblesCallerProofs.lean` composes public laws and observers. `STFSpec/Conformance/Commit/nibbles_differential.py` invokes the three actual pinned Python functions. It authenticates current source/lock and installed dependency RECORD bytes, checks exact Python input/result classes before normalization, preserves source/environment identity before/after and retains class/domain/authentication negative controls. Emitted guards compare full outputs, including long paths. This finite reference evidence supplies no EEST guest execution or whole-trie theorem.

Run from the repository root with the pinned EELS environment and an evidence destination outside both repositories:

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/nibbles_differential.py \
  --eels EELS --output EXTERNAL.lean
```

The interpreter, installation/startup and installed dependency RECORD remain trust inputs. The reference import setup may change its recursion limit; the driver records the limit before and after imports and does not change it manually.

### Implemented internal-node encoding

`STFSpec/Commit/InternalNode.lean` implements the existing nonrecursive §5 type:
children are already encoded `RlpItem` structures/references. Its total assembly
and operational model equalities and local effect laws are proved on all typed
inputs. The finite source comparison supplies bounded Python evidence.
Raw database construction is documented separately below. This C6 slice implements
no partial-witness node/cache. Recursive C7 construction and the C8 local root are
supplied below.

| Exact pinned source | Lean declaration/public type and domain | Success/effects | Ordered failures/handler | Public laws | Regression evidence |
|---|---|---|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:88–183,228–241` | `InternalNode`; `assembleInternalNode : Option InternalNode → RlpItem`; every finite bounded path, arbitrary byte/list field, sixteen ordered branch children | None is empty bytes; leaf/extension HP followed by the unchanged field; branch children then value at position 16; pure | None in the typed domain; unsupported Python classes/fields are outside the caller interpretation | `assembleInternalNode_eq_model`, `_none/leaf/extension/branch`; `branch_items_get/value/length` | Empty/odd/even HP, empty extension, nested values, distinct ordered children/value-last |
| `src/ethereum/merkle_patricia_trie.py:213–249`; locked `ethereum_rlp/rlp.py:66–88,91–140` (0.1.6) | `encodeInternalNode : {m} → [Monad m] → [KeccakQuery m] → Option InternalNode → m RlpItem`; operationally all typed inputs; standard correspondence requires complete `Rlp.Encodable (assembleInternalNode node)` | One assembly and one packed RLP encoding; complete width < 32 returns the structure; otherwise exactly one whole-preimage query and all 32 answer bytes | No local error/guard/handler; original monadic query failures propagate; no guest outcome selected here | `encodeInternalNode_eq_model`, `_eq/inline/hash/none/id/of_pure_answer/recording`; `run_encodeInternalNode_exceptT/stateT/error`; `toList_encode_assembleInternalNode`, `size_encode_assembleInternalNode` | 31/32/33 bytes from HP parity, fields, nested payload, branch value and child 7; arbitrary/failing oracles and transformer client |

`InternalNodeGuards.lean` compares complete byte/list trees, preimages and answers;
`InternalNodeCallerProofs.lean` composes public laws, complete domain premises,
child ordering and transformer contexts.
`STFSpec/Conformance/Commit/internal_node_differential.py` authenticates the current
pinned source/lock and installed ethereum-types/ethereum-rlp RECORD bytes and exact
classes/origins before and after running with the isolated pinned venv launcher
`-I -B`. It covers absence, leaf/extension paths and fields, ordered branch items,
thresholds, nested structures and long values/paths. Adjacent `encode_node` (C10)
observations, expected-exception checks and source/effect observations are recorded
separately. Altered actual inline/digest results exercise the production result
validator, and changed observed lock bytes exercise the Driver rejection path.
The catalog is fixed; the seed does not vary it. Missing `-I`/`-B` startup rejection
checks are separate from the in-run controls. Output metadata owns case/control
counts and source/environment identities.

The driver compiles generated Lean guards with warnings fatal. Each guard compares
full assembly, RLP bytes, concrete `Id` output, arbitrary recording-oracle answer,
query preimages and error propagation. Instrumentation is restored in `finally`.
The driver does not manually change resource limits; pinned reference imports may
change them (`src/ethereum/__init__.py:30`). Interpreter/startup, the pinned
installation and RECORD remain trusted inputs. This is finite source
evidence; EEST execution, throughput and host-resource acceptance remain unverified.

From the repository root, reproduce with an output outside both repositories:

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/internal_node_differential.py \
  --eels EELS --output SCRATCH.lean
```

Python tuple/list and byte/fixed-byte classes are normalized only after exact
class checks. Richer Extended fields require a caller-owned byte/list
interpretation; the existing `RlpItem` API asserts no raw Python class equality
or totality for arbitrary unsupported/custom/cyclic Python objects. Q47's total
completion governs unconditional operational laws. For standard/pinned
correspondence, `encodable_assembleInternalNode_leaf_iff/extension_iff/branch_iff`
retain HP width, every field and the complete joined encoded payload bound,
rather than assuming only child encodability. Actual trie/schema callers must
establish these premises and reference host compatibility.

`encode_account` (in `merkle_patricia_trie.py`) is claimed by `EthStateCommit`.

**External semantics.** `ethereum_rlp.rlp` encode/decode and `Extended` (owned by `EthCodec`): this module relies on decode being **strict** (non-canonical length prefixes and single bytes `< 0x80` wrapped as strings are rejected, truncated input rejected [executed]) and on `Rlp.encode_eq_of_decode_eq_ok` and `decode_success_encodable` ([EthCodec §7](EthCodec.md#7-contract-and-laws)) for successfully decoded bytes. These proved raw-codec laws supply exact reencoding and the Q47 domain; the complete decoder in §3 privately inherits Encodable through actual parsed child membership and reparses the exact inline encoding. Whole accepted-witness representation/source agreement remains an EthCommit obligation. Leading zero bytes inside strings are just bytes. `ethereum_types` `Bytes`, `Uint`, `ulen`, `slotted_freezable` (value semantics only); `copy.copy` in `copy_trie` (shallow; identity in Lean); `utils.hexadecimal.hex_to_bytes` (G1) for the constant.

### Implemented bounded provider operations (Q49)

These **discharged** sequence support operations in `STFSpec/Commit/Nibbles.lean`
are not additional EELS functions. They supply the typed `Bytes` slice semantics
used at `merkle_patricia_trie.py:538/543/547/556` and ordinary Python byte
lexicographic ordering. All operations are pure: no hashing, state effects,
error constructors, O-row or arbitrary key-size cap. `Fin 16` supplies digit
bounds; all natural counts/offsets are accepted, including enormous ones.

| Source/support semantics | Lean declaration/public type and domain | Success/effects and failures | Public laws | Deterministic/differential evidence |
|---|---|---|---|---|
| Lean bounded generator support (Q49), not an EELS function | `Nibbles.generate : Nat → (Nat → Fin 16) → Nibbles`; all natural lengths and bounded callbacks | Exactly `n` digits; callback visits ascending `0..n-1`, none at zero or outside the interval; pure, no error result | `size_generate`, `get_generate`, `toList_generate`, `generate_congr`, `generate_zero` | `NibblesOperationsGuards.allGenerators`: zero/15/affine/mixed callbacks, empty/singleton/64/4096/4097 full outputs; bounded callback congruence and zero tests; Python sequence support differential |
| Typed `Bytes` copying windows, `merkle_patricia_trie.py:538/543/547/556`; ethereum-types 0.4.1 | `Nibbles.extract : Nibbles → Nat → Nat → Nibbles`; all bounded paths and natural start/stop offsets | Start inclusive, stop exclusive, clipped at size, reversed/equal/unavailable windows empty; no effects or failure | `size_extract`, `get_extract`, `toList_extract`, `extract_of_stop_le_start`, `extract_of_size_le_start` | `allWindows`: every small window plus 128/1024-bit offsets; long clipped/reversed windows; actual typed-index Python `Bytes` slice observations |
| Prefix/suffix copies of the same sequence model | `Nibbles.take`, `Nibbles.drop : Nibbles → Nat → Nibbles`; every natural count | Oversized take retains the path; oversized drop returns empty; no effects or failure | `toList_take/drop`, `size_take/drop`, `get_take/drop`, `take_zero`, `drop_zero`, `take_size`, `drop_size`, `take_of_size_le`, `drop_of_size_le`, `take_take`, `drop_drop`, `take_drop`, `drop_take`, `size_take_le`, `size_drop_le` | All small and huge offsets, full long prefix/suffix outputs; public symbolic clipped/composed windows |
| Python byte lexicographic order, a support helper rather than new EELS function | `Ord Nibbles`, `Std.TransOrd Nibbles`, `Std.LawfulEqOrd Nibbles`, `DecidableEq Nibbles`; all finite bounded path pairs | First differing digit determines order, proper prefix first; leading zeros significant; comparator equality is actual path equality; pure, no failure | `compare_toList`, `compare_eq_eq_iff`, `compare_of_toList_eq` | All 16×16 digit pairs; empty/proper prefix, unequal lengths with first/last mismatch, significant zero, long equal/prefix/mismatch paths; actual Python byte order; real map distinct-key/overwrite tests and symbolic insert/lookup/extensionality |
| Remaining-length and maximal-prefix provider support | All paths; strict suffix laws require `level < x.size` and `0 < n`; bounded prefix equivalence requires `k ≤ a.size` and `k ≤ b.size` | No consumer recursion, key filtering or root selection is implemented | `size_drop_add_lt`, `size_drop_succ_lt`, `take_commonPrefixLength`, `take_eq_iff_le_commonPrefixLength` | `NibblesOperationsCallerProofs.remaining_length`, `prefix_paths`; every new public law has a symbolic public-only client |

`STFSpec/Conformance/Commit/NibblesOperationsGuards.lean` owns complete-value
regressions; `NibblesOperationsCallerProofs.lean` uses only public seams for map
insert/lookup/extensionality, clipped windows and prefix/measure support.
`STFSpec/Conformance/Commit/nibble_operations_differential.py` executes bounded
sequence support observations with the frozen venv launcher `-I -B`,
authenticating all pinned source/lock blobs and installed ethereum-types Python
RECORD rows before fresh source imports. It checks exact classes before
normalization, preserves source identities, retains
invalid-class/domain/authentication controls and emits full Lean output
comparisons through generated `#guard`s. This is finite sequence-support
evidence, not EEST guest execution, new source-operation coverage or measured
C1–C4 completion. Run from the repository root with an evidence destination
outside both repositories:

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/nibble_operations_differential.py \
  --eels EELS --output EXTERNAL.lean
```

### Implemented compact decoding

The pure decoder is **discharged** in `STFSpec/Commit/Compact.lean`. Its narrowly
owned diagnostics live in `STFSpec/Commit/TrieError.lean`; the other constructors
implement the existing §5 type. Complete decoding and pure bare lookup are supplied
in the subsections below; mutation and witness consumers remain unimplemented.

| Exact pinned EELS source | Lean declaration/public type and domain | Success/effects | Ordered failures/handler | Model law | Deterministic/differential evidence |
|---|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:852–882` | `STFSpec.Commit.compactToNibbles : ByteArray → Except TrieError (Nibbles × Bool)`; every finite byte array | Pure; first high nibble bit1 supplies leaf, bit0 parity; ignores high bits2–3 and even low padding; retains odd low digit, then each suffix high before low | Only raw empty input: `.malformed .compactEmpty` (Q48), corresponding to `IndexError` at `:871`; guest inner handler `stateless.py:294` projects existing O4; `:952` extension-path rejection is a later consumer | `compactToNibbles_eq_model`, `_error_iff`, `_ok_iff`, `_success_iff`, `_size`, `_leaf`, `_index_lt`, `_get`; `compactToNibbles_nibbleListToCompact`; `nibbleListToCompact_inj`; normalization/image laws | `CompactGuards.allLeadingBytes` (all 256 with empty/multiple-byte suffixes), exact empty/00/0f/20/2f/f123, canonical odd/even/zero/15/mixed long paths and normalization counterexamples; authenticated `STFSpec/Conformance/Commit/compact_differential.py` |

`CompactCallerProofs.lean` uses the public model/observer laws. The decoder
builds an indexed digit List and crosses `Nibbles.ofList`, which maps it to a
byte List before the packed copy. This local allocation exception is owned by
[DEBT-COMPACT-DECODE](../DEBT.md#debt-compact-decode--temporary-digit-lists).
Run the compact driver from the repository root with the pinned EELS environment
and an evidence destination outside both repositories:

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/compact_differential.py \
  --eels EELS --output EXTERNAL.lean
```

Finite actual-source and native complete-result observations validate this slice;
no node, root, witness or guest acceptance/refinement is discharged.

### Implemented complete generic decoding (Q55)

`STFSpec/Commit/Decoder.lean` supplies the complete operation pair and its three
public equations. Totality and local operational laws are **discharged**; whole
source refinement, consumer adapters and W1 remain separate obligations. The
committed driver and guards supply scoped decode-side B3/DISC-003 evidence for
non-canonical raw/inline inputs. Root/mutation provenance and failure/observation
refinement remain conditional under B3/NEW-COMMIT-1; this is no full gate closure.

| Exact pinned EELS source | Lean declaration/public type and domain | Success/effects | Ordered failures | Laws and conformance |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:885–984,1046–1054` | `decodeRoot` with `Monad m`, `KeccakQuery m`, supplied `emptyRoot`, arbitrary `NodeDB` and root key; returns `m (Except TrieError Ref)` | Empty-root bypass; complete eager recursive fields and actual occurrence caches; inline lists encode and actually reparse; repeated siblings/DAG occurrences query independently | Missing root before query; actual-key current-path cycle before entry query; eligible raw query before strict RLP, then original C14/C15 depth-first first error; underlying query failures forward unchanged | Public `decodeRoot_empty`, `decodeRoot_missing` require plain Monad; private threshold, raw-entry/path, inline Encodable/subterm, leaf fields, cycle, ordered-children and underlying-failure laws; complete `DecoderGuards` and authenticated acyclic source comparisons. Generated canonical child references are compared in §4. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:896–907,937–962` | Private `resolveRef_missing_digest`, `interpret_extension_missing_digest` | An absent 32-byte child reference returns its exact digest as a stub without running either child callback. An extension with a nonempty decoded path retains that stub and its complete parent encoding. | Existing compact-path decoding and the nonempty-path check precede child resolution. | The resolver equation uses plain `Monad`. The extension equation uses `LawfulMonad` to simplify the successful bind. An out-of-tree comparison is described in §4. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:896–907,937–962` | Private `resolveRef_present_digest`, `interpret_extension_present_digest`, `interpret_extension_present_error` | A reached 32-byte child reference present in the database uses the actual entry action at that key and raw value. A successfully decoded branch or stub keeps its fields and the parent encoding. | Compact success and a nonempty extension path precede the child action, which propagates its typed failure before the child-kind check. A successful child of an inadmissible kind gives `extChild`. | The resolver and complete extension action use plain `Monad`, with the existing `KeccakQuery` on the interpreter. Only the pure-error corollary adds `LawfulMonad`. Out-of-tree controls in §4. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:896–907,937–962` | Private `resolveRef_inline_item`, `interpret_extension_inline_action` | For an inline child list, the action reencodes the complete child, retains the existing hash threshold and recurses on the actual parsed child with its acquired hash. | A reached descendant error is returned before the parent child-kind check. Earlier compact-path validation still precedes child acquisition. | The resolver and interpreter equations use plain `Monad`. The interpreter retains `KeccakQuery`, parent and child `Encodable` proofs, and the nonempty decoded path. Out-of-tree controls in §4. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:896–907,964–984` | Private `resolveRef_absent_or_missing`, `resolveChildren_pure_at_each_slot`, `interpret_branch_with_unavailable_children` | An empty child field gives an empty slot. A digest absent from the database gives a stub without entering either callback. The branch retains all sixteen slots in numeric order, the complete terminal bytes and the supplied parent `Enc`. | Children resolve in slot order before the C14 occupancy check. Under the premises of the branch equation, neither resolution nor the occupancy check fails. | The branch equation assumes complete RLP `Encodable`, the C14 occupancy premise for the slots and terminal, and that each child field is empty or names a digest absent from the database. The single-reference equation uses plain `Monad`. The child fold and branch completion use `LawfulMonad`. Out-of-tree branch comparisons are described in §4. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:896–907,964–984` | Private `interpret_branch_with_resolved_slots` | A byte-string terminal and sixteen actual resolved child slots determine the complete branch in numeric order, with the supplied parent `Enc`. Child representations can vary across slots. | The existing occupancy check follows child resolution. The equation assumes it passes and each actual slot action is pure success. | Complete RLP `Encodable`, actual per-slot outcomes and `LawfulMonad` suffice. The equation does not substitute a pure result for an effectful action. Out-of-tree mixed-child controls in §4. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:1016–1065` | `decodeWitnessToMpt`, same generic classes/arguments plus supplied `secured`; returns `m (Except TrieError IncrementalMPT)` | Packages the successful complete root with the exact flag; retains decoder effects and failures. With `secured`, a complete root failing `securedPathsOk root securedTrieKeyNibbles` instead returns `.malformed .securedPathLength` (Q90), adding no query | Typed and underlying failures of the decode come first and map unchanged; the path check runs only on a complete decoded root | Public `decodeWitnessToMpt_eq` exposes the literal bind tree with plain Monad; `decodeWitnessToMpt_unsecured` (the pre-Q90 wrapper) and `decodeWitnessToMpt_secured` (errors kept, then exactly the failing roots rejected); private public-import clients use explicit LawfulMonad for the accepted, rejected and error cases and test full fields, states and both flags |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:885–984,1046–1065` | Private `decodeRoot_query_transport`, `decodeWitness_query_transport` | A map that preserves `pure`, `bind` and every complete `KeccakQuery` action transports both decoder actions on the same inputs. | The equality covers the complete action, including typed failures and the secured wrapper. | Both monads use plain `Monad`. The proof uses the supplied map laws and the decoder’s existing recursion. Section 4 records the checks. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:885–907,937–984,1046–1065` | Private `decodeRoot_id_positive`, `decodeWitness_id_positive`, `positiveExtension_descend` and `positiveBranch_descend` | Success at concrete `Id` gives a nonempty path for each decoded extension. The certificate descends through the extension child and through every selected branch slot. Empty nodes and unresolved stubs are endpoints. | The private proof uses the existing path check before child resolution. | The wrapper law covers both values of `secured`. Section 4 compares successful results with pinned EELS under assertions. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:910–929,937–984,1046–1054` | Private `decodeRoot_id_keeps_encoding` and `authentic_decoded_root_cache` | A materialized `decodeRoot` result at a fixed `Id` query carries the exact stored root bytes. The cached digest is absent below 32 bytes and is the supplied query’s answer from 32 bytes onward. | The laws assume a successful materialized node. Empty roots take their existing paths. | If `NodeDB.Authentic` holds for the same query function, the cached digest in the long case is the lookup key. Section 4 checks the threshold and alias-key cases. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:910–929,937–984,1046–1065` | Private `decodeWitness_id_root` and `decodeWitness_id_keeps_encoding` | A materialized witness root at a fixed `Id` query carries the same stored bytes and cached answer as the underlying `decodeRoot` result for either secured flag. | The laws assume wrapper success and use the existing postcheck when secured. | The cache is absent below 32 bytes. For an eligible row the existing root law identifies its digest with the lookup key under authenticity for the same query. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:47,952,987–1013,1046–1065` | Private `DepthAtMost` and `secured_decode_depth` | A successful secured `Id` decode returns a tree with at most 65 node occurrences on each path. Absence contributes zero occurrences. A leaf or unresolved stub contributes one. | Positive extension paths consume at least one nibble. A branch consumes one. The proof uses the successful postcheck. | The certificate is a proposition about the returned tree. It supplies no bound on the decoder's work before the check, host resources or whole witness agreement. |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:47,987–1013` | `securedTrieKeyNibbles : Nat` (64); `securedPathsOk : Ref → Nat → Bool`, every finite bare root and remaining count | Pure Boolean over every decoded occurrence: absence and hashed stubs pass; a leaf needs `path.size = remaining`; an extension needs `path.size < remaining`, its child checked at `remaining - path.size`; a branch needs `0 < remaining`, each child checked at `remaining - 1` | None; which check fails, and traversal order, are not observable (Q90) | Public `securedPathsOk_none/_hashed/_leaf/_ext/_branch` equations; `DecoderGuards` secured controls; complete source comparison below |

The private outer recursion decreases the finite list of database keys outside
the current path after inserting an actual present key. The private inner
recursion decreases the actual parsed RLP subterm size, using inherited Encodable
and `Rlp.decode_encode` to prove exact inline reparse identity. These measures and
key enumeration are erased proof support; there is no executed budget, fallback,
completed-node memo, authentication premise or added admission invariant. The current
path is a persistent `Std.TreeSet Hash32 compare`: each child call extends its parent's
set by copying only O(log d) tree nodes, so a chain of depth d costs O(d log d) (C17).

`STFSpec/Conformance/Commit/DecoderCallerProofs.lean` uses only the public decoder
declarations and the public Q90 equations. Q90 controls in `DecoderGuards.lean` check
that a secured decode makes exactly the unsecured decode's queries and then returns the
same root or the one diagnostic: root leaves of 0, 1, 63, 65, 66 and 128 nibbles fail
and 64 passes; branch children at 62/63/64; extensions of 62–64 nibbles above stubs and
branches, alone and below a branch; a branch with no nibble left; stubs skipped at any
depth; a decode diagnostic winning over a path failure; and the empty-root bypass. Seven
mutants of the check (leaf `≤`/`≥`, extension `≤`, branch without its guard or its
decrement, stubs failing at zero, no check) each fail a guard. `DecoderGuards.lean` observes complete recursive fields, all raw/cache
bytes, preimages/answers and retained effects with arbitrary stateful/failing
oracles. Controls include all sixteen earliest branch positions, root-seeded
cycles, diamond/repeated siblings, raw lengths 31/32/33, all C16 cases and the
supplied-empty-root child flip. The complete differential driver authenticates
the original pin/lock, supplied RLP/types raw wheel SHA-256 and size against that
lock, corresponding installed Python bytes and trusted crypto RECORD bytes,
traces unchanged original functions and compares full acyclic source outcomes to
Id and concrete recording-state runs, including each actual returned secured flag.
At `59c1473d` (seed 142) it compares 394 cases under both flags, 788 records, all
equal; it classifies the three `_validate_secured_trie_paths` assertions, at that
function only, as the Q90 wire. With secured set, the 171 decodes that succeed
unsecured fail the path check, 20 succeed, and every other outcome is unchanged.
The interpreter/host and installed crypto RECORD remain trusted inputs. Strict
output framing rejects bool/int confusion, invalid tags/widths and
missing/duplicate/trailing records.

Obtain `ethereum_rlp-0.1.6`, `ethereum_types-0.4.1`, `mypy_extensions-1.1.0`,
`typing_extensions-4.15.0` and the platform-compatible `pycryptodome-3.23.0` wheels
from the corresponding wheel URLs in pinned EELS `uv.lock`; check each raw file's
SHA-256 and size against its lock row. Use a fresh source checkout at the reference
pin and an isolated `.venv` containing those five packages only. Pass the exact
RLP/types wheel paths below; the driver independently rechecks their lock hashes
and sizes and complete installed Python inventories. Create a new external output
directory for each run. Full dependency acquisition via frozen `uv sync --no-dev`
is also supported, with its host/install inputs retaining the shared driver contract.

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/decoder_differential.py \
  --eels EELS --output EXTERNAL.lean --rlp-wheel RLP.whl --types-wheel TYPES.whl
uv run --no-project --python 3.12 python -B STFSpec/Conformance/Commit/decoder_differential.py --self-test
uv run --no-project --python 3.12 python -B -O STFSpec/Conformance/Commit/decoder_differential.py --self-test
```

Finite comparisons supply conformance evidence. They do not prove full witness
agreement, Node.WF/cache bundles, generic action/result-cache lifetime, consumer
Id/error bridges, mutation/root agreement, security, host O12, production costs
or guest readiness. WitnessError/O4 adapters remain unimplemented.

### Implemented decoder field diagnostic declarations (Q52)

`TrieError.lean` implements the two diagnostic declarations. The complete C14
dispatch is supplied in the complete generic decoding subsection above. These
declarations add no acceptance rule or adapter.

| Exact pinned source | Lean declaration/public type and domain | Success/effects | Ordered failure/handler | Support laws | Evidence |
|---|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:929,937–940` | `Malformed.compactPathList : Malformed`; declaration support only; whole-RLP-decoded two-item node with a list first field | Nominal diagnostic value, no traversal/effect | After whole RLP and arity; before compact decoding; future `TrieError.malformed` → WitnessError → O4, inner `stateless.py:294–295`; adapter unimplemented | Ordinary inductive distinctness and wrapper injectivity; `DecoderDiagnosticCallerProofs.malformed_inj` | `c2c0c0`, `c2c078`; competing `c4c0810180` rejects in the actual codec first |
| `src/ethereum/forks/amsterdam/incremental_mpt.py:940–944` | `Malformed.leafValueList : Malformed`; declaration support only; successful compact decoding with leaf flag and list second field | Nominal diagnostic value, no traversal/effect | After compact success/leaf flag; raw-empty failure wins; descendant failures propagate unchanged; same unimplemented adapter/O4 as above | `compact_error_distinct`, `nonempty_compact`, `node_wire_bound`, `failed_rlp_no_item` compose public existing contracts | `c220c0`; competing `c220c080` codec failure; `c280c0` raw-empty compact failure; `c22080`, `c22078` source acceptance controls |

`DecoderDiagnosticGuards.lean` distinguishes every diagnostic and TrieError
wrapper (including distinct payloads), compares complete actual RLP parses of
minimal/competing/descendant controls, and actual compact results for all sixteen
flags and noncanonical padding/high bits. `DecoderDiagnosticCallerProofs.lean`
uses only public codec/compact/diagnostic contracts. The finite source driver
runs genuine pinned `_decode_witness_node` and asserts ordered exception lines
for ten named cases, at their `59c1473d` source lines. It records all 85 complete outcomes, checks aggregate counts
and the allowed exception classes, restores tracing and repeats every call untraced. Full raw
values, complete source/lock and installed types/RLP/crypto identities are
retained before/after. Emitted guards compare actual successful RLP and compact
values against Lean seams; there is no Lean whole-node diagnostic comparison.

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/decoder_diagnostic_differential.py \
  --eels EELS --output EXTERNAL.lean
```

Interpreter/startup, frozen installation/RECORD and host remain trust inputs.
Uncommitted local finite native checks are separate support evidence. The command
above is the committed source-only reproducer, emitting interpreter `#guard`s;
no native diagnostic runner is committed here.
These earlier diagnostic-seam observations discharge no whole decoder,
WitnessError adapter, W1, guest or resource gate. The complete operation and its
current evidence are owned above.

### Implemented mathematical-root domain support

Q50 ([issue #26](https://github.com/alexanderlhicks/leanerSTFSpec/issues/26))
clarifies the reachable helper domain. `STFSpec/Commit/Root.lean` implements
the **pure domain/descent support** in this subsection, not a new EELS
operation or root. Private callback-based branch support is described below.
Its private partition retains full keys and values, uses an explicit packed-digit
bounds guard. `RootDomainGuards.partition` tests the filter expression in the
public `PatricializeDomain.child` statement. `RootDomainGuards.remaining` tests a
local copy of the measure expression `(obj.keys.map (fun k ↦ k.size - level)).sum`;
this is a termination sum, not a runtime/aggregate-cost bound. No repeated-prefix
search is adopted.

| Exact pinned EELS context | Lean support/public domain | Success/effects and failures | Proved law | Deterministic evidence |
|---|---|---|---|---|
| `merkle_patricia_trie.py:507–543` | `PatricializeDomain : ExtTreeMap Nibbles ByteArray → Nat → Prop`; arbitrary finite full keys/byte values | Proof seam only; no queries/errors/rejection or outside-domain completion | `PatricializeDomain.zero`, public `depth`/`consumedPrefix` | `RootDomainGuards.domainCheck_iff`; empty/singleton/multikey, short-key and inconsistent-prefix counterexamples |
| `merkle_patricia_trie.py:567–571` | Ending keys and branch lookup on this domain | Unique ending key; optional empty value stays present; no new effects | `ending_unique`, `ending_prefix_key`, `branch_value_representative_eq` | `RootDomainCallerProofs.ending_value/absent_branch_value`; actual insertion permutations and empty/prefix key values |
| `merkle_patricia_trie.py:564–576` | Public `PatricializeDomain.child` over the explicit guarded `obj.filter`, each `Fin 16` | Keys remain full; ending keys excluded before digit access; empty children allowed; strict sum requires the domain and `obj.size > 1` | public `ending_not_mem_child`/`child`; private `child_keys`, `mem_child`, `child_lookup`, `multikey_measure_pos`, `child_measure_lt` | All sixteen complete child key/value outputs, sums/domain/strictness including empty groups; symbolic `root_child` |
| `merkle_patricia_trie.py:555–562` | Public `PatricializeDomain.extension`; all keys reach and agree at `level+amount` | Pure domain preservation; private strict descent requires `obj.size > 0` and `amount > 0` | `extension`; private `remainingSum_extension_lt`/`extension_measure_lt` | Odd 257/259-digit prefix keys, complete retained paths/sums; zero advancement/empty-map/singleton-zero counter-premise guards |

`RootDomainGuards.cases` compares complete structured outputs through committed
`#guard`s. Uncommitted local finite native checks execute those same expressions
as separate support evidence. To reproduce them, compile a temporary executable
importing `STFSpec.Conformance.Commit.RootDomainGuards` and check every named
`RootDomainGuards.cases` result. No native support runner is committed here.
Pinned `mpt:478–581` was read directly, without a replacement oracle.
The universal support proofs consume only public Nibbles and Std laws. Recursive
C7/C6 construction and every-node representative independence are supplied below.
The total local C8 wrapper is supplied below. Canonicality, whole-source refinement,
assembled-node `Encodable`/host premises,
F20 consumer coherence, D5 coupling and C1–C4 remain open.

### Implemented mathematical-root longest shared-prefix support

`Root.lean` adds private pure selection used by the C7 constructor. The actual
finite map retains full keys and every byte value. `selectSharedPrefix` traverses
its ordered key list once, handles an empty map as `none`, and otherwise returns
a selected member and additional length. `sharedPrefixFold` initializes the cap
from that member's remaining length, compares pairs at the current `level`, shrinks
the cap and stops at zero. `sharedPrefixScan` structurally consumes a remaining
counter; explicit `size` bounds guard both `get` indices. It neither copies suffixes
nor scans the consumed prefix. The ordinary List/drop reference is proof support.

| Exact pinned EELS context | Lean private support and domain | Success/effects and failures | Ordinary proof | Deterministic/source evidence |
|---|---|---|---|---|
| `merkle_patricia_trie.py:534,543–552` | `sharedPrefixScan`, `pairSharedPrefix`, `sharedPrefixFold`; all finite paths, natural levels/caps | Pure capped longest suffix-prefix length; guarded exhaustion; no query/error or new input restriction | `sharedPrefixScan_model` at all valid bounds; all-input `pairSharedPrefix_model`; `sharedPrefixFold_model` | Owner-private pair/fold examples; capped/unequal/empty/4097-digit complete observations |
| `merkle_patricia_trie.py:534,543–552` | `selectSharedPrefix : ExtTreeMap Nibbles ByteArray → Nat → Option (Nibbles × Nat)`; private support only | `none` exactly for empty keys; otherwise an actual member and selected length; values unaffected | `selectSharedPrefix_none_iff`, `selectSharedPrefix_member`, `selectSharedPrefix_domain` | Empty/singleton/ending keys, empty values, insertion permutations; genuine source leaf/extension/branch prefix observations |
| `merkle_patricia_trie.py:555–562` | `sharedPrefixFrom` on `PatricializeDomain obj level` and a real member | Every full key reaches and agrees at `level+amount`; positive length supplies existing extension and strict sum descent | `sharedPrefixFrom_le_iff/domain/bound/maximal/positive_descent` | Universal domain/extension/child clients; arbitrary consumed depth, odd unequal keys, complete long paths and sums |
| `merkle_patricia_trie.py:534,543–552` | Same domain and explicit selected-member premises | Length and complete additional prefix independent of member; identical full-key sets give identical length regardless of values/history; zero excludes a common positive next domain | `sharedPrefixFrom_representative_eq/prefix_representative_eq/keys_eq/zero_iff` | Alternative members, all16 next digits, prefix relationships; wrong-depth/consumed-prefix negatives where premises fail |

`RootPrefixGuards` observes the legible List/drop reference through public path
and map contracts. Root's all-input `pairSharedPrefix_model`, `sharedPrefixFold_model`,
`sharedPrefixFrom_model` and `selectSharedPrefix_model` equalities connect those
reference expressions to the private packed implementation. Private law clients
and finite scanner checks live in Root; no private declaration names are constructed
by consumers. `RootPrefixCallerProofs` consumes public domain fields and the existing
`child` law. No provider storage or generated provider equations are unfolded.
The selector allocates one list of full-key references through public `obj.keys`; scan work is bounded by each current cap and matching remaining digits,
with no packed key copy. These are source-structure bounds, not allocation/throughput
measurements or completed C1–C4. There is no new D18 performance exception.

The finite authenticated source driver executes genuine pinned `patricialize` both
with and without a restored trace hook. It reads complete selected prefix values
from the top frame and checks exact node/path classes before normalization; no
callable, class, recursion, encoding or hash is replaced. Current source/lock and
installed types/RLP/crypto identities are checked before and after. Full prefix
observations are emitted as Lean reference guards and elaborated with
`lake env lean -DwarningAsError=true`. The committed driver does not compile or run
a native Root executable; the all-input owner equalities provide the implementation
bridge for these reference observations:

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/root_prefix_differential.py \
  --eels EELS --output EXTERNAL.lean
```

This subsection supplies pure selection support; recursive C7 and every-node
choice independence are supplied below. C8/root composition, canonicality,
source-root agreement, complete assembled-node `Encodable`, oracle coherence/coupling,
host/resources and guest acceptance remain open. No outside-domain behavior is selected.


### Mathematical-root private branch support

`Root.lean` reuses its existing guarded full-key `childPartition`, with ordinary
List/filter reference equality, exact optional lookup, disjointness and coverage.
`branchParts` is a private pure decomposition model with sixteen numeric maps
and an optional ending lookup. On the explicit domain and a real member, that
lookup is present exactly for the unique ending key, with its original bytes;
`some empty` remains distinct from `none`. The decomposition and ending bytes
are representative independent.

The private `branchStage` supplies each full child map, an erased equality
identifying that actual partition, and its next-depth domain proof to a callback.
`Vector.ofFnM` sequences the callback then actual C6 `encodeInternalNode` for
ascending digits 0..15. The returned branch defaults the ending lookup only at
its final `.bytes` field and does not encode or hash the parent. Ending lookup
is direct; it does not build another vector of sixteen maps just to project a
field. This support subsection adds no recursive constructor or root wrapper.
The recursive C7 below uses the equality witness for strict descent on the supplied
child without repeated filtering.

| Exact pinned EELS context | Lean private support and domain | Success/effects and failures | Ordinary proof | Deterministic/source evidence |
|---|---|---|---|---|
| `merkle_patricia_trie.py:564–572` | Existing `childPartition`; `branchParts : ExtTreeMap Nibbles ByteArray → Nat → Nibbles → BranchParts`; full finite maps | Whole keys/values retained; guarded digit reads; optional ending bytes including empty; pure | `inChild_reference`, `childPartition_model`, `mem_child`, `child_lookup_model`, `child_disjoint`, `child_coverage`, `ending_excluded`, `childPartition_domain`, `branchParts_get/ending_present/ending_none_iff/ending_representative` | Owner-local universal partition/lookup/index/ending examples; all16 groups, empty map/depth999, ending and continuing keys, long odd full paths, member/insertion alternatives, wrong-domain negatives |
| `merkle_patricia_trie.py:574–577` | `childAction`, `childReferences`; supplied child callback with actual-partition equality and next-depth proof | Construct then actual C6 encode for each digit; the first-callback error theorem assumes its run is pure error; finite guards cover later failure positions | `childReferences_first/list/pure`, `childAction_construct_error`, `branchStage_first_error`; reassociation/list equations explicitly require `LawfulMonad`; query instance on `ExceptT ε m` needs no underlying query instance | Complete State/ExceptT traces, all16 constructor-failure positions and all10 queried encoding failures, actual31/32/33 preimages and full 32-byte answers; genuine pinned ascending construct/encode observations |
| `merkle_patricia_trie.py:578–581` | `branchStage : ... → m InternalNode`; private callback support only | Sixteen references then defaulted ending bytes; no parent query; retains empty values | `branchStage_assembled`, `branchStage_representative`, `branch_reference_position`, `branch_value_position`; representative rewriting needs no `LawfulMonad` assumption | Whole assembled wire/state, empty and nonempty ending fields, all members and insertion permutations; one-child/empty-value example preserves Q50 and supplies no canonical occupancy theorem |

`RootBranchGuards` uses explicitly labeled test instrumentation of verified actual
private Root names; it copies no recursive executable algorithm. Private branch
law examples live in Root; reusable `RootBranchCallerProofs` clients use existing public
`PatricializeDomain`, Nibbles, Std, Vector and InternalNode laws. Provider storage
and generated provider equations are not unfolded. A branch performs at most
sixteen guarded filters, one per executed callback, retaining full keys. This
source-structure bound and final emitted-code inspection supply no allocation,
throughput or C1–C4 result and require no new D18 exception.

The fresh driver below authenticates pinned source/lock, installed types/RLP/crypto
and exact classes before normalization and after execution. A restored trace hook
observes genuine top-level branch groups, optional ending selection, and all sixteen
alternating child construction/encoding calls. Complete source results match
untraced replays; no source callable, class, recursion, encoder or hash is replaced.
It emits complete grouping/ending observations for source-selected and minimum
members, including reversed insertion and complete31/32/33 child encodings.
The driver compares grouping and optional ending lookup; it does not compare the
complete callback stage. Committed stage guards independently compare full
assembled wire/state, including a nonempty ending value at position sixteen.
Those support fields, not recursive Lean construction/root agreement, are compared
by generated guards. Uncommitted local finite native checks exercise complete
stage outputs and traces; §4 describes their reproduction. No native runner is
committed here. Reproduce the committed source driver with:

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/root_branch_differential.py \
  --eels EELS --output EXTERNAL.lean
```

The interpreter, frozen installation/RECORD, startup and host crypto remain trust
inputs. No Python-host or generic-oracle coupling interpretation is adopted.
Q50 allows empty byte values: `{[] ↦ empty, [0] ↦ empty}` forms a branch with one
occupied numeric reference and an empty byte field under the supplied finite
callback. A later canonical occupancy/lookup theorem needs appropriate value
premises; no rejection or domain restriction is introduced. Recursive C7 and
every-node choice independence are supplied below. C8, canonical witnesses,
complete assembled-node `Encodable`, source-root correspondence, F20 coherence/D5
coupling and resources remain open.

### Implemented recursive mathematical construction (C7)

`patricialize` in `Root.lean` implements C7 on Q50's actual finite full-map domain,
under the existing `Monad`/`KeccakQuery` parameters. This is the already specified
operation ([issue #34](https://github.com/alexanderlhicks/leanerSTFSpec/issues/34)).
It visibly dispatches empty, singleton, positive longest shared prefix, then branch.
Empty returns `pure none` before selecting a member or querying. Singleton uses
that full key's actual `drop level` and original complete value. Extension copies
only its new segment, recurses on the same full map at the advanced depth and
C6-encodes the child once. Branch uses the accepted private ordered support,
recursing on the supplied child map rather than filtering it a second time. Each
of sixteen ascending construction/encoding pairs precedes the final defaulted
ending field. The C7 return performs no parent encoding or parent query.

| Exact pinned EELS | Lean public operation/domain | Success/effects and failures | Ordinary equation/proof | Deterministic/source evidence |
|---|---|---|---|---|
| `merkle_patricia_trie.py:507–581` | `patricialize : (obj : ExtTreeMap Nibbles ByteArray) → (level : Nat) → PatricializeDomain obj level → m (Option InternalNode)`; no key/value/length cap | Empty/singleton terminal; recursive extension and sixteen ordered full-key children use actual C6; original oracle errors retained; no new local error or outside-domain completion | `patricialize_empty/singleton/extension/branch`; generic equations retain bind association; `patricialize_branch_lawful` explicitly requests `LawfulMonad` | `RootConstructionGuards`: full node variants/paths/nested fields/values, arbitrary State answers and all first errors at actual leaf31/32/33 boundaries and an extension over a hashed branch; authenticated complete source comparisons |
| `merkle_patricia_trie.py:531–581` | Private `patricializeWith` with valid map/depth-dependent member selectors; public operation supplies `minimumKeySelector` | Alternative selectors are used afresh at every recursive descendant; no query commutation, collision or constant-coherence premise | Private well-founded `patricializeWith_independent`; singleton-member equality, existing prefix/ending independence and strict child/extension descent; public arbitrary-member dispatch equations | Actual alternative selectors for every input member and changing descendant depth; genuine source first-member/insertion variants of the same final map |
| `merkle_patricia_trie.py:507–581` | Same public operation, any two domain proofs or maps with equal optional full-key lookups | Equal complete monadic action, including query effects; different-value insertion permutations need equal final maps | `patricialize_domain_irrel`, `patricialize_ext`; caller proofs use public equations and provider contracts | Repeated different-value writes retain last-write values; empty values and prefix relationships stay permitted |

`patricializeWith_independent` compares two complete recursive constructors, not
just equal final digests or one-step equations. It quantifies arbitrary valid
selectors of each current map and depth, so choices may differ at every node.
The private constructor/selector stay private; public clients consume the ordinary
arbitrary-representative equations, proof irrelevance and optional-lookup extensionality.
`RootConstructionCallerProofs` uses only those public equations and provider laws,
including original ExceptT errors suppressing all later construction/encoding.
`RootConstructionGuards` accesses the actual private selector constructor only as
narrowly scoped test instrumentation and supplies no new production selector API.

Total recursion uses the existing remaining-length sum. Under the multikey premise,
positive advancement and every child (including empty groups) strictly descend.
The actual-partition equality and domain proofs are erased; emitted recursive C
bodies do not call the separately emitted `remainingMeasure`/`remainingSum` definitions.
Prefix selection enumerates one full-key reference list per multikey node and scans
packed remaining digits under the current cap; extensions copy only their label,
singletons their terminal suffix, and branches perform sixteen guarded filters.
These source/C observations supply no aggregate allocation, throughput or C1–C4
result and justify no new D18 exception.

The fresh source driver authenticates source/lock, exact callable/classes and installed
types/RLP/crypto before and after. A restored trace hook records genuine recursive
calls, actual child maps, complete structures and query inputs/answers; untraced
replays match. No callable, class, recursion, encoder or hash is replaced. The
emitted guards compare entire returned structures and full ordered queries,
including ending/continuing keys, empty values, all sixteen groups, odd/long shared
prefixes, unequal lengths, all member/insertion variants and complete 31/32/33-byte
child encodings.

The committed source driver elaborates and guards each complete observation in its
own named definition, then collects them in `sourceConstructions` and exposes
`allSourceConstructions`. This avoids one monolithic
compiler/evaluator workload while preserving every input, structure and query trace;
it raises no resource limits.
Generated map keys and returned paths validate every source digit below sixteen and
use explicit bounded literal lists, so ordinary nonzero-depth domain proofs reduce
without a hex parser or modulo conversion. Complete byte values and queries remain
unchanged.

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/root_construction_differential.py \
  --eels EELS --output EXTERNAL.lean
```

Uncommitted local finite native checks compare complete constructor results and
ordered query/error traces. To reproduce the committed deterministic cases natively,
compile a temporary executable importing
`STFSpec.Conformance.Commit.RootConstructionGuards` and invoke
`RootConstructionGuards.printComplete`. For source cases, compile the generated
`EXTERNAL.lean` as a temporary module and compare every complete `sourceConstructions`
row and `allSourceConstructions`. Retain default limits, warnings as errors and fresh
current-module imports and sidecar identities. No native constructor runner is
committed here.

The evidence is finite C7 source correspondence. C8/root equality, witnesses/caches,
canonical occupancy or decoded lookup simulation, complete assembled `Encodable`,
host/resource equivalence, F20 coherence, D5 generic oracle coupling and guest/security
closure remain separate. Q50's two-key empty-value case still permits one occupied
numeric child; canonicality theorems require their actual representation/value premises.

### Implemented raw node database (C12)

`STFSpec/Commit/NodeDB.lean` implements the C12 seam in `STFSpec.Commit`.
The following rows are implemented for their stated domains, alongside the path,
compact and internal-node operations above. The database is shared read-only by
consumer convention; its authenticity predicate is separate from its representation (F4).
Their shared-contract owner is registered in [contracts.toml](../contracts.toml)
and [COMPOSITION §2](../COMPOSITION.md#2-type-ownership-and-adapters).

| Source at the pin / operation | Public declaration / domain | Success, effects and ordered failure | Ordinary law / deterministic evidence |
|---|---|---|---|
| `forks/amsterdam/witness_state.py:28–30` (`build_node_db`) | `NodeDB.build {m} [Monad m] [KeccakQuery m] : Array ByteArray → m NodeDB`; every raw array, including empty/invalid RLP, duplicates and unused entries | Exactly one query per entry in input order, then insert the raw entry under the returned Hash32; equal answers overwrite. Empty input has no query. An oracle-monad failure stops before insertion and every later query; construction introduces no error or handler/O-row. Caller owns oracle failures; concrete Id has none | `build_eq_reference`, `build_empty`, `build_singleton`, `build_append`, `build_push`; `NodeDBGuards.lean` observes all raw values, traces, arbitrary collisions and all four failure positions; authenticated actual-source differential |
| C12/F4 representation and authenticity | `NodeDB` with `map : Std.HashMap Hash32 ByteArray`; `Authentic (H : ByteArray → Hash32) (db : NodeDB) : Prop` | Every stored entry satisfies `H b = h`; predicate only, with no generic-oracle coherence promise | `authentic_insert`, `authentic_model`, `authentic_build_id` establish concrete authenticity without hash injectivity; `NodeDBCallerProofs.recovered_preimage` supplies the future decoder premise |
| C12/D25 ordered reference and pure model | `buildReference {m} [Monad m] [KeccakQuery m] : List ByteArray → NodeDB → m NodeDB`; `model : (ByteArray → Hash32) → List ByteArray → NodeDB → NodeDB`; all lists/tables | List fold has the same query/insertion order; model extends an arbitrary table with a chosen pure interpretation. Reference is proof support, not a runtime conversion or scan | `buildReference_cons` (LawfulMonad), `build_id_model`, `lookup_model`, `lookup_build_id` expose the full last-matching-entry fold; public-only split/last-write/different-key/reconstruction clients |
| `src/ethereum/forks/amsterdam/witness_state.py:28–30`, C12 last insertion | Existing `NodeDB.build` at `Id` with a supplied fixed query | The lookup returns the last input whose answer equals the requested key. When an input row differs from the row retained under its own answer, the retained row also occurs in the input and the two distinct rows share that supplied answer. | Private `lookup_build_id_last_match` and `shadowed_input_shares_digest`. Section 4 checks duplicate inputs and last retention with a synthetic query. |
| D5/F15 transformer composition | Same ordered reference over StateT/ExceptT; all lists and initial tables, explicit `LawfulMonad` for ordinary reassociation laws | Added state unchanged; added exceptions wrap success; underlying query effects and failures forward exactly | `run_buildReference_stateT`, `run_buildReference_exceptT`, `run_buildReference_error`; both transformer orders and retained/lost state guards |

Run `EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/node_db_differential.py
--eels EELS --output OUTSIDE/NodeDBSource.lean`. The driver calls actual pinned
`build_node_db`, authenticates all pinned source/lock bytes and installed
Python-source RECORD entries before imports and afterward, and compiles fresh
source without cached bytecode. Exact classes are recorded before byte
normalization. Instrumentation restores callables in `finally`, records their
before/after identities and demonstrates query order, last-write collisions and
failure prefixes. Instrumented answers are controls, not concrete Keccak collisions.
The isolated interpreter, startup, frozen installation/RECORD, loader and host
hash backend remain trust premises.

Run `uv run --no-project --python 3.12 python STFSpec/Conformance/Commit/node_db_native.py --observations OUTSIDE/NodeDBSource.observations.json
--output OUTSIDE/native`. Current actual-module setup/import artifacts and fresh
C/olean equality precede owned O3/Werror object compilation. Complete source and
native observations agree with the pinned concrete tables and independent
arbitrary-answer controls, including reconstructed full-256-bit keys, empty raw
values, extra entries, larger tables, sibling extensions and retained-parent checks.
The native link map and exact archive-member/object comparisons identify the
selected owned providers. The parser enforces exact observation schemas, canonical
natural fields and byte-list types/widths before comparing values; validated counts
come from observed tables and traces. Parser regressions run in CI with normal
Python and `-O`; the full native driver requires default Python mode for its
provenance checks. No checksum substitutes for table or trace observations.
These finite functional runs establish no table distribution, throughput,
allocation, C1–C4, R4, generic oracle coupling, decoder/root or guest/EEST claim.


### Implemented mathematical full-map root

C8 is **implemented** as the total local mathematical operation in `Root.lean`.
The public `mathRoot` takes the already prepared full-nibble map and the supplied
empty root; Typed preparation is a separate consumer. Executable dispatch
requires only `Monad` and `KeccakQuery`. Empty maps return the supplied constant
without constructing a node or making a local query. Nonempty maps run actual C7
at zero, then query the complete top assembly once, regardless of its wire width.
Descendant queries precede that final query; an earlier failure suppresses it.

| Exact pinned EELS source | Lean declaration/public domain | Success/effects | Ordered failures/handler | Ordinary model law | Deterministic/source evidence |
|---|---|---|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:478–504` with C6 `:213–249` | `mathRoot : Hash32 → ExtTreeMap Nibbles ByteArray → m Hash32`; every finite full map; supplied C5/F20 empty constant | Empty returns supplied constant, zero local queries; nonempty actual C7 then exactly one query of full top RLP; returns all 32 answer bytes | Original descendant or final oracle failure; no added error/handler or query after earlier failure | `mathRoot_eq/empty/nonempty/ext/id`; private `mathRootReference`, ordinary whole-action `mathRoot_eq_reference` with explicit `LawfulMonad` | `MathRootGuards`, public-only `MathRootCallerProofs`; authenticated genuine original-Trie root driver |
| Same operation in transformer contexts (D5/F15) | `run_mathRoot_exceptT/stateT`; `run_mathRoot_construction_error/query_error`; explicit `LawfulMonad` | Transformer equations retain actual C7 computation and underlying query effects; state at the final query is C7's returned state | Original construction/final-query errors preserved; error law premises state the actual failing action | Authored public run equations, public-only clients | Complete initial state prefixes and every descendant/top first error in finite controls |

The private reference first C6-encodes the constructed top node, then applies
C8's second RLP-width threshold. It observes Python's returned Extended byte/list
result as an `RlpItem`: a returned digest is the raw 32 bytes, while its RLP is
33 bytes. It performs no unchecked conversion from an arbitrary reference item
into `Hash32`. Public `Hash32`/`Bytes`/RLP width laws prove the 33-byte fact for
every answer, including leading zeros. C6's public inline/hash equations then
prove ordinary equality of the full reference and fused actions, with explicit
`LawfulMonad` for eliminated/reassociated binds. This equality uses total RLP
(Q47) and is unconditional on `Encodable`; no collision or concrete-oracle
hypothesis is involved.

Concrete pinned-root correspondence additionally requires compatible prepared
maps and value interpretations, the complete assembly's `Encodable`, coherent
caller-acquired F20 constants and successful source-host behavior. The total local
reference is not an unconditional equality to arbitrary Python objects or host
executions. In particular Python's empty root makes a query on `80`, while the
Q50 local empty branch makes zero queries. No generic equality of those
whole traces is claimed. Raw odd full paths and empty byte values are Q50/C7/C6
composition controls; original typed `Trie` observations retain their real packed
key conversion, default elimination and preparation behavior.

`MathRootGuards` checks full top wires of 31/32/33 bytes, arbitrary full-width
answers (zero, significant leading zeros and high/full-bit patterns), ordered
branch/extension descendant-then-top queries, every first error and nonempty initial
state prefixes with zero/nonzero query counters. It also compares actual private
reference/fused actions, including original errors, without exporting the reference
as a consumer seam. `MathRootCallerProofs` uses authored public laws only.

`STFSpec/Conformance/Commit/math_root_differential.py` authenticates pinned
source/lock and installed types/RLP/crypto RECORD bytes before and after fresh
source imports. Original `Trie`, `trie_set`, preparation, packing, value encoding,
C7, C6, RLP and hashing execute unchanged. A restored trace hook records actual
prepared mappings, complete root bytes and every complete query preimage/answer;
each full call is replayed without tracing. Source-only preparation failures
are distinguished from successful local C8 comparisons. Secured-key preparation
queries and the empty source query on `80` are recorded separately from the local
C8 trace. Insertion variants compare the same final maps; default erasure and
last-write controls retain genuine source behavior. Interpreter/startup, frozen
installation/RECORD and host crypto remain trust inputs. The committed driver
elaborates generated Lean guards comparing complete values, without changing
resource limits. Uncommitted local finite native checks compare the same complete
values; the repository does not supply a native runner for these cases.

Run from the repository root with the pinned environment and an evidence destination
outside both repositories. This command reproduces the source observations and
generated Lean guards:

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/math_root_differential.py \
  --eels EELS --output EXTERNAL.lean
```

This is finite genuine-source evidence. Typed preparation, concrete value bridges, canonicality,
witnesses/caches, whole-source refinement, assembled `Encodable` and host proofs,
F20 acquisition/coherence, D5 generic coupling, aggregate costs, fuel and
guest/security readiness remain open.

### Generic typed-trie storage (C11/Q53)

`STFSpec/Commit/Trie.lean` implements the generic storage and proves its safety laws.
`TrieValue` has exactly total `encode`, separate `Valid` and `encode_ne_empty`
under validity; this class alone supplies no concrete source encoding bridge.
`NoDefault` and `PrepareSafe` are proof predicates, never intrinsic fields.

| Exact pinned EELS source | Public declaration/domain and status | Success/effects | Ordered failures/domain boundary | Model law | Validation |
|---|---|---|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:274–312` | `Trie K V` under `Ord K`; constructor `Trie.mk`; **discharged storage** | All supplied secured/default/map fields retained; any finite map admitted | No runtime guard; directly stored defaults and invalid values admitted | `Trie.ext`, `Trie.ext_lookup`; `Trie.noDefault_empty`, `Trie.prepareSafe_empty`; `Trie.prepareSafe_default_update/secured_update` | Arbitrary defaults/both flags; direct valid stored default is safe but fails `NoDefault` |
| `src/ethereum/merkle_patricia_trie.py:315–322` | `copyTrie : Trie K V → Trie K V`; **discharged storage** | Persistent identity; derived writes leave old observations available | None; source has independent shallow dictionary with frozen values | `copyTrie_eq/data/default/secured/get/noDefault/prepareSafe`, `copyTrie_old_observation` | Copies before insert/overwrite/delete retain complete old maps and results |
| `src/ethereum/merkle_patricia_trie.py:325–338` | `trieSet : [Ord K] → [Std.TransOrd K] → [BEq V] → [LawfulBEq V] → Trie K V → K → V → Trie K V`; **discharged storage/safety** | Actual supplied-default equality erases, every other value inserts; fields retained; no encoding/query/validity branch | No error or `Valid` premise; Python default-equality agreement remains a concrete bridge premise | `trieSet_data/lookup/default/secured/erases_iff/noDefault/prepareSafe_iff/delete_prepareSafe_iff/overwrite` | Arbitrary nonempty defaults; unsafe insert/safe deletion; deletion at another key cannot repair an invalid retained binding |
| `src/ethereum/merkle_patricia_trie.py:341–347` | `trieGet : [Ord K] → [Std.TransOrd K] → Trie K V → K → V`; **discharged storage** | Present value or precisely supplied default, with no effects | None | `trieGet_eq/of_present/of_absent/empty/set_same/set_of_ne` | Same/distinct/missing keys and both setter branches; complete optional and numeric observations |

`STFSpec/Conformance/Commit/TrieGuards.lean` supplies deterministic cases and
separate-predicate counterexamples with a test-local `Option Bytes` validity
interpretation. `TrieCallerProofs.lean` imports the normal owner and uses public
laws only; existing Nibbles, U256, Address and Hash32 key providers and lawful
Nat/U256/Bytes equality demonstrate storage use without production value/key
instances or a `KeyBytes` requirement.

`trie_storage_differential.py` runs through the frozen EELS `.venv/bin/python -I -B`,
with source/pin/lock and installed RECORD/classes authenticated before and after.
It calls original `Trie`, `trie_set`, `trie_get` and `copy_trie`, compares complete
secured/default/maps/getter results and copied old observations, and emits Lean
cases for 216 authenticated source observations. Uncommitted local finite native checks
replayed those cases and local controls through fresh current C/olean and O3 native
objects, comparing 224 complete observations; no native storage runner is committed.
The committed source-only reproducer is
`EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/trie_storage_differential.py
--eels EELS --output OUTSIDE/TrieStorageSource.lean`, followed by
`lake env lean OUTSIDE/TrieStorageSource.lean`. Numeric Uint values/Bytes32 keys
(observed as existing Lean U256 values) and optional Bytes values/finite Bytes keys
are separate concrete interpretations; no key
adapter instance is supplied. Python equality agreement on supplied-default comparisons
is checked as a concrete premise; lawful Lean equality alone proves no arbitrary
heterogeneous Python bridge. Finite comparisons are distinct from the symbolic laws.
This C11 storage slice supplies no preparation API, source bridge theorem, root,
guest/EEST or cost claim; generic preparation is supplied separately below.

### Pure unsecured typed preparation (Q53)

`STFSpec/Commit/Preparation.lean` supplies the generic byte-key contract and pure
preparation seam. `KeyBytes K` has exactly injective `toBytes` and agreement of
`Ord.compare` with byte-list lexicographic comparison. Q54 supplies production
`Bytes` order ([EthBase §3](EthBase.md#3-eels-source-map)). The named production
`instKeyBytesBytes : KeyBytes STFSpec.Base.Bytes` is supplied in the same Preparation
owner, using the direct `STFSpec.Base.BytesOrder` import and exactly
`Bytes.toByteArray`. Its fields cover every finite existing Bytes, including empty
keys, significant zeros, unequal lengths and prefixes. The public `toBytes_bytes`
equation names the exact packed export for consumers, beyond injection/order alone.
Injection applies public
`Bytes.ofByteArray` to export equality and uses `ofByteArray_toByteArray`; order
uses only `compare_toList` and `toByteArray_toList`. Production value-encoding
bridges and concrete Python key/alias/equality interpretations remain open.
Test-local List UInt8 coverage is retained alongside production Bytes-key controls.
Key interpretation is injective; value encoding need not be.

| Exact pinned EELS source | Public declaration/domain and status | Success/effects | Ordered failures/domain boundary | Ordinary law | Validation |
|---|---|---|---|---|---|
| Q53/Q54 provider adapter; `Bytes.toByteArray`, `ofByteArray_toByteArray`, `compare_toList`, `toByteArray_toList` from EthBase; source key context `src/ethereum/merkle_patricia_trie.py:407–448`, inherited content order `ethereum_types/bytes.py:165` (0.4.1) | `instKeyBytesBytes : KeyBytes STFSpec.Base.Bytes`; **discharged functional instance**, every finite existing Bytes with its existing lawful order/equality | Exact complete packed export; injective byte keys and unsigned lexical order, proper prefix first; pure, no query/filter/failure | Conditional on a consumer choosing existing Bytes; supplies no concrete Python alias/equality bridge, encoder, secured policy or cost bound | `toBytes_bytes (k : Bytes) : KeyBytes.toBytes k = k.toByteArray`; ordinary instance fields `toBytes_injective` via public inverse and `compare_toBytes` via public order/export laws; no provider representation unfolding | Private `PreparationCallerProofs` instance synthesis, exact export/injection/order/actual-equality and complete generic map/root clients; private `PreparationGuards` whole Bytes-key maps, reconstruction/overwrite/distinct keys/aliased values, significant zeros, first/last mismatch and raw ordinal bytes `[128]` after `[1]`; List clients retained |
| `src/ethereum/merkle_patricia_trie.py:407–448` | `prepareTrieModel : Trie K V → ExtTreeMap Nibbles ByteArray`; `Ord`/`TransOrd`, `KeyBytes`, `TrieValue`; **discharged pure model** | One stored-map fold, one encoding/path insertion per stored binding; retain valid stored defaults; do not encode an absent default or filter values | Total model also computes on invalid values; no source-success claim there. Pinned preparation asserts stored None before encode and exact empty encoding next; safety excludes both at the frontend | `prepareTrieModel_eq_reference` equates executable fold with mapped-list `prepareTrieReference`; `keyBytes_path_injective`, `prepareTrieModel_lookup/lookup_some_iff/image_nonempty/size/empty_iff/congr/insert` | `PreparationGuards` complete empty/prefix/zero/noninjective-value/default maps; `PreparationCallerProofs` public-only clients; actual pinned complete-map comparisons |
| `src/ethereum/merkle_patricia_trie.py:451–475` | `prepareTrie {m} [Monad m]` under lawful key order, `secured = false` and `PrepareSafe`; **discharged local seam** | `pure` complete prepared map, zero local query/failure; proof arguments erased; no `NoDefault` premise | No runtime error or handler/O-row added; concrete supported non-None equality/dispatch and host premises remain caller obligations | `prepareTrie_eq/empty/proof_irrel`; State/Except callers need no query instance or `LawfulMonad` | Direct valid stored default executes despite failed `NoDefault`; carried State unchanged and Except succeeds; unsafe None/empty interpretations cannot satisfy safety |

Private Bytes clients import the existing public Commit aggregate without a local
Bytes instance. They specialize exact exported bytes, injectivity, byte-order and
actual-equality implications; full optional prepared lookup/image, cardinality,
empty-map equivalence, insertion/overwrite and the complete pure preparation action
retain caller-supplied `TrieValue V`. Symbolic `Trie Bytes V` root clients retain
`PrepareSafe`, `secured = false`, caller `emptyRoot`, `Monad` and `KeccakQuery`;
only the separate sequential-reference client adds `LawfulMonad`. The adapter
adds no production value instance, equality/order/default provider, coercion,
source alias or runtime traversal API. These functional clients establish no
consumer encoding/source/root bridge, resource/cost or readiness result.

Executable preparation calls the existing map fold and packed splitter directly;
List enumeration occurs only in the legible reference and proofs/observations.
Public image and cardinality laws use lawful key equality plus interpreted-key
injection, without value injection, default-equality or hash premises. Equal raw
stored maps give equal complete preparation irrespective of default/secured fields.
The raw insertion law does not change the default-deleting setter semantics (C11).
The callback contains one encoding application per visited binding; its visit
cardinality is the public map size. This source-structure observation is not a
compiler evaluation-count, allocation, throughput or C1–C4 claim. Interpretation,
encoding and key-prefix costs are unconstrained by the generic classes; there is
no new D18 performance exception.

The authenticated driver invokes genuine pinned `_prepare_trie` with a restored
trace hook and untraced replay. It retains full post-dictionary stored maps and
all complete prepared paths/values, normalized by path for map comparison. No
source dictionary insertion-order or arbitrary heterogeneous Python-equality theorem
is claimed. The trace checks source encoding order/count,
zero unsecured Keccak calls, and failure before encoding None or after encoding
empty bytes, suppressing later bindings. Original source/lock, installed
types 0.4.1/RLP 0.1.6/Crypto, classes and callables are checked before and after;
no source callback, class, encoder, hash or limit is replaced. Generated whole-map
guards elaborate under default limits and warnings fatal. Local fresh O3 runs
compare every complete generated map plus fixed frontend regressions; those
uncommitted artifacts and their provenance are separate from the committed driver.

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/preparation_differential.py \
  --eels EELS --output EXTERNAL.lean
```

Finite sample values include raw identity bytes, Uint zero/nonzero, empty/nested
tuples, typed-like raw envelopes and already-RLP bytes. The synthetic encoded
tuple is not an actual Withdrawal instance. None and empty raw bytes are original
source failures outside `PrepareSafe`. Supplied Git, interpreter/startup, frozen
installation/RECORD and host remain trust inputs. There is no all-input Python
bridge, production consumer instance, secure traversal/collision/source-history,
C8/root, EEST/guest, oracle-coupling or resource result.

### Implemented generic typed-root composition

Q53's safe unsecured `root` is supplied in `STFSpec/Commit/Root.lean` beside C8.
It directly calls `mathRoot emptyRoot (prepareTrieModel t)`, without an executable
preparation bind. The erased premises are `t.secured = false` and `t.PrepareSafe`;
there is no `NoDefault` requirement, default filter, new query, error or root policy.
The generic `KeyBytes`/`TrieValue` interpretation and caller-owned F20 constant are
retained from the existing seams. EthBlock §3 supplies the Q97 withdrawal byte dictionary.
Concrete root consumers remain open.

| Exact pinned EELS source | Lean declaration/public domain | Success/effects | Ordered failures/handler | Ordinary public law | Deterministic/source evidence |
|---|---|---|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:478–504`, preparation `:407–475` | `root : {m} → [Monad m] → [KeccakQuery m] → Hash32 → (t : Trie K V) → t.secured = false → t.PrepareSafe → m Hash32`; generic lawful ordered injective byte keys and total value encoding | Exact complete C8 action on pure complete preparation; empty data returns any supplied constant with zero local queries; nonempty queries retain all original preimages/answers and state | Original C8 descendant/final-query failure, without a new handler or runtime frontend failure | `root_eq_mathRoot`, `root_empty` under `Monad`; `root_eq_reference` identifies separately sequenced preparation only under `LawfulMonad` | Named public-only `TypedRootCallerProofs`; complete `TypedRootGuards`; authenticated genuine typed source driver |

Named clients consume only public preparation/root laws. They verify literal
composition, arbitrary caller empty roots, equal complete storage observations,
state and error forwarding, and the explicit lawful sequential-reference domain.
The deterministic suite observes every full digest, preimage, answer, diagnostic
and state field at seeded counters, including every descendant/top first error.
A directly stored valid default contributes a real query despite failing
`NoDefault`; distinct sample values with equal encodings retain identical root
effects. Empty input bypasses even a failing oracle.

`STFSpec/Conformance/Commit/typed_root_differential.py` runs genuine original
`Trie`, setters, `root`, `_prepare_trie`, `_prepare_data`, encoding, `patricialize`,
RLP and hashing. It authenticates source/lock and installed types/RLP/Crypto RECORD
bytes, class/callable identities and retained input/state before and after calls.
Tracing is restored in `finally`; each full root is also run without tracing.
Generated Lean fixtures start from original raw-byte/integer writes and defaults,
use actual `trieSet`, pure preparation and typed `root`, compare complete prepared
maps and concrete roots/query streams, and replay all source answer bytes.
Those local value/key instances are finite instrumentation, not production adapters.
Source preparation failures and secure fixtures stay source-only observations:
no runtime error or secure composition is invented for the safe frontend.
Python empty-root acquisition on `80` is recorded separately from the zero-query
local call using the coherent caller constant.

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/typed_root_differential.py \
  --eels EELS --output EXTERNAL.lean
```

Generic source correspondence remains conditional on exact concrete supported-value
encoding/equality, lawful byte keys, schema and complete assembled `Encodable`,
coherent F20 constants and pinned host compatibility (§7.0.3). Finite source/native
observations supply no unconditional Python theorem, concrete production adapter,
secure traversal/collision/history policy, D5 coupling, canonicality, W1/S2,
C1–C4, fuel or guest/security readiness result.

### Implemented pure bare lookup

`STFSpec/Commit/Lookup.lean` supplies total pure `lookup` and exactly the seven constructor
equations in §7.0.5. All scanner, copying reference, offset traversal, proper-child decreases and
refinement theorems stay private. The ordinary private all-bare-input equality relates the offset
worker at every natural offset to the copying reference on the clipped suffix; no Node.WF, cache
or arity premise is used. Structural Node/Option/Array descent permits empty extensions. Execution
retains the original key, compares bounded digits and accesses only the selected child; it copies
no whole remaining suffix at a branch and never scans off-path children.

| Pinned source | Lean declaration/type and domain | Complete value/effects | Ordered failures and consumer boundary | Laws and controls |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:371–402` at `59c1473d`; classes at `:53–103` and recorder at `:243–257` | `lookup : Ref → Nibbles → Except TrieError (Option ByteArray)` on every finite bare tree/key with arbitrary Enc/arity | Pure; exact complete optional bytes, including present empty leaf values; no query, codec, DB/default or mutation | Reached stub before exhaustion; mismatched extension stops before child; terminal branch value before bounds; only a reached out-of-range selected slot gives exact Q59 `(index, actual arity)`. Guest reachability/adapters remain open under CONTRACT O4/O13 | **Discharged local constructor equations:** `lookup_none`, `lookup_hashed`, `lookup_leaf`, `lookup_ext`, `lookup_branch_emptyKey`, `lookup_branch_index`, `lookup_branch_oob`; private public-import `LookupCallerProofs.lean`, complete-result `LookupGuards.lean`, pinned `lookup_differential.py` |

The source driver authenticates the pinned source and original types and RLP wheels
and checks the installed source before and after execution. Interpreter, startup,
frozen installation and host remain trusted inputs. The driver retains the original
function identities, complete tree and cache fields, actual Hash32 keys and full
optional values. It records calls to the witness recorder on dirty nodes. It
checks that the bare walk leaves the fields and empty witness intact and makes
no cache computation or hash/codec/state calls.

The driver checks the reached-stub assertion at `inc:375` and extracts the selected
index and actual arity from the Python frame at `inc:399`. It retains each
exception's class, message, arguments and throw site. Values and stubs are compared
under C20's premises. The missing-slot case tests the Q59 typed adaptation.
Separate source controls check one clean cached witness insertion and one secured
key query. Whole-source and guest agreement, including witness and cache effects,
remain open.

Use an existing output directory outside both repositories. Run the source driver
with assertions enabled. The parser tests also run with `-O`.

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/lookup_differential.py \
  --eels EELS --output EXTERNAL_DIR/Lookup.lean --rlp-wheel RLP_WHEEL --types-wheel TYPES_WHEEL
uv run --no-project --python 3.12 python -B STFSpec/Conformance/Commit/lookup_differential.py --self-test
uv run --no-project --python 3.12 python -B -O STFSpec/Conformance/Commit/lookup_differential.py --self-test
```

The exhaustive decoder diagnostic encoder preserves tags 0–11, including both unrestricted Nat
fields of tag 11, and appends Q60 tag 12 with one unrestricted Nat. `DecoderDiagnosticGuards.lean`
varies both fields independently and preserves wrappers/old distinctness; the complete decoder
parser accepts nominal large fields and rejects invalid/truncated/extra records in ordinary and
optimized Python. Its decoder-output sixteen-child grammar is retained; the separate bare lookup
input grammar permits every finite arity. Decoding itself never manufactures `branchIndex` or
`collapseIndex`.

### Implemented Q60 collapse diagnostic declaration support

`STFSpec/Commit/TrieError.lean` supplies only `Malformed.collapseIndex (index : Nat)`, naming the
C25 failure after applicable witnessing. Local reached mkBranch emission is supplied separately
above; this declaration support adds no frontend mutation operation.
`DecoderDiagnosticCallerProofs.lean` adds private ordinary full-Nat/wrapper injection and
branchIndex/occupancy disjointness clients; no public law/helper is added.
`DecoderDiagnosticGuards.lean` preserves every old diagnostic and wrapper and adds indices
0/1/15/16/255/256 and a large Nat. The exhaustive private `malformedWire` appends tag 12 with
exactly one Nat, retaining all old tags/payloads. The strict decoder output parser accepts that
nominal representation and rejects malformed/truncated/extra/unknown/nonfinite/Bool/float/negative
frames normally and under `-O`. The imported lookup Reader/parser is exercised unchanged;
decoder/lookup behavior and first-error order stay separate from local collapse and future
frontend semantics.

| Source branch / contract | Supplied support | Ordinary complete controls |
|---|---|---|
| Q60/C25 actual sole survivor index after applicable witnessing (`inc:790–791`); local mkBranch emission supplied separately above | `Malformed.collapseIndex (index : Nat)` declaration support; no frontend operation | Private full-Nat/wrapper/disjointness clients; all old/new reason 12 wire fields; strict decoder/imported lookup parser normal/-O; unchanged actual decoder comparison |

### Implemented completed fresh-leaf construction

`STFSpec/Commit/Leaf.lean` supplies strict mkLeaf and exactly two ordinary public
constructor/cache equations, mkLeaf_inline and mkLeaf_hash (§7.0.6). All support, including the
legible List reference and all-input equality, remains private. The operation assembles through
the public InternalNode provider and encodes once; short raw retains no hash, while long raw
retains its actual complete query answer. Paths and values may be empty. This selects no
update/mptSet/default dispatch, recursive realization, new Enc/WF API or whole mutation/cache
strategy.

| Pinned source | Lean declaration/type and domain | Complete value/effects | Ordered failures and source boundary | Laws and controls |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/incremental_mpt.py:53–62,270–274,319–349,479–481`; HP `src/ethereum/merkle_patricia_trie.py:360–392`; locked `ethereum_rlp/rlp.py:66–135` (0.1.6) | `mkLeaf : Nibbles → ByteArray → m Node`, with Monad/KeccakQuery; every finite bounded-digit path and byte value | Retain path/value and complete encoded two-field leaf; raw size<32 returns pure with hash None; otherwise one local query on full raw and its actual answer cached verbatim | No typed error or handler; underlying long-query failure follows its monad. Source comparison starts from an original fresh leaf with both caches None followed by `_compute_node_hash_and_rlp`, with either dirty flag. Python assigns `_rlp` before hashing, so partial failure object state is outside completed-result correspondence | **Discharged local equations:** mkLeaf_inline, mkLeaf_hash, both plain Monad; private ordinary total packed/List equality; private public-import LeafCallerProofs, complete-field seeded-state/both-transformer failure LeafGuards, fresh original leaf_differential.py and strict ordinary/optimized parser controls |

Concrete source success uses Id, actual MutableLeafNode/Bytes/Hash32 classes, bounded digits,
identical bytes and complete assembled Encodable/finite-host/crypto premises. Encodable includes
HP width `path.size/2+1<2^64`, value width `<2^64`, **and** joined encoded payload width `<2^64`,
not merely field bounds or a whole-wire cap. Q47 total model equality outside that domain supplies
no standard/source/host equivalence or Python 2^64 rejection. No F20, DB/authenticity or collision
premise is needed here. Generic answers remain verbatim and need not be concrete digests.

The source driver freshly authenticates original pin/wheels/imported bytes and callable/class
identities before/after, retaining complete before/after fields, raw/hash results and observed
original full preimages/answers; it never replaces reference helpers or injects source failures.
Arbitrary stale caches, aliases/repeated schedules and partial host failures are excluded.
Interpreter/startup/frozen installation and host remain trust inputs. Whole mutable-cache/WF/canonicality/map/root/security/witness agreement, generic
coupling/lifetime, mutation, resource and readiness obligations remain open.

```sh
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/leaf_differential.py \
  --eels EELS --output EXTERNAL.lean --rlp-wheel RLP_WHEEL --types-wheel TYPES_WHEEL
# Separate additional HP-field and joined-payload boundaries:
EELS/.venv/bin/python -I -B STFSpec/Conformance/Commit/leaf_differential.py \
  --eels EELS --output EXTRA.lean --rlp-wheel RLP_WHEEL --types-wheel TYPES_WHEEL --extra-boundaries
uv run --no-project --python 3.12 python -B STFSpec/Conformance/Commit/leaf_differential.py --self-test
uv run --no-project --python 3.12 python -B -O STFSpec/Conformance/Commit/leaf_differential.py --self-test
```

## 4. Tests

**Retained database rows (C12).** An out-of-tree control builds the actual
database with a fixed synthetic query. It checks full-byte retention of
the last matching row across repeated inputs and a later row under a
different key. Reordering the inputs changes which of the matching rows
is retained, in keeping with the ordered insertion at pinned EELS
`src/ethereum/forks/amsterdam/witness_state.py:28–30`.

**Generated canonical child references (C6–C7, C13–C14, C18).** `DecoderGuards`
constructs a branch and its children from finite nibble maps with `patricialize`.
It checks the complete parent encoding, inline child reference, long child preimage
and hash reference against pinned EELS. The genuine branch at slot 3 resolves inline.
The leaf at slot 11 resolves to a stub when its preimage is absent and to the leaf
when an authenticated database supplies the preimage. `childRef` returns the complete
mathematical reference bytes for each reached child in both cases. EELS
`src/ethereum/merkle_patricia_trie.py:213–249,507–581` and
`src/ethereum/forks/amsterdam/incremental_mpt.py:260–316,885–984,1046–1054` at `59c1473d`.

**Secured extension references (C14–C18, Q55, Q90).** An out-of-tree comparison
with pinned EELS covers an extension whose child reference names a branch, first
with that branch's preimage absent and then with it supplied. It also covers
another absent digest. Lean and EELS agree on the complete parent encoding and
cache, the supplied branch's complete wire and sixteen slots, and every retained
stub digest. The repository does not commit this comparison.
`STFSpec/Conformance/Commit/DecoderGuards.lean` checks an extension with an
absent hashed child and an extension with an inline branch child that holds two
stubs. Its secured guards check extensions above stubs under the Q90 path check.

**Branches with unavailable children (C14–C18, Q55).** Out-of-tree comparisons
in both pinned EELS Python modes cover a branch with two distinct stubs, an
unsecured branch with a nonempty terminal and one stub, and a branch with the
same stub in two slots. Lean and EELS agree on all sixteen slots of each branch,
the complete terminal bytes, the parent wire and cached digest, and the sole
hash query on each complete parent wire. The repository does not commit these
comparisons. `STFSpec/Conformance/Commit/DecoderGuards.lean` checks branches
whose absent references remain stubs, with and without a terminal.

**Reached extension children (C14–C15, Q55).** Out-of-tree controls compare
complete decoder results and hash traces with pinned EELS for short and long
branch children and descendant arity errors. Each child is reached once by a
present digest and once as an inline list. The existing decoder guards cover
earlier compact-path and later child-kind checks (§7.6).

**Mixed resolved branch slots (C14–C15, Q55).** Out-of-tree comparisons
exercise the actual decoder with inline leaves, present digest entries,
unresolved stubs and empty slots in one branch. They compare complete child
and terminal fields, raw and cached encodings and the ordered hash trace with
pinned EELS. The private branch law uses the actual per-slot pure results (§3).

**Nonempty decoded extension paths (C14–C15).** Out-of-tree controls
compare complete concrete `Id` decoder results with pinned EELS under
assertions. They cover an inline extension child, an extension reached under
a branch, nested extensions through present digest entries, an unresolved
stub and empty-root success. The existing `DecoderGuards` check that the
empty-path failure precedes child resolution.

**Decoder action transport (Q55).** The private laws in §3 cover both
entry points for arbitrary inputs under the supplied map laws. Kernel replay
checks both proofs. Existing `DecoderGuards` exercise the decoder’s ordered
queries, underlying failures and typed errors.

**Materialized root cache (Q55).** Out-of-tree controls use a fixed
`Id` query to check the complete decoded leaf at stored widths 31, 32
and 33, both under a key equal to the query answer and under an alias.
They also cover the supplied empty-root bypass and a stored empty node.

**Witness root cache and secured depth (Q55, Q90).** Out-of-tree controls
compare the complete witness result with pinned EELS under assertions. They cover
a 64-nibble leaf under either flag, 31-, 32- and 33-byte unsecured root wires,
valid extension and branch cases, an unresolved stub and an empty trie. A fixed
synthetic Lean query checks the cached answer at an alias key. The existing
secured guards cover the path-check boundaries. Kernel replay checks the depth
certificate for every successful secured `Id` result.

**Present-key overwrite (C23/Q60).** An out-of-tree comparison starts from the
admitted account witness of the positive Amsterdam `test_sstore_zero_to_nonzero`
fixture. It applies each of the seven reached account rewrites independently to
the original tree. Lean and both pinned EELS Python modes agree on the complete
old and replacement wires and on the six other account lookups per rewrite. The
repository does not commit this comparison.

**Retaining a distinct present key (C23/Q60).** Nine out-of-tree comparisons of
insertions check the complete bytes of the old, retained and new values and the
complete trie roots before and after each write. Lean and both pinned EELS
Python modes agree. The cases cover leaf and extension splits, vacant branch
slots, and common paths through an extension or a branch. The repository does
not commit these comparisons.

**Rebuilt old leaf after a split (C23/Q60).** A secured account write from the
authenticated Amsterdam fixtures reaches a leaf with a different first local
nibble. An out-of-tree Lean control rebuilds that local case and agrees with
both pinned EELS modes on the old slot, complete secured key and value, and the
rebuilt leaf's complete wire and digest. Lean completes the leaf during
insertion. EELS hashes the rebuilt leaf during finalization.

**Rebuilt old extension after a split (C23/Q60).** A secured account
insertion under prefix `19` splits an extension with path `123`. An
out-of-tree comparison checks the new wrapper at `12`, its suffix `3`,
the retained branch at `123` and the complete 35-byte wrapper encoding.
Lean completes the wrapper during mutation. Pinned EELS hashes it during
finalization.

**Local reached-branch controls (Q60; supplied).** BranchCallerProofs/BranchGuards
and branch_differential.py cover actual census/terminal dispatch, complete every-slot
wire construction, witness raw/hash/cache gates, updated survivor top Enc, immediate
splice and retained descendants. Seeded arbitrary/repeated answers and both
transformer failure orders retain full preimages/results/state; a nonlawful Monad
control distinguishes literal bind shape. The strict frame parser is exercised
normally and under `-O`. Concrete source images retain original immediate/strict-
completion/error stages, source-only first-entry witness contents and dirty/cache boundaries.
The Lean operation supplies no witness map/ledger contract.
Original `_compute` can bypass a completed cached pair even when dirty remains true;
this local observation supplies no public history or dirty-reentry action law.

**Selected Branch lookup (Q140; supplied).** BranchCallerProofs invokes the
public theorem through the Commit facade for arbitrary slots, terminal and
bytes under the exact successful concrete lookup and construction premises in
§7.0.11. The owner-local Delete proof uses this law at the reached collapse
site. Its complete-deletion statement preserves the exact successful present
lookup at a distinct equal-width key.

**Deletion/frontend control contract (Q60).** The deletion-family 01–32 map, independent
literal collapse case, copied-reference regression checks and separate completed
finite original comparisons are supplied in §3. The frontend controls remain
UNSUPPLIED. Preserve every old diagnostic
and full recursive path/value/raw/hash field. Cover terminal-before-bounds;
missing and valid short/oversized selected accesses; skipped already-empty/no-change
zero occupancy versus changed zero collapse; actual survivor 15/16/255/256;
stub and query failure before survivor index; compatible clean/dirty witnessing and
literal identity-and-not-dirty bypass; direct empty insertion versus frontend deletion;
matched insertion/split extension retention; secure key acquisition before empty
frontend dispatch; actual arbitrary/stateful/failing query prefixes under the chosen
private generic reference. Observer controls retain unrestricted nominal Nat fields
and full framing: reject bool/float/negative/wrong arity/unknown/truncated/extra records,
accept large fields, and run normal/-O. Remaining frontend obligations are not tests
added by the guidance. Constructor-only diagnostic controls are supplied separately in §3.

Completed-leaf controls observe every path/value/raw/hash-presence field and all
32 answer bytes:
empty/odd/even paths, significant zeros/all 16 digits, lengths 1/2/63/64/65, HP and
value/joined payload prefix boundaries 55/56 and 255/256, empty/low/high/full values,
and actual complete raw widths 31/32/33. Seeded nonempty traces retain zero short
or one whole-preimage long query, distinct arbitrary answers and independent calls.
ExceptT-over-State retains effects before failure; StateT-over-Except returns the
original failure without final state; short leaves bypass a failing oracle. A
sequential first-failure control excludes later queries. These do not claim Python
intermediate mutable-state or whole update timing equivalence. Full reply parser
controls reject truncated/invalid/trailing and reordered records under ordinary/-O.

**Pure lookup cases (Q59; supplied locally).** `LookupCallerProofs.lean` consumes
the seven equations in §7 through ordinary public imports; `LookupGuards.lean` and
`lookup_differential.py` compare complete optional bytes/diagnostics.
Cover none/stub with empty and nonempty keys; present empty leaf versus terminal empty
branch; full suffix equality/mismatch; clipped/overlong/mismatched extensions stopping
before a stub; matched empty-extension chains and ext-to-ext/leaf; every nibble index;
arities 0/1/15/16/17 with valid selected slots and extra ignored children; terminal short
branches before bounds; exact index/actual-arity fields only for out-of-range selected slots;
selected versus off-path stubs and arbitrary complete Enc/cache fields. The source
comparison uses the actual Hash32 key and the premises in C20. It compares the
typed bounds diagnostic separately. Generalized empty and odd Nibbles keys are Lean
law cases. See §3 for the source commands and the two wrapper controls.

C11 storage/safety and generic unsecured preparation validation are supplied in §3.
Concrete consumer/root seams still require cases distinguishing
default `none` from stored `some empty`, default nonempty bytes from invalid stored empty
bytes, and a valid value directly injected even when equal to the default. RLP `Uint(0)`
encodes as `80` and an empty tuple as `c0`; neither is an empty encoding. Cover arbitrary
defaults, field/get/copy laws, both sides of the setter safety iff, injective byte-key
interpretation and rejection of a tagged-key alias contract, whole prepared maps and
exactly-once encoding. Preparation has zero queries. Root tests must pass a nonliteral
empty root, retain whole C8 queries/answers, original failures and prior state, and use
only public contracts in proof clients. Authenticated pinned comparisons must cover
the concrete supported/schema/assembled-node `Encodable`, equality, F20 and host premises;
the generic preparation cases are supplied in §3, while concrete consumer validation remains open; generic typed-root validation is supplied below.

`InternalNodeGuards.lean` checks absent, leaf and extension structures, nested
fields, and complete encodings at the 31/32/33-byte threshold under arbitrary and
failing oracles. Its concrete `Id` guard checks a branch of sixteen distinct
32-byte child references against the full digest obtained from the authenticated
pinned C6 operation. The driver in §3 additionally compares full ordered branches,
HP parities, nested values and long structures with pinned EELS. Symbolic clients
in `InternalNodeCallerProofs.lean` compose domain, model, ordering and lift laws.
These node tests cover C6; recursive C7 construction is supplied in §3. C8/root tests are described below;
witness operations remain open.

The implemented pure operations evaluate all byte splits, all ordered nibble pairs under both
leaf flags, all singleton flags, empty/odd/even encodings, zero/15 extremes and long paths.
Prefix guards cover asymmetric proper prefixes and first/end mismatches.
`NibblesGuards.longChecks` compares whole outputs, and the differential driver emits
full actual-source observations. The compact decoder guards in §3 additionally
cover exact raw-empty failure, every leading byte, ordered suffix digits, canonical
inverses and accepted-wire normalization.
Q52 seam guards cover exact wires `c2c0c0`, `c220c0`, `c4c0810180`,
`c220c080`, `c280c0`, `c2c078`, `c22080`, `c22078`, `c200c0`, `c20078`,
`c210c0`, `c410c2c0c0`, `c410c220c0`. Source observations additionally record
all sixteen flags with byte/list second fields, accepted noncanonical padding/high
bits and a branch-list ending with two occupied hashed children, with aggregate
counts and allowed exception classes checked as described in §3. The latter is a
source acceptance control, not a branch decoder. Remaining dispatcher regressions
must assign Q52 in C14 order, distinguish compactEmpty/pathEmpty, preserve original
descendant errors and accept branch-list endings. Witness decoding and trie cases
below remain open; resource gates are owned by REVIEW §7.

`NibblesOperationsGuards.lean` checks bounded generators, clipped windows,
huge offsets, significant zeros and lawful map keys through complete outputs.
Public caller proofs cover symbolic copies, map lookup and conditional measures.
Uncommitted local finite native checks provide complete-value and persistence evidence.
They do not demonstrate physical release or reclamation of sibling allocations,
dynamic allocation, lifetime costs, throughput or completed C1–C4 gates. To
reproduce the committed deterministic cases natively, compile a temporary Lean
executable importing `STFSpec.Conformance.Commit.NibblesOperationsGuards` and
check its `allDigitPairs`, `allWindows`, `allGenerators`, `longChecks` and
`mapChecks`; retain parent and sibling values and compare their full public
observations before and after map updates. The committed Python driver evaluates
generated `#guard`s. Witness-node and trie cases remain open.


- **EEST fixture areas:** every `blockchain_tests`/`blockchain_tests_engine` area checks the state, transaction, receipt and withdrawal roots, so the mathematical root is exercised by the whole corpus (corpus pin: `reference.toml`). Witness decoding and the partial trie specifically: `amsterdam/eip8025_optional_proofs`, especially `test_witness_state_deletes.py` (collapse adds an auxiliary sibling node), `test_witness_state_replay_order.py` (insert-before-delete), `test_witness_validation_state.py` (missing storage proof node, missing absent-slot proof leaf, missing delete auxiliary node, missing sender/absent/failed-call-target account nodes, extra unused node, unsorted but complete). At `tests-zkevm@v21.0.6`, `eip8025_optional_proofs/test_witness_state_overlength.py` exercises the secured path-length check (Q90).
- **EELS unit tests** (`tests/json_loader/test_incremental_mpt.py` at e1a316a0): `TestCompactToNibbles` (even/odd leaf/extension, empty even leaf, round trip), `TestHashedNode` (stub in root computation; insert/delete/traverse into a stub raise), `TestDecodeWitnessToMpt(More)`, `TestMalformedWitnessNodes` (malformed RLP, non-empty string node, list length 3, extension with empty child ref, extension to leaf, extension to extension, non-hash child bytes, branch with 0 and 1 occupied entries, extension with empty path), `TestPartialWitness` (root preserved; modify known path; insert into stub fails; delete collapsing onto a stub fails), `TestBuildVsDecode` (roots match after mutation), `TestDecodeEdgeCases`. From `test_witness_state.py`: `TestCanonicalSecureTrieValidation` (zero-length extension paths and unresolved stubs in account and storage tries). Port each as a `#guard`.
- **`core` `#guard` cases** (all dependencies must be implemented before evaluation, F16; core proof holes are banned): `mathRoot` of the empty map equals `HashConsts.literals.emptyTrieRoot`; hex-prefix vectors for all four flag combinations and the empty path; `compactToNibbles` on `0xf1 0x23`, `0x0f`, `0x2f` and empty input (C3); `patricialize` on 0, 1, 2 keys, keys sharing a prefix, a 64-nibble pair differing only in the last nibble (empty-path leaves), and a key ending at a branch (unsecured); transaction-trie roots of small blocks from fixtures.
- **Adversarial witnesses** (hand-built DBs; cycles only through the internal `decodeRoot` API with a DB that is not keccak-keyed): missing root (O4(a)); missing child never accessed (accepted); malformed node off every accessed path (rejected, eager); on-path cycle of length 1 and 3 (malformed); diamond sharing (accepted; baseline repeats occurrence queries, future memo refinement conditional); a DAG of depth 8 with 16 identical children (cost test); empty-path leaf below a depth-63 branch (accepted); branch collapse whose sole sibling is a stub (rejected) and the same after an insertion (accepted, C26); each non-canonical case of C16 including the `0x80` entry flip; no-op delete through a non-canonical node changing the root (C19). Secured path lengths (Q90): an exact 64-nibble root leaf (accepted); shorter and longer leaves; an extension using every remaining nibble, above a stub and below a branch; a branch with no nibble left, even above stubs; stubs at remaining 0 (accepted); a decode error preceding a path failure.
- **Property tests:** `rootHash (buildMpt m) = mathRoot m`; random update/delete sequences on fully resolved tries against `mathRoot` of the updated map; random pruning of a canonical trie to a witness, then sequences whose success matches the data-availability characterisation (§7.5); differential checks against EELS through a Python harness (bug-finding only).

`RootDomainGuards` additionally compares empty/singleton/multikey
maps, empty and prefix-related full keys/values, all sixteen numeric children,
ending exclusion, representative branch lookups, reversed insertion and odd/long
paths. It checks actual complete key/value lists, remaining-length sums and the
finite domain predicate (proved equivalent by `domainCheck_iff`), including short
keys/inconsistent consumed prefixes and missing positive-extension/multikey
premises. `RootDomainCallerProofs` supplies universal domain, lookup and distinct
insert-permutation clients through public contracts. Root owns private strict-descent
proofs and scanner law clients; conformance guards test the public domain/filter
contracts and the stated reference expressions. Uncommitted local finite native
checks remain separate evidence. No constructor differential or root correspondence
is claimed by these support tests.

`RootBranchGuards` compares complete values, including every numeric
constructor and queried encoding failure position. `printComplete` retains full
wire bytes, full-key/value groups, preimages, answers, original errors and states.
Root holds private universal branch law clients; `RootBranchCallerProofs` consumes
public provider contracts. To reproduce separate uncommitted native support cases,
compile a temporary executable
importing those modules and invoke `RootBranchGuards.printComplete`; additionally
compare every complete generated `sourceBranches` row from the driver above.
Retain default limits, warnings as errors, fresh current-module imports and sidecar
identities. These are bounded branch-support tests, not completed C7/C8 or EEST
root tests. No checksum or sampled field substitutes for complete values.

## 5. Interface

```lean
-- public: nibbles and hex-prefix
structure Nibbles                              -- constructor and packed storage private
-- invariant: every stored byte < 16; range evidence is internal (F19)
def Nibbles.size : Nibbles → Nat
def Nibbles.get (x : Nibbles) : Fin x.size → Fin 16
def Nibbles.toList : Nibbles → List (Fin 16)
def Nibbles.ofList : List (Fin 16) → Nibbles
def Nibbles.generate (n : Nat) (f : Nat → Fin 16) : Nibbles  -- Q49
def Nibbles.extract (x : Nibbles) (start stop : Nat) : Nibbles
def Nibbles.take (x : Nibbles) (n : Nat) : Nibbles
def Nibbles.drop (x : Nibbles) (n : Nat) : Nibbles
instance : Ord Nibbles
instance : Std.TransOrd Nibbles
instance : Std.LawfulEqOrd Nibbles
instance : DecidableEq Nibbles
def bytesToNibbleList : ByteArray → Nibbles
def nibbleListToCompact : Nibbles → (isLeaf : Bool) → ByteArray
def compactToNibbles : ByteArray → Except TrieError (Nibbles × Bool)     -- lenient, C3
def commonPrefixLength : Nibbles → Nibbles → Nat

-- D5: hashing kernels retain generic m; executable entry points specialise to Id.
-- The empty-trie root is HashConsts.emptyTrieRoot (EthBase), projected by callers
-- from their existing constants context and passed in where needed (C5, F20).
variable {m : Type → Type} [Monad m] [KeccakQuery m]

-- public: mathematical root
inductive InternalNode
  | leaf (restOfKey : Nibbles) (value : RlpItem)
  | extension (keySegment : Nibbles) (subnode : RlpItem)
  | branch (subnodes : Vector RlpItem 16) (value : RlpItem)   -- no nested occurrence, so Vector is accepted (contrast F5)
def assembleInternalNode : Option InternalNode → RlpItem
def assembleInternalNodeModel : Option InternalNode → RlpItem   -- public byte-list HP model
def internalNodeWireModel : Option InternalNode → List UInt8   -- full total RLP model
def encodeInternalNode : Option InternalNode → m RlpItem        -- C6, full width ≥ 32 hashes
def encodeInternalNodeModel : Option InternalNode → m RlpItem   -- same effects, model bytes
structure PatricializeDomain (obj : Std.ExtTreeMap Nibbles ByteArray) (level : Nat) : Prop where
  depth : ∀ k, k ∈ obj → level ≤ k.size
  consumedPrefix : ∀ k, k ∈ obj → ∀ j, j ∈ obj → k.take level = j.take level
def patricialize (obj : Std.ExtTreeMap Nibbles ByteArray) (level : Nat)
    (domain : PatricializeDomain obj level) : m (Option InternalNode)
def mathRoot (emptyRoot : Hash32) (t : Std.ExtTreeMap Nibbles ByteArray) : m Hash32
def secureKeys (secured : Bool) (t : Std.ExtTreeMap ByteArray ByteArray) : m (Std.ExtTreeMap Nibbles ByteArray)

-- public: typed trie with default (EthBlock's tries)
-- Q53: generic storage/safety/key interpretation/preparation/root implemented; concrete consumers open.
variable [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
class TrieValue (V : Type) where
  encode : V → ByteArray
  Valid : V → Prop
  encode_ne_empty : ∀ v, Valid v → encode v ≠ ByteArray.empty
class KeyBytes (K : Type) [Ord K] where
  toBytes : K → ByteArray
  toBytes_injective : Function.Injective toBytes
  compare_toBytes : ∀ a b,
    compare a b = compare (toBytes a).toList (toBytes b).toList
-- Implemented conditional existing-Bytes adapter; exact export/inverse/order fields (§3).
instance instKeyBytesBytes : KeyBytes STFSpec.Base.Bytes
theorem toBytes_bytes (k : STFSpec.Base.Bytes) : KeyBytes.toBytes k = k.toByteArray
structure Trie (K V : Type) [Ord K] where
  secured : Bool
  default : V
  data : Std.ExtTreeMap K V                 -- predicates are separate proof obligations
def Trie.NoDefault (t : Trie K V) : Prop :=
  ∀ k v, t.data[k]? = some v → v ≠ t.default
def Trie.PrepareSafe [TrieValue V] (t : Trie K V) : Prop :=
  ∀ k v, t.data[k]? = some v → TrieValue.Valid v
def trieSet [BEq V] [LawfulBEq V] (t : Trie K V) (k : K) (v : V) : Trie K V
-- v == t.default: erase; otherwise insert, with no preparation obligation.
def trieGet (t : Trie K V) (k : K) : V
def copyTrie (t : Trie K V) : Trie K V := t
-- Pure model; encode once per stored value, injective unsecured byte-key interpretation.
def prepareTrieModel [TrieValue V] [KeyBytes K] (t : Trie K V) :
    Std.ExtTreeMap Nibbles ByteArray :=
  t.data.foldl (fun out k v ↦
    out.insert (bytesToNibbleList (KeyBytes.toBytes k)) (TrieValue.encode v)) ∅
def prepareTrie [TrieValue V] [KeyBytes K] (t : Trie K V)
    (unsecured : t.secured = false) (safe : t.PrepareSafe) :
    m (Std.ExtTreeMap Nibbles ByteArray) := pure (prepareTrieModel t)
def root [TrieValue V] [KeyBytes K] (emptyRoot : Hash32) (t : Trie K V)
    (unsecured : t.secured = false) (safe : t.PrepareSafe) : m Hash32 :=
  mathRoot emptyRoot (prepareTrieModel t)

-- public: node DB and partial trie
structure NodeDB where
  map : Std.HashMap Hash32 ByteArray        -- read-only after build
def NodeDB.Authentic (H : ByteArray → Hash32) (db : NodeDB) : Prop :=   -- F4: a predicate, not a field
  ∀ h b, db.map[h]? = some b → H b = h
def NodeDB.build (entries : Array ByteArray) : m NodeDB       -- keys through the oracle; Authentic keccak256 at Id

-- Supplied bare Enc/Node/Ref carriers; the admission/cache obligations below remain future.
structure Enc where                         -- completed raw/cached values; C18 coherence separate
  rlp : ByteArray
  hash? : Option Hash32                     -- some iff rlp.size ≥ 32 is a future admission law
inductive Node where
  | leaf (path : Nibbles) (value : ByteArray) (enc : Enc)
  | ext (path : Nibbles) (child : Node) (enc : Enc)
  | branch (children : Array (Option Node)) (value : ByteArray) (enc : Enc)   -- size 16, stated separately (F5)
  | hashed (h : Hash32)                     -- unresolved stub (EELS HashedNode)
abbrev Ref := Option Node                   -- none = empty; inline vs hashed is a property of Enc (B3; provenance, DISC-003)
def Node.WF : Node → Prop                   -- every branch has 16 children, plus §6 invariants
                                          -- unimplemented; exact cache/provenance interpretation open (Q55)
def childRef : Ref → RlpItem                -- C18: "" · stub hash · cached hash · inline RLP item
inductive Malformed | rlp | nonEmptyString | compactPathList | compactEmpty | leafValueList
  | pathEmpty | badListLength (n : Nat) | refLength (n : Nat)
  | extChild | occupancy (n : Nat) | cycle
  | branchIndex (index : Nat) (arity : Nat)    -- Q59 lookup/Q60 update/delete supplied
  | collapseIndex (index : Nat)                -- Q60 local mkBranch emission (§3)
  | securedPathLength                          -- Q90 secured decode emission (§3)
inductive TrieError | missingRoot (h : Hash32) | malformed (why : Malformed) | unresolved (h : Hash32)

-- mkLeaf/mkExt have public laws; mkBranch has its private all-input reference (§3).
-- Private mutation workers retain source-case shapes.
-- In particular C23 matched/split extensions do not normalize through mkExt.
-- They compute Enc, which may hash, so they are monadic (F4).
def mkLeaf (path : Nibbles) (value : ByteArray) : m Node  -- supplied strict fresh completion (§3/§7.0.6)
def mkExt (path : Nibbles) (child : Node) : m Node          -- supplied immediate splice (§3/§7.0.8)
-- Supplied C25 reached collapse; bare arity unrestricted (§3)
def mkBranch (children : Array (Option Node)) (value : ByteArray) :
    m (Except TrieError Ref)

-- Q55: complete generic decoders are supplied in §3; pure lookup is supplied separately in §3.
def decodeRoot (emptyRoot : Hash32) (db : NodeDB) (r : Hash32) :
    m (Except TrieError Ref)   -- eager, C13–C17; pre-RLP query on each eligible raw occurrence
def lookup (t : Ref) (key : Nibbles) : Except TrieError (Option ByteArray)             -- C20/Q59, supplied
-- C23/Q60, every finite value including empty; supplied
def update (t : Ref) (key : Nibbles) (value : ByteArray) : m (Except TrieError Ref)
-- C24–C25/Q60, every finite bare input; supplied
def delete (t : Ref) (key : Nibbles) : m (Except TrieError Ref)
def rootHash (emptyRoot : Hash32) (root : Ref) : m Hash32  -- supplied (§3/§7.0.9), C27

structure IncrementalMPT where secured : Bool; root : Ref  -- supplied nominal carrier only
def decodeWitnessToMpt (emptyRoot : Hash32) (db : NodeDB)
    (r : Hash32) (secured : Bool) : m (Except TrieError IncrementalMPT)
-- Q90: secured decodes reject a complete root failing the path check; supplied (§3)
def securedTrieKeyNibbles : Nat                       -- 64
def securedPathsOk (root : Ref) (remaining : Nat) : Bool  -- pure
-- Q60: secure key query first; none/some empty delete; supplied (§3)
def mptSet (t : IncrementalMPT) (key : ByteArray) (encoded : Option ByteArray) :
    m (Except TrieError IncrementalMPT)
def mptRoot (emptyRoot : Hash32) (trie : IncrementalMPT) : m Hash32  -- supplied (§3/§7.0.9)

-- Proposed host-side helpers (C28)
def buildMpt (t : Std.ExtTreeMap Nibbles ByteArray) : m Ref
structure Witness where accessedNodes : Std.HashMap Hash32 ByteArray
def mptGetRecording (t : Ref) (key : Nibbles) (w : Witness) : Except TrieError Witness

-- proof-level (public definitions, may be unfolded); stated at m := Id, concrete keccak256
def Canonical : Ref → Prop
def canonTrie (m : Std.ExtTreeMap Nibbles ByteArray) : Ref       -- patricialize as Nodes
def represents (t : Ref) (m : Std.ExtTreeMap Nibbles ByteArray) : Prop   -- t is a pruning of canonTrie m
def collisionWitness (db : NodeDB) (m) : Option (ByteArray × ByteArray)  -- computable
```

Mapping of `incremental_mpt.py` items:
`MutableLeafNode`/`MutableExtensionNode`/`MutableBranchNode`/`HashedNode`/`MutableNode` →
`Node`/`Ref`; `IncrementalMPT` → `IncrementalMPT` (guest projection omits caller
`default` under C22 (`inc:425–433` at `59c1473d`) and recorded `witness` under C21/C28/C25).
Collapse stub failure at `inc:790/:248` remains a guest obligation. `_encode_mutable_node`,
`_encode_mutable_node_to_extended`, `_compute_node_hash_and_rlp`, `_invalidate_hash` → `Enc`
construction and `childRef`; `mpt_set`, `_mpt_insert_node`, `_insert_into_leaf`,
`_create_branch_from_two_leaves`, `_insert_into_extension`, `_split_extension`,
`_insert_into_branch` → `update`/`mptSet`; `_mpt_delete_node`, `_delete_from_extension`,
`_delete_from_branch`, `_collapse_branch` → `delete`/`mkBranch`/`mkExt`; `mpt_root` → `mptRoot`;
`compact_to_nibbles` → `compactToNibbles`; `_resolve_child_ref`, `_decode_witness_node`,
`decode_witness_to_mpt` → `decodeRoot`/`decodeWitnessToMpt`; `_build_mutable_tree`, `build_mpt` →
`buildMpt`. The bare walk of `mpt_get` → `lookup` (C20). `Witness` and
`_record_witness` correspond to the proposed `Witness` and `mptGetRecording`
helpers. The secured key query and recording effects of `mpt_get` remain open (C21).

For a consumer choosing existing Base `Bytes`, §3/§5 owns the supplied adapter
and named exact-export equation. Generic preparation/storage contracts do not
require choosing this concrete provider.

**Decoder acquisition contract (Q55; implemented locally in §3).** Every newly entered root,
present DB child or inline child uses its complete raw bytes: below 32 bytes there
is no query and the cache hash is `none`; at or above 32 bytes exactly one query
precedes whole RLP parsing and its answer is kept as `some`. An empty-root bypass,
missing root, absent child/stub or already on-path repeated hash does not enter a
new raw occurrence and has no local query. Underlying `m` failure is forwarded
unchanged, with no parsing or later query. A successful query followed by the
existing typed RLP/shape error retains the query's effects; earlier typed failures
stop subsequent children/queries. The traversal is eager, depth first, with branch
children 0 through 15 before occupancy, in the unchanged C14 order.

An inline list is reencoded from the exact successfully parsed `RlpItem` subterm,
not reconstructed from nibble/path fields. Prove subterm `Encodable` inheritance
and canonical-wire reencoding via EthCodec's public laws. Preserve accepted raw
HP flag/padding bytes in `Enc.rlp`; no normalization, authenticity guard or inline
width restriction is introduced. Empty decoded nodes remain `none`, without an
`Enc`, even if their entered raw input queried before dispatch/rejection. A private
pure admission kernel may consume raw bytes and the already acquired optional
answer, with length/cache and recursive-domain proofs; it is not another public
pure cache-bearing decoder and cannot skip malformed-preimage queries.

**Pure lookup contract (Q59; supplied locally).** C20 and the seven supplied equations
in §7 determine every finite bare input, with no Enc/WF/path/child-kind/arity premise.
Bounds are checked only for the actual selected slot of a nonterminal branch. Stub
failure precedes exhaustion; terminal branch value precedes bounds. Lookup never hashes,
encodes, decodes, consults a DB/default or mutates its inputs. Source correspondence is
restricted as stated in C20; the original decoder's sixteen-child construction
(`inc:965–967`) does not certify every bare nominal constructor or establish a completed
reachable output invariant/guest adapter.

## 6. Data structures

| Type | Representation | Model | Abstraction | Invariant | Persistence | Complexity |
|---|---|---|---|---|---|---|
| `Nibbles` | `ByteArray` with bound proof | `List (Fin 16)` | `toList` | every byte `< 16` | value | generate O(n) plus callback; slice O(k) copying; compare O(1+common prefix); source bounds only (Q49) |
| `Trie K V` | `ExtTreeMap K V` | finite map with arbitrary default | `trieGet` | `NoDefault` is a separate setter-reachable predicate; preparation/root require distinct `PrepareSafe`, not `NoDefault` (Q53) | value | O(log n) |
| `NodeDB` | `Std.HashMap Hash32 ByteArray` | finite map | `get?` | `NodeDB.Authentic keccak256` (established by `NodeDB.build` at `Id`; a predicate, not a field, F4) | built linearly, then **read-only shared** | build expected O(n) plus one keccak per entry; lookup expected O(1) (not worst-case; ARCHITECTURE §5.0) |
| `Node`/`Ref` | inductive with immutable `Enc` per resolved node | a set of maps (`represents` is a relation, D25) | `represents` | `Enc` agrees with C18/C19; ext child is a branch or stub; every branch has exactly 16 children (F5) and occupancy ≥ 2 | functional; tries are not snapshot-reachable (built once per root computation), so path copying suffices | lookup O(d) node steps (d ≤ 64 branch levels for secured keys) plus path comparisons; update/delete O(d) nodes rebuilt, each with one RLP encoding and ≤ one keccak; `rootHash` O(1) (cached at the root) |

Fresh `mkLeaf` completion is strict: its supplied §3/§7.0.6 equations retain
complete raw bytes, make no local query below 32 bytes and otherwise make exactly
one local query on the whole raw and cache its actual answer. This realizes the
Node row's per-node at-most-one-query requirement for this helper. The whole
update/root strict-versus-lazy schedule, cache invalidation/history and their
semantic/effect/lifetime/cost refinement remain open under B15.

The §3 carriers supply none of this row's semantic or cost guarantees; its
outstanding admission/provenance gates are owned by §10. `Enc` stores completed
raw/cache values. No update/root cache schedule is implemented. Mutable dirty or
missing-cache intermediates require a separate representation/refinement design
under B15/Q33/D25; they have no representation in these mandatory `Enc.rlp` fields.
Q59's supplied bare lookup ignores every raw/cache field and imposes no admission invariant.
Its selected-access source domain is key-dependent; F5's future admitted size16 invariant
is sufficient but stronger. Proper-child traversal, not remaining-key-only descent,
terminates finite empty-extension chains. The supplied offset traversal avoids copying
the complete remaining suffix at every branch or scanning off-path children (D18);
its private copying reference has ordinary all-bare-input equality (D25). Aggregate
allocation, speed and composed resource bounds remain unmeasured.

**DAG decode memo (DISC-004, B15; distinct from F6).** Not selected; Q55 baseline has no completed-node memo. Any future sharing must preserve raw/cache values, path-dependent errors and observations under explicit oracle premises. Lifetime and effect refinement remain open. No adopted bound or D18 exception; measure any candidate.

NodeDB reuses EthBase's Q51 Hashable Hash32 support and existing actual-equality
laws (EthBase §3). Public Std map laws supply insertion/lookup, distinct-key
preservation and equal-key overwrite without a distinct-support-hash premise.
C12 construction and concrete authenticity are supplied by the implementation
rows in §3; Keccak keys come from KeccakQuery (D5/F4). Expected table bounds remain
conditional on a suitable distribution; adversarial-distribution, allocation and
composed cost measurements remain open (ARCHITECTURE §5.0, C1–C4).

Computing `Enc` strictly at every update would rehash the whole path (O(u·d) keccaks
for `u` updates), whereas EELS hashes each dirty node once at root time. A concrete-value
comparison may justify either under its representation/cache premises; whole generic
update/root query-trace equivalence is a separate obligation. This whole update/root
choice remains open under B15/Q33; supplied strict fresh-leaf completion selects only
its local helper behavior.

## 7. Contract and laws

### 7.0 Pure path laws

`Nibbles.length_toList`, `getElem_toList` and `get_lt` supply abstraction
length/index/range; `toList_inj`/`ext` supply extensionality. `toList_ofList`,
`size_ofList` and `ofList_toList` supply the model construction boundary.
The operation models (`bytesToNibbleListModel`,
`nibbleListToCompactModel`, `commonPrefixLengthModel`) are legible finite-list
references beside packed implementations with ordinary all-input equations.
The per-operation laws are named in §3. `nibbleListToCompact_pair` exposes
indexed pair observations through the encoder model without exposing its storage.
Prefix `_take_iff` has explicit
`k ≤ a.size` and `k ≤ b.size` hypotheses; `_maximal` requires the result strictly
below both sizes and states that the next bounded digits differ. Compact
`_flag` is `2*leaf + parity`; `_first` distinguishes even zero padding from the
odd first digit.

`compactToNibbles_eq_model` preserves the entire result, including Q48's exact
empty diagnostic. `_error_iff` states that raw empty input is the sole failure;
`_success_iff` states every nonempty input succeeds. `_ok_iff`, `_size`, `_leaf`
and `_get` characterize exact values, length, flag and ordered digit observations.
`compactToNibbles_index_lt` supplies the decoded byte-index bound to callers.
`compactToNibbles_nibbleListToCompact` recovers every bounded path and both leaf
flags; `nibbleListToCompact_inj` derives canonical path/flag injectivity through
this inverse. `compactToNibbles_normalization` preserves the accepted decoded
value upon canonical reencoding. `nibbleListToCompact_decode_eq_iff` states byte
identity exactly on the canonical encoder image. Arbitrary accepted wires do
not have a byte-identity inverse: `0f → 00`, `2f → 20` and `f123 → 3123`.

The splitter and encoder each generate a single packed output in linear byte
steps; prefix comparison performs at most the shorter path length in packed
steps and stops early on mismatch. `toList` allocates its mathematical list;
`ofList` copies digits once. `Nibbles.generate` models `(List.range n).map f`; callback
congruence requires agreement only at indices below `n`. `extract` models
`(x.toList.drop start).take (stop-start)` and has size `min stop x.size-start`. `take`
and `drop` model List prefix/suffix copies, with all-input size/get and composition laws
in §3. Guarded natural bounds precede `ByteArray.extract`; these operations copy
surviving digits rather than retaining a view. Comparison scans packed digits directly,
then compares sizes only after the shared prefix; `compare_toList` establishes
lexicographic order, and lawful Std instances plus `compare_eq_eq_iff` prevent distinct
model keys from aliasing in maps. List references occur only in models/proofs, not
executable generation/slicing/order. Strict remaining-length support has explicit
starting-level and positive-advance hypotheses; bounded path-prefix equivalence retains
both size bounds. These are source-structure bounds, not allocation/throughput
measurements or completed resource gates. The decoder's temporary digit and byte Lists
plus packed copy are linear in decoded length; no fusion or single-allocation claim is
made (DEBT-COMPACT-DECODE). Q50's actual finite-map domain, ending-key/branch
lookup laws and private extension/child strict sum support are discharged in
`Root.lean` (§3). Root adds private longest shared-prefix selection and its
ordinary domain/maximality/member-independence support there, alongside bounded
private full-key partition/decomposition and ordered supplied-callback/C6 branch
support with explicit lawful sequencing and original first-callback-error laws (§3).
Recursive C7 supplies public dispatch/extensionality and private every-node
representative independence. C8 supplies the total local root and ordinary
reference/fused equality (§3). Canonicality and aggregate copying/comparison
costs remain open.
Repeated full suffix copies can be quadratic; key cursors and node-path-only copies are
a possible consumer design, not an implemented performance claim. A consuming change
must assess aggregate copying/comparison costs and record any justified performance
exception in [DEBT](../DEBT.md) under D18.

### 7.0.1 Internal-node operational laws

C6's assembly and full RLP model equations are unconditional on typed inputs.
`encodeInternalNode_eq/inline/hash/recording` expose zero/one exact whole query;
`_of_pure_answer` retains the complete arbitrary answer and `_id` supplies concrete
execution. `run_encodeInternalNode_exceptT/stateT/error` preserve underlying
computations, added state and original errors, with `LawfulMonad` where bind laws
are needed. These local equations discharge no global oracle coupling (D5).
The standard-domain iff laws require the complete assembled structure, including
HP width and joined payload. The branch positions and value-last law preserve
arbitrary nested items. No child reference validation or recursive child hash is added.

### 7.0.2 Raw database laws

C12's implemented public laws are listed in §3. `build_eq_reference` holds for
arbitrary Monad/KeccakQuery instances; ordered reassociation, singleton/push and
transformer laws state LawfulMonad explicitly. `build_id_model`, full lookup and
`authentic_build_id` use the concrete Id interpretation. No injectivity premise is
needed: an overwrite retains a preimage whose own digest is the shared key.
Arbitrary generic answers carry no concrete authentication guarantee.

### 7.0.3 Typed defaults, preparation validity and root composition (Q53)

The storage/safety and generic unsecured preparation laws are implemented as listed
in §3, including typed-root composition. EthBlock §3 supplies the Q97 withdrawal
byte dictionary. `Valid` is preparation validity for the chosen
typed interpretation, independently of a particular trie default; no `Decidable Valid`
instance is required. The class supplies only encoding nonemptiness under `Valid`.
Empty construction establishes `NoDefault` and `PrepareSafe` for **every** supplied
default. Neither predicate implies the other: a stored default can have a valid nonempty
encoding, and a stored nondefault can encode to empty or interpret Python `None`.

Under `[Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]`, and additionally
`[BEq V] [LawfulBEq V]` for setters, require these informal statements:

```lean
theorem trieGet_set_same : trieGet (trieSet t k v) k = v
theorem trieGet_set_of_ne (hne : k' ≠ k) :
  trieGet (trieSet t k v) k' = trieGet t k'
theorem trieSet_noDefault (h : t.NoDefault) : (trieSet t k v).NoDefault
theorem trieSet_prepareSafe_iff [TrieValue V] (h : t.PrepareSafe) :
  (trieSet t k v).PrepareSafe ↔ v = t.default ∨ TrieValue.Valid v
```

Setters preserve `secured` and `default`; copies preserve both predicates and all
observations. No `Valid` premise restricts the all-value setter. A retained
`[TrieValue V]` setter binder for compatibility would add no equality/validity premise.
An `Option ByteArray` interpretation can use total `encode none := empty`,
`encode (some b) := b` and `Valid v := ∃ b, v = some b ∧ b ≠ empty`.
With default `none`, `some empty` is stored but cannot satisfy preparation safety.
This total extension does not say Python `encode_node(None)` succeeds: it raises
locked `EncodingError`, while preparation raises its earlier explicit `AssertionError`.
No guest outcome or runtime error channel changes.

`KeyBytes` supplies an injective interpretation and comparison equality with ordinary
byte-list lexicographic order. The List comparator is a proof model, not a required
executable conversion. Source Bytes/fixed-byte keys compare by content: a tagged key
union with two distinct keys for the same bytes cannot meet this contract. A concrete
consumer must supply lawful key order/equality agreeing with that interpretation.
For the conditional existing-Bytes choice, EthBase §3/§5/§7 supplies Q54's
`Ord Bytes`, `Std.TransOrd`, `Std.LawfulEqOrd`, actual-equality and
packed-export List laws. The adapter, its named `toBytes_bytes` exact-export
contract and public-only complete preparation/root clients are owned by §3/§5.
Concrete source alias/equality bridges and consumer cost integration remain open;
generic Q53 preparation/storage contracts do not depend on choosing Bytes.

For `[TrieValue V] [KeyBytes K]`, `unsecured : t.secured = false` and
`safe : t.PrepareSafe`, require the following equations; preparation uses `Monad` only,
and root additionally uses `KeccakQuery`. Neither requires `NoDefault`:

```lean
theorem prepareTrie_eq {m} [Monad m] :
  prepareTrie (m := m) t unsecured safe = pure (prepareTrieModel t)
theorem root_eq_mathRoot {m} [Monad m] [KeccakQuery m] :
  root emptyRoot t unsecured safe = mathRoot emptyRoot (prepareTrieModel t)
theorem root_empty {m} [Monad m] [KeccakQuery m] (h : t.data = ∅) :
  root emptyRoot t unsecured safe = pure emptyRoot
theorem root_eq_reference {m} [Monad m] [KeccakQuery m] [LawfulMonad m] :
  root emptyRoot t unsecured safe = (do
    let prepared ← prepareTrie (m := m) t unsecured safe
    mathRoot emptyRoot prepared)
```

The executable root calls C8 directly on the pure prepared map; its composition and
empty equations use `Monad` alone. The separate sequential reference equality needs
`LawfulMonad` for `pure_bind`. Empty input reaches C8's explicit empty case without
a preparation bind, new local query or failure (Q50). Nonempty roots preserve C8's
complete preimages/answers, prior state and original underlying failures. Callers
project `emptyRoot` from their existing coherent `HashConsts` context (F20 and
CONTRIBUTING §7.2); typed root never reacquires constants. Any supplied value defines
the local operation; pinned `Id` root agreement additionally requires the coherent
pinned empty root.

Source correspondence applies only to concretely interpreted valid supported non-`None`
values, exact encoding dispatch/equations, value equality agreement with Python on
supplied-default comparisons, lawful byte keys, complete source-schema and assembled-node
`Encodable` premises (Q47), coherent F20 constants and pinned host compatibility.
Lawful Lean equality alone does not prove Python equality agreement. `encode` remains
total on all Lean `V`; invalid encodings have no source-success claim. Injective
unsecured keys make the pure prepared map independent of insertion history; this does
not license generic secure query reordering. Secure preparation/root, traversal order,
collisions, source history and generic oracle coupling remain open. No hash-injectivity
assumption enters totality, and no sorted collision policy is selected.

### 7.0.4 Decoder diagnostic declaration support

Q52's constructors are distinct by ordinary inductive equality. The public
clients in §3 prove wrapper injectivity and use `compactToNibbles_error_iff` to
exclude either field diagnostic and `pathEmpty` from compact primitive failures.
Public codec success binds the whole wire and supplies `Encodable`;
`failed_rlp_no_item` states generic `Except` success/error exclusivity. The declaration
clients support ordering arguments; complete C14 dispatch is separately owned by
§3, while the WitnessError/O4 adapter remains unimplemented.

### 7.0.5 Pure lookup equations (Q59; discharged locally)

Exactly these seven public laws are supplied in `Lookup.lean`. They expose complete
inputs/results and unconstrained Enc; no public offset/reference/prefix/domain/measure
helper is added. All operational and structural support stays private.

```lean
theorem lookup_none (key : Nibbles) : lookup none key = .ok none
theorem lookup_hashed (h : Hash32) (key : Nibbles) :
  lookup (some (.hashed h)) key = .error (.unresolved h)
theorem lookup_leaf (path : Nibbles) (value : ByteArray) (enc : Enc) (key : Nibbles) :
  lookup (some (.leaf path value enc)) key =
    .ok (if path = key then some value else none)
theorem lookup_ext (path : Nibbles) (child : Node) (enc : Enc) (key : Nibbles) :
  lookup (some (.ext path child enc)) key =
    if path = key.take path.size then lookup (some child) (key.drop path.size)
    else .ok none
theorem lookup_branch_emptyKey (children : Array Ref) (value : ByteArray)
    (enc : Enc) (key : Nibbles) (hkey : key.size = 0) :
  lookup (some (.branch children value enc)) key =
    .ok (if value.size = 0 then none else some value)
theorem lookup_branch_index (children : Array Ref) (value : ByteArray)
    (enc : Enc) (key : Nibbles) (hkey : 0 < key.size)
    (hindex : (key.get ⟨0, hkey⟩).val < children.size) :
  lookup (some (.branch children value enc)) key =
    lookup (children[(key.get ⟨0, hkey⟩).val]'hindex) (key.drop 1)
theorem lookup_branch_oob (children : Array Ref) (value : ByteArray)
    (enc : Enc) (key : Nibbles) (hkey : 0 < key.size)
    (hindex : children.size ≤ (key.get ⟨0, hkey⟩).val) :
  lookup (some (.branch children value enc)) key =
    .error (.malformed (.branchIndex (key.get ⟨0, hkey⟩).val children.size))
```

The selected index is derived from the actual key, never an independent caller-selected
slot. The in-bounds Array access uses the stated hindex proof. Public Nibbles/Array laws
supply bounded digits, clipped prefix/suffix and private proper-child size support.
Source value/stub correspondence additionally requires valid selected accesses, complete
nominal/source field correspondence, the actual Hash32-to-64-nibble bridge and host
premises. Python IndexError on an out-of-range selected slot is documented separately from the selected
typed adaptation; neither supplies a reachable guest fault/output (CONTRACT O4/O13).

### 7.0.6 Completed fresh-leaf equations (discharged locally)

Both laws quantify `{m : Type → Type} [Monad m] [KeccakQuery m]` and arbitrary
path/value. The raw is a local RHS let; no extra public helper, projection, model
or realization predicate is added.

```lean
theorem mkLeaf_inline (path : Nibbles) (value : ByteArray)
    (h : (Rlp.encode (assembleInternalNode (some (.leaf path (.bytes value))))).size < 32) :
    mkLeaf (m := m) path value =
      let raw := Rlp.encode (assembleInternalNode (some (.leaf path (.bytes value))))
      pure (Node.leaf path value (Enc.mk raw none))
theorem mkLeaf_hash (path : Nibbles) (value : ByteArray)
    (h : 32 ≤ (Rlp.encode (assembleInternalNode (some (.leaf path (.bytes value))))).size) :
    mkLeaf (m := m) path value =
      let raw := Rlp.encode (assembleInternalNode (some (.leaf path (.bytes value))))
      (KeccakQuery.keccak raw >>= fun answer =>
        pure (Node.leaf path value (Enc.mk raw (some answer))))
```

The literal bind shapes need only Monad and imply no universal effect semantics
for nonlawful instances. Private pure-answer/transformer simplifications retain
LawfulMonad. Private ordinary all-input equality uses internalNodeWireModel,
List.toByteArray and public exact wire/width laws, with the same threshold/bind;
no Encodable/WF/source/authenticity/injectivity premise is needed. B15/Q33 permits
strict local completion but supplies no whole mutable-cache/source schedule proof.

### 7.0.7 Pure child-reference equations (discharged locally)

Exactly five ordinary public laws quantify all finite bare fields, with no monad,
admission/coherence premise or support API. All other operational/reference and
structural support is private:

```lean
theorem childRef_none : childRef none = .bytes ByteArray.empty
theorem childRef_hashed (h : Hash32) :
  childRef (some (.hashed h)) = .bytes h.toBytes.toByteArray
theorem childRef_leaf (p : Nibbles) (v : ByteArray) (enc : Enc) :
  childRef (some (.leaf p v enc)) =
    match enc.hash? with
    | some h => .bytes h.toBytes.toByteArray
    | none => .list [.bytes (nibbleListToCompact p true), .bytes v]
theorem childRef_ext (p : Nibbles) (child : Node) (enc : Enc) :
  childRef (some (.ext p child enc)) =
    match enc.hash? with
    | some h => .bytes h.toBytes.toByteArray
    | none => .list [.bytes (nibbleListToCompact p false), childRef (some child)]
theorem childRef_branch (children : Array Ref) (v : ByteArray) (enc : Enc) :
  childRef (some (.branch children v enc)) =
    match enc.hash? with
    | some h => .bytes h.toBytes.toByteArray
    | none => .list (children.toList.map childRef ++ [.bytes v])
```

Production builds the ordered output list directly from bounded packed-array
indices. The private reference maps the public child List and HP model; ordinary
equality covers every finite input. Proof-only Node/Option/Array size decreases
justify proper-child recursion, including empty extensions; no runtime fuel,
size measure or shape check is introduced. No cost/resource claim is discharged.

### 7.0.8 Completed immediate-extension equations (discharged locally)

The following four laws quantify `{m : Type → Type} [Monad m] [KeccakQuery m]`.
All extra concat/completion/reference/observation support is private. Literal
let/bind shapes need no LawfulMonad; transformer/pure-bind clients state it explicitly.

```lean
theorem mkExt_leaf (p q : Nibbles) (v : ByteArray) (old : Enc) :
  mkExt (m := m) p (.leaf q v old) =
    mkLeaf (m := m) (Nibbles.ofList (p.toList ++ q.toList)) v
theorem mkExt_ext (p q : Nibbles) (c : Node) (old : Enc) :
  mkExt (m := m) p (.ext q c old) =
    let joined := Nibbles.ofList (p.toList ++ q.toList)
    let raw := Rlp.encode (assembleInternalNode
      (some (.extension joined (childRef (some c)))))
    if raw.size < 32 then pure (Node.ext joined c (Enc.mk raw none))
    else KeccakQuery.keccak raw >>= fun answer =>
      pure (Node.ext joined c (Enc.mk raw (some answer)))
theorem mkExt_branch (p : Nibbles) (children : Array Ref)
    (v : ByteArray) (childEnc : Enc) :
  mkExt (m := m) p (.branch children v childEnc) =
    let c := Node.branch children v childEnc
    let raw := Rlp.encode (assembleInternalNode
      (some (.extension p (childRef (some c)))))
    if raw.size < 32 then pure (Node.ext p c (Enc.mk raw none))
    else KeccakQuery.keccak raw >>= fun answer =>
      pure (Node.ext p c (Enc.mk raw (some answer)))
theorem mkExt_hashed (p : Nibbles) (h : Hash32) :
  mkExt (m := m) p (.hashed h) =
    let c := Node.hashed h
    let raw := Rlp.encode (assembleInternalNode
      (some (.extension p (childRef (some c)))))
    if raw.size < 32 then pure (Node.ext p c (Enc.mk raw none))
    else KeccakQuery.keccak raw >>= fun answer =>
      pure (Node.ext p c (Enc.mk raw (some answer)))
```

Private concat uses public generate/size/get and has unconditional ordinary
equality to ofList(p.toList++q.toList), without foreign representation unfolding
or a new public seam. The private immediate List/wire reference has ordinary
all-input literal action equality via public mkLeaf threshold equations and
InternalNode wire/width laws. No recursion/runtime sizeOf/fuel is needed by mkExt;
retained-child projection uses the separately supplied total childRef.

### 7.0.9 Supplied incremental-root equations (discharged locally)

These literal action equations need plain Monad/KeccakQuery only. Hashless cases
forward the query directly, without a `query >>= pure` simplification. The private
full-byte List-wire reference equals the operation for every finite input through
public providers; additional support and derived observations stay private.

```lean
variable {m : Type → Type} [Monad m] [KeccakQuery m]

theorem rootHash_none (e : Hash32) :
  rootHash (m := m) e none = pure e
theorem rootHash_hashed (e h : Hash32) :
  rootHash (m := m) e (some (.hashed h)) = pure h
theorem rootHash_leaf (e : Hash32) (p : Nibbles) (v : ByteArray) (enc : Enc) :
  rootHash (m := m) e (some (.leaf p v enc)) =
    match enc.hash? with
    | some h => pure h
    | none => KeccakQuery.keccak
        (Rlp.encode (.list [.bytes (nibbleListToCompact p true), .bytes v]))
theorem rootHash_ext (e : Hash32) (p : Nibbles) (child : Node) (enc : Enc) :
  rootHash (m := m) e (some (.ext p child enc)) =
    match enc.hash? with
    | some h => pure h
    | none => KeccakQuery.keccak
        (Rlp.encode (.list [.bytes (nibbleListToCompact p false), childRef (some child)]))
theorem rootHash_branch (e : Hash32) (cs : Array Ref) (v : ByteArray) (enc : Enc) :
  rootHash (m := m) e (some (.branch cs v enc)) =
    match enc.hash? with
    | some h => pure h
    | none => KeccakQuery.keccak
        (Rlp.encode (.list (cs.toList.map childRef ++ [.bytes v])))
theorem mptRoot_eq (e : Hash32) (t : IncrementalMPT) :
  mptRoot (m := m) e t = rootHash (m := m) e t.root
```

There is no top-level 32-byte threshold: hashless roots of 31/32/33 encoded bytes
each query once. None is distinct from a present empty leaf. Raw and secured are irrelevant; all actual
branch slots/value and all 32 supplied/answer bytes are observed. Derived run/bind
clients state LawfulMonad only where needed. Concrete standard/source assembly
requires complete recursive Encodable, not only a root path/value bound. The
conditional source premises and dirty/recursive-child/query boundaries are listed
in §3; whole map/WF/cache/generic coupling remains separate.

### 7.0.10 Bare mutation local equations (Q60; all four supplied locally)

These four ordinary public types retain plain Monad/KeccakQuery and all displayed
inputs. update/delete/mptSet and all four equations are supplied in §3. Local
reached mkBranch and its collapseIndex emission are separate supplied workers.
Private realizations, ordinary all-input reference equalities and bounded complete
controls are described in §3; no public collapse/domain/model helper is added.

```lean
variable {m : Type → Type} [Monad m] [KeccakQuery m]

theorem update_branch_oob (children : Array Ref) (value : ByteArray)
    (enc : Enc) (key : Nibbles) (newValue : ByteArray)
    (hkey : 0 < key.size)
    (hindex : children.size ≤ (key.get ⟨0, hkey⟩).val) :
  update (m := m) (some (.branch children value enc)) key newValue =
    pure (.error (.malformed
      (.branchIndex (key.get ⟨0, hkey⟩).val children.size)))
theorem delete_branch_oob (children : Array Ref) (value : ByteArray)
    (enc : Enc) (key : Nibbles) (hkey : 0 < key.size)
    (hindex : children.size ≤ (key.get ⟨0, hkey⟩).val) :
  delete (m := m) (some (.branch children value enc)) key =
    pure (.error (.malformed
      (.branchIndex (key.get ⟨0, hkey⟩).val children.size)))
theorem delete_terminal_clear_empty (value : ByteArray) (enc : Enc)
    (key : Nibbles) (hkey : key.size = 0) (hvalue : 0 < value.size) :
  delete (m := m) (some (.branch #[] value enc)) key =
    pure (.error (.malformed (.occupancy 0)))
theorem mptSet_emptyEncoding (t : IncrementalMPT) (key : ByteArray) :
  mptSet (m := m) t key (some ByteArray.empty) = mptSet t key none
```

The first three stop at the root with no local query/materialization before the
error. They do not erase an ancestor action or the secure key query in mptSet.
The fourth equates actions on the nominal secured/root carrier. The driver records source
witness/default fields and partially mutated input separately (§3). No unconditional `pure collapseIndex`
law is valid before applicable witnessing: the stub/underlying query may fail first.
A generic reference equation must name the chosen private realization and complete
preimages/answers/state/error order; use LawfulMonad only for actual bind rewrites.
Id value/source refinement does not establish arbitrary generic trace equality.

Consumers use public operation/model equations. Proper-child structural/reference
proofs may stay private; adding broad WF/canonical/cache hypotheses solely to ease a
proof does not justify weakening public operation/model contracts. Precise
operation-dependent source/canonical progress premises constrain correspondence/
progress theorems, not total runtime admission.

### 7.0.11 Branch observation of a selected present lookup (Q140, supplied)

The public theorem belongs to `STFSpec.Commit`.

```lean
theorem mkBranch_observes_selected_present (slots : Array Ref) (terminal : ByteArray)
    (key : Nibbles) (positive : 0 < key.size)
    (bound : (key.get ⟨0, positive⟩).val < slots.size) (bytes : ByteArray)
    (present : lookup (slots[(key.get ⟨0, positive⟩).val]'bound) (key.drop 1) = .ok (some bytes))
    (out : Ref) (success : Id.run (mkBranch (m := Id) slots terminal) = .ok out) :
    lookup out key = .ok (some bytes)
```

The selected post-edit slot and the constructed reference return the same
complete bytes on the stated successful path, including when Branch splices
the surviving child. The length and bound apply only to the observed path.
Census, splice, raw encoding and witnessing proofs stay private. Delete's
private `successful_delete_keeps_distinct_present` uses the theorem at the
reached collapse site. Successful concrete `Id` deletion at a distinct
equal-width key preserves the complete initial present lookup. A public
Delete observer, other lookup outcomes and generic effect laws have separate
scopes.

### 7.1 Totality [T]

- C12 construction is a total finite Array fold, with a total structural List reference/model.
- Q53 preparation is a total stored-map fold; its mapped-list reference has ordinary equality.
  The safe/unsecured preparation frontend wraps that complete map in `pure`; typed root
  directly calls total C8 on the pure map without another bind.
- C18 childRef is total on every finite bare Ref by proper-child Node/Option/Array
  size descent; cached parents bypass recursion, and every hashless actual child
  is visited in order. Its private List/HP reference has ordinary all-input equality.
- mkExt matches exactly one immediate constructor, with finite packed concatenation
  and one strict own completion; no recursive normalization/descent budget is added.

- `compactToNibbles`, `mathRoot` (empty dispatch or actual C7 then one query), `patricialize` (Q50
  reachable domain; private Σ remaining full-key lengths support strictly decreases through each
  child and positive shared extension), `encodeInternalNode` (nonrecursive assembly plus total RLP
  and one monadic query), `lookup` (Q59 finite proper-child Node-size descent, including
  zero-key-consumption empty extensions; private Array/Option child decrease), `update` (Q60 all
  finite bare inputs, supplied private original proper-child Node descent and finite bounded
  loops; empty-extension descent consumes no key), `delete` (supplied private original
  proper-child descent, including empty extensions, and bounded packed-path matching),
  `decodeRoot` (lexicographic: DB entries not on the current path, then inline
  subterm size; ARCHITECTURE §5.4). All are total on arbitrary DBs without collision assumptions.
  Q55 adds a finite acquisition/parse/admission stage before recursive continuation; prove its
  decreases and full path invariant, rather than assuming hash injectivity. This cycle
  totalization makes no claim about Python's finite host-limit query trace.

### 7.2 Per-operation commuting obligations (D25) [C]

The remaining whole-trie laws are stated at `m := Id` (concrete `keccak256`),
with its concrete interpretation; complete decoder premises explicitly use
`Id.run (decodeRoot emptyRoot db r)`. `mathRoot t` abbreviates
`Id.run (mathRoot emptyTrieRoot t)` with the reference constant, and likewise for
`rootHash`, `update`, `delete` and `buildMpt`. Coupling at a generic oracle monad
belongs to `EthSecurity` and remains open (D5).

- Typed get/set and storage/safety equations are discharged in §3. Generic preparation equations are discharged in §3; typed-root equations are discharged with the exact domains and monad-law premises in §7.0.3.
- Invariant preservation remains a separate conditional target under actual
  source-compatible canonical/cache construction premises. Bare mutation workers
  preserve C23 source constructors and compress only at reached C24/C25 sites;
  direct empty insertion lies outside nonempty encoded-map laws. The supplied mkExt
  sketch still needs canonical retained-child/embedding premises and a nonempty prefix
  for branch/stub children: an empty prefix creates an empty-path extension.
- The private present-key overwrite proof is discharged on finite bare inputs
  at concrete `Id`. Assume `lookup t k = .ok (some old)` and `0 < v.size`.
  Then `update t k v` returns `.ok (some node)` and `lookup (some node) k`
  returns `.ok (some v)`. At each `other ≠ k`, the new and old lookups are
  equal as complete `Except TrieError (Option ByteArray)` results. The local
  proof follows the successful path through the original children. At a
  branch, replacement preserves the slot count and changes only the selected
  slot. No representation invariant is needed for this lookup law.
- The private successful-update preservation proof starts from
  `lookup t retained = .ok (some wire)` and `Id.run (update t selected v) = .ok t'`.
  If the two keys are distinct and have the same width, then
  `lookup t' retained = .ok (some wire)`. The proof admits any existing bare
  trie and finite replacement bytes. It also covers a successful fold of
  actual `update` calls when every selected key differs from the retained
  key and has the same width. Selected keys may repeat.
- Simulation for the **root-compatible** abstraction relation remains open. At the
  concrete Id interpretation and the complete source/representation premises:
  `represents t m → v ≠ ByteArray.empty → Id.run (update t k v) = .ok t' →
  represents t' (m.insert k v)`;
  `represents t m → Id.run (delete t k) = .ok t' → represents t' (m.erase k)`;
  `represents t m → lookup t k = .ok r → r = m[k]?`;
  `represents t m → Id.run (rootHash emptyTrieRoot t) = mathRoot m`.
  A structural argument must use the actual constructor cases and canonical premises;
  no universal normalizing nodeP rule or collision assumption establishes these targets.
- `rootHash (canonTrie m) = mathRoot m`; `represents (buildMpt m) m`.

### 7.3 Canonical form and order independence [C]

These still-open sketches require a faithful encoded-value/representation domain: every stored encoded value is nonempty, resolved trees have no stubs/caches, and actual child-reference realization and complete assembled `Encodable` premises are supplied. Total C7 retains empty values; a terminal-empty binding and its absence can have identical complete preimages. The security-local [ToVCVio](ToVCVio.md) shell/shape and safe prepared-image laws establish only their bounded local facts, not this canonicalizer or map agreement.

- `Canonical (canonTrie m)`; `Canonical t ∧ Canonical t' ∧ (∀ k, lookup t k = lookup t' k) ∧ no stubs → canonicalSerialization t = canonicalSerialization t'` (representation/cache identity is not required) (Exercise 12.1).
- `patricialize` selects the minimum key. Private `patricializeWith_independent` proves equality of complete recursive constructions for arbitrary valid map/depth-dependent member selectors at every node. Public dispatch equations permit any actual representative without exporting the selector seam.
- **Order independence of successful roots:** under the canonical representation/encoding hypotheses, if two update sequences from `t` both succeed and produce the same final map `m'`, both roots equal `mathRoot m'`. This does not cover arbitrary accepted noncanonical witnesses: C19 gives a no-op deletion that changes the root. There is no general licence to reorder witness updates.

### 7.4 Trie agreement theorem (collision-reporting form) [C], feeds [S]

After Kestrel ACL2 `mmp-trees.lisp` and Miller et al. (ARCHITECTURE §5.4):

```lean
theorem decode_agreement (consts : HashConsts) (db : NodeDB) (r : Hash32) (t : Ref) (m)
    (hconsts : consts = Id.run HashConsts.query)
    (hauth : db.Authentic keccak256)
    (hdec : Id.run (decodeRoot consts.emptyTrieRoot db r) = .ok t) (hroot : mathRoot m = r) :
    represents t m ∨ ∃ x y, collisionWitness db m = some (x, y) ∧ x ≠ y ∧ keccak256 x = keccak256 y
```

This still-open outline additionally requires the faithful encoded-value and representation premises of §7.3, exact child realization and one shared deterministic hash interpretation. A comparison of empty and nonempty roots needs actual empty-root coherence; an arbitrary supplied empty constant supplies no second colliding preimage.

The collision pair consists of a DB entry (or an inline subterm) and a node encoding of `canonTrie m` at the same position. It also covers every non-canonical acceptance of C16: a non-canonical node under a root equal to a canonical root is a collision. The composed statement for a root computation is: `decodeRoot` then a successful `mptSet` sequence yields `mathRoot (m.applyAll ops)` for every `m` in that faithful encoded-value/representation domain with `mathRoot m = r`, or a computable collision. Arbitrary accepted lenient witnesses still need their own provenance/representation analysis; these sketches change no total core or witness behavior and close no source/security gate.

### 7.5 Data availability (progress) [C]

- Q59: on finite bare inputs, `lookup t k` fails iff the walk reaches a stub or a nonterminal branch with an out-of-range selected slot. On the explicit valid-selected-access domain it fails iff a stub is reached; this premise is not a runtime key/WF restriction. Source correspondence retains C20’s Hash32/source-class/host premises. The seven defining lookup equations and all-bare reference equality are supplied in §3;
  whole map/source agreement remains open.
- Q60: bare update's structural typed failures are reached path stubs and missing
  selected slots; delete additionally has reached empty collapse, an off-path sole
  unresolved-survivor witness failure, and resolved-survivor collapseIndex after
  successful applicable witnessing (C25). These characterize structural stops, not independent
  encoding errors or underlying query-monad failures. Source/canonical progress on a
  pruning of canonTrie additionally needs valid selected accesses, nonempty encoded-map
  values, compatible represented dirty/cache state, no reached zero collapse or
  unrepresentable survivor, and applicable sibling availability. Under those explicit
  operation-dependent premises the old path/sibling-resolved success sketches apply.
  Authenticated absence is success, but does not alone establish that a dirty source
  branch skips collapse. None of these proof premises narrows runtime admission or
  supplies a new public WF/domain predicate. Map-level mutation characterizations remain future;
  supplied bare action equations are separate.
- Conjectures to settle: success of an insert-only (resp. delete-only) sequence is independent of its order.

### 7.6 Caches [C]

- Q55's successful resolved node keeps the complete admitted raw bytes in `Enc.rlp`; `Enc.hash?` is `some` iff raw length is at least 32, and that value is the actual occurrence's query answer. This includes exact reencoded parsed inline lists and arbitrary alias-keyed DB entries. Short authentic DB entries still have no cached hash. Smart-constructor field encodings and C18/C19 observers remain distinct obligations.
- The private Q55 transport laws (§3) follow the reached database entries,
  parsed inline children and ordered branch fold. Both sides use the same
  complete input bytes for each matched query. A caller must supply the
  action map and its preservation laws. Claimed-hash authenticity is
  a separate obligation.
- With a fixed `Id` query, a materialized `decodeRoot` or `decodeWitnessToMpt`
  result has the exact bytes of its database row (§3). The cached digest is
  absent below 32 bytes and is the query answer at or above 32 bytes.
  Authenticity for that same query identifies a present cache answer with the
  lookup key. The empty-root bypass and the decoded empty node have separate
  outcomes. Finite acyclic pinned source cache agreement also needs RLP,
  `Encodable` and host compatibility.
- Successful secured decoding in `Id` combines the positive extensions
  certificate with the completed path check to bound every returned path
  by 65 node occurrences (§3). It gives a bound for one path in the
  returned tree. Decoder work before the check and total occurrence count
  in the presence of sharing remain separate obligations.
- An absent digest reference yields its complete hash without entering the child
  or calling the inline continuation. An extension whose decoded path is nonempty
  preserves that stub and its supplied parent `Enc`. These equations are private
  to the decoder (§3). Q90 checks the extension path at the secured wrapper and skips
  the stub.
- A branch with sixteen reference fields and a byte-string terminal preserves
  their numeric positions when each reference is empty or names an absent
  digest. With complete RLP `Encodable` and at least two occupied entries
  counting the terminal when nonempty, the private interpreter equation
  returns the empty slots and exact stubs together with the terminal bytes and the
  supplied parent `Enc`. The child fold uses lawful sequencing of the pure
  local results (§3). The parent acquisition and the Q90 wrapper use their
  existing contracts.
- The public `decodeRoot_empty` and `decodeRoot_missing` equations cover the
  empty-root bypass and a missing root. Private laws cover empty fields,
  absent digest stubs, the raw-length threshold, the query before whole RLP
  parsing, the first typed error among children and forwarding of an
  underlying query failure. `DecoderGuards` exercises these cases with
  stateful and failing oracles.
- When the child field is the bytes of a present digest, a successfully
  decoded nonempty extension path reaches the exact entry action for that
  digest and its raw database value. The private whole-action equation
  retains the bind under plain `Monad` and the existing `KeccakQuery`.
  Its continuation returns the descendant's typed error before checking
  the child kind. The pure-error corollary for this digest case uses
  `LawfulMonad`.
- For an inline list, the private extension action keeps the exact child RLP
  acquisition and checks the same child-kind condition after the result.
  The child `Encodable` premise identifies the reparse with the original
  list, and the proof retains the whole bind under plain `Monad`. Earlier
  malformed parent fields and other child byte forms use their existing
  diagnostic rules (§3).
- Successful concrete `decodeRoot` and `decodeWitnessToMpt` calls give
  a private certificate of nonempty paths at each decoded extension. The
  proof follows reached digest and inline children and gives separate
  extension and selected branch-slot descent laws (§3). The certificate
  applies to secured and unsecured success. The Q90 length check has a
  separate role at the secured wrapper.
- A pure hash-relative value model under `H` can compare with the generic action only under explicit relevant-occurrence equations `KeccakQuery.keccak b = pure (H b)` and `LawfulMonad` for sequencing. This conditional value theorem supplies no failing/stateful trace equality or whole-trie coupling.
- B15 DAG memoization is unselected. Successful-node sharing may suppress repeated queries or reuse a stateful first answer; it needs mathematical/cache, path, effect and first-error refinement. Hash-only cached cycle failures are not justified by accept/reject agreement. F6 has a different per-root backend lifetime. Python's unmemoised host behavior remains DISC-001/DISC-004; no production cost/resource gate follows from this baseline.
- [R] Exact reproduction of C18/C19 on non-canonical witnesses is a conformance obligation (checked by the adversarial `#guard`s against EELS), not a theorem about the model.
- C18's supplied pure completed-cache projection is documented in §3/§7.0.7.
  Conditional source-value controls distinguish clean stored-hash shortcuts, short
  current-field reconstruction and dirty/long query boundaries. Arbitrary stale/
  dirty states, generic query actions and whole mutation/cache simulation stay open.

### Informal correctness argument

**Claim.** Canonical full tries implement the mathematical finite-map root, while witness operations reproduce the reference's lenient decoding, cached raw encodings and ordered incremental updates on every successful path.

**Premises.** Codec/hash equations; explicit distinction between canonical representations and accepted raw witness representations; finite graph traversal with cycle detection; available sibling nodes when collapse requires them.

**Argument.** Induct on the existing construction domains for canonical construction and on finite
proper-child Node size for Q59 bare lookup; an empty extension still moves into a proper child.
Terminal branch dispatch precedes selected-slot bounds, and only the selected child is visited.
The valid-selected-access source bridge is separate from the typed missing-slot adaptation.
Extension/branch/leaf cases partition keys; the supplied update preserves C23 constructors;
the supplied deletion worker compresses only the reached C24/C25 cases. The compatible source
identity/dirty-state premise is separate from nominal Enc equality. A present-key nonempty
overwrite at concrete `Id` preserves all other complete lookup results and returns the
replacement bytes at the selected key (§7.2). A successful update at a distinct key of the same
width preserves the present lookup even if the selected key was absent. The proof follows the
original children and carries the exact value through a leaf or extension split. The same-width
premise excludes the case where the selected key extends a retained leaf with empty bytes. That
leaf would become a branch terminal, which lookup reads as absent. Root-compatible map simulation
remains open. A collapse onto a stub must resolve that stub or fail, which explains
order-dependent success. Witness decoding tracks the current path: an on-path repeat rejects a
cycle. Q55's baseline enters each shared sibling occurrence separately and obtains its eligible
raw digest before parsing; completed-node reuse is a separate B15 refinement. Preserve the source
encoding of unchanged nodes and re-encode only dirtied paths. Consequently canonical root
uniqueness and successful update order independence apply only under canonical-representation
hypotheses. They are false for general accepted witnesses: even a no-op delete can canonicalise an
accepted noncanonical leaf and change its root.

**Open obligations.** Define canonicality separately from lookup agreement, prove cached-encoding and memoization refinement, and resolve host RecursionError differences. Hash-relative full-root folding also needs an explicit secure-key collision/order convention. Totality must not assume hash injectivity.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Depends on:** `EthCodec`
- **Used by:** `EthStateCommit` (state and storage tries), `EthBlock` (transaction, receipt and withdrawal roots through `Trie`/`root`), and transitively `EthStateFull`, `EthStateWitness`, `EthSecurity`.
- **Pure path seam:** the public bounded List abstraction and the path equations/laws of §7.0 supply digit order, canonical compact output, lenient decoding and maximal prefix comparison; future node/trie consumers still own their contracts.
- **Typed seam (Q53):** EthCommit supplies generic `Trie`/`TrieValue` storage/safety, `KeyBytes` and pure unsecured preparation laws (§3); typed root composition is supplied. Q97 supplies the withdrawal byte dictionary (EthBlock §3). Consumers prove stored-value `PrepareSafe`, lawful byte-key interpretation and concrete Python equality/encoding agreement, and pass their coherent F20 empty root. `NoDefault` alone is insufficient. Initial root/preparation calls additionally prove `secured = false`; EthBlock owns its concrete value dictionaries, and EthStateCommit owns contextual Account/storage integration.
- **Seams provided:** C12 `NodeDB.build`/`Authentic` and ordinary query/model/Id laws (§3); C7
  `patricialize`, C8 `mathRoot` on prepared full-nibble maps and Q53 typed `root` (§3); complete
  generic `decodeRoot`/`decodeWitnessToMpt` and their three equations (§3); pure bare `lookup`
  and seven constructor equations (§3); pure completed-cache `childRef` and five constructor
  equations (§3/§7.0.7); completed mkExt and four immediate case equations (§3/§7.0.8);
  local reached mkBranch with private all-input literal reference equality (§3); supplied
  local rootHash/mptRoot and six constructor/wrapper equations (§3/§7.0.9); the supplied trie
  seams also include encoded `mptSet` and its emptyEncoding law (§3/§7.0.10).
  `represents` and the agreement theorem remain unimplemented (for
  `EthStateCommit` and `EthSecurity`).
- **Relies on:** `EthCodec`'s strict RLP decode, its round-trip `encode (decode b) = b`, and RLP injectivity/prefix-freeness (for the collision theorem's reduction); every keccak through `EthHash`'s `KeccakQuery` (reached through `EthCodec`; D5), with its `ExceptT`/`StateT` lift instances (F15) and concrete `keccak256` at `Id`; `HashConsts.emptyTrieRoot` supplied by the caller (C5).
- **Guarantees:** totality; the laws of §7; key sequencing is the caller's responsibility (C26).

## 9. Open decisions

- Q90: DECISIONS owns the selected single constructor `Malformed.securedPathLength` for
  secured-trie path-length failures; §3 supplies its emission by the secured
  `decodeWitnessToMpt`, with guards, caller proofs and source comparisons at `59c1473d`.
- Q140: DECISIONS selects one public theorem for the successful selected present
  lookup through concrete Branch construction. Section 7.0.11 gives its supplied statement.

- Q60: DECISIONS owns approved Candidate A; C18/C19/C22–C25/C29 and §§5/7.0.10
  own its reached-site/dirty-state/source/empty-value contract. Local mkBranch, its reached
  occupancy/collapseIndex emission and private reference/controls are supplied in §3.
  Update/delete/mptSet and all four local laws are supplied in §3. Full frontend
  default/encoding/map/history agreement remains open. Complete
  constructor/observer/parser support is supplied;
  no new public proof domain or broad WF premise, cache strategy or readiness follows.

- D4: keccak dominates decode/root cost; the reference or a proved fast path.
- D5 (broad scope, monad-parametric): `NodeDB.build`, the smart constructors, `update`/`delete`, root hashing and `mathRoot` go through `KeccakQuery`; complete decoders follow Q55's generic pre-RLP acquisition; lookup stays pure; `NodeDB.Authentic` is a separate predicate; the empty-trie root is `HashConsts.emptyTrieRoot` (F4, C5, C12, C13). Open: coupling at generic `m`.
- D16, D20 (accepted): generic over bytes; `encode_account` stays outside.
- D18: HashMap expected bounds for `NodeDB`; any future memo requires measured/refined costs. Q55 adopts no production exception.
- D19 (accepted): eager decoding at B4 triggers; B15 sharing remains unselected, with the additional Q55 effect/path obligations in §7.6.
- D25 (accepted): `represents` as the abstraction relation.
- Q59: the approved disposition is owned by DECISIONS; C20/§§5/7 specify the supplied pure bare lookup, exact selected-slot diagnostic and seven equations. Private structural/reference proofs and complete-value/source controls are supplied locally; guest adapters remain unimplemented; no WF/cache/mutation/root/security/resource/readiness claim follows.
- Q55: §3 supplies the complete generic decoders, three public equations
  and private operational and action transport laws. Whole agreement,
  consumer bridges, query lifetime and cache bundles remain open.
- Q50: the explicit reachable-domain proof and supplied-empty-root interpretation follow C7/C8/§5; domain/descent and recursive C7 construction with finite authenticated source agreement are in §3; the total local C8 wrapper is supplied in §3; whole-source refinement remains open.
- Q53: arbitrary supplied defaults, separate preparation validity, lawful injective byte keys and
  the initial unsecured proof domain follow §2/§5/§7.0.3. Generic storage/safety/key
  interpretation/preparation are supplied in §3; typed root composition is supplied; the
  conditional existing-Bytes key instance is supplied in §3. Q97 supplies the withdrawal
  byte dictionary (EthBlock §3). Remaining value/source bridges, secure ordering, collision
  or source-history proofs and generic coupling remain open.
- Q49: bounded construction, clipped copies and lawful ordering use the exact provider equations in §3/§5/§7.0; root domains and decoder allocation replacement are separate.
- Q52: two-item path-list and leaf-value-list diagnostics follow C14/§5; complete dispatcher ordering and source acceptance controls are supplied in §3/§4, while WitnessError/guest adapters remain open.
- Q48: raw empty compact diagnostic ownership is distinct from the later empty decoded extension-path failure; C3/§5/§7 specify the seam.
- NEW-COMMIT-1: DECISIONS B3 (Q32): `Ref` hidden behind the trie API; `Option Node` only if it keeps the provenance DISC-003 needs (decode-side committed conformance in §3; full representation/root/mutation gate remains open).
- NEW-COMMIT-2: DECISIONS B15 (Q33): internal and interface-neutral; strict fresh-leaf and immediate-extension completion are supplied in §3, while whole working update/cache strategy and refinement remain open (§6).
- NEW-COMMIT-3: DECISIONS B3 (Q34) and DISC-003: reproduce the reference's non-canonical acceptances (C16, C19); a deviation needs an accepted decision record.
- NEW-COMMIT-4: DECISIONS B15 (Q35) and DISC-004: memoised decoding needs a proof that it preserves accept/reject, error precedence and observations (§7.6); host-resource interaction is DISC-001 (O12 unresolved).

## 10. Gaps

- **Selected Branch lookup (Q140).** Section 7.0.11 records the public Branch
  theorem and its private use in the complete concrete Delete traversal.
  A public Delete observer, other lookup outcomes and generic observations
  remain separate.

- **Bare mutation completion (Q60; local reached mkBranch supplied):** collapseIndex,
  complete ordinary observer/parser support, reached occupancy 0/collapseIndex emission
  and private all-input mkBranch reference/effect/field controls are supplied in §3.
  Update and exact update_branch_oob are supplied, with private all-input plain-Monad
  List/CPS equality, original-child totality and U01–31 complete-field/effect/parser
  controls. Concrete `Id` present-key overwrite and exact preservation of other lookup
  results are supplied in §7.2. Successful updates and their ordered fold preserve
  each present lookup at a distinct key of the same width. The local leaf-split
  proof tracks the moved old leaf and its fresh encoding when the common prefix
  is empty and the rebuilt wire is at least 32 bytes (§3). A separate local
  extension-split proof gives the exact old child, its position and the rebuilt
  wrapper's encoding when the common prefix is positive and the split creates
  an old-side wrapper with a new sibling (§3). Insertion progress, root-compatible
  map simulation and whole source finalization remain open.
  Delete and both approved laws are supplied with separate independent
  List-wire/CPS equality, private source-control metadata, strict visited/no-op
  completion and the scoped deletion-family 01–32 controls (§3). Encoded mptSet and its
  §7.0.10 equation are supplied with private opaque-provider/List whole-action
  equality, passing focused controls and scoped frontend comparisons (§3).
  Source/history/dirty/cache premises are separate from nominal all-input action
  equalities. The local bridge
  requires clean supplied-field entry images/consulted embedding and cacheless parent
  top for retained branch completion; it supplies no recursive history realization.
  Preserve source construction/empty dispatch and full
  field/error/state tests (§4). B15/Q33 strict/lazy/private cache choice remains internal;
  no arbitrary dirty-source shape, generic action, map/root/backend/security/witness,
  W1/S2/R2/O12/resource/cost/EEST or guest readiness obligation is discharged.

- **Supplied incremental-root scope:** rootHash/mptRoot and six plain-Monad literal equations
  are supplied in §3/§7.0.9, with private total List-byte/action equality and
  public-law/domain/seeded state/failure/source/parser controls. Supplied emptyRoot, stored hash
  and hashless full item select zero/zero/one local query respectively; no top threshold,
  constant acquisition, cache installation or descendant query is added. Conditional source
  evidence uses the relevant accessed-cache/embedding, complete assembled
  Encodable/class/coherent constant/concrete Id/hash/finite-host premises listed in §3. A clean
  stored-hash root bypasses arbitrary descendants. Dirty stale hashes and accessed hashless-long
  descendants have explicit boundary controls; equal values do not identify mutable query/cache
  history. Whole root/source/action/adoption and readiness obligations remain open under the
  owners below.

- **Pure lookup (Q59; supplied local operation):** the selected-slot diagnostic, total operation
  and exactly seven constructor equations are supplied in §3, with private structural proper-child
  Node/Array/Option support, all-bare offset/reference equality, public-only clients and §4
  complete optional-value/first-error/cache-independent cases. Source value/stub agreement
  requires valid selected accesses and actual Hash32-to-64-nibble/source-class/host premises; odd
  generalized Nibbles and the typed out-of-range-slot adaptation are separate law/test domains. No
  reachable decoder/mutation invariant or guest outcome adapter follows. D18/D25
  executable/reference equality is supplied; aggregate copy/scan/resource costs remain unmeasured;
  decoder/WF/cache/update/root/security/generic coupling/lifetime/whole W1/S2/C1–C4/O12 and guest
  readiness obligations remain open.

- **Completed fresh-leaf scope:** mkLeaf and its two plain-Monad threshold/cache equations are
  supplied in §3/§7.0.6 with private total List equality and complete-field/generic/fresh-
  source/parser controls. The successful source relation starts from both caches None followed by
  materialization, not arbitrary stale states or a lazy schedule. Complete Encodable/class/Id/host
  premises remain explicit; whole mutable-cache, WF, map/root/authentication/security/witness,
  generic coupling/lifetime, mutation/contextual-consumer and resource/readiness obligations
  remain open under their §10 owners. Empty constructor value selects no setter/default rule.

- **Pure child-reference scope:** childRef and five ordinary cache-first/current-field equations
  are supplied in §3/§7.0.7, with private all-finite List/HP equality, ordinary public-law clients
  and complete nested-item/source/parser controls. Cached parents bypass descendants; hashless
  branches retain every actual ordered slot and complete value; raw is ignored without query,
  parse, guard or fallback. Conditional source correspondence retains actual class/Bytes/bounded
  paths/recursive Encodable/concrete hash/finite-host and relevant completed-cache premises. Bare
  hashless-long and dirty-short-cached states do not acquire unconditional source/action/cache
  agreement. Whole WF/cache/mutation/root/security/generic coupling/lifetime/contextual-
  consumer/O12/resource/cost/W1/S2/EEST/guest readiness obligations remain open.

- **Completed immediate-extension scope:** mkExt and four plain-Monad literal immediate-case
  equations are supplied in §3/§7.0.8, with private packed concat/List-wire equality, complete
  retained-child fields/cache and seeded state/failure/source/parser controls. One splice
  discards only immediate leaf/ext Enc, retains the entire grandchild/branch/stub, and completes
  only fresh own raw/hash; no empty-prefix identity or transitive normalization. Source joins
  use actual unstubbed deletion/collapse stages; C23/C19 matched insertion/split workers
  preserve actual shapes. Witness/child cache/query stages remain distinct from immutable
  retention and own completion. Complete assembly Encodable/class/Id/hash/acyclic nonaliasing
  host premises and whole cache/WF/canonicality/map/root/mutation/generic
  coupling/lifetime/host/O12/cost/resource/security/witness/contextual/W1/S2/EEST/guest
  readiness obligations remain open.
- **Nominal partial-trie carrier scope:** exactly Enc/Node/Ref and secured/root IncrementalMPT are
  supplied in §3, with private public-import full-field/variant/recursive-array clients and
  declaration-audited generated support. Node.WF and its exact generic cache/provenance/timing
  meaning remain open; local reached mkBranch is supplied separately in §3, while
  update/delete and encoded mptSet are supplied separately above. Complete generic
  decoding, pure bare lookup, strict fresh-leaf/immediate-extension
  completion and pure childRef are supplied separately in §3. Bare arbitrary
  arity/malformed cache/path/child expressibility is not admission. B3/NEW-COMMIT-1/DISC-003
  provenance sufficiency and eventual representation hiding remain unproved. Supplied local
  rootHash/mptRoot is separate from whole root/cache agreement. The carriers alone
  discharge no C18/C19/canonicality/map/security/W1/S2/R2/G/C1–C4/O12/guest/EEST gate; whole
  update/root cache scheduling remains open under §6/B15, and no host policy is selected.

- **Implemented slice:** C12 supplies raw construction, ordered reference and
  model laws, full last-write lookup and concrete `Id` authenticity (§3).
  A fixed-query private law identifies the last matching input directly
  and connects a shadowed input to the distinct row retained under the
  same answer. Decoder, root, cache and security composition, generic
  oracle coupling, C1–C4 and R4 remain open.

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Non-canonical acceptance** (C16, C19) is verified only on hand-made examples; no fixture exercises it, and upstream has not been asked whether it is intended. The `0x80` flip (C16(f)) means "extra unused entries are harmless" is false in general.
- **Decoder composition (Q55; partial W1):** §3 supplies the complete generic
  decoders, local operational laws and private action transport. The
  fixed-query `Id` laws identify the stored bytes of materialized bare and
  witness roots. Authenticity for that query and eligible raw length
  identify the cached digest with the lookup key. Section 4 supplies finite
  state, failure and source controls. Whole root binding,
  coherent F20 constants at consumers, consumer `Id` and error bridges,
  a public security bridge, query lifetime, whole cache/update/root/source
  simulation and W1 remain open.
- **Exponential decode on DAG witnesses** (C17) remains DISC-004. Q55's no-completed-memo baseline supplies sequencing, not a production cost bound; a B15 memo needs value/cache/path/effect/first-error refinement and host compatibility, distinct from F6 and DISC-001. No guest cycle budget or resource policy is adopted.
- **Decoded extension paths (C14–C15):** the decoder supplies private
  nonempty-extension and descent laws on successful concrete decoding (§3,
  §7.6). The successful secured `Id` wrapper combines these laws with its
  postcheck to bound returned paths by 65 node occurrences. Preservation
  through mutation and a generic-action law remain open.
- **Inline witness representation:** the complete decoder privately composes inherited Encodable, exact reencoding/reparsing and strict actual-subterm descent at C15 (§3). Whole accepted-witness representation/source simulation and cache/update bundles remain open.
- **Order-sensitivity conjectures** (§7.5) are unproved; the mixed-order counterexample is verified.
- **No proof strategy yet** for `decode_agreement` in detail: the definition of `collisionWitness` (which pairs are compared, how inline subterms are included) and its computability need a design; Kestrel's `mmp-trees.lisp` is a shape, not a proof to port. Cassez (FM 2021) is precedent for incremental-equals-scratch only.
- **Canonical uniqueness** for a hexary witness trie with branch values and variable-length keys remains open and needs its actual value/representation premises. Recursive C7 representative independence is proved in §3; the Nipkow chapter is binary.
- **Internal-node scope:** C6 operational/model/lift laws are proved as in §3/§7.0.1. Complete standard-domain and Python Extended interpretation/host premises remain caller obligations. C8 supplies the total local wrapper and ordinary reference/fused equality (§3). Witness/cache/database laws, canonical trie-shape conditions and resource gates remain open; recursive C7 is supplied in §3. Empty extension paths and arbitrary nested fields are valid C6 inputs; witness validity is a separate contract.
- **Pure path scope:** the `Nibbles` representation/invariant, implemented pure path operations and Q49 bounded generation/clipped copies/lawful order are discharged as in §3/§7.0. Q50 domain/strict sum-descent support is discharged in §3. Private longest shared-prefix selection and its domain/maximality/representative laws, and bounded private branch partition/ending/callback-C6 sequencing support, are supplied in §3. Recursive C7 and every-node representative independence are discharged in §3. C8 is supplied in §3. Trie mutation/integration, aggregate copy/allocation costs and C1–C4 measurements remain open; slices copy O(k).
- **Field diagnostic composition:** §3 supplies the complete C14 dispatcher
  and private whole-action propagation for extension children reached through
  present digests and inline lists (§7.6). WitnessError/O4 adapters, whole
  descendant/source refinement and W1 remain open.
- **Compact decoding scope:** Q48's empty diagnostic, lenient value model, canonical inverse/injectivity and accepted-wire normalization are discharged in §3/§7.0. The later extension-path rejection is supplied by the complete decoder (§3); witness/guest adapters and whole-trie/W1 proof remain unimplemented. Allocation replacement belongs to DEBT-COMPACT-DECODE; no arbitrary accepted-wire byte identity is claimed.
- **Additional Nibbles interfaces:** future consumers use the supplied equality and lawful ordering in §3/§7.0. Any additional default-value or container-specific interface remains a scoped consumer obligation behind the private storage boundary.
- **Unsecured-trie key properties:** the transaction/receipt/withdrawal tries use RLP-encoded indices as keys; whether they are prefix-free matters only for the branch-value case of `patricialize` and is not checked here.
- **Typed-trie contracts (Q53):** generic storage, the `TrieValue` class, separate `NoDefault`/`PrepareSafe` laws, injective byte-lex `KeyBytes` and pure unsecured preparation with public clients are discharged in §3. Generic typed root and caller-empty-root equations of §5/§7.0.3 are supplied with public proof-only clients and §4 validation. EthBlock §3 supplies the Q97 withdrawal byte dictionary. Initial preparation/root proofs cover unsecured safe tries only; secure traversal/collisions/source history and generic coupling remain open.
- **Existing-Bytes key adapter (Q54):** `instKeyBytesBytes`, its named exact-export `toBytes_bytes` equation and ordinary all-finite injection/order fields are discharged in §3, with private public-import complete generic map and root clients. Choosing a concrete Python key/equality/alias interpretation, consumer encoding/root agreement, actual map/preparation/root/retention/replacement and C1–C4 costs remains open; no raw ByteArray order, additional production value/default/equality instance or secured policy is supplied.
- **`TrieValue` consumer dictionaries (Q53):** EthBlock §3 supplies Q97 for already encoded withdrawal bytes. Valid legacy transaction/receipt RLP and typed envelopes remain open. EthStateCommit owns contextual Account integration; this class does not furnish a bare Account instance. Concrete equality, schema/assembled `Encodable`, F20 and host premises remain required for source/root agreement.
- **Host-side items** (C28) are specified at reduced depth; whether they belong in `STFSpec/informal/EXCLUDED.md` (G6) instead is undecided.
- **EEST coverage** of witness malformations is thin: `eip8025_optional_proofs` covers missing nodes and extra nodes and, at v21.0.6, over-length secured paths (`witness_state_overlength`), not malformed RLP, bad node shapes, cycles or non-canonical encodings; the EELS unit tests cover node shapes only.
- **`Std` caveats:** `ExtTreeMap` has no proved cost bounds; `HashMap` bounds are expected only, and adversarial key distributions for `NodeDB` are unmeasured (keys are keccak outputs, so this is mostly moot, but the memo is keyed the same way).
- **Re-pin to `tests-zkevm@v21.0.6` (GAPS-CROSSCUTTING X16; line citations in this item are at `59c1473d` unless marked).** (a) **Secured-path validation** (execution-specs PR #3193; CONTRACT O4(b)). `decode_witness_to_mpt` now runs `_validate_secured_trie_paths` (`incremental_mpt.py:987–1013`) on every secured decode, after the whole reachable trie has decoded, so every node-decode failure precedes it. Against the 64-nibble key (`SECURED_TRIE_KEY_NIBBLES`), a leaf's remaining path must equal the remaining nibble count exactly (short leaves fail too), an extension segment must be strictly shorter than the remaining count, and a branch needs at least one remaining nibble; `HashedNode` stubs are skipped. `decodeWitnessToMpt` now performs this check (§3, Q90). The new fixture area `eip8025_optional_proofs/witness_state_overlength` (a leaf segment and a cumulative path exceeding the key length) exercises it. Every accepted secured trie therefore has at most 65 decoded nodes on a path (64 branches and a leaf) [I, by reading]. A deeper chain or a cycle still decodes recursively first, and now fails either the validation or the recursion limit with the same inner-handler output; host memory and C-stack limits, the DAG blow-up (DISC-004) and DISC-001 stay as they are. C17 and the EthStateWitness deep-chain item are restated against this bound (measurements in DISC-001); it does not bound RLP nesting inside one node. The validation, like the new lookup stub check at `incremental_mpt.py:375` (`_trie_lookup` raised `AssertionError` explicitly), is an `assert`, so Python `-O` removes it. The spec follows the source with assertions enabled, as for the other source asserts (§2); an `-O` host would accept over-length paths, a host-configuration difference that CONTRACT §6 would route to DISCREPANCIES with a reproducer (none recorded; O12). Under `-O` a lookup that reaches a stub still fails at the next attribute access (`node._dirty` in `_record_witness`) [I, by reading]. Q90 selects the diagnostic, `Malformed.securedPathLength`. §3 supplies the constructor, the secured `decodeWitnessToMpt` check (C13), its laws, guards and caller proofs, and source comparisons at `59c1473d` of `decoder_differential.py` (with over-length, short-leaf, extension, branch and stub cases) and `decoder_diagnostic_differential.py`. The EthStateWitness use of secured decodes remains open until that library is implemented (EthStateWitness §10). DISC-003 (padding-nibble acceptance) is unchanged. (b) **Lookup owner.** The pinned source comparison in §3 now exercises the bare walk of `mpt_get` (C20). The earlier pure `_trie_lookup` comparison used `e1a316a0`. PR #3659 removed that function. Secured-key and witness/cache correspondence for the source wrapper, guest call-site adaptation and whole-source agreement remain open (C21, CONTRACT O4/O13). (c) **Mutation entry points.** The C22 driver now tests the direct-storage-root setter and the two-pass storage helper at `59c1473d` (§3). The nominal comparison covers the encoded setter under the Q60 premises above. Agreement for whole witness-state mutation, cache history and guest outcomes remains open.
