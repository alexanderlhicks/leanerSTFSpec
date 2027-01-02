# Protocol discrepancy register

Status: no accepted deviations. Date: 2026-11-13. This register implements the recording part of [`CONTRACT.md`](CONTRACT.md) §6; an entry does not authorize a change or imply that an upstream report exists. Preserve the pinned reference until an accepted decision says otherwise.

## DISC-001: Python host resource limits

- **Status:** proposed investigation; reproducers recorded for deep RLP in payload transactions (2026-09-29) and, at decode level, for deep witness chains and deep RLP nesting inside a witness node (2026-11-11), below; not reported upstream; no accepted deviation.
- **Scope:** O12. Python recursion/allocation limits may turn finite inputs into failure outputs whose value depends on the host and the catching phase. Cycle detection can reproduce a deterministic invalid-witness output; finite deep or large inputs need separate analysis.
- **Reference:** the pinned execution-specs (`reference.toml`; commit `59c1473ddfba341babaeca1c97a50e996f639a0b` since 2026-11-02; the 2026-09-29 evidence below was recorded at `e1a316a06fc3d3e0a5da36fdc78580811e9d8a36`, the 2026-11-11 evidence at `59c1473d`), `stateless_guest.run_stateless_guest` and `stateless.verify_stateless_new_payload`, with dependencies in `reference.toml`.
- **Evidence required:** exact input bytes and digest; Python/dependency versions; recursion limit, memory/container limits and relevant host settings; command; exception and catching phase; encoded output; comparison across environments. Distinguish fixture-covered cases from uncovered inputs.
- **Tracked cases:** deep RLP nesting in payload transactions (DECISIONS Q20); deep acyclic witness chains (Q6); deep RLP nesting inside a witness node's branch value (Q6/Q20); DAG-shaped witnesses (DISC-004).
- **Recorded evidence (2026-09-29, from running the pinned EELS with the failure ledger, maintained outside this repository):**
  - Environment: CPython 3.13.7, OpenSSL 3.0.16, locked dependencies. The guest-process recursion limit is **100,000**, because `py_ecc` raises it; `import ethereum` alone sets 12,288.
  - Deep RLP (deterministic probe inputs mutating a corpus transaction): 20,000 nesting levels decode, while 40,000 and 120,000 raise `RecursionError`. On the guest path, the `is_valid_versioned_hashes` catch-all consumes it, so the output is O6 (see DISC-006).
  - Deep witness chains: re-measured on 2026-11-11 (below).
- **Recorded evidence (2026-11-11, at `59c1473d`, decode level; reproducer `STFSpec/Conformance/Commit/deep_chain_probe.py`, which checks the pin and prints each input's digest):**
  - Environment: CPython 3.12.11, ethereum-rlp 0.1.6, locked dependencies, recursion limit 100,000. The depths are measured from the probe's own call stack. In the guest, decoding runs lazily inside block and EVM execution, so the guest's failing depth is lower by the caller's frames; it also depends on the interpreter and the node shape.
  - Chains of trie nodes: a chain of branches with hashed children decodes to depth 49,994 and raises `RecursionError` at 49,995, secured or not (an independent run of the same probe, with the same interpreter and package versions in a smaller installed environment, gave 49,995 and 49,996 on every run, so the threshold depends on the installed environment). With `secured` true, depth 63 above a one-nibble leaf succeeds, and every deeper chain below that threshold fails the path check (`incremental_mpt.py:987–1013`) with `AssertionError`. Every guest decode is secured (`witness_state.py:88–93,162–167,172–177`), and both exceptions reach the catch-all at `stateless.py:294` with no earlier handler [I, by reading], so the guest output is `false`. The Q90 decoder (EthCommit C13) rejects every such chain with `.securedPathLength`, also `false` [I, by reading `STFSpec/Commit/Decoder.lean`]. For chains of trie nodes, the recursion limit no longer decides the guest output.
  - RLP nesting inside a node: a branch with two stub children whose value (slot 16) is a list nested 33,330 deep decodes, secured or not, and EELS reads the value as `b""` (DISC-003); at 33,331 it raises `RecursionError`. The path check does not bound this, since the trie is one branch. The spec's decoder is total and reads the value as empty at any depth [I, by reading `STFSpec/Commit/Decoder.lean` and `STFSpec/Codec/RlpDecode.lean`].
  - This is raw-decoder evidence. The complete branch nodes at depths 33,330 and 33,331 are 111,280 and 111,284 bytes, exceeding the pinned normal guest's per-node SSZ ByteList[1024] limit (`stateless.py:35,46–49`). Serialized guest input decoding precedes validation (`stateless_guest.py:26–38,53–61`), so these particular nodes are rejected before witness-trie decoding. They establish no divergence on an admitted guest input. Admitted cross-node/DAG shapes and other host-resource cases remain open; a guest claim needs an admitted input and its complete guest path.
  - Still host-dependent: an `-O` host (no path check), memory or C-stack limits on other hosts, and the DAG blow-up (DISC-004).
  - Spec executable: the compiled Lean decoder accepts the nested branch value at every depth tried, up to 1,000,000, without exhausting its stack. Its memory used to grow with the square of chain depth, because each level of `decodeEntry` copied a shared on-path `Std.HashSet`; a chain of 100,000 nodes, about 10 MB of witness with no node-count limit, ran out of memory near 79 GB (independent review run, 2026-11-11). Since 2026-11-13 the on-path set is a persistent `Std.TreeSet` (EthCommit C17), costing O(d log d) set nodes for a chain of depth d. Measured with `scripts/DecoderDepthBench.lean` (Lean v4.35.0, 2026-11-13; synthetic full-width keys, constant oracle), peak memory went from 1,007 MB to 55 MB at depth 10,000 and from 5,778 MB to 92 MB at 25,000; it is 299 MB at 100,000 and 583 MB at 200,000, about 3 KB per level. A wide trie of 640,001 entries peaks at 228 MB either way [V, by running].
- **Open question:** which resource-independent interpretation, if any, upstream intends for valid finite inputs rejected only by host limits. “Unconstrained host” is not a computable or approved acceptance rule.
- **Resolution:** pending reproducer, upstream issue/response and accepted decision record. D14 confirmation alone must not silently authorize an unspecified O12 deviation.

## DISC-002: Blob gas price Taylor loop is infeasible on adversarial parent headers

- **Status:** measured locally; reproducer (a crafted guest input) pending; not reported upstream; no accepted deviation.
- **Scope:** liveness only. The reference *is* total, but at impractical cost; the output is not wrong.
- **Reference:** `utils/numeric.py:177` `taylor_exponential`, called from `vm/gas.py:921` (`calculate_excess_blob_gas`, EIP-7918), which is called from `fork.py:448` (`validate_header`) for **every** block whose parent's `excess_blob_gas + blob_gas_used ≥ BLOB_TARGET_GAS_PER_BLOCK`; also `vm/gas.py:996, 1031` and `vm/instructions/environment.py:606`. `BLOB_BASE_FEE_UPDATE_FRACTION = 11684671` (`vm/gas.py:137`).
- **Evidence:** measured 2026-09-28 by running the loop's recurrence in Python. The iteration count is about 2.7·x, with x = excess / 11684671: 35, 245 and 2,338 iterations at excesses of 10⁸, 10⁹ and 10¹⁰. Extrapolated, an excess near 2^64 needs about 4×10¹² iterations on growing integers. The parent header is authenticated only externally (CONTRACT §7), so the guest can receive it.
- **Lean behaviour:** EthBase supplies the total exact `taylorExponential`
  and a capped version with an equality law (EthBase §3). Header validation
  and blob-fee admission use the capped version at their comparison bounds
  and prove the same checked results (EthBlock §7). O12 still owns
  whole-guest resource agreement.
- **Open question for upstream:** should the spec bound `excess_blob_gas` (for example by validating the parent against its own parent), or accept that guests can be made to hang on unanchored inputs?

## DISC-003: Non-canonical witness node encodings are accepted

- **Status:** observed by running the pinned EELS (EthCommit/EthStateWitness specs, DECISIONS B3); reproducers for two of the behaviours are committed as checks 3 and 4 of `scripts/spec_review.py` (STFSpec/informal/REVIEW.md §2); not reported upstream.
- **Scope:** acceptance. The reference accepts:
  - hex-prefix flag bits 2–3 and padding nibbles;
  - inline children of 32 bytes or more;
  - hash references to nodes shorter than 32 bytes;
  - list-valued branch values.

  With such nodes, a no-op delete can change the root, and an extra unused `0x80` DB entry can flip an accepted witness to rejected.
- **Proposed Lean behaviour:** reproduce the reference exactly (P2): the decoder accepts the same set. The canonical-form invariant (ARCHITECTURE §5.4) applies to tries *built* by the spec, not to decoded witnesses. This needs an accepted decision record.

## DISC-004: Exponential decoding of DAG-shaped witnesses

- **Status:** observed in the pinned source (`incremental_mpt.py` `_resolve_child_ref` decodes a shared hash once per occurrence); not reported upstream.
- **Scope:** liveness and performance. Outputs are unaffected in principle, but the reference may not finish on crafted DAGs, which also interacts with DISC-001 (recursion depth).
- **Proposed Lean behaviour:** memoised eager decoding by hash (DECISIONS B15), with a proof that it gives the same accept/reject result as occurrence-wise decoding.

## DISC-005: RIPEMD-160 depends on the host OpenSSL

- **Status:** from reading the pinned source and the Python/OpenSSL documentation; not reproduced here.
- **Scope:** acceptance, host-dependent. `precompiled_contracts/ripemd160.py:49` uses `hashlib.new("ripemd160")`, which can raise `ValueError` when the host build/provider configuration lacks RIPEMD-160. Absence of the legacy provider alone is insufficient: [OpenSSL documents](https://docs.openssl.org/3.0/man7/EVP_MD-RIPEMD160/) RIPEMD-160 in the default provider since 3.0.7. The error invalidates the block instead of executing the precompile.
- **Proposed Lean behaviour:** a real RIPEMD-160, as the Frontier precompile 0x03 is defined in the Yellow Paper, which is the unconstrained-host behaviour (DISC-001 applies); record the host OpenSSL in every EELS evidence run (X4). The host of the recorded EELS runs (OpenSSL 3.0.16) provides RIPEMD-160.

## DISC-006: Local catch-alls make host failures look like invalid versioned hashes

- **Status:** observed by running the pinned EELS over the full fixture corpus and targeted probe inputs (2026-09-29); not reported upstream; no accepted deviation.
- **Scope:** observability of host-resource failures (O12).
  - `is_valid_versioned_hashes` (`execution_engine/new_payload.py:55–63`) decodes every payload transaction under `except Exception: return False`. So any failure while decoding, including host failures such as `RecursionError` or `MemoryError`, is reported as O6 "invalid versioned hashes" before `execute_block` runs.
  - Deterministic decode failures are correctly O6 on the guest path.
  - Host failures are indistinguishable from them in the output.
- **Proposed Lean behaviour:** follow the reference for deterministic decode failures (O6). Host-resource cases stay under DISC-001; they are not decided here.
- **Open question for upstream:** whether that catch-all is intended to absorb non-decoding exceptions.

Future entries use the same fields and include fixture identities, proposed Lean behaviour, affected public laws, regression tests and links to upstream/decision evidence. Keep resolved entries and their reproducers when the pin changes.
