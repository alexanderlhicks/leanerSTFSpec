# Informal specification review and implementation gates

*Status: live implementation gates. Dated findings retained. Date: 2026-12-22.*

**Structure.** §1–§2 are a dated record of the review of 2026-09-28; do not update them except to mark supersession. §3–§5 are **live**: the per-module gates and the implementation contract, kept current. §6 is a dated readiness assessment (2026-11-04); replace it, rather than patching it, when readiness changes. §7 (acceptance criteria) is **live**.

Review of 2026-09-28; exact reference commit `e1a316a06fc3d3e0a5da36fdc78580811e9d8a36` (`tests-zkevm@v21.0.0`). The pin has since moved to `tests-zkevm@v21.0.6` (`59c1473ddfba341babaeca1c97a50e996f639a0b`, DECISIONS P1); the live sections apply at the current pin, and the re-pin follow-up is GAPS-CROSSCUTTING X16. All 24 module documents now contain conditional correctness arguments in §7. [COMPOSITION](COMPOSITION.md) connects their premises, common types, error adapters and the complete byte-level guest. **The design remains a draft requiring the gates below.** Owning every reference declaration does not mean specifying every operation completely or proving it correct.

## 1. Findings and changes

| Finding | Consequence | Working correction / remaining gate |
|---|---|---|
| Precompile result/table shapes differed between modules | Runner could double charge or omit meter fields | One Core-owned API returns the updated GasMeter; successful meter law and config coherence must be proved per entry. |
| World duplicated state observations/ancestor tracking | Revert and BLOCKHASH could observe inconsistent stores | VmWorld owns one TxState; snapshots contain only TxRevertible. Audit every constructor/restore. |
| InternalError/FuelM definitions did not compose | Internal fuel exhaustion could disappear at a caller | Runner owns CheckedResult/InternalError; canonical monad/error adapters are in COMPOSITION. Compile the full path before opcode implementation (done in a compiled interface prototype, 2026-09-29; DECISIONS §3). |
| BLS map/cofactor boundary was ambiguous | Applying clearing twice changes EIP-2537 output | mapToCurve is uncleared, mapFp wrappers clear once; add concrete counterexample as a future guard. |
| Storage diff was treated as order-free | Partial trie updates can fail in a different order | Preserve account, storage-address and slot first-write orders, including clear/merge/rollback metadata. Any order erasure needs a proof. |
| Root laws were applied to all accepted witness encodings | No-op delete can change a noncanonical root | Separate canonical mathematical tries from raw accepted witnesses and preserve raw encoding caches. |
| Models omitted full-state code authenticity | The code store can contain arbitrary bytes under a committed hash | Add CodeAuthentic; include both code stores in collision extraction. Structural WF alone is insufficient. |
| Gas-schedule positivity was called termination readiness | Complete calls return gas, with stipend and spill interactions | Prove whole-iteration progress, the structural measure and four fuel guarantees separately. |
| Request wire conversion was called an exact inverse | Accepted type-only blobs are erased on encoding | Value round trip is exact; wire round trip is a stated normalisation. |
| Failure records omitted raw input | Replay could not work from the record alone | Retain raw input and all checked result information. |
| Coverage checker only checked headings/dependency text | Duplicate common types, proof imports and missing arguments escaped checks | Add explicit ownership/import registry and structural proof-argument checks. These still do not verify Lean typing or mathematical truth. |
| Several records had only placeholder declarations | Schema field order/types were left to implementation agents | Add a generated reference field catalogue; fully expand each actual wire record/instance before implementation. |

*(Superseded: D14 (structure and guidelines), D18, D21, D26 and D27 have since been accepted; see `STFSpec/informal/DECISIONS.md`.)* At the time of this review, D14, D18, D21, D26 and D27 retained their recorded statuses, and applying the provisional import/Log placement did not approve those decisions. Newly exposed ambiguities remain proposals/gaps, not silent protocol changes.

## 2. Evidence reproduced for this review

**Probe supersession (2026-11-06).** The observations and reproduction commands below describe `tests-zkevm@v21.0.0` (`e1a316a0`). The maintained `scripts/spec_review.py` follows `reference.toml` (P1). At `tests-zkevm@v21.0.6` (`59c1473d`), it checks rejection of type-only request blobs (`execution_engine/requests.py:203–204`) and list-valued storage leaves (`witness_state.py:127`), and constructs `IncrementalMPT` without the removed `_data` field (`incremental_mpt.py:116–127`). Its other source probes remain. Run it as its docstring specifies, with the frozen EELS interpreter and assertions enabled. The historical acceptance claims below do not apply to those two decoders at this pin.

The checkout was clean at the exact pin. Python dependencies were installed from its unchanged `uv.lock`: ethereum-types 0.4.1, ethereum-rlp 0.1.6, eth-remerkleable 0.1.31, py-ecc 8.0.0, pycryptodome 3.23.0, spec256k1 0.2.3 and cryptography 45.0.7. The run recorded Python 3.12.3 / OpenSSL 3.0.13. These observations describe this review environment, not all possible reference hosts. **Independent re-run (2026-09-28):** [`scripts/spec_review.py`](../../scripts/spec_review.py) was run again against the same clean pin from a fresh `uv sync --frozen --no-dev` environment (identical locked versions) on Python 3.13.7 / OpenSSL 3.0.16. All five checks returned `True`: `double_cofactor_changes_output`, `request_type_only_blob_is_normalized_away`, `insert_before_delete_avoids_stub_collapse`, `noncanonical_noop_delete_changes_root`, `account_root_update_depends_on_prior_lookup`.

[`scripts/spec_review.py`](../../scripts/spec_review.py) verifies the source pin, records dependency/runtime versions and asserts five counterexamples:

1. Clearing `map_to_curve_G1(FQ(0))` twice differs from clearing it once.
2. Execution-request wire `[0x00]` decodes, then re-encodes to an empty sequence.
3. In a partial branch, deleting before inserting fails while inserting before deleting succeeds.
4. Deleting an absent key from an accepted noncanonical leaf changes its root.
5. Updating a witness account has a different root with and without its earlier account lookup.

Reproduce with the pinned checkout's locked Python environment:

```sh
UV_CACHE_DIR=/tmp/stfspec-review-cache uv sync --frozen --no-dev --python /usr/bin/python3
```

Run that setup command in the EELS checkout, then from this repository:

```sh
/path/to/eels/.venv/bin/python scripts/spec_review.py /path/to/eels
uv run --no-project --python 3.12 python scripts/gen_eels_inventory.py /path/to/eels --check
uv run --no-project --python 3.12 python scripts/gen_reference_records.py /path/to/eels --check
```

The fresh inventory comparison covers 717 nonexternal declarations and 304 external-use entries across 74 files. The field catalogue records source order/annotations and inherited bases. It is not a generated Lean implementation or a complete type-mapping proof. The five examples are regression evidence, not a complete conformance run. The fixture archive was not re-executed during this review; its existing verified counts remain in `reference.toml`.

The local validation completed successfully: `check_spec.py` (23 libraries, 717/717 ownership coverage), 16 mutation regression tests in `test_spec_checks.py`, generated-gap freshness, source inventory/record comparison, all five counterexamples, core dependency boundaries, protocol consistency, architecture diagram freshness and `git diff --check`. CI is configured to run the document guards/regressions; this review does not claim a remote CI run or a Lean semantic implementation test.

## 3. Per-module gates

Every row is required before claiming that module's corresponding refinement, in addition to its existing §10 gaps. A gate may be completed incrementally for a precisely bounded public API, with uncompleted operations labelled explicitly.

| Module | Remaining design/proof work |
|---|---|
| EthBase | Q54’s functional Bytes order/export provider, public-only clients and source/compiled ordering cases are supplied by EthBase §3; actual consumer/replacement/C1–C4 costs remain open. EthBase §3 supplies Q51 Hash32 table support and Q84 Address/Bytes32 support. Its scoped Q51 evidence includes an out-of-tree native comparison on authenticated NodeDB inputs. The repository does not commit this comparison. Actual NodeDB construction, adversarial-distribution and allocation costs remain open, as do observation-set construction and ownership, fixed-byte representation and C1–C4. Taylor's positive-denominator totality/two zero-value laws and bounded controls are supplied by EthBase §3/§7; DISC-002 practical feasibility remains open. Enumerate checked integer operations and failure sites; specify Envelope's role. |
| EthHash | Prove padding/round/byte correspondence; fix RIPEMD capability policy (DISC-005); monad-parametric interfaces with `Id` specialisation and lift instances (D5; DECISIONS F1, F15). |
| EthField | The reference-only carrier, basic residue arithmetic, natural powers, canonical sign, checked byte decoding, Q89 exact-width byte encoding, Q86 graph-specified inverse and reference division, their observer laws/delegating instances, eight exact Nat modulus constants and private facade clients and controls are supplied by EthField §§3 and 7. Those sections also supply the raw quadratic carrier, the three componentwise operations and the Q126 direct product with its complete law. EthFieldMathlib §5 supplies the eight modulus primality facts. Certify tower irreducibility; qualify sqrt choices and encoding widths; finish public equations; complete the Montgomery backend's `sub`/`neg` and `W12` laws, observers and inversion (D6). |
| EthCurve | EthCurve §§3–5 and 7 supplies the raw coefficient and point carriers, projective construction, predicates, raw negation and the Q122 raw doubling operation and equation. Q123 supplies raw addition and Q127 supplies raw natural scalar multiplication, each with a complete raw equation. Q124 supplies raw normalization and both complete laws. R6 supplies the raw subgroup test. EthCurve §§5–7 supplies the internal bounded MSM kernel and its two laws. The public `Proj.msm` operations remain planned. R8 supplies the BLS12-381 effective cofactor constants, the internal BLS fixed map data and both private G1 and G2 references (EthCurve §§3–5 and 7). R10 supplies direct secp256k1 recovery with source-ordered rejection. Q128 supplies the literal P-256 curve predicate and raw verifier with ordered diagnostics. EthCurveMathlib §7 proves the supplied-field R4 and R5 group equations and the R6 annihilation equivalence. Prove the concrete field and affine-model handoffs (EthCurve §7). Establish the remaining group formulas. Prove exact SSWU/sign/once-clearing adapters and R10 recovery completeness on the documented recovery-compatible domain. |
| EthPairing | The private BN254 reference predicate and fixed KZG setup bytes are supplied ([EthPairing §3](modules/EthPairing.md#3-eels-source-map)). Prove the BN254 correspondence on admitted inputs. Pin the remaining literal default Miller algorithms, establish concrete bilinearity and nondegeneracy before convention replacement, and separate KZG completeness from binding. |
| EthCodec | EthCodec §§3 and 7 supply Q87 local count recovery and the Q88 raw decoder, exact success law and roundtrip. Instantiate the remaining schemas and prove their typed inverse and strict acceptance laws. Establish source refinement, actual rootable and encodable domains, progressive lengths and host-depth policy. |
| EthState | EthState §3 records the supplied standalone operations. The corresponding laws and controls cover class-free transaction initialization, R24 snapshot and restore, R27 ancestor recording, R22 creation marking, current account reads and predicates, hash-only code reads, original and current storage reads, BAL pre-transaction value reads, transient storage reads and writes, R14 ordered account writes, R15 transaction storage writes, R16 storage clear, R17 account destruction and balance-preserving clear, R18 account modification, R19 Ether transfers and credits, R20 balance and nonce updates, and R21 code installation. The caller, reachable history and whole-State gates remain open. The current optional account action and exactly six ordinary laws are supplied by EthState §3/§7.1, with Monad-only branch actions and Id exact error/whole frames/membership/initial-model guarantees; complete focused controls remain bounded. The mathematical transaction view and sole account observer law are supplied by EthState §3/§7.1/§7.2, with Lean-private exact conversion and complete native/interpreted finite model controls; operational/WF/history and cost gates remain open. EthState §3/§7.1 supplies the bounded optional pre-transaction account read and its six laws, plus the defaulted wrapper and its five laws; the handoff below states the precise scope and remaining gates. EthState §3/§7.2 supplies the mathematical block view and exactly its ordinary apply_extractBlockDiff equation on every raw state/carrier, without class premises. Private complete public-law clients and independent numerical/list interpreted `#guard` controls establish bounded mathematical composition; full WF/history, witness failure/observation agreement and other live gates remain open. Q85 raw extraction and exactly seven complete equations are supplied under EthState §3/§7: direct ordered observers and domain-preserving slot mapping over arbitrary raw inputs. Private public-law clients and complete independent full-output controls do not establish reachable history, full WF or F7. Q51/Q84 supply the canonical Base key dictionaries for the supplied TxObs and BlockState raw Std observation fields; Base support alone supplies no State carrier, tracker, lifecycle or replay-order theorem. The separate bounded four-field TxObs and thirteen-field arbitrary-m BlockState carriers preserve arbitrary whole fields; private complete constructor/reconstruction/update/commutation and full-byte/key controls supply nominal storage only. State §3 separately supplies class-free BlockState.new and only its explicit F20 new_consts public law; whole arbitrary provider retention and all guided defaults are verified owner-privately, with complete finite controls. State §3/§5/§7 also supplies two class-free logical block account/storage read views and exactly their membership iff laws. Private public-law clients and complete independent full-key interpreted `#guard` vectors validate this projection seam without a Set provider, decidability API, raw-set equality or BAL construction. Further consumer-law basis requires a named consumer and separate review. Raw TxState/StateM assembly and exact transformer wiring are supplied separately (EthState §3/§5/§7), with hash-only codeReads and no full-state refinement claim. D23 ownership and monotonicity remain open. Supplied component contracts are owned by EthState §3/§7: Account/emptyAccount, internal WriteOrder, raw MathState observers/structural WF, raw BlockDiff, raw mathematical application, the raw PreState and eight-field TxRevertible carriers, nominal StateError values, Q58 bounded structural preservation and supplied-record ModelsLookups. Arbitrary supplied functions have ordinary record laws without a Monad premise; public-only generic clients and complete guard/native callbacks preserve every input/result/error tag and payload. Coarse WitnessItem/WitnessError and StateError values add no diagnostic/outcome adapter or EELS Protocol-body execution; private StateError structural proofs and complete-payload guard/native cases cover supplied tags and all bytes; carrier equality adds no action-effect interpretation. Source correspondence retains typed finite nonaliasing dictionaries, None/zero defaults, pinned fixed-width/Uint/U256 interpretation and coherent F20 constants, without local hashing. MathState raw equality retains whole optional inner maps and every code hash; structural WF supplies no code authenticity/completeness, and fixed-constants observer equality need not imply raw equality. Raw diff fields and application supply no reachable WF, hash authenticity, history or clear-order guarantee. Define Reachable; discharge account-read/write and balance preconditions at callers; implement/prove model mutation, actual providers and context coherence, StateError operation/adapter semantics and freezing, witness diagnostic refinement, tracker effects/errors, coupled ordered-write/clear/restore/incorporation/extraction and state lifetimes. The EELS default-empty BlockDiff convenience constructor remains deferred. S1/S2 and composed C1/C4 remain open; these contracts supply no whole-State readiness result. |
| EthCommit | The supplied local incremental-root contract is owned by [EthCommit §3/§7.0.9](modules/EthCommit.md#3-eels-source-map); whole root/source/cache refinement remains open. Nominal Enc/Node/Ref and secured/root IncrementalMPT carriers with private full-field/variant/recursive-array clients are supplied (EthCommit §3); complete generic decoding and local laws are supplied separately there; shape/cache admission, exact Node.WF interpretation and remaining partial-trie operations stay open, with no whole gate/readiness closure. Q59 supplies local total pure bare lookup, one selected-slot diagnostic, seven defining laws and private all-bare offset/reference equality with structural proper-child descent. Complete-value clients/source controls retain the valid-selected-access Hash32/source-class/host boundary; whole source/map agreement and guest projection remain open without eager WF/cache admission. Complete whole-source C7–C8 constructor/root and decoder refinement, WitnessError/O4 adapters and W1; compose Q53's supplied generic storage/safety, lawful byte-key, pure unsecured preparation and typed-root laws (EthCommit §3); implement/prove concrete encoding/key bridges and consumer instances with caller F20 coherence, exact source equality/dispatch and schema/assembled Encodable/host premises. Distinguish canonicality from lookup equivalence; compose Q55's supplied generic pre-RLP occurrence acquisition and local raw/inline/error laws with explicit Id-run consumer agreement and cache/whole-source refinement; any B15 memo refinement additionally covers effects/path/first error; specify secure-key collision folding, source history and order-sensitive collapse; validate table and composed resource bounds. |
| EthStateCommit | Total U256 storage encoding, all-value validity/nonempty and wire injectivity are supplied by EthStateCommit §3 independently of supplied-default deletion. Contextual Account encoding, unconditional nonempty and pair binding under both complete assembled Q47 premises are supplied in EthStateCommit §3. SC4 supplies the contextual callback and four raw mathematical root actions in EthStateCommit §3. Prove their source and backend agreement. SC6 and nonzero storage SC10 are supplied locally in EthStateCommit §3, with public bounded typed admission, complete full-value equations and full-parser-first rejection. SC5 and conditional account SC10 are supplied locally in EthStateCommit §3, with caller-owned defaults, unbounded nonce, bounded numerical balance and complete assembled Q47 premises. SC7 code agreement predicates and private raw application preservation are supplied in EthStateCommit §7.3. Finish reachable tracker authenticity, backend code and root agreement, triggered backend/shared error integration and computable collision extraction including full-state code. |
| EthStateFull | EthStateFull §3 supplies the guided carrier, `ofMath`, standalone `setStorage` and certified `applyChanges` with private exact result and preservation laws. The actual diff producer and full-state transition caller still owe certificate transport. EthState and EthStateFull own the raw and proof-taking account setters (§§3–5 and 7). EthStateFull §§3–5 and §7 supply the F21 code insertion operation and complete projection law. The provider and standalone SC4 root are supplied under EthStateFull §§3–5 and 7. Private clients check lookup and code clauses and complete roots and query traces. CodeComplete, reachable progress, source preparation agreement and the backend root clause remain open. |
| EthStateWitness | EthStateWitness §§3–7 supplies the W1 code database, including private ordered-fold, Id authenticity and complete raw lookup laws. The same owner supplies the standalone W5 code read, private W6 preparation with fresh acquisition errors (Q146), and concrete replay through finalization on a supplied eligible order. Compose the backend and bind its provider field to W5. Prove reachable cache history. Establish eager availability and Q55 generic action lifetimes and first failures. Integrate and refine the F6 read memo under the pure provider boundary. For W6 step 3, establish the reached F7 comparison in W8 and the setter error projection to O4 before adopting a production order. |
| EthVmCore | The raw one-field VmWorld and exact VmM StateT-over-ExceptT alias are supplied under EthVmCore §3/§4/§5/§7, with private complete public-facade wiring clients and no class/WF/coherence premises. The functional liftState and its sole ordinary complete literal run equation are supplied separately under EthVmCore §3/§4/§5/§7: Monad only, one action on world.tx, complete success value/transaction retention or complete StateError wrapping, with underlying effects/failures retained in m. Private facade clients cover arbitrary Id values/states/errors, read/replace/read, skipped continuations, complete lawful ordered traces and outer Option failure. Remaining State/source obligations, initialization, trackers/lifetimes and all execution/resource/readiness obligations remain separate. The two nominal OverflowSite/VmFault carriers and private complete facade clients/controls are supplied under EthVmCore §3/§4/§5/§7. EthVmInstructions supplies the Q93 raw fee producers. Other fault producers, execution propagation/outcome adapters, reachability and B14 classification/freezing remain open. The raw ChildSettled predicate and constructive Decidable instance, with private clause/all-frame/decision and conditional public rollback/forfeit clients, are supplied under EthVmCore §3/§5/§7; EthVmCore §7 supplies local `incorporateChild`. Non-top committed-spill preservation through execution, settlement and snapshots, F11 proof production and runner integration remain open. The exact raw eleven-field BlockEnvironment and sixteen-field TransactionEnvironment, private complete facade constructor/projection/type/reconstruction/update clients and full-value controls are supplied under EthVmCore §3/§5/§7; intended history/source coherence, actual assembly/admission/lookup and consumers remain open. The exact two persistent ExtTreeSet aliases and raw nine-field mutable Frame with private complete construction/projection/reconstruction/update/set clients and nontrivial full-field controls are supplied under EthVmCore §3/§5/§7; EthVmRunner §§3 and 7 supply the standalone depth-0 frame in `createEvm`; checked and composed creation, whole source-Evm refinement/control/parent integration, F8 transport/actual producer emission and execution/resource/readiness gates remain open. The exact fifteen-data-field FrameCtx with its sole local literal depth proof and two-field Evm, private complete facade clients and boundary controls are supplied under EthVmCore §3/§5/§7; raw config limits and code/maps remain independent. EthVmInstructions owns the supplied read-only result/signature types. RunnerEnv assembly, checked and composed creation and inheritance, source coherence, world/control/parent integration and F8 transport/actual producer emission remain open. The supplied nominal ExceptionalHalt and raw halt/revert FrameError carriers (private complete-payload clients/guards; producers, gas/settlement and adapters remain open), complete six-field GasMeter and ten all-raw-meter charge/check laws, plus commit/two rollback boundaries and eight laws on their local proof domains, and refund/repay with seven all-raw-meter laws, plus four local transfer operations with eight laws (forfeit only on pending-spill-zero), plus signed refund addition/scalar maximum with four unconditional laws and transaction state-gas usage with one equation on its local baseline-to-grant proof, are owned by EthVmCore §3/§7; partial G1 only. The bounded Stack carrier/seven operations/ten laws (Q82) are additionally supplied under EthVmCore §3/§7; actual handler/frame ownership and composed allocation costs remain open. The pure supplied-address `emitTransferLog` and its two ordinary whole-Frame laws are supplied under EthVmCore §3/§5/§7. Standalone SELFDESTRUCT uses the helper (EthVmInstructions §7), and so does the supplied message-entry preparation (EthVmRunner §7). `processCall` emission and composed context transport remain open. Q83 `SatisfiesM` and `satisfiesM_id_iff` are supplied under EthVmCore §3/§5/§7; generic table and producer adapter construction and composed Runner bridges remain open. EthVmRunner §7 supplies the local Q138 precompile adapter (R-LOOP-3). The shared PrecompileResult/PrecompileFn/MeterOk/PrecompileTable carriers are supplied under EthVmCore §3/§5/§7; installed-table construction, entry proofs and effect and halt-settlement bridges for actual callers remain open. The two scalar immediate decoders and eight ordinary laws are supplied under EthVmCore §3/§7. The standalone bufferRead and its three ordinary bridge/List/size laws are supplied under EthVmCore §3/§7. Q62’s private aligned Memory, exact six-operation API and ten ordinary laws are supplied (EthVmCore §5/§7); actual caller windows/alignment and compiled ownership remain open. The complete raw Log, public empty/leaf/concat rope constructors, two operations and six ordinary laws with private all-tree workstack refinement are supplied under EthVmCore §3/§5/§7; finite C3 traversal/cleanup evidence retains sharing and metric limits, while remaining log producers, runner integration with frame incorporation, receipt integration and general resource bounds remain open. The abstract immutable JumpdestMap, existing two operations and three ordinary all-code/all-Nat lookup equations are supplied under EthVmCore §3/§5/§7; code/map/cache provenance and composed resource costs remain open. EthVmInstructions owns the local JUMP and JUMPI ordering. EthVmCore §§3/5/7 supplies the raw GasCosts record, including the Q135 group, and its two ordinary ext/eta laws. Broader B8 classification, fork initialization and supported consumers remain open. The raw-four StateGasCosts, raw-three VmLimits and complete three-field VmConfig data with six ordinary ext/eta laws are supplied under EthVmCore §3/§5/§7. The same owner supplies the three Q132 state-gas observers and their product laws. EthFork supplies the stored Amsterdam values; effective source binding and configuration/frame consistency remain open. The raw BlockGasCounters carrier and two ordinary ext/eta laws are supplied under EthVmCore §3/§7; full EthBlock.BlockOutput and capacity arithmetic/failures remain separate. EthVmInstructions §7 supplies local CALL and CREATE inheritance. EthVmRunner §§2.2 and 7 supply the standalone top-level FrameCtx construction and policy copying in `createEvm`. F8 Fork→Block→Runner transport, Block/Fork assembly, checked execution and composed child transport remain open (EthVmCore §7/§10). Implement/prove every remaining meter operation, error fields, checked and composed FrameCtx/Evm creation, caller premises and refund sign; align memory allocation with charging and compiled container costs. The two Q95 nominal sites and complete private elimination and distinction controls are supplied. Actual caller bounds remain open under R-EXC-2. |
| EthVmInstructions | RETURN and REVERT supply eight ordered local laws and bounded complete-frame controls (EthVmInstructions §§3/4/7, Q92). MLOAD, MSTORE and MSTORE8 supply seventeen local laws. Standalone TSTORE supplies private ordered action equations and a complete paid-write continuation through the State R23 action (§3/§4/§7). Dispatch, rollback and composed ownership remain open. The 153-member Ops enum, total UInt8 conversions and exactly two ordinary round-trip laws with complete literal byte controls are supplied under EthVmInstructions §3/§5/§7. STOP and its complete run law, plus ADD/SUB/MUL/DIV/SDIV/MOD/SMOD/SIGNEXTEND/ADDMOD/MULMOD/EXP and their sixty-eight local case/accounting/progress laws, are supplied under the same owner. LT/GT/SLT/SGT/EQ and their thirty local laws, and ISZERO and its five local laws, are supplied as described below. AND/OR/XOR/NOT/BYTE/SHL/SHR/SAR/CLZ and their 52 local laws are supplied under the same owner. EthVmInstructions §3/§4/§5/§7 supplies standalone TLOAD, its private local laws and complete bounded controls. POP supplies five local run and accounting laws. JUMPDEST supplies four local laws. JUMP and JUMPI supply twelve local laws. PUSH0–PUSH32 has five local run and accounting laws. Fixed DUP and DUPN supply thirteen local laws. The bounded context-word handlers supply 45 local laws. SWAPN and EXCHANGE supply twelve local laws. BALANCE, EXTCODEHASH, SELFBALANCE and SLOAD supply standalone State-read equations and bounded controls. BLOBHASH and BLOCKHASH supply local lookup equations, with the latter using State R27. CALLDATALOAD supplies exact frame, word and gas equations and bounded source controls. SWAP1–SWAP16 supply five local laws. Standalone GASPRICE and BASEFEE supply their Q93 conversion, action and Id accounting laws. CALLDATASIZE, CODESIZE and RETURNDATASIZE supply the Q94 size words and their run and Id accounting laws. MSIZE uses the same modular conversion and supplies private run and accounting equations, a symbolic word-boundary proof and complete bounded controls under Q130. PC and GAS supply their Q95 action and Id accounting laws. Q134 supplies standalone BLOBBASEFEE, its five ordered stage equations and two Id accounting laws. The opcode table and one-step fetch are supplied (§4). Runner integration and general per-opcode source refinement remain open. The exact raw seven-field CreateRequest and fourteen-field CallRequest and private complete facade clients are supplied under EthVmInstructions §3/§5/§7, with unrestricted independent grants/values/addresses/bytes/flags/output windows and no added admission or public helper laws. The exact six-constructor indexed StepResult and class-free Handler alias, private complete payload/distinction/index/type/boundary clients and exactly the two local strict child proofs are supplied under the same owner. The exact four-field ChildOutcome with its supplied Core ChildSettled frame error.isSome proof and private complete/dependent/boundary/negative elaboration clients is supplied there. The runner must produce the proof at the internal non-top return (F11). The same owner supplies the mutable child frame and immutable CREATE context constructors. CREATE and CREATE2 supply local request production and resume (EthVmInstructions §§3–5 and §7). Q108 supplies the immutable CALL child context and the complete equation with local F8 inheritance. The standalone CALL-family handlers supply their indexed requests and local exits (EthVmInstructions §§3–5 and §7). The pure CALL resume and private local proofs are supplied (EthVmInstructions §§3–5 and 7). Dispatch, F10 proof handoff, child execution, F11 settlement proof production and runner integration remain open. Standalone SELFDESTRUCT supplies the ordered local action, terminal Id funding laws and bounded source controls. Dispatch, composed F8 transport and log discard remain open (EthVmInstructions §§7 and 10). Expand grouped handler claims into guard/effect/error equations and prove per-opcode source refinement; fuel/resource/guest gates remain open. Standalone MCOPY supplies its two-window snapshot, ordered failures, exact Id potential and complete controls. Dispatch, source relation and composed resource bounds remain open. Standalone LOG0 through LOG4 supply ordered action laws, exact Id potential and full frame controls. Dispatch, source relation, rollback and receipt integration remain open. Standalone KECCAK has one ordered query after paid expansion and read, complete digest-word and local Id accounting laws and bounded facade controls. Standalone EXTCODECOPY gives ordered paid State reads, a padded memory write and local Id accounting with bounded facade controls. R-DEL-1 supplies pure EIP-7702 recognition and address extraction, exact byte laws and bounded facade controls. R-DEL-3 supplies the resolver, one generic action law and five local Id laws. Checked runner integration and R-DEL-2 quotation remain open. |
| EthPrecompiles | The address identifiers, the raw KZG versioned hash and standalone SHA256, RIPEMD160, IDENTITY, BLAKE2F, P256VERIFY and ECRECOVER entries are supplied (EthPrecompiles §3). P256VERIFY supplies private payment, exact-width decode, admission, output and lawful-monad meter laws. SHA256, RIPEMD160 and IDENTITY have private payment, denial and complete Id result laws using the Core charge. SHA256 retains its Q46 source domain. RIPEMD160 returns the entire left-padded digest, with the reference host assumption in Q19 and DISC-005. BLAKE2F has four private case equations in size, charge and flag order, with the exact paid meter and the complete 64-byte model result. ECRECOVER supplies private payment, rejection and single-query action equations, exact padded input and output laws, and a Q83 certificate under LawfulMonad. BN254 ECADD and ECMUL use Core payment, padded inputs, the private G1 codec and the Q89 encoder. Their private laws and facade controls cover local halt routing, the exact returned meter and all output bytes (EthPrecompiles §§3–7). BLS12-381 G1ADD and G2ADD supply private length, charge and ordered point-decoder equations, complete outputs and meter controls, and a 188-leaf pinned archive comparison (EthPrecompiles §§3–7). Concrete group transport remains open. The remaining entries, generic certificates, normal forms and table integration are open. Prove the remaining adapter and returned-meter laws, thread pricing config consistently, and verify multi-error priority and all accepted infinity/subgroup cases. The standalone MODEXP entry and private Q135 quote, their local laws and the fixed pricing helpers are supplied (EthPrecompiles §§2.3 and 7). The normal form, installed table and Runner composition remain open. The standalone BLS MSM entries and both complete action equations are supplied in EthPrecompiles §§3–7. Q83 certification and installation remain open. |
| EthVmRunner | The raw FrameResult/TransactionOutput records, proof-taking `FrameResult.toChildOutcome` and private facade clients and controls are supplied (EthVmRunner §3/§4/§5/§7). The supplied internal runPrecompile binds the supplied action once and settles its local halt meter (EthVmRunner §3/§4/§5/§7). The local Q138 precompile adapter supplies lawful erasure and its separate F11 and grant handoffs (EthVmRunner §7). The internal `settleNonTop` produces the adapter argument (F11) locally, and the internal `prepareMessageTransfer` supplies message-entry preparation (EthVmRunner §§3–5 and 7). The private message selector composes preparation with optional-code-address selection and preserves the entry snapshot for ordinary execution (EthVmRunner §§3 and 7). The ordinary loop, source conversions and wiring into the composed call/create runners remain open. The minimal source-free InternalError/CheckedResult/CheckedT control shapes and private complete facade/Id composition clients are supplied (EthVmRunner §3/§5/§7); the class-free RunM alias and Monad-only F14 runVmChecked adapter with its sole ordinary literal bind/pure law are supplied, with private complete facade routing/world/effect/base-failure and nonlawful-map clients; actual caller propagation, execution and guest projection remain open, with F11 producer and G2–G7 proofs still open. The three selectable mathematical budget declarations and their private clients/complete finite interpreted/native controls are supplied in EthVmRunner §3/§5/§7; no default, runner integration or adequacy claim. The nominal three-constructor ExecKind carrier and private exhaustive/disjointness facade clients are also supplied; no Exec relation or choice of its form follows. B11 selects `phiBudget` for configured Amsterdam. Production installation and the tracked proofs remain open. The exact three-field Monad-only raw RunnerEnv carrier and private complete facade construction/projection/reconstruction/update and stored-table-certificate clients are supplied (EthVmRunner §3/§5/§7). The standalone `createEvm` supplies F12 commit, the F8 top-frame copy and complete local preparation controls (EthVmRunner §§3–5 and 7). The internal `prepareTopLevel` supplies R-TOP-1 and the local typed-halt rollback and paid-write result in R-TOP-2 (Q137). The internal `projectTopLevelOutput` supplies the R-TOP-3 refund check and complete projection for a supplied returned frame with a bounded baseline. The private selected message completion transports the opening baseline bound to that projection (EthVmRunner §7). Successful Id checked preparation and reached dispatch bound the opening baseline by the transaction reservoir (EthVmRunner §7). The composed checked caller and its reached preparation assertions remain open. Other dispatch routes, refund reachability after a successful return, actual config/table assembly, composed child transport and `processCall` context-address emission remain open. No new global Step/Exec or gas/fuel premise is introduced. Define Exec/measure and TerminationReady; prove complete call/create progress and all four fuel guarantees; verify every InternalError path; prove the F11 internal settled return and integrate it at continuation. |
| EthBlock | The raw transaction access entry, five Q104 records, two sums and private facade clients are supplied in EthBlock §§3–5 and 7. The complete finite source comparisons cover the five records. R-TX-ENC, R-TX-DEC and R-HASH supply the standalone transaction envelope codecs, seven hash operations and controls (EthBlock §§3–5 and 7). The four-field raw R-BLK carrier and private facade clients are supplied there. The raw block chain and recent hash action are supplied through the Block facade (EthBlock §§3–7). Full-state history maintenance remains open. The raw three-field chain context and its private facade clients are supplied (EthBlock §§3–5 and 7). The R-EB and authenticated-history caller handoffs remain open. Transaction codec caller wiring, block codecs, state-dependent admission and execution remain open. The raw R-RCPT receipt and envelope carriers are supplied under EthBlock §§3–5. Their private facade proofs and interpreted guards cover all fields and both variants. Q99 supplies the forward receipt RLP model, its private whole-model and wire-model clients and bounded complete wire comparisons (EthBlock §§3–5 and 7). EthBlock supplies the standalone receipt envelope encoder and its five complete result cases (§§3–5 and 7). Standalone receipt production is supplied with complete envelope and ordered bloom controls (EthBlock §§3–5 and 7). The standalone produced-receipt inverse and raw rejection controls are supplied (EthBlock §§3–5 and 7). EthBlock §§5 and 7 supply the configured Q144 receipt consumer. The private request stage binds the configured Q144 parser before four checked system calls. The body suffix composes final-index installation, withdrawals, requests and reached BAL validation with supplied producer evidence and runner. The complete caller and remaining receipt consumers are open. The six raw R-BAL records and outer array alias are supplied with private facade clients and complete interpreted controls (EthBlock §§3–5). The six nominal forward RLP models and ordered List encoding controls are supplied there under Q98. The typed hash and its private facade clients and interpreted source controls are supplied in the same sections. EthBlock §§3–5 and 7 supply the Q101 validator, private count and result equations, and complete raw controls at selected positive prices. BAL materialization is supplied (EthBlock §§3–7). Q118 supplies the standalone updater and first-use memos (EthBlock §§2.11 and 3–8). Typed decoding, Block caller composition with the State incorporation stage, access-index accounting, caller proof transport and BAL execution gates remain open. The named Q97 withdrawal byte dictionary and its two ordinary laws are supplied in EthBlock §§3–5. The dense preparation and root consumers remain open. The raw R-BLK Withdrawal carrier and actual certified Q81 SSZ dictionary with private complete facade proofs, support/layout/count clients and interpreted controls are supplied under EthBlock §3/§4/§5/§7; the forward RLP reference instance and private complete model/domain/wire controls are supplied there. The selected EthStateless R2 decoder reads the withdrawal SSZ members. Standalone decoding, withdrawal trie-root laws, processing and Q53 withdrawal root-input composition remain open. EthBlock §§3–5 supplies the nominal twelve-tag HeaderError carrier and local checks. EthBlock §§3–5 and 7 supply the five nominal block error carriers, explicit State and VM adapters, the class-free F14 BlockM alias and private payload and channel checks. Propagation of header and block errors through the public caller and the outcome gates remain open. The raw R-HDR carriers and nine common parent projections, private complete facade clients and finite native/interpreted/source observations are supplied under EthBlock §3/§4/§5/§7; the three forward RLP models with private whole-model/wire/size/domain clients and complete mathematical controls are additionally supplied there. The history observer supplies the latest-history-header hash. EthBlock supplies the typed header readers (Q141), and EthStateless R4 supplies the ordered fallback. The private R-VH `validateHeader` supplies header validation and parent-hash authentication inside private `prepareBlockEntry`. The public block and guest callers remain open. The execution and resource gates also remain open. The raw unrestricted three-Nat BlockParams and TxParams and eight-Address/two-Nat SystemAddrs providers are supplied with private complete facade controls (EthBlock §3); F8 runnerEnv address projection at both actual runner entries, actual consumers and selected Fork configuration remain open. EthBlock §§3–5 and 7 supplies the raw nine-field BlockConfig and exact runner projection with private field, framing and certificate clients. The standalone all-finite `countTokensInData`, `extractDepositData`, `computeRequestsHash` and `logsBloom` operations, whole result/action laws, extraction success-size law, lawful Bloom empty/sequential-append laws, private packed/reference equalities and bounded complete controls are supplied under EthBlock §3/§5/§7. Bloom preserves address-then-topic query order, every duplicate/current answer, the complete 256-byte result and supplied underlying failures/effects; its operation remains plain-Monad, and its laws use lawful sequencing without oracle purity/stability. EthBlock §4 owns the precise independent single-log known-answer provenance repair; no published EIP vector is claimed. Actual receipt/block composition, generic oracle coupling and compiled ownership/C1–C4 remain open. Deposit extraction retains all eleven ordered error identities and complete bytes; fixture literal provenance supplies no fixture/EVM/guest execution claim. The request commitment retains ordered complete inner digests, every empty/duplicate request and exact outer digest bytes; Q46 inner/outer bounds, source host/API/native agreement, streaming/resource and cryptographic binding remain separate. EthBlock supplies the raw `IntrinsicGasCost` carrier, the complete Q111 pricing helper and its Q113 static admission caller (§§3–5 and 7). The Q106 effective gas-price and Q114 base-fee helpers are supplied in the same sections. Inclusion and composed source and resource correspondence remain open. Q125 supplies the named transaction and receipt trie-value dictionaries and their local laws. Prove producer-bound transport, dense Q53 transaction, receipt and withdrawal root-input composition with lawful byte keys and the context empty root, and the remaining source bridges. Implement and prove F20 acquisition/threading and context coherence; expand every record/codec and admission arithmetic failure; prove BAL/index/receipt ordering, unchecked-system fault propagation and backend simulation. |
| EthFork | The five selected schema constants and private complete type/value/formula/size facade controls are supplied under EthFork §3; EthStateless §§3 and 7 supplies the nominal transport and aliases and the selected R2 decoder consumes the selected ID. Guest gates remain open. The five Amsterdam input wire-limit values and private complete facade controls are supplied under EthFork §3; the actual witness and payload schemas consume them, and the input schemas and their Q81 certifications are supplied in EthStateless and EthBlock. Integration with the generic Q88 decoder and the remaining consumer wiring stay open. Complete Amsterdam block parameters (including the two actual private subtraction operands and all five quantity controls) and transaction parameters are supplied with private complete facade controls (EthFork §3); block size/base-fee consumers, division safety and full coherence remain open. Complete stored Amsterdam VM GasCosts/StateGasCosts/VmLimits/VmConfig values and the definitional F8 depth law are supplied with full literal/native/parser controls (EthFork §3). Complete Amsterdam R-F2 systemAddrs data and private full-byte/budget controls are supplied (EthFork §3). Compare remaining parameter tables with source; construct coherent BlockConfig/precompile table, F8 context assembly and actual consumers; specialise behavioural termination proof; verify previous-header compatibility. |
| EthStateless | The exact three-field raw StatelessInput, private arbitrary whole-field clients and complete nested finite controls are supplied under EthStateless §3–§7; the actual input dictionary and three Q81 certificates, private count/support/layout clients and complete 48-input/385957-byte mathematical controls are supplied there; the co-located private generic size foundation and 30-case/183-byte controls, actual raw request-size formulas, operation-local encoded-size laws, fixed classifications and inherited child/member support are supplied in EthStateless §3/§4/§7, with raw count/leaf bounds, operation-local encoded forms, actual input-to-request support and the strict later witness-start bound; the selected R2 input decoder supplies the prefix diagnostics and exact canonicality in both directions (EthStateless §§3, 4 and 7). EthStateless §§3–4 and 7 supplies the private R3–R5 byte entry. The raw-value R3 interface and O2, integration of the generic Codec decoder, and whole-guest, security and resource obligations remain open (§10). Four complete SSZ controls compare the R2 decoder and R7 guard with the pinned source, including every transaction wire and requested hash in order (EthStateless §4). The exact nineteen-field ExecutionPayload and four-field NewPayloadRequest raw carriers, actual Payload/NewPayloadRequest Q81 dictionaries with three certificates each, and private complete count/support/layout clients and whole mathematical wire controls are supplied under EthStateless §3/§4/§5/§7. The five nominal raw request-item carriers and private complete facade clients/controls are supplied under EthStateless §3/§4/§5/§7; the five actual Q81 dictionaries and fifteen certificates, with private actual Serializable/CountRecoverable/full-wire clients and complete finite controls, are supplied there. The raw five-array ExecutionRequests aggregate and its private complete clients/controls are also supplied there; its actual Q81 dictionary/three certificates and private CountRecoverable/Serializable/full-wire clients with complete 80-input/150780-byte mathematical controls are supplied there. Standalone decoding, the raw-value R3 interface, source-host agreement and whole-guest composition remain open (§10). The complete historical ProtocolFork carrier and forward UInt8 tag observer, with private complete facade proofs/guards, are supplied under EthStateless §3/§4/§7; the five selected declarations are supplied via the private bounded F8 transport and four owner aliases, with private all-supported coherence and complete facade controls. Standalone decoding, the raw-value R3 interface and guest/resource gates remain open (§10). The raw ExecutionWitness carrier and private complete facade clients/controls are supplied under EthStateless §3/§4/§7; the five transparent wire-limit aliases are supplied under F8 (EthStateless §3/§5), while the actual witness dictionary and its three Q81 certificates are supplied under EthStateless §3/§5/§7 with complete private controls in §4. General source support correspondence, backing and host premises, generic decoder integration and guest readiness remain open. The concrete output slice is supplied under EthStateless §3/§4/§7; EthConformance §7 supplies the host decoder inverse. Whole-guest encoding composition remains open. Prove F20 threading from the prepared witness through the backend and later guest stages, and establish context coherence. Complete whole-guest phase-to-outcome projection and the remaining input-to-context well-formedness proofs. Typecheck the remaining subtype, header and request adapters, compose the supplied exact output encoding with actual guest outcomes and prove O2 unreachable on decoded values. |
| EthConformance | Guest-record extraction from both fixture formats and the host output decoder are supplied (EthConformance §3). The output clause of L-host-inverse is supplied, and a private proof gives exact re-encoding of accepted output wires (§7). Co-ordinate closing X1 in the failure ledger (maintained outside this repository); implement exact label/replay handling, locked environment and dependent-transition policy. |
| EthFieldMathlib | EthFieldMathlib §5 supplies the eight modulus primality facts. Build public-operation bridges without circular typeclass premises and prove tower irreducibility and square-root laws. |
| EthCurveMathlib | The supplied-field point interpretation, negation, doubling, addition and natural scalar multiplication equations, and raw subgroup test equivalence are proved under the premises in EthCurveMathlib §§5 and 7. Prove the concrete field handoffs, remaining valid-point operation bridges, group/subgroup orders, exact map/decompression and qualified ECDSA laws. |
| EthPairingMathlib | Private conditional convention independence and the honest-opening model equation are supplied (EthPairingMathlib §7). Establish the concrete pairing laws, group and setup premises, and executable-to-model agreement on admitted inputs. |
| EthPrecompilesMathlib | Both standalone BLS MSM complete action equations are supplied (§§5–7). Q83 certification and installed-table composition remain separate. |
| EthSecurity | Consume bounded local ToVCVio RLP/reference laws without inferring whole-map binding; establish nonvacuous directional simulation, whole-trie extractors, oracle closure and budgets; keep chain anchoring and cryptographic security assumptions explicit. |
| ToVCVio | Certified RLP facade, child-reference threshold/effect laws, explicit query-morphism transport, local same-h raw-pair extraction and same-query InternalNode adapter are supplied (own guidance §7). Faithful Patricia shell/assembly/preimage injection, separate finite resolved canonical shape facts and a pure nonempty safe prepared-image bridge are supplied (own guidance §§5/7); total finite resolved lookup, packed/List join equality and one-step prefix lookup/canonical preservation and complete-key support for actual canonical trees/two distinct keys for canonical branches are also supplied, together with canonical resolved-tree observational extensionality under both actual canonicality premises and all-finite full-value/byte observations; ordinary Prop finite resolved-map existence for actual maps satisfying `NonemptyValues`, including the empty map, with complete optional bytes at every finite key is supplied by a private executable reference constructor (own guidance §§4/5/7); conditional structural node/reference Prop derivations also supply admissibility, exact presence occupancy and canonical-to-local-shell laws under the complete present-shell certificate and fixed pure-h premises (own guidance §§5/7); top Fits remains separate from bare node derivation, while logical C/D width and exact inhabitation support is supplied by PatriciaRlpDomain (Q56; own guidance §§5/7). All complete domain/action premises remain explicit. Installed VCV-io pin/QueryHom adapter/import audit, a public resolved-map uniqueness corollary, executable C7/C6 reference/effect realization, C8 hashing/source agreement, recursive binding, witness agreement, whole-kernel coupling and consumer/cost gates remain open. |

The Q60 direct insertion slice is supplied locally: update and exactly the approved
update_branch_oob law under plain Monad/KeccakQuery, with private proper-child
totality and ordinary all-input offset/List CPS equality.
[EthCommit §3](modules/EthCommit.md#3-eels-source-map) owns its complete-field,
query-answer, failure, nonlawful-monad, parser and conditional pinned-source
controls, including the source cache/embedding premises and history boundaries.
All helper/reference/test support remains private. Direct empty values remain
insertions. Deletion and its two equations are supplied separately below;
Encoded mptSet and its remaining equation are supplied separately below.

The Q60 direct deletion slice is supplied locally, owned by
[EthCommit C19/C24/C25/§§3/4/5/7.0.10/10](modules/EthCommit.md#3-eels-source-map):
total delete and both approved bare root equations, private source-control metadata,
strict visited/no-op completion and independent List-wire/continuation/set versus
bounded packed-offset whole CPS action equality under plain Monad. Proper-child
totality includes empty extensions; structural or allocation equality does not
implement source changedness. Public-law clients and complete deletion controls
are supplied; EthCommit §3 owns the deletion-family 01–32 map and distinguishes copied
regression expectations, independent literals and source/Lean-only cases. EthCommit §3
owns the frozen typed catalog/premises, strict normal/-O parser controls, actual
source/runtime identity preflight and completed finite original observations.
The local observed-clean source guard, consulted embedding/cache, complete
Encodable/class/Id/host premises and boundary/materialization stages remain
explicit. Source mutable history, witness/partial state and generic coupling,
frontend/map/root/WF/security/W1/S2/R2/O12/C1–C4/EEST/guest gates remain open.

EthCommit §3 supplies local reached mkBranch, its occupancy/collapseIndex emission,
private all-input ordinary List/wire literal action equality under plain Monad and
complete-field public-import/generic/source/parser controls. All support remains
private. Declaration/strict reason 12 parser controls retain old tags/full Nat fields;
decoder and lookup never emit collapseIndex. Source comparison retains the exact
clean/cache/consulted-embedding/retained-parent premises owned by EthCommit §3.
Direct deletion dispatch, its no-change handling, proper-child descent and both
bare root equations are supplied above. The encoded frontend worker and its secure-key/empty dispatch equation are
supplied separately below. Whole mutation change/cache/source
realization remains open. No broader gate or readiness closes.

The Q60 encoded setter supplies `mptSet` and `mptSet_emptyEncoding` under
plain Monad/KeccakQuery. Private proofs compare the whole action with a copying
List reference for arbitrary provider actions and retain its bind/pure/map syntax.
[EthCommit §3](modules/EthCommit.md#3-eels-source-map) records the complete controls,
strict parser, current pinned comparison and its premises. The driver records the
source frontend, cache, witness and partial mutation details alongside the nominal
secured/root comparison. Whole mutation and source composition remain open.

Q64's local call/init-code pricing slice is supplied by
[EthVmCore §3/§5/§7](modules/EthVmCore.md#3-eels-source-map): two VmConfig-first
pure helpers, the complete cost/subCall result and six discharged ordinary laws.
Private public-law clients derive complete checked-charge/error, affordability,
read-set, init rounding and explicitly financed local-potential consequences.
Core §3 owns the thirty-two literal controls, complete charge witnesses and strict
reader scope, and identifies the dated external interpreted/native/twenty-five
original comparisons and their source/default/host premises.
Relevant-price congruence supplies no global WF or whole payment/settlement/G2
claim. Actual caller/coherence/composition, compiled/resource and whole VM/guest
gates remain open.

The separate private CALL preflight numeric composition is owned by
[EthVmCore §3/§4/§7/§10](modules/EthVmCore.md#private-call-preflight-numeric-composition).
It composes exact successful overhead/optional-state/current-budget forwarding
charges, reservoir drain, full grant return and optional credit through public
laws. The identity returned.phi+E=initial.phi+t needs local t+1≤E for strict
progress or t≤E for nonincrease; complete field observations and finite controls
retain old spills and signed refund. Source ZERO coherence, actual handler/access/
failure/effect order, cfg/grant identity, child execution and return bounds, and
checked top-level integration with incorporation and settlement remain open.
The raw frame entry supplies explicit-budget recursion. The G2–G7 gates remain open.

That owner also supplies private clients for arbitrary supplied execution g and
reservoir R after the actual drain. They prove returned.phi+E+cost=initial.phi+g
and strict progress iff g+1≤E+cost. Only g≤subCall is needed for the worst-case
stipend bound and the same financed consequences. Phi excludes reservoir, baseline
and refund, so no reservoir bound is used. Complete whole-field equations and
fifty-five six-stage/six-field successes plus two shortages retain the actual
numeric operations and pre-target mathematical expectations. A supplied child-phi
bound implies its execution bound locally. The arbitrary-Frame ChildSettled
countermodel shows that settlement alone provides neither bound. Actual child and
handler effects, returned-phi preservation, successful-child credit bookkeeping,
settlement proof production (F11), source/default/host agreement, B11 production integration, D5, S2, G2–G7,
resources, security and guest integration remain open, with no readiness increase.

Q65's local allocation slice is supplied by
[EthVmCore §3/§5/§7](modules/EthVmCore.md#3-eels-source-map): unrestricted raw
execution/reservoir carrier, VmConfig-first helper with exactly two local bounds,
and four discharged ordinary laws. Nine private clients consume public allocation,
record/config and meter laws throughout. EthVmCore §3 owns 36 complete interpreted/
native groups, strict normal/`-O` parser controls, 14 whole successful original
comparisons and three source-only typed underflows. Full declaration types/proof
values/privacy/generated raw-record and script support/axiom closure were audited;
no public conformance helper was added. Local constructed entry/charge facts prove
no actual Runner reachability, admission/allocation cap consistency, settlement,
transaction conservation, resource or whole G1/G2–G7 result. Q66 is unchanged.

Q66's local settlement slice is supplied by
[EthVmCore §3/§5/§7](modules/EthVmCore.md#3-eels-source-map): unrestricted raw
four-Nat result, U256 refund, signed state usage, exactly three local bounds and
five discharged ordinary laws. Private clients derive sender ranges/conservation,
independent dimensions/read sets/state erasure/floor branches, and conditional
entry-meter and allocation-cap composition through public equations. Core §3 owns
the complete 44 helper/six raw interpreted/native controls, strict parser scope and
44 authenticated whole successful original comparisons plus eight source-only
typed arithmetic failures.
Actual caller bounds/refund range and cast ordering, provider/fee effects, whole
G1/G2–G7, compiled/resource and VM/guest/readiness gates remain open.

The supplied Runner entry-kind carrier is project vocabulary, with no original
EELS enum or source call. [EthVmRunner §3/§5/§7](modules/EthVmRunner.md#3-eels-source-map)
owns its exact inventory and private exhaustive/dependent elimination, three branch
equations and six ordered disjointness clients. This closes only the nominal tag
slice. The `Exec` relation, the D13 and F11 proofs, and the G2–G7 gates remain open.

EthVmCore §3/§5/§7 owns the supplied raw immutable FrameCtx and assembled Evm
view of EELS `src/ethereum/forks/amsterdam/vm/__init__.py:147–185`: exactly fifteen
data fields plus the sole local depth proof, and exactly two Evm fields. The
existing Limits literal admits depths 0 through 1024 independently of raw config
limits. Private complete facade constructor/projection/type/reconstruction and
independent-update clients retain every whole provider input; three complete
boundary controls, public map observations and byte/address guards are supplied.
Source evidence is the static 13-context/9-frame/4-control partition; config and
systemAddress are supplied policy fields. No source runtime or whole-Evm execution
comparison is claimed. EthVmInstructions §3/§5/§7 owns the supplied read-only
Handler/StepResult signatures and local CALL and CREATE contexts. EthVmRunner §§2.2
and 7 supply the standalone depth-0 context in `createEvm`. RunnerEnv assembly,
composed inheritance, source/config/history/code coherence,
world/control/parent integration,
F8 address transport/actual producer emission, F20 lifetime, the F11 producer proof, gas/fuel/resources and
VM/guest/EEST/readiness remain open.

EthVmCore §3/§5/§7 owns the supplied raw eleven-field BlockEnvironment and
sixteen-field TransactionEnvironment from EELS
`src/ethereum/forks/amsterdam/vm/__init__.py:44–61,119–142`. Private complete
constructor/projection/type/reconstruction/update clients and full-value controls
retain independent quantities/address roles, ordered duplicates, complete
six-component authorizations, persistent sets and Option distinctions. Raw 257
history and noncanonical parity are carrier controls only. No new defaults,
instances, proof fields, public laws or admission/WF predicate are supplied;
oldest-first/at-most-256 history belongs to intended construction/source
correspondence. Actual frame/world construction, history lookup/admission,
capacity/intrinsic/settlement consumers, F8 transport, F20 lifetime, the F11 producer proof,
gas/fuel/resources and VM/guest/EEST/readiness remain separate obligations.

EthState §3/§4/§5/§7 owns the supplied raw eight-field TxRevertible carrier,
following D22/D23/B1 without extra fields, authored public laws, instances or
operations. Private facade clients check its exact constructor type, complete
projections/reconstruction and eight independent updates for arbitrary inputs.
Ordinary kernel controls retain all complete fields, raw malformed/sparse order
indexes, tombstones, zero/empty inners, arbitrary complete bytecode, independent
clears/transient keys and retained parent/siblings. These are carrier controls,
with no source runtime, snapshot/restore or tracker evidence. Its §10 retains
order/value coupling, lifetime/Reachable/AccountWritesLookedUp and error/provider
obligations, S1/S2/W1, F6 refinement, F7, the F11 producer proof and C1–C4. No whole-State claim changes.

EthState §3/§4/§5/§7 owns the supplied raw three-field TxState and exact StateM
transformer alias. Private facade clients check exact arities, complete arbitrary
BlockState/TxRevertible/TxObs retention, reconstruction and independent replacements,
including a contravariant type constructor without Monad. Whole alias/run types
and underlying supplied actions need no classes; Id pure/put/get/error clients
check complete returned values/states and exact StateError/WitnessError payloads
after a put. Failure returns no transaction state. This is nominal assembly and
ordinary transformer wiring, with no authored public law, initialization, tracker
algorithm, source runtime or underlying-effect rollback claim. The providers use
hash-only codeReads; full-state refinement is not supplied. EthState §10 keeps
caller initialization and context coherence, tracker and observation lifetimes,
errors and freezing, and all live integration, resource and readiness gates open.

EthState §3/§4/§5/§7.1 separately supplies getPreStateAccountOptional, the first
Monad-only StateM action, with exact block/missing equations and Id error,
whole-field framing, semantic membership and conditional block-view model laws.
Private facade clients consume only public laws. Complete native/interpreted
66-case controls exercise block tombstones/replacement, provider absence/empty/full
and exact typed errors, ignored transaction writes, repeated changing answers,
actual sequential failure short circuit and unbounded nonces. The strict reader
compares all retained nonfunction fields and full values against independent frozen
integer/list expectations. Authenticated pinned-source normal/-O probes use actual
source carriers; exceptions are probe instrumentation and failed source read sets
are separate from Lean's absent failed state. The hash-only code-set fixture
segments retain complete values, without a full-state projection claim. Other tracker operations,
provider/full-model/progress, split invisibility, lifetimes, S1/S2/W1, F7, B14 and
C1–C4/resource/guest readiness remain open.

EthState §3/§4/§5/§7.1 also supplies getPreStateAccount and exactly five wrapper
laws: literal arbitrary-Monad action, Id exact provider error, whole-field framing,
semantic membership and the existing conditional block-view model with absence
defaulted from retained constants. Its separate native/interpreted producer checks
81 complete observations against independent expectations. The actual pinned wrapper
is compared normally and with -O on 66 coherent inputs; 15 unrestricted raw-constant
cases have no source-equivalence claim. The original optional producer/checks remain
separate. This bounded wrapper changes no whole-State readiness gate.

EthState §3/§7.1 supplies `accountExists` over the current optional action.
The private Id result proof maps presence while retaining the complete
state or error. The conditional model proof composes the optional account
law. Ten paired controls exercise repeated reads and compare outcomes
and provider calls with the pinned source in both Python modes (EthState §4).

The current account emptiness and liveness wrappers use the existing optional
lookup and its retained F20 constants. EthState §3/§4/§7.1 owns the private
action, error, frame and transaction-view controls. The whole-State gates
remain open.

EthVmRunner §3/§5/§7 owns the supplied source-free checked control carriers:
exactly InternalError.fuelExhausted with full Nat depth, CheckedResult and CheckedT
with Type-level domains and no Monad/hash/lawful premise. Private facade clients
check complete payloads, exact alias unfoldings, actual `.run.run` order and whole
base action preservation; local Id binds distinguish the two failure channels and
success. No EELS runtime operation corresponds to these carriers. No authored public
law, default or instance package is supplied for those carriers. The same owner
supplies class-free RunM and the Monad-only F14 runVmChecked adapter, with the
sole ordinary complete literal bind/pure equation runVmChecked_eq. Private facade
clients cover complete Id routing/world retention and erasure, lawful ordered base
effects, unchanged base failure/absence and a nonlawful map counterexample. No
EELS function corresponds to this project adapter. Actual caller
propagation, execution and G2–G7 remain open. F11 carries the child settlement
proof at the internal return (EthVmRunner §7).

EthVmCore supplies the Q121 fault constructor and complete nominal
controls. EthBlock §4 checks its current checked adapter routing.
`SetDelegationControls.lean` checks direct raw creation entries with
empty and nonempty lists. `CreateEvmControls.lean` checks the
empty-list bypass and the reached outer fault within the F12
entry-meter domain, and private laws in `CreateEvm.lean` state both
results (EthVmRunner §§4 and 7). Check the normal and optimized
assertion behavior at the pinned source. The actual decoded caller
projection and checked fault forwarding remain open (EthVmRunner
§§2.3 and 7, EthBlock §7).

EthVmRunner §3/§5/§7 owns the supplied source-free raw RunnerEnv carrier:
exactly complete Core PrecompileTable, complete VmConfig and Base Address, in
that order under Monad alone. Private facade clients check exact signatures,
whole construction/reconstruction and every whole-field update, actual stored
lookup-domain and certified-action witnesses, and local Id/nonliteral-address/
raw-policy controls. No authored public law/factory, selected installed table,
coherence predicate or runtime assembly is added. EthVmRunner §7 gives frame copying through `createEvm`. Actual Block/Fork
assembly, composed child inheritance, emission, wiring the local Q138 precompile
adapter (EthVmRunner R-LOOP-3 and §7) into the checked caller, settlement, the
F11 producer proof, D5 coupling and fuel/resource/VM/guest readiness remain open.

EthVmCore §3/§5/§7 supplies the four source-free shared precompile declarations:
exact result constructors, function alias, transparent MeterOk and ordered
four-field Monad-only table carrier, reusing Q83 unchanged. Private facade clients
check complete payloads, all six meter dimensions, arbitrary output/unconstrained
halts, exact table construction/projection/reconstruction, generic proof fields
and local empty/Id-singleton inhabitants. These Core declarations do not supply
an actual installed table, source or normal-form proofs for its entries, generic
producer adapter laws or an arbitrary-monad observer. EthVmRunner §7 owns the
separate local Q138 precompile adapter and private message selection laws. Full
caller effects, dispatch, settlement, the F11 producer proof, D5 coupling and
fuel/resource/VM/guest readiness remain open.

EthVmCore §3/§5/§7 owns the supplied raw mutable Frame partition of EELS
`src/ethereum/forks/amsterdam/vm/__init__.py:147–185`: exactly two ExtTreeSet
aliases and nine independent fields, without extra admission/proof fields,
defaults, instances or manually authored public laws. Private complete constructor,
reconstruction and nine-update clients use public record reduction; set clients
use Std/Base public laws. Nontrivial controls retain all provider values, six meter
fields including negative refund, huge independent Nat pc, distinct sets and full
duplicate logs. This is bounded carrier evidence only. EthVmRunner §§3 and 7 supply the
standalone depth-0 frame in `createEvm`; checked and composed creation, context
integration, control outcomes, parent recursion, F8 transport/actual producer emission
and whole VM/guest/EEST/resource/readiness remain separate obligations.

EthVmCore §3/§5/§7 supplies the pure supplied-address `emitTransferLog` helper
and exactly two ordinary whole-Frame laws. Private public-facade clients derive
chronology and each unchanged field and prove the exact padding bridge. Complete
guards and the finite interpreted source binding (out of tree: its inputs are not
committed, so it cannot be reproduced from this repository) retain the explicit
Stack reversal and three finite-membership adapters, including the SOURCE
preparation/literal-order limitations recorded by that owner. Actual producers,
context/transport/value assembly, F20 lifetime, the F11 producer proof, D5 coupling, fuel and cost gates remain
open.

EthVmInstructions §§3–7 owns the `Ops` interface, round-trip laws and opcode
assignment checks. Its §4 records the complete literal controls, pinned EELS
enum checks and native decoder comparison. DEBT-OPS-DECODE records the compiled
decoder replacement. The 153-case handler selection and one-step fetch are
supplied. Their controls and local action equations are in EthVmInstructions
§§4 and 7. Runner integration, fuel, resource and guest obligations remain open.

EthVmInstructions §3/§4/§5/§7 owns the supplied STOP handler, its complete
ordinary transformer equation under Monad alone, private generic/Id law clients,
complete native/interpreted frame controls and bounded direct-source comparison.
The source-entry output/error boundary and field relations remain explicit;
whole source-model, reachable-entry, trace, runner integration and composed gates stay
open. This slice supplies no generic effect interpretation of underlying pure.

EthVmInstructions §§3/4/5/7 owns the supplied RETURN and REVERT
handlers, their eight complete Monad-only run equations and their
raw and pinned-source comparisons. MP7 and MP8 supply local
proofs for the paid expanded read. The output is independent of
frame return data. The actual Runner settlement, dispatch, trace
projection and composed ownership and resource gates remain open.

EthVmInstructions §3/§4/§5/§7 owns the supplied ADD/SUB/MUL/DIV/SDIV/MOD/SMOD/SIGNEXTEND handlers, thirty-two
complete Monad-only ordered case laws and sixteen actual Id accounting/conditional
progress laws. Residual failure frames retain preceding pops; success proves push
availability using public Stack laws and charges only the independent selected
raw Nat price. Generic equations retain literal underlying pure; Id phi loss is
exactly that price and strict progress requires only 1≤price. Complete native and
interpreted observations, strict parsers and bounded original-source price-3 ADD/SUB and price-5 MUL/DIV/SDIV/MOD/SMOD/SIGNEXTEND
controls retain these local boundaries. Source trace, runner integration, settlement,
whole source-world/reachability, fuel/resources and guest remain open.

EthVmInstructions §3/§4/§5/§7 also owns ADDMOD/MULMOD and their fourteen
ordinary local laws: five complete generic run cases and two actual Id
accounting/progress laws per handler. All three preceding pops survive OOG;
third-pop underflow precedes charging. The selected raw Nat fields remain
independent, zero modulus still charges, and the public Base models retain
unbounded intermediates. The 216 appended complete controls preserve the existing
627-case prefix; authenticated normal/-O source runs add 160 price-8 calls after
the existing 539-call prefix. These are local handler-body boundaries with the
same open composed obligations as the preceding arithmetic slice.

EthVmInstructions §3/§4/§7 also supplies EXP and exactly six ordinary local
laws. The four complete Monad-only equations retain ordered partial failures,
actual pop/push witnesses and the complete supplied world under literal pure.
Actual-Id accounting binds the exponent to the actual stack model and charges
the independent raw base plus per-byte price times its rounded-up byte count;
strict progress requires only positivity of that complete charge. The 414
appended native/interpreted controls retain the old 843-case prefix; authenticated
normal/-O source comparisons append 265 raw-pair-10/50 calls to the old 699.
These local handler results leave whole source-world, trace/reachability,
runner integration, settlement, G2–G7, replacement, C1–C4, EEST/guest and readiness
gates open. EthVmInstructions owns the exact statements and bounded controls.

EthVmInstructions §§3/4/5/7 supplies LT/GT/SLT/SGT/EQ and thirty ordinary
local laws. Each handler splits the local run into first-pop underflow,
second-pop underflow, gas denial and success, retaining the complete supplied
world. Id accounting uses each opcode's selected price. Strict progress
requires that price to be positive. This supplies the local comparison cases
for G2. The source rows record the direct frame boundary and the handoff to
`process_call` under O8. Dispatch, settlement and composed G2 remain open.

EthVmInstructions §§3/4/5/7 also supplies ISZERO and five ordinary local laws.
Use the complete ordered run equations and the exact Id potential equation.
Strict progress needs a positive selected price. This establishes the local
continuing-handler case for G2. See EthVmInstructions §10 for the outstanding
source and composition obligations.

EthVmInstructions §§3/4/5/7 supplies AND/OR/XOR/NOT/BYTE/SHL/SHR/SAR/CLZ and 52 ordinary
local laws. The run laws give the ordered failures and successful frame updates,
with complete world retention. The Id laws give exact raw-price accounting
and the local G2 progress cases at positive prices. Use the source rows for
the frame boundary and the handoff to `process_call` under O8. Dispatch,
settlement and composed G2 remain open.

EthVmInstructions §§3/4/5/7 supplies the standalone CALLDATACOPY and CODECOPY
handlers with complete pop-prefix and paid-memory laws. The single charge
includes the selected base, the copy-word term and the destination quote.
The local byte-list model includes full source padding and the actual
empty memory identity. Dispatch and composed progress remain open.

EthVmInstructions §§3/4/5/7 supplies standalone RETURNDATACOPY. The local
run laws distinguish denial from the paid bounds halt, and the Id laws
give the positive-price continuing case for G2. See EthVmInstructions §10
for the source and composition obligations.

The private certified SELFDESTRUCT result in EthVmRunner §7 carries a bound
on the terminal gas potential. Only the transfer of this bound to the raw
handler's result is proved, at `Id`, and the fetched certificate drops it.
For the SSTORE, MLOAD, MSTORE, MSTORE8 and SELFDESTRUCT fetches, the
fallback agreement and the complete runner G2 proof remain open.

The private LOG scheduler certificate in EthVmRunner §7 uses the
instruction's internal result proof. All five topic counts erase to the
complete raw handler action. The supplied fallback still covers the
other recognized opcodes outside the accumulated selection. Complete
fork dispatch, its reached G2 proof and the caller binding remain open.

EthVmInstructions §§3/4/5/7 supplies MLOAD, MSTORE and MSTORE8 and seventeen
ordinary local laws. Run equations retain all reached pops and the complete
world, with paid memory witnesses and the exact PC. The Id equations give the
local G2 accounting and strict progress at a positive selected charge. The
standalone controls exercise the Q62 and Q63 window handoff through the
public facade. See EthVmInstructions §10 for the remaining composition gates.

EthVmInstructions §§3/4/5/7 supplies standalone KECCAK. The ordered local
equations reach one `KeccakQuery` bind only after payment and an exact
memory read. The complete answer is pushed and the Id debit gives strict
local G2 progress at a positive selected charge. Recorded, concrete and
native controls exercise this boundary. Generic oracle coupling, dispatch
and composed G2/resource claims remain open.

EthVmInstructions §§3/4/5/7 supplies BALANCE and nine local laws. A cold
denial retains the warmth insertion and both denial paths bypass State.
The paid path uses the actual defaulted account lookup and preserves the
nominal provider fault. The continuation laws state the exact State
observation and reuse its existing model hypotheses. The source and native
controls bound that evidence to the standalone handler. Dispatch, trace,
reachable State and composed resource and guest gates remain open.

EthVmInstructions §§3/4/5/7 supplies EXTCODEHASH with private exact
run and observation laws. The paid account lookup uses the retained
F20 constants for the empty-account comparison. The result takes
the stored hash directly when the comparison fails. The whole
State result retains existing code observations. Dispatch, source
trace and composed State and fuel gates remain open.

EthVmInstructions §§3/4/5/7 supplies standalone EXTCODECOPY. Its
private equations give ordered pop and charge boundaries, expansion before
the two State reads, exact success bytes and nominal State faults. The Id
equation gives exact potential debit and strict local G2 progress at a
positive selected price. Bounded source and native controls exercise that
handoff. The private EthVmRunner §7 selector adds EXTCODECOPY and erases
to the complete raw action. Composed resource and trace gates remain open.

EthVmInstructions §§3/4/5/7 supplies R-DEL-1 designator recognition,
address extraction and both length constants. The complete byte laws give
the exact length, prefix and suffix used at the caller handoff. The
standalone controls check the two constants and compare both observers on
the public facade. The native controls check bounded work on rejections.
Sender-check integration remains open.

EthVmInstructions §§3–5 and §7 supply the R-DEL-3 resolver from EELS
`src/ethereum/forks/amsterdam/vm/eoa_delegation.py:84–109`. The generic law
orders both lifted reads. The five Id laws give State-fault routing, the
ordinary result, gas denial with the reached world, and paid warmth and
execution-gas accounting. `DelegationResolutionControls.lean` checks
raw precedence, distinct provider effects, and the complete meter and
returned warmth. Bounded direct-source comparisons exercise both pinned
Python modes and both Lean modes. The supplied `createEvm` calls the resolver
and loads the reached code (EthVmRunner §7). The checked runner composition
and R-DEL-2 quotation remain open.

EthVmInstructions §§3/4/5/7 supplies SELFBALANCE with private run equations
for denial, paid lookup, nominal State failure, paid overflow and success.
The overflow frame retains the paid meter and the read transaction.
The local Id continuation equation gives the selected-price potential debit.
Dispatch, interpreter traces and broader State and fuel obligations remain open.

EthVmInstructions §3/§4/§5/§7 supplies standalone SLOAD. The private laws
cover underflow, warm and cold denial, the actual paid R11 read, the typed
State fault and the complete continuation with potential accounting. Source
agreement uses the pinned prices and related entry fields. Dispatch,
interpreter trace refinement and the composed gates remain open.

EthVmInstructions §§3–5 and 7 supply the Q102 SSTORE charge
calculation and standalone handler. The state debit and optional credit
use the Q132 storage-set observer. Private equations cover the exact
early frames, sentry ordering, both payments and the lifted R12, R11 and
guarded R15 actions. The 54 pinned meter cases and the boundary controls
exercise the public facade (§4). Dispatch, R15 reachability, O13 and
G2–G7 remain open.

EthVmInstructions §3/§4/§5/§7 supplies standalone BLOBHASH. Its private
laws cover ordered pop and charge, exact whole-frame and world results,
all 32 bytes of the selected hash, and zero outside the ordered array.
The actual Id charge accounts for local potential loss. Dispatch,
trace refinement and composed execution remain open.

EthVmInstructions §3/§4/§5/§7 supplies standalone BLOCKHASH. The private proofs
cover exact age and array selection, typed missing-ancestor faults, and the
lifted R27 action. Interpreted, compiled and pinned Python controls exercise
the local operation with raw contexts. An actual State R24 restore preserves
the recorded cursor. Dispatch, guest propagation under O13 and composed G2
remain open.

EthVmInstructions §3/§4/§5/§7 supplies standalone CALLDATALOAD. Its private
equations give the full-offset padded word, the ordered failure frames,
whole-world retention and the configured gas charge. Interpreted, compiled
and pinned Python controls exercise the local operation. Dispatch and the
composed G2 and guest gates remain open.

EthVmInstructions §3/§4/§5/§7 supplies standalone TLOAD. Its private proofs cover
ordered failure frames, successful push, whole-world retention at Id and the
configured execution-gas charge. Native, interpreted and authenticated direct
EELS controls exercise the local operation. Integration with dispatch, pinned EEST
fixtures, interpreter traces and the composed gates remains open.

EthVmInstructions §§3/4/5/7 supplies POP and five ordinary local laws.
The complete run equations cover the ordered empty and gas-denial cases
and the successful stack, execution-gas and PC updates, with whole world
retention. The exact Id price accounting gives local G2 progress when
the selected price is positive. See EthVmInstructions §10 for the
source-entry, trace and composition obligations.

EthVmInstructions §§3/4/5/7 supplies JUMP and JUMPI and twelve local
laws. Complete run equations retain the supplied world and describe
both underflow points, payment and the two conditional paths. The
continuing Id laws give exact potential loss and strict progress at
positive prices. Destination-map provenance, source trace, dispatch,
settlement and composed G2 remain open.

EthVmInstructions §§3/4/5/7 supplies JUMPDEST and four local laws.
The run equations give the exact denied and paid frames and retain
the supplied world. The continuing Id proofs account for the selected
price and give strict local progress when it is positive. The source
and native controls cover empty and full stacks. Dispatch, full
trace and composed G2 remain open.

EthVmInstructions §§3/4/5/7 supplies the standalone PUSH handler and its
five local laws. The generic run equations cover gas denial, paid stack
overflow and success. Each retains the complete supplied world. The Id laws
give exact selected-price accounting and strict progress at a positive price.

EthVmInstructions §§3/4/5/7 supplies fixed SWAP with three complete run laws,
two local Id accounting laws and before/after comparisons on all sixteen
bindings. Paid underflow retains the charged frame, and successful exchange
uses Core's two stack model laws. Native controls check exclusive and retained
frames with unchanged world identities. Dispatch and settlement remain open.

EthVmInstructions §§3/4/5/7 supplies fixed DUP and DUPN and thirteen
local laws. Paid failure retains the debit and the entry stack. The
success laws expose the actual peek, push and PC advance. The Id laws
account for the independent selected prices. Q91's source fetch premise,
whole trace, dispatch, settlement and composed G2 remain open.

EthVmInstructions §§3/4/5/7 supplies nine bounded context-word handlers
and 45 local laws. Each successful push uses the selected supplied field
and retains the world. The run laws distinguish gas denial and paid
full-stack halt. The Id laws account for the selected price. Source context
construction, wide casts, dispatch and composed G2 remain open.

EthVmInstructions §§3/4/5/7 supplies SWAPN and EXCHANGE and twelve local
laws. Paid failures retain the entry stack and PC. Each success exposes
the actual Core swap and both entry words. The Id laws account for the
independent prices, with a positive selected price for strict progress.

EthVmInstructions §10 records the remaining Q91 source and composition
obligations.

EthVmInstructions §3/§5/§7 supplies the raw seven-field `CreateRequest` at the
creation suspension split of EELS
`src/ethereum/forks/amsterdam/vm/instructions/system.py:59–185`.
Private facade clients preserve every constructor/projection, full reconstruction
and all seven independent updates. Complete deterministic controls retain huge
independent Nat grants, nominal full-width words/addresses, ordered complete init
bytes and both charging flags. No authored public law/default/instance or raw
admission is added. The CREATE handlers supply preflight, withholding, collision
and ordered state effects under EthVmInstructions §7. Source and admission
refinement, the F11 producer proof and the execution gates remain open.

EthVmInstructions §3/§5/§7 also supplies the exact raw fourteen-field
`CallRequest` at the call suspension split, with contexts in EELS
`src/ethereum/forks/amsterdam/vm/instructions/system.py:340–462` at `59c1473d`.
Private public-facade clients prove whole-field construction, reconstruction,
determination and every independent update; complete asymmetric and negative
controls retain huge independent grants, nominal full-width values/addresses and
windows, all four independent flags and complete ordered input/code bytes.
These controls cover raw storage. The Q108 producer and constructor contracts
belong to EthVmInstructions §§2.6 and 7. The standalone CALL-family handlers supply
the local requests. Source and admission refinement, gas, F11, rollback,
lifetime, fuel, resource and guest obligations remain open.

EthVmInstructions §§3–5 and 7 supply the four standalone CALL-family handlers
through their immediate exit or indexed child request. `CallControls.lean` checks
complete parent and request fields, ordered provider actions and tracker reads.
The controls cover both affordability sites, warm and cold delegates, CALL
spill and credit, linked staticness, balance and depth refusal and selected
lookup faults. Pinned direct comparisons stop at child entry. The 37 selected
archived transitions exercise the production linked handlers on the same
boundary. Dispatch, whole trace refinement, nested execution, settlement and
the composed gas, resource and guest gates remain open.

EthVmInstructions §§3–5 and 7 supplies pure `resumeAfterCall` with the F10
copied-window premise. The local operation credits the Q132 new-account amount
on child frame error when the request records payment. Private proofs cover
the complete frame and resumed potential. The bounded reached CALL control supplies the stronger
requested-window fact from its actual handler action. The production handoff
still needs provenance from the reached producer (EthVmRunner R-LOOP-2).
It does not follow from the raw `StepResult.call` or the F11 settlement proof.

EthVmInstructions §3/§4/§5/§7 supplies exactly the four-field `ChildOutcome`:
complete frame/output/optional frame error and the supplied local Core settlement
proof. Private facade clients cover dependent reconstruction and proof-aware
updates, both predicate branches, complete retained payloads and missing/mismatched
proof diagnostics. The raw carrier adds only generated structure support.
EthVmRunner §7 supplies the local settlement producer. Reachability, CALL and
CREATE snapshot selection, source-Evm refinement and wiring that producer into
the runner (F11) remain open.

EthVmInstructions §§3–5 and 7 supply the immutable CALL constructor and sole
complete law over raw requests with the existing strict depth proof (Q108).
Private controls cover the four flag pairs, whole inherited environments and
F8 policy, full request fields and the child's jump map. The four standalone
producers supply the opcode flag on admission. R-LOOP-2 must pass that
request and its depth proof to the constructor. Source and admission
refinement, dispatch, settlement and runner integration remain open.

EthVmInstructions §§3–5 and 7 supply standalone EXTCODESIZE (Q107).
Private equations preserve payment and provider order and the full
successful frame and world. `ExtCodeSizeControls.lean` checks both warmth
paths, independent configured tariffs and raw designator size at stack
capacity. Use the local byte-length premise for successful source
correspondence. Dispatch and composed execution remain open.

EthVmInstructions §§3–5 and §7 supply the immutable CREATE context at EELS
`src/ethereum/forks/amsterdam/vm/instructions/system.py:133–150`. The constructor
uses the existing strict depth proof, recomputes the child jump map and inherits
the complete environments and F8 policy. `CreateChildContextControls.lean`
checks the depth endpoints, raw grants and policy, flag resets and PUSH-data
exclusion through the public facade. Bounded dispatch comparisons exercise
interpreted and native Lean against both pinned Python modes. Dispatcher and
request producer agreement remain open.

EthVmInstructions §3/§4/§5/§7 supplies `childFrame` at the two inline
CALL and CREATE initialization sites. Its private facade clients cover the
complete frame and meter, independent grants and zero committed spill at entry.
Runner integration, preservation to settlement (F11) and the cross-frame
potential bound (G2) remain open.

EthVmCore §§3/4/5/7 supplies local child incorporation. L-INC proves
the exact sum of parent and child potential. The two L-WARM-MONO
laws identify the successful warm unions under the caller's subset
premises. Use the actual `ChildSettled` proof. F11 proof production,
the returned-child potential bound and composed G2 remain open.

EthVmCore §3/§5/§7 supplies the raw ChildSettled assertion boundary and its
constructive Decidable instance. Private facade clients cover all raw Frames and
both flags, each clause and conditional whole-frame rollback/forfeit consequences;
the complete committed-spill counterexample remains rejected after both operations.
EthVmRunner §7 supplies the local Q138 precompile adapter, private message selection
and their complete action erasure under `LawfulMonad`. The private selection
keeps the original snapshot for ordinary execution. The composed caller and
ordinary loop remain open. The runner must still establish the
reached premises and carry settlement and the separate grant bound through the
non-top return (F11 and G2). G1/G2–G7/S2 and resource/guest readiness remain open.

F8's system-address guidance is supplied by EthVmCore/EthVmRunner/EthVmInstructions/
EthBlock/EthFork §5/§7, with ownership in DECISIONS F8. The literal stays in Fork; the
supplied raw RunnerEnv storage, intended immutable FrameCtx transport and the address
argument after Frame in emitTransferLog leave VmConfig and request/handler/runner
parameter lists unchanged. The helper's zero identity and complete chronological nonzero
Frame/log equations quantify arbitrary local address/topic. The CALL and CREATE
constructors prove local F8 inheritance (EthVmInstructions §7). EthVmRunner §§2.2
and 7 supply the standalone depth-0 context construction in `createEvm`.
EthVmInstructions §§2.7 and 7 supply standalone SELFDESTRUCT emission, and
EthVmRunner §7 supplies message-entry preparation emission. RunnerEnv and full
config assembly, composed child transport, `processCall` emission and both
producer source refinements remain open. EthFork §3 supplies the
complete concrete systemAddrs value and private controls. Future controls
independently vary address/topic through user/system entry,
nested CALL/CREATE and SELFDESTRUCT, retaining guard/effect order and log discard.
Intended construction/source coherence supplies the pinned address and F20 topic; no
global raw admission, gas/fuel premise, arbitrary StateT preservation, new hash query or
readiness result follows.

## 4. Agent implementation contract

| Host operation | Source and Lean entry | Focused evidence |
|---|---|---|
| Decode the stateless result | EELS `stateless_host.py:41–43` at the pin. `deserializeStatelessOutput` in `STFSpec/Conformance/Stateless/OutputDecode.lean`. | EthConformance §4 compares all decoded fields, re-encoded bytes and malformed inputs. Its §7 proves the output clause of L-host-inverse, and a private proof gives exact re-encoding of every accepted wire. |

| Guest operation | Source and Lean entry | Focused evidence |
|---|---|---|
| Root the admitted new-payload request | EELS `stateless.py:210–216` at the pin. The R3 byte path in `STFSpec/Stateless/Guest.lean` uses `decodeAdmittedInput` and the actual request schema. | `InputSszWireControls.lean` checks four complete roots against pinned EELS, including the progressive block access list, all five progressive request arrays and a changed witness and chain ID. In `InputDecode.lean`, `accepted_request_progressiveBounds` proves that the admitted wire bounds each request count, transaction byte length and BAL byte length below `2 ^ 32`. EthStateless §§4 and 7. |
| Prepare witness databases after header validation | EELS `stateless.py:274–286` and `witness_state.py:28–35` at the pin. The private R5 stage in `STFSpec/Stateless/Guest.lean` acquires F20 constants and prepares the selected parent and both databases. | Same-module guards check the exact trace and complete raw preimages, including repeats and truncated RLP, and zero queries on empty checked history. A linked BPO5 pair, a broken link and a later malformed wire exercise the actual R4 to R5 action. EthStateless §4. |
| Project the prepared guest reply to bytes | EELS `stateless_guest.py:26–38,53–64` and `stateless.py:261–302` at the pin. The private byte action in `STFSpec/Stateless/Guest.lean` applies a supplied payload action after witness preparation. | Same-module guards compare the complete output bytes and ordered queries for the linked history, payload rejection, malformed header and short prefix. A separate control retains the typed F14 fault and its reached query trace. The private `prepareGuestInputWith` controls check the exact decoder rejection and the successful preparation hook inputs and query order (EthStateless §§4–5). For a state-backed caller, the private `runGuestCheckedThrough_valid_iff` inverts a serialized result with a true validation flag to the successful preparation and payload result at their reached states, and `prepareGuestInput_reachedRejected` gives every reached preparation rejection a false flag. EthStateless §4. The private decoded-field laws give the complete sentinel on a raw decode failure. For a state-backed caller, they preserve the request root, input chain and Amsterdam schema in any completed admitted reply. The state-backed sentinel law identifies a raw decoder failure in both directions. For the supplied callback in `Id`, private laws prove that every `.ok` reply has size 43 and that the complete sentinel reply occurs exactly on raw decode failure. |
| Prepare and hand off a payload | EELS `execution_engine/new_payload.py:104–127` and `execution_engine/validation_helpers.py:100–122` at the pin. Private `executePreparedPayloadGasWidth` in `STFSpec/Stateless/PayloadHeader.lean`. | Same-module guards check bad hash before an unsupported envelope, versioned-hash mismatch after a valid hash, and the complete max-U64 header and supplied arguments at one block callback. EthStateless §4. |

| Supplied payload diagnostic | Source and Lean declaration | Focused evidence |
|---|---|---|
| Nominal payload errors | EELS `execution_engine/new_payload.py:55–67,104–115` and `execution_engine/validation_helpers.py:88–97` at the pin. EthStateless §§3 and 5 map these sites to the four `PayloadError` constructors in `STFSpec/Stateless/PayloadError.lean`. | `PayloadErrorControls.lean` checks constructor order, both cases of the optional indexed diagnostic and the complete payloads through the Stateless facade. |
| Guest outcome carriers and result projection | EELS `stateless.py:219–252,266–302` and `stateless_guest.py:53–64` at the pin. `HeaderError`, `StatelessError`, `GuestOutcome` and `GuestOutcome.toResult` in `STFSpec/Stateless/GuestOutcome.lean`. | `GuestOutcomeControls.lean` checks the three eliminators, diagnostic payloads, complete field projections and all 43 serialized result bytes. |

| Supplied VM operation or diagnostic | Source and Lean entry | Focused evidence |
|---|---|---|
| Opcode selection and one-step fetch | EELS `vm/instructions/__init__.py:223–377`, `vm/interpreter.py:438–445` at `59c1473d`. `opImplementation` and `step` in `Dispatch.lean`. | `DispatchControls.lean` proves the source-known action bindings and checks unassigned bytes and EOF. Adapted handler scenarios through `step` exercised real local actions and suspensions out of tree; no repository control reproduces them. Full source and runner refinement remain open. |
| Authorization recovery | Q129, EELS `vm/eoa_delegation.py:112–152` at `59c1473d`. `recoverAuthority` in `STFSpec/Vm/Runner/RecoverAuthority.lean`. | `RecoverAuthorityControls.lean` checks exact raw results and every ordered query byte in eight pinned source cases and two scripted oracle cases. |
| Authorization validation | R-AUTH-2, EELS `vm/eoa_delegation.py:191–228` at `59c1473d`. `validateAuthorization` in `STFSpec/Vm/Runner/ValidateAuthorization.lean`. | `ValidateAuthorizationControls.lean` checks the result, retained warmth, all four observation sets and ordered reads in eight pinned source cases, and the exact two injected State faults. |
| Authorization fold | R-AUTH-3 and F12, EELS `vm/eoa_delegation.py:231–321` at `59c1473d`. `setDelegation` in `STFSpec/Vm/Runner/SetDelegation.lean`. | `SetDelegationControls.lean` exercises both direct creation faults and eleven call cases with complete successful meters, State effects and reached query and read traces. The checked runner caller remains open. |
| Authorization commit | F12, EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:160–163` and `src/ethereum/forks/amsterdam/vm/gas.py:459–490` at `59c1473d`. Private `prepareAuthorizedOpening` in `STFSpec/Vm/Runner/CreateEvm.lean`. | Same-file complete action erasure and nonempty-branch composition with dispatch preparation. A same-file guard checks all six committed meter fields. |
| Authorization reservoir and preparation baseline | F12, EELS `src/ethereum/forks/amsterdam/vm/eoa_delegation.py:286–321` and `src/ethereum/forks/amsterdam/vm/interpreter.py:160–232` at `59c1473d`. `Internal.setDelegation_stateGasLeft_le_of_success` in `STFSpec/Vm/Runner/SetDelegation.lean` and `Internal.createEvm_stateGasBaseline_le_of_success` in `STFSpec/Vm/Runner/CreateEvm.lean`. | On successful `Id` runs the authorization fold bounds the returned reservoir by the entry reservoir, and preparation bounds the returned baseline by the entry baseline. The existing controls cover both authorization branches and creation and call preparation. The reached checked Id opening below applies this law to the transaction reservoir. |
| Authorization creation fault | Q121 maps the reached normal Python assertion in EELS `vm/eoa_delegation.py:281` to the first `setDelegation` check. `STFSpec/Vm/Core/VmFault.lean` supplies its nominal result. | EthVmCore §§3–5 and 7 and EthBlock §4 record nominal and checked transport controls. The fold controls exercise empty and nonempty direct creation entries. The caller proof remains open. |
| PC | EELS `vm/instructions/control_flow.py:101–122` at `59c1473d`; `pc` in `PcGasWords.lean` | Complete local stage laws and `PcGasWordControls.lean`. Compare the entry PC, paid fault site and full frame results in both Lean and pinned Python modes. |
| GAS | EELS `vm/instructions/control_flow.py:125–146` at `59c1473d`; `gasLeft` in `PcGasWords.lean` | The same proofs and controls check the paid execution balance independently of other meter fields. Compiled traces confirm payment precedes conversion. |
| BLOBBASEFEE | Q134, EELS `vm/instructions/environment.py:589–610`, `vm/gas.py:957–976` and `src/ethereum/utils/numeric.py:177–208` at `59c1473d`. `blobBaseFee` in `FeeWords.lean`. | EthVmInstructions §§4 and 7 cover payment denial, paid zero, paid overflow, paid full stack and success, with exact local accounting and both pinned source modes. EthVmCore and EthBlock retain the distinct raw diagnostic. |

| Supplied Q109 handler | Source and Lean entry | Focused evidence |
|---|---|---|
| NUMBER | EELS `vm/instructions/block.py:139–169` at `59c1473d`. `number` in `FeeWords.lean`. | EthVmInstructions §7 gives the four private local equations and Id accounting. `FeeWordControls.lean` checks the selected price, raw field and complete result. |
| GASLIMIT | EELS `vm/instructions/block.py:205–235` at `59c1473d`. `gasLimit` in `FeeWords.lean`. | The same equations and controls check the other configured price and field. Both paid overflow results retain the exact Core site. |

Both site constructors and exhaustive private clients are supplied.
The guest caller needs the field transport proofs in EthVmCore R-EXC-2.

| Supplied identifiers | Source and Lean entry | Focused evidence |
|---|---|---|
| Precompile addresses | EELS `vm/precompiled_contracts/__init__.py:38–55` at `59c1473d`. EthPrecompiles §3 maps each name to `STFSpec/Precompiles/Addresses.lean`. | `AddressControls.lean` checks each complete byte value through the facade in source order. |

| Supplied pricing operation | Source and Lean entry | Focused evidence |
|---|---|---|
| MODEXP complexity | EELS `vm/precompiled_contracts/modexp.py:76–99` at `59c1473d`. `Modexp.complexity`. | `ModexpPricingControls.lean` and complete comparisons cover equal widths and the 32/33 and 40/41 breaks. |
| MODEXP iterations | EELS `vm/precompiled_contracts/modexp.py:102–140` at `59c1473d`. `Modexp.iterations`. | The private equality and complete comparisons cover a zero head, arbitrary nonzero heads and the term for widths above 32. |
| MODEXP gas quote | EELS `vm/precompiled_contracts/modexp.py:143–176` at `59c1473d`. `Modexp.gasCost`. | The ordinary 500 floor law and interpreted and native controls check complete quotes against both pinned helper modes and a separate wide Nat model. |

| Supplied precompile | Source and Lean entry | Focused evidence |
|---|---|---|
| MODEXP | EELS `vm/precompiled_contracts/modexp.py:24–73` at `59c1473d`. `modexp` in `STFSpec/Precompiles/Modexp.lean`. | `ModexpControls.lean` checks raw prices, ordered nominal halts and paid results. The 23 direct and 46 fixture-bound raw observations compare the actual facade with both pinned source modes (EthPrecompiles §4). |
| BN254 ECADD | EELS `vm/precompiled_contracts/alt_bn128.py:140–165` at `59c1473d`. `altBn128Add` in `STFSpec/Precompiles/Bn254G1.lean`. | `Bn254G1Controls.lean` and pinned comparisons cover payment, padded input, left and right point rejection, opposite points and the complete normalized output. |
| BN254 ECMUL | EELS `vm/precompiled_contracts/alt_bn128.py:168–193` at `59c1473d`. `altBn128Mul` in `STFSpec/Precompiles/Bn254G1.lean`. | The same client checks admission before scalar use, complete short and maximum scalars, infinity and all 64 result bytes. Concrete group, table and runner composition proofs remain open. |
| Private BN254 reference predicate | EELS `vm/precompiled_contracts/alt_bn128.py:220–237` at `59c1473d` and py-ecc 8.0.0 `optimized_bn128/optimized_pairing.py:119–148,151–155,184–224,228–243`. Private `pairingCheck` in `STFSpec/Pairing/Internal/Bn254Predicate.lean`. | Same-module controls check empty input, an infinity pair, a finite singleton with result false and a two-pair finite product with result true. Both finite cases use authenticated Amsterdam EEST inputs. The evaluator folds Miller fractions using Field’s flat product and compares the full reference powers. Admitted-domain correspondence, replacement and installation remain open (EthPairing §§3–4 and 7). |
| Private BN254 ECPAIRING wire and ordered fold | EELS `vm/precompiled_contracts/alt_bn128.py:206–237` at `59c1473d`. Private `prepare`, `pairFields`, `route` and `pairingOutput` in `STFSpec/Precompiles/Bn254PairingWire.lean`. | Same-module controls check payment and width order, the complete paid meter, both point windows, the ordered fold and first failure, and the full zero and one words. EthPrecompiles §§4–5 and 7 record the supplied-provider boundary, complete result law and exact reached prefix. The private meter proof certifies the same complete paid action before installation. Concrete providers and table installation remain open. |
| Private BN254 ECPAIRING G1 reader and subgroup test | EELS `vm/precompiled_contracts/alt_bn128.py:40–83,223,227–228` at `59c1473d`. Private `bytesToG1` and `g1InSubgroup` in `STFSpec/Precompiles/Bn254PairingWire.lean`. | Same-module guards check decoded triples, the field and curve rejections, subgroup results, and the exact prefix at a rejected second G1 field. EthPrecompiles §§4–5 and 7 give the packed and subgroup laws. |
| Private BN254 ECPAIRING G2 reader and subgroup test | EELS `vm/precompiled_contracts/alt_bn128.py:86–137,221–230` at `59c1473d`. Private `bytesToG2` and `g2InSubgroup` in `STFSpec/Precompiles/Bn254PairingWire.lean`. | Same-module guards check the complete decoded triples, all four field bounds, canonical curve rejection and exact fold prefixes at a rejected second G2 field or subgroup test. EthPrecompiles §§4–5 and 7 record the reader and multiplication-based subgroup laws. |
| BLS12-381 G1ADD | EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:39–67` at `59c1473d`. `bls12G1Add` in `STFSpec/Precompiles/BlsAdd.lean`. | `BlsAddControls.lean` and 91 pinned reached leaves compare length before charge, ordered canonical admission, non-subgroup points, the paid meter and every result byte. |
| BLS12-381 G2ADD | EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:40–68` at `59c1473d`. `bls12G2Add` in `STFSpec/Precompiles/BlsAdd.lean`. | `BlsAddControls.lean` and 97 pinned reached leaves compare both coefficient positions, ordered admission, non-subgroup points, the paid meter and every result byte. |
| BLS12-381 pairing wire stage | EELS `vm/precompiled_contracts/bls12_381/bls12_381_pairing.py:40–70` at `59c1473d`. Private `preparePairing`, `pairingWireConfigured` and `certifiedBlsPairingAction` in `STFSpec/Precompiles/BlsAdd.lean`. | `certifiedBlsPairingSatisfies` factors the action through `MeterOk` in any monad, and `certifiedBlsPairingAction_eq_pure` gives the exact configured result in a lawful monad. Seven owner-local guards cover length rejection, payment priority, a paid point rejection, the two tariffs, all paid meter fields and both complete Boolean encodings with a supplied fold. An out-of-tree pinned comparison of 82 reached inputs also matches. The repository does not commit it. The actual pairing predicate and installed entry remain open. |
| BLS12-381 G1 map staging | EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:136–149` at `59c1473d`. Private `mapG1Result` in `STFSpec/Precompiles/BlsAdd.lean`. | The local equations and guards cover width before payment, denial before field admission, canonical bounds, the selected G1 tariff and a marker's complete normalized bytes and paid meter. The actual map and standalone entry remain open. |
| BLS12-381 G2 map staging | EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:137–151` and `vm/precompiled_contracts/bls12_381/__init__.py:477–487` at `59c1473d`. Private `mapG2Result` in `STFSpec/Precompiles/BlsAdd.lean`. | The specialization equation uses the selected G2 tariff and the existing c0-then-c1 decoder. Guards check both coefficient bounds, all four wire words and the complete paid meter. The marker controls are not actual map outputs. The standalone entry remains open. |
| BLS12-381 G1MSM | EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:70–118` and `vm/precompiled_contracts/bls12_381/__init__.py:316–338,416–423` at `59c1473d`. `bls12G1Msm` in `STFSpec/Precompiles/BlsAdd.lean`. | `BlsMsmControls.lean` checks length before payment, denial before point decoding, a non-canonical coordinate, a non-subgroup point, a scalar above the group order, slot and fallback quotes at 1, 128 and 129 pairs, a zero price, the paid meter and every result byte, and that the entry issues no Keccak query. The controls give a small-order G1 point that passes curve admission and fails the paid subgroup test on the one-pair and list paths, also after a valid preceding pair. `bls12G1Msm_eq_reference` in `STFSpecMathlib/STFSpecMathlib/Precompiles/BlsMsm.lean` equates the complete entry with the source-shaped reference fold, which keeps the order-multiplication subgroup test (EthPrecompilesMathlib §7). |
| BLS12-381 G2MSM | EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:71–119` and `vm/precompiled_contracts/bls12_381/__init__.py:502–520,616–622` at `59c1473d`. `bls12G2Msm` in `STFSpec/Precompiles/BlsAdd.lean`. | `BlsMsmControls.lean` checks length before payment, denial before point decoding, a non-canonical coordinate, a non-subgroup point, a scalar above the group order, slot and fallback quotes at 1, 128 and 129 pairs, a zero price, the paid meter and every result byte, and that the entry issues no Keccak query. `bls12G2Msm_eq_reference` in `STFSpecMathlib/STFSpecMathlib/Precompiles/BlsMsm.lean` equates the complete entry with the source-shaped reference fold (EthPrecompilesMathlib §7). |

| Supplied operation | Source and Lean entry | Focused evidence |
|---|---|---|
| SSTORE | EELS `vm/instructions/storage.py:68–161`, `vm/gas.py:51–53,362–456,594–616` and `state_tracker.py:262–324,457–481` at `59c1473d`. `sstoreCharges` in `SstoreCharges.lean` and `sstore : Handler m` in `Sstore.lean`. | EthVmInstructions §§3 and 7 record the exact local action equations and the Q132 observer for state debit and credit. `SstoreChargesChecks.lean` checks the whole charge result. `SstoreControls.lean` checks the 54 pinned meter cases and the boundary cases in §4. Ordinary source execution supplies the guarded R15 read. |
| Certified full-state diff application | EELS `src/ethereum/state_mpt.py:89–120,133–161` at `59c1473d`. `FullState.applyChanges` in `STFSpec/StateFull.lean`. | `ApplyChangesChecks.lean` and EthStateFull §4 compare complete map states, exact roots and the provider action on certified inputs. |
| Static block diff well-formedness | Q105 and EthState §3 map the raw write domains to `BlockDiff.WF` and `BlockDiff.wf_iff` in `State/Structural.lean`. | `BlockDiffWfControls.lean` checks admitted and rejected enumerations, both empty-patch tags, extra metadata and the Q58 preservation consequence. |
| State incorporation and raw merge | EELS `src/ethereum/forks/amsterdam/state_tracker.py:823–858` at `59c1473d` and Q120. `incorporateTxIntoBlock` and `BlockDiff.merge` in `State/Incorporation.lean`. | `IncorporationControls.lean` checks all seven fields, local proof use, retained raw indexes, read unions, reset and the three pinned post-BAL histories. EthState §§3/4/7.5 records the source comparison and open history and caller proofs. |
| RETURNDATACOPY | EELS `vm/instructions/environment.py:434–473` and `vm/memory.py:20–36` at `59c1473d`. `returndatacopy` in `LocalCopy.lean`. | `LocalCopyControls.lean` and the fourteen source projections in EthVmInstructions §4. The private laws give the complete residual frames and the exact unpadded write. |
| Top-level value-transfer charge | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:119–130` at `59c1473d`. `chargeValueTransferToNonAliveAccount` in `STFSpec/Vm/Runner/ChargeValueTransfer.lean`. | `ChargeValueTransferControls.lean` and EthVmRunner §§4 and 7 check the complete meter results, world observations, State/charge failure split and dependence on the selected Q132 price. The supplied `createEvm` calls it in call preparation, before delegation resolution. The checked caller and its source correspondence remain open. |
| Top-level frame preparation | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:133–232` at `59c1473d`. `createEvm` in `STFSpec/Vm/Runner/CreateEvm.lean`. | Private whole-frame construction, empty authorization and Q121 outer-fault equations. `CreateEvmControls.lean` and EthVmRunner §4 check complete source projections and reached effects. The reached preparation assertions and checked caller composition remain open. |
| Top-level preparation rollback | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:261–288` and `src/ethereum/forks/amsterdam/state_tracker.py:744–798` at `59c1473d`, with the Q137 paid-write result. `Internal.prepareTopLevel` in `STFSpec/Vm/Runner/TopPreparation.lean`. | `prepareTopLevel_run` gives the complete single-`createEvm` action for a lawful base monad. `TopPreparationControls.lean` and EthVmRunner §4 check three typed halts: before authority insertion, after insertion and after commit. Each halt compares all eight output fields, the entry paid-write set, the restored writes, the retained reads and the provider trace. Separate cases check a successful preparation with its reached set and an outer creation fault. The checked caller and its source correspondence remain open. |
| Q138 precompile adapter | EELS `vm/interpreter.py:432–436,450–459,467–468` at `59c1473d` and Q138. `Internal.runCertifiedPrecompile` in `STFSpec/Vm/Runner/RunCertifiedPrecompile.lean`. | The local whole-action law erases to the R-CALL-3 route through `runPrecompile` under `LawfulMonad` with the same world and lifted restore. `RunCertifiedPrecompileControls.lean` checks the exact key query, paid rejection, out-of-gas rollback, base absence, complete F14 action and local F11 and grant handoffs. Full dispatch and reached caller premises remain open. |
| Private message selection | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:414–448` at `59c1473d`. Private `dispatchPrepared` and `prepareAndDispatch` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the local selection, the entry snapshot on ordinary handoff, the exact disabled frame, one supplied action on an enabled hit and transfer-fault suppression. The whole-action erasure uses `LawfulMonad`. Ordinary execution, fault classification and the composed caller remain open. |
| Private checked message continuation | EELS `vm/interpreter.py:414–448,450–468` and `vm/__init__.py:221,226–228` at `59c1473d`, F11 and Q138. Private `prepareMeteredDispatch` and `MeteredDispatch.nonTopReady?` in the same module. | EthVmRunner §§4 and 7 check complete erasure to the existing action under `LawfulMonad`, read and provider order, and the exact selected result with separate settlement and return-grant proofs. An ordinary handoff has no finished result. The proofs of the continuation and selected top-output controls use the public State actions and U256 observer laws. An out-of-tree four-limb U256 replacement also builds and replays these controls. The repository does not commit it. Reaching the opening premises and composing the caller remain open. |
| Private ordinary segment and fetched CREATE control | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:438–445` at `59c1473d`. Private `ordinarySegmentWith`, `ordinarySegment` and `ordinarySegmentCounted` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the literal identity action with `[Monad m]` and `[KeccakQuery m]`, the complete reference stop projection and CREATE payload, and the same reached CREATE observations at fuel six and nine with residuals zero and three. The counted fuel extension law preserves reached VM faults and complete boundary results. It adds the extra fuel to the boundary residual. Composed recursion and fuel guarantees remain open. |
| Private certified fetch adapter | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:438–448` at `59c1473d`. Private `fetchCertifiedOpcode` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check end of code, invalid byte, selected producer effects and erasure to `step` under the supplied per-instruction laws. The following rows cover the concrete instruction producers. |
| Private concrete STOP and JUMPDEST | EELS `src/ethereum/forks/amsterdam/vm/instructions/control_flow.py:22–42,149–171` at `59c1473d`. Private `firstOpcodeOverrides` and `firstOpcodeFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the same-file producers, the complete `StateM` action with a supplied fallback, strict paid JUMPDEST progress, and explicit-budget routing and exhaustion. |
| Raw recursive frame entry | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:438–448` for the starting frame, with `src/ethereum/forks/amsterdam/vm/interpreter.py:339–392,414–469` and `src/ethereum/forks/amsterdam/vm/instructions/system.py:133–185,402–462` for reached children, at `59c1473d`. `runFrame` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§3, 4 and 7 record the checked terminal projection and explicit starting fuel. Out-of-tree facade controls check internal exhaustion, STOP and invalid-opcode results, JUMPDEST payment and the exact KECCAK query. The repository does not commit these controls. The production top-level caller and fuel adequacy remain open. |
| Private concrete JUMP and JUMPI | EELS `src/ethereum/forks/amsterdam/vm/instructions/control_flow.py:45–67,70–98` at `59c1473d`. Private `jumpOpcodeOverrides` and `jumpOpcodeFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the operands, exact charge, fallthrough and target validation through the supplied fetch. The whole `StateM` action preserves the reached reply, world and outer state. The same-file guard checks successful delegation and delegated VM fault. |
| Private concrete PUSH0–PUSH32 | EELS `src/ethereum/forks/amsterdam/vm/instructions/stack.py:49–79` and `src/ethereum/forks/amsterdam/vm/memory.py:63–84` at `59c1473d`, Q91. Private `pushOpcodeOverrides` and `pushOpcodeFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the width-indexed producer, exact paid and failed frames, and complete `StateM` action with a supplied fallback. Same-file controls cover all widths, Nat offsets, failure order and delegated effects. |
| Private concrete fixed DUP and SWAP | EELS `src/ethereum/forks/amsterdam/vm/instructions/stack.py:82–141,178–210` at `59c1473d`. Private `fixedStackOpcodeOverrides` and `fixedStackOpcodeFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the depth-indexed producer, payment and stack-failure order, and complete `StateM` action with a supplied fallback. Same-file controls exercise all depths and the full-stack boundaries. |
| Private concrete binary arithmetic | EELS `src/ethereum/forks/amsterdam/vm/instructions/arithmetic.py:25–229` at `59c1473d`. Private `basicArithmeticOverrides` and `basicArithmeticFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the ordered pops, payment, word results and complete `StateM` action with a supplied fallback. Same-file controls exercise operand order, both underflows, zero divisors, signed division and remainder and the full-stack boundary. |
| Private concrete ADDMOD and MULMOD | EELS `src/ethereum/forks/amsterdam/vm/instructions/arithmetic.py:232–291` at `59c1473d`. Private `modularArithmeticOverrides` and `modularArithmeticFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the ordered three pops, exact charge, modular result and complete `StateM` action with a supplied fallback. Same-file controls exercise missing operands, zero modulus and unbounded intermediate arithmetic. |
| Private concrete EXP and SIGNEXTEND | EELS `src/ethereum/forks/amsterdam/vm/instructions/arithmetic.py:294–328,331–371` at `59c1473d`. Private `expSignextendOverrides` and `expSignextendFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the dynamic exponent-byte debit, fixed SIGNEXTEND debit, reached failure and full raw action with a supplied fallback. Same-file controls exercise byte boundaries, operand order and delegation. |
| Private concrete comparison and bitwise instructions | EELS `src/ethereum/forks/amsterdam/vm/instructions/comparison.py:21–177` and `src/ethereum/forks/amsterdam/vm/instructions/bitwise.py:21–274` at `59c1473d`. Private `wordComparisonOverrides` and `wordComparisonFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the chosen pop count, configured price and word operation. The proof uses the existing raw run laws and preserves the complete action with the supplied fallback. Same-file controls cover signed ordering, wide shifts, CLZ and the full-stack unary path. |
| Private concrete POP, DUPN, SWAPN and EXCHANGE | EELS `src/ethereum/forks/amsterdam/vm/instructions/stack.py:26–46,213–242,245–278,281–314` at `59c1473d`, Q82 and Q91. Private `stackTailOverrides` and `stackTailFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the pop or debit order, exact padded read, reached stack change and complete StateM action with the supplied fallback. Controls cover empty and full boundaries, forbidden and missing bytes, Nat offsets and delegation. |
| Private concrete context word fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/environment.py:35–55,89–110,113–133,136–156` and `src/ethereum/forks/amsterdam/vm/instructions/block.py:71–102,105–136,172–202,238–265,268–298` at `59c1473d`. Private `contextWordOverrides` and `contextWordFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the nine exact word and price selections, debit before capacity failure, both settlement coordinates and complete StateM action with the supplied fallback. Controls include full-stack gas denial and paid overflow, all word conversions, independent raw prices and delegated effects. |
| Private concrete BALANCE fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/environment.py:58–86` at `59c1473d`. Private `balanceOverrides` and `balanceFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the masked address, cold warmth before gas denial, the single paid State read and both settlement coordinates. Same-file controls compare reached frames, callback traces, overlay reads and complete missing-root payloads. |
| Private concrete RETURN and REVERT fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:307–337,987–1016` at `59c1473d`, Q92. Private `terminalMemoryOverrides` and `terminalMemoryFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the ordered pops, the exact paid expansion and output, both settlement coordinates and terminal potential. Same-file controls compare the reached frames, outputs, world observations and outer StateM state. |
| Private concrete byte-size fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/environment.py:185–205,246–266,411–431` and `src/ethereum/forks/amsterdam/vm/instructions/memory.py:119–139` at `59c1473d`, Q94 and Q130. Private `sizeWordOverrides` and `sizeWordFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the four selected prices and counts, denial, paid overflow, successful push, preserved settlement coordinates, world and outer StateM state. |
| Private concrete transient storage fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/storage.py:164–186,189–216` at `59c1473d`. Private `transientStorageOverrides` and `transientStorageFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check static rejection, reached stack pops, execution charge, transient State access and the complete lawful action with a supplied fallback. Tests include zero deletion and reached-PC preservation on denial. |
| Private concrete call-data fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/environment.py:159–183,208–243` at `59c1473d`. Private `callDataOverrides` and `callDataFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the ordered pops, charge denial, padded word, admitted memory write and retained settlement coordinates. |
| Private concrete executing-code and return-data copy fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/environment.py:269–304,434–473` at `59c1473d`. Private `codeAndReturnCopyOverrides` and `codeAndReturnCopyFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the ordered pops, denial before source bounds, padded code windows, exact return-data windows, admitted memory writes and the complete reached result. Same-file controls include zero widths, maximal source offsets and the paid bounds fault. |
| Private concrete ancestor, blob and account word fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/block.py:22–68`, `src/ethereum/forks/amsterdam/vm/instructions/environment.py:330–361,476–510,513–536,562–586` and `src/ethereum/forks/amsterdam/state_tracker.py:174–259` at `59c1473d`. Private `ancestorAndBlobOverrides`, `accountWordsOverrides` and `externalCodeOverrides` with `ancestorAndBlobFetchErases`, `accountWordsFetchErases` and `externalCodeFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the ordered pop and payment, cold warmth before gas denial, the R27 record after a found ancestor hash, the reached State reads and their faults, and the complete `StateM` action with a supplied fallback. Same-file controls compare the reached frame, outer callback trace and world observations against the raw step. |
| Private concrete SLOAD fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/storage.py:37–65` at `59c1473d`. Private `sloadOverrides` and `sloadFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §7 gives erasure to the existing SLOAD action and the complete `StateM` action with a supplied fallback. The only same-file control counts the selected opcodes, so no control runs the SLOAD fetch. |
| Private concrete checked word fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/environment.py:307–327,539–559,589–610`, `src/ethereum/forks/amsterdam/vm/instructions/block.py:139–169,205–235` and `src/ethereum/forks/amsterdam/vm/instructions/control_flow.py:101–122,125–146` at `59c1473d`. Private `checkedWordOverrides` and `checkedWordFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check payment before the quote, the BLOBBASEFEE divisor fault, conversion before the stack capacity check and both settlement coordinates. The raw-handler controls in `FeeWordControls.lean` and `PcGasWordControls.lean` cover denial, full stacks, conversion faults and the zero divisor. The same-file guard counts the selected opcode bytes. |
| Private concrete MCOPY fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/memory.py:142–175` at `59c1473d`. Private `mcopyOverrides` and `mcopyFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the ordered pops, payment for both windows before expansion, the copy from the expanded snapshot and the complete `StateM` action with a supplied fallback. `MemoryCopyControls.lean` runs the raw handler on overlapping windows. The same-file guards check that MCOPY adds only its own byte. |
| Private concrete KECCAK fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/keccak.py:26–62` at `59c1473d`. Private `keccakOverrides` and `keccakFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the ordered pops, payment before expansion, the exact read, the single query after payment and the complete `StateM` action with a supplied fallback. `KeccakControls.lean` records the raw handler's query trace. The same-file guards check that KECCAK adds only its own byte. |
| Private concrete SSTORE fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/storage.py:68–161` and `src/ethereum/forks/amsterdam/state_tracker.py:457–481` at `59c1473d`. Private `sstoreOverrides` and `sstoreFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §7 gives the opening baseline and committed spill in the certificate, erasure to the raw handler and the complete `StateM` action with a supplied fallback. `SstoreControls.lean` runs the raw handler. The only same-file checks are selector guards, so no control runs the SSTORE fetch. |
| Private concrete MLOAD, MSTORE and MSTORE8 fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/memory.py:26–54,57–86,89–116` at `59c1473d`. Private `memoryWordOverrides` and `memoryWordFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §7 gives the opening baseline and committed spill in the certificate, erasure to the raw handlers and the complete `StateM` action with a supplied fallback. `MemoryWordControls.lean` runs the raw handlers. The only same-file checks are selector guards, so no control runs the memory-word fetch. |
| Private concrete SELFDESTRUCT fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:706–778` at `59c1473d`. Private `selfdestructOverrides` and `selfdestructFetchErases` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §7 gives the opening baseline and committed spill in the fetched certificate, erasure to the raw handler and the complete `StateM` action with a supplied fallback. `SelfdestructControls.lean` runs the raw handler. The only same-file checks are selector guards, so no control runs the SELFDESTRUCT fetch. |
| Private nested creation preparation | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:339–360,414–431` and `src/ethereum/forks/amsterdam/state_tracker.py:528–571,696–712,744–798` at `59c1473d`. Private `prepareCreationChild` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the complete lawful erasure, both snapshots, reset order, the unchanged child meter and propagation of the exact reached typed fault. Controls cover nonzero and zero endowment and retention of the created mark. Init execution, caller composition and the separate withheld-grant proof remain open. |
| Private top-level creation stages | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:339–392,414–431,450–469` at `59c1473d`. Private `prepareTopInit` and `finishTopCreation` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check lawful full-action erasure, both snapshots, the exact baseline bound and the ordered setup and deposit effects. Same-file controls exercise preparation, installation, prior revert, prefix and payment denial, and typed State failures. Actual init execution and output projection remain open. |
| Private CREATE parent resume | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:361–392` and `src/ethereum/forks/amsterdam/vm/instructions/system.py:171–185,238–239,303–304` at `59c1473d`. Private `finishPreparedCreation` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check one deposit followed by the existing resume, lawful erasure, the exact typed installation fault and local gas bounds. Same-file controls cover installation, prior revert, prefix rejection and a late state charge, with the held memory and return bytes checked separately. Reached init execution and its caller premises remain open. |
| Generic checked dispatch opening | EELS `src/ethereum/forks/amsterdam/vm/eoa_delegation.py:84–109,231–321`, `src/ethereum/forks/amsterdam/vm/interpreter.py:119–232,261–293,414–448` and `src/ethereum/forks/amsterdam/vm/gas.py:379–437,459–490` at `59c1473d`. `Internal.resolveDelegatedCodeAddressWith` in `STFSpec/Vm/Instructions/DelegationResolution.lean`, `Internal.setDelegationWith` in `STFSpec/Vm/Runner/SetDelegation.lean`, `Internal.createEvmBounded` in `STFSpec/Vm/Runner/CreateEvm.lean`, `Internal.prepareTopLevelBounded` in `STFSpec/Vm/Runner/TopPreparation.lean` and private `prepareTopDispatchBounded` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmInstructions §7 and EthVmRunner §§4 and 7 check the complete lawful erasures. The reached creation and call openings carry the actual configuration, bounded baseline and potential at most the execution grant. Same-file controls exercise cold delegation, F12 commit, spill, typed denial and a reached witness fault. Whole terminal G2 and settlement remain open. |
| Reached checked opening baseline | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:261–321` at `59c1473d`. `Internal.prepareTopLevel_stateGasBaseline_le_of_success` in `STFSpec/Vm/Runner/TopPreparation.lean` and the private `topDispatch_openingBound` and `reachedCallProjection` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | Successful Id checked preparation and dispatch supply the actual transaction-reservoir bound to the selected projection. Ordinary terminal execution, creation and trace composition remain open. |
| Top-level dispatched output | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:295–321` at `59c1473d`. `Internal.projectTopLevelOutput` in `STFSpec/Vm/Runner/TopOutput.lean`. | `TopOutputControls.lean` and EthVmRunner §4 check all eight output fields, both refund bounds and signed usage on supplied returned frames with a bounded baseline. The checked Id selected message supplies the baseline proof. The ordinary and creation returns still need their terminal baseline and refund reachability proofs, together with full caller composition. |
| Private selected top output | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:295–321,432–448,450–468` and `vm/gas.py:558–591` at `59c1473d`. Private `MeteredDispatch.projectSelectedTop?` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check the three branch equations, all eight output fields, positive committed spill, the ordinary handoff and both selected refund faults. This projection uses the opening baseline bound supplied by the reached checked Id dispatch. Whole caller and trace composition, ordinary and creation results, and refund reachability remain open. |
| Private top message settlement | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:450–469` and `src/ethereum/forks/amsterdam/vm/gas.py:493–517,650–663` at `59c1473d`. Private `settleTopMessage` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check all three complete outcomes, including rollback with committed spill, the reached block and reads, and agreement with non-top settlement at zero committed spill. The ordinary continuation below uses this settlement on its supplied terminal result. |
| Private ordinary top-message continuation | EELS `src/ethereum/forks/amsterdam/vm/interpreter.py:295–321,414–469` at `59c1473d`. Private `continueTopMessage?` and `continueTopOrdinary`, which calls `settleTopMessageWith`, in `STFSpec/Vm/Runner/MessageDispatch.lean`. | EthVmRunner §§4 and 7 check one supplied checked execution, that execution errors skip settlement, exact rollback and projection, the reached paid set and the other selection equations. A bounded control reaches the maintained preparation and one ordinary fetch. The production recursive executor still owes the returned baseline proof. |
| BAL materialization | EELS `src/ethereum/forks/amsterdam/block_access_lists.py:625–687,827–847` at `59c1473d`. `BalBuilder.build` and `buildBlockAccessList` in `STFSpec/Block/BalBuilder.lean`. | `BalBuilderOutputControls.lean` and EthBlock §4 check complete output, source wire bytes, and a retained read after the last write is removed. |
| Standalone BAL updater | EELS `src/ethereum/forks/amsterdam/block_access_lists.py:690–824` at `59c1473d`. `updateBuilderFromTx` and `BalUpdateError` in `BalBuilder.lean` (Q118). | `BalUpdaterControls.lean` and EthBlock §4 check complete results, memo reuse, raw metadata and failure order. The private equations characterize the literal action and its local branches. |
| BAL Block error adapter | EELS `src/ethereum/forks/amsterdam/block_access_lists.py:765–824` and `src/ethereum/forks/amsterdam/state_tracker.py:823–858` at `59c1473d`. Q119 supplies `BlockError.ofBalUpdateError` and the direct raw nonce diagnostic. | `BlockErrorChecks.lean` checks complete reconstruction and both branches, including the complete State payload and a nonce above U64. Caller composition and classification remain open. |
| Raw block accumulator | EELS `src/ethereum/forks/amsterdam/fork.py:301–321,813–852` at `59c1473d`. `BlockAcc` in `STFSpec/Block/BlockAcc.lean` carries the three body values explicitly. | `BlockAccControls.lean` checks the entire product through the Block facade for an arbitrary type constructor. |
| Transaction envelope | EELS `src/ethereum/forks/amsterdam/transactions.py:535–554` at `59c1473d`. `encodeTransaction` in `STFSpec/Block/TransactionEnvelope.lean`. | `TransactionEnvelopeControls.lean` and EthBlock §4 check complete legacy payloads and every typed envelope byte. Section 7 retains whole-item Q47 for source wire agreement. |
| Indexed transaction entry | EELS `src/ethereum/forks/amsterdam/fork.py:1034–1049` and `src/ethereum/forks/amsterdam/transactions.py:860–875` at `59c1473d`. Private `prepareIndexedTransaction` and `prepareIndexedReceiptTransaction` in `STFSpec/Block/ApplyBody.lean`. | EthBlock §§3–4 and 7 give complete raw and certificate-erasure equations, whole receipt-array preservation, and 18 out-of-tree comparisons of positional keys, complete wires, index and chain-ID result. The private indexed scan carries dense transaction positions through registration and the supplied paid continuation. Its erasure preserves the prelude, decode order and reached result. The production continuation to R-CT remains open. |
| Registered static admission | EELS `src/ethereum/forks/amsterdam/fork.py:538–540` at `59c1473d`. Private `beginTransactionAdmission` and `finishStaticAdmission` in `STFSpec/Block/ApplyBody.lean`. | EthBlock §§3 and 7 give the whole-action equation `beginTransactionAdmission_eq` and the success projection `finishStaticAdmission_ok`. The supplied recovery consumes the R-PT chain-ID proof, a static rejection carries the transaction index, and `AcceptedIntrinsic` carries the exact validation result. The registered R-CT entry uses the concrete admitted recovery. The installed witness caller remains open. |
| Registered sender recovery | EELS `src/ethereum/forks/amsterdam/transactions.py:860–939` and `src/ethereum/forks/amsterdam/fork.py:538–546,1034–1049` at `59c1473d`. Private `recoverAdmittedSender` in `STFSpec/Block/ApplyBody.lean`. | The registered entry uses the admitted chain, checks the scalars and parity, and hashes the complete unprefixed key only after recovery succeeds. Out-of-tree controls inspect the complete reached queries and first payer read. The repository does not commit these controls. EthBlock §§4 and 7. |
| Capacity check before sender read | EELS `src/ethereum/forks/amsterdam/fork.py:542–546` at `59c1473d`. Private `admittedGasRequests` and `checkCapacityThenRead` in `STFSpec/Block/ApplyBody.lean`. | EthBlock §§3 and 7 give the checked blob request after static admission under the caller's two schedule width bounds, the rejection equation `checkCapacityThenRead_reject` with the indexed capacity error, and the success equation `checkCapacityThenRead_accepted` that reaches the first sender read. EthBlock §4 records the out-of-tree controls. The actual counter transitions and B8 maximum transport remain open. |
| Admission through the first sender read | EELS `src/ethereum/forks/amsterdam/fork.py:538–546` at `59c1473d`. Private `beginAdmissionThroughCapacity` in `STFSpec/Block/ApplyBody.lean`. | The complete action and two rejection laws preserve the admitted sender, intrinsic certificate and reached account when returned. EthBlock §4 records nine out-of-tree controls that compare source results in both pinned EELS modes. The repository does not commit these controls. EthBlock §§4 and 7. |
| Payer pricing after admission | EELS `src/ethereum/forks/amsterdam/fork.py:546–570` at `59c1473d`. Private `priceAndCheckPayer` and `beginAdmissionThroughPricing` in `STFSpec/Block/ApplyBody.lean`. | The local pricing and first-rejection equations preserve the indexed error, selected fees and reached account. The code check and debit have their own rows. The registered R-CT entry uses the concrete admitted recovery. The installed witness caller remains open. EthBlock §§4 and 7. |
| Header blob price comparison | EELS `src/ethereum/forks/amsterdam/vm/gas.py:886–933` at `59c1473d`. Private `decideBlobTargetPriceBelow`, `calculateExcessBlobGas` and `calculateExcessBlobGas_eq_exact` in `STFSpec/Block/ExecuteBlock.lean`. | EthBlock §4 records `HeaderBlobQuoteControls.lean`, an out-of-tree control that checks equality and strict comparison, the zero price and bound, maximum-width excess and checked-sum overflow. The private law gives the complete exact-Taylor result under the existing arithmetic premises. |
| Capped blob fee admission | EELS `src/ethereum/forks/amsterdam/fork.py:546–570` and `src/ethereum/forks/amsterdam/vm/gas.py:957–976` at `59c1473d`. Private `maximumFeeWithBlob` and `maximumFeeWithBlob_eq_exact` in `STFSpec/Block/ApplyBody.lean`. | EthBlock §4 records `TransactionBlobQuoteControls.lean`, an out-of-tree control that checks the selected maximum fee and indexed rejection, including maximum-width input and the empty-list skip. The registered payer debit retains the exact price. |
| Assemble fixed Amsterdam configuration | EELS `src/ethereum/forks/amsterdam/fork.py:100–132`, `src/ethereum/forks/amsterdam/transactions.py:59–77`, `src/ethereum/forks/amsterdam/requests.py:49–100` and `src/ethereum/forks/amsterdam/vm/gas.py:39–254` at `59c1473d`. EthFork §3 gives the line of each value. Private `configFromTable` in `STFSpec/Fork/Amsterdam.lean`. | Ordinary laws give all nine configuration fields, the complete runner environment and the arithmetic premises for header checks, block size and BAL item pricing. EthFork §§4 and 7. |
| Registered payer code and transaction environment | EELS `src/ethereum/forks/amsterdam/fork.py:571–624` at `59c1473d`. Private `checkRegisteredTransaction` in `STFSpec/Block/ApplyBody.lean`. | Runs code admission and constructs all environment fields from the reached accepted transaction. Out-of-tree controls compare both pinned source modes and exact hash inputs. The repository does not commit these controls. The installed witness caller and runner remain open. EthBlock §§4 and 7. |
| Registered environment evidence | EELS `src/ethereum/forks/amsterdam/fork.py:577–624` at `59c1473d`. Private `buildCertifiedTransactionEnvironment` and `buildCertifiedTransactionEnvironment_erases` in `STFSpec/Block/ApplyBody.lean`. | Proof fields retain the selected gas limit, effective price, calldata floor and reservoir. The whole-action equation preserves the ordered query inputs. EthBlock §7. |
| Concrete upfront payer debit | EELS `src/ethereum/forks/amsterdam/fork.py:924–962,1051–1053` at `59c1473d`. Private `prepareRegisteredDebitId` and `debitPricedPayer` in `STFSpec/Block/ApplyBody.lean`. | EthBlock §§4 and 7 record the ordered payer reread, nonce and balance updates and exact balance bound. Six out-of-tree controls compare the complete payer and reached writes with both pinned source modes. The repository does not commit these controls. Stateful witness and runner composition remain open. |
| Funded transaction continuation | EELS `src/ethereum/forks/amsterdam/fork.py:577–624,947–962` at `59c1473d`. Private `fundAfterPayerChecks` and `fundAfterPayerChecks_erases` in `STFSpec/Block/ApplyBody.lean`. | Erasure preserves the environment queries, the reached debit error or tracker, and the full environment and paid set. Out-of-tree controls compare the observations and query preimages with both pinned source modes. The repository does not commit these controls. EthBlock §§4 and 7. |
| Header forward RLP | EELS `blocks.py:72–270` (Amsterdam) and `blocks.py:71–247` (bpo5) at `59c1473d`. The three dictionaries in `STFSpec/Block/HeaderRlp.lean`. | EthBlock §4 records the 133 interpreted mathematical cases and 12 native and interpreted complete-wire observations on six source-admitted typed inputs. The existing header parser checks every expected byte. `header_forward_rlp_source.py --eels EELS --check` rebuilds the vectors file from the pinned source in memory and compares it byte for byte with the committed file. The Q141 typed readers are supplied (EthBlock §§3, 5 and 7). General source and host correspondence remain open. |
| Block chain history | EELS `fork.py:155–163,188–225` at `59c1473d`. `BlockChain` and `getLast256BlockHashes` in `STFSpec/Block/BlockChain.lean`. | `BlockChainControls.lean` and EthBlock §4 check record readback, the complete result and each query for empty and bounded suffixes, including a recorded oracle failure. |
| Raw chain context | EELS `fork.py:138–150` at `59c1473d`. `ChainContext` in `STFSpec/Block/ChainContext.lean`. | `ChainContextControls.lean` and EthBlock §4 check complete independent fields and both parent variants. |
| Receipt envelope | EELS `blocks.py:394–414` at `59c1473d`. `encodeReceipt` in `ReceiptEnvelope.lean`. | `ReceiptEnvelopeControls.lean` and EthBlock §4 compare all five variants, including full legacy record equality, exact typed bytes and independence from transaction payloads. |
| Transaction access-list classification | EELS `src/ethereum/forks/amsterdam/transactions.py:505–510,1118–1129` at `59c1473d`. `hasAccessList` in `STFSpec/Block/Transaction.lean`. | `TransactionCarrierChecks.lean` and EthBlock §4 compare all five formats, empty and duplicate access lists, reordered entries and both legacy destination cases. |
| Receipt envelope decoding | EELS `blocks.py:417–436` at `59c1473d`. `decodeReceipt` in `ReceiptEnvelope.lean`. | Private complete model, Q47 wire and producer equations. `ReceiptEnvelopeControls.lean` and EthBlock §4 check complete produced receipts and raw rejections. Accepted source inputs retain the §7 domain. Complete request integration remains open. |
| Receipt production | EELS `fork.py:628–662` at `59c1473d`. `makeReceipt` in `ReceiptProduction.lean`. | `ReceiptProductionControls.lean` gives the complete action and query order. EthBlock §4 records all five envelopes and the complete results for success, revert, exceptional halt and empty logs. The same section records the receipt settlement and commitment controls for three archived transition transactions. |
| Indexed receipt settlement | EELS `src/ethereum/forks/amsterdam/fork.py:965–1001,1057–1093` at `59c1473d`. Private `settleIndexed` and `settleIndexed_erases` in `STFSpec/Block/ApplyBody.lean`. | EthBlock §§4 and 7 supply the local gas and receipt bounds, the indexed action and its complete erasure equation. EthBlock §4 records out-of-tree controls that compare the complete receipt bytes, three counters and two credits with pinned EELS. The repository does not commit these controls. The production runner and scan must supply the reached bounds. |
| Checked transaction execution and settlement handoff | EELS `src/ethereum/forks/amsterdam/fork.py:1055–1093` at `59c1473d`. Private `executeReachedRegistered`, `settleReachedRegistered` and `processRegisteredAtState` in `STFSpec/Block/ApplyBody.lean`. | EthBlock §7 states the handoff for supplied preparation, execution and settlement evidence. EthBlock §4 records four out-of-tree Lean controls that prove its complete result equations. The repository does not commit these controls. The indexed worker retains the reached state in each result channel. Production still has to install the executor and derive the bounds from its actual output. |
| Configured deposit receipt scan | Q144 and R-RQ, EELS `src/ethereum/forks/amsterdam/requests.py:274–304` at `59c1473d`. `parseDepositRequests` in `STFSpec/Block/ReceiptEnvelope.lean`. | EthBlock §4 records out-of-tree controls of the complete produced receipt and deposit bytes, the supplied address and topic, the exact Block error and the empty stream. EthBlock §7 gives the complete result law for any supplied ordered receipt witness whose wires match the stored array and whose receipts satisfy assembled Q47. The private request stage calls the parser before the four checked system calls. The production receipt certificate remains open. |
| Private final body suffix | EELS `src/ethereum/forks/amsterdam/fork.py:830–920` at `59c1473d`. Private `finishBodyThrough` and `processGeneralPurposeRequestsThrough` in `STFSpec/Block/ApplyBody.lean`. | EthBlock §4 records out-of-tree controls of the exact final access index, ordered withdrawal and request bytes, reached typed and checked failures, and the final BAL limit. EthBlock §7 gives the private request-stage laws and the final index width law. The complete block, which must supply the runner and producer certificate, remains open. |
| Intrinsic transaction pricing | EELS `src/ethereum/forks/amsterdam/transactions.py:687–796` at `59c1473d`. `calculateIntrinsicCost` in `STFSpec/Block/IntrinsicPricing.lean`. | EthBlock §§4 and 7 give complete facade controls and the sole result law. The pinned comparison covers both outputs and raw occurrence sums. Actual admission and settlement remain open. |
| Header base-fee calculation | EELS `src/ethereum/forks/amsterdam/fork.py:387–421,455–462` at `59c1473d`. Q114 supplies `calculateBaseFeePerGas` in `STFSpec/Block/BaseFee.lean`. | `BaseFeeControls.lean` and EthBlock §4 give complete results, unused-divisor cases and source-only failures. Actual header proof transport remains open. |
| Raw curve data | EthCurve §3 maps the R1 coefficients and the R2 point payloads to `Weierstrass`, `Affine` and `Proj` in `STFSpec/Curve/Point.lean`. | `PointCarrierChecks.lean` checks arbitrary field and constructor preservation through the facade. EthCurve §4 records the complete ordered tuple checks. |
| BLS fixed map data | EthCurve §3 maps the locked py-ecc 8.0.0 SSWU settings and isogeny coefficients to `STFSpec/Curve/Internal/BlsMapConstants.lean` (R8). | `BlsMapConstantsControls.lean` checks all ordered values, row lengths, canonical bounds, exact widths and both exponent relations. The data controls do not evaluate either map. |
| Private G1 square-root division and SSWU | Locked py-ecc `optimized_bls12_381/optimized_swu.py:32–61,118–122` maps to `sqrtDivision` and `sswuG1Ref` in `STFSpec/Curve/Internal/BlsG1MapReference.lean`. | Same-module controls check the complete SSWU triples on primary, fallback, parity-flip and repaired cases. |
| Private G1 11-isogeny and uncofactored map | Locked py-ecc `optimized_bls12_381/optimized_swu.py:173–212` and `bls/hash_to_curve.py:146–158` map to `isoMapG1Ref` and `mapToCurveG1Ref` in the same module. | Complete cross-products retain the extra x-denominator z and raw zero-z outputs. |
| Private G1 effective map | EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:148` at `59c1473d` maps to `mapFpToG1Ref` for the map and single clearing only. | Same-module controls check complete cleared triples and test-only 128-byte projections against the locked finite and pinned kernel observations (EthCurve §4). Byte refinement, wrapper wiring and field installation remain open. |
| Private G2 square-root division and SSWU | Locked py-ecc `optimized_bls12_381/optimized_swu.py:66–115,125–148` and `fields/optimized_field_elements.py:435–450` map to `sqrtDivision`, `etaRoot` and `sswuG2Ref` in `STFSpec/Curve/Internal/BlsG2MapReference.lean`. | Same-module controls check complete auxiliary triples for all four primary roots and four eta candidates, exceptional denominator repair and the parity lanes. |
| Private G2 3-isogeny and uncofactored map | Locked py-ecc `optimized_bls12_381/optimized_swu.py:152–170` and `bls/hash_to_curve.py:91–92` map to `isoMapG2Ref` and `mapToCurveG2Ref` in the same module. | Complete cross-products retain every homogeneous coefficient, including the final zero in the x denominator. Raw zero-z controls check the literal result. |
| Private G2 effective map | EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:148–151` at `59c1473d` maps to `mapFp2ToG2Ref` for the map and single clearing only. | Same-module controls check complete cleared triples and test-only 256-byte projections, including the valid fixture that first reaches infinity during clearing (EthCurve §4). Byte refinement, wrapper wiring and field installation remain open. |
| BLS12-381 compression diagnostics | Locked py-ecc `bls/point_compression.py:80–117` and EthCurve R9 map to the four `CompressError` cases in `STFSpec/Curve/CompressError.lean`. | `KzgErrorControls.lean` checks every constructor through the Curve facade and the KZG carrier. |
| Private BLS12-381 compressed G1 decoder | Locked py-ecc `bls/point_compression.py:43–55,80–117` maps to `decompress` in `STFSpec/Curve/Internal/BlsG1CompressionReference.lean` (EthCurve R9). | Same-module controls check all flag triples at zero and nonzero payloads, the canonical coordinate boundary, the square-check failure, both finite ordinate signs and all three output coordinates. |
| Private BLS12-381 G1 key validation | Locked py-ecc `bls/ciphersuites.py:113–125` and `bls/g2_primitives.py:34–35,54–56` map to `keyValidate` in `STFSpec/Curve/Internal/BlsG1CompressionReference.lean` (EthCurve R9). | `keyValidate_iff` states the exact decoded, finite and subgroup conditions on every 48-byte input. Same-module controls check false on all decoder errors, canonical infinity and finite points outside the subgroup, and true on both signs of the generator and its double. |
| KZG input diagnostics | The R5/R6 carrier `STFSpec.Pairing.Kzg.KzgError` retains the length label and the original Curve diagnostic. EELS `crypto/kzg.py:77–112,127–149` owns the validation stages. | `KzgErrorControls.lean` checks both payloads and all nominal variants through the Pairing facade. The composed validation sequence remains open. |
| Private KZG scalar validation | EELS `crypto/kzg.py:96–104` maps to `bytesToBlsField` in `STFSpec/Pairing/Internal/KzgScalarReference.lean` (EthPairing R5 and §3). EthField owns the untyped decode `PrimeFieldRef.ofBytesBE?`. This private 32-byte adapter applies the same admission, `PrimeFieldRef.ofNat?`, to the value of the word and maps `none` to the `fieldElementTooLarge` diagnostic. | `bytesToBlsField_eq_ok_iff` states exact canonical success for all 32-byte inputs. Same-module controls check complete values for leading-zero and high-byte inputs and the last two values below the modulus. Over-bound cases check the exact `fieldElementTooLarge` diagnostic against assertion-active EELS. |
| Private KZG G1 admission | EELS `crypto/kzg.py:77–85,139–149` at `59c1473d`. Private `validateKzgG1With` in `STFSpec/Pairing/Internal/KzgScalarReference.lean`. | Same-module controls check canonical infinity, reached compression or scalar failure, noncanonical decoded infinity and subgroup rejection. The success law gives the exact admitted point. The public validator and selected Curve provider remain open. |
| Private ordered KZG input preparation | EELS `crypto/kzg.py:139–149` maps to `prepareKzgInputs` in `STFSpec/Pairing/Internal/KzgScalarReference.lean` (EthPairing R5 and §3). The supplied G1 decoder reads the commitment and the proof, and `bytesToBlsField` reads z and y, in source order. | `prepareKzgInputs_eq` gives the first reached failure or the four decoded values. Five same-module guards with a control G1 decoder check each failure position and the complete successful tuple. The private R6 action accepts a supplied Curve decoder. The concrete decoder binding remains open. |
| Fixed KZG setup point | EthPairing R7 and §3. EELS `src/ethereum/crypto/kzg.py:62,164` at `59c1473d` map to `Kzg.setupG2Monomial1Bytes` and the executable private `tauReference` in `STFSpec/Pairing/KzgSetup.lean`. | `KzgSetupBytesControls` checks the width and all 96 bytes through the public facade. The owner guard evaluates `tauReference` against its six literal coefficients, and the private `tauReference_certificate` proves the recompression to the setup bytes and the finite, curve and order conditions. The decoder comparison is out of tree, and the selected-carrier comparison remains open. |
| Signature error carrier | EthCurve §§3–5 supply `SignatureError` in `STFSpec/Curve/SignatureError.lean` for R10 and R11 results. EELS `crypto/elliptic_curve.py:47–74,123–131` gives the wrapper exception boundaries. | `SignatureErrorControls.lean` checks the four nullary constructors and their order through the Curve facade. Caller routing remains open. |
| Direct secp256k1 recovery | EELS `src/ethereum/crypto/elliptic_curve.py:26–76` at the pin and the bundled recovery source in EthCurve R10 map to `Secp256k1.recover` in `STFSpec/Curve/Secp256k1Recovery.lean`. | `Secp256k1RecoveryControls.lean` checks all 64 bytes of six recovered keys and the reached rejection branches. EthCurve §7 records the private arithmetic laws and remaining concrete group obligations. |
| Raw P-256 curve predicate | EELS `src/ethereum/crypto/elliptic_curve.py:134–169` at the pin maps to `P256.isOnCurve` in `STFSpec/Curve/P256Verify.lean` (R3/Q128). | `P256VerifyControls.lean` checks the complete Boolean results on canonical, lifted and off-curve inputs. |
| Direct P-256 verification | EELS `src/ethereum/crypto/elliptic_curve.py:93–131` at the pin and EthCurve R11 map to `P256.verify` in `STFSpec/Curve/P256Verify.lean` (Q128). | `P256VerifyControls.lean` checks complete results on key aliases, ordered rejections, digest boundaries and finite reduced comparisons. EthCurve §7 records the local diagnostic equations and open mathematical law. |
| BLS12-381 G1 effective cofactor | EthCurve R8 and §3 map the locked py-ecc `H_EFF_G1` to `Bls12381.hEffG1` in `STFSpec/Curve/BlsEffectiveCofactors.lean`. | `BlsEffectiveCofactorsControls.lean` checks the complete G1 scalar and its bit width through the Curve facade. |
| BLS12-381 G2 effective cofactor | EthCurve R8 and §3 map the locked py-ecc `H_EFF_G2` to `Bls12381.hEffG2` in `STFSpec/Curve/BlsEffectiveCofactors.lean`. | `BlsEffectiveCofactorsControls.lean` checks the complete G2 scalar and its bit width through the Curve facade. |
| P256VERIFY precompile | EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/p256verify.py:31–90` at the pin maps to the direct `p256verify` entry in `STFSpec/Precompiles/P256Verify.lean`. | `Conformance/Precompiles/P256VerifyControls.lean` checks the complete meter and output, nominal halt, lengths, selected prices and zero queries. EthPrecompiles §§4 and 7 record the complete pinned observations and private laws. Table and caller composition remain open. |
| Private POINT_EVALUATION wire and paid route | EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/point_evaluation.py:43–72` at `59c1473d` maps to the admitted `splitInput` (`:47–51`), `successOutput` (`:69–72`) and private `route` with a supplied verifier in `STFSpec/Precompiles/PointEvaluationWire.lean`. | Same-module controls check all five input windows and all 64 output bytes, ordered nominal rejections, exact verifier arguments and all meter fields. EthPrecompiles §§4–5 and 7 give the exact wire laws, raw-result projection and Q83 witness. Concrete verifier selection and installation remain open. |
| Standalone ECRECOVER | EELS `vm/precompiled_contracts/ecrecover.py:26–64` at `59c1473d` maps to `ecrecover` in `STFSpec/Precompiles/Ecrecover.lean`. | `EcrecoverControls.lean` checks paid and denied actions, complete query and output bytes, and every meter field. EthPrecompiles §§4 and 7 record direct source and reached fixture comparisons and the private Q83 proof. |
| Projective construction and raw negation | EthCurve §§3 and 5 map R2's complete constructor results and py_ecc's exact coordinate negation to `Proj.infinity`, `Proj.ofAffine` and `Proj.neg` in `STFSpec/Curve/Point.lean`. | `PointCarrierChecks.lean` checks complete arbitrary results, both affine variants and raw zero-`z` negation. EthCurveMathlib §7 supplies the generic negation equation. The concrete carrier handoff remains open. |
| Projective predicates | EthCurve §§3 and 5 map R2/R3's zero-coordinate and homogeneous equation tests to `Proj.isInfinity` and `Proj.isOnCurve` in `STFSpec/Curve/Point.lean`. | `PointCarrierChecks.lean` checks the exact branches and both coefficient terms. EthCurve §4 records the pinned a=0 py-ecc cases. EthCurveMathlib §7 supplies the point interpretation on valid inputs. The concrete carrier handoff remains open. |
| Raw projective doubling | EthCurve §§3 and 5 map the Q122 polynomial and its pinned zero-coefficient source specialization to `Proj.double` and its sole `Proj.double_eq` law in `STFSpec/Curve/Point.lean`. | `PointCarrierChecks.lean` checks the signature, local zero-coefficient law and complete integer triples through the facade. EthCurve §4 records the pinned G1/G2 and separate P-256 comparisons. EthCurveMathlib §§4 and 7 check the generic group equation. Concrete field transport and production cost remain open. |
| Raw projective addition | EthCurve §§3 and 5 map the ordered Q123 branches and complete equation to `Proj.add` and `Proj.add_eq` in `STFSpec/Curve/Point.lean`. | `PointCarrierChecks.lean` checks the zero-coordinate and same-cross-`x` branches via the facade and all result coordinates on its finite controls. EthCurve §4 records the pinned comparative controls. EthCurveMathlib §§4, 5 and 7 record `Proj.toPoint_add` in `STFSpecMathlib/STFSpecMathlib/Curve/Model.lean`, its complete facade statement and all six rational controls. Concrete field transport and measured cost remain open. |
| Raw natural scalar multiplication | EthCurve §§3 and 5 map the Q127 recurrence and complete equation to `Proj.mulNat` and `Proj.mulNat_eq` in `STFSpec/Curve/Point.lean`. | `PointCarrierChecks.lean` checks the signature, both base cases and complete raw triples through the facade. EthCurve §4 records the pinned complete results. The concrete R5 field handoff and cost remain open. |
| Supplied-field natural scalar multiplication | EthCurveMathlib §§3 and 7 connect Q127 and R5 to `Proj.toPoint_mulNat` in `STFSpecMathlib/STFSpecMathlib/Curve/Model.lean`. | A separate facade client checks the complete dependent equality. The rational controls in EthCurveMathlib §4 cover both base cases, even and odd recursion, noncanonical infinity and a zero-denominator recursive result. |
| Raw subgroup test | EthCurve §§3 and 5 map R6 to `Proj.inSubgroup` in `STFSpec/Curve/Point.lean`. | `PointCarrierChecks.lean` checks the exact argument order and Boolean results through the facade. EthCurve §4 records the pinned valid and off-subgroup controls. Concrete caller admission remains open. |
| Supplied-field subgroup test | EthCurveMathlib §§3 and 7 map the R6 equivalence to `Proj.inSubgroup_iff` in `STFSpecMathlib/STFSpecMathlib/Curve/Model.lean`. | A separate facade client checks the complete equivalence. EthCurveMathlib §4 records both Boolean and group outcomes at multipliers zero, three and five on a point of exact order five, and at one on a noncanonical infinity. Concrete subgroup orders remain open. |
| Raw projective normalization | EthCurve §§3 and 5 map the two Q124 results and exact laws to `Proj.toAffine` and `Proj.toXY` in `STFSpec/Curve/Point.lean`. | `PointCarrierChecks.lean` checks both complete branches through the facade. EthCurve §4 records the pinned comparisons and reference-provider client. Actual provider bridges remain open. |
| Transaction nonce | EELS `src/ethereum/forks/amsterdam/transactions.py:850–857` at `59c1473d`. `checkNonce` in `STFSpec/Block/Nonce.lean`. | `NonceControls.lean` and EthBlock §4 cover the complete results, all five carriers and sender values beyond their maxima. Inclusion caller checks remain open. |
| MCOPY | EELS `vm/instructions/memory.py:142–175` at `59c1473d`. `mcopy` in `LocalCopy.lean`. | `MemoryCopyControls.lean` and complete source comparisons cover both overlap directions, new zero bytes, unchanged empty windows, and failure before allocation. The private byte law uses the expanded source snapshot. |
| LOG0 through LOG4 | EELS `vm/instructions/log.py:28–86` at `59c1473d`. `logN` in `LogOpcode.lean`. | `LogOpcodeControls.lean` and complete pinned comparisons cover every topic count and underflow prefix. Native checks observe charge, expansion, static failure, and ordered complete topics and data. |
| SELFDESTRUCT | EELS `vm/instructions/system.py:706–778` and `vm/gas.py:54–56,362–456` at `59c1473d`. `selfdestruct` in `Selfdestruct.lean`. | EthVmInstructions §§3, 4 and 7 own the local action, terminal funding laws and 18 controls. `SelfdestructControls.lean` checks beneficiary masking, ordered gas denials, spill, State faults, supplied log values and deletion registration. Five pinned source observations cover successful sweeps. |
| CREATE and CREATE2 handlers | EELS `vm/instructions/system.py:59–171,188–239,242–304` and `vm/gas.py:54–56` at `59c1473d`. `create`, `create2` and their shared creation logic in `Create.lean`. | `CreateControls.lean` compares the parent frames, requests, child entry and ordered State and Keccak observations. EthVmInstructions §§4 and 7 give the 41 pinned cases and private local laws, including the Q132 debit. |
| CALL-family certified fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:369–441,465–704,781–984` at `59c1473d`. `callWithCoordinates` in `STFSpec/Vm/Instructions/Call.lean` and private `callFamilyFetch` in `STFSpec/Vm/Runner/MessageDispatch.lean`. | The four certified cases keep the opening settlement coordinates and the reached output window. The erasure law preserves the complete selected action. Same-file byte guards retain the earlier cases. Composed source and resource gates remain open. |
| CALL-family resume | EELS `vm/instructions/system.py:443–462,588–589,702–703,880–881,983–984`, `vm/__init__.py:218–244`, `vm/memory.py:20–36` and `vm/gas.py:54–56,594–616` at `59c1473d`. `resumeAfterCall` in `CallResume.lean`. | `CallResumeControls.lean` checks the complete frame on supplied settled children and a concrete reached CALL handoff. EthVmInstructions §7 records the private proofs. §4 records eleven pinned EELS probes compared out of tree, which no repository control reproduces. |
| CREATE and CREATE2 complete certified fetch | EELS `src/ethereum/forks/amsterdam/vm/instructions/system.py:59–171,188–239,242–304` and `vm/gas.py:54–56` at `59c1473d`. `createWithCoordinates` in `Create.lean` and `completeCertifiedFetch` in `MessageDispatch.lean`. | The two new cases carry the opening settlement coordinates. The ordinary erasure law covers all 153 recognized opcodes and the complete standalone fetch. Same-file guards retain the earlier 151 bytes. Installed runner and composed acceptance remain open. |
| CREATE and CREATE2 resume | EELS `vm/instructions/system.py:171–185,238–239,303–304`, `vm/__init__.py:218–244` and `vm/gas.py:54–56,613–616` at `59c1473d`. `resumeAfterCreate` in `CreateResume.lean`. | `CreateResumeControls.lean` checks all frame fields for the twelve recorded pinned cases with a supplied settled child. Four raw controls vary price and output. EthVmInstructions §7 records the private laws, including the Q132 credit. |

Use `childCtxOfCreate` with the `.create` request and its strict depth proof.
Execute the child in the world returned by the handler, with the sender nonce
update already applied.
EthVmInstructions §7 gives the complete immutable context. Use `childFrame`
for both R-LOOP-2 entry paths with the suspended parent's
warm sets and the request's grants. EthVmInstructions §3 records the source
slices and §7 gives the entry contract. The runner must prove preservation
through child execution, including precompile dispatch and nested resume,
and connect that proof to settlement and the returned outcome (F11).

EthVmRunner §3/§4/§5/§7 supplies the proof-taking `FrameResult.toChildOutcome`.
Use it at the child handoff after obtaining `ChildSettled` for the exact frame
and error. Pass the outcome, original suspension data and active config to
the matching resume operation (EthVmInstructions §5). For CALL, derive and
pass `hw` from the reached producer's requested-window proof and the child
output (F10, EthVmRunner R-LOOP-2). Restore the reversible transaction state
on child frame error before invoking pure resume. An outer `VmFault` does
not supply a child result. F10 transport, F11 proof production, recursion,
runner integration and the child-return gas bound (G2) remain open.

EthVmRunner §3/§4/§5/§7 supplies `runPrecompile`, its complete local
meter settlement and private facade clients. At Id, successful installed
actions satisfy the bound from Core Q83. The separate law identifying
entry and paid halt settlement assumes the intermediate debit changed
only execution gas. The local Q138 precompile adapter supplies whole-action erasure
under `LawfulMonad`, including Id, after the same lifted restore with the
supplied snapshot. Its return carries the local F11 facts and transports
the opening grant bound independently. The private message selection
supplies the value transfer, the disabled-hit and lookup-miss cases and the
entry snapshot handoff locally (EthVmRunner §7). Their composition into
`processCall` remains open. F10, the composed F11 and F14 handoffs,
installed-provider and progress proofs remain separate.

EthStateWitness §§3–7 supplies the W1 code database with exactly the one-field
`CodeDB` carrier, separate `Authentic` predicate and bare `Monad`/`KeccakQuery`
builder. This slice proves the private ordered list equality, concrete Id
authenticity and complete raw lookup. Private facade clients check the map and
interface, and complete pinned-source tables and a stateful oracle trace cover
raw byte preservation and equal-answer replacement. The backend factory and
whole W1/S2 gates remain open.

| Operation | Source-to-Lean | Checks and remaining scope |
|---|---|---|
| Standalone witness code read | EELS `src/ethereum/forks/amsterdam/witness_state.py:129–137` at `59c1473d`. `CodeDB.getCode` in `STFSpec/StateWitness/CodeDB.lean` (W5, Q133). | EthStateWitness §4 owns the facade guards and source comparisons. Two complete archived inputs exercise the public decoder, ordered builder queries and a code read with the target hash supplied by the pinned trace. Actual provider binding, availability, witness agreement and guest classification remain open. |
| Direct witness storage read | EELS `src/ethereum/forks/amsterdam/witness_state.py:83–127` at `59c1473d`. The caller tests in `STFSpec/Conformance/StateWitness/StorageArchiveGuards.lean` compose the shipped SSZ input decoder, `NodeDB.build`, secured `decodeWitnessToMpt`, pure `lookup` and strict leaf decoders. | EthStateWitness §4 owns the three complete archive cases and their query traces. The actual W3/W4 provider, memo refinement and guest classification remain open. |
| Fixed-context witness read memo | EELS `src/ethereum/forks/amsterdam/witness_state.py:83–137` at `59c1473d`. `ProviderReadCache.Sound` and the private `providerAccount_*` and `providerStorage_*` laws in `STFSpec/StateWitness/WitnessBackend.lean`. | EthStateWitness §7 checks startup, preservation on reached account, storage and code reads, and the complete fresh concrete account and storage results. Runtime composition and S2 remain open. |
| Response-dependent witness read programs | EELS `src/ethereum/forks/amsterdam/witness_state.py:83–137` at `59c1473d` supplies the underlying reads. The private `exactReadObservations_fromEmpty` composes their local laws in `STFSpec/StateWitness/WitnessBackend.lean`. | Same-file controls exercise an absent-account, zero-storage and empty-code sequence and a missing-parent then missing-code sequence. The proof compares complete ordered replies and preserves cache soundness. Whole runtime composition and S2 remain open. |
| Mathematical agreement on reached witness reads | EELS `src/ethereum/forks/amsterdam/witness_state.py:83–137` at `59c1473d`. Private `fullCachedRead_observations_of_success` in `STFSpec/StateWitness/WitnessBackend.lean`. | For a sound opening cache, successful reached reads under the Q57 lookup model agree with the mathematical program on the result and complete ordered observations. The reached cache remains sound. EthStateWitness §7 records the local premises. |
| Recorded roots of witness reads | W7, EELS `src/ethereum/forks/amsterdam/witness_state.py:96–137` at `59c1473d`. Private `recordedReadProgramRoots` and `recordedReadProgramRootsFromEmpty` in `STFSpec/StateWitness/WitnessBackend.lean`. | The pointwise laws connect the reached address table to the fresh run's account and storage requests. The same-file control covers repeated reads, a code read and an unvisited address. The actual block read-before-write proof remains open. |
| Direct singleton witness storage replay | EELS `src/ethereum/forks/amsterdam/witness_state.py:151–190,199–202` at `59c1473d`. The caller tests in `STFSpec/Conformance/StateWitness/StorageArchiveGuards.lean` invoke the shipped secured decoder, `mptSet`, `mptRoot` and the account encoder. | EthStateWitness §4 owns seven derived writes, complete successful roots and account leaves, and exact first-failure checks before the account rewrite. The actual replay caller, memo and generic effect correspondence, F7 and S2 remain open. |
| Concrete witness replay preparation | EELS `src/ethereum/forks/amsterdam/witness_state.py:151–178` and `src/ethereum/forks/amsterdam/incremental_mpt.py:445–463` at `59c1473d`. The private `replayBlockDiffPrefix` in `STFSpec/StateWitness/WitnessBackend.lean` uses the shipped read provider, secured decoder and incremental setters. | EthStateWitness §§4 and 7 own the positive archive controls and the private order, first-failure and cache laws. Production scheduling, provider binding and generic effects remain open. |
| Complete supplied witness replay observation | EELS `src/ethereum/forks/amsterdam/witness_state.py:87–94,102–110,151–202` at `59c1473d`. Private `tracedReplayPreparation` and `tracedSuppliedRoot` in `STFSpec/StateWitness/WitnessBackend.lean`. | Erasure gives the complete typed result and both reached tables. Same-module guards check a cleared patch, a cold and a recorded uncleared patch, and a missing original parent. On complete success, the private `tracedSuppliedRoot_success_keys` gives the reached preparation keys followed by exactly the supplied implicit address keys. The supplied schedule, exact EELS error correspondence and production order retain their W8 premises. |
| Concrete implicit witness replay on a supplied order | EELS `src/ethereum/forks/amsterdam/witness_state.py:179–190` at `59c1473d`. The private `replaySuppliedImplicit` and `replaySuppliedRoot` in `STFSpec/StateWitness/WitnessBackend.lean` use the W3 reader and incremental setter and compose preparation and finalization. | EthStateWitness §§4 and 7 own the positive root and cache controls and the private first-failure and continuation equations. The caller supplies the eligible addresses. Production F7 order, the provider binding, the guest composition of the setter projection and generic effects remain open. |
| Typed root result of supplied witness replay | W9, EELS `src/ethereum/forks/amsterdam/witness_state.py:151–202` and `src/ethereum/forks/amsterdam/incremental_mpt.py:405–442` at `59c1473d`. Private `projectWitnessReplayError` and `replayRootWithError` in `STFSpec/StateWitness/WitnessBackend.lean`. | `replayRootWithError_run` keeps the successful root and the complete reached cache and projects only the first failure. Setter diagnostics keep the exact missing or unresolved hash, and a malformed setter reports the root of its stage's acquisition. Out-of-tree controls cover missing and malformed fresh storage roots, unresolved collapse and a complete sibling witness. The repository does not commit these controls. Production F7 order, the provider binding and the guest O4 composition remain open. |
| Recorded roots through implicit replay | W7, EELS `src/ethereum/forks/amsterdam/witness_state.py:102–110,180–200` at `59c1473d`. Private `implicitKeepsUnlistedRecord` and `orderedExplicitRootAfterImplicit` in `STFSpec/StateWitness/WitnessBackend.lean`. | The first law preserves the recorded root at each address outside the supplied implicit order, for any initial cache and whether replay succeeds or fails. The second gives the same explicit storage-root selection before and after implicit replay when no address in the order has an explicit account change, which the EELS guard at line 182 ensures by construction. Production F7 order and the actual block read-before-write proof remain open. |
| Ordered W3 address observation through implicit replay | W8, EELS `src/ethereum/forks/amsterdam/witness_state.py:102–104,180–184` at `59c1473d`. Private `reachedReadKey` and `tracedSuppliedImplicit` in `STFSpec/StateWitness/WitnessBackend.lean`. | The observer records each address key after successful original-parent read-trie acquisition and stops at the first failure. Erasing the keys gives the complete `replaySuppliedImplicit` result and reached tables. The first-failure and append laws keep the reached keys, and a sound memo with a successful fresh acquisition gives the exact key. On success, `tracedSuppliedImplicit_success_keys` gives exactly one key per supplied address in order, with repeats. EthStateWitness §4 owns the two-account and missing-parent control. F7 order and the Q55 query trace remain open. |
| Archived mixed witness replay | EELS `src/ethereum/forks/amsterdam/witness_state.py:139–202` at `59c1473d` and the pinned Amsterdam `test_max_stack` SSTORE case. The private control in `STFSpec/StateWitness/WitnessBackend.lean` passes archived witness nodes and the reached diff to `replaySuppliedRoot`. | EthStateWitness §4 owns the complete post-state root and empty read memo checks for two supplied orders. The control covers that archive projection. Production scheduling and provider binding remain open. |
| Concrete witness replay finalization | EELS `src/ethereum/forks/amsterdam/witness_state.py:192–202` and `src/ethereum/forks/amsterdam/incremental_mpt.py:405–442,824–849` at `59c1473d`. The private `finalizeBlockDiff` in `STFSpec/StateWitness/WitnessBackend.lean` uses the shipped account encoder, incremental setter and root commitment. | EthStateWitness §§4 and 7 own the successful archive controls and the private order, first raw failure, final commitment and cache laws. Production scheduling, provider binding, setter error projection and generic effects remain open. |

EthVmCore §3/§4/§5/§7 supplies exactly the raw VmWorld carrying one complete
State.TxState m and the VmM StateT-over-ExceptT VmFault alias. Private facade
clients check arbitrary whole transaction retention, reconstruction/replacement,
the exact constructor/projection/alias/run types, a contravariant non-Monad
constructor and arbitrary supplied underlying action. Complete Id controls retain
success values/worlds and arbitrary faults, including nested witness errors after
put. No authored public carrier law, default, instance or extra world field is
supplied. The separate functional liftState and its sole public literal run equation
are owned by the same Core sections: Monad only, complete action routing on world.tx
and full StateError wrapping, with no returned world on failure. Private facade
clients cover complete arbitrary Id values/states/errors, read/replace/read, skipped
continuations, complete lawful ordered effects and outer Option failure. Underlying
effects and failures stay in m; no rollback is inferred. Initialization,
remaining tracker operations, VM integration of EthState R24, observation
lifetimes, actual handlers/runner,
remaining State/source obligations, generic D5/S1/S2/W1, F6 refinement, F7, runner settlement
proof production (F11), fuel/guest and C1–C4 remain open.

EthStateless §3–§7 supplies the exact raw StatelessInput over the actual
NewPayloadRequest, ExecutionWitness and Base.U64 providers. Private ordinary
clients check the exact constructor/projection types, arbitrary whole-field
construction/reconstruction/determination and each independent update with both
siblings retained. Complete nested finite controls retain every byte/word/array
occurrence, including empty/duplicate/reversed/unequal arrays, malformed/oversized
raw bytes and zero/max/asymmetric chain IDs. CONTRACT §2/O5 and P1 determine this
module's input hint retirement; other owners' X16 migration stays separate.
The actual input dictionary and exactly three Q81 certificates are supplied there.
Private clients prove complete actual count recovery and the 16-byte outer head/
emitted starts. Ordinary structural support reflection and complete interpreted
48-input/385957-byte controls compare raw/model/both recovery paths/re-forwarding
and actual encoded bytes. Reverse supplies independent actual child WT and success.
Every recursive Q80 start bound remains; there is no final witness cap or root-count
premise. The co-located private generic public-law size foundation in EthStateless
§3/§4/§7 proves actual encoded length, supported fixed width and the exact layout
fold length, with ordered child certificates and 30-case/183-byte controls. It
retains the entire raw Q80 domain. The same private module supplies actual raw
request-size formulas, operation-local encoded-size laws, fixed classifications and
inherited child/member support, raw count/leaf bounds and their operation-local
encoded forms, with ordinary symbolic probes. Actual input Serializable projects
request support and bounds the later witness start strictly below 2^32.
EthStateless §7 owns their exact statements and hypotheses, including complete
canonicality for the selected R2 input decoder. `decodeAdmittedInput` supplies
the request `Rootable` bridge. The private byte entry uses it through
witness preparation (§§3–4 and 7). The raw-value R3 interface, O2,
source-host agreement, whole-guest integration, F20/D5, fuel, backend,
security and resource obligations remain open in EthStateless §10.

EthStateless §3/§4/§5/§7 supplies exactly the nineteen-field ExecutionPayload
and four-field NewPayloadRequest raw structures, reusing actual Block.Withdrawal
and ExecutionRequests providers. Private complete arbitrary facade clients check
every constructor/projection type, reconstruction/determination, all 23 independent
updates, complete nested byte/word/ordered observations and public conversions.
Whole finite controls retain independent asymmetric/zero/max fields, oversized and
malformed opaque bytes, empty/duplicate/reordered arrays, unusual version bytes
and every sibling through updates. Raw storage supplies no schema, validator,
hash, failure, effect, cap, public helper/law or readiness result. The actual Payload
and NewPayloadRequest dictionaries and exactly three Q81 certificates each are
supplied there. The request descriptor delegates actual children;
composed child validity and reverse WT-plus-success remain explicit. Private clients
establish CountRecoverable and exact 44-byte outer head/emitted starts; ordinary
support proofs and complete 96-case/365636-byte mathematical controls remain separate
from source-host agreement, standalone raw decoding, the raw-value R3 interface and
guest/resource/readiness. The selected R2 decoder reads these members through the
actual schemas (EthStateless §7).
The remaining obligations stay with EthStateless §10.

EthStateless §§3–5 and 7 supplies `PayloadError` for R7, using EthBlock's
complete `TxDecodeError`. The private checked handoff preserves preparation
effects and passes the prepared block's U64 gas width to its supplied action.
`executePreparedPayloadGasWidth_erases` in `STFSpec/Stateless/PayloadHeader.lean`
erases that proof over the complete checked action. A `#guard` in the same
file checks the maximum gas value and indexed empty-wire rejection. The
actual block consumer and guest execution remain open under EthStateless §10.

EthStateless §3/§4/§5/§7 owns the five supplied nominal raw execution-request item
carriers, with all 17 independent Base fields and their identity models. Private
facade clients prove arbitrary full construction/reconstruction, every independent
update, complete observation injectivity and Base checked recovery/size/range
properties. Whole finite controls retain every byte/word and all sibling fields.
These carriers add no admission, public helper/law/instance or amount conversion.
The five actual Q81 item dictionaries and fifteen ordinary certificates are
supplied there, with private actual Serializable/CountRecoverable/full-wire
clients and complete 681-input/100476-byte mathematical controls.
The raw five-array ExecutionRequests aggregate is also supplied there, with private
complete arbitrary construction/reconstruction, determination, independent updates
and public Array conversion recovery. Whole finite controls retain complete ordered
item observations, empty/unequal arrays, duplicates and independent field changes.
The actual aggregate Q81 dictionary and three certificates, with private complete
CountRecoverable/Serializable/full-wire clients and 80-input/150780-byte mathematical
controls, are supplied there. The private byte entry roots the admitted request
using the proof from `decodeAdmittedInput` (EthStateless §§3 and 7). Standalone
raw decoding, the raw-value R3 interface, source-host agreement, payload
validation and whole-guest composition remain open in EthStateless §10.
No execution, resource, security, cost or readiness gate closes.

EthStateless §§3–5 and 7 supplies `encodeExecutionRequests` through the
Stateless facade. EELS `execution_engine/requests.py:148–170` specifies
ordered nonempty groups of complete fixed items. The ordinary byte model and
facade controls cover the tag order and whole group bytes, including repeated
items. Selected pinned records and constructed controls supply the source
checks in EthStateless §4. `payloadHeader` hashes the encoded groups. The
inverse parser, guest integration and cost measurements remain open.

EthBlock §§3–5 and 7 supply the raw transaction access entry. Private facade
clients verify its constructor, projections, reconstruction and independent
field updates. Two interpreted controls compare every address and slot byte,
including an empty array and an unsorted array with a repeated slot. EthBlock §10
records the remaining transaction inclusion and state-access integration.

EthBlock §§3–5 and 7 supply `calculateMaxGasFee` through the Block facade.
Private clients prove the complete product for all five variants. Twenty
interpreted cases compare the pinned results, including limits that differ
from the stored gas and products wider than 256 bits. The inclusion call
and its ordered checks remain open (EthBlock §10).

EthBlock §§3–5 and 7 supplies the Q106 effective gas-price type, helper
and sole complete ordinary law through the Block facade. Private controls
cover all variants, both local failure forms and the capped priority
boundaries. The pinned source comparison retains the reached premise for
both formatted operands (§7). The inclusion caller must supply the actual
index and preserve the order of the surrounding R-CT checks (§§2.5 and 2.12).
Caller composition remains open.

EthVmCore §§3–5 and 7 supply the Q110 gas-capacity helper and complete
law on the three subtraction bounds. Private controls check the capped
execution request, full state and blob requests, comparison priority,
exact fits and unused policy fields. Source evidence checks the three
earlier subtractions (EthVmCore §4). The private R-CT caller carries the
admitted blob request, supplied maximum and counter bounds into the
capacity check. Its equations give the indexed failure and the first
sender read after success (EthBlock §§2.5 and 7). The actual counter
transitions and B8 maximum transport remain open.

EthBlock §§3–5 and 7 supply the raw `IntrinsicGasCost` carrier through the
Block facade. Private clients check exact construction, both projections and
reconstruction. EthBlock §§5 and 7 supply the Q111
`calculateIntrinsicCost` operation and sole complete result law.
EthBlock §4 records full-result checks with both selected calldata
prices and repeated access-list and authorization occurrences. Actual
inclusion and settlement remain open in EthBlock §10.

EthBlock §§2.4, 3, 5 and 7 supply the Q113 static admission operation
and its two ordinary laws. Section 4 records pinned comparisons of
both caps, the guard order, the four exact reason values and the
complete successful cost. The success theorem gives both execution
bounds for allocation and floor-versus-transaction for settlement.
Actual inclusion and caller proof transport remain open in EthBlock §10.

EthBlock §§3–5 and 7 supply the four-field raw R-BLK carrier. The private
facade clients and six complete interpreted and pinned constructor observations
are in EthBlock §4. R-EB owns the later ommer check. Its receipt-certified
body entry uses the admitted state and initial output. It carries proofs
that the still-empty receipt values are produced, that cumulative gas starts
at zero and that the environment's gas limit is the header's. The complete
erasure equation preserves the checked block action.

EthBlock §§3–5 supply the six raw R-BAL records and the outer array alias.
Private public-facade clients verify whole-field construction, reconstruction
and independent updates. Complete interpreted controls retain empty sequences,
unsorted and duplicate nested entries, repeated outer positions, every byte
and the nominal numeric bounds. The six Q98 forward RLP models and complete
wire controls are supplied in EthBlock §§3–5. The outer array uses the existing
ordered List encoder. Standard source wire correspondence retains assembled Q47
and the source host premises. EthBlock §§3–5 also supply the typed hash, private
complete action, Id and trace clients, and complete finite preimage and digest
controls. EthBlock §§3–5 and 7 supply the standalone Q101 validator.
The private equations relate each slot union and its cardinality to the
complete quotient result. `BlockAccessListGasLimitControls.lean` checks
both rejection fields at independent positive prices, including values
above the word width. Section 4 records the pinned threshold and source
order controls. The body still needs to reach validation after requests
and BAL construction, with the selected price and its positivity proof
(§2.8). Typed decoding, builder invariants, caller proof transport and
execution remain open (EthBlock §§6 and 10).

EthBlock §§3–7 supply the BAL builder carrier, empty initializer and
standalone index update. Private equations and controls check every field,
the `U32` boundary and the account memo's distinction between captured
absence and a missing key. EthBlock also supplies the ten Q112 raw
mutations. Private equations check explicit index selection, complete
table changes and the nonempty-inner-slot invariant. EthBlock §4
compares 46 raw snapshots with both pinned source modes. Both R-BAL
materialization operations are supplied. Private equations check address,
slot and index order, exact read membership and the block read folds.
`BalBuilderOutputControls.lean` and EthBlock §4 cover complete results
and wire comparisons. The Q118 updater captures first-use memos for both
account and storage values (EthBlock §§3–4 and 7). EthState §7.5 supplies
the post-BAL State stage. Composing the updater and that stage in the
actual body and transaction callers remains open.

EthBlock §§3–5 supply the raw `BlockOutput` record under D27. Private Block
facade clients check construction, complete readback and reconstruction, and
each independent field update. EthBlock §§3–5 and 7 supply the raw
`BlockAcc` product. Its private clients cover all three components
and complete reconstruction without a monad instance. Initialization
and block execution remain open (EthBlock §10).

EthBlock §§3–5 and 7 supply the raw R-TX records, `Transaction` and
`BlockTx` under Q104. The private Block facade clients prove whole-field
construction and reconstruction and exact sum payload equality. Ten finite
comparisons cover all fields against the pinned EELS records. Separate
interpreted controls cover both raw block entry arms. The R-TX-ENC
encoder returns a complete legacy record or one tagged typed RLP body.
EthBlock §4 gives the full source controls and §7 keeps Q47 on the whole
typed item. The R-TX-DEC decoder preserves legacy identity, selects the typed
schema and returns the complete local diagnostic. EthBlock §4 records ten
complete pinned field comparisons, the dispatch checks and the ordered failure
controls. R-HASH supplies six nominal signing operations and a full transaction
hash. Each returns one exact Keccak query action. EthBlock §4 records the
complete pinned source and archive transaction comparisons. EthBlock §10
owns the remaining transaction and block obligations.

EthBlock §3/§4/§5/§7 owns the supplied raw R-BLK Withdrawal carrier. Its private
public-facade clients check all constructor/projection types, arbitrary complete
construction/reconstruction, equality determined by all four fields and each
independent update. Interpreted controls retain all three unsigned values and all
twenty address bytes, including zero/max words and asymmetric addresses. No raw
admission or processing premise follows from raw storage. The separate actual
Q81 Withdrawal dictionary and its three external certificates are supplied there.
Private facade clients derive actual Serializable/count support and the complete
wire layout through public laws. Whole-value controls compare 44 independent
mathematical inputs and all 1936 bytes, with 34 local malformed-value guards.
Typed source-view scope adds no arbitrary Python/coercion/cache/host claim or
public off-WT guarantee. EthBlock §3/§5/§7 separately supplies the direct forward
RLP reference instance, private all-input model/domain/wire/size clients and 50
complete mathematical controls covering all 2198 wire bytes. Raw/guest decoding,
root laws, Q53 root-input composition and execution/resource/readiness gates
remain open. EthBlock §§3–5 also supplies Q97 and private complete dictionary,
activation, storage and preparation controls.

EthBlock §3/§4/§5/§7 also owns the three raw-header forward RLP instances.
Their intentionally public models retain all 23/21 fields and dispatch the actual
parent variant. Private clients compose Base/Codec laws for full wire, sizes,
long outer lists and the conditional raw inverse on complete assembled Encodable.
The 133 interpreted mathematical controls retain every input/model/wire byte.
The full-state history observer supplies the latest-header hash.
EthBlock supplies the typed header readers (Q141), and EthStateless R4
supplies the ordered fallback. The private R-VH `validateHeader` supplies
header validation and parent-hash authentication inside private
`prepareBlockEntry`. The public block and guest callers remain open.
Source-runtime and native encoder comparison remains open. The resource gates
also remain open.

EthBlock §§3–5 and 7 supply the standalone Q103 header gas-limit Bool, private
whole-result and two-field equations, and facade controls. Q114 supplies
the standalone base-fee calculation with private result and decrease laws.
Private `validateHeader` first runs private `checkHeaderBeforeParentHash`,
which reaches the Q114 helper through private `headerBaseFee`. The helper
rejects with `.header .gasLimit` when the Q103 Bool is false.
`checkHeaderBeforeParentHash` propagates that rejection and compares the
returned fee with `header.baseFeePerGas`.
The Amsterdam proof construction and the public block caller remain open.

EthField §§3–5 and 7 supplies the raw quadratic dictionary and
coefficient carrier. `QuadraticCarrierChecks.lean` checks complete
construction, projection and reconstruction through the Field facade.
The pinned source comparison checks coefficient order and the
selected `beta` in the BN254 and BLS12-381 carriers. The same Field
facade supplies the three componentwise operations and private
complete-result and exact signature clients. Twelve cases from the
pinned optimized quadratic providers compare all 36 result pairs.
EthField §§3–5 and 7 supply Q126 multiplication and its complete
raw law. Private clients check the raw order and grouping, sixteen
pinned pairs and four synthetic residue pairs. Provider algebra, the
remaining extension and tower operations, group operations and cost
remain open. EthField §4 records the private complete-pair checks
and controls for the supplied conjugation.
EthField §§3, 4 and 7 supply private flat product references for
BLS12-381 and BN254, each with a canonical-output proof and two
reduction laws. They also supply the tower product equation for each
curve and the BN254 basis inverses. In-tree guards check complete
products and round trips. The py-ecc comparisons in EthField §4 are
out of tree.

The eight exact natural moduli are supplied by EthField §3, in a separate leaf
reexported by the public Field facade. Private clients check complete `Nat` literal
equalities; complete guards/interpreted/native observations distinguish base/scalar
values and elementary widths/ranges/residues against authenticated pinned source.
No new public law, field instance, alias, primality/square-root metadata, backend,
replacement, resource/C1–C4 or whole-module/readiness gate is discharged.

The bounded initial natural-reference carrier is supplied by [EthField
§3/§5/§7](modules/EthField.md#supplied-initial-natural-reference-carrier). It admits
every modulus greater than one and arbitrary unread square-root metadata. Exactly five
operations, six ordinary observer laws and actual DecidableEq/zero-default/
canonical-Nat Repr families are supplied. Private facade-only clients derive checked
rejection, ordinary/checked roundtrips, success preservation and equality recognition.
The complete 42-row controls run under all three metadata choices with actual pairwise
equality; original optimized FQ synthetic parameter-class comparisons are distinct from
original EELS concrete-field globals, and checked admission is mathematical support with
zero original checked-helper executions. Basic reference add/sub/neg/mul/isZero, five
ordinary observer laws and four delegating operator instances are additionally supplied
there, with generic signed-model/cancellation clients and complete
small-pair/reducing/literal controls under arbitrary metadata. Its complete
interpreted/native observations agree with both authenticated original normal/optimized
streams on the independently frozen catalogue (EthField §4), retaining full raw
constructor inputs and every named/notation result. The separate reference-power leaf
also supplies exactly pow/toNat_pow/direct HPow, with an ordinary all-Nat-exponent
proof, generic public-law clients, 4,863 complete finite controls and full 48,696-row
interpreted/native comparisons per mode against both original streams and fresh original
replays (EthField §4; those comparisons are out of tree and not reproducible from this
repository). This admits every p>1 and arbitrary unread metadata, without a public
powMod-zero choice. The separate canonical-sign leaf supplies exactly sgn0/sgn0_eq,
admitting every p>1 and arbitrary unread metadata. Public-law clients derive Boolean
recognition, zero/one, construction parity and metadata irrelevance without equating
differently parameterized carriers. Its 945 finite controls are checked in tree; its
complete 2,298-row interpreted/native observations per mode, which agree with both
original normal/optimized streams and unchanged-producer replays, are out of tree and
not reproducible from this repository. EthField §3/§4/§7 owns the exact scope and
evidence limits. The separate checked-reference decoder supplies exactly ByteArray
ofBytesBE? and its complete ordinary success iff, with public-law
rejection/range/zero/leading-zero/positional/metadata clients. Its 762 literal rows (665
distinct inputs), each checked under three metadata choices, are in tree; its finite
interpreted/native comparisons of the same rows are out of tree. Original typed KZG/BLS
results retain assertion-mode and exact-width correspondence premises; EthField §3/§4/§7
owns these claims and limits. The Q89 reference encoder and its three ordinary laws in
`STFSpec/Field/ReferenceEncode.lean` supply exact-width encoding and the checked decoder
round trip on every individually fitting input. `ReferenceEncodeGuards.lean` checks the
whole output and round trip under three metadata choices. EthField §§3–4 record the
32-byte BN254 and 64-byte BLS12-381 source widths and controls. BN254 ECADD and
ECMUL use the encoder at width 32 (EthPrecompiles §§3 and 7). Other point formats
and resource measurements remain open. The separate Q86 inverse leaf supplies the ten authored
public declarations and two finite graph constructors owned by EthField §5/§7, with
ordinary totality, uniqueness, complete executable/model, range, zero and local gcd-unit
proofs. Private facade-only clients and all 2,055 in-tree complete controls retain every
composite nonunit result and arbitrary metadata; the per-mode interpreted/native
observations of the same rows are out of tree. Full comparison against all four sealed
and four fresh original 685-row streams uses the explicit reducing-input bridge
(EthField §4; out of tree, not reproducible from this repository). The approved
inverse-only low-remainder totality exception grants no runtime fuel, resource/time
bound or backend permission. The separate reference-division leaf supplies exactly
div/toNat_div/direct Div, composing the existing multiplication and Q86 inverse on every
canonical same-p pair at every p>1. Private facade clients, 54 literal controls and
complete 2,787-row interpreted/native observations preserve all zero/nonunit results and
arbitrary unread metadata; the committed 929-pair baseline supplies bounded
correspondence, while the four sealed original streams and independent complete Bezout
controls behind it are out of tree (EthField §3/§4/§7). The runtime producer reads
input-only rows; the strict full-value comparator and malformed CLI controls are
separate. No inverse/model/policy or ordinary-caller premise changes. Remaining field
operations, executable Montgomery/D6, concrete aliases, backend byte encoding and paired laws,
field/tower/Mathlib and C1–C4/replacement/guest gates remain open.

Read CONTRACT and `reference.toml`, the current decision statuses and DECISIONS dispositions, COMPOSITION, this review, the module's §2/§5/§7/§8/§10 and its providers' laws, the interface findings listed on the module's navigation line (DECISIONS §3), and the module's failure-ledger entries (X1) before implementing. Grouped inventory claims assign responsibility; expand them into a local declaration checklist, recording inputs, result/error types, ordered guards, observations, state effects and source/test references. Resolve `…`, bare structures, inferred/dead branches and undefined error types *in the Lean code* before treating an interface as frozen. The markdown specs are informal (`CONTRIBUTING.md` §5.4) and are not expected to reach that level themselves; where the spec is ambiguous rather than merely informal, raise it as a spec question instead of guessing.

The local SSZ count-recovery seam is bounded by Q87 and
[EthCodec §3/§5/§7](modules/EthCodec.md#local-ssz-count-recovery-q87). It supplies the
actual-value predicate, complete ordinary iff, structural actual-child recursion,
private all-tag controls and symbolic public-law clients. The Q88 raw decoder
supplies the exact success and roundtrip laws. The roundtrip retains Serializable
and CountRecoverable. Source, typed schema, root and guest bridges and the larger
readiness gates remain open.

The generic SSZ schema forward seam is bounded by Q81 and
[EthCodec §3/§5/§7](modules/EthCodec.md#generic-ssz-schema-forward-seam-q81):
five metadata fields, two direct wrappers and two ordinary raw-call equations.
Private facade clients retain actual dictionaries/values and operation-local proofs;
explicit uncertified controls supply full small bytes/roots. Every actual instance
still owes external descriptor WF and both adapter certifications; none is supplied
by this generic carrier. The actual ExecutionWitness dictionary and all three
certificates are supplied by EthStateless §3/§5/§7, with private complete facade
clients, boundary controls and independent whole-wire comparisons in §4.
The five request-item dictionaries and fifteen certificates are also supplied
there, with private actual support/count/layout clients and complete mathematical
wire controls. No raw decoder, aggregate request, guest/resource/security/cost
or readiness gate closes.

EthState §3/§5/§7 owns the supplied raw four-field TxObs carrier, partitioning
TransactionState account_reads/storage_reads/code_reads/created_accounts under
D22/D23. It reuses canonical Base/Q84/Q51 and existing product dictionaries, with
no parameters, normalization, WF, authored public law, default or instance.
Private State-facade clients quantify arbitrary actual sets and prove complete
construction/reconstruction, all four full updates and six disjoint commutations;
public Std/Base laws and complete byte-content controls cover all key domains,
independent pair components, duplicates/unions/misses and retained siblings.
Membership agreement is not raw HashSet equality. Original source records and
copy/restore/incorporation context are read for binding; no EELS function execution
or lifecycle equivalence is claimed. Nominal TxState/StateM are supplied separately;
the standalone R22 action is supplied below. D23 ownership and monotonicity across
rollback, F7, S1/S2/W1 and C1–C4/resource/guest gates remain open.

EthState §3/§5/§7 supplies the exact thirteen-field raw BlockState for arbitrary m
without Monad/hash-query premises: complete PreState, F20 constants, persistent
writes/clears/three B1 order indexes, independent canonical Std read sets and
optional unbounded offset. Private State-facade clients check exact
constructor/projection types, whole eta/component reconstruction, every full update
and disjoint commutations, including a non-Monad type constructor. Complete
independent payload controls retain callback successes/errors, all constant/key
bytes, tombstones/zero/empty inners, raw order maps/counters/duplicate occurrences,
None/Some 0/huge offsets and siblings. State §3 binds the nine EELS fields and the
four deliberate guidance additions. The separate State/BlockInitialization leaf
supplies exactly BlockState.new and its explicit F20 new_consts law without class
premises. Whole arbitrary provider/constants retention and all eleven default
fields are privately verified in the owner; facade proof clients use only
new_consts. Complete independent interpreted `#guard` outputs cover arbitrary
constants, all four 32-byte fields, callback inputs/success/error payloads, empty
B1 maps/counters, None versus Some 0 and retained siblings/providers. Static source
reading fixes the original defaults; no Python runtime/allocation identity is
claimed. Further stable public consumer laws await a named consumer and separately
reviewed contract. No tracker operation or invariant is supplied.
Acquisition/coherence, actual providers/sharing/linear ownership/order history,
D22/D23, F7, D5/S1/S2/W1, replacement and C1–C4/resource/guest gates remain open.

EthState §3/§5/§7 owns the two supplied logical block read predicates and exactly
accountReadSet_iff/storageReadSet_iff. All raw blocks and complete keys are admitted,
class-free; all other fields remain unrestricted. Private facade clients consume
both directions of the public laws, including a non-Monad constructor, and prove
independence under every other field update. Private controls compare complete
independent membership vectors with IDs/full queried key bytes, all byte positions,
high bits, pair components, duplicates, field changes and retained siblings.
Runtime controls transport existing Std membership decidability through the public
iff laws, with no new instance/API. Source fields and incorporation/BAL contexts
are statically bound at the pin; no original tracker execution is claimed. No set
provider, enumeration/order, codeReadSet, raw-set equality or lifecycle/ownership/
monotonicity/resource/whole-State result follows.

EthBase §3/§5/§7 owns Q84's exactly ten canonical Address/Bytes32 table-support
declarations, with legible complete 20/32-digit models, structural streaming and
ordinary all-input executable/reference/canonical-hash equations. All helpers and
public-facade clients stay private. Validate exact names/types/instance identity,
existing actual equality and lawful classes, alias reach and other/variable-width
negative guards. In tree, 19 literal vectors per type compare whole UInt64
executable, reference and actual-hash results as interpreted guards; the
every-bit/byte, random and compiled-mode comparisons are out of tree: nothing for them
is committed, so they cannot be reproduced from this repository. Public Std clients
cover member/insert/union/duplicate/unequal preservation and map lookup/overwrite for
all three observation domains, without a distinct-hash premise. Preserve Q51's Hash32
model and existing expectations. This is functional support only: the raw TxObs and
BlockState and nominal TxState/StateM carriers are supplied separately; D22/D23
lifecycle/ownership, F7 replay failures/observations, actual distributions,
construction/resizing/allocation, replacement and C1–C4 remain separate obligations.

EthBase's `utils/numeric.py:177–208` operation is supplied as
`STFSpec.Base.taylorExponential (factor numerator denominator : Nat)
(h : 0 < denominator) : Nat`, with exactly the two ordinary public zero-factor
and zero-numerator laws owned by [EthBase §3/§5/§7](modules/EthBase.md#implemented-taylor-exponential).
All loop/equation/descent helpers are private; the source-order iterated floors
and arbitrary-natural domain are preserved, with no fuel/error/policy argument.
Eleven ordinary public-only clients and 28 full literal guards are supplied.
EthBase §3 owns the complete interpreted/native target recipe, dated external
source evidence and the committed reader's authentication boundary. Normal and `-O` strict parser runs each pass 122 cases plus 122 actual CLI
invocations, including explicit uniform LF/CRLF acceptance and malformed framing,
field/type/value/order/binding rejection. The private logical lexicographic
measure proves mathematical totality, not DISC-002 practical large-input cost,
stack/cycle feasibility or caller-exception reachability. No broader Base,
G1–G7, EEST/guest or dated §6 readiness claim follows.

The supplied numeric charge, rollback, refund and local transfer algebra's exact source-to-Lean/domain/error/law/test rows
are owned by [EthVmCore §3/§7](modules/EthVmCore.md#3-eels-source-map). Its ordinary
public-only clients and complete controls retain all fields, signed refunds, both spill
pools, raw unusual meters and unbounded amounts, plus complete nominal exception
payloads. Numeric helper correspondence excludes diagnostic trace wrappers and frame
settlement; the `check_gas` holder is only its meter-field projection. The three new
rollback helpers preserve Φ; ordinary restore retains committed spill while entry
restore returns both pools. Their eight laws use exactly the source assertion proof
arguments, with source-only invalid probes retaining assertion order and all fields.
Refund/repay preserve Φ and B/q/C on every raw meter, with min-based complete equations,
zero-credit neutrality, universal repayment exhaustion and idempotence. Public clients
compose actual providers and prove conditional charge/refund inversion under local initial
pending spill zero; the unconditional claim has a full-field counterexample. The source
repayment assertion is a postcondition, without a new input proof or failure.
The eight local transfer laws retain every untouched field, account for returned
value-first grants, and prove exact potential effects: forfeit retains C under S=0,
withhold removes only its returned execution grant, drain preserves Φ, and restore
adds its execution amount. Public clients derive retained E/64 and complete saved-amount
withhold/drain/restore inversion; actual rollback post laws supply the forfeit premise.
Thirty complete return/meter controls and three source-only invalid-forfeit probes
retain the original assertion before mutation (EthVmCore §3). No actual CREATE return or child settlement
claim follows. Signed refund addition and the standalone scalar maximum supply four
additional unconditional ordinary laws. Public-only clients derive complete Nat-field
retention, signed zero/composition/inverse and actual rollback/reset order, plus both
complementary-share equations. Twelve complete signed cases and fourteen scalar cases
include R>B, both spills, cancellation, rounding boundaries and beyond-U256 values.
The source adapter projects only the exact original refund AugAssign (EthVmCore §3) on distinct
typed parent/child meters with unchanged child; it does not replay whole incorporation.
The unchanged scalar helper is called directly. Normal/-O complete-frame parsing rejects
boolean/float substitutes and malformed streams. No top-level refund sign, storage
history, source caller assertion, or message-call affordability/stipend theorem follows.
Q61 supplies the `txStateGasUsed` observer and single ordinary signed equation
on only the local baseline-to-grant proof. Public-only clients derive insensitivity
to execution gas/refund/baseline with separate proofs, additive spills, grant/reservoir
order and a valid negative witness. Twenty complete literal guards and strict normal/`-O`
whole frames include negative/beyond-U256 returns and unchanged full meters. Authenticated
original comparison passed twenty direct unchanged helper calls with exact builtin `int`
results and three source-only assertion-597 cases, all with unchanged complete meters
and source/runtime identities; no invalid Lean proof or other original helper replay. Caller
reachability, remaining operations and transaction conservation remain open. G1, G2–G7,
the VmFault ledger, F11 producer proof, resource checks and guest/EEST gates remain open.

The bounded Stack slice's seven source/model rows and ten ordinary public laws (Q82) are
owned by [EthVmCore §3/§7](modules/EthVmCore.md#3-eels-source-map). Its private Array
carrier enforces size≤1024 and observes top first. Error iff laws quantify over all
ExceptionalHalt values, so public clients derive successful operation availability
and both conditional inverses with actual Stack equality. Forty-one whole-model
controls cover empty/full transitions, complete returned words/remainders, huge
Nat depths and sequence intermediates. Source correspondence covers only fresh typed
bounded lists and unchanged pop/push helpers; peek is a labelled List-index adapter.
The exchange laws additionally support private public-only availability/size/all-cell,
equal-valid actual identity, commutation and involution clients and 29 complete-model
controls. All-Nat mathematical cases are distinct from original opcode execution;
the pure helper implements no gas/decode/PC behavior. Actual handler order, frame
reachability, compiler allocations and
C1–C4 remain open; this is no whole VM or guest readiness claim.

The raw StateGasCosts/VmLimits/VmConfig data seam is owned by
[EthVmCore §3/§5/§7](modules/EthVmCore.md#3-eels-source-map): the exact existing
four-Nat state inputs, three-Nat limits and three complete record fields, with
six ordinary ext/eta laws and private generic constructor/projection/law clients.
Selected cfg.costs.opcodeAdd congruence retains the complete existing chargeGas
result on the same meter, with arbitrary unused stateCosts/limits; public
success/error laws retain every meter field and the exclusive shortage result.
The raw data interfaces give constructors, projections and the stated data laws.
The Q132 state-gas observers are supplied in `STFSpec/Vm/Core/Config.lean`.
The [EthVmCore source map](modules/EthVmCore.md#state-gas-amount-interface-q132)
binds `NEW_ACCOUNT`, `STORAGE_SET` and `AUTH_BASE` to their observers and
ordinary product equations. `ConfigCallerProofs.lean` checks the complete
three amounts for Amsterdam and separately supplied inputs. The record
keeps its four stored fields. Every supplied caller reads the observers.
The standalone SSTORE charge calculation uses `storageSet`. The standalone
CALL charge, denial credit and failed-child resume credit use `newAccount`.
The CREATE and CREATE2 debit and failed-creation credit, the standalone
SELFDESTRUCT creation charge, the top-level value-transfer and creation charges
and the authorization fold use the same observer. The fold also uses
`authBase`. EthFork supplies the stored Amsterdam values and local depth
equality. The system-transaction reservoir is not implemented. Effective source
binding coherence, full configuration coherence, frame and target
consistency, ordering, resource and VM/guest gates remain open.

[EthVmCore §§3/5/7](modules/EthVmCore.md#3-eels-source-map) owns the raw
`GasCosts` field layout and two ordinary ext/eta laws. The layout includes the
Q135 group and has no defaults, instances, factory or global policy invariant.
The private public-only constructor and law clients are supplied. A selected-cost
client uses `chargeGas` and its public laws to retain the complete result on the
same arbitrary meter when the selected `opcodeAdd` projection agrees. The raw
record is not an opcode handler or a pricing operation. EthFork §§3 and 4 owns
the supplied Amsterdam values and complete observations. EthPrecompiles §§2.3 and 7
owns the private configured MODEXP quote and standalone consumer. Module-derived
maximum placement, BLS index and denominator support (Q136 specifies it as
standalone MSM preconditions), and actual EthFork factory and configuration
coherence remain open. Q132 owns the selected state-gas observer
equations and Q63 owns memory pricing's policy disposition. Broad B8, termination,
resource, C1–C4
and guest readiness gates remain open.

The two scalar immediate decoder APIs and eight ordinary laws are owned by
[EthVmCore §3/§7](modules/EthVmCore.md#3-eels-source-map). They retain actual UInt8
inputs, Nat/ordered-Nat-pair successes and the existing nullary invalidParameter.
Public-only clients derive successful progress, exclusive errors, bounded successor
indices and actual input equality. All 512 complete literal guards and interpreted
target frames agree with authenticated unchanged original helper calls on fresh
pinned U8 inputs; exact result classes, both tuple coordinates, exception args and
unchanged full inputs are retained before nominal projection. Strict normal/`-O`
parsing rejects malformed, reordered, truncated and changed middle results. No
other original helper or handler was replayed. This supplies local decoder
semantics, not native cost, handler/frame, resource, G1–G7 or guest readiness.

The independent `bufferRead` adapter and its three ordinary public laws are
supplied under [EthVmCore §3/§7](modules/EthVmCore.md#3-eels-source-map), using the
existing Base padded-window provider and exact U256.toNat operands. Public-only
clients consume the bridge, complete List/size models and Base's extension law
with its explicit window premise. Thirty-two whole-byte controls and strict
normal/`-O` framing retain huge offsets with small requested outputs. Huge-start
cases do not discriminate endpoint wrapping; the all-domain laws and code/provider
inspection establish the intended Nat semantics. Successful source correspondence
requires actual pinned arguments/dependencies, representable width and successful
allocation. No compiled cost, Memory carrier, R1/C1–C4, G1–G7 or guest claim follows.

Q62’s supplied aligned Memory/local-window contract is owned by
[EthVmCore §5/§7](modules/EthVmCore.md#5-interface), with its handoff in COMPOSITION
§2. Its private carrier, six public APIs and ten ordinary laws are implemented and
discharged using actual Base Bytes, without exposing representation helpers.
Post-write read witnesses are derived from preserved size
and the original local window proof, without an extra semantic premise or helper.
Public-only clients cover full model effects, actual empty-write identity,
empty-any-offset behavior, immutable snapshots and overlap/disjoint reads. Thirty-three
complete native frames agree with frozen literals, and thirty-one mapped frames
agree with the authenticated retained source baseline under strict normal/`-O` parsing,
without source replay. Caller derivations and compiled ownership/cost validation
remain open on their existing domains. No invalid-window completion, runtime error
or global frame invariant is
introduced. BufferRead remains independent; memory pricing’s policy-threading
contract is owned by Q63 and EthVmCore §5/§7; its local implementation/proofs are supplied below, while actual
callers/coherence/resource obligations remain open. This supplies no implementation closure, R1/C1–C4,
L-MEM-BOUND, G1–G7 or guest/EEST gate.

Q63's local pricing slice is supplied by [EthVmCore §3/§5/§7](modules/EthVmCore.md#3-eels-source-map):
two pure VmConfig-first functions, the existing two-Nat result and exactly ten ordinary
public laws. Private source-fold/rounded-maximum refinement proves the seed-aware closed
forms and subtraction validity for every raw coefficient/seed. Public-only clients derive
same-size/permutation/duplicate/subsumed invariance, seed-aware composition using actual
Memory.expand, post-expansion admission, read preservation and admitted write/read witnesses through provider laws.
Forty-two complete literal controls agree with actual interpreted/native observations;
twenty-four pinned-policy rows agree with unchanged authenticated original helpers, actual
source classes, full arguments and unchanged pre/post bytes/bindings. Strict normal/`-O`
comparison and actual CLI LF/CRLF controls check entire frames, not hashes or summary sizes.
Generic-policy controls are target-only; three raw unaligned predictions remain unrun
source-only controls. No returned huge extent is allocated. These local facts do not prove
actual caller/window/payload/config/target coherence, charge/allocation/check ordering,
L-MEM-BOUND, R1/C1–C4, G1–G7, general source-host/resources or VM/guest/EEST readiness.

The supplied Jumpdest slice is owned by [EthVmCore §3/§5/§7](modules/EthVmCore.md#3-eels-source-map):
abstract immutable packed map, existing factory/contains operations and exactly
three ordinary lookup equations. Private all-code/all-Nat packed/reference,
shape/update/padding/finite-support proofs use actual Base.Bytes public bridges;
public-only clients derive PUSH/head/tail, true-hit byte identity/bounds and huge
absence. The unchanged 32 handwritten controls and strict complete-frame/parser
checks are committed. The canonical 940-input catalog, preflight digest and source
packet are external inputs; the reader does not produce or authenticate them.
EthVmCore §3/§4 identifies the dated interpreted/native/retained-source evidence
and its exact scope. Logical bitmap observations remain distinct from private
physical shape proofs. EthVmInstructions §7 supplies the local JUMP and JUMPI ordering.
Code/map/cache provenance, source-host generalization, composed ownership
and cost, C1–C4, G1–G7 and whole VM/guest/EEST gates remain open.

The supplied chronological Log/LogRope slice is owned by
[EthVmCore §3/§5/§7](modules/EthVmCore.md#3-eels-source-map). Its exact existing
raw fields/public constructors/two operations and six ordinary laws have private
all-tree reference/workstack refinement and public-only consumer proofs. Source
rows distinguish the tuple model from unsupplied real LOG/transfer/child/output
operations; no Python rope helper or source replay is claimed. Full 16+6 controls
agree interpreted/native on every payload and saved observation. The dated native C3 record in §4
retains 102 successful process receipts with complete correctness outside clocks,
generated-C measure-erasure/lifetime inspection, deep skew and expanded shared
occurrences, explicit output/root/child cleanup and retained parents. The empty
family shares one dynamic empty subtree across its deep concat spine, and the
shared family repeats one A/B subtree; cleanup/allocations reflect this sharing.
Fixed payload globals and fresh mixed payloads are distinguished. Raw ns,
small-allocation heartbeats and whole-process RSS are scoped diagnostics; combined
construction includes attempted failed-child release and IO holders. General host
stack/exact heap bounds, C1/C4, actual producer/frame/receipt composition, whole
VM/guest gates and dated §6 readiness remain open.

Use these three independent acceptance checks:

- **Reference:** ordered successful and failing behaviour matches the pinned source/dependencies, including the phase that catches each failure.
- **Component:** representation invariant and public model equations hold on the stated domain; no caller unfolds a replaceable container.
- **Composition:** every consumed premise is produced by a provider or established by a caller, and every returned effect/error fits the shared adapters. Cyclic proofs cannot discharge each other's premises.

At module completion record which obligations are actually discharged and how. Tests may demonstrate counterexamples or confidence; they cannot be relabelled as a universal proof. Keep the Mathlib and security packages' dependencies directed outward from the core. Use the memory, trie and gas replacement exercises to check that clients depend on public equations; include order/caches/failure observations in the trie exercise.

For each implemented EELS operation, keep a reviewable source-to-Lean row in the owning module's §3 or in the implementation change: exact EELS `file:line` and dependency version if relevant; Lean declaration and public type; accepted-input/precondition domain; success value and state effects; ordered failure conditions and their first consuming handler/O-row; model equation or theorem; and at least one deterministic case or named fixture area. Grouped inventory claims in §3 establish ownership only. Mark an item **unimplemented**, **implemented but unproved**, or **discharged**, and name any caller that must establish a precondition. A passing fixture is evidence for the specific path it executes, not for every branch of the claimed operation.

The exact SC1 four-field equation and ordinary complete-wire reference are owned
by EthStateCommit §3. Its account-encoding driver compares both unchanged original
functions under explicit typed-field, complete-domain and runtime premises. Existing
account binding and conditional SC10 remain separate supplied laws; these controls
add no callback, secured-root or whole-backend result.

The exact SC2 integer equation and adjacent ordinary complete-wire reference are
owned by EthStateCommit §3. Its storage-encoding driver checks complete original
U256/RLP dispatch under the stated local source/runtime premises, with strict
normal/optimized parser controls. These local checks add no root or guest gate.

Local SC6/nonzero storage SC10 support is owned by EthStateCommit §3/§7.
The decoder laws and private strict admission/value clients use public provider
models. The nominal witness-error carrier is owned by
[EthState §3/§5](modules/EthState.md#3-eels-source-map).
Complete parser and typed-provider diagnostics preserve failure order separately
from the coarse leaf mapping; native/interpreted full-row controls are owned by §3.
These storage gates establish no global error/granularity,
secure roots/callbacks, authentication/progress, generic Q55 coupling, C1–C4
or guest/EEST readiness result.

Local SC5/conditional account SC10 support is owned by EthStateCommit §3/§7.
The definition and public contracts retain arbitrary supplied defaults,
unbounded nonce and numerical U256 balance acceptance. Private ordinary bounded
packed/reference equality, generalized prefix and absorbing/retained-state proofs
consume public provider models. Contract clients use whole assembled Q47 premises;
complete parser/value/default/constructor regressions check full local results.
A private empty-account client discharges its whole domain through public RLP sizes
before consuming the roundtrip contract.
Complete RLP-first order is observed upstream; local field order is statically
sequential and is not exposed by the coarse error. Contextual callbacks/secure
roots, witness authentication, backend progress, collisions/source history,
generic coupling, global errors/O12/resources, C1–C4 and guest/EEST readiness
remain open.

EthStateCommit §3 supplies SC4 mathematical root actions with ordered-list
traversal, explicit zero omission and complete leaf replacement at shared
digest paths. Root and preimage controls exercise the reached calculations.
EthStateCommit §7.2 also supplies private ordinary prepared-map and canonical
storage-root laws for a single explicit write at an uncleared address. The
local alias premise excludes later nonzero aliases for insertion and all
other nonzero aliases for deletion. Source preparation, generic action
correspondence, backend promises, collision extraction and full-state cost
remain open.

SC7 code agreement is supplied in EthStateCommit §3/§7.3. Private full-field
clients and raw application preservation use the existing EthState lookup
laws. The controls exercise a raw write hidden by the reserved-hash bypass.
The provider contract requires an empty answer there and authenticates every
success. Each backend still must prove its code clause and separate progress.

EthStateFull §3/§4 supplies the FS1 carrier and `ofMath`. Private clients
check every projection and reconstruction. The missing-code control
exhibits an authentic empty table alongside a present account with a
nonreserved code hash. The FS6 storage setter's private laws and
complete-state controls are in EthStateFull §3/§4. The two account setters
and their private controls preserve the complete storage and raw code maps.
For a full carrier, the caller supplies structural WF of the account update
result. EthStateFull §7 records the exact deletion premise. Caller
integration for the account setter remains open. The certified diff application
packages the entire applied state and has the complete provider and post-state
root action equation in EthStateFull §§3–5 and 7. The actual full-state caller
still needs to obtain and transport both diff certificates.

EthStateFull §§3–5 and §7 supplies the F21 insertion action and the
ordinary complete projection law. The two proof branches preserve
the full carrier or change the selected raw code entry, as appropriate.
The local guards check the concrete result, the reserved trace and
the selected failure interpretation. Caller construction and a common
certificate adapter remain open. Code availability and backend progress
retain their separate proof obligations.

The local provider and standalone
root now use the exact carrier fields and supplied SC4 action. The private
clients prove the supplied-record lookup relation and the concrete
empty-code premise for the code relation. Observing tests retain complete
preimages and the reached outer failure. EthStateFull §§4 and 7 record
bounded source comparisons, the archived fixture check and the exact local laws. The concrete
provider satisfies `Models` and supplies account, storage and root progress.
Caller integration, code availability and witness agreement remain open.

The current optional account action is supplied by EthState §3/§7.1 with exactly
six ordinary laws. Mark before transaction entry selection, retaining None tombstones;
a miss delegates the complete pre-transaction action on the marked state and keeps
its second insertion. Generic equations use only Monad. Id success retains whole
block/rev/unrelated observations and precise semantic membership; both misses retain
exact typed errors without returned state. The initial WF/ModelsLookups/success
model law consumes the sole public transaction-view account equation. Private facade
clients and complete native/interpreted controls compare 248 independently frozen
recipes; 233 coherent cases additionally execute authenticated original source
normally and with -O, comparing complete meaningful retained fields, answers, calls
and reads. Separate source failed-read observations supply no production error adapter.
The other 15 constant variants are mathematical controls. The defaulted,
existence, emptiness and liveness wrappers consume the supplied optional
action. Full-State, actual providers, generic source effects, S1/S2, WF/history/F7,
guest/EEST, fuel and C1–C4 remain open.

The defaulted current account wrapper is supplied by EthState §3/§7.1 with exactly
five ordinary public laws. It defaults only successful None from the initial
retained constants, preserving every present account, exact success state and error.
The literal action law assumes only Monad. Id proofs consume the optional public
contracts for complete frames, semantic membership and exact errors under both
overlay misses, and retain precisely initial WF/ModelsLookups/success for the model.
Private facade clients and independent complete native/interpreted controls cover
248 recipes; 233 coherent recipes execute original get_account normally and with -O.
EthState §4 owns the observed counts, complete fields, strict readers and source
identity limits. No actual backend, generic coupling, S1/S2, lifecycle/history,
production error adapter, guest/EEST, host-resource or cost gate is discharged.

EthState §3/§7.1 supplies `accountDeployable` over one existing defaulted
current account read. The private action, result, error and model proofs cover
the R13 predicate with the complete success state and error. EthState §4 owns
the paired source observations and additional supplied-constants controls.
Full-State composition remains open.

The hash-only code read is supplied by EthState §3/§7.1. The action bypasses the
provider at the supplied reserved hash and present write entries. Each miss
inserts the hash before a provider call. The action equation needs only Monad.
At Id, callers use the exact failure, complete frame and membership laws. The
model additionally requires initial WF, ModelsLookups and a successful run.
The 85 native and interpreted controls and 68 authenticated source comparisons
are specified in EthState §4. Source mutations before an exception are recorded
separately. Provider implementation, history, lifecycle and backend agreement
remain in EthState §10.

EthState §3/§4/§5/§7 supplies the standalone R22 `markAccountCreated` action.
The private run equation describes one base `pure` success after inserting the
complete address. The private frame equation recovers the original transaction
by substituting the old created-account set. Facade guards test every step of
four histories. Paired compiled Lean and isolated normal and optimized EELS runs
check complete semantic source fields and zero provider calls. Rollback, reset,
call execution, composed D23 ownership and the wider State gates remain open.

EthState §§3/4/7.2 supplies the standalone BAL pre-transaction account and
storage reads. Private equations identify their effects under Monad and
successful Id block-view values under respective local provider agreement.
The facade and pinned-source controls exercise exact provider traces,
branch precedence and transaction independence. EthBlock §7 supplies
first-use memo capture in Q118. The State incorporation step is supplied
in EthState §7.5. The G3 composition law remains open.

EthState §3/§4/§7.1 supplies `getStorageOriginal` with a `Monad` premise.
Four private equations cover every branch and the exact retained provider action.
The class-free `TxState.originalAt` observer uses created-account membership
and the mathematical block view. The private `Id` proof gives that word
and the identical transaction on the initial WF/ModelsLookups/success
domain. Eleven finite controls check the operational read and agree with
pinned source. The added model controls check a supplied raw base,
including when the runtime query fails. The public storage precedence laws
remain open. EthVmInstructions §7 records the standalone SSTORE handler's
use of this action before the current storage read.

EthState §3/§4/§7.1 supplies the standalone current storage action. The
private proofs cover branch actions under Monad and exact error, whole-state
framing, read membership and conditional model agreement at Id. Bounded
native/interpreted controls compare to the authenticated pinned source in
normal and optimized modes. The comparison preserves the distinction between
the source's read insertion on failure and the typed Lean error without a
transaction. EthVmInstructions §7 records the standalone SSTORE handler's
use of this action after the original storage read. The current and original
public storage precedence laws remain open, along with full-State integration.

EthState §§3/4/7.1/7.5 supplies the standalone R15 write through the State
facade. Private equations and controls cover admission, exact failure,
observation and overlay retention, local write order and the visible word
after a successful account read at Id. The owner records the pinned-source
normal and optimized behavior. EthVmInstructions §7 records its
local SSTORE use. Reachable-fault classification remains open. EthState
§7.5 records the supplied R25 stage and its remaining history boundary.

EthState §3/§4/§7.5 supplies the standalone R16 storage clear through the State
facade. The private equations cover the literal Monad-only action, slot-key
membership from the actual pending patch, whole field retention and preservation
of the address index under local WF and Agrees. Sixteen complete typed cases agree
in both authenticated source modes and in native and interpreted Lean. Two
additional Lean guards cover malformed order metadata. Storage read suppression,
broader caller integration, other mutators and composed State gates remain open.

EthState §3/§4/§7.5 supplies R17 account destruction through the State facade.
Private clients verify the complete ordered composition and its raw Id
result, local index invariants, storage reads and snapshot restoration.
The pinned cases distinguish an absent patch, an empty patch and pending
zero or nonzero writes. They check a repeated tombstone and existing reads
with the same complete finite observations from the interpreted and compiled
facade. Whole-State gates remain open.

EthState §§3/4/5/7.5 supplies R18 account modification through the
State facade. The complete private action applies the callback after
the defaulted read, writes its successful result, then performs the
actual current emptiness read before conditional R17 destruction.
The private equations cover the two typed failures, the branches
for a supplied actual emptiness result, the optional lookup's
second-read overlay hit and snapshot restoration.
The provider and callback source models and composed State gates remain open.

EthState §§3/4/5/7.5 supplies R19 Ether transfers and credits through
the State facade. Private equations cover the checked debit and shared
credit callback and the literal ordering of the R18 actions. The complete
finite controls check the intermediate clearing of self-transfers and the
reached source effects of nominal errors. The R29 projection, actual
providers, world calls and composed State gates remain open.

EthState §§3/4/5/7.5 supplies code installation through the State facade.
The private equations cover the complete Monad action, the raw code-table
lookup and frame, and R24 restoration. The focused comparisons check the
pinned code-write order, account clearing, and provider failure. The source
relation requires the caller's hash to equal the hash of the code. The
private non-top deposit stage uses the reached query answer (EthVmRunner §7).
The composed create caller and whole-State gates remain open.

EthState §§3/4/5/7.5 supplies R20 balance and nonce updates through the
State facade. Private equations cover the literal R18 actions, the exact
setter emptiness test, nonce nonemptiness and R24 restoration. The
bounded controls observe retained fields and provider faults. Callers,
provider and world agreement and composed State invariants remain open.

EthState §§3/4/5/7.5 supplies the balance-preserving account clear.
Private equations cover the literal R16 then R18 action, exact entered
balance, supplied empty-code hash, and R24 restoration. The bounded
source and facade controls cover funded and empty results and provider
failure after the first clear. Caller integration, error projection,
actual providers and composed State invariants remain open.

The mathematical transaction view is supplied by EthState §3/§7.1/§7.2 on every
raw input and arbitrary m, with no class premises. Exactly one public ordinary
account observer equation supports the getAccountOptional_model consumer.
The owning module keeps the exact direct-order/domain-preserving conversion,
whole application, raw-field/metadata and support proofs private. Facade clients
check the class-free law, including a non-Monad constructor. Native/interpreted
118-case complete raw-map controls match independently frozen finite models;
strict normal/-O readers reject incomplete framing, fields and payloads. There is
no standalone Python view or source differential claim. Costs include existing
entry traversal; full WF/history, actual trackers, S1/S2/W1/F7, backend, guest and
C1–C4 remain open. Whole-State readiness is unchanged.

The mathematical block view and exactly its ordinary application equation are
supplied by EthState §3/§7.2. Private facade clients derive the full result, all
raw-field and observer consequences and independence from arbitrary
metadata/provider/constants/read sets/offset. Complete numerical/list interpreted
`#guard` controls cover raw non-WF states; no original Python view function is
claimed. Only the mathematical diff equation is discharged; full diff WF/history,
actual tracker/lifetimes, S1/S2/W1/F7 and cost/readiness gates remain open.

Q85 raw extraction is specified in EthState §3/§7: the seven ordinary all-raw
projection laws, public-only private clients and complete numerical/list controls
cover effects and supplied metadata, including malformed indexes and missing versus
present-empty slot maps. Four-effect EELS binding is static; no original malformed
separate-index runtime exists. Source alias/history, full WF, F7, S1/S2/W1 and
C1–C4 remain separate.

Internal first-write order support is specified in
[EthState §3/§7.5](modules/EthState.md#3-eels-source-map).
Its Q120 stage has complete raw mathematical value and lifecycle laws.
The seven-field extraction law applies local `WriteOrder.WF` only at
reused indexes receiving replay or erasure. A private §7.5 law shows that
incorporation preserves `WriteOrder.WF` and `WriteOrder.Agrees` for the
account, storage-address and present-patch slot indexes when the block and
transaction indexes satisfy them. B1 source chronology,
complete enumeration by the live producer, Q105 reachability and caller
integration remain open.

Q57's [EthState §3/§5](modules/EthState.md#3-eels-source-map) supplies the success-only
Id lookup predicate. Private whole-predicate positive/error-only and wrong-success
proofs cover arbitrary raw states, supplied constants and root functions; this adds
no production provider or progress theorem. Q58's [EthState §3/§7.4](modules/EthState.md#3-eels-source-map)
supplies StructuralPremises and its ordinary structural laws. Private arbitrary
public-law clients cover the selected-clause iff, both eliminations, initial-WF
conditional preservation and equal-four-effects congruence. Private omission proofs
and complete finite guards cover empty/zero patches, malformed initial states,
delete/clear/reintroduction, account replacement and arbitrary metadata/code/account
fields. EthState §7.4 supplies the Q105 predicate and law. Reachable diff WF,
first-write history, state-root agreement, backend
integration and the whole-State gates remain open.

Q53's [EthCommit](modules/EthCommit.md#3-eels-source-map) and
[EthBlock](modules/EthBlock.md#3-eels-source-map) rows describe scoped seams.
Generic C11 storage/safety, the Q53 byte-key contract and pure unsecured preparation
and typed root composition, plus the conditional existing-Bytes key instance below,
are supplied by EthCommit §3. EthBlock §3 supplies the Q97 withdrawal byte
dictionary. EthBlock §§3–5 and 7 supply the Q125 optional transaction
and receipt dictionaries and four laws. Private facade clients prove
producer nonemptiness and preserve the complete transaction hash action.
Dense insertion, proof transport and Python key/equality/alias bridges
remain open. Before claiming further work, validate arbitrary
supplied defaults, unsafe
nondefault insertion versus safe default deletion, exact safety iff, direct valid stored
defaults, empty Bytes versus RLP zero/empty collections, lawful byte-key alias exclusion,
encoding exactly once, whole prepared maps and zero preparation queries. Root validation
must use a supplied nonliteral empty root, preserve original C8 errors/prior state and
whole queries/answers, and explicitly require `LawfulMonad` for sequential-reference
equality. Public proof-only clients establish the owner/consumer boundary. Authenticated
source comparisons must retain concrete supported non-`None` equality/dispatch,
source-schema/assembled `Encodable` (Q47), coherent F20 and pinned host premises.

Q54's [EthBase §3/§5/§7](modules/EthBase.md#3-eels-source-map) functional providers
are discharged there. Their gates validate every finite input through ordinary
`compare_eq_reference`, `compare_toList`, actual-equality `compare_eq_eq_iff`,
`Std.TransOrd`/`Std.LawfulEqOrd` and `toByteArray_toList` proofs; keep scanner/helper
private and give every new public law a symbolic proof-only client using public
Base/Std seams. Deterministic and unchanged authenticated source cases cover
empty/equal/proper-prefix, leading zeros, unsigned high bytes, early/late mismatch,
long shared prefixes and actual RLP ordinal ordering (`80` after `01`). Native
checks compare complete results with the List model. Run declaration/boundary gates;
retain existing equality and reject unapproved container/instance scope. Any local
comparator cost evidence has a correctness gate, no checksum in timed loops, and
explicit conversions/allocation/provenance. Actual map construction, preparation,
root composition, retained versions, replacement and C1–C4 remain separate gates;
reassess material limitations under D18/D25. The existing-Bytes adapter mechanism
and exact-export law are owned by
[EthCommit §3/§7.0.3](modules/EthCommit.md#pure-unsecured-typed-preparation-q53).
Its complete public-import preparation/root clients retain caller value/safety,
unsecured, empty-root and query premises; the sequenced reference additionally
requires `LawfulMonad`. Consumer schema/source/F20/host/secure-policy and guest
readiness obligations remain separate.

Q55's [EthCommit](modules/EthCommit.md#5-interface) complete generic decoder
operations, three public plain-Monad equations and private totality/acquisition/
inline/ordered-error laws are supplied with source-to-Lean rows in EthCommit §3.
Private public-import clients and complete Id/state/failure/structural controls
cover local bypass/missing/stub paths, raw thresholds and verbatim answers, strict
RLP/HP/first-error ordering, retained effects and underlying query failure, exact
inline parsed-subterm Encodable, alias-keyed short/long entries, repeated siblings,
diamonds and root-seeded cycles. Finite authenticated acyclic source comparisons
are conformance evidence; sequencing simplification explicitly uses LawfulMonad.
This supplies the local decoder portion of W1. The concrete Id-run consumer/error
adapter, generic interpretation/action/result-cache lifetime, Node.WF/cache bundle
and whole witness agreement remain open. The no-completed-memo baseline supplies
no production cost exception, host/O12 resolution, whole W1/S2/R2/C1–C4 gate or
guest readiness change.

The pure completed-cache child-reference contract and conditional differential
evidence are owned by [EthCommit §3/§7.0.7](modules/EthCommit.md#3-eels-source-map).
Public-law callers, complete nested-item and strict parser controls are supplied there.
Pure all-input List/HP equality is distinct from source-value evidence; dirty-cache,
query/write boundaries and whole B3/DISC-003/cache/mutation/resource gates remain open.

The supplied incremental-root contract and conditional source evidence are owned by
[EthCommit §3/§7.0.9](modules/EthCommit.md#3-eels-source-map): two operations, six literal
plain-Monad equations and ordinary private whole-action model equality. Committed
full-field/generic/failure/source controls retain the relevant accessed-cache/embedding
premises; clean cached roots bypass descendants. Wider root/map/mutation/action/cache,
B3/DISC-003, resource and guest-readiness gates remain open.

The completed immediate-extension contract and source-value evidence are owned by
[EthCommit §3/§7.0.8](modules/EthCommit.md#3-eels-source-map). Committed operational
recording-state guards exercise fresh extension widths 31/32/33 for branch and immediate
extension inputs; Id source comparisons record source stages/queries separately. Keep
child embedding/cache premises, one-splice scope and whole integration obligations.

The bounded completed fresh-leaf contract is owned by
[EthCommit §3/§6/§7.0.6](modules/EthCommit.md#3-eels-source-map). Public-import clients
and complete-field/query/failure controls are supplied there. The committed source
driver compares fresh successful Id results; seeded recording-state and transformer
controls are separate. Preserve the full assembled Encodable/class/Id/hash/host domain
and every open whole-cache/update/root/effect/lifetime/resource/guest obligation.

Q59's [EthCommit C20/§§4/5/7](modules/EthCommit.md#5-interface) lookup seam is
**supplied locally**: constructor, operation and seven public equations, private
structural descent and all-bare offset/reference equality are implemented.
Public-import clients and scoped controls observe complete optional bytes and exact
errors on arbitrary Enc,
all sixteen selected digits, arities 0/1/15/16/17, terminal-before-bounds, valid short/oversized
slots, ignored off-path stubs, present empty leaves, clipped/mismatched prefixes and
finite empty-extension/ext-to-ext/leaf descent. Fresh actual pinned source comparisons observe
values/stubs only under valid selected accesses and explicit actual Hash32/source-class/
host premises; the adopted typed out-of-range selected-slot adaptation is tested
separately. Odd generalized
Nibbles are covered by ordinary Lean equations, not original byte-entry observations.
The implementation uses public provider laws and private reference/cursor/child-size
support with ordinary all-bare-input equality (D25). Its offset execution avoids repeated
complete suffix copies and off-path scans (D18). No whole source agreement theorem,
benchmark or guest fault/output follows; Node.WF,
decoder/cache/update/root/security, generic coupling/lifetime, whole W1/S2/C1–C4/O12 and
guest readiness obligations remain open under their current owners.

Local ToVCVio `PatriciaRealization` constructs the resolved reference witness in the owner of the
existing `nonemptyValues_realized` theorem. The private proofs establish canonicality and complete
optional byte lookup for every finite key under `NonemptyValues`. Same-file runtime guards cover
prefix-ending keys, the sixteen numeric slots, long paths, and distinct complete byte observations
(own guidance §§3–4/7). Packed finite-map construction remains separate.

Local ToVCVio `PatriciaReference` support is not an EELS inventory operation: `Trie/PatriciaReference.lean` owns exactly two mutually structural Prop relations, five necessary constructors and three conditional public laws; `Test/PatriciaReference.lean` owns the arbitrary-h/full-field/all-finite, every-slot/terminal, zero-digest, complete-threshold and omission clients. Erased symbolic 2^65-path/top-Fits and 2^64−1-value/joined-shell omission proofs separate canonicality and item-wise bounds from complete certificates without huge allocation. Pinned MPT assembly/C7/root source qualifies the boundary, not a source-refinement claim. Later actual C7/effect/C8 equality, executable certificate construction, empty-root coherence, generic D5/witness/security/budget/cost/readiness gates stay open; fresh strict complete mutual/private closure and actual current source/native/full-byte provenance gates apply to this bounded slice.

Local ToVCVio `PatriciaRlpDomain` (Q56; owning guidance §§3/4/5/7) supplies
exactly five total noncomputable logical width/domain definitions and six ordinary
conditional-width/inhabitation laws. The main directly imports only PatriciaReference;
all support stays private. Logical test clients cover both iff directions,
arbitrary h/finite paths/full bytes/all16 occurrences, symbolic huge and joined/extent
omissions, noncanonical shapes, complete byte/tag boundaries and modest provider
observations. Fresh fatal ordinary builds, strict zero-sorry every generated ToVCVio
declaration, complete private Expr/projection/inductive/every matching ALL-recursor/
rule closure with baseline axioms only, missing/default-warning controls, actual
current source/C/ordinary-OLean/header/O3/sole-link/runtime/full-output checks and
final exact source/pin authentication apply. Native checks cover executable provider
initializers/observations only, never logical width extraction or a Prop selector.
Two independent exact reviews and root evaluation remain required. Executable
extraction/construction, actual map/C7/C6/effect/C8/empty-root/F20/D5/witness/
security/budget/nonvacuity/cost/readiness stay open.

An implementation gate does not prohibit useful spikes or an incomplete development branch. It prohibits presenting unvalidated behaviour as the normative finished spec. Debt handling follows D18 (accepted): record performance exceptions in `STFSpec/informal/DEBT.md`, and keep missing premises explicit rather than silently weakening them. A patch affecting an observer, failure priority, gas policy, schema, ordering or state lifetime must update all affected contracts and the composition proof before a conformance claim is restored.

The actual ExecutionPayload SSZ dictionary and exactly its three Q81 certificates
are supplied by [EthStateless §3/§5/§7](modules/EthStateless.md#3-eels-source-map).
It consumes the actual Block Withdrawal dictionary and certificates. Callers retain
the extra-data-valid forward premise and the single WT-and-success reverse premise.
Private complete clients/count recovery and 129 independent whole-wire controls are
owned by §4; operation support and source parser/backing/host domains stay separate.
The selected R2 decoder reads the nested payload and request. Its canonicality
proof uses their actual schema models (EthStateless §§3 and 7).
EthStateless §§3 and 7 supplies the private byte entry through witness preparation,
including exact O1 classification and the reached request root. Standalone decoder
and raw-value R3 interfaces, O2 source-host correspondence, payload validation,
whole-guest output routing and resource, security and readiness gates remain open.

## 5. Blocking obligations and proposed ownership

X1 is coordinated by EthConformance tooling; each module owns its explicit and implicit exception sites, and EthStateless owns phase projection. X6 belongs to Core/Instructions/Runner with the fuel-adequacy investigation ([§7](REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) G2–G7) as its integration gate. X10 is jointly discharged by State's reachable trace and Witness/Commit's ordered update laws. X7 belongs to Security/StateCommit, with full-state progress and oracle coupling supplied explicitly. Exact schemas belong to their record owner and Codec instances. These are assignments of review work, not assertions that the work is finished.

The highest-risk uncompleted items are closing the failure ledger's unresolved sites (X1), the complete CALL/CREATE gas proof (the fuel-adequacy investigation, §7 G2–G7), code-authenticity/oracle coupling, lenient witness root agreement (the witness/full-state agreement prototype, §7 S2), and the open interface items (X15). Until these are resolved, the repository is suitable for targeted validation and scaffolding, not an unconditional claim of end-to-end soundness.

## 6. Implementation-readiness assessment (2026-11-04)

**Implemented scope.** Each library's §3 owns its implemented declarations, source correspondence, public laws and evidence, and its §10 owns what is missing. Lean definitions exist in EthBase, EthHash, EthField, EthCodec, EthCommit, EthState, EthStateCommit, EthStateFull, EthVmCore, EthVmInstructions, EthVmRunner, EthPrecompiles, EthBlock, EthFork and EthStateless, and in the local ToVCVio library of the security package. Above EthVmCore they are carriers, fork values and isolated operations, including STOP and its complete run law and ADD/SUB/MUL/DIV/SDIV/MOD/SMOD with their local case/accounting/progress laws (EthVmInstructions §3/§7). The raw precompile adapter supplies a base-monad action and local meter settlement, and the local Q138 precompile adapter supplies the selected-entry action with its lawful erasure (EthVmRunner §3/§7). The raw instruction dispatch and explicit-budget frame loop execute. The checked top-level runner, block execution and guest entry point remain open. EthPairing §§3 and 10 record the supplied fixed KZG constants and private setup certificate, with the executable pairing checks and KZG verifier still open. EthPairingMathlib §7 supplies private conditional convention independence and the honest-opening model equation. The concrete pairing laws, group and setup premises, and executable agreement on admitted inputs remain open. [EthConformance §3](modules/EthConformance.md#3-eels-source-map) owns fixture extraction and authentication, including the guest records in both `blocks[]` and `engineNewPayloads[]`. [COMPOSITION](COMPOSITION.md) records supplied component premises; no end-to-end theorem is proved.

**Evaluation.** CI builds every library, runs the declaration check and replays the modules of each package's libraries through the kernel (CONTRIBUTING §4). Guards and caller proofs compile through `EthConformance`. Some CI steps compare native and interpreted outputs with frozen catalogues taken from EELS. No CI job executes EELS. The frozen catalogues remain evidence at `e1a316a0`, and some drivers still require that commit (GAPS-CROSSCUTTING X16). Each module's §3 states its evidence and its limits. Guest, full-state and engine runners are absent, and no EEST guest record executes in Lean. The exact pin is in `reference.toml`.

**Completion gates.** Lower-layer work can proceed against each module's contracts and §3 gates, together with its re-pin items (X16). Runner, block and guest completion still require fuel adequacy (G2–G7), witness/full-state agreement (S2), and X1, X6, X7 and X15. Unresolved domains, error priority, schemas and caller premises must stay explicit. X5 records fixture coverage limits. Passing document checks or a prototype does not close these gates.

**Performance and proof limits.** The C1–C4 workload and measurement gates and the R4 representation exercise remain open. No whole-guest native-baseline comparison or target-zkVM cost result supports a speed claim. The specification arguments and literature references do not supply concrete MPT, pairing, imported-crypto or whole-guest resource proofs (X7, X9, X12). DECISIONS owns decision statuses, and DEBT owns implementation debt.

## 7. Acceptance criteria: proof gates, composition cases, replacement and cost checks

*Live. These are the criteria an implementation must meet before it claims the corresponding results; they make the component contracts in [ARCHITECTURE](ARCHITECTURE.md) checkable. Cite them by ID: proof gates G1–G7, S1–S2, W1; replacement gates R1–R4; cost checks C1–C4.*

### 7.1 Scope and evidence

Use the EELS commit and dependency versions in [`reference.toml`](../../reference.toml). Start with public word, memory, storage and gas contracts; implement enough arithmetic, storage and CALL/CREATE behaviour to test their composition. A toy trie tests the backend seam, not Ethereum MPT correctness. A small executable relation derived from the same step function supplies the proof view; do not maintain a second opcode semantics.

Each obligation below has a stable identifier. The report records its status as **planned**, **source-checked**, **proved for the slice**, or **proved for the supported fork**. A source read, passing test or toy proof must not be reported as a whole-fork theorem. Include theorem names, hypotheses, declaration check output, source mapping and commands. If a gate fails, amend the affected contract/decision before implementing the full spec around it.

### 7.2 Proof gates

| ID | Obligation | Completion evidence |
|---|---|---|
| G1 | Meter accounting for Φ = execution gas + pending spill + committed spill | Public laws for every meter operation, with preconditions and exceptional paths |
| G2 | Whole-iteration progress | A continuing parent iteration decreases Φ by at least 1, including CALL/CREATE grant, child execution and resume. Prove returned child potential bounds and paid-stipend accounting; enumerate every continuing Amsterdam opcode before claiming whole-fork coverage |
| G3 | Structural termination | Lexicographic remaining depth/stage/frame-fuel measure; handlers cannot change context depth. Prove the depth bound and check before recursive descent; do not rely on saturating subtraction. Bound each helper separately. Account for frame-end and zero-cost terminal instructions |
| G4 | Checked-run soundness | Every completed checked run satisfies the semantic execution relation, including exception precedence |
| G5 | Completeness and fuel stability | Define the fuel-indexed frame loop or budget policy precisely; every semantic run appears at all sufficiently large fuel, and increasing fuel preserves a completed result with semantic gas held fixed |
| G6 | Computable sufficiency | An executable frame-budget policy eliminates fuel exhaustion for success, revert and EVM out-of-gas. B11 selects Φ + 1 for configured Amsterdam. Installation and proof for the production entry remain open |
| G7 | Internal-error freedom | `∀ input, ∃ out, runStatelessGuestChecked input = .ok out` at the guest integration stage. Slice proofs identify the remaining obligations; never infer this theorem merely from fuel sufficiency if other internal errors exist |
| S1 | State lifetimes | Current/original storage laws, write/clear precedence, snapshots, persistent observations, created-account handling, transient storage and child resume laws |
| S2 | Backend agreement and progress | `ModelsLookups consts ps σ` at the caller's BlockState record (Q57), with concrete full-model projection requiring F20 coherence. EthStateCommit §7.3 supplies unary `ModelsCode` at the concrete Id interpretation. EthStateCommit supplies binary `Models` and `ModelsRoot`, and EthStateFull proves `FullState.models` and `FullState.progress`. Witness code and root agreement, full well-formedness and data availability have separate obligations. The `ModelsLookups` always-error control and the `ModelsCode` reserved-only success control distinguish agreement from progress. |
| W1 | Witness traversal totality and acceptance | Empty-path leaf accepted; empty extension rejected; on-path cycle detection; diamond sharing accepted; off-path malformed descendants rejected eagerly; missing root versus unresolved child handled at the correct phase; Q55 pre-RLP occurrence queries/actual answers, raw/inline provenance, typed versus underlying first failures and no later query, Id-run consumer bridge and generic action/result-cache lifetime |

G4–G6 are separate results: existence of sufficient fuel does not give a computable bound, and a bound alone does not prove agreement with the semantic relation. No general gas-monotonicity theorem is required or expected: GAS and call forwarding can change behaviour when semantic gas changes.

### 7.3 Cases that must survive composition

- Charge exactly the remaining execution gas; fail one unit below a charge; spill from state gas, commit, restore, refund and repay. Exercise both spill pools, zero execution gas and signed per-frame refund-counter subtraction/merge without `Nat` saturation.
- CALL-family operations with and without value; EIP-150 rounding boundaries; stipend; zero requested gas; insufficient balance; maximum depth; child success, revert and exceptional halt. Cover CREATE/CREATE2 collision, init-code execution and code-deposit failure, including source-specific nonce effects and empty parent return data on successful creation.
- Storage clear after writes; write after clear; revert after clear; block-level clear with transaction override; original-value lookup for newly created accounts; persistent reads after child failure; transient storage reset between transactions.
- Memory expansion and overlapping copy, zero padding, and word endianness. Trace on/off must preserve outputs and buffer reuse.
- Guest phase precedence: malformed SSZ with header-limit excess (O1), empty headers (O3a), witness failure (O4), and multiple simultaneous failures. A checked internal error fails the test as a spec bug.

Use exact serialized regression inputs, not only random seeds. External oracles must support the tested fork and gas rules; clients with older semantics can compare only compatible behaviour.

### 7.4 Replacement gates

Capture baseline caller proof files before each exercise. Rebuild the same proof scripts after changing the component; retain the diff showing where definitions, contracts and proof scripts changed.

The out-of-tree R2 lookup exercise at STFspec revision
`5197c3668bcc80cbacd53754efae3ebaf86b607d` routed trie lookup through its
copying reference, the committed private `reference` with `lookup_reference` in
`STFSpec/Commit/Lookup.lean`. An ordinary equality identifies the complete reply
and reached memo with the packed-offset lookup. Under a sound initial memo, the
replacement preserves the fresh-provider lookup result and reached memo
soundness. The unchanged arithmetic, SLOAD, SSTORE, lookup-model and eager
decoder guard modules replayed with the copying lookup.

The linked native guest rebuilt 194 affected modules, kernel-replayed each of
them and reused 515 unchanged objects. It matched all 67,685 complete 43-byte
pinned fixture replies in each supplied ascending and descending witness replay
order. These observations cover the copying-lookup replacement. The general
state agreement and progress obligations remain in REVIEW §7. The repository
does not commit the copying-lookup route, its equality and soundness proofs, the
rebuilt guest or the reply comparison.

| Exercise | Permitted changes | Evidence |
|---|---|---|
| R1: memory | Memory implementation and proofs of its public laws | Memory-opcode caller proof scripts unchanged; composed execution agrees; expansion/copy benchmarks |
| R2: witness trie | Trie/backend implementation and proofs of the unchanged seam | Arithmetic/storage caller proof scripts unchanged; backend agreement and progress re-established; eager accept/reject cases unchanged |
| R3: gas-rule patch | Gas policy, affected instruction semantics/contracts and their proofs | Unrelated component/caller files unchanged; generic progress hypotheses either still discharged or explicitly revised. The patched schedule is an experiment, not a change to the pinned fork |
| R4: U256 representation | Word implementation and proofs of observer/operation laws | Opcode caller proof scripts unchanged; no stored-field or BitVec-instance dependency; opcode-loop benchmarks include conversions and allocation |

The out-of-tree R3 experiment at STFspec revision
`f3578a90bef0e94ffb11ac60eb397e2d034b4a71` raised the configured Amsterdam ADD
price from three to four. This was the only source difference between the two
682-module source graphs used for the proof comparison. Both graphs include five
out-of-tree proof and guard adaptations. These use the selected tariff in the
positivity proof and exact-charge controls and remove two unused equations for
synthetic fixed-price contexts. The 184 modules rebuilt in both proof closures
produced identical OLean bytes. The arithmetic, configuration and gas-cost
caller proofs replayed from unchanged source under each price.

The wire comparison used the archived stock executable and the repriced
executable. The stock executable used the original pinned sources. The repriced
executable included the tariff change and the five adaptations, rebuilt and
kernel-replayed 248 modules, and linked 434 unchanged objects. Each executable
matched all 24 complete 43-byte fixture replies across ascending and descending
witness replay orders. Ten cases accepted at the pinned price returned rejection
bytes at the experimental price. The repriced EELS trace placed the first
rejection at the gas-used check in three cases and at the state-root check in
seven. The complete ADD and SUB frame comparisons matched EELS on all 12 frames
per price, including every gas-meter field. The repository does not commit the
repriced source, the five adaptations, either executable, the reply comparison
or the EELS frame traces.

Each exercise uses small complete alternative implementations and ordinary equivalence proofs. `@[csimp]` is banned (D21); a faster implementation is adopted as a representation replacement proved against the same contract.

An out-of-tree aligned-list Memory replacement preserved the ten public Memory
laws and the zero-expansion identity used by `LocalCopy`. The configured
Amsterdam exercise rebuilt and kernel-replayed 409 affected Lean modules. The 61
other tracked sources in that closure remained unchanged and match STFspec
revision `5197c3668bcc80cbacd53754efae3ebaf86b607d` byte for byte. The list and
packed builds matched all 67,685 complete 43-byte pinned fixture replies in both
supplied witness replay orders. Each order covered 56,136 accepted replies,
11,529 invalid replies and 20 sentinels.

Two out-of-tree proof scripts made the packed `ByteArray` extensionality step
conditional. A third replaced a stale payer proof reference with the existing
theorem. The payer dependency remains available through an existing transitive
import. All three adjusted files replayed with identical source bytes under
both representations. The stock generated C matched the original after
normalizing package-qualified names in the first two files and removing a
redundant direct import and initializer in the third. The rebuilt stock object
hashes differ from the original build.

The paired out-of-tree native benchmark expanded fresh memory, wrote 32 bytes,
read them back and copied them at offset 16 with overlap. Five processes per
size and representation each timed 128 workloads. All ran on one CPU sampled
idle before the run. The timed loop replaced the prior retained result. Each
process checked the full byte list of its final result after the clock.

| Expanded bytes | Packed median (µs/workload) | List median (µs/workload) |
|---:|---:|---:|
| 64 | 0.590 | 3.381 |
| 4,096 | 16.080 | 70.779 |
| 65,536 | 247.763 | 1,142.579 |

The timings cover the combined expansion and overlapping-copy workload. Exact
allocated bytes, peak live space, general host resource bounds, whole-guest
costs and production representation selection remain open. The repository does
not commit the list implementation, the three adjusted scripts, the reply
comparison or the benchmark.

An out-of-tree four-limb U256 replacement of the configured Amsterdam guest at
STFspec revision `f3578a90bef0e94ffb11ac60eb397e2d034b4a71` matched the BitVec
build and the pinned fixture replies on all 67,685 records under each of the two
supplied witness replay schedules. The comparison checked each complete 43-byte
reply. The alternate rebuilt and replayed 597 affected modules. It retained the
tracked opcode caller sources. Two out-of-tree proof scripts needed updates, one
to supply existing arguments explicitly and one to raise the local elaboration
allowance. Each adjusted proof then replayed with identical source bytes under
both representations. The full alternate build used the adjusted files. In the
stock binding, the adjusted files regenerated the exact native objects linked by
the full stock build with the original versions.

The native ADD loop at that revision measured 4,096 and 65,536 reached
instructions, including a word conversion and stack push for each iteration.
Both builds matched the checked frame and world observations. At 65,536
instructions, the median of three uninstrumented runs was 159.37 ms for BitVec
and 203.33 ms for four limbs. Separate allocation probes requested 41,419,121
bytes and 42,468,121 bytes, respectively. These are single-workload
measurements. The experiment leaves the production representation decision open.
The repository does not commit the four-limb implementation, the adjusted proof
scripts, the reply comparison or the ADD-loop and allocation probes.

### 7.5 Composed cost checks

These are measurement gates, separate from the semantic proof gates. Include them in the slice report and label toy versus production coverage. They do not require implementing every candidate collection before the checks can be completed.

| ID | Workload | Completion evidence |
|---|---|---|
| C1 | Ownership, retained versions and cleanup | Repeated siblings from one parent; nested snapshots at depths 1, 32, 256 and the supported maximum; mixed success/revert, repeated slot writes and account-level clears. Report overlay sizes, key/payload costs, copied paths, allocated volume, peak live space and releases inside the timed lifetime. Any journal candidate includes inner success followed by outer revert and resize/undo boundaries |
| C2 | Hash-table assumptions | Benchmark concrete key hashing/bucket distributions and a lawful constant-hash stress case. Include DB/set construction and duplicate handling. Compare an ordered baseline; state expected versus worst-case costs. A synthetic stress case demonstrates a bound limitation, not a practical attack on Keccak |
| C3 | Log concatenation and final traversal | Left/right-skewed ropes, many sibling children, empty merges and mixed child success/revert. Check exact order/duplicates against a list model; demonstrate O(nodes + logs) flatten scaling without recursive list append or dependence on host call depth; include discard cleanup |
| C4 | Bulk operations and canonical output | Small-to-large and similarly sized overlay commits; repeated/duplicate keys and writes around clear markers; BAL sorted/distinct output from differing insertion orders. Record second-argument conflict bias for `union`, merge-function cost for `mergeWith`, and build/finalization scaling. Custom bulk algorithms are needed only if profiles justify them |

C1's State snapshot allocation evidence covers the Address and Bytes32 table
fold. In four State snapshot workloads on the native build of Lean 4.35.0,
specializing the fold reduced the requested allocation bytes by 92.66% to
97.96%. The paired runs matched the complete result observations and the
measured peak live bytes in each workload. The 256-sibling workload with 2,048
seed slots requested 577,928,784 bytes before specialization and 11,796,048
after. Each run's measured peak was 148,248 bytes. The measurements come from
an out-of-tree allocation probe and workloads that the repository does not
commit. The probe counted requests and releases through the wrapped Lean and
mimalloc symbols between the workload's clock calls. The remaining C1 workloads
and aggregate costs still need measurement.

C1's out-of-tree native State snapshot benchmark at STFspec revision
`f3578a90bef0e94ffb11ac60eb397e2d034b4a71` used two accounts with 16 or 128
initial slots each. It measured nested snapshots and repeated siblings from one
parent at 1, 32, 256 and 1,024 iterations. Each workload repeated slot writes.
Both families included storage clears in the cases with at least 32 iterations.
The sibling workload restored the parent after every child and retained the
child snapshot on the designated success iterations. All 80 runs matched an
independent list model for each retained version and the persistent read
observations. The checks ran outside the timed phases.

At 1,024 iterations and 128 initial slots, median construction took
8.032 ms for nested snapshots and 21.992 ms for siblings. Median restore
and release took 1.755 ms and 0.798 ms. Separate physical-node probes
counted 16,125 distinct slot-tree nodes among 657,657 retained slot
occurrences for nested snapshots, and 9,688 nodes among 153,941
occurrences for siblings. The retained slot-tree constructors occupied
774,000 and 465,024 bytes. These counts cover the retained slot trees.

Separate allocation probes for the same two largest cases recorded nested
construction requests of 3,626,816 small-object bytes and 159,776 general-object
bytes, and sibling construction requests of 3,812,272 and 192,544 bytes. The two
allocator entry points report requested bytes. The repository does not commit
this benchmark or its probes.

An out-of-tree phased allocation probe reran each of the 16 shapes twice. All 32
runs matched the independent list model and the archived allocation counters. At
1,024 iterations and 128 initial slots per account, the construction peak of
tracked live requested bytes was 2,713,920 bytes above its start for nested
snapshots and 1,339,336 bytes above its start for siblings. The later restore
and release phase freed objects allocated during construction that accounted for
2,704,488 requested bytes in nested snapshots and 1,329,864 in siblings. The
probe tracked requests and matching releases across the wrapped Lean and
mimalloc entry points. Process-wide peak heap use, including unobserved
allocations and allocator metadata, and whole-guest costs remain open. The
repository does not commit this probe.

C2's out-of-tree native node-table measurements paired the word-fold
implementation from STFspec revision `c9d58678aebe01f5db115c30645d8c829cf7010c`
with the previous byte-at-a-time implementation. That revision has the same code
as the merged revision `55fff42168a121e06533101aa43fe971673474d4`. Both builds
matched 896 authenticated fixture tables containing 15,812 node preimages and
five duplicate controls. Each version ran 16 timed pairs with an ordered-map
control in each workload. The prehashed timed samples covered 32 corpus passes
each. Their median hash-table times were 5.007 s and 0.904 s, and small
allocation counts fell from 21,565,121 to 2,627,905. The ordered-map control
used 527,681 small allocations in both builds. The timed samples that included
node hashing covered one corpus pass each. Their median times were 5.753 s and
5.238 s, and the timing ranges overlapped. The allocation counts measure events
for the sampled tables. The repository does not commit these measurements.

C3's local LogRope measurements cover 102 native process receipts with all 22
complete controls, full input-recipe equality, generated-C traversal loops and
explicit final-owner cleanup (EthVmCore §4). Expanded occurrence counts include
repeated shared subtrees. Physical cleanup follows actual ownership.

Out-of-tree C3 measurements used native Lean 4.35.0 on the published
`5197c3668bcc80cbacd53754efae3ebaf86b607d` snapshot. The prepared-frame controls
followed 324 reached CALLs across three synthetic workloads. They mixed children
that succeed or revert, both with logs and with empty log ropes. The pinned EELS
observations and stock Lean controls check the complete ordered log values,
including every address, topic and data byte, and the complete parent frame
fields, output and termination.

The stock runner passed 120 timed parent checks and 15 warmup checks. The table
gives medians over five one-CPU processes per workload, each with a batch of
eight frames. The frame clock covers prepared-frame execution and result storage,
including child incorporation and disposal. Separate clocks cover the first
flatten and the clear of the last retained rope owner after releasing the
temporary flattened output. Exact field and log comparisons are outside the
clocks.

| Reached CALLs per frame | Retained logs | Expanded nodes | Frame action (ms/batch) | First flatten (µs/batch) | Last rope owner clear (µs/batch) |
|---:|---:|---:|---:|---:|---:|
| 4 | 19 | 43 | 1.339 | 8.209 | 6.476 |
| 64 | 274 | 613 | 23.007 | 269.410 | 89.286 |
| 256 | 1,090 | 2,437 | 91.838 | 1,267.508 | 854.574 |

Median first-flatten counts were 338, 4,658 and 18,482 small allocations per
batch. The counter measures allocation events. The largest workload's frame
time ranged from 82.799 to 132.934 ms per batch.

A separate out-of-tree native diagnostic bracketed the actual failed-child rope
decrement in the same three workloads. All 120 timed parents and 15 warmups
passed the stock result checks. The diagnostic took 6,480 decrement samples,
split equally between exclusive 16-log roots and scalar empty roots. It recorded
zero shared roots. Exclusive-root medians were 798, 748 and 722 ns per
decrement. Empty-root medians were 30, 29 and 29 ns. The empty clock-pair median
was 28 ns at each size. These are raw intervals, including synchronous release
work.

An out-of-tree stock prepared-frame workload on the same snapshot called a
factory with 1, 4 or 16 sibling CREATEs. The init code alternated successful
one-byte deposits and reverts, emitting logs in both cases. The factory then
returned or reverted. Lean and both pinned EELS modes agreed in all six controls
on the complete parent frame, ordered logs including duplicates, and reached
state observations. The returning factory left 7, 10 and 28 logs in ropes with
19, 27 and 75 expanded nodes. The reverting factory left 2 logs and 5 nodes at
each size. It restored the factory's entry account and discarded the account and
code writes of its creations. The created-account observations survived.

Each of 36 one-CPU processes checked one warmup and a batch of eight timed
frames, giving 288 complete timed checks. At 16 siblings, the frame action
medians for factory return and revert were 49.969 and 51.171 ms per batch. First
flatten took 35.779 and 9.370 µs, and complete result release took 96.243 and
33.313 µs, respectively. The frame clock includes child execution, settlement,
disposal and result storage. The flatten clock traverses the held rope once. The
release clock clears the complete result, including reached world data, after
exact comparisons and disposal of the temporary flattened list. Data shared with
the prepared input can remain live. Pre-trial samples recorded 708 idle ticks
out of 717 on a CPU with no SMT sibling. Three post-process samples found
runnable tasks. Whole-process accounting recorded 208 involuntary and 673
voluntary context switches. The distributions include all 36 measured batches.
The repository does not commit this workload.

Two out-of-tree admitted receipt workloads used the same exact signed
transaction against prepared states with 4 or 256 sibling CALLs. The controls
matched pinned EELS on the complete receipt bytes and ordered logs, and checked
the exact transaction wire, bloom, gas counters, payer nonce and settled
balances. The native harness checked 40 timed full results, 40 independently
timed conversions followed by complete settlement checks, and 10 warmups. The
full clock includes wire decode, admission, sender recovery, debit, checked
execution, indexed settlement and result storage. It includes the harness's
executable receipt-domain check, which traverses the rope and builds a temporary
array before the stock receipt conversion. The independent conversion clock
covers the first rope traversal, list-to-array conversion and array storage on a
separately executed result. The result-owner clear follows exact comparison in
its own interval. Exact comparisons and reporting are outside the clocks.

| Reached CALLs per transaction | Retained logs | Receipt bytes | Full path (ms/batch) | Independent conversion (µs/batch) | Complete result owner clear (µs/batch) |
|---:|---:|---:|---:|---:|---:|
| 4 | 19 | 1,387 | 65.420 | 8.680 | 12.712 |
| 256 | 1,090 | 64,514 | 1,932.822 | 554.364 | 442.494 |

Receipt times are medians over five one-CPU processes per workload, each with a
batch of four. The independent conversion counter recorded medians of 170 and
9,242 small allocations per batch. The component and composed measurements leave
shared-root reclamation, exact allocated bytes and peak live space, general host
resource bounds and whole-guest costs open. The repository does not commit these
harnesses.

C4's out-of-tree native synthetic block-state workloads used Lean 4.35.0 at
STFspec revision `8cf7c9b55a4538c57c4c426deb3bbb433a680dcf`. Each group used two
edited accounts and two read-only accounts over two transactions. The 84 timed
trials covered 16, 128 and 1,024 groups, two account traversal configurations
and both clear settings. The first transaction ran before the clocks. Separate
clocks measured the second transaction's staging, update and incorporation, BAL
materialization for both transactions, and cleanup. The trials checked every
retained storage write, the clear set, the emptied transaction storage writes,
clears and order tables, and the complete ordered BAL wire against a list model.

At 1,024 groups, the BAL had 4,096 addresses and encoded to 164,868 bytes
without clears or 159,748 bytes with clears in each configuration. Across those
four largest cases, median second-transaction incorporation took 29.74–36.09 ms
and BAL materialization took 23.69–30.21 ms. The recorded process peak of
109,592 KiB includes setup and correctness checks. Full-block costs and
asymmetric bulk-merge scaling still need measurements. The repository does not
commit these workloads.

The component records distinguish source checks, analytical bounds and runtime measurements. A saved-root selection is O(1), while reclamation may traverse released objects. Benchmark methodology: no checksum inside the timed loop; include allocation, conversions and composition, and retain cleanup inside the measured workload. Report timings in the unit the workload was divided by (per frame versus per write), so that end-to-end workload averages are not mistaken for isolated operation costs.

### 7.6 Report and implementation handoff

Raw TxRevertible carrier evidence is scoped by EthState §3/§4/§5/§7; its §10 owns
all remaining tracker, lifetime, coupled-order and provider obligations. Complete
record retention and finite sibling controls discharge no S1/S2/W1 or C1–C4 gate.
The raw TxState/StateM handoff is likewise scoped there: exact three-field
assembly and transformer wiring with hash-only codeReads do not discharge those gates.
EthVmCore §3/§4/§5/§7 separately scopes raw VmWorld/VmM wiring and its private
complete clients, plus the functional liftState and its sole literal run equation
with the private complete routing/effect clients. Initialization, actual tracker
errors, execution propagation and lifetime/fuel/guest/cost obligations remain open
there; underlying m effects/failures retain their own interpretation.

Record the workload, hardware, toolchain, source commits, correctness gate, timing method, distributions, allocation/boxing evidence and tracing configuration. No earlier benchmark number settles D1 or D11.

For every implemented operation, record the source-to-Lean row that §4 above specifies: EELS source, Lean declaration, domain, effects, ordered failures, law or theorem, and a regression input or fixture area.

The handoff lists failed gates, uncovered instructions/input classes, conditional proof hypotheses and the corresponding decisions. Adopt only contracts validated by the evidence. Full EEST execution, whole-guest adequacy and cryptographic theorems remain separate deliverables; meeting the criteria above proves none of them.
