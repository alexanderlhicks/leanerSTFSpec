# Conditional correctness of the complete guest

*Status: conditional proof plan. Date: 2026-12-22.*

Reviewed against `tests-zkevm@v21.0.0`, commit `e1a316a06fc3d3e0a5da36fdc78580811e9d8a36`, on 2026-09-28. The pin has since moved to `tests-zkevm@v21.0.6`, commit `59c1473ddfba341babaeca1c97a50e996f639a0b` (DECISIONS P1); the deltas that affect this plan are re-pin items in the owning modules' §10 (GAPS-CROSSCUTTING X16). This is the shared contract for the spec guidance documents. It states a proof plan and its unproved premises; it does **not** certify that the current draft, or a future implementation merely following it, is already complete or sound. [REVIEW](REVIEW.md) records the remaining gates.

## 1. Three distinct correctness statements

1. **Reference fidelity:** the guest produces the same bytes as the pinned Python guest on an agreed domain and reference environment, including validation failures. Host resource/capability differences require the unresolved D14/O12 policy; they cannot be silently classified as irrelevant.
2. **Semantic soundness:** a successful stateless execution agrees with a well-formed, code-authentic full state having the supplied parent root, or supplies a hash collision. This is conditional on data availability, the precise oracle model, and the relevant component refinements.
3. **Accepted-chain security:** that full state and its header context belong to the verifier's accepted chain. Chain ID, activation, parent anchoring and zkVM/compiled-guest correctness are external obligations. A guest success alone does not establish them.

Termination, reference fidelity and hash-based soundness are separate. Mathematical termination must hold without assuming collision resistance. Fixtures provide evidence for fidelity, not universal proofs of these statements.

## 2. Type ownership and adapters

The checked registry is [contracts.toml](contracts.toml). A consumer imports the owner's declaration through an allowed dependency; it must not redeclare a lookalike. Source ownership and type ownership differ: EthBlock claims Python `Log`, while EthVmCore owns Lean `Log` under D27 (accepted 2026-09-28). The interfaces below are Lean-like contracts. A compiled prototype of these interfaces covered one complete path through them, and its dispositions are in `STFSpec/informal/DECISIONS.md` §3.

| Contract | Owner | Required consumer behaviour |
|---|---|---|
| Canonical observation-key table support | EthBase | Q84 supplies exactly the ten Address/Bytes32 declarations and all-value ordinary 20/32-digit model laws in EthBase §3/§5/§7, beside unchanged Q51 Hash32 support. Supplied TxObs and BlockState raw Std fields use those same named dictionaries and existing product mixHash. Public Std membership/insert/union/duplicate/lookup laws retain actual equality without distinct hashes. Bytes32 includes FixedBytes 32 aliases; Address remains nominal. Dictionary arguments belong to the raw Std type: same-name/model replacement after recompilation preserves the intended public-law source boundary, while concurrent dictionaries require identity/transport or rehashing. Base support alone supplies no State carrier/lifecycle, private bucket/storage access, Python iteration identity, F7 replay/failure/observation choice, distribution/security or C1–C4 claim. D22/D23 remain unchanged. |
| HashConsts | EthBase | Acquisition/threading follows F20; existing state/backend contexts retain the same record. |
| Nibbles | EthCommit | Consumers use public bounded digits, List abstraction, pure path laws and Q49 generation/clipped copies/lawful lexical map order; slices copy O(k). |
| Enc, Node, Ref | EthCommit | Preserve complete fields and recursive Array/Option children (EthCommit §3); semantic adoption remains conditional on B3/NEW-COMMIT-1/DISC-003, with remaining gates owned by EthCommit §10. |
| IncrementalMPT | EthCommit | Retain the complete supplied Bool and Ref; the Q55 decoder and local rootHash/mptRoot actions are supplied separately (EthCommit §3/§5/§7.0.9). Mutation, whole root/cache refinement and representation/admission obligations remain owned by §10 (B3). |
| InternalNode | EthCommit | Supply already interpreted byte/list fields and sixteen ordered children; use public assembly/model/query laws. |
| Trie, TrieValue, KeyBytes | EthCommit | Q53 supplies generic storage/safety, the byte-key contract, pure unsecured preparation and typed root composition; remaining concrete consumer contracts require lawful arbitrary-default equality, stored-value `PrepareSafe` distinct from `NoDefault`, injective byte keys with byte-lex order and caller-supplied coherent F20 empty root; initial preparation/root calls prove unsecured. |
| TrieError, Malformed | EthCommit | Keep Q52 path-list/leaf-value-list diagnostics in C14 order, raw compactEmpty distinct from later pathEmpty. Q59 supplies a bare selected-slot diagnostic and pure lookup equations; Q60 supplies collapseIndex, local reached mkBranch diagnostics and update/delete emission (EthCommit §3); frontend emission remains future; witness/guest adapters and reachable outcome projection remain separate, owned by CONTRACT O4/O13. |
| NodeDB, `NodeDB.Authentic` | EthCommit | Share the constructed raw table read-only. Concrete root-binding/agreement consumers require `Authentic keccak256`; Q55 decoder admission accepts arbitrary tables and caches actual occurrence answers. A generic oracle table alone supplies no concrete authenticity; equality of a decoded cache to a reference also needs eligible raw length. |
| CodeDB, `CodeDB.Authentic` | EthStateWitness | Share the constructed table read-only and establish concrete authenticity at backend construction. See [the raw code database premise](#raw-code-database-premise). |
| Account, MathState, `PreState m`, BlockDiff, TxRevertible | EthState | EthState §3/§7 owns supplied Account, raw MathState, raw BlockDiff, raw mathematical apply, raw PreState/TxRevertible carriers and supplied-record ModelsLookups contracts. Raw TxRevertible retains exactly its eight supplied fields, including malformed/disagreeing order indexes; private complete facade clients add no authored public law, tracker/snapshot operation or persistence-cost result. Its §10 owns the remaining lifetime, order coupling and execution obligations. The PreState carrier retains complete supplied functions without a Monad premise; equality adds no action-effect interpretation. Coarse WitnessItem/WitnessError and nominal StateError values retain supplied tags/payloads through construction/elimination; they add no diagnostic or outcome adapter. EthState §§3/7 supplies the standalone uses of StateError. Fault projection and freezing remain open (R29/§10). The witness provider remains open. Context coherence, progress, full backend models and error refinement remain proof obligations. Raw diff callers preserve whole optional payloads and every metadata occurrence. Apply uses all four effect fields and ignores order metadata; it preserves untouched raw entries and requires no WF. Concrete source correspondence requires typed finite nonaliasing account/storage dictionaries with defaults None/zero and coherent F20 constants for code observations. EthState §7.4 supplies the static `BlockDiff.WF` predicate and its single law `BlockDiff.wf_iff` (Q105). Reachable preservation, first-write history and F7 replay policy remain open. Callers use observers and ordered writes; they never inspect backend trie representation. |
| TxObs | EthState | EthState §3/§5/§7 supplies exactly four raw Std sets in accountReads/storageReads/codeReads/createdAccounts order, using canonical Base dictionaries, hash-only codeReads and existing storage-pair mixHash. Arbitrary supplied whole sets are preserved; private complete reconstruction/update/commutation and full-byte/key membership controls add no public law, default or instance. R24 keeps observations outside the saved record and preserves them on restore. D23 linear ownership and monotonicity remain integration obligations. The R22 marker, raw BlockState and nominal TxState/StateM have separate rows. Incorporation, F7 replay and C1–C4 remain open. |
| TxState, StateM | EthState | EthState §3/§5/§7 owns the supplied class-free three-field raw assembly and exact StateT-over-ExceptT alias. Consume complete existing BlockState/TxRevertible/TxObs values; private facade clients verify whole retention, independent replacements and exact run wiring, with Id sequencing controls. Failure returns StateError without transaction state; underlying effects have no rollback interpretation here. The provider codeReads fields match the hash-only source shape. The separate `TxState.new` row describes the supplied constructor. Caller initialization, tracker lifetimes, StateError semantics and freezing, provider and context coherence, D5/S1/S2/W1, F6 refinement, F7, runner settlement proof production (F11) and C1–C4 remain open. |
| getPreStateAccountOptional | EthState | Consume the Monad-only action and six laws owned by EthState §3/§7.1. Read observation precedes block replacement/tombstone selection or one retained provider account action; transaction writes are skipped and typed errors are wrapped unchanged. Generic action equations interpret no arbitrary base effects. Id success preserves whole block/rev and unrelated observations, adds exactly queried semantic membership and, under initial WF/ModelsLookups, returns the block-view account. No failed state is returned. Source probes have separate failed-read observations; other trackers, full-model/provider progress, S2, F7, B14 and resources remain open. |
| getPreStateAccount | EthState | Consume the five wrapper laws owned by EthState §3/§7.1. One optional action defaults only absence using initial retained F20 constants and preserves present accounts, exact success state and failure. Id framing/membership and the existing conditional block-view model compose the optional laws. Typed source correspondence additionally requires coherent empty-code constants; 15 raw-constant controls claim only mathematical behaviour. Other tracker and whole-State obligations remain in EthState §10. |
| getCode | EthState | The Monad-only run law uses the supplied reserved hash and both write maps before the provider call. Consume the Id exact error, whole frame and code-read membership laws independently of lookup agreement. To relate successful bytes to the initial transaction view, supply initial WF and ModelsLookups (EthState §7.1). |
| getAccountOptional | EthState | Consume only the six ordinary laws owned by EthState §3/§7.1. A transaction entry, including a tombstone, wins after marking the read; a miss delegates the pre-transaction action on the marked state, retaining its second insertion. Monad-only action equations interpret no generic effects. Id whole block/rev/unrelated-observation frames, semantic membership, exact wrapped failure and initial WF/ModelsLookups/success transaction-view agreement are supplied. The current defaulted, existence, emptiness and liveness reads consume the optional action. Complete finite native/interpreted retained-frame observations and coherent original-source controls are bounded; error adapters, actual providers, full-State/history, S1/S2/F7 and resources remain open. |
| `getAccount` | EthState | EthState §3/§7.1 owns the five wrapper laws. The wrapper runs one current optional action, defaults successful absence from the initial F20 constants and preserves present accounts, the exact next state and errors. The Id laws consume public optional laws for whole frames, semantic membership, provider failure under both overlay misses and the model under initial WF, ModelsLookups and success. The source bridge requires a coherent empty-code hash. EthState §4 owns the bounded controls, and §10 owns the remaining State obligations. |
| accountExistsAndIsEmpty, isAccountAlive | EthState | Each consumes one current optional account action and classifies its answer with the returned block's F20 constants. It retains the exact successful transaction or error. EthState §3/§4/§7.1 gives the private action controls and conditional transaction-view agreement. |
| `accountExists` | EthState | EthState §3/§4/§7.1 supplies the presence test over the current optional action with private exact action, error and frame equations. |
| trackAncestorAccess | EthState | The standalone R27 action records the first or greatest offset on the block held by the current transaction. It retains the whole revertible and observation fields (§3/§7.1). The standalone BLOCKHASH handler calls this action on a hit. Reachability and runner rollback remain separate. |
| getTransientStorage, setTransientStorage | EthState | The complete read law and private write equations in EthState §7.1 use the raw transaction transient map. The write inserts or erases one full address and slot pair and retains the rest of the state. R25 resets the transient map when it returns a fresh transaction. Caller rollback remains open. |
| copyTxState, restoreTxState | EthState | R24 snapshots the complete revertible record and restores it while keeping the current block and observations (§3/§7.2). The State carrier retains the saved write-order indexes with their map roots. EthVmRunner §7 supplies the entry snapshot and typed preparation rollback. Child rollback composition and the full transaction lifecycle remain open. |
| TxState.new | EthState | Retains the entire supplied block and initializes fresh revertible fields, observations and B1 indexes (§3/§4). Transaction creation in callers, R28 throwaway execution, and incorporation remain separate. |
| `markAccountCreated` | EthState | EthState §3/§5/§7 supplies the standalone R22 insertion under `Monad m`. It inserts the full address into the existing created-account set and preserves the rest of the transaction. The run and frame equations are private. R25 resets the created-account set when it returns a fresh transaction. Snapshot retention and composed use of created-account marks remain open. |
| `preTxAccount`, `preTxStorage` | EthState | EthState §§3/7.2 supplies the standalone BAL value reads from the unmerged block overlay and retained provider. Each returns the complete value or typed error without a transaction update. The private action and Id view proofs specify the read and local provider agreement. EthBlock owns their Q118 index-start memo use (§§7–8). G3 integration remains open. |
| getStorageOriginal | EthState | EthState §3/§4/§7.1 supplies the Monad-only original storage action. It uses the supplied created-account set and block overlay, then the retained storage provider on a miss. Success returns the input transaction, and a provider failure returns its wrapped error. The class-free `TxState.originalAt` reads the original word from created-account membership and the mathematical block view over a supplied base. The private Id success bridge retains its initial WF and ModelsLookups premises. The standalone SSTORE handler uses this action before R11. The public storage precedence laws remain open. |
| `setStorage` | EthState | EthState §§3/4/7.1/7.5 supplies the standalone R15 action, its exact optional-account admission and error, and the successful slot and order updates in the returned transaction. It gives private local order and successful visible-word proofs. The standalone SSTORE handler uses the guarded action after both payments. |
| R25 State incorporation | EthState | Q120 and EthState §7.5 supply the pure stage on the successful post-BAL transaction. The value law uses all four effect fields, and the lifecycle laws retain context, union reads and reset the transaction. Complete extraction uses local validity only at reused indexes receiving replay or erasure. A private law (§7.5) shows that incorporation preserves the well-formedness and agreement of the account, storage-address and present-patch slot indexes when the block and transaction indexes have them. B1 chronology, complete enumeration by the live producer and the EthBlock caller proof remain open. |
| getStorage | EthState | The supplied standalone R11 read uses the transaction slot, transaction clear, block slot, block clear and retained provider in that order. A successful result carries the complete transaction after recording the pair. A provider failure carries its complete wrapped error. EthState §3/§4/§7.1 owns the private action, frame, membership and conditional Id model proofs and the bounded source controls. The standalone SSTORE handler uses this action after R12. The public storage precedence laws remain open. |
| BlockState | EthState | EthState §3/§7.2 supplies the mathematical BlockState.view and exactly its ordinary apply_extractBlockDiff equation for arbitrary raw states/carriers and arbitrary m without class premises. It composes extraction with MathState.apply and forgets metadata through that existing operation; private whole-result/observer/independence clients and complete finite mathematical controls add no WF/history, witness failure/observation, provider/progress or resource/readiness claim. Q85 raw extraction and its seven complete whole-field equations are supplied in EthState §3/§7, for every arbitrary-m raw carrier without classes; direct ordered observers and domain-preserving slot mapping add no WF/history or witness-replay guarantee. EthState §3/§5/§7 supplies exactly the thirteen guided raw fields for arbitrary m without class premises: full PreState, F20 constants, account/storage/code writes, three B1 order indexes, clears, three read sets and optional Nat offset. Complete supplied fields remain exact, including arbitrary metadata/zeros/empty inners/constants and None/Some 0/huge offsets. Raw whole-field clients and complete finite controls are private. State §3 separately supplies BlockState.new and exactly its explicit F20 new_consts public law, for arbitrary m without class premises; all other constructor facts stay owner-private. Empty writes/clears/read sets/B1 indexes and none offset follow source defaults, retaining whole arbitrary provider/constants. Additional public consumer laws require a named consumer and separately reviewed contract. State §3/§5/§7 separately supplies exactly the two class-free logical account/storage membership views and their iff laws on arbitrary raw blocks. They use unchanged canonical dictionaries; no Set provider, enumeration, codeReadSet, raw-set equality, tracker accumulation or BAL sorting follows. The nine-source-field adaptation is explicit in State §3. Acquisition/coherence, transaction sharing, linear ownership, tracker/lifetime/order history, F7, D5/S1/S2/W1, replacement and C1–C4 remain open. |
| Models, CodeAuthentic, CodeChangesAuthentic, ModelsCode | EthStateCommit | EthStateCommit §7.3 supplies code graph and provider agreement predicates with private raw application preservation. Structural WF, backend root agreement and data availability have separate obligations. |
| `FullState`, `FullState.ofMath` | EthStateFull | The carrier retains the entire supplied mathematical state and its structural WF and code-authenticity proofs (EthStateFull §3). Caller composition and availability remain open. |
| `FullState.toPreState`, `FullState.stateRoot` | EthStateFull | Supply the F20 constants to the local provider and standalone root (EthStateFull §§3–5 and 7). Account and storage observations are pure successes. Code retains the reserved default and precise missing error. The transition binds SC4 on the raw applied diff, and the standalone action runs SC4 on the current state. Whole backend agreement, source root correspondence and reachable progress remain open. |
| `FullState.applyChanges` | EthStateFull | Supply the exact `BlockDiff.WF` and `CodeChangesAuthentic` certificates. EthStateFull owns the whole applied state and complete root action comparison (§§3–5 and 7). The actual producer and full-state `stateTransition` caller still owe certificate transport. |
| `FullState.storeCode` | EthStateFull | EthStateFull §§3/5/7 supplies the F21 action and complete projection law. Supply caller constants, the executable certified answer and equality of its erased action to the supplied Keccak query. Digest evidence is required on insertion. Only the projection law adds `LawfulMonad`. Caller construction and a common adapter remain open. |
| `MathState.setAccount` | EthState | Set the raw account option at the selected address while retaining both complete storage and code maps (EthState §§3–5 and 7). |
| `FullState.setAccount` | EthStateFull | Supply structural WF of the raw result. For an admitted old carrier, insertion preserves WF. Deletion requires no selected raw storage map. The carrier reuses its authentication proof. EthStateFull §§3–5 and 7 owns the local boundary and controls. |
| `FullState.setStorage` | EthStateFull | Use the standalone setter for a supplied well-formed full state. The account guard precedes writes, including zero. The result preserves the carrier proofs and frames every other address and both non-storage fields (EthStateFull §3/§4). |
| VmWorld, VmM | EthVmCore | EthVmCore §3/§5/§7 supplies exactly the one-field complete-TxState carrier and StateT-over-ExceptT VmFault alias, without class/WF/coherence premises. Private public-facade clients check arbitrary whole values, replacement, a non-Monad constructor, complete alias/run shape and arbitrary underlying action; Id sequencing retains complete success/world pairs and error payloads. Failure returns no world in Except and implies no underlying-effect rollback. State supplies hash-only code observations; whole-source refinement remains separate. The functional lift is scoped separately below. Initialization, trackers/lifetimes, actual handlers/runner, D5/S1/S2/W1, F6 refinement, F7, runner settlement proof production (F11), fuel/guest and C1–C4 remain separate. |
| liftState | EthVmCore | EthVmCore §3/§4/§5/§7 owns the supplied functional StateM-to-VmM action lift and its sole ordinary complete literal run equation. Monad alone constructs and states the underlying bind/pure expression; lawful simplification uses local laws. The expression contains one action occurrence applied to exactly world.tx, retaining the complete success value/transaction or wrapping the complete StateError in VmFault.state without a returned world. Private facade clients cover arbitrary complete Id results, read/replace/read, failure continuation skipping, complete ordered lawful traces and outer Option failure. Underlying effects/failures stay in m. No MonadLift instance, tracker operation, rollback/lifetime, provider coupling or execution/source/readiness claim follows; remaining State obligations stay in EthState §10. |
| Stack | EthVmCore | Use the seven public bounded-stack APIs and ten ordinary laws owned by EthVmCore §3/§7; the Stack exchange row below covers `swap?`. Models are complete top-first word lists; storage/constructor/injectivity stay private. Arbitrary-error iff laws imply nonfull push/nonempty pop availability; success iff laws support both inverses with actual Stack equality. Indexed reads accept all Nat depths. Only typed Python lists of size≤1024 correspond; handler failure order, actual frame ownership and compiled allocation remain separate. |
| `decodeSingle`, `decodePair` | EthVmCore | Use the existing UInt8-to-Except APIs and eight discharged ordinary equations/error/bounds/injectivity laws owned by EthVmCore §3/§7. Preserve complete ordered pair payloads and the existing nullary invalidParameter. Valid-domain progress and alternative-error exclusion follow from those equations. Handler ordering, gas/PC effects, Stack operations, compiled costs and guest gates remain separate. |
| JumpdestMap | EthVmCore | Use the abstract immutable map, existing factory/contains operations and three supplied ordinary equations owned by EthVmCore §3/§5/§7. Empty/out-of-code absence, PUSH exclusion/resumption and true-hit byte identity are public-law consequences. Supply the intended complete code and establish actual frame code/map agreement; cache provenance and composed costs and ownership remain open. EthVmInstructions §7 owns the local branch ordering. |
| `bufferRead` | EthVmCore | Use the existing Base Bytes/U256 types and the three supplied ordinary bridge/List/size laws owned by EthVmCore §3/§7; no Memory/gas/host-cap premise. Source correspondence retains typed-dependency/representable-width/allocation premises. |
| BALANCE | EthVmInstructions | EthVmInstructions §§3/4/5/7 owns the standalone warmth, charge and read order. Use the actual masked State lookup only after payment. Its Id equations give the complete continuation, exact State observation and selected-price debit. The mathematical conclusion uses the existing EthState lookup domain. Dispatch and composed State, fuel and resources remain open. |
| EXTCODEHASH | EthVmInstructions | EthVmInstructions §§3/4/5/7 owns the masked account read and hash word. It uses the supplied F20 empty account after the ordered warmth and charge. The actual observation gains the account read and retains code observations. Dispatch, composed State and fuel remain open. |
| EXTCODECOPY | EthVmInstructions | EthVmInstructions §§3/4/5/7 owns the paid padded-code copy. The exact Core quote gives the covered destination. Payment expands memory before the defaulted account and raw hash-indexed code reads. The successful Id result uses their actual State observations and replaces the paid byte window. Dispatch, source trace, composed resource and fuel obligations remain open. |
| EIP-7702 designator | EthVmInstructions | Use the complete R-DEL-1 recognition and address-suffix laws in EthVmInstructions §§3/5/7. The two pure functions accept any byte sequence and preserve every retained address byte. The sender check and the delegation resolver consume these primitives. |
| EIP-7702 resolver | EthVmInstructions | At `createEvm`, supply the active State, prices, meter, warm set and original target to `resolveDelegatedCodeAddress`. The complete action and five Id laws in EthVmInstructions §7 separate the two State faults from the inner gas halt. Consume the returned destination, delegation flag, paid meter and warmth on success. The supplied `createEvm` loads the reached code. Checked preparation and settlement coherence remain open. |
| Memory | EthVmCore | DECISIONS Q62 owns the disposition; EthVmCore §5/§7 owns the supplied API and laws, with implementation status in §10. The local-premise handoff below records caller alignment/window and ordering duties; Q63 owns the separate memory-pricing policy contract. |
| MLOAD, MSTORE, MSTORE8 | EthVmInstructions | EthVmInstructions §§3/4/5/7 owns the standalone run laws. Use the actual first pop for the offset and the affordability comparison for the selected base plus the Q63 estimate. The paid window proofs use the Q62 Memory laws, and the exact execution debit gives local Id progress at positive prices. Dispatch, traces, composed G2 and resource bounds remain open. |
| CALLDATACOPY and CODECOPY | EthVmInstructions | The standalone laws in §§3/4/5/7 retain the ordered pop prefix and price only the destination memory window. Use the existing Q62 alignment and coverage and Q63 full quote. At zero length, the Memory value stays identical and the quote retains its seed. Positive total prices give the local Id progress. Dispatch, traces, composed progress and resource bounds remain open. |
| MCOPY | EthVmInstructions | Use the complete two-window snapshot equation in §7. Both windows are admitted by the same Core quote and expansion. The source read precedes the write. The zero-length law retains memory and the quote seed. Source relation, dispatch and composed progress remain open. |
| KECCAK | EthVmInstructions | EthVmInstructions §§3/4/5/7 owns the standalone handler. Q62 and Q63 give the exact paid read after the Core quote and execution charge. The generic law exposes one bind to the supplied D5 query and retains its complete answer. Id provides the concrete digest and local strict progress at positive selected prices. Generic coupling, dispatch, traces and composed G2 and resource bounds remain open. |
| GasCosts | EthVmCore | Use the raw constructor, projections and two ordinary ext/eta laws in EthVmCore §§3/5/7, including the complete Q135 group. Raw aliases are independent; refund is signed, blob fields use existing Base.U64 and BLS arrays admit arbitrary lengths. Equal selected opcodeAdd cost and the same meter give equal complete chargeGas results. EthFork values/coherence, broader B8 classification, StateGasCosts, supported consumer domains and Memory pricing remain separate. |
| BlockGasCounters | EthVmCore | Use the raw constructor/projections and two ordinary ext/eta laws owned by EthVmCore §3/§7; retain complete independent execution, state and blob fields. Full BlockOutput belongs to EthBlock; actual block coherence, capacity arithmetic and checked failure precedence remain separate obligations. |
| StateGasCosts, VmLimits, VmConfig | EthVmCore | Use the exact raw data constructors/projections and six ordinary ext/eta laws owned by EthVmCore §3/§5/§7. StateGasCosts retains four Nat inputs; VmLimits retains three Nat fields; VmConfig retains the complete costs/stateCosts/limits records. Equal selected opcodeAdd prices and the same meter give equal complete chargeGas results even when unused stateCosts/limits differ. EthVmCore supplies the three Q132 amount observers and their product laws, and every supplied caller reads them. This includes the standalone SELFDESTRUCT creation charge (EthVmInstructions §2.7) and the failed-child credit in CALL resume. The system-transaction reservoir is not implemented. Effective source binding, limit specialization and actual frame/target consistency remain open; Q63 pricing is supplied separately through its ten ordinary laws; actual caller/coherence/resource obligations remain open. |
| MessageCallGas, `calculateMessageCallGas`, `initCodeCost` | EthVmCore | Q64 and EthVmCore §5/§7 own the supplied VmConfig-first signatures/default and six discharged ordinary laws. Retain the complete cost/subCall result; local transport needs only selected effective-stipend or init-price equality. Private public-law clients derive complete actual charge/error, affordability, rounding and explicitly financed local potential consequences. Bounded typed comparisons and their current/captured-default/host premises are owned by Core §3. Actual cfg/frame/target coherence, general source/default agreement, earlier CALL payments/state spill, child return and settlement remain caller-owned; no global WF or whole G2 result is supplied. |
| Stack exchange | EthVmCore | Q82 and EthVmCore §3/§5/§7 own the supplied all-Nat Option operation and exact two ordinary laws. Public-only private clients derive actual identity/commutation/involution and complete cell/size effects. SWAP1–16 uses (0,k), SWAPN (0,n), EXCHANGE (n,m); source gas/decode/bounds/mutation/PC order remains with handlers. Capacity and private Array preservation supply no frame ownership, compiled allocation or C1–C4 result. |
| OverflowSite, VmFault | EthVmCore | Core §3/§4/§5/§7 supplies exactly the two nominal carriers with private complete public-facade clients. Preserve the entire State-owned StateError (including nested WitnessError), raw Nat offset or overflow site. Q93 supplies the raw fee sites, Q95 the PC and GAS sites and Q109 the NUMBER and GASLIMIT sites. EthVmInstructions owns their checked producers. Separate witness handling, other producers, lifting, adaptation, classification and B14 freezing remain governed by their owners. InternalError and frame exits remain distinct; actual propagation and outcome projection remain open. |
| GasMeter, ExceptionalHalt | EthVmCore | The supplied charge kernel (ten all-raw-meter laws) and commit/two rollback boundaries (eight laws on their local proof domains), plus refund/repay (seven all-raw-meter laws) and four local transfer operations (eight laws, forfeit only on pending-spill-zero) and signed refund addition/scalar maximum (four unconditional laws), plus transaction state-gas usage (one signed equation on its local baseline-to-grant proof), are owned by EthVmCore §3/§7. Consumers retain the complete six fields and use the public equations; no global WF, refund-sign or schedule premise is needed for the charges, refund/repay or ordinary restore; commit/entry restore/forfeit carry only their source assertion proofs. Nominal halt vocabulary supplies no producer/settlement implementation. |
| EvmGasAllocation, `allocateEvmGas` | EthVmCore | Q65 and EthVmCore §3/§5/§7 own the supplied VmConfig-first API, two local subtraction proofs, raw two-field result and four discharged ordinary laws. Nine private public-law client groups and finite complete controls are supplied; actual caller bridges remain open. Preserve floor/admission ordering; establish relevant admission/allocation cap consistency or the allocation cap proof independently. System transactions supply separate grants and bypass this helper. |
| TransactionGasSettlement, `settleTransactionGas` | EthVmCore | Q66 and EthVmCore §5/§7 own the supplied U256-refund API, three local gas proofs, raw complete four-field result and five discharged ordinary laws. Private public-law clients and complete finite controls are supplied in Core §3; actual callers remain open. Retain the signed-state clamp and pre-refund block dimensions, all source subtraction domains and the original checked refund-conversion boundary described below. |
| BlockEnvironment, TransactionEnvironment | EthVmCore | Use the exact raw eleven-/sixteen-field constructors/projections owned by EthVmCore §3/§5/§7; private complete facade clients and full-value controls are supplied there. Retain independent quantities/address roles, complete provider values, ordered duplicate arrays and Option distinctions. Raw construction/reconstruction/updates reduce directly without extra admission, defaults, proof fields or public helper laws. Oldest-first/at-most-256 history belongs to intended construction/source correspondence. State, BAL and paid-write bookkeeping keep their existing owners. Actual frame/world construction, history lookup/admission, capacity/intrinsic/settlement consumers, F8 transport, F20 lifetime, the runner settlement producer proof (F11) and execution/resource/readiness remain open. |
| AddrSet, SlotSet, Frame | EthVmCore | Use the exact two Std.ExtTreeSet aliases and raw nine-field constructor/projections owned by EthVmCore §3/§5/§7. Base owns nominal Address and lexical address/slot ordering; Std owns set membership laws. Preserve all independent fields, complete provider values and supplied raw log shape. Raw construction/reconstruction/updates reduce without added admission or public helper laws. EthVmRunner §§3 and 7 supply the standalone depth-0 frame in `createEvm`. Checked and composed creation, source-Evm refinement, control/parent integration, F8 transport/actual producer emission and all execution/resource/readiness claims remain open. |
| ChildSettled | EthVmCore | Core §3/§5/§7 supplies exactly the transparent four-assertion predicate and constructive Decidable instance on every raw Frame/Bool. Success requires only committed spill = 0; failure additionally resets pending spill, signed refund and reservoir to baseline. Private rollback/forfeit clients require input committed spill = 0 and retain whole Frames; ordinary rollback cannot establish that premise. EthVmInstructions supplies the entry committed-spill clause from `childFrame`. The supplied `incorporateChild` and both resume operations use the predicate for returned children. Non-top preservation through child execution, settlement and snapshot restore, F11 proof production and runner composition remain open. On the checked precompile route, the local Q138 precompile adapter supplies the returned proof from zero entry committed spill (`toNonTop`, EthVmRunner R-LOOP-3 and §7). |
| FrameCtx, Evm | EthVmCore | Use the supplied exact fifteen-data-field context with its sole local depth proof and two-field Evm, owned by EthVmCore §3/§5/§7. Complete private facade clients and controls retain every provider input. Depth is 0 through 1024 independently of raw config.limits.stackDepthLimit; code/map, environments, addresses and flags have no global coherence restriction. EthVmInstructions owns the supplied read-only result/signature types and the local CALL and CREATE context constructors. EthVmRunner §§2.2 and 7 supply the standalone depth-0 context in `createEvm`. RunnerEnv assembly, composed inheritance, source coherence, handler effects, world/control/parent integration and F8 transport remain open. |
| `emitTransferLog` | EthVmCore | Core §3 supplies the immutable context systemAddress field and the helper's explicit address argument after Frame (F8); actual constructors must inherit it. Local zero/complete nonzero log laws quantify arbitrary address/topic; source refinement instantiates the pinned Fork address and F20 topic. The pure helper and two complete-Frame laws are supplied (EthVmCore §3/§7). Standalone SELFDESTRUCT uses the helper (EthVmInstructions §7), and so does the supplied message-entry preparation (EthVmRunner §7). `processCall` emission and composed transport remain open. |
| FrameResult, TransactionOutput | EthVmRunner | EthVmRunner §3/§5/§7 supplies exactly the raw three-/eight-field records and private complete facade clients. Preserve independent complete fields, raw log-rope shape, extensional deletion sets and signed state usage. Nat refund storage adds no word-range check (Q66). Actual producers, source casts and settlement remain open. |
| `incorporateChild` | EthVmCore | Supply `ChildSettled` for the actual returned child and its failure flag. L-INC gives the exact combined potential. Success repays pending spill, appends logs and takes all three unions. L-WARM-MONO gives the two warm-set equalities under the caller's subset proofs. Runner integration, the F11 producer proof and composed G2 remain open. |
| `FrameResult.toChildOutcome` | EthVmRunner | EthVmRunner §3/§4/§5/§7 supplies the proof-taking adapter and private facade clients. Use it with the frame and error's `ChildSettled` proof (F11). The child-return gas bound is a separate G2 premise. |
| RunnerEnv | EthVmRunner | EthVmRunner §3/§5/§7 supplies the exact raw three-field Monad-only carrier: complete Core PrecompileTable/VmConfig and Base Address, with private complete facade construction/reconstruction/update and stored-certificate clients. No selected table/config, defaults, admission or execution is supplied. Intended BlockConfig.runnerEnv forwards cfg.system.systemAddress beside the table/config and `createEvm` copies it into FrameCtx. This copy is supplied. Actual assembly, runner child transport and `processCall` emission remain open. Coherence belongs to intended construction/refinement, without a global raw-context predicate or new Q83 interpretation. |
| VmWorld, Log, LogRope | EthVmCore | VmWorld contains one TxState. TxObs and the ancestor cursor have one authoritative location. LogRope flattening defines visible order. |
| PrecompileResult, `PrecompileFn m`, MeterOk, `PrecompileTable m`, SatisfiesM | EthVmCore | EthPrecompiles creates implementations and EthFork installs pricing closures. EthVmRunner uses the same types. Core §§3, 5 and 7 supply the exact two-constructor result, unconstrained function alias, transparent meter predicate and four-field Monad-only certified table carrier, reusing Q83 action factorization and its exact Id law. Intended routing is Precompiles/Fork→BlockConfig.runnerEnv→RunnerEnv. The actual lookup-domain, installed-provider and dispatch/lift proofs remain open. |
| Precompile address identifiers | EthPrecompiles | EthPrecompiles §§3–5 supply the named 20-byte values for future table assembly. Active-set selection and lookup correspondence remain open. |
| KZG raw versioned hash | EthPrecompiles | EthPrecompiles §3/§5/§7 supplies the canonical fixed global tag, raw ByteArray → Base.VersionedHash helper and complete ordinary byte-result law. PointEvaluation must reuse that owner; its proof/gas/table/frame implementation remains open. Q46/source-class/host domains remain explicit. |
| SHA256 | EthPrecompiles | EthPrecompiles §§3–5 and §7 supply the direct configured charge, complete digest bytes and meter laws. Q46 supplies the original-input domain for the FIPS model. The provider remains total. Q83 normal form and action factorization, table installation and runner settlement remain open. |
| RIPEMD160 | EthPrecompiles | EthPrecompiles §§3–5 and §7 give the exact configured charge and complete meter and digest laws. Base supplies the left padding and EthHash the digest. Host comparison uses Q19 and DISC-005. Q83 normal form and factorization, table installation and runner settlement remain open. |
| IDENTITY | EthPrecompiles | The standalone entry takes the supplied VmConfig and returns the complete charged meter and unchanged bytes, or the nominal out-of-gas halt. EthPrecompiles §§3–5 and §7 own the exact local action equations and controls. The normal form, Q83 factorization, table installation and runner settlement remain open. |
| BLAKE2F | EthPrecompiles | EthPrecompiles §§3–5 and §7 supply the local action equations for length rejection, denial, paid flag rejection and paid success. EthHash supplies the exact-size parser and the complete 64-byte compression model over UInt32 counts. Q83 normal form and factorization, table installation, runner settlement and the paid-input resource bounds remain open. |
| MODEXP | EthPrecompiles | Use the supplied standalone entry and its ordered checks, configured charge and complete paid output (EthPrecompiles §§2.3 and 7). The three public fixed-source pricing helpers stay the pinned reference (EthPrecompiles §5). The private Q83 witness needs a lawful monad. Table installation and Runner composition remain open. |
| Ops and byte conversions | EthVmInstructions | Use the supplied 153-member enum, total UInt8 encoder/optional decoder and two ordinary round-trip laws (EthVmInstructions §§3/5/7). Preserve the literal source byte assignments and all 103 unassigned bytes. |
| `opImplementation`, `step` | EthVmInstructions | Supply the unchanged context and frame to the selected action. At EOF or on an unassigned byte, keep the frame and consume the exact stop or halt from R-DSP-2. The runner still owns trace, child execution, settlement, fuel and guest composition. |
| StepResult and requests/resume | EthVmInstructions | EthVmInstructions §3/§5/§7 supplies exactly the raw seven-field CreateRequest and fourteen-field CallRequest and private complete facade clients, without extra admission, public helper laws or grant/staticness/settlement policy. Preserve independent Nat grants, complete nominal values/addresses/input/code bytes/flags and output-window words. The exact six-constructor indexed StepResult and class-free Handler alias are supplied by the same owner, with complete private facade clients and exactly the two strict local child bounds against the literal Core limit. Handler retains the original ctx index without returning context. The exact four-field ChildOutcome is also supplied there, retaining the complete frame/output/error and an already supplied Core ChildSettled frame error.isSome proof. Private controls exercise the dependent proof and complete payload. The runner must produce the settlement proof at the non-top return (F11, EthVmRunner §7). The standalone CALL-family handlers supply their indexed requests. The rows below describe the supplied handlers and resume operations. The runner must execute the child and supply the evidence required by resume. No handler imports the runner. The F10 proof handoff, wiring EthVmRunner's local F11 producer into the runner, source/admission, fuel, resource and guest obligations remain open. |
| `runPrecompile` and the checked table route | EthVmRunner | The supplied raw adapter installs the complete successful meter and output, or restores state gas and forfeits execution gas on halt (EthVmRunner §§3, 4 and 7). The supplied Q138 precompile adapter in R-LOOP-3 takes a selected enabled hit and restores the supplied snapshot through `liftState` on halt. Its complete action erases to the R-CALL-3 route through `runPrecompile` with the same restore under `LawfulMonad`. The private message selection supplies local routing and the entry snapshot handoff (EthVmRunner §7). Composition into `processCall`, the checked runner and settlement remain open. |
| Top-level value-transfer charge | EthVmRunner | The supplied `createEvm` calls `chargeValueTransferToNonAliveAccount` with its complete `VmConfig`, meter, recipient and value (EthVmRunner §§2.2, 3–5 and 7). The dead-account branch uses the shared Q132 new-account price. State liveness and the VM lift determine the observed world and failure route. The local R-TOP-2 rollback is supplied by `Internal.prepareTopLevel`. The reached source conditions and checked caller composition remain open (EthVmRunner §7). |
| CREATE and CREATE2 handlers | EthVmInstructions | Use the suspended parent, indexed request and resulting world when a handler returns `.create`. The world carries the nonce update. The handler takes any new-account debit from the Q132 observer. EthVmInstructions §§3–5 and 7 give the ordered local actions and the conditional bound through resume. Runner dispatch, settlement and the child-return bound (G2) remain open. |
| Standalone CALL-family handlers | EthVmInstructions | Use the returned world and suspended parent when `call`, `callcode`, `delegatecall` or `staticcall` admits a child. The request supplies the exact grants, destination and code, copied input, output window and opcode flag. EthVmInstructions §§2.6 and 7 own the local effect order. The reached quote and expansion cover the full nonempty requested output window. Source and admission refinement, dispatch, transport of that bound to resume, settlement and G2 remain open. |
| Immutable CALL child context | EthVmInstructions | Use the supplied `childCtxOfCall` at the CALL entry in R-LOOP-2 with the admitted request and supplied strict depth proof. The Q108 law combines the opcode flag and parent flag and gives the complete context, including F8 inheritance. Pair it with `childFrame` built from the request's grants. Source producer agreement and runner integration remain open. [EthVmInstructions §§2.6 and 7](modules/EthVmInstructions.md#7-contract-and-laws) |
| Immutable CREATE child context | EthVmInstructions | Use `childCtxOfCreate` at the CREATE entry in R-LOOP-2 with the supplied `.create` request and depth proof. EthVmInstructions §7 gives the whole constructor, exact jump analysis on the init code and the F8 configuration and system address equations. Combine the context with `childFrame`. Runner dispatch and composed F8 transport remain open. |
| Mutable child frame | EthVmInstructions | Use `childFrame` at both EthVmRunner R-LOOP-2 entry paths with the request's grants. EthVmInstructions §3/§7 owns the two source slices and the initial committed-spill clause. Connect this clause to the returned outcome through execution and settlement (F11), and prove the returned potential bound (G2). |
| CALL-family resume | EthVmInstructions | Call `resumeAfterCall` with the original suspension data, active config, settled outcome and the copied-window proof `hw` (F10, EthVmInstructions §5). EthVmRunner R-LOOP-2 must retain or recover the stronger requested-window proof from the reached producer. The raw `StepResult.call` and `Handler` do not carry it. This handoff is separate from the F11 settlement evidence. |
| CREATE and CREATE2 resume | EthVmInstructions | Call `resumeAfterCreate` with the original suspended parent, request and stack-room proof, the active config and the settled outcome. EthVmInstructions §§3, 5 and 7 supply the local operation and potential equation. A failed charged creation credits the active config's Q132 new-account amount. The source relation must identify the EELS child target with the request address. |
| STOP | EthVmInstructions | EthVmInstructions §3/§5/§7 owns the supplied handler and complete stop_run transformer equation under Monad alone. Use that law to retain the entire frame except PC+1 and the entire world, with empty output under literal underlying pure; source-entry output/error and field relations are separate. Generic pure has no supplied effect interpretation. Dispatch, reachable-entry/trace/source-model refinement and fuel/resource/guest gates remain open. |
| RETURN and REVERT | EthVmInstructions | Use the eight local Q92 laws in EthVmInstructions §7. Both pops precede charging, and each terminal result retains the whole world, the PC and the separate frame return data. The Runner owns settlement. |
| SELFBALANCE | EthVmInstructions | EthVmInstructions §§3/4/5/7 owns the standalone payment, current-target State read and stack results. Use the actual paid transaction, including the observation on overflow, and the exact selected-price debit on continuation. Dispatch, trace, composed State and fuel remain open. |
| TSTORE | EthVmInstructions | The standalone handler checks static context, pops twice, charges the supplied price, lifts the R23 State write, and advances PC (§3/§7). The state action owns the precise transient-map update. Dispatch, runner rollback and lifetime remain open. |
| LOG0 through LOG4 | EthVmInstructions | The local handler pops the full operand prefix, uses MemoryGas and the exact admitted read, and appends through LogRope (§3/§7). Paid static failure retains its expansion without emitting a log. Dispatch, rollback and receipt incorporation remain open. |
| ADD, SUB, MUL, DIV, SDIV, MOD, SMOD and SIGNEXTEND | EthVmInstructions | EthVmInstructions §3/§5/§7 owns the supplied Monad-only handlers, thirty-two complete ordered case laws and sixteen actual Id accounting/progress laws. Consume actual public pop/push witnesses and complete residual failure frames/worlds; use the independent selected opcodeAdd/opcodeSub/opcodeMul/opcodeDiv/opcodeSdiv/opcodeMod/opcodeSmod/opcodeSignextend Nat price. Empty/singleton underflow precedes charge; OOG retains both pops; success changes stack/PC/execution gas only. Phi loss equals selected cost and strict progress needs only 1≤cost. Source agreement separately specializes selected cost to 3 for ADD/SUB or 5 for MUL/DIV/SDIV/MOD/SMOD/SIGNEXTEND and supplies field relations; raw zero prices remain admitted. Trace, runner integration, settlement, whole source-world/reachability and composed gates stay open. |
| ADDMOD and MULMOD | EthVmInstructions | EthVmInstructions §3/§5/§7 owns the two supplied Monad-only handlers and fourteen ordinary local laws. Consume all five complete run cases per handler, including third-pop underflow, actual three-pop/residual/push witnesses and complete frame/world equations. The independent selected opcodeAddmod/opcodeMulmod Nat price admits zero and arbitrary size. OOG retains all three pops; zero modulus still charges. Use public U256.toNat_addmod/U256.toNat_mulmod models for unbounded intermediates. Actual Id potential loss equals selected price; strict progress needs only 1≤price. Source price 8 and field correspondence remain separate; no new global WF, source-world, dispatch, reachability, fuel/resource or guest claim follows. |
| EXP | EthVmInstructions | Use the handler and exactly six ordinary laws owned by EthVmInstructions §3/§7. Complete Monad-only equations retain both ordered pops, residual failures, push availability and whole world under literal pure. Actual-Id accounting needs the real base/exponent stack model; strict progress adds positivity only of the complete charge from the independent raw base/per-byte fields. Whole source-world, reachable/trace/dispatch and G2–G7/C1–C4 obligations remain open. |
| LT/GT/SLT/SGT/EQ | EthVmInstructions | Use the six per-opcode laws in EthVmInstructions §7. The complete run equations give the ordered residual stacks and retain the complete supplied world. The Id equations account for each raw selected price. Positive price gives the local strict progress case for G2. `process_call` consumes each source exceptional halt under O8. Lean dispatch and settlement remain open. |
| ISZERO | EthVmInstructions | Use the five local laws in EthVmInstructions §7. The ordered run equations retain the complete world, and the actual Id accounting equation tracks the selected price. Strict progress also requires a positive price. The handler contributes locally to G2. |
| AND/OR/XOR/NOT/BYTE/SHL/SHR/SAR/CLZ | EthVmInstructions | Use the 52 local laws in EthVmInstructions §7, with the source and price correspondence in §3. The run equations give actual ordered pop and push witnesses and retain the complete world. Each continuing Id run accounts for its selected raw price and makes strict progress at positive price. Source `process_call` first consumes each exceptional halt under O8. Trace, dispatch, settlement and composed G2 remain open. |
| POP | EthVmInstructions | Use the five local laws in EthVmInstructions §7. The complete run equations cover empty underflow, shortage after one pop and success, with whole world retention. The continuing Id equations account for the selected raw price and give local G2 progress at positive price. The Lean O8 settlement handoff, dispatch and composed G2 remain open. |
| JUMP and JUMPI | EthVmInstructions | Use the ordered run equations in EthVmInstructions §7 and supply the intended map. The equations preserve the world and expose the residual stack and any charge on failure. They account for exact Id potential loss on continuation and give strict progress at positive prices. Map provenance, source trace, dispatch, settlement and composed G2 remain open. |
| JUMPDEST | EthVmInstructions | Use the two run equations in EthVmInstructions §7 for denial and payment with the supplied world. Payment advances the PC by one and retains the stack. The continuing Id equations give exact price loss and strict progress at positive prices. Source trace, dispatch, settlement and composed G2 remain open. |
| PUSH0–PUSH32 | EthVmInstructions | Consume the three complete run equations and the Id accounting laws in EthVmInstructions §7. They preserve gas-denial priority, account for the paid full-stack halt and expose the actual successful stack update. The paid Q91 source premise comes from the related source fetch (EthVmRunner R-LOOP-1). Dispatch, settlement and composed G2 remain open. |
| DUP1–DUP16 and DUPN | EthVmInstructions | Use the run equations and Id accounting laws in EthVmInstructions §7. They preserve the supplied world, charge before depth or capacity checks, and expose the actual successful peek and push. DUPN uses the Core decoder after the paid Q91 read. The source fetch supplies the fitting start. Dispatch, settlement and composed G2 remain open. |
| Bounded context words | EthVmInstructions | Use the selected `FrameCtx` projections in EthVmInstructions §3 and its local laws in §7. The run equations expose the exact word, successful push and gas charge while retaining the supplied world. Source context construction and dispatch remain open. |
| SWAPN and EXCHANGE | EthVmInstructions | Use the twelve local laws in EthVmInstructions §7. Each handler charges its selected price before reading the padded byte, then decodes before checking depth. The success laws expose the actual Core swap and both entry words. The Id laws account for the selected price and give strict progress at positive prices. Q91's source fetch premise, dispatch, settlement and composed G2 remain open. |
| SLOAD | EthVmInstructions | The standalone handler checks entry warmth by current target and full slot key, inserts a cold slot, then charges the selected execution price. Denial retains the pop and slot warmth and skips State. Payment lifts one current-storage read (EthState R11). The returned State world and exact pushed value feed the continuation. Dispatch and composed execution remain open (§3/§4/§7). |
| SSTORE | EthVmInstructions | EthVmInstructions §§3–5 and 7 supply the Q102 charge result and standalone handler. The charge result uses Core's Q132 storage-set observer for the state debit and optional credit. The handler uses Core's sentry, refund, credit and separate payments, and lifts State R12, R11 and R15 in §2.4 order. Payment halts and the write continuation use the complete transactions returned by the reached State actions. Dispatch, reachable provider and runner relations, R15 reachability and G2–G7 remain open. |
| BLOBHASH | EthVmInstructions | The handler pops the full index, charges the supplied execution price and pushes the selected 32-byte versioned hash as a word, or zero outside the supplied array. Its complete local run laws keep the world and all other frame fields. Positive price supplies local progress. Dispatch and composed execution remain open (§3/§4/§7). |
| CALLDATALOAD | EthVmInstructions | The standalone handler uses the Core pop, charge and padded-buffer contracts and the Base exact byte conversion. Its local frame and whole-world equations are in §7, with pinned source controls in §4. Dispatch and composed progress remain open. |
| GASPRICE and BASEFEE | EthVmInstructions | EthVmInstructions §7 states the local action and Id accounting boundaries. Each entry uses its own immutable raw fee and tariff. A paid conversion fault carries the selected Q93 site. Frame results retain the original world, and any successful continuation spends exactly the selected price. Core R-EXC-2 owns the guest-route caller premises. Dispatch, settlement and composed progress remain open. |
| CALLDATASIZE, CODESIZE and RETURNDATASIZE | EthVmInstructions | Q94 and EthVmInstructions §7 give the local action and Id accounting laws. Charge the selected tariff before converting the complete selected byte count. Use the current frame's return-data buffer. The exact whole-size observation needs its own fitting premise. The complete denial and paid-full laws cover arbitrary raw sizes. Dispatch, caller relations and composed progress remain open. |
| RETURNDATACOPY | EthVmInstructions | Use the local run and Id accounting laws in EthVmInstructions §7. Pass the charged frame from a paid bounds halt to settlement. The successful source relation uses the host return-data length bound for the U256 slice end. Dispatch, settlement and composed G2 remain open. |
| EXTCODESIZE | EthVmInstructions | Use the supplied Q107 standalone handler and its private local equations. The pop and warmth precede payment, which precedes both State reads. Use the local fitting premise for successful source comparison and a positive warm surcharge for strict local progress. Runner integration and composed execution remain open. [EthVmInstructions §§2.10 and 7](modules/EthVmInstructions.md#7-contract-and-laws) |
| PC and GAS | EthVmInstructions | EthVmInstructions §7 supplies the local action and Id accounting laws. After payment, PC checks the entry counter and GAS checks the paid execution balance. The Q95 nominal sites distinguish the failed conversions. Core R-EXC-2 owns the actual caller bounds. Dispatch, source relation and composed progress remain open. |
| NUMBER and GASLIMIT | EthVmInstructions | Q109 supplies the two checked block-field handlers and distinct Core fault sites. Use the ordered local equations in EthVmInstructions §7. The actual decoded guest caller must transport both uint64 fields from the payload through the header and immutable VM context (EthVmCore R-EXC-2). Runner integration and caller proofs remain open. |
| BLOBBASEFEE | EthVmInstructions | Q134 uses the paid quote and ordered local equations in EthVmInstructions §7. Preserve the two distinct outer faults through the existing Block adapter. The admitted caller must establish positivity of the selected denominator (EthVmCore R-EXC-2). Runner integration, guest fault propagation and composed progress remain open. |
| SWAP1–SWAP16 | EthVmInstructions | EthVmInstructions §7 owns the three complete run equations and two local Id accounting laws. Charge before the depth check. Use the Core `Stack.swap?` result to exchange both original cells at their exact indexes, retain stack length and world, and advance PC by one. The paid underflow retains the charged frame. Dispatch, halt settlement and composed G2 remain open. |
| TLOAD | EthVmInstructions | Use the standalone handler in EthVmInstructions §3/§5/§7 with the Core stack/charge/lifting and State transient-read contracts. The successful Id result retains the whole world and charges the selected execution price. §4 compares local frames and shared state fields at the source price. Dispatch, interpreter traces and resource/fuel gates remain open. |
| BLOCKHASH | EthVmInstructions | The standalone handler uses the actual pop and configured charge before selecting history. It calls State R27 before pushing a supplied hash. State R24 preserves the updated block cursor. The missing-ancestor branch supplies the exact O13 fault under the local EELS bounds. §4 tests the local source effects. Dispatch, guest propagation and G2 remain open. |
| BudgetPolicy, `phiBudget`, `constBudget` | EthVmRunner | Supplied selectable mathematical vocabulary over the existing complete Core meter, owned by EthVmRunner §3/§5/§7. All raw fields and every Nat constant including zero are admitted. The raw `runFrame` uses the caller's policy at reached ordinary child entries. B11 selects `phiBudget` for configured Amsterdam. The production integration and G2–G7 guarantees remain open. |
| ExecKind | EthVmRunner | Supplied nominal three-constructor entry carrier, owned by EthVmRunner §3/§5/§7 and exported by its facade. Private Conformance clients check exhaustive elimination and all ordered constructor inequalities. The `Exec` relation, its exact form and execution guarantees remain open. |
| InternalError, CheckedResult, `CheckedT`, RunM, `runVmChecked` | EthVmRunner | EthVmRunner §3/§5/§7 supplies minimal source-free fuelExhausted depth storage and exact Type-level aliases without class premises. Actual `.run.run` retains `m (Except InternalError (Except ε α))`. Every future caller must propagate the internal channel without treating it as a validation error; the F14 VM adapter is supplied below; actual caller propagation, execution and guest projection remain open, as do the F11 producer proof and G2–G7. |
| Withdrawal | EthBlock | EthBlock §3/§5/§7 owns the supplied raw R-BLK four-field carrier. Retain every independent Base.U64/Address value and the amount in Gwei. The actual Q81 SSZ dictionary and its three external certificates are supplied there, with private support/layout/count clients and complete interpreted controls. The forward RLP reference instance and its private model/domain/wire controls are supplied there. Q97 supplies the named trie byte dictionary in EthBlock §§3–5. Raw/guest decoding, root laws, processing and Q53 root-input composition remain open. |
| Header gas-limit check | EthBlock | Use the Q103 Bool through the Block facade. The supplied Q114 base-fee helper passes the selected costs, both limits and the local factor proof. EthFork owns the Amsterdam values. The actual header caller must transport its configuration and proofs. [EthBlock §§5 and 7](modules/EthBlock.md#7-contract-and-laws). |
| Header base-fee calculation | EthBlock | Use the supplied Q114 helper over `GasCosts` and `BlockParams` in EthBlock §§5 and 7. The header caller passes its selected records and four proofs, propagates a gas-limit rejection, and compares the returned fee before later header checks (§2.6). The private `checkHeaderBeforeParentHash` is that caller. It reaches the helper through private `headerBaseFee`, and private `validateHeader` runs it first. The Amsterdam proof construction and the public block caller remain open. |
| Header, PrevHeader, ParentHeader | EthBlock | EthBlock §3/§5/§7 owns the supplied raw R-HDR fields and nine common parent getters. Preserve the complete supplied variant and nominal Base fields. The three forward RLP models and private complete wire/size/domain clients and mathematical controls are supplied there. Complete assembled Encodable remains local to standard wire/raw inverse claims. The history observer below hashes its latest Amsterdam header. EthBlock supplies the typed readers (Q141), and EthStateless R4 supplies the ordered fallback. The private R-VH `validateHeader` supplies header validation and parent-hash authentication inside private `prepareBlockEntry`. The public block and guest callers remain open. |
| `HeaderError` | EthBlock | Use the twelve R-VH tags supplied by EthBlock §§3–5. Each tag is a nullary constructor. `BlockError.header` retains the tag. The private `validateHeader` supplies the validator, and private `prepareBlockEntry` calls it. Guest routing and the public block caller remain open. |
| Block error carriers, adapters and `BlockM` | EthBlock | Use the five nominal carriers and explicit State and VM routing in EthBlock §§3–5 and 7. `BlockM` specializes Runner's F14 alias and preserves the outer internal and inner typed results. Actual Block and guest consumers remain open. |
| BlockAccessList and its six records | EthBlock | Use the raw layouts, six forward RLP models and typed hash in EthBlock §§3 and 5. The hash queries the complete `Rlp.encodeOf bal.toList` in supplied array order. Q47 applies to the assembled model for standard source-wire correspondence. Use the builder materialization for the ordering and disjointness in §6. Use the supplied Q101 validator through the Block facade. The body caller supplies the selected `cfg.gas.blockAccessListItem` and its positivity proof after requests and BAL construction. EthBlock §§2.8/5/7 owns the call and result. Typed decoding, caller proof transport and execution composition remain open. |
| `BalBuilder` | EthBlock | Use `BalBuilder.empty` and `BalBuilder.setIndex builder index` through the Block facade. EthBlock §§3–7 owns the private tables and index-update contract. EthBlock supplies the Q112 raw mutations. The Q118 updater supplies the builder’s current index to each indexed mutation. Use `BalBuilder.build` for the accumulated tables and `buildBlockAccessList` to include both raw block read sets. The Block incorporation caller remains open. |
| `updateBuilderFromTx` | EthBlock | The supplied Q118 updater captures first-use memos from the unmerged block view and follows recorded write orders (EthBlock §§2.11, 5, 7 and 8). A local failure returns its diagnostic. Earlier provider effects follow the supplied monad. On success the future Block caller passes the returned transaction state to the supplied State incorporation stage. Caller error propagation and G3 integration remain open. |
| `BlockError.ofBalUpdateError` | EthBlock | Use the supplied Q119 pure conversion in EthBlock §§2.12 and 7. The caller passes the complete reached Q118 error, with State errors using the existing adapter. Actual propagation and CONTRACT O13 remain open. |
| Access | EthBlock | Use the raw transaction access entry from EthBlock §§3–5 and 7. Its account and ordered slot array retain the supplied fields independently. Transaction envelope encoding and decoding retain that order. Conversion to state access sets remains open. |
| Transaction records, `Transaction`, `BlockTx` | EthBlock | Use the five raw records and two sums in EthBlock §5 (Q104). The decoded records supply Base bytes and the complete ordered transaction collections. The outer block entry carries the whole legacy record or the original typed bytes. EthBlock §§3–4 and 7 own the raw storage evidence and supply `hasAccessList` for raw format classification. EthStateless supplies future payload adapters. |
| Transaction envelope encoder | EthBlock | Use `encodeTransaction` in EthBlock §§3–5 and 7. Legacy retains the complete record. Each typed arm already supplies the tag and one complete RLP body. Q47 applies to the whole assembled typed item for source wire agreement. R-TRIE owns the legacy byte encoding and exact typed-byte placement. |
| Transaction envelope decoder | EthBlock | Use `decodeTransaction` in EthBlock §§3–5 and 7. It preserves structured legacy and decodes each selected raw schema with the complete error. The caller owns index attachment and the routing in EthBlock §2.12. |
| Transaction hashes | EthBlock | Use the six nominal signing operations and `getTransactionHash` in EthBlock §§3–5 and 7. Each makes one `KeccakQuery` on its complete preimage and forwards the answer. The full typed arm queries the supplied bytes directly. Sender recovery and trie value placement retain their own contracts. |
| `calculateMaxGasFee` | EthBlock | Use the standalone R-CT execution fee product through the Block facade. The inclusion caller passes the decoded transaction and its stored gas as the explicit limit. EthBlock §§3–5 and 7 own the product and private checks. Effective price, blob surcharge and ordered inclusion remain with the caller. |
| `checkNonce` | EthBlock | Use the standalone R-CT comparison through the Block facade. Supply the complete decoded transaction and the sender account nonce as a Nat. EthBlock §§3–5 and 7 own both mismatch payloads and equality. The caller owns lookup, error propagation, inclusion order and nonce updates. |
| `calculateEffectiveGasPrice` | EthBlock | EthBlock §§3–5 and 7 supplies the local error, helper and single complete law (Q106). The caller supplies the actual transaction index and maps both local failures after the sender read and before the later inclusion checks (EthBlock §§2.5 and 2.12). Caller composition remains open. |
| Block gas capacity | EthVmCore | EthVmCore §§3–5 and 7 supply the Q110 local error, helper and sole complete law. R-CT computes the blob request, supplies `cfg.gas`, the selected U64 maximum and the three proven counter bounds, and calls the helper before reading the sender account. EthBlock attaches the actual index to each ordinary rejection (§2.12). B8 maximum transport and caller proofs remain open. |
| IntrinsicGasCost | EthBlock | Use the raw carrier from EthBlock §§3–5 and 7. Retain the supplied execution cost and calldata floor independently. EthBlock §7 supplies the Q111 calculation and its complete law. The caller supplies the decoded transaction, sender and selected configuration. The standalone R-VT checks use this result (Q113). Capacity checks, runner wiring and settlement remain open in EthBlock §10. |
| `validateTransaction` | EthBlock | Use the supplied Q113 operation and laws through the Block facade. EthBlock §§2.4, 5 and 7 own the contract. Pass the decoded transaction, selected configuration and supplied sender. The successful result supplies both execution bounds for R-CT allocation and floor-versus-transaction for the existing settlement helper. The fourth bound records floor-versus-cap at admission. Actual inclusion and caller transport remain open. |
| Block | EthBlock | Use the raw R-BLK record in EthBlock §§3–5 and 7. Retain the whole header and all three arrays, including every entry in supplied order. The carrier accepts any ommer array. R-EB owns the later ommer check. |
| `BlockChain σ`, `getLast256BlockHashes` | EthBlock | Use the supplied full-state carrier and raw history observer (EthBlock §§3–7). The caller owns history maintenance and authentication. |
| `ChainContext` | EthBlock | Use the raw chain ID, whole ordered hash array and supplied parent variant (EthBlock §§3–5 and 7). EthStateless owns the guest's authenticated history. R-EB owns the execution and VM environment handoff. |
| Receipt, EncodedReceipt | EthBlock | Use `encodeReceipt` with the decoded transaction and complete receipt (§§3–5 and 7). Its output carries the legacy record or complete prefixed bytes. The raw typed carrier also accepts empty bytes. Pinned wire agreement uses Q47's assembled `Rlp.Encodable` and the Q99 source premises in [EthBlock §7](modules/EthBlock.md#7-contract-and-laws). Q125 supplies the receipt trie-value dictionary. Use the standalone `decodeReceipt` on stored producer results under the EthBlock §7 premises. Dense trie inputs and request integration remain open (EthBlock §10). |
| `makeReceipt` | EthBlock | Supply the decoded transaction, EthVmRunner's `TransactionOutput.error`, post-settlement cumulative gas and ordered logs. EthBlock owns the complete envelope action and bloom queries (§§3–5 and 7). The R-PT call and receipt storage remain open. |
| BlockOutput | EthBlock | EthBlock §§3–5 supplies the raw ten-field record with independent counters, encoded value arrays, log rope, ordered requests and BAL. Initialization, ordinal root inputs and block execution remain open (EthBlock §10). |
| `BlockAcc m` | EthBlock | The raw three-component product carries the supplied output, block tracker and BAL builder in order (EthBlock §§3–5 and 7). Initialization and body execution remain open. |
| `BlockConfig m`, `BlockConfig.runnerEnv` | EthBlock | EthBlock §§3–5 and 7 supplies all nine raw fields and the Monad-only projection. It forwards the complete certified table and system address and groups the three VM policy fields. Selected Fork assembly, table installation and actual runner calls remain open. |
| ExecutionPayload, NewPayloadRequest | EthStateless | Use exactly the nineteen-/four-field raw constructors/projections in EthStateless §3/§5/§7, with private complete arbitrary clients and whole finite controls in §4. Retain every independent whole field, including actual Block.Withdrawal and ExecutionRequests providers, all opaque bytes and ordered duplicate arrays. Raw storage adds no admission, effects, public helper laws or schema; actual Payload/NewPayloadRequest dictionaries and their Q81 certificates, private count/support/layout clients and complete mathematical wire controls are supplied there. Standalone decoding, the raw-value R3 interface, payload validation, Header adapters, source-host agreement and whole-guest, resource, security and readiness obligations remain separate (§10). |
| ProtocolFork | EthStateless | The complete historical carrier and total forward UInt8 tag observation are supplied under EthStateless §3/§4/§7, with private complete facade proofs and literal guards. EthFork §3 owns the five selected schema constants; EthStateless §3/§5/§7 supplies the nominal selector via a private bounded transport and four transparent owner aliases, with private all-supported/selected coherence proofs and complete facade controls. No public inverse, schema decoder, guest policy or resource/readiness result follows (EthStateless §10). |
| five execution-request item types | EthStateless | Use the exact nominal raw constructors/projections owned by EthStateless §3/§5/§7, with private complete facade proofs and controls in §4. Preserve all independent Base fields and complete byte/unsigned observations, without admission or amount conversion. The five actual Q81 dictionaries and fifteen certificates, with private actual Serializable/CountRecoverable/full-wire clients and complete finite controls, are supplied there. The raw aggregate is supplied by the handoff below; its actual schema/certificates are supplied there, and the selected input decoder reads the item lists. Standalone decoding, source-host agreement, payload validation and whole-guest composition remain open (§10). |
| ExecutionWitness, StatelessInput and StatelessValidationResult | EthStateless | The exact three-field raw StatelessInput and private whole-field clients/complete nested controls are supplied under EthStateless §3–§7, using actual NewPayloadRequest, ExecutionWitness and Base.U64 without admission or authored public helper laws. The actual input dictionary and three Q81 certificates, private actual count/support/layout clients and complete 48-input/385957-byte mathematical controls are supplied there. Its co-located private generic public-law size foundation and actual raw request-size formulas, operation-local encoded-size laws, fixed classifications and inherited child/member support are described in EthStateless §3/§4/§7. Its private raw count/leaf bounds, operation-local encoded forms, actual input-to-request support and strict later witness-start bound are supplied there with exact hypotheses in §7. The selected R2 decoder supplies the success equivalence in EthStateless §7. The private byte entry roots the admitted request with the proof from `decodeAdmittedInput`, then prepares the witness (EthStateless §§3 and 7). The raw-value R3 interface, O2 and whole-guest, security, resource and readiness obligations remain open (§10). The raw three-array witness and private complete facade clients/controls are supplied under EthStateless §3/§4/§7; the actual witness dictionary and three Q81 certificates are supplied under EthStateless §3/§5/§7, independently of Serializable/Rootable, source backing and host premises. R2 decodes the witness within the selected input. R4/R5 validates the header chain and prepares the node and code databases for the selected parent. Standalone witness decoding and the handoff to the concrete witness backend remain open. EthFork §3 supplies the five F8 wire-limit values, and EthStateless §3/§5 supplies their transparent consumer aliases without wire admission; the actual witness schema consumes those aliases. The bounded output record/serializer/sentinel and ordinary complete layout, size and injectivity laws are supplied under EthStateless §3/§7; its §10 owns the remaining input and guest obligations. EthConformance §7 supplies the host output decoder left inverse, and a private proof there gives exact re-encoding of every accepted output wire. Expected bytes are independent of a containing fixture's block-validity label. |

### Private CALL preflight gas handoff

EthVmCore §3/§4/§7/§10 owns the private successful-prefix composition clients and
complete six-field controls. Consumers must establish the actual successful
overhead/state/forwarding operations, exact post-charge calculator budget and
explicit stipend, and exact drained/saved/full-return amounts. The numeric identity
is returned.phi+E=initial.phi+t; strict progress additionally needs t+1≤E and
nonincrease t≤E. Literal zero memory/extra does not identify arbitrary cfg.zero
with source ZERO. Matching state credit can repay old pending spill, so potential
preservation supplies no complete raw-meter rollback. Actual handler/effect/error
ordering, source coherence/reachability, child execution/returned-potential bounds,
runner incorporation/settlement/step/loop, settlement proof production (F11),
B11 production integration, D5, S2 and G2–G7 remain separate.

The same owner supplies private arbitrary-return clients after the actual drain.
For returned execution g and arbitrary reservoir R, accounting is
returned.phi+E+cost=initial.phi+g, and strict progress holds iff g+1≤E+cost.
Only g≤subCall is needed to recover the worst-case stipend bound and its financed
strict/nonincrease consequences. Phi excludes R, baseline and refund, so these
statements require no reservoir bound. Whole-field equations and complete controls
retain all raw fields. A local child.phi≤grant hypothesis implies gasLeft≤grant,
but no running child supplies that hypothesis here. ChildSettled alone permits
gasLeft=grant+1 for either flag. Actual returned-phi bounds, handler effects and
successful-child credit bookkeeping, F11 proof production, source/default/host
agreement, settlement/step/loop, resources, security and guest/readiness remain open.

### Supplied raw execution-request aggregate handoff

EthStateless §3/§5/§7 owns the exact five-array `ExecutionRequests` carrier over the
existing nominal request-item types. Private facade clients retain arbitrary whole
arrays through construction, reconstruction and independent updates. Complete
`Array.toList` observations determine the record and public conversions recover
every field. Private finite controls observe every item field/byte/value, including
empty and unequal arrays, repeated and reordered items, and each update with all
siblings retained. The actual aggregate Q81 dictionary and three certificates,
private CountRecoverable/Serializable/full-wire clients and complete mathematical
controls are supplied in EthStateless §3–§7. Consumers keep all five ordered lists
and the actual child dictionaries. The selected input decoder reads the
aggregate. The private byte entry roots the admitted request using the
proof from `decodeAdmittedInput` (EthStateless §§3 and 7). Standalone
decoding and the raw-value R3 interface, source-host agreement, payload
validation and whole-guest composition remain with EthStateless §10.
This handoff supplies no admission, effect, resource, security or readiness result.

### Supplied local SSZ count-recovery handoff (Q87)

[EthCodec §5/§7](modules/EthCodec.md#7-contract-and-laws) owns the actual-value
predicate and complete ordinary constructor iff. Consumers compose immediate list
width and every actual-member obligation, or exact container arity and every ordered
paired-field obligation. Empty variable-child outer lists inspect no unused nested
values; direct zero-byte fixed products remain eligible. Leaves, limits and masks
add no support or typing certification. Q80 forward support remains independent.
EthCodec §§3 and 7 supply the Q88 raw decoder, its exact success law and
round trip. Success is exactly the encoding of a Serializable, CountRecoverable
value under the supplied raw tag. Q88 leaves rejection tags and their order
unspecified. EthStateless §7 supplies canonicality in both directions for the
selected R2 decoder. Typed callers still need transport through their actual
schema adapters and typing premises. The private byte entry uses the request
`Rootable` proof from `decodeAdmittedInput` to compute the reached root, then
prepares the witness (EthStateless §§3 and 7). The raw-value R3 interface,
source invocation, large-scope and host premises, and guest O2 bridge remain
open.

### Supplied generic SSZ schema forward handoff (Q81)

[EthCodec §5/§7](modules/EthCodec.md#5-interface) owns the five-field metadata
carrier and two direct forward wrappers with complete ordinary raw-call equations.
Consumers retain the actual dictionary `s`, actual `s.toValue a` and only the
requested operation's Serializable or Rootable proof. The forward equations need
no validity, descriptor WF, inverse or opposite-operation support premise.

Every actual instance owner separately proves all three external §7 certifications:
descriptor WF and both adapter directions. EthStateless §3/§5/§7 supplies the actual
ExecutionWitness, ExecutionPayload, five request-item, ExecutionRequests,
NewPayloadRequest and StatelessInput dictionaries and their three certificates each.
EthBlock §3/§5/§7 supplies the actual Withdrawal dictionary and its three certificates.
The ordinary NewPayloadRequest descriptor delegates both actual child types/models/inverses;
validity composes actual child predicates, and reverse child certificates retain WT
plus success. Private count/support/layout facts and complete mathematical controls
remain separate. Consumers needing certification cite actual instance proofs. Neither
metadata nor the three certifications alone establishes raw operation support.
Actual source schema/name/order/coercion/reflection correspondence and successful
decode→dataclass→fresh-view support stay with the concrete owner. No decoder guard
or execution-validity premise follows; O2 freedom and guest/resource/security/cost
and readiness claims remain separate. The existing private output consumer stays
unchanged.

### Supplied pure transfer-log handoff (F8)

EthVmCore §3/§5/§7 supplies `emitTransferLog` and exactly two ordinary whole-Frame laws
on arbitrary raw frames and supplied address/topic. Zero returns the actual frame;
nonzero updates only logs through public append/singleton leaf, preserving full ordered
bytes and occurrences, including equal parties. Chronology and each unchanged-field fact
follow through private public-facade clients. The finite out-of-tree SOURCE binding (not
reproducible from this repository) retains its explicit bottom-first Stack adapter and
three finite-set membership adapters, without literal-JSON or whole source-Evm
agreement.

Standalone SELFDESTRUCT supplies `ctx.systemAddress` and the existing F20 topic
after its guards, charges and transfer (EthVmInstructions §§2.7 and 7).
The Runner producer must also supply these values after its own guards.
Composed context transport, Fork value assembly, F20 acquisition and lifetime,
log discard and settlement, generic D5 coupling, fuel, ownership and cost,
and the VM and guest gates remain open.

### Supplied local SSZ root support (Q78)

EthCodec §5/§7 supplies `Ssz.Rootable` and its sole complete ordinary constructor
law. Consumers use actual child membership, exact equal-length/zip alignment,
declared sizes/limits, basic uint widths and the strict nested actual count
bounds in the appropriate units. Bool lists use one byte per basic Bool; fixed
vectors are composite elements. No typed packer is exported; Q79 supplies the raw
root result separately. Fixed vectors and containers acquire no count-mix-in bound.

Empty lists of unused malformed composite schemas can be Rootable without WF;
empty direct uint lists still inspect basic width. Private facade clients derive
Rootable→WT through public laws, independently by value and descriptor induction.
They explicitly refute a global Rootable→WF claim. Source construction visits
unused schemas, so class/name/reflection/order/coercion and the capacity-256
`more` premise remain local, along with backing/cache/hash/global/alias/host
coherence. Q79 supplies sparse false activity slots as depth 0 zero chunks in raw
contents, without adding a slot-builder API.

Actual decoded view→dataclass→fresh-view support remains separate from Q79’s
raw root-result law. Preserve every source-accepted byte input while investigating
the bridge; request rooting precedes semantic execution checks, including empty
transactions or headers and execution-invalid requests. No new decoder guard,
provider or schema field follows from this predicate alone. Source failure/resource
order, O2/O12/O13, security/binding, C1–C4 and readiness remain open with their owners.

### Supplied computational SSZ root handoff (Q79)

[EthCodec §5/§7](modules/EthCodec.md#7-contract-and-laws) owns the exact C-indexed
`Ssz.hashTreeRoot` and its sole complete ordinary constructor-result equation.
Callers retain named t/v/h and use the entire public equation. Its inline basic
bytes, ordered proof-independent child graph, capacities and sparse ranks are
stable mathematics; private workers are not consumer seams. Rootable's public
law supplies the actual child support/arity/count/classification premises. Local
projections, ordered certificates and physical bounds exist under C, and
actual-value induction determines all recursive results. An empty actual
composite list visits no unused malformed schema. Fixed vectors/containers gain
no count-mix bound; Bool lists use bytes and byte vectors remain composite list
elements. Progressive contents contain exactly the finite activity positions,
with depth 0 zero chunks at false bits and a separate full mask mix.

These raw roots are computed before inner semantic validation in the source.
Actual schema names/field order/classes/reflection/coercions, construction of
unused schemas and capacity 256 `more`, source backing/cache/hash/global/alias/
endian/host coherence and executed-path zero-table availability remain local.
The actual decoded view→dataclass→fresh-view bridge must preserve every tag,
ordered child, declared size and nested count. No decoder guard or execution/
nonempty-header/transaction premise is added. Finite original comparisons,
mathematical-only extensions and excluded no-result cases stay distinguished.
O2/O12/O13, request binding/external anchors, source resource/failure order,
C1–C4 and readiness are unchanged and remain separate obligations.

### Supplied SSZ zero-hash handoff (Q73)

[EthCodec §5/§7](modules/EthCodec.md#5-interface) owns the two supplied values and
two complete ordinary laws; §3/§4 owns the twelve private mathematical and six
independent facade client groups. Consumers derive branches, complete zero bytes,
ordered prefix/lookup/width and every successor's FIPS digest trace from those
laws and public Base/Hash contracts. Each SHA input has exactly 64 bytes, so the
local standard-domain premise is discharged without a depth premise.
The prefix includes 64 and excludes 65, while the recurrence remains defined at
65, 255, 256 and every Nat. Original source correspondence retains initialized
globals/aliases/hash behavior, nonnegative actual table indices below 256,
constructors/cache history and successful host execution. Mathematical root 256
claims no source table success. Source-only groups 0–3 remain UNRUN; no
source-runtime profile, merkleization, root admission, failure/outcome, compiled
sharing/resource, C1–C4 or guest/readiness obligation follows from the zero-hash
laws.

### Supplied progressive SSZ contents-tree handoff (Q75)

[EthCodec §5/§7](modules/EthCodec.md#7-contract-and-laws) supplies the optional-depth
`Ssz.merkleizeProgressive` and its complete ordinary public recurrence. Empty at
any Nat depth is the zero chunk. Each nonempty level uses a prefix of capacity 2^depth
and recurses on the suffix at depth + 2; local slicing discharges the ordinary
provider's physical capacity, so no caller premise is added. Starting at 0 takes
capacities 1/4/16/64. Ordinary calls may omit depth; first-class clients needing
Array→Bytes32 fix depth 0 explicitly, while `@Ssz.merkleizeProgressive` has the
underlying Array→Nat→Bytes32 type. Full ordered facade clients derive arbitrary-depth
recurrence/reference/finite-fold/reconstruction and local 64-byte FIPS consequences.
The contents tree alone does not bind counts. Q76 supplies the local length mix-in;
Q77 supplies the activity mix-in; source
node/backing/hash/global/cache/table-path/host correspondence, schema admission and
actual decoder/adapter-to-Rootable support remain consumer premises/open obligations.
EthStateless `decodeAdmittedInput` supplies the request Rootable proof.
No O2/O12/O13, error policy, resource, guest or readiness gate follows.

### Supplied SSZ length mix-in handoff (Q76)

[EthCodec §5/§7](modules/EthCodec.md#7-contract-and-laws) supplies exactly
`Ssz.mixInLength root len h` and its complete ordinary SHA equation. Natural List
lengths and Bytes sizes pass directly, with precisely their own `len < 2^256`
proof, including every nested consumer. No WF, WT or Rootable premise substitutes
for that local fact. Public Base byte laws expose all 32 count digits; the exact
64-byte message gives the FIPS bound 512 < 2^64 independently of count range.
Private facade clients derive full digest/byte consequences, equality/proof
transport and intended-count U256 observations using existing public laws.
`U256.ofNat` preserves a natural count only when its range is proved; it is not
an unrestricted admission bridge. Boundary/outside counts have no API argument,
not a chosen runtime rejection. Actual decoded count bounds, schema/adapters,
source order/class/backing/alias/cache/host agreement and root
binding and guest/O2/O12/O13/resource/readiness gates remain open with consumers.

### Supplied active-field mix-in handoff (Q77)

[EthCodec §5/§7](modules/EthCodec.md#5-interface) supplies the local-width helper
and sole complete ordinary equation. A caller supplies exactly `active.length ≤ 256`;
private arithmetic derives the numeric 256-bit fit. Public Base laws expand all 32
low-first mask digits after every supplied root byte; the fixed 64-byte message
supplies 512 < 2^64 for the full public Hash FIPS digest relation. Private facade
clients use all named root/active/h arguments and complete public laws.
Source correspondence additionally requires the actual source class, names,
nonempty/finaltrue/population/width admission, including `more` membership at
capacity, and ordered sparse activity positions. The supplied root must already
commit to the contents tree with inactive zero nodes. Mathematical mask packing
does not establish those premises or raw-list injectivity: trailingfalse padding
preserves the preimage. Actual guest masks are all true, with 19 and 5 entries respectively, without a
user-supplied-mask decoder contract. Source eager construction versus lazy/cache
hashing and backing/root/hash/global/alias/host coherence stay local. Q78 supplies
the local Rootable law. Actual decoder/adapter-to-Rootable support, enclosing
roots/binding, guest/O2/O12/O13 and resource/cost/readiness gates remain separate;
Q70/Q71 stay unchanged.

### Supplied raw SSZ pack handoff (Q72)

[EthCodec §5/§7](modules/EthCodec.md#5-interface) owns the supplied component helper
and its single complete ordered byte-observation law; §3/§4 owns source premises
and the six private property/client groups plus 15 whole-byte controls. Consumers
use that law and public Base byte/fixed-byte contracts. Flattened output recovers
the complete input prefix, but equal chunk arrays imply input equality only with
equal input lengths. If the first input is 32-byte aligned, concatenation preserves chunk
append. There is no root or length-binding seam.
Actual typed packing, schema/codec/root and adapter inverses, class/count/backing/
offset/cache premises, source-host/differential obligations and compiled costs
remain with their consumers; no guest/error/resource gate follows from raw chunks.

### Transaction-gas caller handoff (Q65, Q66)

[EthVmCore §5/§7](modules/EthVmCore.md#5-interface) owns the exact supplied
allocation API/four laws and supplied settlement API/five discharged laws; §3 owns
local allocation/settlement evidence and source correspondence, and §10 the
remaining actual caller obligations. Allocation reads only the
relevant execution cap. Equal relevant caps transport its local proof/result;
whole-config equality is unnecessary locally, while actual frame/target policy
coherence remains separate. Keep ordinary validation's floor checks and ordering,
and match the allocation cap to the admitted cap or establish its bound afresh.
A larger admission cap alone does not justify a smaller allocation cap. Do not
impose an ordinary allocation identity on the independent system grants.

Private local clients derive the positive-part state bound from explicit entry
partition, returned/baseline and final-potential hypotheses. Composing the public
allocation equation additionally gives settlement execution ≤ the same cap when
the caller supplies both floor bounds. These local premises are not a reachable
Runner invariant. Settlement callers establish all three local gas bounds, retain complete result
fields and supply a validated existing Base.U256 refund. Runner's supplied raw
`TransactionOutput.refundCounter : Nat` (EthVmRunner §5) remains unchanged.
For an actual successful output n, retain `n < 2^256` and reconstruct the exact
word using existing `U256.ofNat?_eq_some_iff`, `U256.ofNat?_toNat` and
`U256.toNat_lt`. A raw Nat observation does not itself prove that range; the
validated bridge and actual caller bounds remain unimplemented, with no public
adapter or new reachable rejection.

The private ordinary preparation-failure client in EthVmCore §3/§7 composes the
existing public laws with exactly the two allocation proofs, admitted F≤T and
partial-meter baseline≤R0/refund=0. Restore/post supplies pending-spill-zero;
forfeit then gives the complete final meter `(0,R0,R0,0,0,0)`, also from the
constructed entry meter. Allocation derives R0≤T; state usage and refund are zero,
with both unsigned bounds and existing U256 checked reconstruction. These facts
derive the remaining settlement proofs locally, giving complete result
`(max(T-R0,F), T-max(T-R0,F), max(T-R0,F), 0)` on both routes. Its six complete
numerical specializations assert no source reachability. Actual admission/cap/floor
transport, preparation assertion derivation, normal/child accounting and refund
bounds, system behavior, fees/providers/counters and G1/G2 remain open. There is
no new public API or actual Runner/cast implementation.

Signed meter refund conversion needs both unsigned bounds at its source phase.
Preparation restore/forfeit precedes cast `vm/interpreter.py:279`, before the
state-usage argument :285–287; normal TransactionEnd tracing :303–308 precedes
cast :312, before state usage :318–320. Preserve both points and the existing
proof/fault obligations rather than postponing conversion to block settlement
(`fork.py:1055–1064`). Base.ofInt? is the signed from_signed factory; unchecked
negative Int.toNat or wrapping ofNat also cannot replace unsigned construction.
Int.toNat on state usage has the distinct intended clamp semantics. The helper
proves no actual runner range, source-fault reachability, fee/provider effect,
transaction conservation, progress, resource or guest/readiness result.

### Supplied immutable buffer read

[EthVmCore §3/§7](modules/EthVmCore.md#3-eels-source-map) owns the supplied
`bufferRead` API, ordinary laws and conditional source correspondence. Consumers use
existing Base Bytes/U256 and the bridge/List/size laws. Public clients obtain empty
Bytes equality, unavailable/contained models and right-padding extension through
the existing Base law with its explicit window premise. No representation helper
or additional public law is exposed. Remaining resource/ordering/Memory obligations
are owned by EthVmCore §10 and REVIEW.

### Supplied Memory local-premise handoff (Q62)

[EthVmCore §5/§7](modules/EthVmCore.md#5-interface) owns the supplied exact API and ten
discharged ordinary laws. The implementation uses actual existing Base Bytes and
private packed aligned Memory storage; public clients unfold neither provider.
Initialize new frames with `Memory.empty`. For each expansion, establish
only `n % 32 = 0`; the operation appends exactly n zero bytes. For reads supply
`k = 0 ∨ s + k ≤ m.size`, and for writes supply
`v.size = 0 ∨ s + v.size ≤ m.size`. These local erased proofs do not require a
global frame invariant or a GasMeter premise. Size counts bytes, and alignment is
structural. No raw constructor or arbitrary-byte ingress is available to callers.

After a write, derive the read-window witness by rewriting the result size using
`Memory.size_write` and reusing the original write/read window proof. The
read-after-write and disjoint-read laws therefore introduce no additional semantic
premise or exported witness helper. Empty windows remain admitted at every Nat
offset; disjointness explicitly permits either window to be empty. Immutable read
values support later overlapping read-then-write copy clients without a new API.

The supplied Q63 pricing laws produce aligned increments and coverage; public-only
clients derive actual Memory expansion size and admitted windows/preservation. Actual
handlers must still connect their operands and write payload lengths to those windows. Preserve source charge-before-allocation,
return-buffer checks and static-check ordering. Source agreement covers only
intended aligned/admitted typed inputs and successful host premises; raw reads clip
and writes can grow outside that domain, without adding a guest rejection.
Remaining implementation, ownership, cost and readiness obligations are owned by
[EthVmCore §10](modules/EthVmCore.md#10-gaps) and REVIEW. Q63 owns the separate
memory-pricing policy contract; its local helpers and proofs are supplied under
EthVmCore §3/§5/§7.

Q63's supplied pricing helpers receive the caller's VmConfig. Compute ext without changing memory or charging gas; its discharged alignment law supplies the existing expansion proof, and its coverage law with the supplied Memory size/expand laws derives each listed empty-or-in-bounds window. Private public-only clients also derive complete same-size/permutation/duplicate/subsumed result invariance, seed-aware composition through actual Memory.expand, and admitted-read preservation. A write still requires the actual payload-size equality. Preserve actual source charge-before-allocation, return-buffer/static/init-code checks and CALL-family ordering. Local relevant-price congruence suffices for the arithmetic component when the target satisfies the same arithmetic/input interpretation; passing a config alone proves neither that fact nor coherence with the executing frame/other operations. No evm-asm or stateless-pancaketh runtime config shape is assumed or inspected. Actual caller/coherence, source-host, allocation/resource, L-MEM-BOUND and whole VM/guest obligations retain their owners.

### Supplied jump-destination handoff

[EthVmCore §3/§5/§7](modules/EthVmCore.md#3-eels-source-map) owns the supplied
abstract immutable map, two existing operations and three ordinary all-code/all-Nat
lookup equations. Call `validJumpDestinations` on the intended complete code and
use `contains` through those public equations. Private public-law consumers derive
head behavior, PUSH data exclusion/resumption/truncation, non-PUSH advancement,
true-hit bounds/byte identity and arbitrary out-of-code absence. Consumers neither
construct maps nor inspect bitmap storage. Semantic immutable sharing is distinct
from compiled allocation/sharing/ownership.

Frame assembly must establish that the map belongs to the executing code.
Future code-hash caches require authentication and coherence. Use the
local JUMP and JUMPI ordering in EthVmInstructions §7. The finite source
comparisons rely on typed dependencies and the successful host premises.
Caller coherence, composed costs, C1–C4 and whole VM and guest readiness
remain open.

### Internal first-write order premise

[EthState §3/§7.5](modules/EthState.md#3-eels-source-map) supplies the raw
persistent `WriteOrder` support; its component laws are owned by EthState §7.5. WF is
exact inverse/bound consistency; Agrees separately equates optional forward
presence with an arbitrary associated write map, including tombstones and zero.
The standalone R14 action couples account writes to the account index.
The standalone R16 action preserves the storage address index under local
premises. R17 sequences the R16 clear and the R14 tombstone write. EthState
§7.5 owns their private proofs, including the reads retained across R24
snapshot restoration. Incorporation, reachable
extraction and account-read history remain open, together with S1/S2 and
composed C1/C4. Paired-root finite
tests do not establish the whole State invariant or select F7 clear traversal.

EthState §§3/5/7.5 supplies R18 `modifyState`. It brings
the defaulted account and its returned transaction into the callback and write,
then performs the current emptiness read before conditional R17. Both typed
failure branches use the existing StateM result. Provider and source models
remain separate.

EthState §§3/4/5/7.5 supplies R19 `moveEther` and `createEther`. The
transfer feeds the completed sender transaction to the recipient's R18
action, including for a shared address. Credit uses one R18 action.
Use the exact checked arithmetic and typed StateM errors at this seam.
Caller reachability, provider and world agreement, and error projection
remain open.

EthState §§3/5/7.5 supplies R21 `setCode`. The caller supplies the code hash
under D5. The action stages the bytes at a nonempty hash before applying R18
to the account. The existing R24 snapshot restores the staged bytes together
with the other revertible fields. EthStateCommit owns hash agreement.

EthState §§3/4/5/7.5 supplies the R20 balance and nonce actions through
R18. Use the exact U256 replacement or unbounded Nat successor. The
resulting account determines R17 clearing, and R24 restores the
revertible record after success. Caller bounds, composed provider and
world effects and fault projection remain open.

EthState §§3/4/5/7.5 supplies the R17 balance-preserving clear through
R16 and R18. Use the transaction returned by the first storage clear and
the supplied empty-code hash from its entry block. R18 handles the
resulting empty account and R24 restores the complete saved revertible
record. Actual caller integration and fault projection remain open.

### Supplied mathematical transaction view

EthState §3/§5/§7.1/§7.2 owns class-free `TxState.view`, exactly block view followed
by applying whole revertible effects. Its raw conversion is Lean-private, using
direct WriteOrder observers and domain-preserving slot mapping. Consumers use only
`TxState.view_account?_eq`: a transaction entry, including a tombstone, overrides
the block-view account; a miss observes the block view. This unconditional law has
the `getAccountOptional_model` consumer, whose operational theorem
requires the initial WF/ModelsLookups/success premises. The operation-specific
`getCode_model` uses the private raw code-map equation with the public block,
application and lookup contracts. Complete native and
interpreted finite controls compare raw account/storage/code maps. Metadata,
transient, providers, constants and observations add no mathematical effects;
private whole-construction proofs retain exact metadata. Traversal uses existing
entries, with no O(1), history/WF, S1/S2/W1, F7, backend, guest or C1–C4 result.

### Raw mathematical-state premise

[EthState §3/§7](modules/EthState.md#3-eels-source-map) supplies the Account value
provider and raw three-map MathState with total `account?`, `storageAt` and
`code? σ consts h`. Missing address/slot storage defaults to zero; optional account
absence differs from a present empty account. The caller's empty-code hash bypasses
raw code lookup; missing nonreserved model code remains `none`. Provider missing-code
errors (B2) remain unchanged. Source correspondence requires coherent F20 constants;
the model itself accepts arbitrary records and raw maps.

The [raw and structural laws](modules/EthState.md#raw-mathematical-state-observer-laws)
retain raw field/lookup extensionality and exactly three `WF` clauses: nonzero slots, nonempty inner maps and storage-domain
inclusion in accounts. Raw lookup extensionality keeps whole optional inner maps
and all raw code hashes. Fixed-constants observer equality cannot determine raw
code, even under `WF`; code authenticity/completeness are separate premises.
`wf_empty` proves only the empty raw triple's structural invariant. Raw mathematical
application is supplied by EthState §3/§7; mutation, providers, reachability,
diff/order/overlay preservation, S1/S2, commitments
and consumer/resource gates remain open. Complete finite native/reference-list
observations and retained sibling checks establish no composed cost bound.

### Supplied lookup context and bounded structural preservation (Q57–Q58)

[EthState R8/§3/§5](modules/EthState.md#3-eels-source-map) supplies
`ModelsLookups consts ps σ₀` as success-only agreement. Each tracker proof uses the fixed initial
BlockState record/provider carried by the participating contexts. Full binary
Models supplies lookup agreement at EthStateCommit's concrete `constsId`; using
it at the execution record requires F20 coherence. Arbitrary supplied-record lookup
agreement supplies no authentication, availability or root agreement; D5/X7 generic
coupling remains open.

[EthState §7.4](modules/EthState.md#74-invariants-exported-to-other-libraries) owns
Q58's supplied StructuralPremises and ordinary laws. Initial
MathState.WF plus deletion-to-clear and raw storage-change address-to-post-account
presence suffices for structural apply preservation, including empty patches and zero
writes with arbitrary metadata, code and account fields. Q105 supplies static
diff WF in the same section. Use `BlockDiff.wf_iff` to obtain the structural
premises and the three exact enumeration clauses. Reachable extraction, replay
history, `AccountWritesLookedUp` and F7 remain open.

### Account deployability handoff

Use `accountDeployable` for the R13 check on the transaction's current
defaulted account. The wrapper returns the state of the underlying read on
success and propagates its error. Concrete source comparison uses caller-supplied
F20 coherence. The private model proof inherits the successful current-account
read premises. [EthState §§3–7](modules/EthState.md#3-eels-source-map)

### Typed-trie storage, preparation and root premise (Q53)

[EthCommit §3/§7.0.3](modules/EthCommit.md#3-eels-source-map) supplies generic
arbitrary-default storage and separate `NoDefault`/`PrepareSafe` laws. Its
`TrieValue` class specifies total encoding with nonemptiness under validity;
the generic lawful injective byte-key contract and pure preparation are supplied in
EthCommit §3. Typed root composition and the conditional existing-Bytes key adapter
below are supplied;
concrete consumer encoding and Python key/equality/alias bridges remain unimplemented.
Empty construction supplies both predicates for any
default; an all-value setter preserves safety from a safe input exactly when it deletes
by equality with that default or inserts a valid value. Preparation/root require safety
and `secured = false`, but no `NoDefault`; valid stored defaults are encoded directly.
Implemented preparation is pure with zero queries; the supplied typed root
calls C8 directly on that pure map
with the caller's existing F20 empty root. Local composition/empty equations need only
`Monad`; equality to a separate preparation-bind reference needs `LawfulMonad`.

EthBlock §5 supplies the Q125 named transaction and receipt
dictionaries. The existing Q97 withdrawal dictionary covers already-RLP
bytes. Actual dense entries must be safe under their chosen interpretation.
The caller still supplies lawful ordinal byte keys and default `None`
semantics, and relates these arrays to the existing EthCommit root.
Use the final encoded value once in the dense array.
EthStateCommit supplies the total U256 encoder, all-value validity/nonempty laws and
wire injectivity (EthStateCommit §3), independently of supplied-default deletion.
Its exact integer equation and complete-wire source controls are owned there;
they do not supply a root or backend bridge.
It also supplies contextual Account encoding, unconditional nonempty and pair binding
under both complete assembled Q47 domains (EthStateCommit §3). That owner also
supplies the exact four-field equation and local original-source controls. The callback/root
integration remains open; no context-free Account instance follows from this class.
Source bridges additionally supply Python equality/dispatch agreement, valid
supported non-`None` values, complete schema/assembled-node `Encodable` (Q47), coherent
F20 constants and pinned host compatibility. Total invalid encodings imply no Python
success. Secure traversal, collisions, source history and generic coupling remain open;
approval alone supplies no concrete source bridge or consumer/root proof.

### Local account-leaf decoding seam

[EthStateCommit §3](modules/EthStateCommit.md#3-eels-source-map) supplies SC5
with caller-supplied F20 defaults: complete strict RLP, exact four-field shape,
then nonce → balance → root → code. The public contracts characterize all
accepted values and the sole coarse malformed-leaf rejection, raw empty input,
relevant-constants congruence and account SC10. The roundtrip takes **complete
assembled** `Rlp.Encodable`, exactly as account binding does under Q47; callers
must establish child and joined encoded-payload bounds. The shared conformance
`AccountDomain.empty_domain` helper discharges this premise for every supplied
emptyAccount and Hash32 root; the private `empty_account_roundtrip` client consumes it.
Explicit 32-byte hashes, including all-zero, are never replaced by defaults.
The private bounded balance fold equals its unsigned checked reference on every
finite input; nonce stays
unbounded. This local seam supplies no triggered backend lookup/root behavior,
secure traversal/callbacks, witness authentication, progress, collision/source-history,
generic coupling, global error adapter/O12, resources, C1–C4 or guest readiness.

### Local storage-leaf decoding seam

[EthStateCommit §3](modules/EthStateCommit.md#3-eels-source-map) supplies the pure
SC6 decoder and nonzero storage SC10 through public RLP/Base contracts.
Complete strict RLP parsing precedes integer interpretation. The shared typed
integer provider rejects lists, then leading-zero byte payloads, then payloads
longer than 32 bytes before constructing the complete unsigned word.
The nominal witness-error carrier is owned by
[EthState §3/§5](modules/EthState.md#3-eels-source-map).
Invalid RLP and integer shape, minimality or width failures map locally to
`.malformed .leaf`. The empty byte payload decodes as zero; a singleton zero-byte
payload is rejected.
This supplies no global O4 adapter, granularity refinement,
authentication, lookup/progress, secure root/callback, Q55 action or generic
oracle coupling; those remain their owners' obligations. Local Q47 encodability
for SC10 follows the public U256 width bound; no stored-zero policy follows.

### Conditional existing Bytes key provider (Q54)

When a concrete Q53 consumer chooses existing Base `Bytes`,
[EthCommit §3/§7.0.3](modules/EthCommit.md#pure-unsecured-typed-preparation-q53)
owns the adapter and named exact-export law, relying on EthBase's Q54 provider.
RLP ordinal bytes retain byte order (zero `[128]` follows one `[1]`); EthBlock retains
concrete encoder, source equality/schema, safety and coherent F20 empty-root premises.
Public-import preparation/root clients retain those premises; the sequential reference
additionally requires `LawfulMonad`. Concrete consumer costs, host compatibility,
secured policy and generic coupling remain open with their existing owners.

### SHA-256 digest premise

[EthHash §3](modules/EthHash.md#3-eels-source-map) supplies the pure total
`sha256 : ByteArray → Bytes32` API and its padding, byte-order, ordered chaining
and full-digest model laws. Standard-domain correspondence retains Q46's caller
hypothesis. EthCodec uses this digest for SSZ rooting, and EthStateless §§3
and 7 owns the private reached request-root computation. Record encoding and
composition premises, including collision assumptions, remain with their owners.

### RIPEMD-160 digest premise

[EthHash §3](modules/EthHash.md#3-eels-source-map) supplies the total pure
`ripemd160 : ByteArray → FixedBytes 20` provider and all-input MD4 padding,
little-endian word/byte and ascending chaining laws into an inductive digest
model. Base packed generation, byte-list observations and checked fixed-byte
construction, together with the accepted compression bridge, supply its premises.
The future precompile consumer still owns gas-before-computation, the twelve-byte
zero prefix and host capability/resource policy (DISC-005/O12). Finite actual
pinned precompile observations do not discharge those Lean composition obligations.

### BLAKE2F parameter premise

The standalone `blake2f` entry establishes `data.size = 213` before calling
`Blake2b.getParameters`. The parser preserves every round count and flag.
[EthHash §3](modules/EthHash.md#3-eels-source-map) owns its public byte and inverse
laws and the pure compression model over all UInt32 counts. EthPrecompiles
§§3–5 and §7 supply the local charge, flag and output order of R5. The runner
must consume the nominal halt and preserve the specified ordering in the
installed-table path.

### Keccak digest premise

The concrete fixed-rate Keccak provider supplies total byte-level model
correspondence and fixed widths ([EthHash §3](modules/EthHash.md#3-eels-source-map)).
Query dispatch, acquisition and oracle coupling have separate premises below.

The separate packed candidate supplies ordinary all-input equality with these
retained reference endpoints, including padding, block absorption and byte output
([EthHash §3](modules/EthHash.md#3-eels-source-map)); current defaults remain unchanged.
These laws do not supply the query instance, acquisition or oracle coupling, and
local native diagnostics do not supply target/resource composition.

### Pure trie path premise

[EthCommit §3/§7.0](modules/EthCommit.md#3-eels-source-map) supplies the bounded
`Nibbles` List abstraction, byte high/low split, canonical compact byte model,
lenient compact decoder and maximal common-prefix laws. The canonical encoder
inverse and injectivity bind path plus leaf flag. Accepted-wire reencoding is
normalization; unused high flags and even low padding need not survive.
The path type produces the digit-range premise. Raw empty compact input returns
`.malformed .compactEmpty` (Q48); the later empty decoded extension-path error
remains the node consumer's `.malformed .pathEmpty` obligation under existing O4.
Q49 supplies bounded packed generation, clipped prefix/suffix/window equations
and lawful lexicographic comparison with actual path equality, so ordered-map
insert/lookup/extensionality use public seams. Strict suffix decrease retains
`level < size` and positive advancement; equal bounded path prefixes follow
from maximal common-prefix laws. Q50 supplies the actual finite-map domain at zero, ending-key uniqueness and
representative-independent branch lookup, guarded child-domain preservation and
private strict sum descent for every numeric child (including empty children) and
positive shared extensions. Private longest shared-prefix selection supplies its
full-depth/shared-prefix premises, maximality, representative-independent length
and additional path, and strict sum descent for positive amounts (EthCommit §3). Full keys are retained; empty byte
values and prefix relationships remain allowed. Private bounded branch support
uses those partitions and ending lookup with supplied child construction followed
by C6 encoding in numeric order; its sequencing equations retain LawfulMonad
premises (EthCommit §3). It returns a branch without a parent query. Recursive C7 now consumes the supplied
child/domain witness and prefix domain/strict-descent laws, with public empty,
singleton, extension, ordered branch and optional-lookup extensionality equations.
Its private recursive selector equality permits different valid representatives at
every descendant; public clients use ordinary arbitrary-member equations without
a new selector API. C8 supplies the total local root wrapper and ordinary
reference/fused equality (§3). Canonicality and aggregate copy/comparison costs remain open.
Future node/trie consumers own those checks and witness/guest adapters. These
pure path/domain premises introduce no node/root or host-resource theorem; the local
decoder allocation exception is recorded in DEBT-COMPACT-DECODE.

### Decoder field diagnostic premise

[EthCommit §3/§7.0.4](modules/EthCommit.md#3-eels-source-map) supplies Q52's
nominal diagnostic declarations and public codec/compact seam clients. The complete
C14 decoder parses the whole RLP before shape dispatch, after any Q55 preparse
query, checks a two-item path field before
compact decoding, and checks a list-valued leaf value only after successful leaf
compact decoding. Extension path/child checks, original descendant-error
propagation and branch-list ending leniency are supplied in the complete dispatcher.
WitnessError/guest adapters remain unimplemented;
CONTRACT O4 owns the unchanged output projection.

### Nominal partial-node carrier support

[EthCommit §3](modules/EthCommit.md#3-eels-source-map) owns the nominal
Enc/Node/Ref and secured/root IncrementalMPT field contracts. Consumers preserve the
supplied flag and complete root. B3/NEW-COMMIT-1 requires the DISC-003 provenance
and failure/observation demonstration before semantic adoption; constructors and
structural clients do not establish it. Remaining admission, operation and cache
representation/refinement gates are owned by [EthCommit §10](modules/EthCommit.md#10-gaps).

### Pure completed-cache child-reference premise

[EthCommit §3/§7.0.7](modules/EthCommit.md#3-eels-source-map) owns the supplied pure
observer, five all-bare equations and private ordinary List/HP equality. Its conditional
source-value differential evidence requires the §3 cache/class/recursive assembly premises;
hashless-short reconstruction requires Enc.hash? = none. Inline output rebuilds current
fields, including canonical HP and the interpreted C16 ending, rather than original raw
provenance. Input Enc retains raw bytes; the stored-hash shortcut retains its supplied hash.
B3/DISC-003 adoption and dirty-cache/query/write/whole-operation obligations remain open.

### Supplied incremental-root premise

[EthCommit §3/§7.0.9](modules/EthCommit.md#3-eels-source-map) owns rootHash/mptRoot,
six plain-Monad equations, ordinary whole-action reference equality and conditional
source evidence. Consumers pass coherent F20 constants and preserve the relevant
accessed-cache/child embedding, complete assembly/class/Id/hash/finite-host premises.
Clean stored-hash roots bypass descendants; dirty caches and mutable source query
stages remain distinct. This supplies no whole root/map/action/adoption/readiness gate.

### Completed immediate-extension premise

[EthCommit §3/§7.0.8](modules/EthCommit.md#3-eels-source-map) owns the supplied
constructor, four plain-Monad cases, private reference equality and conditional
source-value domain. Consumers preserve one immediate splice and whole retained
children; final Encodable/cache/embedding/class/Id/hash/host premises remain explicit.
Source witness/child/own effects are distinct from Id node-image comparison; committed
recording-state/transformer controls supply separate generic-effect evidence. Whole
update/root scheduling, canonicality and guest/resource obligations remain open.

### Completed fresh-leaf premise

[EthCommit §3/§6/§7.0.6](modules/EthCommit.md#3-eels-source-map) owns the supplied
constructor, literal effects, private all-finite-input reference equality and successful
fresh-source domain. Consumers retain the complete assembled Encodable/class/Id/hash/host
premises; arbitrary caches and mutable failure states are outside that relation. Whole
update/root scheduling and its effect/lifetime/refinement obligations remain open under B15.

### Completed reached-branch premise (supplied local operation)

[EthCommit §3](modules/EthCommit.md#3-eels-source-map) supplies mkBranch on every
finite bare child array/value, with a private ordinary List/wire literal action
equality under plain Monad. Actual presence census and terminal dispatch precede
sole-survivor witnessing; stub/query failure precedes actual-index classification.
Fresh own completion is strict; supplied-hash and supplied-raw witness gates retain
their exact effects, and a queried cached-long hashless answer is not installed.
Short current reconstruction updates retained branch-survivor top Enc; immediate
leaf/ext splice discards only that top Enc. No public witness/cache helper or law
is added. Concrete source comparison uses the clean finite nonaliasing entry-image,
consulted source raw-presence/hash/current-field and child-embedding premises in §3;
retained terminal/multiple parent
completion additionally starts with raw = None/hash = None independently of dirty.
Immediate collapse and subsequent strict completion are separate comparison stages.
Mutable dirty/history/descendant observers and arbitrary generic source actions are
not simulated by the all-input nominal reference equality. Whole mutation and the
existing WF/map/root/witness/security/resource/readiness gates remain open.

### Bare mutation handoff (Q60; encoded setter supplied)

Q60 collapseIndex constructor/complete observer and strict reason 12 parser support
are supplied by EthCommit §3, together with local reached mkBranch emission.
Decoder and lookup never emit it. Update and exact update_branch_oob are supplied
by EthCommit §3/§7.0.10; delete and both approved root equations are also supplied there;
encoded mptSet and its emptyEncoding equation are supplied separately by EthCommit §3.
Normal/-O decoder, lookup, update, deletion and setter parser controls
preserve old tags/fields and full Nat identity.

[EthCommit C18/C19/C22–C25/C29/§7.0.10](modules/EthCommit.md#5-interface) owns
approved total update/delete/mptSet completion and the four local equation types.
The supplied direct update preserves matched/split extensions and actual branch
arity with private strict completions, original-child totality and full all-input
plain-Monad offset/List CPS equality. Its public root bounds law keeps the exact
index/arity and bare pure error. EthCommit §3 owns the complete controls, concrete
source stages/premises and remaining history obligations; no extra consumer helper
or public source/WF predicate is supplied.
The separate supplied deletion realization strictly completes every visited surviving
node, including no-op nodes, while retaining off-path caches. Its private source-control
classification propagates visited child completion through no-change parents and
merges one immediate leaf/ext before the dirty guard. Ordinary independent List-wire/
continuation/set and packed-offset CPS equality retains plain Monad; both public root
errors are bare pure. Concrete agreement retains clean same-origin returns only where
a reached parent actually inspects dirty, with separate consulted embedding, full
retained-cache, Encodable/class/host premises owned by EthCommit §3. It introduces no
public metadata or a broad WF/initial-clean requirement.

The encoded setter preserves provider-result bind/pure/Except.map syntax under
plain Monad. Private proofs give whole-action equality to a List reference for
arbitrary providers. [EthCommit §3](modules/EthCommit.md#3-eels-source-map) owns
the controls and the current source comparison's premises. Callers supply the
original key, the optional encoded value and the nominal secured/root carrier.
After secured key acquisition, an absent or empty encoding selects deletion.
Direct update accepts and inserts an empty value. The caller owns Account
encoding and storage-root acquisition. The source test records the default,
witness/cache fields and partial mutations alongside the nominal comparison.

C19/C24/C25 own the clean-entry private change/cache rule and exact reached-site
failures. Callers preserve actual positions and action order, including a sole stub
or underlying query failure before index classification. Bare diagnostics alone
supply no O4/O13 reachability or projection.

Source agreement needs compatible finite nonaliasing represented dirty/cache/current
fields, bounded paths, selected accesses and reached-collapse correspondence domains,
complete assembly Encodable, exact class/hash/Id and host premises. Canonical progress
additionally carries its real value/shape/availability premises. These are theorem
premises, not new runtime/public WF predicates. Consumers use public operation/model
laws; private worker/structural/reference proofs may change internally under B15/Q33.
An Id value equation does not license stateful/failing generic action reordering,
cache/witness/lifetime equivalence or arbitrary initially dirty source shape.
EthCommit §7.2 supplies private concrete `Id` lookup laws for a present-key
overwrite and for retention of a distinct present key of the same width across a
successful update or ordered fold. Complete frontend and map-level mutation laws
remain open, along with whole root/map/backend/security/witness, W1/S2/R2/O12,
resources, costs and guest readiness.

### Pure lookup premise (Q59; supplied local operation)

[EthCommit C20/§§5/7](modules/EthCommit.md#5-interface) owns the supplied total pure
lookup and seven constructor equations on finite bare Ref/Nibbles inputs, with all Enc
fields unconstrained. Only the reached nonterminal selected-slot bound is checked;
terminal value/absence precedes bounds. Lookup takes no Node.WF/cache/admission premise.
Source value/stub correspondence needs valid selected accesses, the actual
Hash32-to-64-nibble/source-class bridge and host premises. The bare bounds diagnostic
supplies no guest reachability/handler/output claim (CONTRACT O4/O13).
The diagnostic, operation, seven equations, private structural proper-child and
all-bare offset/reference proofs, public-only clients and complete-value/first-error
controls are supplied there. Q59 supplies no decoder/WF/cache/
mutation/root/security agreement, generic coupling/action-result lifetime, whole W1/S2,
C1–C4/O12 or guest readiness premise.

### Complete decoder action premise (Q55; supplied local operation, partial W1)

[EthCommit C13–C14/§5/§7.6](modules/EthCommit.md#5-interface) owns the two generic
complete decoder operations and query-before-whole-RLP acquisition on newly entered
eligible raw occurrences, with private actual-key cycle/remaining-key and parsed
inline-subterm totality support, three public plain-Monad equations, and complete
finite Id/state/failure/source conformance. Consumer/error/lifetime and whole W1
composition remain open. Pure lookup (supplied separately under Q59), childRef (supplied separately), raw cache shape, lenient
admission,
ordered diagnostics and current-path cycle behavior retain their contracts.
Concrete agreement premises are `Id.run (decodeRoot consts.emptyTrieRoot db r) =
.ok t`, using the actual Id interpretation and coherent supplied F20 constants.
Cache/reference equality requires authenticity and raw length ≥32; long inline
and arbitrary alias-keyed DB entries retain actual complete-preimage answers.
Consumers prove exact parsed inline subterm/reencoding provenance, without
normalizing accepted raw HP. No decoder locally acquires constants.

EthStateWitness W2/W10 owns the F6 read-memo handoff under stable concrete Id.
Use its read-acquisition invariant and keep the W6 replay acquisitions separate.
The historical Id thunk is a comparison baseline. A thunk of a generic action
does not cache its executed result. Generic successful-result ownership, lifetime
and first-failure refinement remain open under Q55.
Underlying monadic failure remains in its original channel; typed decoder errors
preserve earlier query effects and stop later traversal. The existing witness
error-adapter/CONTRACT projection is a separate implementation obligation.
Hash-relative security/value comparison requires a real interpretation bridge,
explicit relevant-query equations and lawful sequencing; stable Id values do not
prove arbitrary stateful/failing effects. Q55 supplies no whole W1/S2/R2 coupling
or production cost/resource gate, and selects no B15 completed-node memo.

### Internal-node encoding premise

[EthCommit §3/§7](modules/EthCommit.md#3-eels-source-map) supplies nonrecursive
complete assembly, all-input total RLP model equality and the exact inline/one
whole-query rule. Public laws retain arbitrary nested fields, sixteen ordered
children/value-last, all 32 answer bytes, original oracle failures and transformer
contexts. Standard/pinned correspondence requires `Encodable` of the complete
assembly, including HP width and joined payload; actual trie/schema callers own
that premise, Python Extended interpretation and host compatibility. Global oracle
coupling, cache/witness and whole-trie/resource gates remain open; the total local
C8 wrapper is supplied by the following seam.

### Mathematical-root domain and constants premise

`PatricializeDomain` is the public proof seam in EthCommit's `Root` owner;
its fields use actual `Nibbles.size`/`take` and finite-map membership. Recursive C7
constructs internal nodes on this domain; C8 supplies `mathRoot emptyRoot obj`. Q50's arbitrary-depth helper
requires the proof explicitly; no behavior outside that domain is selected.
Empty `mathRoot emptyRoot` locally returns `pure emptyRoot` without a new query
or local oracle failure. Caller-owned F20 acquisition must provide the coherent
constant. On nonempty maps the actual C7 action precedes exactly one final query
on the complete top assembly; descendants and their original errors remain ordered.
The private C6/root reference equals the fused action in every lawful oracle monad,
including all answer bytes and effects. This total local equality uses Q47, not
`Encodable` or collision assumptions; fixed32 answers have RLP width33.
Concrete Id/pinned-root correspondence needs compatible prepared-map/value
interpretation, constant coherence, complete assembled-node `Encodable` and
successful host behavior. Python empty root queries `80` once; local Q50 empty
execution queries zero times. These whole generic traces are not identified.
Q53 typed preparation/root composition is supplied above. Concrete root
consumers, whole-source refinement and D5 generic coupling remain open.

### RLP encoding premise

[EthCodec §3/§7](modules/EthCodec.md#3-eels-source-map) supplies total packed
encoding and its exact byte-list model, computed/output widths and ordered child
payload concatenation. Standard/pinned correspondence retains `Encodable` (Q47),
which characterizes every recursive child and encoded list payload length.
Consumers can compose empty/nested byte/list models without unfolding the temporary
writer cache. The raw wire-law domains are owned by EthCodec §7; schema
instances and guest outcomes remain their owners' open obligations.

The encoding-only typed handoff is supplied by
[EthCodec §3/§5/§7](modules/EthCodec.md#implemented-typed-rlp-encoding-foundation):
`RlpEncode` has exactly the `toRlp` field, `encodeOf` composes it with raw encoding,
and Nat's adapter is exactly `ofNat` on every natural. Private facade clients
compose complete byte/size laws and conditional raw-wire image, including a
bounded caller's public-law domain discharge and a nominal instance dispatch
control. Standard/source correspondence retains Q47's `Encodable` and actual
source-class/host premises. No generic inverse or class proof field follows;
the separate typed decoding foundation supplies `RlpDecode`, `decodeTo`, Nat
decoding and its conditional roundtrip. Other instances remain open in EthCodec
§10. Q68 owns the diagnostic equation and source/consumer observation.

The ByteArray pair is also supplied by [EthCodec §3/§7](modules/EthCodec.md#implemented-bytearray-rlp-instances):
`RlpEncode.toRlp` is exactly `.bytes`, `RlpDecode.ofRlp` is exactly `toBytes`,
and `decodeTo_encodeOf_byteArray` retains `Encodable (.bytes b)` (Q47).
Private facade clients recover the exact successful leaf/domain and reencode
the complete original wire; bounded callers discharge their own size premise.
All bytes, including leading zeros, remain data. Lists reject only after raw
success; every raw diagnostic and the complete typed result survive under Q68.
Source admission is original builtin Bytes, with source/runtime and first-consuming
handler premises retained. Other instances, schemas, host-depth, guest and cost
gates remain open; this supplied handoff changes no decision or readiness status.

### Raw SSZ model premise

[EthCodec §3/§5/§7](modules/EthCodec.md#3-eels-source-map) supplies the raw
`SszType`/`SszValue`/`SszError` constructors and ordinary inductive elimination.
Consumers can retain complete natural/boolean/byte payloads, ordered recursive
children and independent masks. Construction proves no source-class/schema
admission, well-formedness, typing, codec inverse, rootability, error-producer or
guest outcome property. The raw handoff adds no acceptance restriction or
authored constructor-law family; structural sizing is supplied separately below.

Separately, [EthCodec §3/§5/§7](modules/EthCodec.md#7-contract-and-laws) supplies
Q67's structural classifier and single ordinary equation on every raw descriptor.
Private public-equation clients compose optional field sums, derive mask/list
independence and inspect complete slot tables. Consumers inspect the complete
`Option Nat`, retain `some 0` separately from `none`, and establish local admission,
positive-divisor, serialization and root-domain premises independently. Conditional
static source interpretation supplies no executable/formal Python correspondence,
actual schema or compiled resource theorem; the residual domain questions remain
open in EthCodec §10.

Q74 additionally supplies the physical-capacity `Ssz.merkleize` helper and its
complete ordered padded-fold equation, owned by EthCodec §5/§7. Each caller
supplies the actual chunk-count bound at the selected rounded depth; a declared
byte/item bound needs a packing/child-root bridge. Physical helper support is
weaker than declared admission: 31 and 32 bytes both fit one chunk at declared 31,
while 33 bytes do not fit declared 32's one-chunk capacity. The helper retains
plain zero-padding ambiguity and supplies no count mix-in or binding theorem.
Q79 supplies the proof-bounded raw recursive root and its complete equation on
Q78’s supplied local Rootable domain. Actual successful decoder/adapter-to-support
proofs and typed root/schema refinement remain open. Structurally supported
execution-invalid requests must still root before inner validation. No schema
class field, accepted-domain, O2/O12/O13, resource, security or readiness change
follows.

Separately, Q70 supplies `SszType.WellFormed` and the sole ordinary public
`wellFormed_iff` constructor law, owned by EthCodec §5/§7. Consumers use that
nameless structural equation: recursive children remain obligations at limit 0,
ordinary fields are nonempty, and progressive masks use final activity, length
and population rather than an all-one assumption. Source names/reflection/class
construction, including `more` at capacity 256, are supplied locally; the predicate
alone proves none of them. Q71 supplies payload typing separately below; count/backing/offset/scope,
cache and codec/root domains remain separate. Q87 supplies the local count-recovery
premise used by both Q88 decoder laws. Some fixed-zero schemas are WF, so
division and count recovery must establish positivity locally. Q67 stays
total on every malformed schema; logical controls assert no executable source,
codec, root, guest, resource or cost agreement.

Separately, Q71 supplies payload-only `SszValue.WellTyped` and the single
ordinary complete `wellTyped_iff`, owned by EthCodec §5/§7. Consumers use actual
member recursion and exact equal-length/zip field alignment. Masks do not change
payload typing, and empty actual lists visit no child values. WT⇒WF is false;
consumers needing WF state it separately. Source classes/names/coercions,
recursive uint256 constructor/backing counts and mix-ins, and offsets/scope/cache
remain local premises. Q87 count recovery is a separate premise of the raw Q88
inverse. Bridges from the raw codec and root operations to actual schema instances
remain open.
Private public-law clients compose these independent judgments and give fixed-zero
count-size counterexamples without a codec claim. This Prop slice supplies no
source execution or guest/resource/security/cost/readiness result.

### Derived address premise

[EthCodec §3/§7](modules/EthCodec.md#3-eels-source-map) supplies the exact CREATE
RLP preimage and CREATE2 two-query order/dependence, concrete Id formulas and
final twenty-byte suffix laws. Every Keccak uses `KeccakQuery`, retaining arbitrary
answers and ordered effects; lawful ExceptT error contracts preserve original
failures. Base's `Address.toBytes_ofNat_toNat` proves suffix conversion, including
leading zeros and no-op source padding.
`encodable_computeContractAddress_preimage` supplies Q47's CREATE `Encodable`
premise for every sender and nonce below 2^256, including U64 protocol nonces.
The total Nat API has no input cap. VM creation/state/gas/collision behavior,
oracle coupling, security assumptions and guest/resource gates remain their owners' obligations.

### RLP header premise

[EthCodec §3/§7](modules/EthCodec.md#3-eels-source-map) supplies the packed
`decodeItemLength` helper's suffix/window model correspondence, ordered header
diagnostics and positive unbounded declared extent. It inspects at most eight
length digits and does not validate payload availability or canonical item forms.
Future full parsers must bound the extent inside the parent list window before
payload reads, recurse only within that extent and require full consumption.
The full decoder's laws are owned by EthCodec §7. Schemas, host-depth and guest
outcomes remain open.

### Raw RLP decoder premise

[EthCodec §3/§7](modules/EthCodec.md#3-eels-source-map) supplies total packed raw
decoding, exact storage/list-model and byte-window equations and named ordered
singleton/short-form failure cases. Private cursor windows are bounded before
child descent or leaf copies. Shared parser semantics are audited separately
against authenticated locked source. Consumers use the raw inverse, accepted-image
and binding contracts owned by [EthCodec §7](modules/EthCodec.md#7-contract-and-laws)
with their explicit domains; they retain Q47's total extension without
outside-domain inverse or pinned-host claims. Schemas, host-depth/resources,
security and guest outcomes remain open.

### Typed RLP model premise

[EthCodec §3/§7](modules/EthCodec.md#3-eels-source-map) supplies raw-model typed
leaf accept sets and byte/field order preservation. The integer premise includes
both minimality directions and complete bounded range; union success requires
exactly one successful alternative. Consumers compose the raw wire laws from
EthCodec §7 and must implement child schemas/instances wherever the pinned caller
uses `decode_to`. Q68's supplied wrapper preserves raw errors and the entire
typed result after raw success. Erasure means mathematical source/consumer
observation in existing `Except Unit`, mapping all diagnostic errors to one
rejection channel while preserving complete successes; it is not replacement of
wrapper diagnostics or a new exported projection API.

The class, wrapper, Nat decoder and conditional Nat theorem are supplied.
Private facade clients establish whole typed forwarding and raw-first failure,
a generic inverse only with its caller-owned adapter-inverse and Encodable
premises, bounded local Nat discharge, and successful Nat exact reencoding.
The168 complete controls preserve arbitrary diagnostics and custom successes. Source correspondence retains intended target
admission, successful reflection/class metadata, local callback refinement and
host premises; the source typed catch retains causes and supplies no Python
exception-object/message equality. Raw host exceptions bypass that catch. Header
fallback O3 and transaction O6 retain their distinct first consuming handlers;
using the wrapper alone proves no schema-depth or D2r agreement. These leaf laws
discharge none of the handler, guest outcome, host-depth or complete schema
premises (D14, Q20, O12).

The supplied generic List seam is owned by [EthCodec §5/§7](modules/EthCodec.md#7-contract-and-laws).
Consumers lift agreement for their actual list members through the public model
law, recursively reusing that same law for nested lists. This model lifting
requires no wire domain. The public wire law additionally requires Encodable of
the complete assembled model: every child and the joined encoded payload bound.
Per-child sizes do not establish that aggregate bound. Neither left inverse gives
generic successful-decoding-to-reencoding without separate element model-recovery
premises. Ordered child models, list-shape-before-child typing, empty success and
the first complete error remain visible under Q68. Schema ownership and local
source admission/reflection/callback, first-handler and host duties remain as
above; pure error equations supply no callback execution or cost trace.

EthBlock §3/§5/§7 supplies the direct forward Withdrawal instance and owns its
complete four-field public reference model. Private clients establish all-input
single-value Encodable and complete wire/size facts. This does not discharge an
arbitrary assembled outer-list/block domain or supply a typed Withdrawal decoder.
Q97 supplies the named dictionary for already-RLP withdrawal bytes. The future
Q53 consumer selects it explicitly or locally and retains ordinal keys, stored
value safety, F20 coherence and source/host premises.

### Hash32 table-support premise

[EthBase §3](modules/EthBase.md#3-eels-source-map) supplies Q51's total
nonprotocol Hashable Hash32, its all-input executable/reference equality and
existing actual equality's lawful hash classes. Complete numeric/byte observers
preserve support hashing; public Std insertion/overwrite/different-key lookup
laws hold without a distinct-hash premise. This supplies only the table prerequisite
for EthCommit's NodeDB. Its actual construction and authentication premise are
provided below; generic oracle coupling, eager decoding, root agreement and
resource gates remain with their existing owners. Support/bucket collisions affect costs, not key equality
or cryptographic authenticity; map expected costs retain ARCHITECTURE §5.0's
measurement/distribution premises.

### Raw node database premise

[EthCommit §3](modules/EthCommit.md#3-eels-source-map) supplies C12's actual
NodeDB/map, ordered monad-parametric construction, List reference/model equality
and full last-write lookup. `authentic_build_id` produces the separate concrete
`Authentic keccak256` premise required by future decoder/cache/agreement consumers
(EthCommit §7.4/§7.6, EthStateWitness and EthSecurity). Empty/raw malformed inputs
are uninterpreted; arbitrary oracle answers and errors forward in input order.
Transformer and failure equations require explicit LawfulMonad where stated.
Reconstructed keys and actual Std lookups use only public Base/map laws.
Generic concrete-authentication coupling remains D5/X7; no decoder, root,
witness agreement, host-resource or C1–C4/R4 completion follows from this slice.

### Raw code database premise

[EthStateWitness §§3–7](modules/EthStateWitness.md#3-eels-source-map) supplies the
W1 `CodeDB`, its separate authenticity predicate and ordered query builder.
The owner proves concrete Id authenticity and complete raw lookup privately.
Backend construction will need to establish that authenticity premise for its
stored code table. The supplied W5 read (`CodeDB.getCode`, Q133) takes the
caller's constants and that table. The actual provider must bind the read to
its stored values and lift the complete result without changing its channel.
This handoff does not establish availability or guest error classification.

### Hash constants and oracle premises

Constants acquisition and coherence follow F20 (EthStateless R5, EthBlock §2.7,
EthConformance R4); a `consts` parameter alone does not establish coherence, and
generic interpretation coupling remains open (D5, X7).
The query interface additionally supplies definitionally concrete Id dispatch,
forwarding ExceptT/StateT instances and ordered four-query `HashConsts.query`
acquisition, with public run equations and arbitrary-answer/error observations
(EthHash §3). Concrete equality with Base literals is evaluated through guards
and authenticated pinned globals, and no equality theorem is supplied. The
private R5 stage acquires one record before building either database and
retains it in the prepared witness. F20 threading through the concrete backend
and payload or block consumers, consumer coherence and generic oracle coupling
remain open.

### Checked error channels

`CheckedResult ε α := Except InternalError (Except ε α)` has exactly three interpretations:

- `.ok (.ok a)`: successful computation;
- `.ok (.error e)`: a validation/backend fault, projected according to its guest phase;
- `.error i`: spec-internal failure, retained by the checked guest.

Every hashing interface is parametric in `{m} [Monad m] [KeccakQuery m]`. Concrete reference execution specialises to `m := Id` (D5). The concrete witness runtime uses the internal F6 carrier with the same Keccak interpretation (EthStateless R5). The monadic form is `CheckedT ε m := ExceptT ε (ExceptT InternalError m)`, whose `.run.run` gives `m (CheckedResult ε α)`. The adapter `runVmChecked : VmM m (Except InternalError α) → VmWorld m → m (CheckedResult VmFault (α × VmWorld m))` converts without swapping meanings. EthVmRunner §3/§5/§7 supplies the class-free `RunM` alias, Monad-only `runVmChecked` and sole ordinary `runVmChecked_eq` law: one literal base bind followed by one pure, without a lawful-monad/hash/WF/coherence premise. Actual callers and wiring the local F11 producer into CALL and CREATE remain open. The following complete routing results describe Id; for arbitrary m use the literal public equation, retaining base effects and failures:

```text
action w = .error vf                    => .ok (.error vf)
action w = .ok (.error i, w')           => .error i
action w = .ok (.ok a, w')              => .ok (.ok (a, w'))
```

The supplied Block adapters follow the constructor routes in EthBlock §7. Their use in the block and guest callers remains open. The standalone transaction decoder returns the complete local error. The block/payload caller attaches the transaction index. On the guest path, the earlier payload guard rejects empty transactions as O6. The later `is_valid_versioned_hashes` check consumes other deterministic payload-transaction decode failures and also gives O6 (EthBlock R-TX-DEC). They stay live for a standalone `executeBlock`. On the block path, the indexed admission error adapter and separate checked chain-ID overflow follow EthBlock §2.12. EVM exceptional halt/revert are FrameError data inside a completed run; they use settlement, not these global-error adapters. An unchecked system call ignores a settled FrameError, not a provider fault or InternalError.

A reached Q121 fault follows the outer `VmM` route above. The generic
Block adapter retains its `authorizationInCreation` tag
(EthBlock §7). The actual decoded environment projection still needs
its caller proof.

Guest classification preserves the outer/inner Python handler boundary: decode/schema failure gives O1; root computation failure gives O2 (to be proved unreachable on decoded values: DECISIONS §3, O2); after a root exists, inner validation faults, including the enumerated O13 faults, produce `(root,false,chainId,0x1501)`. An InternalError remains checked; only the public total projection uses the documented sentinel fallback. Proving that fallback unreachable requires the fuel theorem **and** a proof that arbitrary accepted input constructs valid contexts. X1 still needs an exhaustive classification of the reachable exception sites before this projection is complete.

### Configuration and crypto adapters

Construct `vmConfig := {costs, stateCosts, limits}` once. FrameCtx and RunnerEnv receive that same config; child contexts inherit it. `BlockConfig.runnerEnv` derives it from `gas`, `stateGas` and `limits`, alongside `precompiles`. F8 separately forwards `cfg.system.systemAddress` into RunnerEnv; successful createEvm copies it into immutable FrameCtx, and CALL/CREATE child constructors inherit it. Standalone SELFDESTRUCT uses `ctx.systemAddress` and `world.tx.block.consts.transferTopic` (EthVmInstructions §7). The `processCall` producer must use the same fields. Intended Fork→Block→Runner assembly/source-refinement proves these equations and supplies the pinned address/topic; local helper, Step/Exec and independent gas/fuel laws acquire no global raw admission or address-literal premise. Whole-record/model equalities retain the field. EthFork §3 supplies the complete R-F2 `systemAddrs` data value with all twenty bytes per address and independent budgets. Raw FrameCtx/Evm data is supplied by EthVmCore §3 and the local pure helper by EthVmCore §3/§7; the CALL and CREATE constructors supply local F8 inheritance (EthVmInstructions §7). Runner transport and assembly, nested execution and `processCall` emission remain open. F20 acquisition and lifetime, log discard and settlement, generic D5 coupling, G2–G7, S2 and resource bounds stay separate. Each precompile closure captures its pricing from that config. At Id, the table's `meter_law` and Core's `satisfiesM_id_iff` (Q83) give the following for a successful `PrecompileResult.ok m' out` on every raw six-field meter:

```text
m'.gasLeft ≤ m.gasLeft
{m' with gasLeft := m.gasLeft} = m
```

For arbitrary `m`, Q83 is action factorization and requires an actual erasure witness. `Monad` alone supplies neither a successful-result observation nor a progress guarantee. Generic construction remains open. Map-shaped construction needs local map-pure and composition laws (`LawfulApplicative` suffices), and bind-pure/map agreement needs its own law. Q138 does not strengthen the public constructor premises. On raw success, `runPrecompile` installs `m'` directly with no second charge. The Q138 precompile adapter (EthVmRunner R-LOOP-3 and §7) supplies reconstruction for a selected enabled hit in `VmM`. On halt the local action settles gas and restores the supplied snapshot through `liftState`. Under `LawfulMonad`, including `Id`, the complete action erases to `runPrecompile` with the same lifted restore and world (EthVmRunner §7). The private message selection supplies local dispatch and the entry snapshot handoff (EthVmRunner §7). Composing it into `processCall`, the reached context handoff, integration into the checked runner's `RunM` route and the recursive F11 settlement and grant handoffs remain open. The table's address set equals its lookup domain and supplies transaction warm addresses. Amsterdam's depth remains 0 through 1024 inclusive. Making other limit fields configurable does not establish support for arbitrary depth policies.

secp256k1 recovery returns `Bytes64`, the unprefixed `x ‖ y` bytes. EthBlock reaches EthCurve through EthVmRunner (D26) and hashes the full key through `KeccakQuery` for sender recovery (EthBlock R-SENDER). Boolean parity recovery completeness is restricted to the documented `x=r<n` domain. `mapToCurveG1/G2` stop before cofactor clearing; EVM mapping wrappers clear exactly once. These are semantic adapters, not representational conveniences.

`AnyHeader` uses the existing ParentHeader sum. [REFERENCE-RECORDS](REFERENCE-RECORDS.md) fixes source field order, widths and inheritance for all wire/schema adapters. Dense transaction/receipt/withdrawal arrays in BlockOutput model index-keyed unsecured tries: root construction uses `rlp i` keys and the reference typed/legacy value encoding; receipt traversal for requests follows recorded receipt_keys, appended in transaction order, rather than sorting RLP keys (fork.py:1078; forks/amsterdam/requests.py:291).

The Field facade supplies the raw `QuadNonResidue` dictionary,
`Fp2` coefficients and the operations in EthField §§3–5 and 7.
A consumer of addition, subtraction, negation or conjugation supplies
the selected base operation for that call. Q126 multiplication uses
the local quadratic dictionary and the selected base addition
and multiplication. Its complete result is given by the EthField
equation. An actual curve
consumer still needs its provider model laws and the other
required extension operations.

### Natural-reference residue arithmetic premise

[EthField §3/§5/§7](modules/EthField.md#supplied-basic-natural-reference-arithmetic)
supplies canonical `PrimeFieldRef` construction and basic add/sub/neg/mul/isZero with
ordinary observer equations and four directly delegating operator instances. Generic
private facade clients compose those laws for range, both zero-recognition directions,
signed subtraction/negation and cancellation, for every p>1 and arbitrary unread
metadata. Consumers use observers and public laws. The eight exact natural moduli are
separately supplied by EthField §3, without instances, aliases, square-root metadata or
backend parameters. Composite residue arithmetic and literal modulus values supply no
field structure or primality fact. The separate natural-reference power leaf supplies
`pow`, `toNat_pow` and direct natural-exponent notation for all canonical bases and Nat
exponents, including composite/nonunit cases and zero-to-zero. Private facade clients
derive range, zero/one, square/product/exponent-add/iterated-power laws using public
observations alone, with arbitrary unread metadata. The positive-modulus private worker
chooses no public powMod-zero completion. The separate canonical-sign leaf supplies
sgn0/sgn0_eq; private facade clients derive true/false, zero/one, reducing-constructor
parity and metadata irrelevance through equal natural observations, for every p>1. The
separate checked-reference decoder supplies ByteArray `ofBytesBE?` and its complete
success iff via public Base byte/unbounded-natural providers. Private facade clients
derive none iff, original-value/range, empty/all-zero, leading-zero/positional equality
and Option-Nat metadata irrelevance. Generic decoding has no width cap. Actual source
correspondence requires typed 32-byte assertion-active KZG, or exactly 64-byte BLS
inputs; optimized KZG agrees only on admitted values. Consumer length checks, original
exceptions and outcome mapping remain separate. This reference premise supplies no Fp2,
sqrt or negation-sign law. Runtime Montgomery aliases/D6, sqrt/encoding,
executable/tower inverse, public powMod, concrete fields/towers/Mathlib bridges and
actual curve/precompile composition remain open; this reference seam supplies no
production performance or guest-readiness result.

The separate Q86 inverse leaf supplies the complete public finite signed
`EuclideanCoefficient` graph and canonical `Inv0Model`/`toNat_inv0_iff` contract. Every
existing p>1 element, including composite nonunits, has exactly one canonical result;
metadata is arbitrary and unread. Public-only clients derive range, zero, raw-input
reduction and metadata observer congruence. The product law alone takes local gcd-one;
concrete prime/nonzero-to-gcd bridges stay with future consumers. Replacements prove
output graph membership under canonical input observation, without unfolding the private
Euclidean worker. The separate reference-division leaf supplies div/toNat_div/direct Div
by composing multiplication with this inverse. Consumers use the complete observer and
inverse graph for every p>1 pair, including zero/nonunits and arbitrary unread metadata.
Zero and gcd-qualified self-division follow privately through public laws; no extra
caller premise or global cancellation law is introduced. No raw-Nat inverse, Inv
instance, field structure or actual curve/precompile composition is supplied.

The actual ExecutionPayload SSZ dictionary and exactly its three Q81 certificates
are supplied by [EthStateless §3/§5/§7](modules/EthStateless.md#3-eels-source-map).
It consumes the actual Block Withdrawal dictionary and certificates. Callers retain
the extra-data-valid forward premise and the single WT-and-success reverse premise.
Private complete clients/count recovery and 129 independent whole-wire controls are
owned by §4; operation support and source parser/backing/host domains stay separate.
The selected R2 decoder reads the nested payload and request. Its canonicality
proof uses their actual schema models (EthStateless §§3 and 7).
The private byte entry uses `decodeAdmittedInput` to classify O1 errors, root
the admitted request and reach R4/R5 witness preparation (EthStateless §§3 and 7).
Standalone decoder and raw-value R3 interfaces, O2 source-host correspondence,
payload validation, whole-guest output routing and resource, security and
readiness gates remain open.

EthVmInstructions §3/§4/§7 also supplies EXP and exactly six ordinary local
laws. The four complete Monad-only equations retain ordered partial failures,
actual pop/push witnesses and the complete supplied world under literal pure.
Actual-Id accounting binds the exponent to the actual stack model and charges
the independent raw base plus per-byte price times its rounded-up byte count;
strict progress requires only positivity of that complete charge. The 414
appended native/interpreted controls retain the old 843-case prefix; authenticated
normal/-O source comparisons append 265 raw-pair-10/50 calls to the old 699.
These local handler results leave whole source-world, trace/reachability,
runner integration and settlement, G2–G7, replacement, C1–C4, EEST/guest and readiness
gates open. EthVmInstructions owns the exact statements and bounded controls.

## 3. Inductive state invariant

Let `Reachable` mean a trace starting from valid block/transaction construction and using the specified admission, step, call, settlement, BAL and incorporation operations. This trace predicate must be defined; it is stronger than arbitrary calls to public raw helpers.

The induction invariant has the following parts:

1. Structural MathState/overlay invariants, including no orphan storage and the specified absent-account defaults.
2. Every changed account has been looked up in the immutable provider context before its first write. This populates the reference witness storage-root cache. At concrete Id/stable interpretation, the witness prototype repeats the same immutable lookup at root computation rather than storing call history; the reachable trace proves that extra lookup succeeds and agrees. For generic Q55 actions, value agreement alone does not prove equal query effects/first failure or result-cache lifetime. A raw setAccount/destroyAccount does not establish this fact.
3. TxRevertible contains writes, clears, transient values and write-order metadata; TxObs stays outside snapshots. Rollback selects the saved revertible roots and retains observations/created-account tracking and the authoritative ancestor cursor.
4. Account order, storage-address order and per-address slot order enumerate each current live write once. A clear resets the affected storage ordering, makes pending writes into reads, and hides lower overlays. Incorporation performs clears before ordered writes.
5. BAL updates observe the unmerged transaction and block views, then merge. First-index pre-values, nonce maximum and balance/code last-value behaviour follow the source builder.
6. Code hashes newly installed by callers authenticate their bytes. This is CodeChangesAuthentic, not a structural law of EthState, which cannot import hashing.

The induction begins with tracker construction over an arbitrary WF prestate σ₀, under
`ModelsLookups consts ps σ₀` at its fixed supplied record/provider (Q57) and the
required F20 context-coherence premises. Q58's structural implication is a separate
raw conditional theorem; it does not construct this reachable trace. Construction and
preservation of the complete reachable invariant remain obligations. Each future
operation's observer equation must preserve it; the caller establishes the operation's
preconditions. Snapshot/restore proves part 3 directly. Ordered fold induction proves
parts 1 and 4 at incorporation and diff extraction.
Parts 2 and 6 require proofs across Block, Instructions and Runner, rather than an assertion in
State alone. WriteOrder uses persistent position indexes so erase/reinsert and snapshots do not
rely on repeatedly filtering a list.

Witness updates must use the recorded order. EELS's branch collapse can need unavailable siblings, so exchanging delete and insert can exchange failure with success. Even a successful no-op delete can change an accepted noncanonical node's root. Canonical finite-map root laws therefore cannot be applied unconditionally to raw witnesses. The storage-root-only rewrite phase's set-order independence remains an explicit obligation.

## 4. Composing VM execution and termination

The supplied pure Log/LogRope handoff is owned by
[EthVmCore §3/§5/§7](modules/EthVmCore.md#3-eels-source-map): complete raw Log fields,
public rope constructors, two operations and six ordinary laws. Consumers use
`toList_append` for singleton emission and successful-child chronology; failed-child
selection retains the parent observation. Private public-only clients establish this
algebra, including inner success followed by outer discard and empty error-output
selection while stored logs remain unchanged. These are model statements, not a
settled-child or frame implementation. Actual gas/static/stack/HashConsts ordering,
settlement, state and top-level output/receipt integration remain caller obligations.
Raw shapes remain observable. EthVmCore §4 scopes the 102 native C3 measurements and
sharing/cleanup limits; no whole execution or resource gate follows.

The dependency order is Core → Instructions → Runner. Precompile implementations reach Runner through the table, and the runner alone executes children. For each opcode, the local proof must match the ordered Python guards, effects and failure priority.

The runner must retain or recover the reached CALL producer's requested-window
proof as in R-LOOP-2 (F10, EthVmRunner §2.6). Derive `hw` for the copied prefix
once the child output is known. Separately, the child theorem must supply
the result, resulting state and `ChildSettled` proof at the internal non-top
return (F11, EthVmRunner §7). Restore the reversible state on child frame
error before resuming. `FrameResult.toChildOutcome` uses the settlement
proof and retains the complete frame, output and error.

EthVmInstructions §7 gives local potential equations for both resume
operations and the conditional CREATE progress bound. Prove the separate
child-return Φ bound from actual child execution and settlement. Then
compose the local CALL and CREATE equations with the corresponding
handler charges and child grants (G2).

Define Exec from these same step/resume/settlement operations. Induction on checked execution proves soundness. Induction on a finite Exec derivation chooses sufficient fuel and proves completeness; the same derivation proves monotonicity for larger fuel **with semantic gas fixed**. Gas-dependent code makes a general gas-monotonicity claim false.

The local charge kernel is supplied under [EthVmCore §3/§7](modules/EthVmCore.md#3-eels-source-map).
Execution charging consumes its amount of Φ; state charging preserves Φ and cannot
increase execution gas. The ordinary positive-charge client uses an explicit `1 ≤ a`
premise. Zero charging is neutral. These all-raw-meter laws neither choose a schedule
nor establish any whole-iteration or child-return inequality. Commit and both rollback
boundaries additionally preserve Φ under the local proof domains owned by EthVmCore
§3/§7. Ordinary rollback returns only pending spill and retains committed spill; entry
rollback returns both pools. Public-law clients compose these with charging and derive
ordinary rollback idempotence without a global invariant. Refund credit and spill repayment
also preserve Φ through their seven all-raw-meter laws. Public-only clients retain B/q/C,
derive the min branches and repayment identity, and compose the actual charge/refund/repay
operations. Exact charge/refund inversion uses a local initial pending-spill-zero premise;
a concrete counterexample excludes unconditional inversion. Repayment exhausts at least
one pool universally, with no input proof or new failure. Local transfer laws additionally
account for saved value-first grants: withholding decreases Φ by the returned execution
grant and retains E/64; draining preserves Φ; restoring adds only the supplied execution
amount to Φ. Forfeit uses only pending spill zero and retains arbitrary committed spill.
Public clients derive complete saved-amount withhold/drain/restore inversion, idempotence
and zero identity. Actual rollback post laws supply the local forfeit premise, without
a full settlement proof. Signed refund addition independently preserves Φ and all five
Nat fields for arbitrary Int k. Public-law clients derive zero/composition/inverse and
exact ordinary rollback/reset order; resetting after addition discards q+k, while adding
after reset retains k. The scalar maximum laws admit every Nat and prove complementary
granted/retained shares. Neither helper proves caller refund sign, storage history or
message-call affordability/stipend facts. These facts establish no real CREATE round trip (collision
occurs before drain), stipend bound or continuing-iteration decrease. Caller premise reachability,
remaining meter operations, full L-SETTLE, the runner settlement producer proof
(F11) and frame/runner composition
remain obligations. The signed `txStateGasUsed` observer and its single ordinary equation
are additionally supplied under EthVmCore §3/§7. Callers establish only the local
baseline-to-grant proof; arbitrary other raw fields and negative usage remain admitted.
Private public-law clients derive E/q/baseline insensitivity, independent spill additions,
grant growth and reservoir decrease. No caller reachability or transaction-conservation
claim follows.

For computable sufficiency use Φ = gasLeft + stateGasSpilled + stateGasCommittedSpill. Local meter algebra establishes neutral redistribution and decreases for execution charges. Strengthen runner induction with child-final Φ ≤ child-entry Φ. The whole parent iteration, including forwarding, EIP-150, stipend, failed preflight, child settlement and returned gas, must decrease Φ whenever execution continues. Then entry Φ continuing iterations plus one terminal iteration suffice. B11 selects that `phiBudget` policy for configured Amsterdam. The production progress proof still needs the whole-round-trip inequality.

Structural totality separately uses remaining depth, helper stage and fuel. The checked result of every child/top-level call retains InternalError. At guest integration, G7 separately requires a proof that the checked guest returns `.ok out` for every input. Apply the fuel guarantees and context invariants alongside the caller handoffs to rule out internal errors. Host recursion depth, memory allocation and zkVM cycles require measurement of the compiled implementation; mathematical fuel sufficiency does not discharge those operational obligations.

## 5. Backend-parametric block simulation

`Models` relates successful answers and roots to σ and requires structural WF,
`CodeAuthentic` and `ModelsCode`. The supplied `ModelsCode` requires a
successful empty answer at the reserved hash (EthStateCommit §7.3).
An always-error provider satisfies the success-only `ModelsLookups` clauses.
The full side needs progress on the execution trace, including `CodeComplete`.
The witness side may fail on unavailable nodes or code.

Full Models retains the concrete Id record of EthStateCommit §5/§7.3 (Q57).
Both execution contexts must be coherent with that record before its lookup conjunct
can supply `ModelsLookups` at their BlockState.consts; factory parameters alone do
not establish this. The universal full-WF diff root clause and authentication/collision/
progress premises are unchanged; Q58's structural-only theorem cannot replace them.

Witness agreement also requires authenticated witness node/code databases, coherent oracle-derived constants and the specified decode thunk (EthStateWitness.WitnessBackend.WF). Guest construction must establish those premises.

For a **successful witness trace**, compare it with a progressive full provider representing σ. At each query, successful-answer agreement gives the same value, or the collision extractor reports unequal preimages with equal hash. Deterministic step/validation laws then choose the same branch and preserve the observation/state invariant. Induct through child frames, transaction settlement and block incorporation. The ordered final diff is the same; the backend root law gives the mathematical post-state root or a collision. This is directional simulation of successful witness execution, not equality of success/failure for any pair of Models providers.

The extractor must cover node encodings, address/slot preimages, dirty
updated paths and code preimages from both providers. Structural WF alone
does not authenticate σ.code. A state root binds the code hashes. Q100
fixes the order of the mathematical fold supplied by EthStateCommit §3.
The backend root agreement proof still needs the premises of
EthStateCommit §7.2. At a repeated digest path the final map can
discard the earlier leaf, so extraction
needs both preimages and their actual answers (EthStateCommit §7.2).

This simulation establishes the conditional block-level theorem once all induction cases are proved. It does not establish that every honest witness succeeds. Witness completeness requires a separate construction/availability theorem, including eager off-path decoding obligations.

## 6. Composing bytes, validation and commitments

Codec type induction plus per-record instance inverses turns accepted bytes into the same guest value as the reference. Rootability/offset domains must be shown for actual accepted inputs; do not add a new bound merely to make the proof work. Compute the request commitment before inner validation, as in Python. Header decoding and contiguity checks then construct the context. Payload guards, block admission and execution follow their ordered contracts. Section 5 supplies semantic agreement on successful execution, and the complete error projection supplies reference failure outputs.

Final encoding is fixed: 32-byte request root, boolean byte, eight-byte little-endian chain ID, two-byte little-endian schema ID, in that order (CONTRACT §3); the input prefix's schema ID is big-endian. The zero sentinel sets every field to zero. Case analysis over the phases proves the 43-byte output equation, conditional on domain/host agreement and the completed X1 classification.

Header-chain binding additionally needs an external accepted tip. Request binding uses the exact guest schema and a separate SHA-256 collision statement. Keccak trie/code/header binding must use one resolved oracle scope: arbitrary-oracle hashes cannot be combined silently with literal concrete empty roots/code hashes or concretely produced new code hashes. D5 resolves this: the constants are `HashConsts`, queried through the same oracle. The ROM experiment must count adversary, guest, full-state and extractor queries. The coupling of `Models` at generic `m` remains open (X7). F20 specifies the acquisition/threading design; production composition must still establish coherent constants across the witness, payload checks and block, including their availability before block-header validation.

## 7. Proof dependency diagram and discharge table

```mermaid
flowchart TD
  B[Base observer and checked arithmetic laws] --> C[Codec and concrete hash laws]
  B --> F[Field and curve bridges]
  F --> P[Pairing and precompile correspondence]
  B --> S[State lifetimes and reachable trace invariants]
  C --> T[Trie and state commitment agreement]
  S --> T
  S --> V[Core and opcode refinement]
  C --> V
  V --> R[Runner and four fuel guarantees]
  P --> R
  R --> E[Block trace simulation and error projection]
  T --> E
  E --> G[Guest phase and 43-byte output equation]
  C --> G
  G --> SEC[Conditional stateless to stateful security]
  A[External chain anchor and oracle assumptions] --> SEC
```

This is a proof dependency graph, not the core import graph; in particular State does not import commitments. All nodes are obligations until their module laws and arguments are discharged.

| Premise | Producer | Consumer | Current discharge |
|---|---|---|---|
| Integer/byte/model equations | Base | all layers | partial discharge: implemented primitive model laws in [EthBase §3](modules/EthBase.md#3-eels-source-map); remaining premises in EthBase §10 |
| Canonical codecs and actual schema domains | Codec + record owners | Guest, Commit, Block | partial: primitive typed-RLP round trips proved (EthCodec §3 and §7); actual SSZ input dictionaries and Q81 certificates supplied (EthStateless, EthBlock §3/§5/§7); the selected stateless input decoder and its private canonicality are supplied (EthStateless §§3 and 7); the raw Q88 decoder, exact success law and round trip are supplied (EthCodec §§3 and 7). Typed decoder transport, remaining schema instances and guest integration remain open. |
| Valid curve/pairing and exact adapters | Field/Curve/Pairing + bridges | Precompiles/Runner/Block | EthCurve §§3–5 and 7 supplies the raw coefficient and point carriers, the canonical infinity and affine embedding, raw negation, and the two exact projective predicate laws. EthCurve §7 supplies the Q122 raw doubling, Q123 raw addition and Q127 raw natural scalar multiplication, with their complete equations. Q124 supplies raw normalization and both complete laws. R6 supplies `Proj.inSubgroup`, which composes the raw scalar operation with the infinity test. EthCurve §§5–7 supplies the internal bounded MSM kernel that the standalone BLS12-381 MSM entries use. EthPrecompiles §7 records the proved agreement of the standalone G1 MSM endomorphism subgroup comparison with `Proj.inSubgroup`. EthCurveMathlib §§5 and 7 supply the generic point interpretation, negation, doubling, addition and natural scalar multiplication equations, and the R6 equivalence to annihilation by the multiplier. Concrete subgroup orders, remaining operation laws and concrete adapter proofs stay open. |
| Reachability, ordered diff and rollback | State + Block/Instructions/Runner | Witness/BAL/block simulation | API revised; caller induction open |
| Canonical vs accepted witness agreement | Commit/StateCommit/Witness | Security | counterexamples reproduced; extractors/commutation open |
| Whole-iteration progress and context WF | Core/Instructions/Runner/Fork | checked guest | B11 selects the configured Amsterdam budget; the production progress proof remains open ([REVIEW §7](REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) G2–G7) |
| Exact outcome projection | each semantic owner; Conformance coordinates X1 | Stateless | shared channels aligned; exhaustive site classification open |
| Backend progress/authenticity | Full + fixture/pre-state construction | block simulation | premises explicit; implementation/proof open |
| Anchors and oracle coupling | consumer + Security | security conclusion | external anchor specified; D5 coupling open |

An implementation is ready for a claimed end-to-end theorem only when every required premise has a producer and a discharged proof. Markdown argument sections and mechanical document checks are necessary scaffolding; they cannot guarantee the truth of an unproved premise.

### Local security RLP reference support

`ToVCVio` (security package only; owning [guidance](modules/ToVCVio.md) §§5/7) consumes existing core canonical RLP, exact hash-byte and `InternalNode` contracts. Its child threshold uses the complete encoded list; empty absence, inline lists and digest bytes remain distinct. Its explicit `QueryMorphism` preserves pure/bind and the chosen full query action for this kernel. The actual core adapter uses the installed `KeccakQuery` on both sides, recursive complete Encodable and list shape, and `LawfulMonad`; an unrelated callback additionally needs full action equality at that exact preimage. Equal digest values alone do not couple failure/state. Same-h raw-pair extraction performs no additional query and has conditional soundness, not whole-map binding. Executable certificate/derivation construction, actual reference/effect realization, whole-map binding, witness provenance, X7 generic provider/model coupling, an installed VCV-io QueryHom adapter and budgets remain open. No arbitrary direct-style transport follows from a generic capability type.

The same local guidance supplies a faithful nonrecursive Patricia shell, complete assembled/preimage injection and a separate finite resolved canonical shape. `LocallyAdmissible` reference widths/counts do not resolve hidden child kind. Safe pure prepared images have nonempty encoded values under the public lawful key/value/safety premises, without an unsecured premise; this gives no concrete encoder injectivity or frontend policy. Total C7 empty-terminal ambiguity is retained. Executable recursive derivation construction, correspondence with actual C7 and its effects, whole-map binding and witness agreement remain open. A later empty/nonempty collision extractor additionally needs actual empty-root coherence.

The local `PatriciaStructure` seam (ToVCVio §§5/7) supplies exact finite prefix removal, mutually structural resolved tree/optional-root lookup, packed join with ordinary List model equality, and one-step outer prefix compression. Lookup preservation is unconditional; shape preservation requires the actual `Canonical` predicate. Full byte observation follows the joined-prefix law. Empty core values, lenient witness behavior and witness data/default/acquisition effects remain under their existing owners. The local `PatriciaSupport` laws supply complete supported keys for actual canonical finite trees and two distinct complete keys for canonical branches, including repeated identical children and equal values. They retain child canonicality and terminal-inclusive occupancy and provide no runtime witness selector. The `PatriciaExtensionality` seam (ToVCVio §§5/7) supplies canonical resolved-tree observational extensionality: both actual canonicality premises and all-finite full optional values/bytes remain explicit. The local `PatriciaRealization` seam (ToVCVio §§5/7) supplies ordinary Prop existence of a canonical optional resolved root for every actual finite map satisfying `NonemptyValues`, including the empty map, with exact full optional bytes at every finite key. All construction support remains private. `canonicalRoot_of_map_unique` specializes observational extensionality to two canonical roots observing the same finite map. No runtime map canonicalizer, normalization, executable C7/C6 reference/effect realization, C8 hashing/source agreement or binding claim follows.

The local `PatriciaReference` seam (ToVCVio §§5/7) adds mutually structural Prop node/optional-child interpretation under one fixed deterministic hash proof model. Five constructors preserve complete paths/nonempty values, extension segments, terminal presence and every original numeric slot. Every present child carries the complete assembled `FitsRlp` certificate and uses the existing actual `asListNode`/`refWithHash`; the three conditional laws give reference admissibility, occupied=optional presence, and `Canonical` plus node derivation implies local shell admissibility. All count/vector adapters stay private. Top Fits remains separate from bare node derivation; the logical domain seam below characterizes inhabitation exactly; equal values/repeated children/zero digest answers are permitted. Actual C7 map/maximal-prefix/partition/value-encoding equality, per-child interleaving/action/failure correspondence, unconditional C8 top hashing, supplied empty-root coherence, witness provenance and X7/security/budgets/cost/readiness remain open.

The local `PatriciaRlpDomain` seam (ToVCVio §§5/7; Q56) supplies total
noncomputable logical payload/node/reference widths and noncircular complete C and
strict-descendant D. Three ordinary conditional width laws retain exact public
assembly/HP/threshold premises; three equivalences characterize D with bare Node,
C with Node plus whole Fits, and C with present Ref for every fixed pure h. Every
original numeric child occurrence, full value and terminal tag is preserved;
canonicality/injectivity are not added. Payload bounds do not impose a complete
encoded-width cap. This is logical support only: executable width extraction,
runtime witness construction and actual map/C7/C6/effect/C8/empty-root/F20/D5/
witness/security/budget/cost agreement remain separate.
