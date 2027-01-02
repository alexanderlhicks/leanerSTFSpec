# Spec architecture

*Status: current (v2.6, 2026-12-15). Decision statuses and question dispositions are owned by [DECISIONS](DECISIONS.md); the acceptance criteria are in [REVIEW §7](REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks). Project status is in the README.*

This document is the intended breakdown of the spec: the libraries, what each may depend on, the data structures each starts with, the *boundary* each must preserve when its implementation changes, and the properties to be proved. It follows [`CONTRIBUTING.md`](../../CONTRIBUTING.md): EEST zkevm conformance is mandatory and decisive, legibility is first-class, and performance comes from asymptotically good data structures. Everything here is a design contract, not a proved result; for example, the source-checked gas accounting in §5.5 is evidence for a proof obligation, not a termination theorem.

**Normative source.** The pin is `tests-zkevm@v21.0.6` @59c1473d ([`reference.toml`](../../reference.toml); DECISIONS P1), and the guest contract is [`STFSpec/informal/CONTRACT.md`](CONTRACT.md). The module list mirrors `src/ethereum/forks/amsterdam/` (about 17k lines of Python across 60 files), the shared `src/ethereum/{state,state_mpt,merkle_patricia_trie,exceptions}.py`, `crypto/` and `utils/`, and the pinned Python dependencies, whose behaviour is part of the semantics.

**Document ownership.** `reference.toml` owns source, fixture and toolchain pins; `CONTRACT.md` owns the guest contract and discrepancy policy; `scripts/boundaries.toml` owns the enforced import permissions (§3 must agree with it); this document owns the component contracts. [COMPOSITION](COMPOSITION.md) records the conditional end-to-end argument and the shared adapters that refine these contracts. Update the owning document and its consumers together when a contract changes.

Two distinctions matter throughout. Local gas accounting does not by itself give progress of a whole call; that is the fuel obligation G2 (§5.5). And `Models` states agreement of whatever a backend returns, not that the backend returns (backend progress, §5.3).

## 1. What the architecture must make easy

Formal specs accumulate coupling through *proofs*, not only through signatures. A caller that unfolds a container's internals is coupled to that representation even when the function's type is clean. So the architecture is judged by how well it contains change:

- **Behaviour-preserving changes** (representation, caching, algorithm, execution strategy) must stay local to one component. They are justified by re-establishing that component's contract, and callers' proof scripts should survive.
- **Semantic changes** (fork updates, corrections to accepted or rejected behaviour) must be concentrated in named places: parameters, the affected fork modules, and their proofs. They are made by explicitly changing the contract, the tests and the affected proofs.

**Acceptance tests for the architecture.** The architecture is frozen only after these four replacement exercises pass on an integration slice ([REVIEW §7](REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) "Replacement gates"):

1. **Replace the memory implementation** while preserving the proofs of the memory opcodes.
2. **Replace the witness-trie implementation** while preserving the proofs of the arithmetic and storage opcodes.
3. **Apply a representative gas-rule patch** such that the changes fall only in gas policy, the affected instruction semantics and their proofs.
4. **Change the stored representation of `U256`** (for example from `BitVec 256` to four `UInt64` limbs) while preserving the opcode proof scripts unchanged. A named API alone doesn't guarantee this: callers could still rely on `BitVec` instances or unfold arithmetic definitions. So `U256` is a `structure` from the start, never an `abbrev`, with *stable observers* (`toBitVec`, `toNat`) and representation-independent operation laws stated through them (§5.1). The exercise tests that promise.

---

## 2. Layering and the seams consumers need

```
L7  Guest               bytes → bytes (run_stateless_guest); header chain; witness decoding
L6  Fork composition    selects Amsterdam parameters, fork modules and the precompile table
L5  Block execution     execute_block, apply_body, process_transaction, BAL, receipts, requests, withdrawals
L4  Call execution      the recursive runner: message call / create, child resume, termination
L3  Opcode stepping     Evm frame, stack, memory, gas meter, one handler per opcode; precompiles alongside
L2  State semantics     accounts, PreState record + ModelsLookups, tx/block overlays, lifetimes, BlockDiff
    State backends      full-state backend · witness-state backend   (implement L2 using L1)
L1  Commitments         MPT (mathematical root, partial trie, incremental root), commitment codecs
L0  Base, codecs, crypto  primitive types; RLP/SSZ; keccak/SHA-256/RIPEMD-160/BLAKE2; fields, curves, pairings, KZG
```

**The seams consumers need.**
- **Guest:** `runStatelessGuest : ByteArray → ByteArray`, split into decode, verify and encode. This is evm-asm's `Faithful` shape and pancaketh's refinement target.
- **Block execution:** `executeBlock`, parametric in a `PreState` record. Two backends implement that record. This is EELS's own seam and evm-asm's `ExecutionSeam`.
- **Opcode step:** `step`, with one function per opcode, for dispatch-loop simulation proofs.

---

## 3. Libraries and allowed dependencies

All core libraries live in one Mathlib-free **core Lake package** (the repository root; module prefix `STFSpec.`, for example the library `EthVmCore` is rooted at `STFSpec.Vm.Core`) (`CONTRIBUTING.md` §4: the boundary is package-level). Import rules *inside* the package are not enforced by Lake, as verified by experiment. So they are checked in CI by `scripts/check_boundaries.py` against **`scripts/boundaries.toml`**, which is the machine-readable form of this table and the source of the README diagram.

| Library | Contents | May depend on | Must **not** depend on |
|---|---|---|---|
| `EthBase` | primitive types and conversions: `U256` API, `U64`, `Bytes`, `Address`, `Hash32`, `Bytes32`, big-endian conversions, key orderings, canonical nonprotocol table support for Hash32 (Q51) and Address/Bytes32 (Q84), the `Envelope` record (no fields yet, B6), and small policy-free records needed below both VM and block (`Authorization`, `StateGasPerByte`, the `HashConsts` record of keccak-derived constants) | Lean core | everything else. It contains **no fork policy**. |
| `EthHash` | keccak-f/keccak256, SHA-256, RIPEMD-160, BLAKE2 F; the `KeccakQuery` class, its `Id` instance and transformer lifts, and `HashConsts.query` (D5) | `EthBase` | — |
| `EthField` | prime fields and towers (carry-preserving Montgomery; source per D6) | `EthBase` | VM, state |
| `EthCurve` | curve groups, ECDSA recover/verify, MSM | `EthField` | VM, state |
| `EthPairing` | pairings, KZG (cryptography-specs as a reference only, D15/D26) | `EthCurve` | VM, state |
| `EthCodec` | RLP, SSZ, `hash_tree_root` | `EthHash` | state, VM |
| `EthState` | **semantic** state: `Account`, the `PreState m` record and its *lookup* contract (`ModelsLookups`), `MathState`, overlays (`TxState`/`BlockState`), lifetimes, `BlockDiff`, and the lookup, overlay and rollback laws | `EthBase` | **`EthCommit`, `EthCodec`**: no hashed nodes, RLP, dirty paths, witness decoding or roots |
| `EthCommit` | MPT **generic over encoded keys and values** (`ByteArray → ByteArray` maps): nibbles, hex-prefix, node types, the mathematical root, witness decoding, the partial trie, lookup/update/delete, incremental root | `EthCodec` | `EthState`, VM: it knows nothing about accounts |
| `EthStateCommit` | **integration:** account and storage leaf encodings, `mathStateRoot` (account trie of storage roots), and the binary full contract `Models ps σ := MathState.WF σ ∧ CodeAuthentic σ ∧ ModelsLookups constsId ps σ ∧ ModelsCode ps ∧ ModelsRoot ps σ`, where `constsId` names `Id.run (HashConsts.query (m := Id))` (Q57; EthStateCommit SC7/§7.3). `ModelsCode` checks successful code results against their concrete hash; `ModelsRoot` states `ps.stateRoot d = .ok r → r = Id.run (mathStateRoot (m := Id) constsId (σ.apply d))` for every well-formed diff | `EthState`, `EthCommit` | VM |
| `EthStateFull` | full-state backend: `PreState` from a mathematical state; `stateRoot` via `mathStateRoot` | `EthStateCommit` | VM |
| `EthStateWitness` | witness-state backend: node and code DBs, `PreState` over the partial trie | `EthStateCommit` | VM |
| `EthVmCore` | `Evm` frame, `Message`, environments; **Stack**, **Memory**, **GasMeter** and gas *policy* (the parameter record lives here); jumpdest analysis | `EthState` | `EthCommit`, backends |
| `EthVmInstructions` | one handler per opcode, producing a `StepResult` (successor frame, halt/revert/exceptional outcome, or a **child call/create request**) | `EthVmCore`, `EthHash`, `EthCodec` (CREATE addresses) | **`EthVmRunner`, `EthPrecompiles`**, crypto internals |
| `EthPrecompiles` | one module per precompile: input parsing, gas, output encoding over named crypto primitives | `EthVmCore`, `EthHash`, `EthPairing` | `EthVmInstructions`, `EthVmRunner` |
| `EthVmRunner` | the recursive executor: runs the frame loop, executes child requests, **named resume operations** on the parent, termination; parameterised by a precompile table; EIP-7702 authority recovery | `EthVmInstructions`, `EthCurve` (secp256k1 recovery, D26) | precompile *implementations* (it receives a table) |
| `EthBlock` | header, transaction and receipt types, validation, `processTransaction`, `applyBody`, `executeBlock`, BAL, bloom, requests, withdrawals | `EthVmRunner`, `EthCodec`, `EthCommit` (tx/receipt/withdrawal roots) | backends |
| `EthFork` | `Amsterdam` composition: parameter records, the fork modules whose behaviour changed, the precompile table, and the selection | `EthBlock`, `EthPrecompiles` | — |
| `EthStateless` | the `ExecutionWitness`/`StatelessInput` codecs, header-chain validation, `verifyStatelessNewPayload`, `runStatelessGuest` | `EthFork`, `EthStateWitness` | — |
| `EthConformance` | EEST runners, `core` `#guard` suites | `EthStateless`, `EthStateFull` | — |

**Outside the core package:**
- **`STFSpecMathlib/`**, the Mathlib bridge package: `EthFieldMathlib`, `EthCurveMathlib`, `EthPairingMathlib` and `EthPrecompilesMathlib`. The precompile proof target connects the curve model to executable wire laws without changing the core dependency direction.
- **`STFSpecSecurity/`**, the security package: `EthSecurity` (requires the core and the bridge package) and the separate `ToVCVio` local RLP and Patricia reference support library (existing core/standard dependencies; see its owning guidance). VCV-io may enter here only, subject to Q14/D26; it is not installed.

**Reduced dependency overview** (the README diagram is generated from `boundaries.toml`; edges implied by longer paths are omitted). The table above includes additional permitted imports, such as hashes used directly by instructions and precompiles:

```
EthStateless    → EthFork, EthStateWitness
EthFork         → EthBlock, EthPrecompiles
EthBlock        → EthVmRunner, EthCommit
EthVmRunner    → EthVmInstructions, EthCurve   (D26)
EthVmInstructions → EthVmCore, EthCodec
EthPrecompiles  → EthVmCore, EthPairing
EthPrecompiles  → EthHash
EthVmCore      → EthState
EthStateFull    → EthStateCommit
EthStateWitness → EthStateCommit
EthStateCommit  → EthState, EthCommit
EthState        → EthBase
EthCommit       → EthCodec → EthHash → EthBase
EthPairing      → EthCurve → EthField → EthBase
EthField        ⇢ CompPoly-derived Montgomery code, vendored or upstream (D6);  EthPairing/EthCurve ⇢ cryptography-specs as reference (D15)
EthSecurity     → EthStateless, EthStateFull, EthPairingMathlib (STFSpec/informal/contracts.toml), VCV-io, Mathlib
ToVCVio        → EthBase, EthCodec, EthCommit (STFSpec/informal/contracts.toml); no VCV-io import
Eth*Mathlib     → Eth*, Mathlib
```

**Why state semantics are split from the trie.** An SSTORE proof should talk about storage reads, writes, gas and rollback, never about hashed nodes, RLP, dirty paths or witness decoding. The ownership rule is:
- lookup, overlay and rollback laws live in `EthState`;
- a trie generic over bytes lives in `EthCommit`;
- everything that needs *both*, namely how accounts and storage are encoded as trie leaves, what the state root of a mathematical state is, and code-hash agreement, lives in the small `EthStateCommit` component.

No semantics are duplicated, and neither side imports the other. With `EthState` independent of `EthCommit`:
- the trie implementation can be replaced while VM and block proofs are preserved (replacement exercise 2);
- a future change of the protocol's commitment scheme has one bounded integration point, the backends.

**Why stepping is split from call execution.** `EthVmInstructions` describes CALL/CREATE as a *request*, without importing the recursive interpreter. Recursion and termination live only in `EthVmRunner`. So arithmetic, memory and storage proofs survive if the runner is replaced by an explicit continuation stack (D13). Likewise, opcode proofs don't depend on BLS pairing internals, because precompiles are reached only through the table the runner receives.

---

## 4. The component contract (template)

Every replaceable component publishes:

1. **Operations and observations**: the executable API.
2. **A model or representation relation**, where the representation is not itself the semantics (for example `PreState.Models`, and the partial trie's `represents` relation to a mathematical map).
3. **Well-formedness** and its preservation by every operation.
4. **Behavioural laws** that callers use (read-after-write, frame/disjointness, snapshot/revert, and so on).
5. **Stable equations** for its public execution functions: named `@[simp]`-free equation lemmas that callers rewrite with.

**Model-based specification (after Nipkow et al., *Functional Data Structures and Algorithms*, Ch. 6).** Items 2–4 take a specific form:
- Each component has a public **mathematical model** (for example a finite map, a byte sequence, or a list), an **abstraction** α from the representation to the model, and an **invariant**.
- Each operation `f` has exactly two obligations: it **preserves the invariant**, and it **commutes with the abstraction**: `α (f x) = f_model (α x)`, under the invariant.
- The behavioural laws callers use (read-after-write, clear suppression, snapshot/revert, sortedness of the BAL output) are **derived once on the model**, not re-proved per representation.
- **A replacement representation re-proves only the per-operation commuting equations and invariant preservation.** Every law stated on the model, and every caller proof using it, survives unchanged. Replacement exercises 1, 2 and 4 test exactly this.
- **Where the representation holds strictly less information than the model** (the partial trie, whose `hashed` stubs hide subtrees), α is replaced by an **abstraction relation** `represents t M`, which may relate one trie to many maps. The commuting obligation becomes a simulation: if `represents t M` and the operation succeeds on `t`, then `represents (f t) (f_model M)`. The book has no such case; it is our addition (§5.4).
- Lean's `Std` trees already follow this method: `toListModel` plays the role of the book's `inorder`, with `Ordered` as its invariant and `toListModel_insert` as a commuting equation (`Std/Data/DTreeMap/Internal/Def.lean:73`, `WF/Lemmas.lean:912`). So our wrappers inherit most per-operation equations from `Std`.

**Resource evidence accompanies the contract.** Each component's decision record states operation and size parameters, key/payload costs, retained-version and ownership assumptions, and whether bounds are worst-case, expected or amortised. Record allocation, peak live space and reclamation as well as operation counts. Distinguish Lean proofs from source checks, paper-derived bounds and measurements. Cost upper bounds are separate from semantic equations: a replacement may improve cost without preserving exact cost. This applies the modularity lesson of [Grodin, Li & Harper, POPL 2026](https://www.cs.cmu.edu/~runmingl/paper/afat.pdf) without adopting a new proof framework. Semantic gas and interpreter fuel do not by themselves bound host time, space or zkVM cycles.

**Proof-coupling rules.**
- Callers use only the public laws and equations. They never unfold container internals (`ByteArray.data`, array updates, buffer builders, map trees) or compiler-generated recursion equations.
- Intentionally public semantic model definitions may be unfolded. Concrete `U256` operation definitions remain behind the observer laws, even when their initial implementation uses BitVec.
- Simp sets are small and predictable, one per component, opt-in (`simp [Memory.laws]`). There is no global simp set that expands whole state structures.
- **Replacement procedure:** implement the new representation, establish its relation to the same contract, re-prove the component's public laws, then rebuild callers. Downstream files need rebuilding; their proof scripts should not need edits. The acceptance exercises in §1 test exactly this.

A *universal* interchangeable-container framework is explicitly **not** built. There are only small wrappers at the domain boundaries below.

Each implemented boundary also records its EELS function and full source commit, owning Lean module, public laws, and regression inputs. This source map belongs next to the component contract; moving an implementation preserves the map and stable law names. Declaration and import checks do not enforce proof independence or semantic adequacy: the replacement exercises and proofs do.

---

## 5. Components: initial representation, preserved boundary, proofs

Proof-obligation tags:
- **[T]** totality or termination.
- **[R]** needed by consumers' refinement proofs.
- **[C]** a component's own laws or correctness.
- **[F]** fast path ≡ reference (only if attached).
- **[S]** security (`EthSecurity`).

### 5.0 Persistence rule: what a snapshot may reach

Our state is used **persistently**: a call-frame snapshot keeps the old version, and revert returns to it (LIFO, nested up to depth 1024).

- **Ordinary ephemeral amortisation can fail under this pattern.** Okasaki's persistence counterexample (thesis §3.2, p. 19) repeats an expensive operation on a kept version. Nipkow et al. make the same point (p. 227). A bound proved for a single sequence of latest-version updates does not cover replay from retained parents. Memoised laziness can support persistent amortisation; Okasaki reports strict worst-case alternatives for his structures and overheads when lazy versions are used mostly single-threaded (p. 128). Lean's default evaluation is strict.
- **Linear-only structures lose in-place update when shared.** Lean's `Array`, `ByteArray` and `Std.HashMap` (array-backed, `DHashMap/RawDef.lean:54`) update in place only when unshared (Ullrich & de Moura, *Counting Immutable Beans*, IFL 2019). A snapshot shares them, and the next write copies the whole structure, so each write after a snapshot costs time linear in the structure's size.

**Rule.**
- Data **updated while an old version is retained** initially uses a **worst-case persistent structure**: balanced trees (`Std.TreeMap`/`ExtTreeMap`), lists, or ropes. Read-only payloads may be shared freely. Lean's trees use the Adams-style size variant with `delta = 3`, `ratio = 2`; balance preservation comes from Lean's own proofs. Hirai–Yamamoto's original-WBT theorem uses a different weight definition and cannot be transferred by matching constants alone.
- **Ephemeral or ordinarily amortised structures** (`Array`, `ByteArray`, `HashMap`) are updated only under linear ownership: memory, stack and observation sets threaded outside the snapshot. A DB built linearly and then frozen may be shared read-only.
- A HashMap with an undo journal (what geth, revm and evmone do) is a valid *later* representation for revertible state. Only the newest version and its ancestors are ever reused, which is exactly the *semi-persistent* setting of Conchon & Filliâtre (ESOP 2008). Adopting it would be a representation replacement proved against the same model-based contract (§4), with the semi-persistence discipline as an explicit obligation. It is a representation replacement under D25 (D22); `@[csimp]` is banned outright (D21).
- Selecting a saved root is O(1); reclaiming discarded branches and payloads can take time proportional to the released structure in Lean's reference-counting runtime. Benchmark complete frame lifetimes, including cleanup and retained space. A journal's resizing bound must also cover undo and capacity management; linear ownership alone does not prove that bound.
- `Std.HashMap` has expected fast operations under a suitable hash distribution, not a worst-case O(1) guarantee. Equality/hash laws establish functional correctness only. Keccak collision resistance does not prevent ordinary bucket collisions. Measure the eventual key instance and adversarial distributions, including DB construction; compare ordered trees or sorted read-only arrays where deterministic bounds matter.
  Hash32 table support (Q51) and canonical Address/Bytes32 observation-key support (Q84)
  are owned by EthBase (models/laws in EthBase §3). They supply functional compatibility
  with actual equality. Suitable distributions, actual NodeDB/observation-set construction,
  duplicate/resizing/allocation and adversarial-distribution costs remain unmeasured.
  Product support uses the existing component `mixHash` instance; it is no cryptographic
  domain separator. These models supply no authentication or security guarantee.

**Known `Std` costs** (verified in source, v4.34.0):
- `union` inserts the smaller map into the larger (`Operations.lean:555–560`), costing O(m log(n+m)) rather than the join-based O(m log(n/m+1)), with the second argument winning conflicts. `mergeWith` folds **the second map** using `alter`, regardless of relative size (`:939–945`); its cost also includes the supplied merge function.
- `ofList` is repeated insertion, O(n log n), and there is no linear-time build from sorted input.
- The checked tree modules contain no height or operation-cost theorem. O(log n) is an analytical expectation from their balance invariant; a formal bound must cover that actual invariant, key comparisons and runtime assumptions.

These matter for folding transactions into `BlockState` and for the BAL builder. If profiles show them, investigate join-based `union` built on `Std`'s existing `link`, contributed upstream. Set-union algorithms are only a starting point: preserve map conflict bias, tombstones and storage-clear chronology.

**Not used:**
- `Lean.PersistentHashMap`/`PersistentArray`: each is built on 17 `partial def`s, with 2 and 0 theorems respectively. Their opaque recursive bodies and missing functional laws are unsuitable for the core contract and audit.
- HAMT/CHAMP initially: total definitions, collision handling, laws and measured benefit would need to justify the additional maintenance. A proved final sort can supply sorted BAL output independently of container iteration order.
- Bespoke Patricia maps.

### 5.1 Base and codecs

| Component | Initial representation | Boundary to preserve | Proofs |
|---|---|---|---|
| EVM word `U256` | `structure U256` wrapping a `BitVec 256` field (D1(a) first). The field is internal by convention, and exercise 4 checks it: callers go through the observers. It is a `structure`, not an `abbrev`, so callers cannot silently use `BitVec` instances. It carries explicit EVM arithmetic (`evmDiv x 0 = 0`, `evmMod x 0 = 0`, signed ops, `addmod`/`mulmod`, `exp`, `signextend`, `byte`, shifts). | **stable observers** `toBitVec : U256 → BitVec 256` and `toNat`, which are injective with an extensionality lemma, plus **representation-independent operation laws** stated through them (for example `(a + b).toBitVec = a.toBitVec + b.toBitVec`, `(evmDiv a b).toNat = if b.toNat = 0 then 0 else a.toNat / b.toNat`). Callers use only these; the operation definitions are not unfolded downstream | [R] the operation laws. [F] if the representation changes (D1(b)), only this component's definitions and law proofs change. Replacement exercise 4 tests this |
| `Address`, `Hash32`, `Bytes32` | distinct fixed-width domain types (D2) | equality, a total order (a hand-written `compare` for map keys), byte conversions and exactly Q51/Q84 canonical nonprotocol table models; Bytes32 is FixedBytes 32 | [C] conversion bijections, lawful order and ordinary complete-digit executable/reference/hash equations |
| `Bytes` | `ByteArray` | the byte-sequence API with extract/append laws | [C] local library of laws |
| `Envelope` | record of implementation limits | explicit hypotheses in consumer theorems | these limits do not narrow the reference guest's accepted input domain. A bounded optimization must refine a total reference, or a deviation must follow the protocol discrepancy policy |
| RLP | `RlpItem` tree; builder encode; cursor decode | encode/decode and canonical-form rules | [T] decode is total on any bytes (recursion on remaining length); [C] round-trip; [C] **injectivity/prefix-freeness** (feeds [S]) |
| SSZ | structures plus codecs; `hash_tree_root` with a zero-hash cache | codec and `hash_tree_root` API | [T] offset decoding bounded by input length; [C] round-trip, padding/limit lemmas |
| Hashes | readable references; proved fast paths only later (D4) | `keccak256 : ByteArray → Hash32`, etc. | [C] size and KATs; [F] fast ≡ reference; [R] keccak-f ≡ the ZisK accelerator's `keccakF` (`ZiskAccel`, in a bridge module) |

### 5.2 Crypto (precompile mathematics)

These are as in v1.1, with the reference sources:
- **BLS12-381/KZG:** ethereum/cryptography-specs (D15).
- **Fast fields:** our own carry-preserving CIOS Montgomery backend, which needs only `p < R`: `Wide8` (8×32-bit limbs) for every pinned modulus below 2^256, and `W12` for BLS12-381 q. It is derived from CompPoly's zero-import `…Defs` (D6). Measured: the `Nat` reference is 3–6.5× slower than `Wide8` (several times, not orders of magnitude), and `Wide8` is 20–35× slower than native ecrecover. The remaining gap to native is curve-level (`EthCurve`: Shamir/Straus, wNAF, GLV).
- **Curves:** projective internally (D7).

Mathematical correctness and cryptographic security are separate deliverables (D12). **Isolation rule:** a change to pairing internals affects only `EthPairing`/`EthPrecompiles` and their proofs. No opcode proof depends on them.

### 5.3 `EthState`: state semantics

| Component | Initial representation | Boundary to preserve | Proofs |
|---|---|---|---|
| `Account` | `{nonce : Nat, balance : U256, codeHash : Hash32}` | — | — |
| `PreState` | an explicit **record of operations**, parametric in the hash monad (D5): `PreState m` with `getAccount? : Address → m (Except WitnessError (Option Account))`, `getStorage : Address → Bytes32 → m (Except WitnessError U256)`, `getCode : Hash32 → m (Except WitnessError ByteArray)` (B2), and `stateRoot : BlockDiff → m (Except WitnessError Hash32)`. The concrete reference and lookup/full models use `PreState Id`. The concrete witness runner uses the internal F6 carrier under the same Keccak interpretation. The provider appears visibly in execution and theorem statements. | the supplied record type and supplied **`ModelsLookups consts ps σ`** (EthState R8/§5; Q57): successful answers agree with mathematical observers, *including account absence*, and code uses `σ.code? consts h` at the supplied reserved hash. Tracker premises use `BlockState.consts`; no provider field or local acquisition is added. Full `Models` stays binary at the coherent concrete Id record (§3). Generic coupling remains D5/X7 | each backend proves full `Models` (§5.4) and the caller establishes context coherence |
| Revertible tx state | persistent `Std.ExtTreeMap` overlays. Storage is **nested by address** (`Address → Bytes32 → U256`), because clearing and committing storage are account-level operations. | `getStorage`, `getStorageOriginal`, `setStorage`, `clearStorage`, `getAccount`, `setAccount`, `getCode`, `setCode`, `snapshot`, `revert`, with laws | [C] read-after-write, read-through order. The **`clearStorage` law:** a clear suppresses lower overlays and the pre-state for slots not subsequently rewritten in that overlay. Later local writes remain visible. The clear converts pending writes to reads (`state_tracker.py:528–549`). [C] revert restores exactly the revertible component |
| Persistent observations | **kept outside the snapshotted component** and threaded linearly alongside it: `account_reads`, `storage_reads`, `code_reads` and `created_accounts`. They are never reverted within a transaction, so no snapshot needs to hold them, and they can be ephemeral sets (`Std.HashSet`, or `TreeSet` where sorted output is needed). Keeping them inside the snapshot would make every write copy them | add and observe, with monotonicity | [C] monotone across reverts; [C] the split is invisible to callers: reading through the combined state gives the EELS results |
| Frame accumulators | **warm access sets:** persistent trees, since a child extends the parent's set and a failed child's additions are discarded. **Logs:** a strict rope (`leaf · concat`) with O(1) append, so merging a child's logs into the parent never copies them once per call-depth level. Refund counter: a signed `Int` | as §6 | [C] merge-on-success/discard-on-failure laws on the model (a set or a list of logs) |
| `BlockDiff` | extensional maps plus the account, storage-address and slot first-write orders (B1); W6 step 3 has its own eligible address order (F7) | the ordered diff API consumed by the backends' `stateRoot` | [C] static `BlockDiff.WF` (Q105, EthState §7.4) and first-write history (B1) |

Extensional maps (`ExtTreeMap`) give `=`-reasoning. They do *not* by themselves make snapshots cheap or establish storage semantics. Snapshot cost comes from persistence, and correctness from the laws above; key ordering still matters for speed (D2).

Q58's supplied `BlockDiff.StructuralPremises` and ordinary laws
are owned by EthState §5/§7.4: deletion tombstones clear storage, and every raw
storage-change address has a present post-account, including empty patches and zero
writes. With initial MathState.WF this suffices for structural output WF on all finite
raw inputs, with arbitrary metadata/code/account fields. Q105 specifies the full
static predicate. Replay history, reachability, AccountWritesLookedUp, F7 and
root and availability premises remain separate obligations.

**Log traversal.** Flatten once at receipt construction using an explicit traversal stack and one linear output builder, preserving order and duplicate occurrences. The list-append equation is a model law, not an instruction to append recursively flattened lists. That implementation can be quadratic on skewed ropes. Rope height can grow with sibling calls beyond the call-depth limit; prove traversal totality and avoid dependence on host recursive stack depth. Include empty-child merges, skewed shapes and cleanup in the C3 measurements.

**Storage precedence** (`state_tracker.py:276–321`): transaction slot write → transaction clear → block slot write → block clear → pre-state. `getStorageOriginal` skips transaction writes and clears; it returns zero for an address in `created_accounts`, otherwise it reads block writes, block clears, then pre-state. These are separate public laws because SSTORE gas depends on both current and original values.

**Code-hash ownership.** EELS `set_code` computes keccak (`state_tracker.py:715–741`). To keep `EthState` independent of `EthHash`, the state operation accepts code bytes and an already computed hash; hash-aware callers compute the hash and establish agreement. `EthStateCommit` owns the agreement law, including empty-code handling. This rearranges ownership without changing the EELS order of state changes or observations.

**Backend progress is separate from agreement.** `Models` constrains successful responses; a provider returning only errors would satisfy those implications vacuously. The full backend must additionally prove successful lookup and root computation for every well-formed finite state/diff. The witness backend must prove success when the required authenticated data is available and valid, respecting eager decoding and its trigger points. Authenticated absence is a successful result, not missing witness data. Security soundness and execution completeness use these different obligations explicitly.

### 5.4 State backends and commitments

| Component | Initial representation | Boundary to preserve | Proofs |
|---|---|---|---|
| Witness/code DBs | read-only `Std.HashMap Hash32 ByteArray` after construction, built through the hash oracle | `lookup`, and the separate predicates `NodeDB.Authentic`/`CodeDB.Authentic` ("a stored value hashes to its key", F4) | [C] authenticated-content invariant |
| Witness decoding | **Eager** for reachable available preimages, with unavailable child references retained. F6 and EthStateWitness W2/W10 own the shared concrete read scope. W6 owns separate fresh changed-storage and account replay acquisitions. A path-only traversal would miss malformed available off-path nodes (O4). | `decodeRoot {m} [Monad m] [KeccakQuery m] (emptyRoot : Hash32) (db : NodeDB) (r : Hash32) : m (Except TrieError Ref)` (Q55 local decoder and laws in EthCommit §3, witness adapter separate). EELS `witness_state.py:83–127,151–178` and `incremental_mpt.py:885–907,1046–1065` at the pin. | [T] see “Termination of witness decoding” below. [C] Actual raw-preimage answer/cache provenance. Equality to a DB reference requires `Authentic keccak256` and raw length ≥32 at concrete Id. |
| Partial trie | explicit `Node.leaf/ext/branch/hashed` carriers and `Ref := Option Node` (EthCommit §3/§5): `none` is absence, and inline/cached references retain encoding context rather than separate Ref variants. B3 requires representation hiding and demonstrated DISC-003 provenance sufficiency before semantic adoption (EthCommit §10). Branch children are an `Array (Option Node)` with a separately stated size-16 invariant, because the kernel rejects `Vector` in this nested inductive (F5, [DECISIONS §3](DECISIONS.md)). Each resolved node carries completed immutable `Enc` fields; acquisition/cache interpretation and operational refinement are owned by EthCommit §5/§6/§7.6. geth, remerkleable and milhouse do the same, and snapshots never invalidate it. | `lookup`/`update`/`delete`/`root`, with **agreement with the mathematical root** | [T] bare lookup uses supplied proper-child descent (Q59); total bare mutations target private proper-child descent (Q60), with a separate canonical nonempty-path key measure; [C] **agreement theorem** (shape below); [S] ROM lift |

**MPT proof pattern.**
- **Canonical form, after Nipkow et al. Ch. 12 (Patricia tries).**
  - An invariant `Canonical` states the node-shape rules: no empty extension, a branch with at least 2 occupied entries, an extension child that is a branch, and a leaf with any remaining path.
  - The normalizing `nodeP` pattern is a conditional canonical proof route. Bare mutation workers
    retain C23 matched/split extension constructors and merge/collapse only at C24/C25 sites
    (Q60); a universal smart-constructor rule must not eagerly normalize those source cases.
    Canonical/cache preservation remains a separate proof with its actual premises.
  - "Canonical tries are equal iff they represent the same map" (book Exercise 12.1) gives order-independence of the mathematical root.
- **Abstraction relation, not a function** (§4): `represents t M`.
- **Theorem statement shape, after Kestrel's ACL2 `books/kestrel/ethereum/mmp-trees.lisp` (Coglio).**
  - The hash-preimage database is explicit.
  - Decoding means "some map encodes to this root".
  - Operations report a **`collision`** outcome instead of assuming collisions away. The file says so: "Since we cannot ignore the mathematical possibility of hash collisions, [these functions] all return an error flag that, when equal to `:collision`, indicates that a collision in the constructed database took place".
  - Our deterministic agreement theorem takes the same form: either the result agrees with every map the witness can represent, or a keccak collision is computable from the database and the queried preimages.
- **Incremental root:** Cassez (FM 2021) is the precedent for proving an incremental root equal to the from-scratch root.
- **The security framing** is Miller, Hicks, Katz & Shi (*Authenticated Data Structures, Generically*, POPL 2014): the guest is the verifier, the witness is the proof stream, and accepting a wrong state implies a collision.
- A PAM-style augmented map does *not* fit: the MPT root depends on trie shape, not only on key order.

**Termination of witness decoding and traversal.** Valid empty-path leaves must be accepted. Node decoding, reference resolution and key traversal are separate:

- **Decoded node shapes, following the reference's checks.**
  - A **leaf may have an empty remaining path.** This is valid, for example after a branch consumes the final differing nibble, and the reference accepts it.
  - An **extension must have a non-empty path**, and its child must be a branch or a hashed reference (asserted by the reference).
  - A **branch must have at least 2 occupied entries**, counting its value.
  - Any other list length is malformed.
- **Bare lookup traversal** (Q59) descends by proper-child Node size, independently
  of key consumption. A matched empty extension still moves to a proper child;
  branch terminal values precede bounds, and only an in-bounds selected child is
  traversed. EthCommit §7.0.5 owns the supplied equations.
- **Bare mutation traversal** (Q60) targets private proper-child Node descent and
  finite array/path loops, including matched empty extensions; these proofs remain
  future. The remaining-key measure is a separate canonical/source-shaped argument
  under the nonempty-extension invariant, not total bare-input termination.
- **Reference resolution** (hash → node through the DB, or an inline RLP list → node) doesn't consume nibbles, so it is bounded separately:
  - Inline references recurse on strictly smaller RLP subterms.
  - Hashed references recurse through the DB. Eager decoding is a depth-first traversal that tracks the hashes on the current path; meeting one again is `WitnessError.malformed`. The proposed measure is (number of DB entries not on the current path, size of the inline subterm), to be checked under [REVIEW §7](REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) W1.
  - This is total on *arbitrary* DBs **without** assuming collision resistance. At concrete Id, on a cycle the reference would recurse until `RecursionError`, which is caught and gives `False`; the mathematical cycle totalization gives that output deterministically, without claiming the finite host-limit query trace (`STFSpec/informal/CONTRACT.md` O12).
  - Diamond-shaped sharing, where the same hash is reached by two paths, is not a cycle. Memoizing **completed, validated** decodings may avoid repeated expansion; a global visited set must not mistake sharing for a cycle or skip a malformed descendant. Prove unchanged accept/reject behaviour, including off-path malformed nodes, plus Q55's cache/path/effect/first-error conditions before selecting sharing. Missing child preimages can remain unresolved hashed references until needed, as in the reference; a missing root being decoded fails immediately.

| Component | Initial representation | Boundary to preserve | Proofs |
|---|---|---|---|
| Mathematical root | `patricialize`-style definition over a finite map | proof-carrying reachable helper domain (Q50), all maps start at zero | [C] domain/strict descent and recursive C7 construction with every-node representative independence in EthCommit §3; C8 total local root/reference equality in EthCommit §3; canonicality and whole-source refinement open |
| Full-state backend | a mathematical state plus `mathStateRoot` | `PreState` + `Models`, plus progress | [C] agreement and successful operations on well-formed finite state/diffs |
| Witness-state backend | DBs plus partial trie | `PreState` + `Models`, plus data-availability conditions | [C] agreement for every σ consistent with the witness and rooted at `parent.state_root`, modulo collisions; success under the explicit availability conditions |

### 5.5 `EthVm`: opcode stepping, precompiles, call execution

| Component | Initial representation | Boundary to preserve | Proofs |
|---|---|---|---|
| Operand stack | `Array U256`, depth ≤ 1024 | `push`, `pop`, `peek`, `depth`, and **failure behaviour** (underflow/overflow as exceptional halts) | [C] stack laws; [R] used by per-opcode lemmas |
| Memory | `ByteArray` (D11); private aligned carrier (Q62) | Preserve the supplied public boundary owned by EthVmCore §5/§7; word operations and copying are clients of it | [C] public model/window laws; [R] memory-opcode proofs use these laws (exercise 1). EthVmCore §10 owns implementation/proof status |
| Gas meter | a dedicated `GasMeter` record (2-D: execution plus state gas with reservoir/spill), following `gas.py` names | **charge, reserve, return (child gas), and exceptional-halt behaviour** as named operations with laws; gas *policy* (costs) is a separate parameter record | [C] meter laws; [T] the measure (below); exercise 3 |
| Jumpdest analysis | a bitmap per code; optionally a cache keyed by code hash (§7) | `isValidJumpdest code pc` | [C] equals EELS `get_valid_jump_destinations` |
| Instructions | one handler per opcode → `StepResult = next frame · halt/revert/exceptional · childRequest` | the per-opcode semantics | [R] per-opcode lemmas stated with stack, memory, gas and state laws only |
| Precompiles | one module each; dispatch through a table of `PrecompileFn m := Bytes → GasMeter → m PrecompileResult` (monadic because ECRECOVER hashes through `KeccakQuery`, D5); the meter law uses Core action factorization (Q83); generic construction and consumer bridges remain open | EVM-level behaviour per EELS | conformance; D12 |
| Runner | recursive, EELS-shaped (D13): runs the frame loop, executes a `childRequest` and applies a **named resume operation** (`resumeAfterCall`, `resumeAfterCreate`) | `processMessageCall`/`processCreate` | [T] the termination design (below); resume laws |

**Termination design** (revised 2026-09-28 from prior art: EVMLean, powdr and EVMYulLean, cited below; still a hypothesis until the fuel-adequacy investigation ([REVIEW §7](REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) G2–G7) passes). It keeps three things separate: **semantic gas** (Ethereum's), **interpreter fuel** (a Lean artifact), and the **contracts** proofs use.

- **The v2 measure is wrong under Amsterdam gas** [verified at e1a316a0]. `gas_left` is *not* monotone within a frame. `credit_state_gas_refund` does `gas_left += min(amount, state_gas_spilled)` (`vm/gas.py:606–628`), and SSTORE calls it when a slot is set and then cleared (`vm/instructions/storage.py:151`); `repay_state_gas_spill` and `restore_state_gas*` also move gas between pools. So neither `gas_left` nor `gas_left + state_gas_left` strictly decreases.
- **Proof potential instead of `gas_left`:** `Φ = gas_left + state_gas_spilled + state_gas_committed_spill`. Every mutation of these fields in the pinned `vm/gas.py` was checked by reading (2026-09-28):

  | Operation (line) | Effect on Φ |
  |---|---|
  | `charge_gas` (`:393`) | decreases by the charge; strict only for a positive charge |
  | `charge_state_gas`: from the reservoir (`:429`) / spill path (`:433–434`) | unchanged / unchanged (moves `gas_left` into spill) |
  | `commit_state_gas` (`:488–490`) | unchanged (spill into committed) |
  | `restore_state_gas` (`:512–515`) | unchanged (spill back into `gas_left`) |
  | `restore_state_gas_to_entry` (`:547–553`) | unchanged (both spills back into `gas_left`) |
  | `credit_state_gas_refund` (`:613–615`) | unchanged (spill into `gas_left`; the rest goes to the reservoir, which is not in Φ) |
  | `repay_state_gas_spill` (`:641–643`) | unchanged |
  | `forfeit_remaining_gas` (`:663`) | non-increasing (`gas_left` := 0); strict when it was positive |
  | `drain_state_gas_reservoir` (`:705–707`) | unchanged (reservoir is outside Φ) |
  | CREATE grant (`:685`), CALL charge/grant, `restore_child_gas` (`:733`) and `incorporate_child` (`vm/__init__.py`) | withholding decreases the parent potential; returning child gas can increase it: a **cross-frame obligation**, not a local monotonicity law |

  Within a frame, excluding child returns, Φ never increases and positive execution charges strictly decrease it. `restore_child_gas` is used when a child is never entered and adds the supplied grant; for CALL that grant can include the stipend. It does not itself restore either spill field. **Still to prove:** progress across complete CALL/CREATE iterations, covering forwarding, the 63/64 rule, paid stipends, depth/balance failures, child returns (success, revert, exceptional halt) and `incorporate_child`. Every continuing Amsterdam opcode iteration must decrease Φ by at least 1; zero-cost terminal instructions need only the final fuel unit. The local charge-kernel laws are supplied in EthVmCore §§3/7; the whole-frame and CALL/CREATE progress claims remain unproved.
- **Shape, adopted from EVMLean (`step_semantics` @cdbd150).**
  - A lexicographic measure `(STACK_DEPTH_LIMIT − depth, stage rank, frame fuel)` via `termination_by` (EVMLean `Semantics.lean:228, 701, 795`).
  - Establish the depth bound and handle failed depth checks before recursive child descent. Saturating `Nat` subtraction would otherwise hide a failure of strict decrease at the limit. Preserve the reference's preflight/charging order while doing so.
  - **Fuel only in each frame loop,** seeded from that frame's entry potential. B11 specifies Φ + 1 for configured Amsterdam. The runner has no global fuel parameter; each child receives its own derived frame budget. One fuel unit accounts for a completed parent opcode iteration, including executing a child request and resuming the parent. Codecs, trie traversal and other helpers have separate termination measures.
  - Fuel sufficiency follows EVMLean's lemmas: `X_no_OufOfFuel_of_gas_lt_fuel` (`NoOutOfFuel.lean:318`), resting on "a continuing step decreases gas" and "a child returns no more gas than it received" (`Theta_gas_le`, `GasLemmas.lean:1327`). Together that is about 2,150 lines for 1-D gas, so budget for more with 2-D gas.
  - The 1-D theorem is a proof pattern, not a theorem about Amsterdam. Bound returned child **potential**, rather than only `gas_left`, and include stipend accounting in the parent's whole-iteration progress law.
  - **Improvement over EVMLean:** pass depth in a context argument which `step` cannot return or mutate; only the runner constructs a child's context. This avoids EVMLean's depth reset after each step ("ugly", `Semantics.lean:774`).
- **Four guarantees the fuel-adequacy investigation (REVIEW §7 G2–G7) must establish** (the pattern of powdr `yul-semantics` `Adequacy.lean`, where `EVM.run_adequacy` was checked: its axioms are `propext` and `Quot.sound`):
  1. **Soundness:** a completed checked execution corresponds to the semantic execution relation.
  2. **Completeness:** every semantic execution is reproduced at *all sufficiently large fuel* (`∃ N, ∀ n ≥ N`).
  3. **Fuel monotonicity at fixed semantic gas:** increasing *fuel* preserves the result.
  4. **Fuel sufficiency:** a computable frame-budget policy rules out internal fuel exhaustion (O11), including for executions ending in revert or EVM out-of-gas.

  Define the fuel-indexed family as a frame loop with explicit test fuel and
  derived child budgets, or as an equivalent policy assigning budgets to all
  frames. Guarantees 2–3 quantify over that fuel or policy at fixed input and
  semantic gas. The guest has no global fuel argument. Guarantee 4 is REVIEW G6.
  At guest integration, REVIEW G7 separately requires
  `∀ input, ∃ out, runStatelessGuestChecked input = .ok out` to rule out every
  internal-error fallback, including any future `InternalError` constructor.
- **Fuel is not gas.** Increasing *gas* can change the output: the GAS opcode, gas-dependent control flow, and the gas forwarded to calls all see it. So statements of the form "enough gas preserves behaviour" (for example eip8200's `∀ g ≥ g₀, …`) hold only for restricted computations, or under an explicit hypothesis. They are never a general property of the spec.
- **Avoid:**
  - `partial` runners with heuristic fuel (powdr `evm-semantics` `Tx.lean:239`, fuel `2·gasLimit + 100000`, no theorem);
  - `OutOfFuel` inside the EVM exception type (EVMYulLean), which O11 forbids;
  - a continuation-stack runner, unless we budget for a measure over the whole stack (D13).
- **Gas representation:** execution/state gas amounts, reservoirs and spills use `Nat` with checked charging, never a wrapping `UInt256` as in EVMYulLean. The **refund counter is `Int`**, matching EELS `GasMeter.refund_counter` (`gas.py:295`) and SSTORE's subtraction (`storage.py:134`); do not silently saturate a negative per-frame refund. Conversion/capping at transaction settlement has its own preconditions and laws.
- **Where it lives:** only in `EthVmRunner`. Generic proofs state the conditions they need of the gas parameters, and the Amsterdam instantiation discharges them (§8).

**Patterns for consumers' refinement proofs (evm-asm, pancaketh)**, from powdr:
- `yul-compiler`'s forward simulation with existential gas (`∃ b, ∀ s0, b ≤ gas → ∃ s', Steps …`), with additive gas for straight-line code and `GasTx` for calls;
- `eip8200-challenges`' `∃ g₀, ∀ g ≥ g₀, Eval … (.returned (spec cd))` with `GasSteps`/`execN` symbolic stepping.

Both are stated over a `Step` relation. Our `step` function should therefore come with a derived relation connected in both directions, plus determinism lemmas including exception precedence (powdr `evm-semantics` `StepDeterminism.lean`: `step_iff_stepF`, `step_deterministic`). Two further patterns:
- `yul-compiler`'s **`GasTx`** gas transformers compose remaining-gas bounds, covering ordinary subtraction and EIP-150's proportional loss when a child consumes its allowance.
- eip8200's **`GasSteps`** makes functional execution proofs carry their gas cost, so a concrete resource schedule reuses the same trace.

Neither uses `native_decide` or `bv_decide` in the inspected proof paths. Our declaration check judges the resulting axiom footprint, not tactic names alone; any future tactic used for arithmetic must produce a proof accepted by the declaration check.

**Execution contracts over selected observations** (powdr `evm-semantics` `EVM/Contract.lean`). Proofs about a code fragment state what it does to memory windows, storage slots, return data and gas, with **frame conditions** for semantic observations it leaves unchanged. This keeps unrelated representations out of caller proofs. Exact equality remains appropriate for a component's snapshot/rollback laws. Gas, warm sets, persistent access records and logical memory size remain semantic even when a particular functional theorem projects them away. There is still **one authoritative implementation** per opcode, and the child-request/runner split is kept.

### 5.6 Block, fork, guest, security

| Component | Initial representation | Boundary to preserve | Proofs |
|---|---|---|---|
| Transactions, headers, receipts, withdrawals, requests | structures plus codecs | codecs, validation predicates | [C] codec round-trips |
| Validation errors | explicit `BlockError`/`TxError` inductives: one constructor per distinct reference behaviour, classified by the first consuming handler (D14), including the enumerated O13 faults | — | fidelity via conformance |
| `processTransaction`, `applyBody`, `executeBlock` | EELS order | `executeBlock : … → PreState m → … → m (CheckedResult BlockError BlockDiff)`. The concrete reference uses `Id` and the witness runtime uses F6. | [R] the seam |
| BAL builder | `ExtTreeMap` builder; sorted output | builder API | [C] sorted and deduplicated: `Std`'s `ordered_keys_toList` (`TreeMap/Lemmas.lean:961`) plus uniqueness of sorting (Nipkow et al. Thm 2.9) pin down the output independently of the builder. Cost caveat: `ofList`/`union` (§5.0) |
| Guest | EELS control flow; outcome mapping O1–O13 (`STFSpec/informal/CONTRACT.md` §4) | `runStatelessGuest` | [R] top-level refinement target |
| Security | VCV-io bridge; scoped relative to the authenticated context (`STFSpec/informal/CONTRACT.md` §7) | — | [S] deterministic trie agreement, block-level agreement and the Keccak ROM bound (D5); separate SSZ/SHA-256 request-binding theorem; external anchors and precompile security assumptions stated explicitly |

---

## 6. State lifetimes (structural, per component)

A call snapshot captures **exactly** the revertible transaction component. Every other component has an explicit rule for each lifecycle event. The table follows EELS at e1a316a0: `state_tracker.py` (`copy_tx_state` :763–796, `destroy_storage` :547–568, `get_storage` :295–314), `vm/__init__.py` (`incorporate_child` :194–234) and `vm/instructions/system.py`. Each cell is to be re-confirmed line by line when the module is written.

| Component | Child returns successfully | Child reverts | Child halts exceptionally | Transaction completes | Block completes |
|---|---|---|---|---|---|
| **Revertible tx writes**: account, storage and code writes, storage clears, transient storage | kept (the child mutated the shared tx state) | restored to the call snapshot | restored to the call snapshot | account, storage and code writes and clears fold into `BlockState`; **transient storage is discarded** (a fresh `TransactionState` per tx) | `BlockState` → `BlockDiff` → `stateRoot` |
| **Persistent observations**: account, storage and code reads | kept | **kept** (shared by the snapshot) | **kept** | fold into the block's reads | account/storage reads feed BAL; code reads record code accesses for witness construction |
| `created_accounts` | kept | **kept** (shared) | **kept** | discarded (fresh per tx) | — |
| **Frame accumulators**: logs, `accounts_to_delete`, refund counter, warm access sets | merged into the parent (`incorporate_child`) | discarded | discarded | logs → receipt; deletions applied; refunds settled; warm sets discarded | logs → bloom/receipts root |
| **Gas meter** | remaining gas returns to the parent | remaining gas returns; state gas rolled back to the baseline, spill refilled, refunds discarded | child's remaining execution gas **forfeited**; state gas settled as for a revert | `settle_transaction_gas` | block gas checks |
| Return data | CALL-family: child output; CREATE-family: **empty**, with child output installed as code instead | child output (revert data) | empty | — | — |
| BAL builder | — | — | — | `update_builder_from_tx` | build, hash, validate |

Preflight failures and CREATE collisions do not spawn a child; their nonce, gas, access and return-data effects belong to the instruction's preflight/resume contract, not a generic child-rollback rule (`system.py` `generic_create` and `generic_call`). In particular, successful creation leaves parent return data empty (`:184`); it does not expose deployed code as CALL return data.

---

## 7. Caches and diagnostics are not semantic state

- **Caches** (jumpdest bitmaps keyed by code hash, decoded-node caches, zero-hash tables) live outside semantic state. Each has an invariant that its answers equal those computed from the underlying data, in the form of Nipkow et al. Ch. 18's memoisation-consistency invariant. Removing or replacing a cache requires an observer/refinement proof. For Q55 decoder actions, stable interpreted value equality alone does not prove unchanged generic query effects or first failures; a thunk of an action does not cache its executed result. In particular, the reference address-to-storage-root cache affects arbitrary helper calls: the pure replacement is justified only on reachable read-before-write traces (COMPOSITION §3). Raw node encodings must also be preserved. (A hash cached *inside* an immutable trie node, §5.4, is part of that node, not a separate cache.)
- **Witness memo lifetime (F6).** The concrete witness runner evaluates one
  outer pure `StateM` action with a fresh memo for the reached execution.
  Its returned cache stays outside the guest result, revertible transaction
  state, observations and warmth. EthStateWitness W10 and §7 own the scope
  and comparison invariant. EthStateWitness runs the callback through
  `withWitness` and discards the reached memo. EthStateless R5 calls
  `withWitness` and projects the result.
- **Diagnostics** (tracing, EIP-3155-style step traces) go through an **event interface**: the runner emits events, and a consumer folds them. Diagnostics must never retain whole previous frames, since that would break the linear use of the memory buffer and silently make memory writes quadratic. The event type carries copies of small values only. A linearity check, to be added with the runner, must run with tracing both on and off and **on a compiled `lake build` executable**: `#eval` in the interpreter shows far more sharing, so linearity observed there is not representative.

---

## 8. Fork parameters versus fork behaviour

- **Parameter records** hold constants: the gas cost schedule (including every precompile pricing table), limits, blob schedule and system addresses. The record *types* live next to their semantics (gas records in `EthVmCore`, blob parameters near block validation), **not** in `EthBase`; the Amsterdam *values* live in `EthFork` (B8). Only `STACK_DEPTH_LIMIT` is a literal in `EthVmCore`, because the depth proofs need a kernel-reducible bound (F8).
- F8's system address is supplied as data: `BlockConfig.system.systemAddress → RunnerEnv.systemAddress → FrameCtx.systemAddress`; child contexts inherit it and the pure transfer-log helper takes it explicitly. Neither the three-field `VmConfig` nor mutable state/header records gain this field. Construction/source-refinement laws establish the intended projections; local helper and independent gas laws admit arbitrary supplied addresses.
- F8 keeps deposit-event selection and execution request identifiers in immutable
  Block configuration. EthBlock owns the raw carriers and the append sequence.
  EthFork provides Amsterdam's topic and tag record, which EthStateless also
  reads for its group encoder. The actual Amsterdam construction supplies the
  source values. The R-RQ action admits arbitrary raw tags in semantic group
  order, and EthConformance owns host-side decoding.
- Memory pricing's explicit policy threading is owned by Q63 and EthVmCore §5/§7. The uniform VmConfig argument retains B8's record grouping; its two local arithmetic contracts depend only on their stated price projections. Whole frame/runner/fork coherence remains a composition obligation, separate from local relevant-price congruence.
- **Named fork modules** hold behaviour that changed: instruction semantics, transaction rules, block processing, codecs. Unchanged code is shared, and names and source mappings to EELS are preserved.
- **An explicit composition module** (`EthFork.Amsterdam`) selects the parameters, the fork modules and the precompile table.
- **Conditions for generic proofs** are stated explicitly (for example gas monotonicity for termination, and accounting conservation). Arbitrary configurations need not satisfy them; the supported instantiation discharges them.
- Only Amsterdam is instantiated (D3).

---

## 9. Change management and technical debt

**Implementation policy (D18, accepted 2026-09-28; see `CONTRIBUTING.md` §4).** Implementations are final with respect to all required properties, and data structures are performance-appropriate. A justified exception (legibility, or drastic proof-friendliness) is recorded in [`STFSpec/informal/DEBT.md`](DEBT.md), with:
- the affected component and the contract it preserves;
- the current limitation and a regression example (a benchmark or input);
- the evidence needed to replace it.

Compatibility shims are temporary and carry a removal milestone. Missing semantics, unproved fuel sufficiency and unauthorized protocol deviations cannot be reclassified as performance debt.

**Two kinds of patch.**
- **Behaviour-preserving:** representation, caching, algorithm, execution strategy. It must establish equivalence or refinement against the unchanged contract.
- **Semantic:** fork updates, or corrections to accepted/rejected behaviour. It needs explicit changes to the contract, the tests (fixtures and `core` checks) and the affected proofs, plus a `reference.toml` update if the pin moves.

Consumers (evm-asm, pancaketh) stay pinned to released commits while semantic changes are reviewed. No permanent competing copies of the spec are kept.

---

## 10. Summary: what needs proofs

| Item | Proof | Kind |
|---|---|---|
| Std containers | reuse Std implementation lemmas; prove domain adapters, ordering and any missing public laws | [C] at the owning boundary |
| `U256` API spec lemmas | yes | [R] |
| Stack, memory, gas-meter laws | yes: the public contracts | [C], used by [R] |
| Overlay laws, including `clearStorage` suppression, snapshot/revert, persistence of observations | yes | [C] |
| `PreState.Models` and backend progress/data availability | yes, separately | [C] |
| Partial trie agreement with the mathematical root | yes: central | [C], feeds [S] |
| Totality of codecs and trie traversal on malformed input | yes | [T] |
| Runner termination, fuel sufficiency and adequacy | yes | [T] |
| RLP injectivity, SSZ and RLP round-trips | yes | [C], feeds [S] |
| Cache invariants | yes (small) | [C] |
| Fast paths ≡ references; ≡ ZisK accelerator definitions | when attached | [F], [R] |
| Field/curve/pairing mathematics; cryptographic security | per D12 | Mathlib partners, [S] |

---

## 11. Decision points

The options considered for each decision, and what evidence settles or revisits it. **The chosen option and the status are recorded only in [`STFSpec/informal/DECISIONS.md`](DECISIONS.md).**

**Stack exchange completion (Q82).** The disposition is owned by DECISIONS Q82;
EthVmCore §5/§7 owns the operation and exact two-law seam. The alternatives are:

| Option | Invalid inputs | Equal valid inputs | Source-domain tradeoff |
|---|---|---|---|
| A: bounds first | none if either index is invalid, including equal invalid | some actual original Stack | Uniform bounds law; agrees also with direct `swap_n(0)` on empty input |
| B: equality first | equal invalid returns some original; other invalid returns none | some actual original Stack | Actual SWAP1–16, SWAPN and EXCHANGE indices are distinct, so none still detects their underflow using the alias/decoder inequality premise; generic equal-invalid/direct empty `swap_n(0)` differ |
| C: identity on invalid | some original for every invalid input | some actual original Stack | Actual opcode underflow needs separate source bounds validation or equivalent evidence |

The successful equation retains both original cell values and identifies the actual
returned Stack. Private clients derive availability, size/all-cell effects, equal-valid
identity, commutation and involution without another public model equality seam.
The primitive does not implement gas, immediate decoding, errors or PC advancement;
source handler ordering and actual frame ownership/allocation remain consumer work.

| # | Decision | Options | Settled or revisited by |
|---|---|---|---|
| D1 | U256 stored representation | (a) a `structure` wrapping `BitVec 256` *(initial)* · (b) a limb `structure` whose operations are limb implementations, proved to satisfy the same observer laws (a representation replacement under D25; `@[csimp]` is banned by D21) | benchmark through the proof interface in an opcode loop, **and replacement exercise 4**. Callers see only observers and laws, so moving from (a) to (b) is a behaviour-preserving patch |
| D2 | Address/hash representation and key ordering | `BitVec n` · `Vector UInt8 n` · `ByteArray` + size proof | map-key `compare` cost |
| D3 | Forks | Amsterdam only, with parameter records, fork modules and a composition module (§8) | — |
| D4 | Hash implementations | reference · reference + proved fast | measurement; keccak dominates witness cost |
| D5 | Keccak abstraction scope | `KeccakQuery` on trie/witness/code/header kernels only · **every keccak, with monad-parametric interfaces including precompiles**. Constants acquisition (F20): inside the block kernel · **once by the caller at the guest, standalone and engine-driver boundaries** | the agreement prototype and the security theorem's scope establish whether a narrower oracle scope is sufficient; production evidence that F20 cannot preserve reference failure order or coherent oracle interpretation (DECISIONS §6) |
| F21 | Full-state code installation with concrete `CodeAuthentic` | A concrete Id entry point · a generic certified action proving concrete digest equality for every answer · the same generic action with a certificate only for nonreserved insertion · a carrier authenticated relative to a supplied hash model | The local proof domain depends on whether the returned digest causes a raw write. Revisit for a consumer needing a different carrier authentication model or a reusable certificate adapter. |
| D6 | Field arithmetic source | vendor the carry-preserving variant of CompPoly's `…Defs` · upstream the fix to CompPoly | width settled by measurement (carry-preserving CIOS, `p < R`: `Wide8`/`W12`); remaining: source, `sub`/`neg` and `W12` laws, observers, inversion |
| D7 | Curve coordinates | affine · projective internally | pairing/MSM measurement |
| D8 | Missing witness data | `Except WitnessError (Option α)` | — |
| D9 | `PreState` | record of operations + `Models` predicate | proof ergonomics in use |
| D10 | Full-state backend | include | — |
| D11 | Memory representation | `ByteArray` · zero-extending buffer | exercise 1 plus measurement |
| D12 | Precompile deliverables | (i) executable · (ii) mathematical correctness · (iii) cryptographic security | — (tracked and scheduled separately) |
| D13 | Call execution | recursive runner (EELS-shaped) · explicit continuation stack | the fuel-adequacy investigation (REVIEW §7 G2–G7). Because of the stepping/runner split, either choice keeps the opcode proofs |
| Q102 | SSTORE raw access price | A: add the configured ZERO initializer to the selected warm or cold price · B: use the selected price directly | Both agree when the initializer is zero. A repriced source run can distinguish the sentry and the later payment. Both keep the separate initial state amount at literal zero. DECISIONS Q102 owns the disposition. |
| D14 | Failure semantics | the O1–O13 mapping, clarified as (O3: empty header list; O4: eager witness decoding; O11: checked runner versus public function; O12: reconciled with the discrepancy policy) | O12's resolution (DISC-001) |
| D15 | BLS12-381/KZG reference | ethereum/cryptography-specs · own | packaging and toolchain |
| Q40 | Pairing results visible to consumers | A: Boolean checks with mathematical model laws · B: Boolean checks plus exact reference values · C: Boolean checks plus executable field values | A requires a proof from the internal computation to the model predicate. B adds a public reference convention. C requires value equality when replacing the executable. EthPairing §5 owns the signatures and §6–§7 own the replacement obligations. |
| Q42 | Materialization of the pinned KZG setup point | A: decode the fixed bytes with a closed success proof · B: store the exact decoded coordinates with a private fixed-point certificate | Both preserve the exact bytes and complete raw coordinates in EthPairing R7. Compare runtime acquisition in the composed executable. Whether to require a ceremony transcript check remains a separate provenance question. |
| D16 | State/commitment separation | `EthState` independent of `EthCommit`; two backends | replacement exercise R2 |
| D17 | Stepping/runner separation | `StepResult` with child requests; the runner alone recursive; enforced imports | replacement exercise R1 and the fuel-adequacy investigation |
| D18 | Implementation policy | final with respect to all required properties, with performance-appropriate data structures; justified exceptions recorded in the debt register; semantic incompleteness is never debt | per debt entry |
| D19 | Witness decoding strategy | **eager, as the reference does** (accepted as the semantics) · lazy (rejected: it would accept witnesses the reference rejects) | a caching layer may make it lazy *internally* only if it provably yields the same accept/reject result |
| D20 | State/commitment integration | `EthStateCommit` owns encodings, `mathStateRoot`, `ModelsRoot` and `ModelsCode`; the trie is generic over bytes | replacement exercise R2 |
| D21 | Additional trust assumptions; executable correspondence | banned: `native_decide`, `bv_decide`, `decide +native` (they add axioms); and, as design rules, `@[csimp]`, `implemented_by`, `extern`, `unsafe`, `partial`, `opaque` | enforced by `check-decls` (no exemption mechanism) |
| D22 | Revertible-state representation | persistent worst-case trees (`Std.TreeMap`) · HashMap + undo journal (semi-persistent) | a journal is only a later, measured representation replacement proved against the same contract with the semi-persistence discipline, never a `@[csimp]` |
| D23 | Observation sets and `created_accounts` | inside the snapshot · threaded linearly outside it | — (never reverted within a transaction) |
| D24 | Logs | array/list append · strict rope | cost check C3 |
| D25 | Contract style | laws listed per component · model-based (invariant + commuting equations; laws derived on the model; an abstraction relation for partial structures) | replacement exercises R1, R2, R4 |
| D26 | secp256k1 recovery for senders and EIP-7702 authorities | `RunnerEnv` parameter · direct `EthCurve` dependency of `EthVmRunner` | — (pure-Lean dependencies only) |
| D27 | `Log`/`BlockOutput` placement | `Log` in `EthVmCore`, `BlockOutput` in `EthBlock` | — (one owner per public type, `STFSpec/informal/contracts.toml`) |
| D28 | Lean module system | stay classic · blanket `@[expose] public section` (ArkLib, most CompPoly files) · unexposed by default with selective `@[expose]` (VCV-io) · split by role (reference exposed; carriers and fast implementations unexposed behind D25 laws). evm-asm divides its module files about evenly between `@[expose] public section` and plain `public section` | the module-client library that the migration adds; consumer imports |

**Generic precompile meter predicate options (Q83).** A parameterizes the table and
its carriers by a successful-result observation; B factors an action through
proof-carrying results; C parameterizes them by a specification judgment. DECISIONS
Q83 owns the bounded selection. Core §5/§7 supplies B and its exact Id law,
preserving the four-field Monad-only table shape (now supplied as a Core carrier) and
existing routing. B alone supplies no arbitrary-monad result interpretation or table
construction. A map-shaped adapter needs actual map-on-pure/composition equations;
local `LawfulApplicative` suffices, while Monad alone does not, and bind-pure/map
agreement needs its own law. Generic constructor choices and nominal-halt
equivalence remain separate. Q138 addresses the checked runner consumer,
not construction or installation of the table.

**Checked runner adapter options (Q138).** DECISIONS Q138 owns the selection.
EthVmRunner R-LOOP-3 owns the adapter contract. All options keep the supplied
Q83 predicate and table and the raw `runPrecompile`.

| Option | How the checked runner gets a certified result | Tradeoff |
|---|---|---|
| A. Proof-producing provider factories | Build entries with executable proof-carrying results. Erase them to the existing table and retain a matching private lookup for the runner. | No meter reconstruction. Requires matching factory and erasure evidence for each provider. A supplied raw table does not supply that factory. |
| B. Reconstruct from the certified table | Use the selected table action once, retain its bytes or halt and reconstruct the successful meter (EthVmRunner R-LOOP-3). | No extra table field or runtime class. Complete erasure uses `LawfulMonad`. |
| C. Prove the reached result at a supported base | Attach evidence to the exact raw result using a concrete observation law for that base. | No reconstruction or factory. Each supported base needs a separate bridge. Q83 alone supplies no generic observation. |

The local adapter proof is separate from table construction, actual
dispatch and caller proofs, F11, D5 coupling, fuel and resource obligations.

**System-address transport options (F8).** A1 carries Fork's `SystemAddrs.systemAddress` through new `RunnerEnv` and immutable `FrameCtx` fields, with the explicit helper argument after Frame. It keeps fork policy separate from mutable state and header data while preserving the implemented three-field `VmConfig`. A2 would add one `VmWorld` field, requiring preservation by the specified VM transitions; arbitrary `StateT` actions cannot promise that preservation. A3 would add one immutable `BlockEnvironment` field, mixing fork policy with the header/chain abstraction and changing every environment constructor. B would retain a closed Core constant and broaden F8's literal exception, tying future address changes to Core. A `VmConfig` field would migrate its already implemented constructor/laws and Amsterdam values. A1 accepts two record-construction updates for immutable policy and modular fork changes; DECISIONS F8 owns the selection and authorization. Construction, child inheritance and both producer source refinements remain implementation obligations. The four-hash F20 record, request/handler/runner parameter lists and failure/effect order are unchanged. Revisit for changed source or consumer/context requirements.

**Deposit-event topic transport options (F8).** A adds one topic field to
BlockConfig. B puts the topic in SystemAddrs and groups it with the address
and call budget values. C threads the topic through whole-block calls.
A puts the topic at its local request consumer and preserves the existing
entry signatures. DECISIONS F8 owns the selection. EthBlock §§2.10 and 5
give the filter and field, and EthFork §§3 and 7 give the selected value
and construction obligation.

**Execution request identifier transport options (F8).** A appends a record
of five named octets to BlockConfig. B adds a nominal request kind and
passes a function from that kind to an octet. C threads the record through
the body calls. A matches the fixed group sequence and gives the Block and
Stateless producers the same selected value with their current signatures.
DECISIONS F8 owns the selection. Raw production preserves semantic group
order and every reached body. The configured source correspondence uses
the actual Amsterdam tags. EthConformance R10 owns the host inverse and its
schema dispatch, body widths and wire-order checks.

**Natural-reference inverse options (Q86).** (A) a callable positive-Nat helper
and functional coefficient reference, including modulus one; (B) full existing
canonical carrier with a public finite signed Euclidean graph, exactly done/step,
and a private evaluator; (C) a restricted zero-or-unit call requiring a local proof.
DECISIONS Q86 owns the selected option and exact inverse-only R9/§7[T] exception.
EthField §5/§7 owns the ten authored declarations/two constructors and complete
model; graph membership/uniqueness isolates consumers from private evaluation.
The well-founded low-remainder proof introduces no runtime fuel/resource/time bound
or D6/backend permission. Revisit for a changed pin, carrier or consumer boundary;
primality, backend/replacement and C1–C4 gates remain separate.

**RLP total-domain options (Q47).** Retain total encoder signatures with a modular byte tag and unbounded minimal length digits; add a rejecting API; or select another total prefix completion. The owning disposition is in DECISIONS Q47. Revisit against a concrete consumer requiring behavior beyond `Encodable`, keeping mathematical completion separate from pinned-host and protocol correspondence.

**Two-item field diagnostic options (Q52).** Name the path-list and leaf-value-list failures separately; reuse unrelated existing diagnostics; or introduce a generic shape catch-all. The source checks the first field at `incremental_mpt.py:939` before compact decoding and the second at `:944` only on a successfully decoded leaf flag. DECISIONS Q52 owns the disposition. The distinct names retain that order, Q48 and existing O4 projection; whole decoding and witness/guest adapters remain open.

**Empty compact diagnostic options (Q48).** Name the raw first-byte failure `Malformed.compactEmpty`; reuse `rlp`; or reuse `pathEmpty`. The source raises `IndexError` at `incremental_mpt.py:871` before a decoded path/leaf flag exists, while the later extension check at `:952` rejects an empty decoded path. The owning disposition is DECISIONS Q48. All options preserve nonempty leniency and O4's output; the chosen name keeps the two phases inspectable.

**Nibble provider options (Q49).** Nat-indexed bounded packed generation or model construction; guarded/clipped packed copies or a later view representation; direct packed lexicographic scan or common-prefix scan followed by next digit/length comparison. Each option preserves the same List observers and ordinary equality bridge, without public storage or unchecked digit conversion. The owning disposition is DECISIONS Q49. Exact public model/index/size laws, lawful map clients and local current-source compiled correctness supply provider evidence; views and aggregate costs are revisited under D25/D18 and C1–C4.

**Reachable mathematical-root helper domain and supplied empty root options (Q50).**
An explicit proof-carrying reachable domain at arbitrary depth, a private reachable
helper with a zero wrapper, or an outside-domain completion. Empty roots use
caller-supplied F20 constants; local root execution and prior acquisition are
distinct. The owning disposition is DECISIONS Q50. Finite-map domain/descent laws
supply support, and recursive C7 uses the existing C6 operation with ordinary
public dispatch/extensionality laws and private every-node representative independence
(EthCommit §3). C8 supplies the total local root and ordinary reference/fused
equality with explicit lawful sequencing. Concrete pinned-root correspondence
retains prepared-map/value interpretation, complete assembled `Encodable`, coherent
F20 constants and host premises. Canonicality and whole-source refinement remain
separate obligations.


**Hash32 table-support options (Q51).** Truncated Nat hashing; the explicit complete 32-digit support model with ordinary streaming/reference equality; or another support representation behind the same model laws. The owning disposition is in DECISIONS Q51 and the provider contract in EthBase §3. EthBase's boundary excludes protocol/cryptographic hashing and permits the named nonprotocol support instance; every Keccak remains routed through KeccakQuery (D5). Revisit executable support costs against actual construction/allocation/adversarial-distribution evidence; functional lawful-hash proofs do not close §5.0 or C1–C4.

**Observation-key support options (Q84).** A supplies exactly the ten canonical
Base Address/Bytes32 declarations in EthBase §5. B supplies public named State
support dictionaries used explicitly or through one shared scope. C adds dictionary
parameters to TxObs and every containing carrier. D replaces raw fields with trees
or a separately designed abstract wrapper; the Address/Hash32 tree comparator would
also need selection. DECISIONS Q84 owns the choice. A preserves raw Std field types
and arities while widening Base synthesis. Bytes32's abbreviation necessarily gives
FixedBytes 32 support; Address remains nominal and no FixedBytes 20 or variable-width
support follows. No pair-specific instance is needed.

A dictionary is part of the raw Std type. A reducible alias of the canonical named
instance is identical; a separately defined support need not be definitionally equal,
even with a pointwise equality proof. Concurrent dictionaries require explicit
identity/transport, or re-insertion when hash outputs differ. Replacing the same
canonical name behind the same model and recompiling is the intended D25 route:
consumer proof source uses public Base/Std laws, without an old-binary reuse promise.
D22 keeps all snapshot-reachable writes, clears, order indexes and transient storage
persistent. D23 keeps observations/createdAccounts linear outside snapshots; global
support changes neither discipline. No Lean/Python iteration equality or F7 replay
order is supplied. Distribution/construction/ownership and C1–C4 remain open.

**Typed-trie default/validity and key options (Q53).** Arbitrary defaults with lawful
equality and a separate preparation proof preserve the source setter's all-value domain.
A fixed class default with a linking law narrows that domain; an explicit preparation-error
API broadens modeled failures and changes the interface scope. Generic `KeyBytes` requires
injective byte interpretation and comparison agreement with byte lexicographic order;
initial ByteArray specialization would avoid a generic adapter. The owning disposition
is DECISIONS Q53: keep the generic contract and begin with proof-carrying unsecured safe
preparation/root. Typed root passes the caller's F20 empty root directly to `mathRoot`
on the pure prepared map; equality to a separate monadic sequential reference requires
`LawfulMonad`, while local composition/empty equations need `Monad` alone. Secure traversal,
collision folding, source history and generic coupling remain separate open obligations.
EthCommit §3 supplies generic storage/safety, pure unsecured preparation and
typed root composition. EthBlock §3 supplies the Q97 withdrawal byte dictionary.
The remaining concrete consumer encodings and their composition remain open.

**Existing Bytes ordering options (Q54).** A bounded packed scanner can stop at
the first differing byte; executable List conversion also satisfies byte semantics
but materializes both whole lists. An additional container or raw ByteArray order
widens the interface. Numeric and length-first orders disagree with unsigned byte
lexicographic order for varying lengths and significant leading zeros; actual RLP
ordinal keys also differ from numeric order. DECISIONS Q54 owns the disposition;
EthBase §3/§5/§7 owns the exact full-finite Bytes model and provider signatures.
Scanner details are private and replaceable behind ordinary public equations (D25).
The conditional EthCommit adapter and consumer integration are separate; correctness
proofs/local comparator measurements do not close actual map/preparation/root,
allocation/retention, replacement or C1–C4 obligations.

**Decoder cached-hash options (Q55).** The owning disposition is DECISIONS Q55;
EthCommit C13–C14/§5/§7.6 owns the exact unimplemented acquisition contract.
The selected target keeps `Enc` and queries each eligible complete raw occurrence
before parsing. A pure frontend with a complete-preimage answer context would
need coverage/coherence for every entered DB/inline occurrence; an upfront prepass
changes triggers, repeated effects, unused-entry acquisition and first failure.
An effectful demand interpreter has substantially the selected boundary; a total
concrete hash callback would bypass D5. A deferred digest representation would
change the length/cache invariant and child/root/update observers, and require
materialization plus source-order failure proofs; it is not selected.

The current-path/inline structural measure above is unchanged. The mathematical
baseline has no completed-node memo, so diamond siblings enter distinct raw
occurrences. B15 sharing needs path, cache, effects and first-error refinement;
a hash-only cycle-error table is not justified. Generic backend result ownership,
lifetime and F6 refinement remain open. F6's read policy uses the fixed
concrete interpretation shared by the internal runtime and the Id model.
Coherent F20 constants are caller supplied. Q55 adds
no local constant acquisition, host policy, production cost exception or readiness.

**Witness read-memo ownership options (F6).** DECISIONS F6 owns the
selection. EthStateWitness W2/W10 specifies the read triggers and fixed scope.

| Option | Concrete read ownership | Consequence |
|---|---|---|
| A. Fresh storage reads | Keep the historical account thunk and decode each reached nonempty storage trie afresh. | No shared storage result. A repeated storage read repeats eager validation. The thunk comparison concerns stable values and a fail-stop caller, since the thunk can retain a failed acquisition. |
| B. Shared read memo | Keep one backend-owned success-only memo for read acquisitions under one secured byte-default interpretation. | Matches the source's sharing across read kinds and addresses, and its retry after an acquisition failure. |
| C. Storage-only memo | Keep the historical account thunk and memoize only successful nonempty storage acquisitions. | Keeps sharing between storage reads, but cannot share with the account path. The thunk has the same retry limit as in A. |

B follows the pinned read acquisition lifetime and leaves the memo outside
reversible and observed State. A memo hit is not EVM warmth. W6 replay uses
fresh acquisitions under separate defaults in every option. Representation,
generic Q55 effects and relative cost remain open. EELS `witness_state.py:75–127,151–178`
at the pin.

**Witness read-memo runtime carrier options (F6).** DECISIONS F6 owns the
selection. EthStateWitness W10 and §7 specify comparison to the retained
`PreState Id` model. EthStateless R5 owns guest initialization and projection.

| Option | Internal runtime carrier | Comparison boundary |
|---|---|---|
| A. Outer pure state | Run the reached witness computation once with a fresh outer `StateM` cache. Use the existing `PreState` fields in that monad. | Compare complete read results under the fixed-context invariant. The byte-facing result projects away the cache. |
| B. Direct Id callbacks | Require the concrete memo in `PreState Id` callbacks. | Fresh reads are a value comparison. A delayed result can retain an acquisition failure, so this carrier needs a separate success-only realization. |

The selected carrier uses concrete `keccak256` for reached `KeccakQuery`
calls. Read sharing can reduce acquisitions. Its comparison covers results and
read-local failures under the fixed context. Q55 owns generic effect agreement.
W6's replay acquisitions stay fresh. The installed Block and guest refinement
remain open.

**Witness caller boundary options (F6).** DECISIONS F6 owns the selection.
EthStateWitness §5 owns the callback signature.

| Option | Caller boundary |
|---|---|
| A. Transparent carrier | Give the caller the concrete memo monad and its state operations. |
| B. Scoped nominal carrier | Hide state operations in a carrier indexed by its prepared witness. |
| C. Fixed-scope callback | Run a callback polymorphic in its execution monad and have it return a result type independent of the memo. |

The callback uses the existing `PreState` fields and the concrete query interpretation
of the selected internal carrier. F6 and §7 describe how `withWitness` runs the callback
and how R5 consumes its result. The reached Block continuation
and whole-guest refinement retain their own proof obligations.

**Logical Patricia RLP-domain options (Q56).** Total noncomputable logical folds
state exact widths and descendant/complete domains without executable extraction.
Executable width or certificate construction would require a separate implementation,
model equality and consumer/resource evidence. A domain-restricted or rejecting
interface would change the all-finite logical domain and API. DECISIONS Q56 owns
the disposition and precise interface. Revisit when a consumer requires executable
extraction/construction or public provider/domain laws change, retaining Q47's
separation of total completion from standard encodable scope.

**Lookup-record options (Q57).** An explicit record only on ModelsLookups matches
the existing public code observer and BlockState context while keeping full Models
binary at its concrete Id interpretation. Parameterizing all full predicates would
require a wider migration and an explicit concrete-coherence restriction; arbitrary
reserved hashes cannot silently imply concrete code authenticity. A fixed literal
binding bypasses generic caller interpretation; acquisition in EthState violates D16.
Universal record quantification overconstrains one provider's reserved-hash answers;
existential hiding does not supply the tracker equation at its actual record. A new
PreState field changes D9, while omitting code agreement loses R8's observer contract.
DECISIONS Q57 owns the disposition. Full record/root/decoder coherence and generic
D5/X7 coupling cannot follow from equality of the emptyCodeHash field alone.

**Structural diff options (Q58).** The two structural clauses can be checked on
every finite raw diff, including diffs with arbitrary metadata, code and account
fields. They support conditional preservation of mathematical state WF. Weaker
conditions on the output alone would leave the deletion-to-clear and raw patch
address clauses unproved. EthState §7.4 owns the structural laws.

**Static diff slot-order options (Q105).** EthState §7.4 owns the predicate and
its law. All options retain Q58, require exact duplicate-free account and
patch-address lists, and check exact duplicate-free slot enumeration at
actual patches. In the table, an extra entry is a slot-order entry at an
address without a raw patch.

| Option | Empty patch | Extra entry |
|---|---|---|
| A. Actual patches | Allow an absent order or a present `[]`. | Any list. |
| B. Optional on empty patches | Allow an absent order or a present `[]`. | Disallow. |
| C. Exact patch domain | Require a present `[]`. | Disallow. |
| D. Exact nonempty patch domain | Require an absent order. | Disallow. |
| E. Default at all addresses | Allow an absent order or a present `[]`. | Allow only `[]`. |

Under A, W6 can use the storage-address list to reach exactly the raw patches,
then read the slot list at each such address. This admits either tag on an empty
patch and avoids imposing a producer convention on entries at other addresses.
A consumer traversing the slot-order map itself needs a separate domain check.
First-write order (B1), reachable extraction, read-before-write history and F7
require separate proofs.

**Raw intrinsic pricing law options (Q111).** EthBlock §§2.3, 5 and 7 own
the interface and equation. Both options retain `BlockConfig m` with
`Monad m` and the existing two-field `IntrinsicGasCost`. They preserve both
selected calldata prices and every access-list and authorization occurrence.

| Option | Public result laws |
|---|---|
| A. Complete result | One ordinary equality gives both fields in the same record. Clients can project either field. |
| B. Field projections | Two ordinary equalities give one field each. A private complete equation supports both rewrites. |

The two field equalities determine the complete record. An ordinary
access-fold equality can stay private with either option. The live
source selectors must match the corresponding supplied fields for
repriced correspondence. Read the disposition in DECISIONS Q111.

**Raw BAL mutation index options (Q112).** Both options retain the
existing BalBuilder carrier, its private fields, and the same finite-map
updates. EthBlock §§2.11, 5 and 7 own the operation contract.

| Option | Selection on a write or removal |
|---|---|
| A. Explicit U32 | Pass an index to each indexed operation. The stored index can differ and is preserved. |
| B. Stored U32 | Select the builder's current index. Applying an edit at another index with the same final stored index takes a change of index, the edit and restoration. |

Storage reads and touched accounts carry no index under either option.
Normal incorporation already obtains the stored index and can pass it
directly under A. Both options retain the two first-use memo tables.
EELS `src/ethereum/forks/amsterdam/block_access_lists.py:351–622,765–825`.
Read the disposition in DECISIONS Q112.

**Static admission law options (Q113).** EthBlock §§2.4, 5 and 7 own the
raw operation, source order and result. Both options retain the same
`BlockConfig m`, `Transaction`, sender and `Except TxError IntrinsicGasCost`.
The operation calls the Q111 pricing helper after the preliminary checks.

| Option | Public laws |
|---|---|
| A. Complete result | One ordinary equation specifies the ordered result. Clients derive successful bounds from it. |
| B. Complete result and success bounds | Keep the complete equation and supply a separate conditional success law for pricing equality and the four local bounds. |

R-CT allocation needs the two execution bounds. The existing settlement
helper takes floor-versus-transaction. Floor-versus-cap records the fourth
R-VT check. Read the disposition in DECISIONS Q113.

**Base-fee calculation options (Q114).** EthBlock §§2.6, 5 and 7 own
the ordered result. Both domain options compute the parent target before
checking the child gas limit. They agree wherever the source reaches only
positive divisors.

| Domain option | Reached division |
|---|---|
| A. Branch-local proofs | Require positive elasticity and adjustment factor. Require positive target for accepted above-target use and positive fee-change denominator for accepted unequal usage. Below-target use already gives a positive target. |
| B. Checked raw configuration | Represent a reached zero divisor as a typed result. Each diagnostic and its caller outcome need their own disposition. |

| Argument option | Provider selection |
|---|---|
| GasCosts and BlockParams | Pass both provider records directly. The pure arithmetic signature has no monad parameter. |
| BlockConfig m | Pass the single existing configuration and its Monad parameter, then project its two provider records. |

Both argument options read the same four selected fields. The header
caller already holds both provider records in its configuration. Read
the disposition in DECISIONS Q114. EELS
`src/ethereum/forks/amsterdam/fork.py:387–421,1147–1155`.

**BAL updater error and raw order options (Q118).** A changed post-nonce
reaches a checked U64 conversion after balance and before code. The source
visits the transaction's dictionaries in insertion order, so traversal can
change which failure is reached first. EELS
`src/ethereum/forks/amsterdam/block_access_lists.py:690–824`.

| Error option | Standalone updater boundary |
|---|---|
| A. Updater-local error | Carry the complete `StateError` or the reached nonce conversion address and raw Nat. The actual Block caller owns its eventual diagnostic. |
| B. Block error | Use `BlockError` at the standalone helper and name the arithmetic site there. |
| C. Fitting proof | Keep the witness-only interface by restricting the reached changed nonce. A blanket width proof would exclude unchanged wide nonces. A proof for reached changes would depend on actual memo and provider answers. |

| Order option | Raw recorded entries |
|---|---|
| R1. Replay recorded order | Select present entries by recorded occurrence, skipping missing keys and unrecorded writes. A missing slot index gives an empty list. |
| R2. Replay and complete | Use each recorded present key once, then add omitted keys in ascending provider order. |
| R3. Certified enumeration | Require local evidence of complete, duplicate-free enumeration at the participating maps and live patches. Equality with source insertion order belongs to refinement. |

On complete duplicate-free source enumeration, all three traversal choices
give the same order. Their raw behavior or proof arguments differ on
inconsistent metadata. Read the disposition in DECISIONS Q118 and the
ordered component contract in EthBlock §§2.11, 5 and 7.

**BAL incorporation error adapter options (Q119).** Both options reuse
the existing State adapter and carry the complete address and Nat nonce
from the Q118 updater. The checked source conversion follows balance
and precedes code. EELS
`src/ethereum/forks/amsterdam/block_access_lists.py:765–824`.

| Option | Target of a reached nonce conversion failure |
|---|---|
| A. Arithmetic channel | Add a site to `ArithFault` and extend the Block arithmetic channel to include this raw diagnostic. |
| B. Direct Block diagnostic | Add a case to `BlockError`. Exhaustive consumers handle it alongside the other Block cases. |

The disposition is in DECISIONS Q119. EthBlock §§2.12, 5 and 7 own
the selected pure adapter and its result. Caller composition and
authenticated guest reachability remain open.

**Pure lookup selected-access options (Q59).** DECISIONS Q59 owns the disposition;
EthCommit C20/§§5/7 owns its supplied diagnostic and §7.0.5 constructor equations.
Candidate A retains the total bare `Ref → Nibbles → Except TrieError (Option ByteArray)`
API and names only a reached nonterminal out-of-range selected slot with
`Malformed.branchIndex (index : Nat) (arity : Nat)`. Candidate B changes that API
to take a key-dependent selected-access domain proof or certified input: extensions
require child coverage only on a prefix match, terminal branches require no bound,
and nonterminal branches require the actual selected bound and child's coverage.
Merely adding a theorem premise to an unchanged total bare API leaves its outside-domain
behavior unselected. Eager size 16/WF admission, out-of-range-slot absence and off-path scans
change bare behavior and are not variants of the same contract.

Python's `witness_state.py:53–100` list access has a defined IndexError; the choice
is the typed diagnostic/domain adaptation. Source value/stub correspondence is limited
to valid selected accesses and actual Hash32-to-64-nibble/source-class/host premises.
Proper-child Node-size descent handles matched empty extensions independently of key
consumption. Private cursor/reference/child-size support and ordinary all-bare-input
fast/reference equality are supplied under D18/D25 (EthCommit §3). No compiled feasibility,
speed, guest reachability/output, host resource or readiness result follows; decoder,
mutation, cache, root and security obligations retain their owners.

**Bare mutation completion options (Q60).** DECISIONS Q60 owns the approved
Candidate A. Keep total generic update/delete/mptSet and explicitly extend the
existing branchIndex(index,arity) to reached missing mutation slots and occupancy(n)
to actual changed zero collapse; add only collapseIndex(index) after successful
applicable survivor witnessing. Candidate B instead adds mutationBranchIndex,
emptyCollapse and collapseIndex as three distinct reasons. Candidate C changes the
public API to key/operation-dependent source-domain proof binders; a secured prequery
caller would need coverage for every possible Hash32 answer. B/C are not selected.
Restricting source-agreement laws alone cannot choose a total bare operation's result.

EthCommit C18/C19/C22–C25/C29/§7.0.10 owns exact reached-site order, clean-entry
private change/cache separation, applicable survivor witnessing and prospective law
contracts. Source-state/cache and canonical-progress premises remain distinct from
total runtime admission; internal realization does not expose a new public dirty API.

No eager WF/arity 16/occupancy admission, off-path rejection/renumbering, global
normalization, new public predicate/provider or guest outcome follows. Consumers
use public operations/model laws; structural/reference support stays private.
Proof-premised canonical/source progress is separate from total runtime interfaces.
Strict/lazy/private cache realization remains internal under B15/Q33; Id value
agreement supplies no arbitrary generic trace or source mutable-state equality.
Implementation, laws/tests, coupling, resources/costs and readiness remain open.

**Transaction state-gas usage domain options (Q61).** DECISIONS Q61 owns the
disposition. Option A adds only an explicit proof argument
`h : m.stateGasBaseline ≤ T` to the existing `txStateGasUsed` observer. This matches
the source assertion and the local-proof convention of the rollback helpers: a
caller establishes precisely the condition this operation needs, independently of
other meter operations or a future global invariant. Its signed `Int` equation
casts before subtraction; the reservoir may exceed both baseline and grant, and
negative results remain valid. Execution gas, signed refund and both spill pools
are unrestricted.

Option B retains a two-argument arithmetic observer on all raw inputs as a total
extension. Source correspondence would still require the same baseline proof;
outside it, enabled Python assertions reject rather than return the extension's
value. Option C bundles that proof in a dependent input carrier. It expresses the
same logical premise while adding a carrier and adapters at the module boundary.
Neither alternative reduces the source-correspondence obligation. EthVmCore §§5/7
own the supplied exact API and single ordinary equation. No runtime error,
clamping, global `Wf`, caller reachability, conservation or settlement theorem
follows. Implementation, proof and integration gates remain separate.

**Memory alignment, initialization and window-domain options (Q62).** DECISIONS
Q62 owns the disposition. Its selected local-proof design uses a private aligned
carrier, exact byte-count expansion and admitted window operations. EthVmCore §§5/7
own the exact supplied signatures and laws; COMPOSITION records how consumers
derive post-write read proofs and preserve source ordering.

A raw carrier moves alignment hypotheses to callers and alignment-dependent pricing
laws. A word-count operation or rounding/no-op/error completion changes the stated
exact-append meaning or domain. A general aligned-byte ingress broadens the
construction boundary. Clipped/growing/checked operations would instead choose an
out-of-domain policy for nonempty windows. These alternatives do not reduce the
actual caller obligations. Source raw reads clip and writes may grow outside the
chosen aligned/admitted domain; this design adds no guest rejection. No global
frame invariant, gas premise or public representation-injectivity/extensionality
API follows. D11 and the replacement/ownership/cost gates remain their existing
owners’ obligations, recorded with implementation/proof status in EthVmCore §10.
BufferRead is independent, and Q63 owns the separate memory-pricing policy contract.

**Memory-pricing policy argument options (Q63).** DECISIONS Q63 owns the disposition; EthVmCore
§5/§7 owns the exact helper types and ordinary laws. The choices discussed are the existing
`GasCosts` record directly, the existing `VmConfig` uniformly, or public coefficient/seed scalars.
GasCosts exposes the schedule boundary directly; VmConfig gives callers one consistent entry
argument while local laws retain only `memoryPerWord`/`zero` dependencies. Public scalars expose
minimal arithmetic inputs but fragment B8's grouping. Private scalar arithmetic/proof support adds
no consumer interface. A fourth policy record/view or public maxEnd helper is unnecessary. The
complete seed-aware closed forms retain arbitrary Nat prices/seed and literal 32/512. Locally,
relevant price agreement and the same interpreted inputs suffice when each implementation meets
those arithmetic contracts; a whole-config equality or WF premise would obscure that dependency.
Overall target/frame/config coherence and correctness of each target's arithmetic/input
interpretation remain separate obligations. No target implementation's runtime representation or
source code is asserted here.


**RETURN and REVERT charge options (Q92).** DECISIONS Q92 owns the
disposition. Let `z` be the raw ZERO price and `Δ` the memory growth
cost. The Q63 extension helper returns `z + Δ`. Option A follows
both written policy reads and charges `2*z + Δ` for RETURN and
`z + Δ` for REVERT. Option B treats the separate RETURN ZERO as
an identity and charges `z + Δ` for both. Option C removes the
helper's ZERO seed from both charges and uses `Δ` alone.

For a zero-length window at maximum offset with raw ZERO 7, A gives
affordability thresholds of 14 and 7. B gives 7 and 7, and C gives
0 and 0. All three charge the growth cost at the pinned ZERO 0.
A expresses the source call-site reads over arbitrary raw policy
values. B makes both raw charges the same. C makes raw empty
windows free. EthVmInstructions §§2/4/7 owns the call-site, proof
and validation contracts.

**Call/init-code policy and stipend options (Q64).** DECISIONS Q64 owns the
approved disposition; EthVmCore §5/§7 own the exact prospective signatures and
six ordinary laws. VmConfig first matches the existing grouped caller convention;
GasCosts first would expose a narrower existing record, while public relevant
scalars would make selections explicit but repeat projections and fragment B8's
grouping. The optional cfg-derived stipend preserves omitted and explicit calls;
a mandatory stipend would display every selection. Omission supplies the cfg
projection expression for that call, unlike Python's definition-time captured
default. Original agreement needs the relevant selected/captured value equality,
not arbitrary repricing-timing equivalence. Fully applied relevant-price laws
leave unrelated policy/state/limit fields arbitrary. No new policy view/record,
factory, global WF, price alias or runtime error is needed. Helper implementation,
ordinary proofs, caller payment/settlement, configuration/target coherence and
whole G2/readiness remain separate.

**Transaction allocation policy and domain options (Q65).** DECISIONS Q65 owns
the disposition; EthVmCore §5/§7 owns the prospective API and four ordinary laws.
VmConfig first preserves B8's grouped policy. GasCosts first would expose a narrower
existing record; a scalar cap would expose the minimal read but fragment policy
arguments; a fixed-fork helper would embed specialization in Core. Relevant-cap
congruence states the narrow dependency without equating whole configurations.
Two local subtraction proofs avoid a new domain subtype/bundle, runtime error or
all-raw completion. These alternatives change the consumer boundary, not the
ordinary caller's floor checks, admission/allocation cap consistency or system
transaction bypass. Source matching of the live cap and actual caller derivation
remain separate from the generic helper contract.

**Transaction settlement refund and domain options (Q66).** DECISIONS Q66 owns
the disposition; EthVmCore §5/§7 owns the prospective API and five ordinary laws.
An unbounded Nat refund would extend the source helper's refund domain beyond its
U256 input. Existing Base.U256 retains the source unsigned width and exposes the
value through `toNat`. Three local gas proofs express source arithmetic success;
a bundled domain/subtype, checked runtime errors or saturating all-raw completion
would instead add a construction or failure policy. Keeping Runner's Nat output
observation requires a validated caller reconstruction through existing Base laws;
changing that record or adding a public adapter is a separate interface choice.
Unsigned construction at the original runner points differs from Base.ofInt?'s
signed from_signed conversion. No policy argument, global meter invariant or
whole-transaction accounting theorem follows from this local helper contract.

**SSZ fixed-size classification options (Q67).** DECISIONS Q67 owns the
disposition; EthCodec §5/§7 owns the exact value and single ordinary
equation. A gives structural fixed-class width on all raw syntax, keeping schema
admission, value typing and codec/root domains separate. B couples `none` to an
executable validator, conflating invalid schemas with variable classes and
requiring additional admission choices. C adds a proof-bounded input or checked
result, changing the public interface and requiring a domain or error contract.
A keeps local consumer premises explicit: fixed zero is valid metadata without
licensing division, and a variable branch establishes no class-admission fact.
Private traversal/termination support is permitted behind the public equation;
implementation, source correspondence, the residual Q70 domains and cost/readiness
obligations remain with EthCodec.

**Nameless structural SSZ well-formedness options (Q70).** DECISIONS Q70 owns
this disposition; EthCodec §5/§7 owns the exact predicate and sole constructor
law. The WF-only choice left payload typing separate; Q71 subsequently selects
its payload-only meaning. Joint WF/WT would have coupled those judgments. Mathematical empty containers/masks
would need a separate completion without a successful-source-class claim;
all-one-only masks or length<256 would exclude structurally admitted cases.
The chosen structural domain permits zero vectors/limits and sparse length 256
masks, checking every child. Actual names/class admission and operation premises remain local and
independently changeable; Q71 deliberately has no WT⇒WF implication. Global positive-size WF
would exclude zero-byte fields merely to repair the list inverse. The supplied
Q88 decoder checks recoverable width at the list boundary under Q87.
Q67 sizing is independent even outside WF. The Prop slice supplies no runtime
validator, error/codec/root, guest/resource/cost or readiness gate closure.

**Structural SSZ payload typing options (Q71).** DECISIONS Q71 owns the
approved payload-only disposition; EthCodec §5/§7 owns exactly the predicate and
complete ordinary constructor law. WF-conjoined typing would couple payload and
schema admission; a uint256 actual-count cap would further couple the relation
to source backing representation. The chosen raw mathematical meaning keeps
those consumer premises separate. WT⇒WF is deliberately false. Q88 supplies the
raw decoder and inverse with Q87 count recovery. Source constructor and backing
counts, offsets and scopes, cache coherence and typed codec and root bridges
remain open. Q67 and Q70 stay unchanged.

**Raw SSZ packing visibility options (Q72).** DECISIONS Q72 owns the approved
exported-helper disposition; EthCodec §5/§7 owns the exact operation and one
complete byte law. A Lean-private operation would prevent separate Codec/root
modules and facade clients from consuming it; deferring until the first consumer
would postpone this small source-determined provider. The selected surface keeps
all derived properties and support private. It supplies raw byte chunks only;
typed packing, class/count/codec/root/host/differential and cost/guest domains
remain independently owned and open.

**Generic typed RLP list law options (Q69).** The disposition is owned only by
DECISIONS Q69; EthCodec §5/§7 owns the exact two instances and two ordinary laws.
Both laws provide domain-free model composition and direct wire ergonomics.
Model only would leave callers to compose the raw/wrapper wire laws; wire only
would omit domain-free nested model lifting; keeping both inverses private would
leave consumers to repeat these composition proofs. The chosen pair retains
actual-member inverses, with complete assembled Encodable only for wire use.
Independent classes imply no generic accepted-value recovery. Schema admission,
source reflection/callbacks, first handlers, host resources and costs remain
consumer obligations; there is no global lawful-codec class or runtime guard.

**Typed RLP wrapper diagnostic options (Q68).** DECISIONS Q68 owns the
disposition; EthCodec §5/§7 owns the exact interface and Nat theorem.
A preserves raw error values and the complete typed result after raw success,
placing single-channel erasure in source/consumer correspondence. B instead
preserves raw errors but replaces every typed error with exactly
`.shape "decodeTo"`; C replaces both raw and typed errors with that same value.
All preserve successful values and raw-before-typed ordering, but their public
`Except RlpError` results differ. The source normalizes the typed outer exception
class/message while retaining causes; none claims Python exception-object or
message equality. A keeps provider diagnostics available for private composition;
reference guest handlers use the common rejection classification at their own
phase. Existing `Except Unit` suffices as mathematical observation, without an
exported projection, new error/type or proof-bearing class. Generic class
availability supplies neither an inverse nor all-target Python correspondence.
Local source/reflection/callback, host and first-handler premises remain required;
implementation, proof, controls, schema-depth and guest gates remain with their
owners.

**SSZ zero-hash public-law options (Q73).** DECISIONS Q73 owns the disposition;
EthCodec §5/§7 owns the supplied recurrence and prefix contracts. Alternative A
exports separate zero/successor equations plus the prefix law; B uses one complete
recurrence equation and the prefix law, keeping branch and lookup consequences
private; C defers exported laws until a root consumer exists. The selected
boundary enables independent public-law clients without a source table cap or
new rootability, override/cache or resource policy. Compiled sharing and C1–C4
remain separate from the linear source traversal.

**SSZ Merkleization and recursive root options (Q74).** DECISIONS Q74 owns the
accepted disposition; EthCodec §5/§7 owns the physical-capacity helper and full
expanded equation. The selected proof-bounded helper retains ordered supplied
chunks at the original rounded depth. Alternatives are growth to fit actual
counts, an unrestricted raw completion with new mismatch behavior, or deferral
until a root consumer. Future recursive roots may carry the local Rootable
premise selected separately by Q78. The actual decoder/adapter
must supply that support without narrowing the guest's accepted byte domain.
Packed interval traversal stops at absent subtrees and uses a shared zero prefix;
all-Nat zero extension, actual-chunk work and depth work are accounted separately.
No compiled sharing, runtime hash count or C1–C4 result is implied.

**Progressive SSZ public recurrence options (Q75).** DECISIONS Q75 owns the
selection; EthCodec §5/§7 owns the optional-depth operation and full expanded
ordinary-prefix recurrence. The alternative exposes only start0 with a complete
finite segmented-fold law, leaving intermediate shifted states to private caller
models. Optional depth follows the source helper and permits direct induction at
any mathematical Nat depth; default insertion does not preserve a one-argument
first-class function type. Packed disjoint windows call the existing ordinary
helper with locally derived capacity proofs. Each call owns its zero-prefix/extension
work; no cross-call sharing or lifetime result is assumed. This supplies a contents
tree, leaving source class/backing/global/cache/table/host and enclosing
Rootable/decoder/mix-in/resource obligations with their consumers.

**SSZ length mix-in count options (Q76).** DECISIONS Q76 owns the selection;
EthCodec §5/§7 owns the exact local-Nat-bound operation and full successful-value
SHA equation. A retains the original natural count with one erased local proof.
B accepts U256 and moves intended-natural-count preservation to the conversion
seam; wrapping `ofNat` alone supplies no admission proof. C extends all Nat counts
by their low 256 bits, identifying 0 and 2^256 without a hash assumption. D checks
Nat and returns Option, introducing a runtime branch and caller handling. The
selected A follows checked source count construction without selecting an
outside-domain digest/error or new global invariant. Source contents construction
precedes the count check, the final PairNode follows its right-child expression,
and uncached child hashing is later; a pure successful-value helper does not
preserve that entire caller order. Actual count bounds, source classes/backings/
globals/aliases/cache/host, activity mix-ins and enclosing rootability remain
consumer obligations. No provider change or new Rootable clause is selected.

**SSZ active-field mix-in options (Q77).** DECISIONS Q77 owns the approved
selection; EthCodec §5/§7 owns the two declarations and complete SHA equation.
A keeps the original ordered Bool list and only its local width ≤ 256 proof.
B would use the existing standard `Vector Bool 256`, moving zero-padding and
width preservation to the caller construction seam; C would accept every finite
Bool list with an explicit low256 completion, discarding unsupported positions;
D would return a checked runtime result. These alternatives
change domain or observable handling. None is selected. Numeric fit follows
privately from the width. Mathematical empty/allfalse/trailingfalse inputs remain
valid, and packing identifies some distinct raw lists without any SHA assumption.
A supplied root must already denote the source contents tree, including inactive
zero nodes at activity positions; sparse field ordinal is a separate concept.
Source eager mask/content construction, lazy hashing and backing/cache coherence
remain consumer premises. No new provider, Rootable clause, actual guest mask
acceptance rule, error policy or resource/readiness result follows.

**Local SSZ root-support options (Q78).** DECISIONS Q78 owns the approved C
selection; EthCodec §5/§7 owns exactly the predicate and complete ordinary
constructor law. C follows declared lengths/limits and actual recursive payloads,
without global WF of unused composite schemas. A would admit physical-only
extensions such as over-declared inputs, empty ordinary containers and trailing
false masks; B would conjoin global schema WF/WT, rejecting unused malformed
composite children. Both change the selected local domain. Empty direct basic
uint lists still need supported widths because basic classification reads them.
Actual source construction visits unused schemas; C alone establishes neither
class admission nor a decoder/reconstruction theorem. The supplied helpers remain
unchanged; count units are bytes for byte lists and elements for element lists,
while fixed vectors/containers have no length mix-in. Q79 supplies the raw
root-result operation/law separately. Actual decoder/adapter support cannot be
obtained by adding a decoder guard or execution-validity premise.

**Computational SSZ root-result options (Q79).** DECISIONS Q79 owns the approved
D selection; EthCodec §5/§7 owns the exact operation and one complete ordinary
constructor-result law. D keeps the same C premise and a small stable vocabulary:
inline digit/chunk/child-graph/slot formulas describe all nine cases. Consumers
instantiate the local witnesses through public laws; actual-value induction
establishes availability and determination, including empty unused composite
schemas. The longer inline result law is the proof-facing tradeoff. A separately
exported relation would need complete constructor rules plus existence and
uniqueness; a public reference function would need its own complete equations
and executable/reference equality. Both alternatives add stable public names and
consumer obligations without a demonstrated need, and neither is selected.
Private readable/efficient support and ordinary full model equalities are allowed;
no typed packer, classifier, slot-builder API, extra law, validator or schema/provider
change follows. Replacement re-proves the unchanged complete equation. Actual
source class/reconstruction/host/failure/resource premises, decoder support,
O2/O12/O13, security and cost/readiness gates remain separate.

**SSZ forward-serialization options (Q80).** DECISIONS Q80 owns the B0+D
selection; EthCodec §5/§7 owns the exact four declarations and complete equations.
B0 recurses through actual children and constrains only actually emitted uint32
starts, preserving zero-width forward cases and mathematical extras. B1 would
conjoin global structural WF and recursive source backing-count bounds, rejecting
unused malformed schemas, empty ordinary containers and invalid progressive masks;
it would still need actual source class/name/backing/host correspondence. A total
raw encoder would instead require an explicit result for every mismatch, unsupported
scalar and offset failure; no such completion is selected. The encoder-coupled
predicate-law alternative avoids the local length recursor but makes domain proofs
depend on byte results. D keeps domain premises independent of the encoder by
including the entire recursive length expression locally in the one public law.
A separate public size function/law would shorten that statement and create an
additional stable seam without a named consumer; it is not selected. Failed actual
elaboration or facade-client use must return to the interface choice rather than
silently adding helpers. All implementation support/reference/derived laws/controls
and clients stay private. D25 requires ordinary full reference equality; D18 requires
appropriate aggregate costs or measured justified debt. Guidance selects no delivered
code, inverse domain, decoder/guest/root admission rule, source failure/resource
policy, security or readiness closure.

**Generic SSZ schema forward options (Q81).** DECISIONS Q81 owns the A
selection; EthCodec §5/§7 owns the five metadata fields, two local-support forward
wrappers and complete ordinary raw-call equations. Each call retains the actual
supplied dictionary and converted value. Descriptor WF and both adapter directions
remain required external certifications per actual instance; metadata publication
certifies no arbitrary dictionary and supplies no instances. B would add two
valid-to-support fields and require both operations for every valid value, excluding
raw-supported values outside valid and broadening every instance owner's duties.
A certified/law-bearing carrier would require a separate exact proposal. Total or
Result wrappers would separately need executable support decisions and explicit
outside-domain result/error policies; no such policy is selected. All private
support/clients/controls remain private. Existing raw contracts and the private
output consumer are unchanged. Actual instance/source/decoder/guest bridges and
resource/security/cost/readiness gates remain separate.

**Raw extraction metadata options (Q85).** DECISIONS Q85 owns the selection.
EthState §3/§7 specifies the raw operation and seven whole-field laws. A copies
all four effects, derives all three order fields through `WriteOrder.toList` and
preserves the slot-order map domain. B-preserve would filter each list against
raw write presence and retain the supplied outer domain.
Tombstones and zero writes would count as present. B-drop-extra additionally
removes metadata at absent write addresses, while B-fill-domain emits exactly
the storage-write outer domain, defaulting missing metadata to some []. These
alternatives differ on stale or foreign occurrences and missing, empty or extra
entries. A applies the existing observer even to malformed indexes. Q105 specifies
static diff WF. Reachable first-write history and F7 clear failure and observation
order remain separate obligations. Witness replay agreement, source mutable alias
identity, resource and readiness claims each require separate evidence.

**SSZ inverse-domain options (Q87).** DECISIONS Q87 owns the local actual-value
selection; EthCodec §5/§7 owns exactly the predicate and complete constructor iff.
An immediate fixed-zero list child prevents recovery even for an empty list or
limit 0; direct zero-byte vectors and fixed products remain eligible. Empty outer
variable-child lists visit no child values, so unused nested zero-child or malformed
schemas add no obligation. A stronger schema-wide sufficient premise would inspect
all nested descriptors and reject those otherwise eligible empty outer values. It
can be a private convenience lemma for a concrete schema, without a new public seam.
A blanket positive-fixed-width requirement would additionally exclude direct zero-byte
products that need no list count recovery. WF/WT, a final-size bound or re-encoding
alone cannot restore counts lost by forward fixed-zero concatenation. An inverse on
all Serializable values is therefore unavailable; Q80's forward support stays intact.
The selected premise supplies the count-recovery hypothesis of the Q88 inverse.
EthCodec §7 records the supplied raw decoder laws. Source, guest, resource,
security and cost bridges remain separate. Source nonempty-variable-list
`uint32(scope)` bounds are local invocation premises, distinct from Q80's
representable emitted starts.

**SSZ decoder success-domain and diagnostic options (Q88).** DECISIONS Q88 owns the
selection; EthCodec §7 owns the supplied decoder laws. The success-domain options differ
only at fixed-zero-width list elements, whose encodings do not record their count
(except under a zero limit, where the count is 0):

| Option | Accepts | Tradeoff |
|---|---|---|
| A: recoverable image | exactly the encodings of Serializable, CountRecoverable values | smallest; rejects count-ambiguous lists, as the pinned dependency does |
| B: empty representatives | the whole encoder image, normalizing ambiguous lists to empty | needs normal-form proofs; accepts inputs the dependency rejects |
| C: zero-limit extension | A plus zero-limit fixed-zero-width lists | needs a separate uniqueness predicate |

The diagnostic options were source order, layout-first, or unordered. Every decode
failure on the guest path is O1, so the tag is not observable there; unordered keeps
the guard schedule an implementation choice.

**R3 byte admission and request-root ownership (O2).** DECISIONS O2 owns
the byte-facing selection. EthStateless §§5 and 7 own the exact signature
and law. Both choices reuse the current byte admission and preserve its
first typed error.

| Option | Successful byte result | Root calculation |
|---|---|---|
| A. Input and admission proof | The existing decoded input with the existing request `Ssz.Rootable` proof. One projection recovers the raw decode. | The reached caller applies the existing root operation. |
| B. Input and root | The existing decoded input and its request root. One graph law describes both branches. | The decoder computes the root before returning success. |

The admitted-input result lets proof clients reuse the exact request
domain. The raw-value R3 signature, O2 unreachability and source-host and
resource obligations remain open.

**Field byte-encoder options (Q89).** DECISIONS Q89 owns the selection; EthField §5/§7
owns the encoder and its laws. (A) a total encoder that keeps every digit and returns
more than `w` bytes for an oversized value; (B) `Option ByteArray`, `none` exactly when
the value does not fit; (C-value) a local proof `a.toNat < 256 ^ w` and an exactly
w-byte result; (C-modulus) a reusable proof `p ≤ 256 ^ w`, which excludes small fitting
values of a larger modulus. All four agree on the R8 callers (32-byte BN254,
secp256k1, P-256 and KZG values; 64-byte EIP-2537 coordinates), whose canonical
values fit by the modulus bound.

**Secured-trie path-length diagnostic options (Q90).** DECISIONS Q90 owns the
selection; EthCommit §5 owns the constructor and C13 the decoder behaviour. EELS
checks three conditions with plain `assert`s after a secured decode: a leaf's
remaining path, an extension segment and a branch against the remaining nibbles of
the 64-nibble key. (A) one constructor for all three, so no order among them is part
of the contract; (B) one constructor per condition, which makes the traversal order
that finds the first failure part of the contract; (C) a constructor carrying the
path or remaining count, which adds data no consumer reads. Every option is an O4
rejection on the guest path.

**Stack-immediate offset options (Q91).** DECISIONS Q91 owns the selection.
EthVmInstructions §§2 and 7 own the handler and source correspondence.

- **A. Exact Nat padding.** A paid handler uses the padded Nat window on
  every raw frame. A paid direct EELS call can raise `OverflowError` when
  the start exceeds the U256 range. The local fitting-start premise
  identifies the paid calls that the source correspondence covers.
- **B. Explicit paid cast failure.** This would model that direct EELS
  failure. It needs a diagnostic owner and a way to relate the paid meter.
  The present `VmFault` channel returns no frame.
- **C. Fitting start at a typed boundary.** A proof argument would make the
  paid domain explicit. Taking it at handler entry would change the common
  interface. A wrapper with the raw `Handler` type would still need behavior
  for an unfitting paid start.

**Raw GASPRICE and BASEFEE conversion options (Q93).** DECISIONS Q93 owns the
selection. EthVmCore R-EXC-2 gives the fault and caller contracts. On a paid
raw call, EELS converts the selected fee before the stack push. A fee of
2^256 raises during conversion on either a full or nonfull stack.

| Option | Consequence for raw calls |
|---|---|
| A. Distinct sites | Keep unrestricted Nat fees and ordinary Handler. Report the selected opcode's site at the conversion fault. |
| B. Shared site | Keep the same raw inputs and preserve failure order. A consumer needs the opcode context to distinguish the two faults. |
| C. Caller proof | Make the local conversion require a proof that its selected fee fits. Ordinary dispatch on raw contexts would still need its own completion or a new input contract. |
| D. Modular completion | Convert modulo 2^256. A paid oversized fee can then push or halt for stack overflow where EELS raises during conversion. |

The decoded system route and admitted user route supply the fitting
source domain under each option. Their Lean caller obligations are in
EthVmCore R-EXC-2.

**Raw byte-size conversion options (Q94).** DECISIONS Q94 owns the selection.
EthVmInstructions §§2 and 7 own the handler and source correspondence.
On the authenticated reference host, successful Python `len` fits the U256
constructor. The choices below govern arbitrary Nat sizes in the raw Lean
model.

| Option | Consequence for raw calls |
|---|---|
| A. Total modular word | Keep the ordinary `Handler` and convert with `U256.ofNat` after payment. A paid frame with room at size 2^256 pushes zero. Denial and the paid full-stack contract apply at all sizes. A local fitting premise supplies the exact size law on success. |
| B. Checked conversion with an opcode site | Keep the ordinary `Handler` and add three nominal conversion sites and their exhaustive clients. An out-of-range size faults before the paid stack check. The same local fitting premise identifies the exact size result. |
| C. Proof-scoped conversion | Require a proof that the selected size fits when payment succeeds. Dispatch needs to supply the premise, including the current frame's return-data bound. The ordinary raw `Handler` would need a separate completion or a new input contract. |

**Raw PC and GAS conversion options (Q95).** DECISIONS Q95 owns the
selection. EthVmCore R-EXC-2 gives the fault and caller contracts.
The pinned source charges first, then attempts a U256 conversion of the
entry PC or paid execution balance. A paid selected value of `2^256`
raises before either a successful push or a full-stack halt.

| Option | Consequence for raw calls |
|---|---|
| A. Distinct checked sites | Use the ordinary `Handler` and the nominal sites `pc` and `gasLeft`. Both operations admit all raw denied inputs and preserve paid conversion failure before the push. |
| B. Shared checked site | Preserve the branch order using one site. The surrounding opcode or trace supplies which source operation failed. |
| C. Modular word | Use `U256.ofNat`. A frame with room pushes zero at the first oversized value. A full stack reaches its paid halt. Paid source correspondence uses the fitting premise. |
| D. Caller proof | Require a proof on the selected value. A proof conditional on payment admits the raw denied branch. Dispatch then needs the selected tariff and a fitting proof for every paid call, or a raw wrapper with its own policy. |

**Raw block access list carrier options (Q96).** DECISIONS Q96 owns the
selection. EthBlock §5 owns the layouts. All options use the guided outer
array and preserve the supplied order and duplicates.

| Option | Representation and tradeoff |
|---|---|
| A. Nested lists | Use the builder's ordered `toList` results directly. A later encoder can reuse the Q69 list model. |
| B. Nested arrays | Size and positional access are direct. The list model uses the ordered `toList` view or requires a separate traversal proof. A builder going through ordered lists must also materialize the arrays. |
| C. Packed code bytes | Use `ByteArray` from State code reads and the guided builder, with the existing RLP byte-string model. |
| D. Base byte wrapper | Use `Bytes` with its byte-list observation API. Convert at the boundary through the existing packed-buffer constructor and projection. |

The later wire correspondence must use the complete assembled Q47 domain.
Builder and hash costs remain subject to C4.

**Withdrawal trie byte dictionary activation options (Q97).** DECISIONS Q97
owns the selection, and EthBlock §5 owns the dictionary and its two laws.

| Option | Downstream effect |
|---|---|
| A. Named scoped instance | Clients can pass the name or activate it by opening the dedicated scope. |
| B. Named definition | Clients pass the dictionary or select it locally. Imports and ordinary namespace openings leave instance search unchanged. |
| C. Named global instance | Every importing client gets this interpretation for the shared optional byte type. Any other global interpretation needs priority coordination. |

All options use the same Q53 validity and encoding contract for the withdrawal
byte interpretation.

**Forward block access list RLP options (Q98).** DECISIONS Q98 owns the
selection. Every option uses the six nominal `RlpEncode` instances in EthBlock
§5 and preserves the complete ordered model.

| Option | Outer surface and tradeoff |
|---|---|
| A. Named outer model | Export `blockAccessListToRlp : BlockAccessList → RlpItem` and `blockAccessListToRlp_eq`, which identifies it with `RlpEncode.toRlp bal.toList`. A direct array fold can avoid materializing a list of input accounts. |
| B. Existing List model | Use `Rlp.encodeOf bal.toList` through the existing ordered Codec dictionary. The six nominal instances are the public additions. |
| C. Array instance | Export `instRlpEncodeBlockAccessList : RlpEncode BlockAccessList`, with method `RlpEncode.toRlp bal.toList`. Its specialized search entry also applies to `Array AccountChanges` and must be accounted for by a future generic array instance. |

Every option retains the complete assembled Q47 domain and source host
premises for standard wire correspondence. An allocation-sensitive outer route
would need a measured cost case.
**Receipt RLP options (Q99).** DECISIONS Q99 owns the selection. Each option
uses the same Receipt instance, the complete EthBlock §7 model and the same
source premises. D27 keeps the Log carrier in EthVmCore.

| Option | Scope of the embedded log model |
|---|---|
| A. Private model | Only the Receipt instance exposes the forward operation. EthBlock keeps `logItem` private. |
| B. Named public model | EthBlock also exports `logRlpModel : Vm.Core.Log → Codec.RlpItem` for explicit calls. |
| C. Nominal dictionary | EthBlock also exports `instRlpEncodeLog : Codec.RlpEncode Vm.Core.Log`. Importing the Block facade selects a Log encoding for other callers. |

**Secured mathematical state-root traversal options (Q100).** DECISIONS Q100
selects A. EthStateCommit SC4 and §7.2 own the action and source boundary.

| Option | Boundary and tradeoff |
|---|---|
| A. Ascending raw keys | Traverse the existing extensional maps in key order. Each later raw key replaces the previous leaf at a shared digest path. The four SC4 types retain their result carriers. |
| B. Source insertion order | The source's last entry wins at a shared digest path. Preserve account and per-address slot order separately, with update and lifetime laws. |
| C. Checked conflict | Report a conflict when leaves differ at a shared digest path. This requires a checked carrier or operation, diagnostic order and both preimages. |

**Header gas-limit helper options (Q103).** DECISIONS Q103 owns the disposition.
EthBlock §§5 and 7 own the selected interface and argument.

| Option | Consequence at zero factor |
|---|---|
| A. Local positivity | The caller establishes positivity before calling the Bool helper. The admitted formula follows the source. |
| B. Total Bool | A zero Nat quotient gives an empty strict interval. A caller using the ordinary rejection would report the existing gas-limit error. |
| C. Typed configuration failure | Distinguish a zero factor from the Bool rejection. This requires an error carrier and caller propagation. |

The carrier alternatives are the two selected Nat fields, the existing
`GasCosts` record or the whole `BlockConfig`. The first two are class-free.
The whole configuration also carries the precompile Monad. The chosen
`GasCosts` interface uses only the factor and minimum fields.

**Raw transaction carrier options (Q104).** DECISIONS Q104 selects Payload A
and Sequences A. EthBlock §5 gives the complete raw signatures.

| Option | Caller consequences |
|---|---|
| Payload A. `Base.Bytes` | Matches the immutable VM calldata type. A future RLP model can observe the packed buffer. |
| Payload B. `ByteArray` | Matches the raw byte RLP provider. The VM adapter would wrap the buffer as `Base.Bytes`. |
| Sequences A. `Array Access` and `Array VersionedHash` | Supports positional access and matches the VM blob hash sequence. A future RLP model can use the full ordered list views. |
| Sequences B. `List Access` and `List VersionedHash` | Uses the ordered RLP list provider directly. The VM blob hash handoff would convert the list to an array. |

`BlockTx.typed` keeps its independently specified `ByteArray` payload under
all four options.

**Effective gas-price options (Q106).** DECISIONS Q106 owns the choice.
The source helper takes a decoded transaction and base fee. The complete
block error also needs the actual transaction index from the caller.

| Option | Interface and caller obligation |
|---|---|
| A. Local price error | The pure helper returns `Except EffectiveGasPriceError Nat`. The inclusion caller applies the indexed mappings in EthBlock §2.12. |
| B. Indexed block error | The pure helper also takes the actual index and returns `Except BlockError Nat`. A price-only caller still supplies an index. |

A matches the source inputs and lets a price-only consumer use the local
result. Both options preserve the two block failure forms, the payload
order and the admitted price. EthBlock §7 owns the concrete source
premises and the raw Nat law.

**Block gas-capacity options (Q110).** DECISIONS Q110 owns both choices.
Pinned EELS computes the three remaining budgets before comparing the
requests. EthVmCore §§5 and 7 give the selected interface and whole
result. The two choices are independent.

| Domain option | Effect on the helper |
|---|---|
| A. Three local proofs | The caller supplies one bound per subtraction. The helper returns the three ordinary rejection forms. |
| B. Checked raw counters | The helper admits every counter record. Three additional local errors identify the first failed subtraction before any capacity comparison. Actual guest fault classification would require separate evidence and disposition. |

| Policy inputs | Effect on the helper |
|---|---|
| A. GasCosts and a selected U64 blob maximum | The caller passes `cfg.gas` and the maximum. The helper selects `txMaxGasLimit` from that record. |
| B. Two selected budgets | The caller passes the selected Nat execution cap and U64 blob maximum. |

Both policy options keep the block limit in the existing environment.
B8 owns derivation of the pinned maximum. EthBlock R-CT specifies the
actual call and index attachment.

**CALL resume copied-window options (F10).** DECISIONS F10 owns the
selection. EthVmInstructions §5 owns the signature and EthVmRunner §2.6 owns
the proof handoff. For a CALL request `req`, settled child output `c.output`
and suspended parent memory, the options are:

| Option | Resume precondition | Effect on raw inputs |
|---|---|---|
| A. Prove the copied prefix | For `n = min req.outSize.toNat c.output.size`, `n = 0` or `req.outOffset.toNat + n ≤ parent.memory.size`. | Admits a requested window that exceeds memory when the copied prefix fits. |
| B. Prove the full requested window | `req.outSize.toNat = 0` or `req.outOffset.toNat + req.outSize.toNat ≤ parent.memory.size`. | Rejects a raw input whose requested window exceeds memory even when the copied prefix fits. |
| C. Keep the old arity and clip again | No proof; clip the copy to the available memory. | Defines a shorter copy when even the prefix does not fit, which the source never performs. |

All three agree when the full requested window fits. The CALL-family
wrappers expand memory over a nonempty requested window before suspension,
and a child cannot shrink parent memory. EELS
`vm/instructions/system.py:490–496,562,616–622,677,802–808,858,905–911,961`
at the pin performs the expansion and `:443–462` the copy.

**Non-top child settlement options (F11).** DECISIONS F11 adopts option B.
EthVmRunner §7 owns the producer and continuation contracts.

| Option | Boundary and proof obligation |
|---|---|
| A. Check the raw result | Check `ChildSettled` after execution. A new checked internal error would require a payload and an unreachability proof. |
| B. Carry the settlement proof | Return `{r : FrameResult // ChildSettled r.frame r.error.isSome}` from the internal non-top route. Prove settlement at the producer and feed that proof to the existing continuation adapter. |

The bound on returned child potential and strict iteration progress require
their own proofs.

**Block access list gas-limit price options (Q101).** DECISIONS Q101 owns
the selection. EthBlock §5 owns the signature. B8 owns schedule placement.

| Option | Input and result at zero |
|---|---|
| A. Positive price | Pass the selected Nat price with a proof of positivity. The caller supplies the proof. An exceeded-limit error carries the item count and quotient. |
| B. Checked division | Pass the selected Nat price and return a distinct failure at zero after counting. A guest classification would need a separate decision. |
| C. Product threshold | Compare the product of the item count and selected price with the gas limit. Return the quotient in an exceeded-limit error. At zero the product test accepts every list. |

All three options give the same complete result at positive prices.
An implementation of the product test would need a cost comparison
for multiplication at arbitrary sizes.

**EXTCODESIZE raw code size options (Q107).** DECISIONS Q107 owns the
selection. Each option retains the one pop, entry warmth and payment
order, and the two paid reads of EthVmInstructions §2. Successful
source comparison uses its local fitting-length premise under A and B.

| Option | Consequence for the raw handler |
|---|---|
| A. Total modular word | Apply Q94's `U256.ofNat` to the complete returned raw byte count. The existing handler domain admits every provider result. |
| B. Checked conversion | An oversized result raises a new conversion fault after both reads. The raw handler would need a new fault site and callers for it. |
| C. Proof-carrying provider answer | Require a fitting-length certificate on returned bytes through the provider contract or a certified adapter. The certificate covers overlay and provider results. |

**CALL child staticness options (Q108).** DECISIONS Q108 owns the
selection. Both options use the same local depth premise and inherit
the complete environments and F8 policy. EthVmInstructions §7 gives
the selected constructor's complete equation.

| Option | Consequence for an admitted raw call request |
|---|---|
| A. Combine in the child constructor | Store the opcode's own flag. The child combines it with the parent flag. A false raw flag under a static parent yields a static child. |
| B. Combine in the producer | Store the final flag. The child uses the supplied flag. Actual producers must combine both inputs for source agreement. |

**NUMBER and GASLIMIT raw conversion options (Q109).** DECISIONS Q109
owns the selection. Both options retain the independent block fields,
prices, paid checked conversion before the push and local guest bounds
in EthVmCore R-EXC-2.

| Option | Raw conversion fault |
|---|---|
| A. Distinct sites | Use `OverflowSite.blockNumber` for NUMBER and `OverflowSite.blockGasLimit` for GASLIMIT. The fault value identifies the reached conversion. |
| B. Shared site | Use `OverflowSite.blockContext` for either failure. A client that needs the reached conversion also needs the opcode or equivalent context. |

A paid full stack with a selected value of `2^256` reaches the
conversion fault under either option. The stack check occurs only
after a fitting conversion.

**R25 raw incorporation order options (Q120).** DECISIONS Q120 owns the
selection. EthState §7.5 gives the precise replay rule. Both options merge
every actual effect key and target the same mathematical value law.

| Option | Raw order and proof boundary |
|---|---|
| A. Replay recorded order | Reuse eligible old indexes and record live incoming occurrences. Retain untouched slot metadata. Complete extraction uses local validity of reused indexes that receive an edit. Complete enumeration needs coverage of the actual keys. |
| B. Complete and rebuild | Append each side's missing actual keys in ascending key order, merge the completed lists and build dense indexes. Complete enumeration holds for every raw effect map. Rebuilding can visit retained indexes and change their original metadata. |

For an old patch with keys `{2,5}` and recorded order `[5]`, adding
recorded key `7` gives `[5,7]` under A and `[5,2,7]` under B. The
three resulting slot values agree. Source first-write chronology needs
the appropriate history under either option. Q105's structural clauses
and F7 have their own proof obligations.

**Authorization meter options (F12).** DECISIONS F12 owns the selected
form. EthVmRunner §§2.2, 2.3, 5 and 7 give its ordered action and proof
boundary. The existing top-level rollback law applies in all three.

| Form | Direct producer and commit proof |
|---|---|
| A. Bound the producer input | Require the reservoir bound for every authorization call. The successful result carries its unconditional bound. |
| B. Return the conditional proof | Admit raw input meters. The successful result proves that a bounded input gives a bounded output. The wrapper supplies the entry proof at commit. |
| C. Raw result and observation law | Return the raw meter. Use a private certified action on bounded inputs and compare the complete Lean base actions under `LawfulMonad`. |

The shared wrapper domain uses an entry bound only on nonempty
authorization input. Normal EELS asserts the final bound at commit,
so this entry domain excludes some raw inputs that EELS repairs or
halts on before the assertion. R-TOP-1 constructs the bound required
by the wrapper. Q121 owns the separate creation assertion boundary.

**Preparation-halt paid-write set options (Q137).** DECISIONS Q137 owns
the selection. EthVmRunner R-TOP-2 and R-TOP-3 own the checked return rule.
The options concern only the extra pair component on a typed preparation halt.

| Option | Returned paid-write component |
|---|---|
| A. Return the entry set | Keep the planned pair and return the exact input set. Compare the pinned preparation-halt outcome through the caller projection. |
| B. Return the reached set | Keep the planned pair and retain each membership reached before the halt. This supports a raw comparison with the source alias and needs a producer that carries the reached set on failure. |
| C. Return no set on this route | Make the component absent, which changes the planned checked type and its callers. |

A later preparation charge can fail after a successful account-write
charge inserts an authority. Restoring State leaves that separate set
unchanged. The set's only reader is `set_delegation` (`eoa_delegation.py:298`),
so no pinned caller inspects it after `process_top_level` on any route.
Option A therefore preserves the intended outcome projection without
requiring raw alias equality. None of the options moves projection ahead
of the actual authorization fold or changes the set returned on successful
preparation.

**Authorization creation options (Q121).** DECISIONS Q121 owns the
selection. Both options retain the F12 meter contract. An empty list
bypasses authorization in `createEvm`, including for creation.

| Form | Reached entry with the creation flag set |
|---|---|
| A. Local proof arguments | Require a call-mode proof on every direct `setDelegation` entry. Require it on `createEvm` and `processTopLevelChecked` only when the list is nonempty. |
| B. Ordered outer fault | Keep the three signatures. `setDelegation` checks the flag first and raises `VmFault.authorizationInCreation`, including on a direct entry with an empty list. |

A asks each caller to establish its domain. B adds a flag check and a
case for exhaustive fault clients. EthVmRunner §§2.3 and 7 define the
reached action and source correspondence. EthBlock §7 owns the actual
decoded caller and the generic checked routing.

**Raw projective doubling options (Q122).** DECISIONS Q122 owns the
selection. Both options retain the homogeneous coordinates and evaluate
the polynomial on each admitted triple, including zero `z`.

| Form | Callable domain and polynomial |
|---|---|
| A. General coefficient | Accept any `Weierstrass F` and compute `w = 3 * x * x + a * (z * z)`. The formula covers every coefficient with the same operation. |
| B. Zero coefficient | Require a proof `a = 0` and compute `w = 3 * x * x`. A separate operation would cover nonzero coefficients. |

A uses two more written products and one more addition on the
zero-coefficient curves. A future specialization would need a field
agreement proof and measurements. EthCurve §§5 and 7 give the selected
raw equation and the local facts for the pinned specialization.

**Raw projective addition law options (Q123).** DECISIONS Q123 owns
the selection. Both forms use the same raw branches, with the right
zero-`z` test taking precedence and finite equality delegating to
Q122 on the left triple.

| Form | Public proof interface |
|---|---|
| A. Private equation | Export the operation and use a private proof of its complete result. Consumers that need the raw branches can unfold the operation. |
| B. Complete public equation | Export the operation and one grouped raw result equation. Derive individual branch laws privately. |

EthCurve §§5 and 7 own the selected signature and equation.
EthCurveMathlib §7 proves the R4 valid-point addition equation over a
supplied field. Concrete provider handoffs and measured cost remain open.

**Raw projective normalization options (Q124).** DECISIONS Q124 owns
the selection. Both guarded forms interpret zero `z` as affine
infinity and the zero coordinate pair.

| Form | Finite normalization |
|---|---|
| A. Explicit inverse | Take a supplied `inv0 : F → F` and multiply both coordinates by the same inverse of `z`. |
| B. Two divisions | Use the supplied division instance for the separate quotients. The literal unguarded pair would also divide at zero and would need the two local zero-division identities for agreement. |

For either guarded form the raw equation pair could stay private or
be exported. The approved A exports both complete laws. EthCurve §§5
and 7 own their exact types and the reference caller's local named
zero dictionary.

**Transaction and receipt trie-value options (Q125).** DECISIONS Q125
owns the selection. Both forms use legacy RLP and preserve typed bytes.
The planned dense-array caller stores those final bytes.

| Form | Scope |
|---|---|
| A. Two named optional dictionaries | Each dictionary states the complete byte interpretation and its preparation validity. A raw trie consumer selects the dictionary explicitly or locally. A dense caller uses its encoder. |
| B. Two pure wire helpers | Each helper returns the complete envelope bytes. A raw trie consumer supplies the corresponding optional interpretation and preparation domain separately. |

EthBlock §§5 and 7 own the selected dictionary and law types and the
preservation requirement at the existing transaction hash entry.

**Quadratic multiplication options (Q126).** DECISIONS Q126 owns
the selection. Both formulas use the stored real and imaginary
coordinates and the supplied quadratic coefficient.

| Form | Scope |
|---|---|
| A. Direct coefficient products | Use base addition and multiplication. The imaginary coefficient adds the two ordered cross products. |
| B. Karatsuba cross term | Also use base subtraction. Obtain the imaginary coefficient by subtracting the two same-position products from the product of the two sums. |

Including the beta product, A uses five multiplications and two
additions. B shares its repeated products and uses four multiplications,
three additions and two subtractions. Their raw
interpretations can differ with arbitrary supplied operations.
Replacement for a provider requires a proof of the complete pair
and its cost checks. EthField owns the selected raw equation.

**Natural scalar multiplication law options (Q127).** DECISIONS Q127
owns the selection. Both forms use the full natural scalar and begin
with the same zero, one and halving branches.

| Form | Public proof interface |
|---|---|
| A. Complete raw recurrence | Export one equality for the entire projective triple. A replacement must preserve this result for every supplied triple and scalar. |
| B. Private raw recurrence | Keep the exact recurrence as an implementation proof. Permit different representatives when the replacement proves the R5 affine result and meets its callers’ contracts. |

EthCurve §§5 and 7 own the selected signature and equation.
EthCurveMathlib §7 proves the R5 valid-point group equation and the R6
equivalence to annihilation over a supplied field. Concrete provider
handoffs, subgroup orders, adapters, resource adequacy and measured cost
remain open.

**Raw MSIZE conversion options (Q130).** DECISIONS Q130 owns the
selection. EthVmInstructions §§2 and 7 own the handler and the local
source boundary. The pinned source charges before it constructs the
word from the bytearray length and attempts the stack push.

| Option | Consequence for raw calls |
|---|---|
| M1. Total modular word | Keep the ordinary handler. After payment, convert the memory size with `U256.ofNat`. At size `2^256`, a frame with room pushes zero and a full stack gives the paid stack-overflow result. |
| M2. Total checked conversion | Keep the ordinary handler and report a distinct paid conversion fault at an oversized memory length. The fault precedes the push, including on a full stack. |
| M3. Local width proof | Require a fitting memory size at entry. Dispatch must supply the proof or give raw inputs outside the proof domain a separate completion. |

All three give the same result at fitting sizes. The successful length
of the source bytearray fits U256 on the authenticated reference host.
The raw Lean memory model also admits sizes at and above the word bound.

**SELFDESTRUCT execution-charge seed options (Q131).** DECISIONS Q131 owns the
selection. Both options use the opcode base and selected access price for the
early affordability check. After the beneficiary access and creation test,
a creating sweep uses the configured account-write charge at the final
execution payment. The state charge follows execution payment.

| Option | Ordinary final execution payment | Source-agreement premise |
|---|---|---|
| A. Configured ZERO | Base and access price plus `ctx.config.costs.zero` | The reached source seed equals the configured value. |
| B. Literal zero | Base and access price | The reached source seed equals zero. |

Both options give the same result at the pinned Amsterdam ZERO. EthVmInstructions
§§2.7 and 7 own the raw handler rule and local laws. Creation state-price ownership
is specified separately.

**Shared state-gas price options (Q132).** DECISIONS Q132 owns the
selection. All forms use the same Amsterdam products.

| Form | Raw scope and source comparison |
|---|---|
| A. Core observers | Keep the four stored inputs and export three products with their value equations. A reached product agrees with Python when it matches the effective amount bound on the source class. |
| B. Independent stored amounts | Add three Nat amounts to the record and extend its constructor and extensionality laws. Fork computes the pinned amounts. Raw callers can supply independently repriced amounts. |
| C. Products in each caller | Keep the four inputs and compute each product where it is used. Each consumer establishes the same reached source equality locally. |

Python binds the three products at class definition. Patching the
rate later changes code-deposit arithmetic immediately because it
reads that rate directly. The class amount read by another operation
changes when its binding is updated. EthVmCore §§5 and 7 own the
consumer-facing contract. EELS `src/ethereum/forks/amsterdam/vm/gas.py:38–59` and
`src/ethereum/forks/amsterdam/vm/interpreter.py:369–379` at the pin.

**Witness code read options (Q133).** DECISIONS Q133 owns the selection.
Both options retain EthStateWitness W5, the caller's F20 constants and the
existing B2 error. Neither changes the code database or chooses a cache policy.

| Option | Public interface | Scope |
|---|---|---|
| A. Named read | `CodeDB.getCode` (EthStateWitness §5) | Supply the pure read without waiting for the account and storage backend. |
| B. Private read | The existing `PreState.getCode` field | Keep the helper private until the actual witness provider uses it. |

**Raw BLOBBASEFEE denominator options (Q134).** DECISIONS Q134 owns the
selection. Each option charges first on its stated domain, and uses the same
Taylor quote, checked conversion and stack rules for positive denominators.

| Option | Raw zero denominator | Effect on callers |
|---|---|---|
| A. Require a positive proof | Outside the raw entry domain, even if payment would be denied. | Dispatch needs a proof at entry or a separate raw rule. |
| B. Distinct paid fault | Return `VmFault.blobBaseFeeDenominatorZero` only after successful payment. | Keep the ordinary `Handler`. A paid invalid schedule stops before quotation, conversion or stack access. |
| C. Complete the quote with zero | Attempt to push zero after payment. | Keep the ordinary `Handler`, but reach a push where the pinned raw calculation raises. |

The source calculates only after payment and divides the completed sum even
when the factor is zero. EELS `vm/instructions/environment.py:589–610`,
`vm/gas.py:957–976` and `src/ethereum/utils/numeric.py:177–208` at the pin.
EthVmCore R-EXC-2 owns the nominal fault and the caller boundary.

**Raw P-256 key interpretation options (Q128).** DECISIONS Q128 owns
the selection. Both options retain the public verification signature
and the separate P256VERIFY admission checks.

| Form | Raw key handling |
|---|---|
| A. Canonical verification boundary | Require both coordinate words to be less than the base modulus before testing the curve equation. |
| B. Field normalization | Test the literal R3 equation and use the residues as the key coordinates. Amsterdam applies its own canonical range checks before calling the verifier. |

EthCurve R3 and R11 own the selected operation, error ordering and
arithmetic scope. EthPrecompiles owns Amsterdam admission and output.

**Direct authorization recovery diagnostic options (Q129).** DECISIONS
Q129 owns the selection. Both options retain the signature, ordered input
checks and Keccak calls in EthVmRunner R-AUTH-1. The validator treats every
signature rejection according to R-AUTH-2.

| Form | Failed input check | Reached curve recovery failure |
|---|---|---|
| A. Preserve staged diagnostics | Return `.malformed`. | Forward the exact curve error. |
| B. Uniform authorization rejection | Return `.invalid`. | Return `.invalid`. |

A lets direct callers distinguish failed admission from reached curve
recovery. B gives direct callers a single tag even if the curve provider
refines its diagnostics. Both produce the same result after the validator
projects signature errors to `none`.

**MODEXP tariff options (Q135).** DECISIONS Q135 owns the selection.
EthVmCore §§5 and 7 own the record seam, EthFork R-F4 the Amsterdam values,
and EthPrecompiles §2.3 the configured quote.

| Option | Selection from `cfg.costs` | Effect on whole schedules |
|---|---|---|
| A. Group the tariff fields | Read `modexp` to select the minimum, short-width limit, short complexity, long complexity factor and exponent tail factor. | Append one five-Nat group. Migrate complete constructors, record laws and full schedule observations. |
| B. Configure the minimum only | Read a scalar `modexpMinimum`. The other coefficients and width breakpoint stay fixed. | Append one Nat and migrate the same whole-record boundaries. This cannot express independent changes to the other four values. |
| C. Preserve the fixed EELS quote | Read no tariff field. Treat this quote as a named B8/F8 exception. | Keep the old carrier and its observations. Repricing requires changing the entry or selecting a different one. |

All options agree at the pinned values. The eight-byte word conversion,
quadratic long complexity, 32-byte exponent-head read and tail breakpoint, and
one-iteration clamp are parts of the fixed formula for A and B. These choices
affect prices even though they are not configurable inputs. The short-width
limit prices base and modulus widths and does not change the exponent-head
read. The 1024-byte length ceiling is descriptor admission, not a tariff.
The options retain the public fixed-source helpers and their minimum law.

**Standalone BLS12-381 MSM pricing options (Q136).** DECISIONS Q136 owns
the selection. EthPrecompiles §§2.3, 5 and 7 own the callable boundary and
price order. The raw record and the pinned values keep their existing owners.

| Option | Standalone entry boundary | Composition consequence |
|---|---|---|
| A. Two local proofs | Take `VmConfig` and proofs of at least 128 entries in the selected curve's discount array and a positive common multiplier. Return the existing `PrecompileFn m`. | The caller supplies both proofs when it builds a closure. The other curve's array is irrelevant. No new runtime price failure or result type. |
| B. Separate checked entry | Admit every raw config and report a reached missing discount slot or zero divisor in an outer result before the usual precompile result. | The existing table would need an adapter and a policy for those outer errors. |
| C. Complete raw numeric pricing | Admit every raw config. Use the fallback for a missing slot and Lean's total natural division at zero. | Keeps the callable shape, but can turn a source configuration failure into cost-free point decoding. |

With a positive divisor, a single 129-pair quote does not need a table slot.
A closure for every admitted length must also price 128 pairs, which read
slot 127. That is why A needs the size proof at construction. A does not
require a positive price, cap the array length, strengthen Q83, or select a
table installation or MSM algorithm.

**Witness root replay entry options (Q139).** DECISIONS Q139 owns the
selection. EthStateWitness W6 and §§5 and 7 own the public target.

| Option | Replay entry | Consequence |
|---|---|---|
| A. Named root helper | Expose `STFSpec.StateWitness.computeStateRoot` and bind `PreState.stateRoot` to its partial application. | Direct clients can name the same root-only action that the provider supplies. |
| B. Provider field only | Supply the existing `PreState.stateRoot` field and keep its worker private. | Direct clients use the common provider. A standalone entry would require a separate decision. |
| C. Historical tuple | Expose the historical result if a compatibility consumer needs it. | The supported historical list is empty on success. A nonempty node result needs its own contract. |

The current EELS action returns the hash. Host witness construction has a separate
preimage collection contract. Backend representation, the first-failure adapter,
read-memo realization and replay-order agreement have their own obligations.

**Witness original-account receiver options (Q139).** DECISIONS Q139 owns
the selection. Both options retain the W3 path, the reached read tables
and the separate original-account read in W6 step 3.

| Option | Cold storage replay | Effect on the receiver |
|---|---|---|
| A. Return the account and root together | Read the original account with its decoded root. Use the empty root on successful absence. | The caller takes the root from the same action that read the account. |
| B. Read the account and look up its recorded root | Use the thin account action and then read the reached address table. | The receiver contract must relate that lookup to the table returned by the account action. |

**Witness setter diagnostic options (Q139, W9).** DECISIONS Q139 owns the
selection. EthStateWitness W9 defines the stage-specific root and preserves
the exact missing and unresolved hashes under both options.

| Option | Reached malformed setter error | Effect on consumers |
|---|---|---|
| A. Existing node item | `.malformed (.node requestedRoot)` | Keep the existing `WitnessItem` cases. The root identifies the original acquisition for that mutation replay. |
| B. Mutation-root item | `.malformed (.mutationRoot requestedRoot)` | Give the same root a separate constructor and add a case to exhaustive matches. |

**Selected Branch lookup observation options (Q140).** DECISIONS Q140 owns
the selection. EthCommit §7.0.11 owns the exact statement.

| Option | Branch boundary | Effect on the Delete proof |
|---|---|---|
| A. One selected present law | Expose the complete successful lookup result through concrete `Id` construction. | Delete can use a stable statement about the retained post-edit slot and keep its own proof private. |
| B. Broader observer | Delay the public boundary until a consumer specifies additional lookup or effect cases. | The selected case can join a later interface with its own domains and proofs. |
| C. Private Branch law | Keep all Branch observation laws private. | A tracked cross-module Delete proof needs a different proof boundary. |

The selected law leaves census, splice, encoding and witness support private.
Branch and Delete retain their existing runtime contracts.

**Witness header reader options (Q141).** DECISIONS Q141 owns the selection.
EthBlock §§5 and 7 own the public readers and raw graph laws. EthStateless
R4 and R5 own the caller sequence and the hash-constant acquisition boundary.

| Option | Reader boundary | Effect on callers |
|---|---|---|
| A. Named dictionaries | Export two named `RlpDecode` dictionaries and their full raw graph laws. | A caller selects the dictionary explicitly for the generic Codec operation. |
| B. Registered instances | Register the two typed readers and expose their full raw graph laws. | A caller gets the chosen readers through instance search after an import. |
| C. Direct raw readers | Export two raw-item functions and their full raw graph laws. | A generic wire caller supplies a local dictionary adapter. |

Each option keeps the same ordered field reads and uses the existing Codec
errors. Q47 retains the assembled wire premise. When R4 and R-VH both reach
their parent queries, each retains its supplied oracle answer even if the raw
and re-encoded preimages are equal.

**Raw payload block-hash options (Q142).** DECISIONS Q142 owns the selection.
EthStateless R7 and §7 own the raw Boolean and complete action laws. The
private implied header can use the existing total mathematical trie model.

| Option | Direct helper boundary | Effect on callers |
|---|---|---|
| A. Total equality | Compare the hash of the total implied header on every raw payload. | Source equality requires nonempty transaction wires. |
| B. Guarded equality | Return `pure false` for an empty transaction wire, otherwise run header equality. | The existing Boolean signature admits every finite raw payload. |
| C. Local proof argument | Require evidence of nonempty transaction wires before header equality. | Callers prove or separately check the property before calling. |

The preceding indexed R7 guard keeps its place. The transaction-free case
reaches header equality. Q47 and the source and host-resource premises remain
with the operations that use them.

**Checked versioned-hash ownership options (Q143).** DECISIONS Q143 owns
the selection. EthStateless R7 and §§5 and 7 own the checked result and
its consumer law.

| Option | Versioned-hash boundary | Effect on direct callers |
|---|---|---|
| A. Named check and one consumer law | Export the checked adapter as an alias of its private worker and expose the decoder-success law for actual request wires. | `VersionedHashes` keeps its import dependencies. The enclosing caller in `PayloadHeader` uses the two declarations before private block construction. |
| B. One private owner | Move the versioned check and Boolean beside block construction in `PayloadHeader`. Keep `VersionedHashes` as a compatibility import. | The qualified Boolean keeps its type. A direct `VersionedHashes` import also reaches the payload-header dependencies. |

The approved handoff preserves the order of the empty-wire and block-hash checks,
the first indexed decoder error and the distinct sequence mismatch. Constructing
the block still runs the header action before converting its transaction wires.

**Deposit receipt scan options (Q144).** DECISIONS Q144 owns the
selection. EthBlock R-RQ and §§5 and 7 own the certificate and the scan.

| Option | Scan input | Proof obligation |
|---|---|---|
| A. Certify the produced receipt bytes | Scan the dense receipts in order with an erased certificate on the actual sequence. | Show the complete stored bytes come from the ordered producer and meet Q47 on each assembled receipt. |
| B. Check raw receipt bytes | Scan any dense array and add an indexed receipt decoder error. | Choose a raw format and outcome with explicit source correspondence. Normal and optimized EELS differ on malformed bytes. |
| C. Scan the log rope | Read the chronological log rope from BlockOutput. | Prove equality with the complete receipt logs in reached contexts and validate the representation cost under D25. |

A uses the existing deposit extraction errors. A later receipt is decoded
only after the current receipt's log scan succeeds. The existing source
correspondence and R-PT producer obligations remain in EthBlock.

**Witness read diagnostic options (Q145).** DECISIONS Q145 owns the
selection. EthStateWitness W3–W4 and §7 own the projection. Both options
use the root requested for the reached acquisition, which can differ from
the hash of a malformed descendant.

| Option | Reached malformed trie error | Effect on consumers |
|---|---|---|
| A. Existing node item | `.malformed (.node requestedRoot)` | Keep the existing `WitnessItem` cases. The read contract defines what this hash identifies. |
| B. Requested-root item | `.malformed (.trieRoot requestedRoot)` | Add `WitnessItem.trieRoot (h : Hash32)`. Its constructor identifies the hash's role and adds a case to exhaustive matches. |

**Fresh witness replay acquisition diagnostic options (Q146).** DECISIONS
Q146 owns the selection. EthStateWitness W6 and §7 specify how both
fresh secured acquisitions project their raw decoder result. The storage
acquisition uses the selected storage root and the account acquisition
uses the parent state root. A malformed descendant can have a different hash.

| Option | Reached malformed acquisition | Effect on consumers |
|---|---|---|
| A. Existing node item | `.malformed (.node requestedRoot)` | Use the same diagnostic shape as the Q145 read contract and keep the existing cases. |
| B. Requested-root item | `.malformed (.trieRoot requestedRoot)` | Give the acquisition root its own constructor and add a case to exhaustive matches. |

Both choices preserve the exact missing or unresolved hash and the same
W9 outcome. This choice covers acquisition. Setter errors have their own
proof and projection obligations.

**Witness step-3 traversal comparison (F7).** DECISIONS F7 owns the
selection. EthStateWitness W8 specifies the comparison and its premises.
Both options keep the B1 write orders and the Q139 root-only entry.

| Option | Requirement for distinct complete eligible schedules | Requirement for matching schedules |
|---|---|---|
| A. Retain the previous scope | Establish complete root, failure and observation agreement before adopting an enumeration. | Compare the first reached failure and reached observations. |
| B. Scope cross-schedule agreement | On a named reached concrete `Id` domain, prove equality of the complete successful root or complete guest O4 outcome. Retain the exact eligible-address collision alternative on its proved premises. | Compare the exact first reached typed result at the corresponding stage and the ordered address-key projection after successful original W3 read-trie acquisition on matched preparation. Retain the full traces and Q55 fidelity within each Lean action. |

**Production enumeration (F7).** The comparison above applies to either
of these enumerations. DECISIONS F7 owns the selected option.

| Option | Step-3 enumeration |
|---|---|
| A. Ascending addresses | Enumerate the eligible set in the lawful address order. |
| B. Recorded order with ascending completion | Emit each eligible address at its first recorded storage occurrence, then emit the remaining eligible addresses in ascending order. |

Q145 and Q146 govern their existing acquisition stages. EthStateWitness
§10 tracks the reached comparison and setter error projection.

**Flat BN254 reference multiplication options (Q147).** DECISIONS Q147
owns the selection. EthField R4 and §7 own the reference operation and law.

| Option | Field boundary | Effect on the pairing reference |
|---|---|---|
| A. Flat operation and coefficient law | Supply the existing flat multiplication and its complete public law in `STFSpec.Field.Internal`. | The plain pairing reference can use a Field-owned product without waiting for typed degree-six and degree-twelve operations. |
| B. Typed tower first | Keep flat multiplication private while constructing typed higher extensions and their basis bridge. | The pairing reference can use the typed product once the bridge relates it to the pinned flat model. |

Q40 still fixes the public result of the pairing checks.

## 12. Not yet decided

- **O12** host-resource interpretation (DISC-001, DISC-006).
- **O2** (request-root unreachability) remains open in DECISIONS §3.
- Configured Amsterdam's fuel budget is fixed by B11. [REVIEW §7](REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) G2–G7 tracks its installation and the production proofs.
- **Compilation (future work).** A compiler from the spec to a verified assembly shape comes only after the guest assembly (evm-asm, or Pancake with autoresearch-style optimisation) has been fine-tuned and verified; veir or Lean's IR become relevant then. Nothing in the current phase depends on it. Keep abstract types behind interfaces so that implementations can refine representations locally.

- Exact module file names (they follow EELS).
- The fuzzing harness design (bug-finding only).
- Build flags (`precompileModules`, LTO).
- The diagnostic event schema (§7).
