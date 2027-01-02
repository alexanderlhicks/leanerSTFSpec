# `EthVmRunner`: message-call and create execution, child frames, precompile dispatch, termination

*Status: informal specification, draft. Selectable budget and entry-kind vocabulary, raw RunnerEnv carrier, output records, child outcome conversion, checked control carriers, F14 VM adapter, raw precompile adapter, local Q138 precompile adapter, private message selection and nested creation stages, top-level value-transfer charge, authorization fold, top-level frame preparation with the shared Q132 price, local checked preparation rollback (Q137), checked post-dispatch output projection (R-TOP-3), private top dispatch, private ordinary segment, private top message settlement, private ordinary top-message continuation, private authorization commit, reached checked opening baseline, private top-level creation stages, generic checked opening, private checked top routing, private supplied-fetch scheduling and private instruction producers supplied, with their opcodes listed in the §10 Q137 item. The raw frame and generic checked top-level entries are supplied. Date: 2026-12-31. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: interface findings F1, F3, F8, F10, F11, F12, F14, F20 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: D5, D13, D14, D17, D22, D23, D24, D26 · questions: B11/Q28, B12/Q4, B14, F11, Q6/Q20, Q82, Q83, Q91, Q92, Q94, Q108, Q121, Q129, Q130, Q137, Q138.*

Paths in `file:line` references are relative to `src/ethereum/forks/amsterdam/vm/` unless stated otherwise. "[V]" marks a claim checked by reading the pinned source; "[I]" an inference not yet checked by proof or execution. EELS `file:line` citations are at `59c1473d` except where marked and those listed in `STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0` (`tests-zkevm@v21.0.0`); verified observations are at `e1a316a0` unless marked as at `59c1473d` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthVmRunner` (root `STFSpec.Vm.Runner`, layer L4) is the only recursive part of the VM (D17). It prepares a transaction's top-level frame (EIP-7702 authorizations, warm sets, dispatch charges), runs a frame's opcode loop by repeatedly calling `EthVmInstructions.step`, executes each child call/create request as a nested frame and applies the named resume operation to the parent, settles frames on revert and exceptional halt, performs contract-code deposit, and dispatches precompiles through a **table it receives** rather than imports. It owns the termination measure and the per-frame fuel budgets, and the checked-runner side of O11: it reports spec-internal fuel exhaustion as `InternalError`, never as EVM out-of-gas. EELS counterparts: `interpreter.py` (`process_top_level`, `create_evm`, `process_call`, `process_create`) and the transaction-level half of `eoa_delegation.py`.

## 2. Requirements

### 2.1 Top level (`process_top_level`, `interpreter.py:235–321`)

- **R-TOP-1** Build the meter `(gas_left = execution_gas_grant, reservoir = baseline = state_gas_reservoir)` (`:261–265`), take a transaction-state snapshot (`:267`), and run `createEvm`.
- **R-TOP-2** If preparation raises an `ExceptionalHalt` (`AddressCollision`, or `OutOfGasError` from any preparation charge): restore the snapshot (this also **reverts the applied delegations**), `restore_state_gas_to_entry` (refills committed and uncommitted spill), `forfeit_remaining_gas`, and return `TransactionOutput` with that error, empty logs, deletions and return data, `state_gas_left` and `tx_state_gas_used` (`:268–288`). No frame is dispatched. **Entry-meter law (F12).** Because `createEvm` returns only the error, the partially charged meter is not available. The Lean version applies both operations to the **entry** meter `(executionGasGrant, R, R)` built in R-TOP-1, where both preconditions of `restoreStateGasToEntry` hold by construction. The result equals the reference's on the partially charged meter in every field, because restore-to-entry refills every spill and resets the reservoir and baseline to `R`, forfeit zeroes `gas_left`, and preparation never changes the refund counter (so it is 0, as the EELS assert requires). The unsigned refund cast at `:279` is evaluated after restore/forfeit and before state usage at `:285–287`; only its overflow alternative is excluded by the zero refund. The private ordinary composition in EthVmCore §3/§7 proves this gas handoff conditional on the local partial-meter assertions and admission; deriving those assertions from actual preparation remains open.

  **Checked paid-write result (Q137).** On this typed preparation halt,
  return `.ok (output, paidWrites)` in the checked result, with the settled
  transaction output and the exact input set. Preparation still reads the
  supplied set and applies each reached insertion. The pair choice applies
  only after the halt. It does not change restoration, read retention, gas
  settlement or either error channel.
- **R-TOP-3** Otherwise run `processCreate` if `tx_env.is_create`, else `processCall` (`:290–293`). A failed execution contributes no logs and no deletions (`:296–301`). After TransactionEnd tracing (`:303–308`), `refund_counter` is converted with `U256(...)` (`:312`), before state usage (`:318–320`). This unsigned conversion requires both `0 ≤ refundCounter` and `refundCounter < 2^256`; either violation raises `OverflowError` in EELS. The local Lean projection checks both bounds and returns the existing `VmFault.u256Overflow .refundCounter` if either check fails (EthVmCore R-EXC-2). Successful projection to the unchanged Nat output retains the unsigned range for reconstruction through existing Base laws (Q66).

  A failed top frame always reaches the projection with refund 0. On a
  revert or an exceptional halt, `process_call` calls `restore_state_gas`
  (`:456`, `:464`), which sets `refund_counter` to 0 (`gas.py:517`). The
  code-deposit halt in `process_create` also calls it (`:384`). No step
  between dispatch and the cast changes the meter (`:295–312`). Thus the
  conversion fault can occur only after a successful return. The refund
  range after a successful return and the reachability of the fault there
  remain open.

  When preparation succeeds, keep its returned set in the checked pair
  with the transaction output built after dispatch, including after a
  dispatched exceptional halt or revert (Q137).

  `Internal.projectTopLevelOutput` supplies the pure projection once
  dispatch returns. Its only proof argument states that the returned
  baseline fits the transaction's reservoir. The actual dispatcher must
  supply that bound. The projection preserves the signed state usage and
  the frame output, distinct from its last child return data. On a
  non-fitting refund it returns the existing conversion diagnostic.
  O13 classification remains open.

  The private message continuation supplies this projection for a
  selected precompile completion, including a disabled hit. It takes
  the bound on the opening baseline and transports it to that exact
  result. The ordinary handoff has no selected output.
- **R-TOP-4** `TransactionOutput` (`:86–116`) carries `gas_left`, `refund_counter`, `logs`, `accounts_to_delete`, `error`, `return_data` (= the frame's output), `state_gas_left`, `state_gas_used : Int`. System transactions (`fork.py:724–780`) use the same entry point with `execution_gas_grant = 30_000_000` and a reservoir of `16 · STORAGE_SET` [V].

### 2.2 Frame preparation (`create_evm`, `interpreter.py:133–232`)

In this order:
1. `call_data := ∅` for a creation, else `tx_env.data`; warm slots := `access_list_storage_keys`; warm addresses := ∅ (`:148–157`).
2. With nonempty authorizations, run `setDelegation`, warm the returned
   authorities and commit state gas (`:160–163`). Use its returned
   conditional certificate and the entry bound to obtain the proof for
   `commitStateGas` (F12). R-TOP-1 constructs equal entry reservoir and
   baseline. An empty list skips authorization, including for creation.
   A nonempty creation entry reaches the Q121 check in `setDelegation`
   within this same F12 entry-meter domain. A typed halt or outer fault
   during `setDelegation` stops before commit. Later call preparation
   can halt or report an outer fault after commit. R-TOP-2 handles a
   typed preparation halt.
   Failure of dispatched code retains the committed authorization charge.
3. Warm `coinbase`, **every precompile address of the table**, `origin`, the access-list addresses, and the target (`:166–170`).
4. Creation: if `¬account_deployable(target)` raise `AddressCollision`; if the **pre-state** account of the target (`get_pre_state_account`, not the current account) equals `EMPTY_ACCOUNT`, charge `NEW_ACCOUNT` state gas; code := `tx_env.data` (`:173–183`). This differs from the CREATE opcode, which tests `is_account_alive` of the current state.
5. Call: `charge_value_transfer_to_non_alive_account` (`:119–130`: `NEW_ACCOUNT` state gas iff `value > 0 ∧ ¬alive(recipient)`); then `resolve_delegated_code_address` (charges warm/cold and warms the delegate) and load the code of the resolved address (`:184–196`).
6. Build the depth-0 frame: `caller = origin`, `should_transfer_value = true`, not static, `disable_precompiles` from step 5 (`:199–232`). Copy `ctx.config := env.vm` and `ctx.systemAddress := env.systemAddress` (F8); these supplied immutable policy fields refine source module policy rather than new source Evm fields.

### 2.3 EIP-7702 authorizations (`eoa_delegation.py:112–321`)

- **R-AUTH-1** `recoverAuthority` (`:112–152` at `59c1473d`, Q129) checks
  `y_parity ∈ {0,1}`, `0 < r < N` and `0 < s ≤ N/2` in that order
  (`N = SECP256K1N`). The first failed check returns `.malformed` before
  any Keccak query (`:132–138`).

  After admission, query Keccak on `0x05 ‖ rlp([chain_id, address, nonce])`
  (`:140–149`). Encode the full `U256` chain ID and `U64` nonce from the
  authorization alongside its address. R-AUTH-2 owns chain and nonce
  validation. `SET_CODE_TX_MAGIC = 0x05`.

  Call `Secp256k1.recover r s (y_parity == 1) signingDigest` through the
  direct EthCurve dependency (D26, `:151`). Forward a recovery error's
  exact `SignatureError`. A recovered key triggers the second Keccak query on
  all 64 public-key bytes without a prefix. Return bytes `[12:32]` of
  this digest as the authority address (`:152`). Both hashes are
  `KeccakQuery` calls in `m` (D5).
- **R-AUTH-2** `validateAuthorization` (`:191–228`) checks chain
  membership (`chain_id ∈ {block chain id, 0}`), then `nonce < 2^64 − 1`,
  then recovery. Failure at any of those steps returns `none` and the
  supplied authority set. On recovery success, insert the authority into
  that set (`:216`) before reading its account and then the account's
  code by hash (`:218–219`). Check that the code is empty or a valid
  designator, then check the account nonce against `auth.nonce`.
  Rejection at either check returns `none` with the updated authority
  set. Success returns the authority with the same updated set.
- **R-AUTH-3** `setDelegation` (`:231–321`) first checks `te.isCreate`
  (Q121). If true, raise the payload-free outer fault
  `VmFault.authorizationInCreation` before any State access, signature
  recovery, hashing, warm-pool, paid-write-set or meter work. This check
  also applies on a direct entry with an empty authorization list. Normal
  Python raises `AssertionError` at `:281`; optimized Python removes the
  assertion. Source agreement for reached creation assertions uses the
  normal mode.

  In call mode, visit authorizations in order. For a valid authority, charge `NEW_ACCOUNT` state gas when the account
  leaf is absent. Charge `ACCOUNT_WRITE` (9000) execution gas when the
  authority is absent from `accounts_with_paid_writes`, then add it to
  that set. Read the authority's pre-transaction account and its code.
  For `NULL_ADDRESS`, select empty code. For a non-NULL destination,
  charge `AUTH_BASE` state gas when the authority had no pre-transaction
  designator and none was set earlier in this transaction. In that
  non-NULL branch add the authority to `delegation_set_for` and select
  `0xEF0100 ‖ address`. Write the selected code, then increment the
  nonce. A reached charge failure yields `OutOfGasError` for R-TOP-2.
  The pre-transaction reads precede the destination check.

  In call mode, apply this action and failure order on every raw meter.
  Return the recovered warmth, updated paid-write set and the
  full resulting meter on success. Its F12 proof says that an input
  reservoir bounded by its baseline gives a result with the same bound.
  An empty list or a list rejected entirely by the chain check retains
  the supplied meter and paid-write set. Other rejected authorizations can
  retain recovered warmth and reached State observations.

### 2.4 Message call (`process_call`, `interpreter.py:395–469`)

- **R-CALL-1** The depth guard `depth > 1024 → StackDepthLimitError` (`:411–412`, outside the `try`) is **unreachable**: the top frame has depth 0 and a child is only requested when `depth < 1024` (EthVmInstructions `StepResult.call` carries the proof). The Lean runner must not re-check; the `FrameCtx.depth_le` field records the bound.
- **R-CALL-2** Snapshot the transaction state (`:414`). If `should_transfer_value ∧ value ≠ 0`: `move_ether(caller → target)` and, if `caller ≠ target`, `emitTransferLog f ctx.systemAddress world.tx.block.consts.transferTopic ctx.caller ctx.currentTarget ctx.value` (EIP-7708, into this frame's logs) (`:418–431`). The address comes from the immutable context; the topic retains its F20 context path. This adds no query, guard or effect before the existing transfer.
- **R-CALL-3** If `code_address` is a key of the precompile table: run it unless `disable_precompiles`, in which case **nothing runs and the frame succeeds with empty output** (`:432–436`). Otherwise run the frame loop (§2.6).
- **R-CALL-4** Settlement (`:450–465`): on an exceptional halt, `restore_state_gas`, `forfeit_remaining_gas`, output := ∅; on `Revert`, `restore_state_gas` only (unspent `gas_left` returns to the parent); in both cases record the error and restore the snapshot (`:467–468`). After settlement a non-top frame satisfies `ChildSettled` (EthVmCore `L-SETTLE`).

### 2.5 Creation (`process_create`, `interpreter.py:324–392`)

- **R-CRE-1** Snapshot; `destroy_storage(target)`; `mark_account_created(target)` (not reverted by later rollbacks within the transaction, D23); `increment_nonce(target)`; run `processCall`.
- **R-CRE-2** On success, with `c = output`, in this order: `c[0] = 0xEF` → `InvalidContractPrefix` (EIP-3541); `|c| > MAX_CODE_SIZE (0x10000, EIP-7954)` → `OutOfGasError`; charge `6 · ceil32(|c|)/32` execution gas; charge `1530 · |c|` state gas. Any failure: restore the **outer** snapshot, `restore_state_gas`, `forfeit_remaining_gas`, output := ∅, record the error. Otherwise `set_code(target, c)`. On an unsuccessful `processCall`, restore the outer snapshot (`:390–391`).

The private stages in §7 supply nested creation preparation in R-CRE-1,
code deposit in R-CRE-2 and resumption of the held parent after deposit,
and the top-level preparation and settle-then-deposit stages.
The composed caller still has to execute and settle init and pass its
result with the reached preparation to the continuation.

### 2.6 Frame loop and children

- **R-LOOP-1** The loop calls `step` while the frame runs (`:438–446`). `.continue f'` iterates; `.stop`, `.revert`, `.halt` end the frame and go to settlement. `step` itself handles `pc ≥ |code|` and invalid opcodes (EthVmInstructions R-DSP-2).
  For the paid stack-immediate cases, use the running fetch guard and the
  related code-length bound to discharge Q91's fitting-start premise
  (EthVmInstructions §7).
- **R-LOOP-2** On `.call parent req h hs`, build the child context with
  the supplied `childCtxOfCall ctx req h` and the child frame with
  `childFrame parent req.gas req.stateGasReservoir`. The frame inherits the
  parent's warm sets. Use the strict depth proof from the request result
  and the complete context equation in EthVmInstructions §7 (F8, Q108).
  Retain or recover the proof that the full requested output window is empty
  or fits in the suspended memory. The reached instruction's quote and
  expansion establish this stronger bound. A bare `StepResult.call` or
  generic `Handler` bind does not carry it. The production integration must
  preserve it through a proof-aware internal route or recover it from
  sufficient producer provenance.
  Run the internal non-top CALL route (F11, §7), including snapshot
  restoration on child frame error (R-CALL-4). Pass the returned settlement
  proof to `FrameResult.toChildOutcome`. The requested-window proof gives
  `hw` for the actual copied prefix once the child output is known. Continue
  with `resumeAfterCall ctx.config parent req outcome hs hw` (F10; EELS
  `instructions/system.py:402–462`). The parent frame is suspended
  unchanged while the child runs. An outer `VmFault` does not enter resume.
  On `.create`, use the corresponding internal CREATE route and
  `resumeAfterCreate` (EELS `instructions/system.py:133–185`).
  The supplied CREATE and CREATE2 handlers provide the suspended frame, request,
  strict depth proof and stack-room proof (EthVmInstructions §§3 and 7). Start
  the child from that frame and the post-handler world, which already carries
  the sender nonce update. Pass the original suspension data to
  `resumeAfterCreate` after settlement.
- **R-LOOP-3 Precompile table (Q83, Q138).** Use the R-CALL-3 selection
  after message-entry preparation. On an enabled hit in the checked runner,
  invoke the selected `PrecompileFn m` once in the base monad on the actual
  input and entry meter. On `.ok reported output`, install the entry meter
  with `gasLeft := min reported.gasLeft entry.gasLeft` and keep the complete
  output bytes. State gas left and baseline, signed refund, pending spill,
  and committed spill come from the entry meter. Keep every other frame
  field, including its last child return data. Do not charge again.
  Keep the exact cause of `.halt e` and apply R-CALL-4, including restoration
  of the supplied snapshot. Keep the disabled-hit and lookup-miss behaviour
  of R-CALL-3. The table's key set is also the warm-set seed of §2.2 step 3.

  Use the reconstructed result (`CertifiedPrecompileResult`, built by the
  private `certifyResult`, §5) for the checked runner's local settlement and
  returned-potential proofs. For a non-top return, the runner supplies proofs
  that the entry committed spill is zero and that the opening potential is at
  most the child grant. Return the existing F11 carrier through `toNonTop`
  and retain the separate proof from `returned_le_grant` that the returned
  potential is at most that grant. Reconstruction adds no runtime class,
  admission check or fault. Direct `runPrecompile` still takes an arbitrary
  raw action and installs its complete reported meter on success. Q138
  specifies no reconstruction policy for an uncertified raw action.

  Under `LawfulMonad`, including `Id`, dropping the local proofs gives the
  same complete action as the R-CALL-3 route through `runPrecompile` with
  the same lift, world and snapshot (`runCertifiedPrecompile_erases`, §7).
  This is not a result observer for arbitrary monads and makes no nonlawful
  erasure or termination claim. In EELS the selected precompile charges
  execution gas on the frame's own meter (`interpreter.py:432–436`,
  EthPrecompiles §2). ECRECOVER and P256VERIFY keep their empty-output
  behaviour on invalid input (O9).

EthVmInstructions §7 supplies the mutable child frame initialization used by
R-LOOP-2. At child entry, obtain zero committed spill from that construction.
Preserve it through execution and use the internal settled result at resume
(F11, §7).

### 2.7 Termination and fuel (ARCHITECTURE §5.5; O11; REVIEW §7 G2–G7)

- **R-TERM-1** The runner is a mutual recursion `processCreate`/`processCall`/`runFrame` with the lexicographic measure `(STACK_DEPTH_LIMIT − depth, stage, frameFuel)`, stage ranks `processCreate = 2 > processCall = 1 > runFrame = 0`, via `termination_by`. Depth is in `FrameCtx`, which handlers cannot modify; only `childCtxOf*` builds a deeper context, from a proof `depth < 1024`, so the first component strictly decreases without saturating subtraction.
- **R-TERM-2** Fuel exists only in `runFrame`. Each frame receives its own budget from a `BudgetPolicy : GasMeter → Nat` applied to the frame's **entry** meter; there is no global fuel argument. One fuel unit pays for one parent iteration, including a whole child execution and the resume. Running out yields `InternalError.fuelExhausted`, carried in a layer separate from `ExceptionalHalt` and `VmFault`.
- **R-TERM-3** The generic checked entry takes an explicit `BudgetPolicy`. Configured Amsterdam passes `phiBudget m = m.phi + 1` (B11). Φ = `gas_left + state_gas_spilled + state_gas_committed_spill`.
- **R-TERM-4 Checked runner versus public function.** This library exposes `processTopLevelChecked : … → VmM m (Except InternalError (TransactionOutput × AddrSet))`, and owns `CheckedT ε m := ExceptT ε (ExceptT InternalError m)`, the checked monad the block and guest layers use (F14). There is no VM-level fallback value: `EthBlock` propagates `InternalError` to `EthStateless`, whose public `runStatelessGuest` projects it (O11). Conformance runs the checked path and reports any `InternalError` as a spec bug.

## 3. EELS source map

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `forks/amsterdam/vm/interpreter.py::TransactionOutput` | 86 | `structure TransactionOutput` | Raw carrier supplied. The local top-level paths retain the Nat refund abstraction (Q66). The actual returned refund range remains open. |
| `forks/amsterdam/vm/interpreter.py::charge_value_transfer_to_non_alive_account` | 119 | `chargeValueTransferToNonAliveAccount` | Standalone charge using the Q132 new-account price, with complete private result checks (§§4–5 and 7). |
| `forks/amsterdam/vm/interpreter.py::create_evm` | 133–232 | `createEvm` in `STFSpec/Vm/Runner/CreateEvm.lean` | Supplied preparation with typed halts inside `VmM`. Copies the supplied VM config and system address into immutable context (F8). The creation charge reads the Q132 new-account observer. §7 gives the successful `Id` baseline bound. |
| Authorization branch of `forks/amsterdam/vm/interpreter.py` and commit in `forks/amsterdam/vm/gas.py` | — | Private `prepareAuthorizedOpening` in `STFSpec/Vm/Runner/CreateEvm.lean` | EELS `forks/amsterdam/vm/interpreter.py:160–163` and `forks/amsterdam/vm/gas.py:459–490`. Supplies the authorization commit certificate before dispatch. §7 gives complete action erasure and the nonempty `createEvm` continuation equation. |
| `forks/amsterdam/vm/interpreter.py::process_top_level` | 235 | `processTopLevelChecked` | The internal `prepareTopLevel` in `STFSpec/Vm/Runner/TopPreparation.lean` supplies :261–288 and the Q137 halt pair. `Internal.projectTopLevelOutput` in `STFSpec/Vm/Runner/TopOutput.lean` supplies the projection of :295–321 with a returned baseline bound and the existing refund diagnostic. Private `prepareTopDispatch` supplies the reached preparation-to-dispatch handoff in `STFSpec/Vm/Runner/MessageDispatch.lean`. Private `processTopLevelThrough` binds the bounded preparation to the reached branches with a supplied frame executor and budget. The public checked entry selects the complete certified fetch and uses the caller's budget. Configured Block integration and trace binding remain open (§7). |
| `forks/amsterdam/vm/interpreter.py::process_create` | 324 | `processCreate` | |
| `forks/amsterdam/vm/interpreter.py::process_call` | 395 | `processCall`, `prepareMessageTransfer`, `runFrame`, `runPrecompile` | The supplied preparation covers :414–431, before dispatch. The ordinary segment below covers repeated fetches through the first frame exit or child suspension. |
| `forks/amsterdam/vm/eoa_delegation.py::SET_CODE_TX_MAGIC` | 35 | `SET_CODE_TX_MAGIC : Bytes := 0x05` | |
| `forks/amsterdam/vm/eoa_delegation.py::NULL_ADDRESS` | 39 | `NULL_ADDRESS : Address := 0` | Supplied in `STFSpec/Vm/Runner/SetDelegation.lean`. |
| `forks/amsterdam/vm/eoa_delegation.py::recover_authority` | 112 | `recoverAuthority` | Supplied in `STFSpec/Vm/Runner/RecoverAuthority.lean`. Direct `Secp256k1.recover` dependency (D26) and ordered diagnostics and query actions (Q129, R-AUTH-1). |
| `forks/amsterdam/vm/eoa_delegation.py::validate_authorization` | 191 | `validateAuthorization` | Supplied in `STFSpec/Vm/Runner/ValidateAuthorization.lean`. Recovery, authority insertion and ordered State reads follow R-AUTH-2. |
| `forks/amsterdam/vm/eoa_delegation.py::set_delegation` | 231 | `setDelegation` | Supplied in `STFSpec/Vm/Runner/SetDelegation.lean`. F12's returned implication delivers the local commit proof. The state charges read the Q132 new-account and authorization observers. §7 gives the successful `Id` reservoir bound. |

The interpreter's limits (`STACK_DEPTH_LIMIT`, `MAX_CODE_SIZE`, `MAX_INIT_CODE_SIZE`) are claimed by `EthVmCore` (`VmLimits`), and the opcode table (`instructions/__init__.py`, `Ops` with `op_implementation`) by `EthVmInstructions`; the precompile mapping (`precompiled_contracts/mapping.py`) is `EthPrecompiles`'; the runner consumes all three.

**External semantics.** `ethereum_rlp.rlp.encode` of `(U256 chain_id, Address, U64 nonce)` in `recover_authority` (EthCodec: canonical integer encoding without leading zeros); `U256(...)`/`U64` range checks (`OverflowError`); Python `set` semantics for warm sets (EthVmCore `AddrSet`). `ethereum.trace.evm_trace` events (`OpStart`, `OpEnd`, `OpException`, `PrecompileStart/End`, `EvmStop`, `TransactionEnd`) are diagnostics (ARCHITECTURE §7): they must be emitted through the event interface with the same order, but have no semantic effect.

### Supplied raw output records

`STFSpec/Vm/Runner/Output.lean`, exported by `STFSpec.Vm.Runner`, supplies exactly
§5's two records. They store independent complete fields without extra proof
fields, admission predicates, defaults, instances or authored public helper laws.

| Source / operation | Lean declaration and type | Domain, effects and ordered failures | Client / status |
|---|---|---|---|
| Project partition of `interpreter.py:395–469` at `59c1473d`; no source class | `FrameResult : Type`, constructor `Frame → Bytes → Option FrameError → FrameResult` | All complete frames, independent output bytes and optional complete errors; no effects or failures | Private exact constructor/projection, reconstruction and every isolated update client; supplied |
| `interpreter.py:86–116` at `59c1473d` | `TransactionOutput : Type`, constructor `Nat → Nat → LogRope → AddrSet → Option FrameError → Bytes → Nat → Int → TransactionOutput` | Every independent field value; raw rope shape and extensional set retained; signed state usage includes negatives; no effects or failures | Private complete construction/projection/reconstruction and all eight isolated update clients; supplied |

The source refund is U256 after the checked casts in R-TOP-2/R-TOP-3. This raw
Nat storage performs no cast or range check; actual source correspondence needs
the successful unsigned range and exact U256 reconstruction (Q66). Raw error
presence implies neither empty logs/deletions nor ChildSettled. Frame output and
frame.returnData are independent. Actual producers, wiring the supplied local
settlement producer into CALL and CREATE (F11) and
execution/fuel/resource/readiness obligations remain open.

### Supplied child outcome conversion

| Source / operation | Lean declaration and type | Domain, effects and ordered failures | Client / status |
|---|---|---|---|
| Project adapter for the incorporation assertions at `src/ethereum/forks/amsterdam/vm/__init__.py:221,226–228` and child error handling at `src/ethereum/forks/amsterdam/vm/interpreter.py:449–465` at `59c1473d` | `FrameResult.toChildOutcome (r : FrameResult) (h : ChildSettled r.frame r.error.isSome) : ChildOutcome` in `STFSpec/Vm/Runner/Output.lean`, exported by `STFSpec.Vm.Runner` | Any result with the stated proof. Pure record construction preserves the frame, output, error and supplied proof. | Supplied definition. Private `OutputCallerProofs` and `OutputControls` clients (§4). |

### Supplied non-top terminal settlement

| Source | Lean declaration | Domain, effects and ordered failures | Validation |
|---|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:450–469` and `vm/gas.py:493–517,650–663` at the pin | Internal `settleNonTop` in `STFSpec/Vm/Runner/Settlement.lean` | Consumes the caller's saved revertible state and a reached terminal frame with zero committed spill. Returns a proof of the F11 postcondition. Rules in §7. | Supplied, with `SettlementControls` (§4). Actual call and create wiring remains open. |

### Supplied private nested creation preparation

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:339–360,414–431` and `src/ethereum/forks/amsterdam/state_tracker.py:528–571,696–712,744–798` at `59c1473d` | Private `prepareCreationChild` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Use the supplied suspension and existing depth bound. Save the outer snapshot, clear storage, mark the target created and increment its nonce. Prepare the actual child frame with the existing inner snapshot and transfer action. Keep the same typed fault if a reached action fails (§7). |

### Supplied private non-top code deposit

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:361–392` and `src/ethereum/forks/amsterdam/state_tracker.py:715–738` at `59c1473d` | Private `finishCodeDeposit` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Consume a settled init result and a supplied outer snapshot. Check and pay in R-CRE-2 order. On success query the exact bytes once and give State the actual answer. Restore the supplied snapshot on ordinary failure. The action and certificate are local to the stage (§7). |

### Supplied generic checked opening

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/eoa_delegation.py:231–321` at `59c1473d` | `Internal.setDelegationWith` in `STFSpec/Vm/Runner/SetDelegation.lean` | Keep the exact authorization action and carry the reservoir and potential bounds from its actual entry. Forgetting the proofs gives the existing fold action (§7). |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:119–232,261–293,414–448` and `src/ethereum/forks/amsterdam/vm/gas.py:379–437,459–490` at `59c1473d` | `Internal.createEvmBounded` in `STFSpec/Vm/Runner/CreateEvm.lean`, `Internal.prepareTopLevelBounded` in `STFSpec/Vm/Runner/TopPreparation.lean` and private `prepareTopDispatchBounded` in `STFSpec/Vm/Runner/MessageDispatch.lean` | The reached creation frame or reached call selection carries the configuration, transaction reservoir bound and execution-potential bound. Lawful erasure preserves the complete action and the existing failure order (§7). |

### Supplied private top-level creation

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:339–358,414–431` at `59c1473d` | Private `prepareTopInit` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Save the outer snapshot, reset the target and use the reached opening to prepare the init call and save its inner snapshot. The top and child paths share the same preparation action and lawful erasure. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:361–392,450–469` and `src/ethereum/forks/amsterdam/state_tracker.py:715–738` at `59c1473d` | Private `finishTopCreation` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Settle the supplied init result with the inner snapshot, then run the top deposit. Prior init failure restores the outer snapshot. Deposit denial also restores the outer snapshot and settles the error. Installation uses the returned digest and forwards a reached typed State fault. The result retains its baseline bound. |

### Supplied private CREATE parent resume

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:361–392` and `src/ethereum/forks/amsterdam/vm/instructions/system.py:171–185,238–239,303–304` at `59c1473d` | Private `finishPreparedCreation` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Use the outer snapshot in the supplied preparation and an already settled init. Run deposit once. Pass an ordinarily returned child to `resumeAfterCreate`, preserve the reached world and retain a typed installation fault unchanged (§7). |

### Supplied raw precompile adapter

| Source / operation | Lean declaration and type | Domain, effects and ordered failures | Client / status |
|---|---|---|---|
| `interpreter.py:432–436,450–459` and `gas.py:493–517,650–663` at `59c1473d` | `runPrecompile {m} [Monad m] : PrecompileFn m → Frame → Bytes → m FrameResult` in `STFSpec/Vm/Runner/RunPrecompile.lean`, supplied through `STFSpec.Vm.Runner` for internal runner use | All supplied actions, complete frames and inputs. One literal base bind passes the input and incoming meter. Successful results install the returned meter and output. A halt settles the entry meter by restoring state gas and then forfeiting execution gas, and returns empty output with the supplied halt error. | Private `RunPrecompileControls` equations and complete frame controls (§4/§7). `processCall` owns table routing and snapshot restoration. |

### Supplied Q138 precompile adapter

| Source / operation | Lean declaration and type | Domain, effects and ordered failures | Client / status |
|---|---|---|---|
| `vm/interpreter.py:432–436,450–459,467–468` at `59c1473d` and Q138 | `Internal.runCertifiedPrecompile` in `STFSpec/Vm/Runner/RunCertifiedPrecompile.lean` (§5) | A supplied table hit, reached frame, input and saved snapshot with `Monad`. Invoke the selected base action once. Reconstruct the success meter as in R-LOOP-3. On halt preserve the cause, settle gas and restore the supplied snapshot through `liftState`. The restore is in the continuation after the selected base action. | Supplied local action and whole-action erasure under `LawfulMonad`. `RunCertifiedPrecompileControls` checks the complete result and effects (§§4 and 7). The private message selection below calls it on an enabled hit. The composed `processCall` remains open. |
| Incorporation assertions at `vm/__init__.py:221,226–228` at `59c1473d`, with F11 and Q138 | `Internal.CertifiedPrecompileResult.toNonTop` and `.returned_le_grant` | The reached local return carries the unchanged baseline and committed spill, nonincreasing potential and the failure-reset fields. Zero entry committed spill supplies the existing F11 carrier. The opening bound separately gives the returned potential bound. | Supplied local proof transport. Actual CALL return and continuation wiring remain open. |

### Supplied mathematical budget vocabulary

| Source/model | Lean declaration | Domain, effects and failures | Validation |
|---|---|---|---|
| Project mathematical policy (§5); no EELS budget function | `BudgetPolicy := GasMeter → Nat` | Every finite raw six-field Core meter; pure callback type with no class or proof premise | Private exact-signature and ordinary callback clients |
| Configured Amsterdam policy (B11, §5), consuming Core `GasMeter.phi` | `phiBudget : BudgetPolicy` | Exactly `m.phi + 1`; no meter update, query, cast, cap or failure | Private defining/positive/transport clients; signed-refund and reservoir-drain independence through public Core laws; complete finite observations |
| Project constant policy (§5); no EELS budget function | `constBudget (n : Nat) : BudgetPolicy` | Exactly `n` for every meter and every Nat, including zero; no update or failure | Private defining/callback/input-independence clients and complete finite observations |

These are the only three authored public declarations in `STFSpec.Vm.Runner.Budget`,
exported by `STFSpec.Vm.Runner`. No new public theorem is supplied. `runFrame`
uses the caller's policy at ordinary child entries. `processTopLevelChecked` also
uses that policy at the top entry. B11 selects `phiBudget` for the
configured Amsterdam caller. The configured stability target uses policies with
`∀ meter, meter.phi < budget meter` and compares the complete checked result and
reached memo. The returned world is included on success. The policy measures the
existing complete Core meter. Production installation and G2–G7 remain open.

### Supplied execution entry-kind vocabulary

| Source/model | Lean declaration | Domain, effects and failures | Validation |
|---|---|---|---|
| Project vocabulary already specified in §5; no original EELS enum or source call | `ExecKind : Type` with `frameLoop`, `call`, `create` | Exactly three nullary constructors; no parameters, effects or failures; no authored instance, default or observer | Private public-facade constructor clients, exhaustive symbolic and dependent elimination, all three match branches and all six ordered constructor inequalities |

The carrier is supplied in the Runner-owned `ExecKind` leaf and exported by the
Runner facade. Its authored public inventory is the type and three constructors;
ordinary generated inductive support is subject to the declaration policy.
No manually authored public helper or theorem is added. This supplies entry-kind
vocabulary only; it does not define `Exec` or choose its unresolved relation form.

### Supplied raw runner environment

`STFSpec/Vm/Runner/Environment.lean`, exported by `STFSpec.Vm.Runner`, supplies
exactly the existing three-field `RunnerEnv` data contract. This is a source-free
abstraction grouping Core's complete certified table and VM policy with Base's
supplied Address; it claims no new EELS operation. F8 owns the intended address
route. The carrier needs only `m : Type → Type` and `[Monad m]`; storing data
neither queries a hash nor executes an action. No default, instance, selected
policy, admission predicate or manually authored public law/factory is supplied.

| Source / operation | Lean declaration and type | Domain, effects and ordered failures | Client / status |
|---|---|---|---|
| Source-free grouping (F8) | `RunnerEnv (m : Type → Type) [Monad m] : Type` | All supplied complete table/config/address triples; storage only, no effects or failures | Private exact-type client; supplied |
| Source-free construction | `RunnerEnv.mk : PrecompileTable m → VmConfig → Address → RunnerEnv m` | Every ordered triple under Monad alone; retains whole fields, including table certificates; no validation or effects | Private constructor, complete projection and reconstruction clients; supplied |
| Source-free table projection | `RunnerEnv.precompiles : RunnerEnv m → PrecompileTable m` | Every raw environment; retains actual lookup, domain and certified actions; no execution or effects | Private complete table/update, lookup-domain and actual factorization-witness clients; supplied |
| Source-free config projection | `RunnerEnv.vm : RunnerEnv m → VmConfig` | Every raw environment; retains complete costs/stateCosts/limits, without coherence or bounds; no effects | Private complete config/update and arbitrary full-cost/zero/beyond-word limit controls; supplied |
| Source-free address projection | `RunnerEnv.systemAddress : RunnerEnv m → Address` | Every raw environment; preserves the supplied nominal address; no literal or endian conversion, effects or failures | Private complete address/update and distinct nonliteral byte-order controls; supplied |

All clients are private in
`STFSpec/Conformance/Vm/Runner/EnvironmentCallerProofs.lean` and import only the
public Runner facade. A parameterized local Id singleton supplies its actual
lookup-domain proof and successful action certificate through Core's existing
`satisfiesM_id_iff`; it is an inhabitant, not the installed Ethereum table.
The generic witness client uses the stored table's actual `meter_law`, without
observing arbitrary-monad results or strengthening Q83. The top-frame copy is
supplied below. Assembly, dispatch, transformer bridges and checked execution
remain unimplemented.

**Supplied top-level frame preparation.** `createEvm` follows §2.2. Its
nonempty authorization branch invokes the actual `setDelegation` and uses the
returned bound to commit. Creation tests the current account for deployability
and prices the pre-state account without a code read. Call preparation charges
for value transfer before delegation resolution and loads the resolved account's
code. The result retains both VM environments and the supplied policy, all six
meter fields and exact address and slot sets. Private ordinary expressions
characterize construction on successful Id results, the no-authorization branch,
initial warmth and the Q121 outer fault. The prepared frame is not dispatched.
EELS `interpreter.py:133–232` at `59c1473d`.

**Supplied checked control carriers (source-free).** These Lean-side carriers
have no corresponding EELS runtime operation; no source execution correspondence
is asserted. EELS uses a different operational termination model.

| Source | Exact declaration | Domain, effects and failure alternatives | Private facade clients / status |
|---|---|---|---|
| None (O11 control vocabulary) | `InternalError.fuelExhausted : Nat → InternalError` | Every Nat depth, retained exactly; constructor only, no operation or effects | Arbitrary depth projection; zero and beyond-word controls; supplied |
| None (D14/F14 control shape) | `CheckedResult (ε α : Type) := Except InternalError (Except ε α)` | All Type-level error/success payloads; outer internal failure, inner rejection or success; no class premise or effects | Exact alias type/unfolding and complete three-alternative reconstruction/payload clients; supplied |
| None (F14 transformer order) | `CheckedT (ε : Type) (m : Type → Type) := ExceptT ε (ExceptT InternalError m)` | All Type-level base constructors, without Monad/hash/lawful premise; `.run.run : m (Except InternalError (Except ε α))` retains the entire base action | Exact type/unfolding, arbitrary complete action preservation and local Id composition clients; supplied |

All checked-carrier clients are private in
`STFSpec/Conformance/Vm/Runner/CheckedCallerProofs.lean`, importing only the
public Runner facade. The sole constructor is `fuelExhausted`. F11 carries
the settlement proof on the internal return (§7). Caller propagation, checked
execution wiring, B11 policy installation, exhaustion unreachability and guest
projection remain open. The F14 adapter is supplied below.

**Supplied checked VM adapter (source-free; F14).** This project adapter has no
corresponding EELS function and asserts no source execution correspondence.

| Source | Exact declaration | Domain, effects and failure alternatives | Private facade clients / status |
|---|---|---|---|
| None (F14 transformer wiring) | `RunM (m : Type → Type) := ExceptT InternalError (VmM m)` in `Runner/RunChecked.lean` | All Type-level base constructors without a class premise; retains the complete VM action through `.run` | `RunCheckedCallerProofs.lean`: exact signature/unfolding and contravariant base constructor; supplied |
| None (F14 project adapter) | `runVmChecked {m : Type → Type} [Monad m] {α : Type} (action : VmM m (Except InternalError α)) (world : VmWorld m) : m (CheckedResult VmFault (α × VmWorld m))` in the same module | Every complete action, world, payload and fault; one supplied base bind followed by one pure; VM fault → `.ok (.error vf)`, internal failure → `.error i` with its world erased, success → `.ok (.ok (a, after))`. No lawful-monad, hash, WF or coherence premise | Same private client: public equation, complete Id channels/world updates, lawful effects, base failures and nonlawful map distinction; supplied, sole ordinary law `runVmChecked_eq` discharged |

### Supplied top-level value-transfer charge

`STFSpec/Vm/Runner/ChargeValueTransfer.lean`, exported by
`STFSpec.Vm.Runner`, supplies the preparation helper from §2.2.

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:119–130`, `vm/gas.py:47–58,413–436` and `state_tracker.py:174–197,413–431` in that fork | `chargeValueTransferToNonAliveAccount` (§5) | Zero skips the liveness read and preserves the complete meter and world. Nonzero value reads current account liveness. A State failure enters `VmFault.state`. A live account returns the entry meter. For a dead account, charge the selected state price using `chargeStateGas`. Both typed meter results retain the observed world. |

The dead-account branch reads `cfg.stateCosts.newAccount` (Q132).
`StateGasCosts.newAccount_eq` gives its configured byte count times the
rate. Source correspondence at that branch requires the reached Python
`StateGasCosts.NEW_ACCOUNT` binding to equal the product. The complete
`VmConfig` remains available to `createEvm`. The actual call and rollback
belong to R-TOP-1 and R-TOP-2.

### Supplied message-entry preparation

`STFSpec/Vm/Runner/MessageEntry.lean`, exported by `STFSpec.Vm.Runner`,
supplies the internal `prepareMessageTransfer` for R-CALL-2.

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:414–431` | `prepareMessageTransfer` (§5) | Snapshot the entry transaction. Transfer only when selected and nonzero. After successful transfer between distinct addresses, append the supplied-address log with the reached world's F20 topic. An existing `VmFault.state` is returned unchanged. |

### Supplied private message selection

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:432–448` | Private `dispatchPrepared` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Select by optional code address. Absence or a table miss leaves the reached frame, world and saved snapshot for ordinary execution. A disabled hit runs neither the provider nor ordinary code. Its success has empty output and no frame error. An enabled hit passes the selected action, reached frame, call bytes and saved snapshot to the Q138 precompile adapter. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:414–448` | Private `prepareAndDispatch` in the same module | Bind the actual `prepareMessageTransfer`. Its fault skips selection. On success use its reached frame and world and keep its entry snapshot. This is the local selection, not the loop or composed `processCall`. |
| `vm/interpreter.py:414–448,450–468` and `vm/__init__.py:221,226–228` at the pin, with F11 and Q138 | Private `prepareMeteredDispatch` and `MeteredDispatch.nonTopReady?` in the same module | Prepare and select once, retaining the reached meter's equality to the opening meter before selection. Prove complete lawful-action erasure to `prepareAndDispatch`. Only a selected completion can supply the F11 carrier and separate return-grant bound. The two opening premises and the composed caller remain open. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:295–321,432–448,450–468` and `vm/gas.py:558–591` at the pin | Private `MeteredDispatch.projectSelectedTop?` in the same module | Use the exact selected result and a proof that the opening baseline fits the supplied transaction reservoir. An ordinary handoff returns `none`. A disabled or enabled completion uses `projectTopLevelOutput` without replaying any action. A reached refund conversion fault is a selected error inside `some`. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:261–293,414–448` | Private `prepareTopDispatch` in the same module | Run checked preparation once. Return its typed halt and entry paid set, keep a successful creation handoff before creation effects, or pass the reached call context and opening frame to metered dispatch once. The result retains the successfully prepared paid set. Both actions use the reached world and propagate outer VM faults. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:261–321` at `59c1473d` | `Internal.prepareTopLevel_stateGasBaseline_le_of_success` in `STFSpec/Vm/Runner/TopPreparation.lean` and private `topDispatch_openingBound` and `reachedCallProjection` in `STFSpec/Vm/Runner/MessageDispatch.lean` | A reached `Id` opening has baseline at most the actual transaction reservoir. The selected projection uses the same successful dispatch observation and the existing refund check. |

### Supplied private ordinary segment

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:438–445` | Private `ordinarySegmentWith`, `ordinarySegment` and `ordinarySegmentCounted` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Follow the actual fetched step in one immutable context. Each continuation passes the reached frame and world to the next iteration. The first frame exit or child suspension returns its exact indexed result and reached world. The supplied fuel counts each attempted fetch, including the final one. The counted specialization returns the residual after that fetch. Zero fuel produces the F14 internal diagnostic at the current depth before any fetch. A fetched VM fault propagates through the existing VM action. |

### Supplied private top message settlement and continuation

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:450–469` and `src/ethereum/forks/amsterdam/vm/gas.py:493–517,650–663` | Private `settleTopMessage` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Use a supplied snapshot and reached ordinary `FrameResult`. Success retains the complete result and world. Revert restores the state reservoir, credits pending spill and clears the refund. Halt also forfeits the restored execution balance and clears output. Both failures retain committed spill, restore only the revertible transaction record and preserve the original error. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:295–321,414–469` | Private `continueTopMessage?` and `continueTopOrdinary` in the same module | Select only the ordinary handoff. Run the supplied checked executor once on the reached context, frame and world. Internal errors and VM faults return before settlement. With a returned frame and its baseline bound, settle against the saved pre-transfer snapshot, project the output and preserve the reached paid set. The other selections return no ordinary action. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:261–321,339–392,414–469` | Private `processTopLevelThrough` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Run bounded preparation once. Return its typed halt or use the reached ordinary, selected precompile or creation route. The supplied frame executor carries terminal baseline equality and receives the caller's budget. Use the existing settlement and checked projection with the reached snapshots and world. |

### Supplied private scheduler for a certified fetch

| Pinned EELS source | Lean declaration | Domain, effects and ordered failures |
|---|---|---|
| `src/ethereum/forks/amsterdam/vm/interpreter.py:438–448` | Private `fetchCertifiedOpcode` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Read the byte at the opening PC. At end of code return the stopped frame with empty output. At an invalid byte halt with its exact byte. A recognized opcode runs its supplied certified instruction once and transports the result, reached world and local proofs to the scheduler. |
| `src/ethereum/forks/amsterdam/vm/instructions/control_flow.py:22–42,149–171` | Private `firstOpcodeOverrides` and `overrideCertifiedInstruction` in `STFSpec/Vm/Runner/MessageDispatch.lean` | The decoded STOP action advances the PC and stops with empty output. JUMPDEST charges the selected tariff and advances only on payment. `jumpOpcodeOverrides` also selects these two opcodes. |
| `src/ethereum/forks/amsterdam/vm/instructions/control_flow.py:45–67,70–98` at `59c1473d` | Private `jumpOpcodeOverrides` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Pop the destination and, for JUMPI, the condition before charging execution gas. A missing operand or shortage retains the completed pops. A paid JUMPI with zero condition advances to the next byte. A paid taken branch checks the destination map, retaining the charged meter on invalid destination. `pushOpcodeOverrides` also selects these two opcodes. |
| `src/ethereum/forks/amsterdam/vm/instructions/stack.py:49–79` at `59c1473d` | Private `pushOpcodeOverrides` and `certifiedPush` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Bytes `0x5f`–`0x7f` select widths 0–32. Charge the corresponding tariff. Shortage keeps the entry frame. Paid overflow keeps the entry stack and PC with the charged meter. With stack space, push the big-endian word from the Q91 padded window at Nat offset `pc + 1` and advance by one plus the width. The fixed stack selector delegates these bytes to `pushOpcodeOverrides`. |
| `src/ethereum/forks/amsterdam/vm/instructions/stack.py:82–141,178–210` at `59c1473d` | Private `fixedStackOpcodeOverrides` and `certifiedFixedStack` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Bytes `0x80`–`0x8f` copy the zero-based top-relative operand. Bytes `0x90`–`0x9f` exchange the top with depth one through sixteen. Both charge before checking depth. A paid stack fault keeps the original PC and stack with the charged meter. A successful stack edit advances PC by one. The caller supplies the certified action for other recognized opcodes outside the local selectors. |
| `src/ethereum/forks/amsterdam/vm/instructions/arithmetic.py:25–229` at `59c1473d` | Private `basicArithmeticOverrides` and `certifiedBasicArithmetic` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Bytes `0x01`–`0x07` select ADD, MUL, SUB, DIV, SDIV, MOD and SMOD. Pop both words in source order before charging the selected tariff. A stack fault or shortage retains the completed pops. On payment, apply the selected word operation, push the result and advance by one byte. The first popped word is the left operand. Division or remainder by zero yields zero. SDIV truncates toward zero and wraps the signed minimum divided by −1. SMOD uses the dividend sign. Other bytes retain the existing selection path. |
| `src/ethereum/forks/amsterdam/vm/instructions/arithmetic.py:232–291` at `59c1473d` | Private `modularArithmeticOverrides` and `certifiedModularArithmetic` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Bytes `0x08` and `0x09` select ADDMOD and MULMOD. Pop three words before charging the selected tariff. Use the third word as modulus, returning zero when it is zero. Reduce the unbounded sum or product by the modulus before the push. On success advance the PC by one. |
| `src/ethereum/forks/amsterdam/vm/instructions/arithmetic.py:294–328,331–371` at `59c1473d` | Private `expSignextendOverrides`, `certifiedExp` and `certifiedBasicArithmetic` in `STFSpec/Vm/Runner/MessageDispatch.lean` | EXP pops the base and exponent before charging the configured base price plus the configured per-byte price times the reached exponent byte width. SIGNEXTEND pops the byte index and word before its fixed charge. Both retain completed pops on failure and advance the PC by one on a successful push. |
| `src/ethereum/forks/amsterdam/vm/instructions/comparison.py:21–177` at `59c1473d` | Private `wordComparisonOverrides` and `certifyWordComparison` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Bytes `0x10`–`0x15` select unsigned and signed comparisons, equality and ISZERO. Pop the selected operands before payment, using the first popped word on the left. Push the Boolean as a word after payment, then advance PC by one. |
| `src/ethereum/forks/amsterdam/vm/instructions/bitwise.py:21–274` at `59c1473d` | Private `wordComparisonOverrides` and `certifyWordComparison` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Bytes `0x16`–`0x1e` select AND, OR, XOR, NOT, BYTE, SHL, SHR, SAR and CLZ. Pop before payment and retain completed pops on failure. The first operand supplies the index or count for BYTE and shifts. A paid push precedes PC advance. |
| `src/ethereum/forks/amsterdam/vm/instructions/stack.py:26–46` at `59c1473d` | Private `stackTailOverrides` and `certifyPop` in `STFSpec/Vm/Runner/MessageDispatch.lean` | POP checks for an empty stack, pops one word and then charges. Shortage keeps the completed pop and the original meter and PC. Success advances the PC by one. |
| `src/ethereum/forks/amsterdam/vm/instructions/stack.py:213–242,245–278,281–314` at `59c1473d` | Private `stackTailOverrides` and `certifyImmediateStack` in `STFSpec/Vm/Runner/MessageDispatch.lean` | DUPN, SWAPN and EXCHANGE charge before reading the one-byte padded window at the exact Nat offset (Q91). A rejected immediate precedes any depth or capacity failure. DUPN copies the decoded word with room for one more and SWAPN and EXCHANGE exchange the selected existing words (Q82). Success advances the PC by two. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:35–55,89–110,113–133,136–156` at `59c1473d` | Private `contextWordOverrides` and `certifyContextWord` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Select ADDRESS, ORIGIN, CALLER and CALLVALUE. Charge before checking stack capacity. Push the exact target, transaction origin, caller or frame value and advance the PC by one on success. |
| `src/ethereum/forks/amsterdam/vm/instructions/block.py:71–102,105–136,172–202,238–265,268–298` at `59c1473d` | The same private context word producers | Select COINBASE, TIMESTAMP, PREVRANDAO, CHAINID and SLOTNUM. Use the existing unsigned widening and big-endian conversions in the EthVmInstructions context word contracts. Paid overflow retains the debit and leaves the stack and PC at entry. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:58–86` at `59c1473d` | Private `balanceOverrides` and `certifyBalance` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Select BALANCE, pop and mask the address, record cold warmth before charging, and read the defaulted account after payment. A successful read pushes its balance and advances the PC by one. |
| `src/ethereum/forks/amsterdam/vm/instructions/system.py:307–337,987–1016` at `59c1473d` | Private `terminalMemoryOverrides` and `certifyTerminalMemory` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Select RETURN and REVERT, pop offset then length, price the original memory and charge before expansion. A paid result carries the admitted window as terminal output. Q92 supplies the separate RETURN and REVERT prices. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:185–205,246–266,411–431` and `src/ethereum/forks/amsterdam/vm/instructions/memory.py:119–139` at `59c1473d` | Private `sizeWordOverrides` and `certifySizeWord` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Select CALLDATASIZE, CODESIZE, RETURNDATASIZE and MSIZE. Charge the selected price before converting the complete Nat byte count under Q94 and Q130. A paid overflow retains the debit and the opening PC. A successful push advances the PC by one. |
| `src/ethereum/forks/amsterdam/vm/instructions/storage.py:164–186,189–216` at `59c1473d` | Private `transientStorageOverrides`, `certifyTransientLoad` and `certifyTransientStore` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Select TLOAD and TSTORE. Reject static TSTORE before popping, preserve the reached pops on denial, and access the current target’s transient storage only after payment. A successful read pushes its word. Both successful paths advance the PC by one. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:159–183,208–243` at `59c1473d` | Private `callDataOverrides`, `certifyCallDataLoad` and `certifyCallDataCopy` in `STFSpec/Vm/Runner/MessageDispatch.lean` | CALLDATALOAD pops an offset and pays before reading the 32-byte padded word. CALLDATACOPY pops destination, source and length before paying the selected base, per-word price and destination quote. A paid copy expands and writes the padded bytes. Success advances the PC by one. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:269–304,434–473` at `59c1473d` | Private `codeAndReturnCopyOverrides`, `certifyCodeCopy` and `certifyReturnDataCopy` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Both copy instructions pop destination, source and length in order and pay before writing memory. CODECOPY reads padded executing-code bytes. RETURNDATACOPY checks the natural sum of source offset and length after payment. A failed bounds check retains the reached stack and paid meter with the opening memory and PC. |
| `src/ethereum/forks/amsterdam/vm/instructions/block.py:22–68` at `59c1473d` | Private `ancestorAndBlobOverrides` and `certifyBlockHash` in `STFSpec/Vm/Runner/MessageDispatch.lean` | BLOCKHASH pops and pays before selecting the ancestor. An out-of-window height pushes zero. A missing in-window hash returns the existing fault. A found hash records the actual R27 age and pushes the big-endian word. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:562–586` at `59c1473d` | Private `ancestorAndBlobOverrides` and `certifyBlobHash` in the same module | BLOBHASH pops and pays before comparing the full index. An in-range index pushes the selected versioned hash. An out-of-range index pushes zero. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:476–510,513–536` at `59c1473d` | Private `accountWordsOverrides`, `certifySelfBalance` and `certifyExtHash` in the same module | SELFBALANCE pays before reading the current target. EXTCODEHASH pops and masks the address, adds cold warmth before charging and reads the defaulted account after payment. Account read faults propagate at the reached read. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:330–361` and `src/ethereum/forks/amsterdam/state_tracker.py:174–259` at `59c1473d` | Private `externalCodeOverrides` and `certifyExternalSize` in the same module | EXTCODESIZE pops and masks the address, adds cold warmth before charging and includes the extra warm code-read price. After payment it reads the defaulted account and its raw code in that order. Either State fault propagates at its read. The successful push uses the full raw code length, including a returned designator's length. |
| `src/ethereum/forks/amsterdam/vm/instructions/storage.py:37–65` at `59c1473d` | Private `sloadOverrides` and `sloadCertifiedLoad` in `STFSpec/Vm/Runner/MessageDispatch.lean` | SLOAD pops the slot word, records cold slot warmth and charges before reading current storage. A denied charge retains the completed pop and reached warmth. The paid read observes the current target and exact slot, and a successful push advances the PC by one. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:307–327,539–559,589–610` and `src/ethereum/forks/amsterdam/vm/instructions/block.py:139–169,205–235` at `59c1473d` | Private `checkedWordOverrides` and `certifyCheckedWord` in `STFSpec/Vm/Runner/MessageDispatch.lean` | GASPRICE, NUMBER, GASLIMIT, BASEFEE and BLOBBASEFEE pay before evaluating and converting the selected value. BLOBBASEFEE checks the divisor in the paid branch. Paid conversion faults precede the stack capacity check. |
| `src/ethereum/forks/amsterdam/vm/instructions/control_flow.py:101–122,125–146` at `59c1473d` | The same private checked word producers | PC converts the opening PC after payment. GAS converts the paid execution balance. A failed conversion uses the opcode's own site. Success pushes the full word before advancing PC. |
| `src/ethereum/forks/amsterdam/vm/instructions/memory.py:142–175` at `59c1473d` | Private `mcopyOverrides` and `certifyMcopy` in the same module | MCOPY pops destination, source and length, quotes both windows and pays before expansion. The paid copy takes its source from the expanded memory snapshot. |
| `src/ethereum/forks/amsterdam/vm/instructions/keccak.py:26–62` at `59c1473d` | Private `keccakOverrides` and `certifyKeccak` in the same module | KECCAK pops offset and length, pays, expands and reads the exact memory window. The single query supplies the digest word. The action pushes that word before advancing PC. |
| `src/ethereum/forks/amsterdam/vm/instructions/storage.py:68–161` and `src/ethereum/forks/amsterdam/state_tracker.py:457–481` at `59c1473d` | Private `sstoreOverrides` in `STFSpec/Vm/Runner/MessageDispatch.lean` | SSTORE checks static mode, pops the slot and value, and checks the sentry before warming the slot and reading storage. The certificate records the opening baseline and committed spill. Erasure gives the raw reads, refund and credit changes. The write guard and write follow both debits. |
| `src/ethereum/forks/amsterdam/vm/instructions/memory.py:26–54,57–86,89–116` at `59c1473d` | Private `memoryWordOverrides` and `certifyMemoryWord` in the same module | MLOAD, MSTORE and MSTORE8 keep the reached stack after a failed payment. A paid load uses the exact expanded window. Paid stores write 32 bytes or the low byte, respectively. Success advances the PC. |
| `src/ethereum/forks/amsterdam/vm/instructions/system.py:706–778` at `59c1473d` | Private `selfdestructOverrides` and `certifySelfdestruct` in the same module | SELFDESTRUCT checks static mode and the stack before the state-independent gas check. The reached liveness and origin reads determine the creation charge. The sweep follows both debits and carries the resulting log and deletion registration. |
| `src/ethereum/forks/amsterdam/vm/instructions/log.py:28–86` at `59c1473d` | Private `logOverrides`, `certifyLog` and `logFetch` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Select the five topic counts. Attach the opening baseline and committed-spill proof to each reached continuation or halt. Erasure preserves the complete LOG action. |
| `src/ethereum/forks/amsterdam/vm/instructions/environment.py:364–408` at `59c1473d` | Private `extcodecopyOverrides`, `certifyExtcodecopy` and `extcodecopyFetch` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Add byte `0x3c` to the certified selection. Preserve the opening baseline and committed spill on a reached continuation or halt. Erasure preserves the complete selected action. |
| `src/ethereum/forks/amsterdam/vm/instructions/system.py:369–441,465–704,781–984` at `59c1473d` | Private `callFamilyOverrides`, `certifyCallFamily` and `callFamilyFetch` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Select CALL, CALLCODE, DELEGATECALL and STATICCALL. Preserve the opening baseline and committed spill on a reached continuation, halt or suspension. A suspension carries its output-window proof. Erasure preserves the complete selected action. |
| `src/ethereum/forks/amsterdam/vm/instructions/system.py:59–171,188–239,242–304` and `vm/gas.py:54–56` at `59c1473d` | Internal `createWithCoordinates` in `STFSpec/Vm/Instructions/Create.lean` and private `creationFamilyOverrides` and `completeCertifiedFetch` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Add CREATE and CREATE2 with their opening settlement coordinates. The complete private fetch covers all 153 recognized opcodes. Erasure preserves the complete step action, including provider effects, reached failures and the end-of-code fetch. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:339–392,414–469` and `src/ethereum/forks/amsterdam/vm/instructions/system.py:133–185,402–462` | Private `runExplicitBudgetFrame`, `runExplicitBudgetCall` and `runExplicitBudgetCreation` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Run a supplied certified fetch with an explicit budget. A continuing frame and a resumed parent use the remaining parent fuel. The reached ordinary child fetch starts with a fresh budget from its entry meter. CALL uses the selected precompile result or ordinary message settlement. CREATE uses the prepared init frame, inner settlement and outer deposit or rollback before parent resume. The fetch certifies preservation of baseline and committed spill and provides the reached CALL copied-window proof. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:438–448` for the starting frame, with `src/ethereum/forks/amsterdam/vm/interpreter.py:339–392,414–469` and `src/ethereum/forks/amsterdam/vm/instructions/system.py:133–185,402–462` for reached children, at `59c1473d` | `runFrame` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Select the complete opcode fetch and run the recursive frame scheduler. The explicit `fuel` pays for the starting frame and the supplied `BudgetPolicy` is applied to reached ordinary children. Return the terminal frame, output and error through `RunM` (§§4 and 7). |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:261–321,339–392,414–469` | Private `explicitBudgetTopExecution` and `explicitBudgetTop` in the same module | Supply frame execution to the checked top router. Calculate its first budget from the reached opening meter and forward its terminal baseline equality to the projector. The checked router retains its existing preparation, settlement and failure routing. |
| `src/ethereum/forks/amsterdam/vm/interpreter.py:261–321,339–392,414–469` at `59c1473d` | `processTopLevelChecked` in `STFSpec/Vm/Runner/MessageDispatch.lean` | Use the complete certified fetch with an explicit policy, through the existing checked top router. Keep the typed preparation halt, reached paid set, terminal baseline proof and the existing VM-fault and internal-error channels. |

## 4. Tests

- **Checked top-level budget.** `BudgetCallerProofs.lean` checks the public Runner
  signature with a supplied policy and rejects a call that omits it. The checked
  router and certified fetch use the same local tests as the supplied scheduler.

- **Raw frame entry.** Out-of-tree controls execute the public Runner facade. They
  check zero fuel, end of code, STOP, an invalid byte, paid and denied JUMPDEST,
  the exact KECCAK query and the ordinary child and precompile branches. Six
  controls compare the reached frame at pinned Amsterdam prices with both EELS
  interpreter modes, before call-level failure settlement. Other controls
  distinguish parent fuel, ordinary child fuel and precompile execution under
  a supplied schedule. The repository does not commit these controls. EELS
  `src/ethereum/forks/amsterdam/vm/interpreter.py:438–448` for the starting
  frame, with `src/ethereum/forks/amsterdam/vm/interpreter.py:339–392,414–469`
  and `src/ethereum/forks/amsterdam/vm/instructions/system.py:133–185,402–462`
  for reached children, at `59c1473d`.

- **Certified fetch adapter.** Same-file controls exercise end of code, an
  invalid byte and a selected opcode. They check the terminal output and meter,
  the exact invalid byte and the producer trace. End of code and the invalid
  byte have an empty producer trace. The selected opcode records one call.

- **STOP and JUMPDEST producers.** Same-file controls compare explicit STOP with
  end of code, paid and denied JUMPDEST, the exact invalid byte and one decoded
  opcode handled by the supplied producer. They compare the six meter fields
  in the fallback trace and preserve its typed VM fault. Explicit-budget
  controls run JUMPDEST followed by STOP and check exhaustion both before any
  fetch and after the first instruction consumes the available fuel.

- **JUMP and JUMPI producers.** Same-file controls run the public raw step and
  the certified fetch for both opcodes. They compare the frame observations,
  world observations and outer state for underflow, shortage, invalid
  destination, zero-condition fallthrough and taken valid destination. A
  PUSH data byte containing JUMPDEST is invalid as a destination. The
  delegated success and typed fault each record one caller action.

- **PUSH0–PUSH32 producers.** Same-file controls exercise all 33 widths.
  They check PUSH0 with a following byte, right padding for each nonzero
  width, a nonzero PC with an existing operand, and a raw Nat PC above
  the U256 range. Full-stack cases exercise gas shortage and paid
  overflow at both width extremes. Controls check the frame observations,
  world observations and outer state. An inherited JUMP and delegated
  success and fault exercise selection outside the PUSH range.

- **Fixed DUP and SWAP producers.** Same-file controls exercise all 32 bytes
  and the exact stack order at a nonzero PC. They cover denied payment and
  paid underflow in both families, paid full-stack DUP overflow and
  successful full-stack SWAP. Controls compare the frame observations with
  all meter fields, selected world fields and outer state. An inherited PUSH
  and delegated success and fault exercise selection outside the fixed stack
  range.

- **Binary arithmetic producers.** Same-file controls check both pop failures,
  a shortage after the pops, exact payment, word wraparound, SUB operand order
  and a full opening stack. Quotient and remainder controls exercise zero
  divisors, signed operand order and signed minimum overflow. The controls
  compare the stack, PC, meter, selected world fields and outer state. An
  inherited DUP and delegated success and fault exercise selection outside
  these seven bytes.

- **ADDMOD and MULMOD producers.** Same-file controls cover each missing
  operand, shortage after three pops, exact payment, zero modulus and values
  that would overflow a 256-bit intermediate. They compare frame observations,
  selected world fields and complete outer state. The erasure theorem compares
  the complete raw result and reached world.

- **EXP and SIGNEXTEND producers.** Same-file controls exercise partial pops,
  a denied debit after both pops, the exact exponent byte boundaries and
  SIGNEXTEND byte indices at and above the word width. They compare frame
  observations, selected world fields and complete outer state. Supplied
  tariffs and earlier opcode overrides have separate controls.

- **Comparison and bitwise producers.** Same-file controls exercise all
  fifteen bytes with different configured tariffs. They cover partial
  pops, denied payment, oversize byte and shift counts, signed ordering
  and right shift, CLZ on zero and the full-stack unary path. The controls
  compare frame observations, selected world fields and complete outer state.

- **POP and immediate stack producers.** Same-file controls exercise a
  nonzero PC, absent and forbidden immediates, depth and capacity bounds,
  and the pop or debit retained at failure. Direct handler controls exercise
  exact Nat offsets beyond the U256 range. The fetch checks compare frame
  observations, selected world fields and complete outer state, including
  earlier selectors and delegated success and faults.

- **Context word producers.** Same-file controls compare the complete
  reached frame at a nonzero PC, including all six meter coordinates. They
  cover distinct words and raw prices, zero words, the last free stack slot,
  paid overflow and gas denial on a full stack. Fetch observations compare
  selected world fields and complete outer state. Delegation controls cover
  NUMBER and GASLIMIT leaving the private selection.

- **BALANCE producer.** Same-file controls cover entry underflow, warm and
  cold gas denial, the masked address, exact payment, and a full opening
  stack. They compare the reached frame, read sets, overlay balances and
  outer callback trace. Additional cases cover overlay tombstones, witness
  absence and the precise missing-root payload returned by the provider.

- **RETURN and REVERT producers.** Same-file controls cover both pop
  failures, exact payment for a cross-word read, an empty window at the
  maximum offset with the two Q92 prices, and a denied nonempty window
  whose endpoint exceeds U256. They compare the frame, terminal output,
  selected world observations and outer StateM state.

- **Byte-size word producers.** Same-file controls cover the four selected
  byte counts, distinct supplied prices, empty input, exact payment, the last
  free stack slot, paid overflow and gas denial on a full stack. They compare
  the reached frame and six meter fields, selected world observations and the
  full outer cache. A separate control retains the delegated success and
  typed fault on a miss.

- **Transient storage producers.** Same-file controls check static TSTORE,
  underflow and payment precedence, exact charge, the full slot key, a
  missing read and zero erasure. They compare the reached frame, transient
  map, selected world observations and the complete outer StateM state.

- **Call-data producers.** Same-file controls cover padded big-endian reads,
  maximum offsets, a full opening stack, all three copy underflows, exact
  payment, denied expansion and empty windows. They compare the frame,
  memory bytes and outer cache against the existing raw handlers. An
  observer checks the reached supplied action on a miss.

- **Executing-code and return-data copy producers.** Same-file controls cover
  all three underflows, padded executing-code windows, exact return-data
  windows, maximal source offsets, zero widths at maximal offsets, distinct
  supplied prices, denied expansion, gas denial before the bounds check and a
  full opening stack. The paid out-of-bounds fault retains the reached stack,
  the paid meter and the opening memory. They compare the frame, memory bytes,
  selected world observations and outer cache for the certified fetch and the
  raw handlers. An observer checks the reached supplied action on a miss.

- **Ancestor, blob and account word producers.** Same-file controls run the
  certified and raw fetches of BLOCKHASH, BLOBHASH, SELFBALANCE, EXTCODEHASH
  and EXTCODESIZE. They cover underflow, gas denial that keeps the pop and
  the inserted warm address, zero prices and full opening stacks. BLOCKHASH
  cases cover both window edges, a missing in-window hash, a block number
  above U256 and the R27 maximum. BLOBHASH cases cover in-range, out-of-range
  and wide indices. The account cases cover absent, empty and overlay
  accounts, a missing node, missing code and a 23-byte designator. They
  compare the reached frame, the outer callback trace and selected world
  observations.

- **SLOAD producer.** The standalone instruction control
  `STFSpec/Conformance/Vm/Instructions/SloadControls.lean` runs the raw
  handler. The only same-file control counts the opcodes that the selection
  covers. No control runs the SLOAD fetch.

- **Checked words, MCOPY and KECCAK.** The standalone instruction controls
  `FeeWordControls.lean`, `PcGasWordControls.lean`, `MemoryCopyControls.lean`
  and `KeccakControls.lean` in `STFSpec/Conformance/Vm/Instructions/` run the
  raw handlers. They cover paid conversion faults, the paid BLOBBASEFEE zero
  divisor, overlapping memory windows and the exact KECCAK query. No
  same-file control runs these certified producers or their fetch. The
  same-file guards count 134, 135 and 136 selected opcode bytes, and the
  MCOPY and KECCAK guards check that each adds only its own byte.

- **LOG producer.** The same-file guards add exactly the five LOG bytes
  to the preceding selection. `LogOpcodeControls.lean` exercises complete
  frame and world results through the LOG handlers. The runner's erasure
  equation compares the certified action with the selected handler for
  every context and frame.

- **CALL-family producer.** The same-file guards identify the four new
  bytes and retain every earlier selection. Exact action erasure relates
  the certified producer to each standalone handler.

- **CREATE-family producer and complete fetch.** The same-file guards count
  153 selected opcode bytes and check that removing `0xf0` and `0xf5` leaves
  the CALL-family selection. `CreateControls.lean` exercises the standalone
  CREATE and CREATE2 handlers. No same-file control runs the certified
  producer or the complete fetch. The erasure laws relate the certified
  producer to each handler and the complete fetch to `step`.

- **EXTCODECOPY producer.** The same-file guards identify `0x3c` as the
  one addition to the earlier selection. Standalone controls cover the
  complete paid copy and failure order. The erasure law supplies the
  same handler action for every context and frame.

- **SSTORE, memory words and SELFDESTRUCT.** The standalone instruction
  controls `SstoreControls.lean`, `MemoryWordControls.lean` and
  `SelfdestructControls.lean` in `STFSpec/Conformance/Vm/Instructions/` run
  the raw handlers. They exercise the ordered reads and write, the reached
  stack and memory effects, and the separate SELFDESTRUCT payment and
  observation failures. No same-file control runs these certified producers
  or their fetch. The same-file selector guards check that each stage adds
  only its own opcode bytes. The checked memory-word fetch item below runs
  the memory-word fetch through the checked entry.

- **Checked memory-word fetch.** `CheckedMemoryWordControls.lean` runs
  `processTopLevelChecked` with `phiBudget`, the Amsterdam configuration and
  a supplied ordinary contract. One program stores across a word boundary,
  overwrites the last byte with MSTORE8 and loads the overlapping word. The
  seven cases check the settled transaction output against fixed expected
  values. The expected values match out-of-tree runs of pinned EELS in both
  Python modes. The repository does not commit these runs. The cases cover
  the complete returned word and gas balance, shortage at the first memory
  expansion charge, and underflow at each reached pop, including the second
  pop of each store. EELS `vm/instructions/memory.py:26–116` and
  `vm/interpreter.py:261–321,395–469` at `59c1473d`.

- **Private scheduler.** Same-file controls supply terminal, next and CALL
  actions and record the depth, PC and six meter fields for each fetch.
  They check that zero fuel runs no action and that a next action consumes
  the last unit. A reached ordinary CALL checks that a zero child budget
  reports the child's depth before fetching it. A sufficient child budget
  settles the child and passes its output to the resumed parent. The parent
  fetch uses its remaining fuel. A separate CALL selects the test precompile
  at zero child fuel. The controls compare returned bytes, stack, PC and meter
  and distinguish the precompile action from an ordinary child fetch.

- **Private checked top routing.** Twelve out-of-tree controls use the actual
  bounded preparation and top continuations with a supplied frame executor.
  They exercise ordinary fetch and value transfer, a zero budget, outer
  internal failure, preparation and executor VM faults, typed preparation
  halt, the enabled and disabled precompile routes, refund conversion, and
  creation deposit, revert and invalid code prefix. The ordinary case uses
  the maintained fetch segment. The other frame results are supplied by the
  controls. The `Id` equation checks the complete preparation result and
  the reached world supplied to the continuation (§7).

- **Private top message settlement.** Same-file controls exercise success,
  revert and exceptional halt on a frame with pending and committed spill.
  They compare all six meter fields, output, the distinct frame return data,
  the complete world and the unchanged effect trace. Failure restores the
  supplied writes while retaining a reached block write and read observation.

- **Private ordinary top-message continuation.** The same-file `Id` equation
  and stateful controls check the complete success, revert, exceptional halt,
  fuel exhaustion, VM fault and refund conversion fault. They check one executor
  invocation on the selected frame, the restored writes on failure, reached
  observations and the paid set. The other dispatch selections yield no ordinary
  action. A bounded control runs `prepareTopDispatch`, a value-transfer handoff
  and one `ordinarySegment` fetch through `runVmChecked` before projection.

- **Private top preparation and dispatch.** The same-owner `Id` law proves the
  complete result and world of preparation, including the typed halt, a
  successful creation handoff, and a reached call through the existing
  selector. Out-of-tree controls cover address collision, creation before
  reset, a nonzero transfer to the IDENTITY precompile, an ordinary nonzero
  transfer, and a reached State fault during transfer. An out-of-tree run of
  an authenticated signed Amsterdam STOP transaction checks the prepared
  ordinary frame through its receipt and ordered provider observations. The
  repository does not commit these controls, and `prepareTopDispatch` is
  private.

- **Private top-level creation stages.** Same-file controls check target
  reset, both snapshots, the transfer and its ordered reads, and each
  preparation fault position. Deposit controls check installation, prior
  revert, invalid prefix, both charge failures and a typed installation
  fault. They compare the complete output bytes and meter, the outer
  rollback, retained observations and ordered query and read effects.

- **Generic checked opening.** Same-file controls exercise actual cold
  delegation resolution after a skipped nonempty authorization, value
  and creation spill, a denied charge and a reached witness fault. A
  separate authorization control uses the actual charge producers and
  commit. The laws compare complete actions. The controls check the reached
  meter and which code reads occur.

- **Private ordinary segment.** A same-owner law with `[Monad m]` and
  `[KeccakQuery m]` equates the identity specialization to the complete
  reference action. Laws at `Id` prove the zero-fuel result, the complete
  routing of a single fetch, and exclusion of a returned continuation.
  Increasing fuel preserves a completed result of the uncounted identity
  specialization. The counted law preserves a reached VM fault or the exact
  indexed boundary and reached world. A boundary's residual increases by the
  added fuel. The fetched CREATE control's reached `stop` result has the same
  residual law.
  Out-of-tree controls check STOP at the final fuel unit, end of code, invalid
  opcode, out-of-gas and REVERT. In the reached STATICCALL suspension they
  check the held PC and stack, target and gas grant, ordered provider reads
  and the transient write performed by the ordinary prefix. A fuel cut one
  unit earlier performs neither account read. Out-of-tree typed controls check
  the complete missing-witness payload and the distinct depth-tagged fuel
  failure. An out-of-tree variant of the signed STOP transaction control in
  `GoldenStopTransactionControls.lean` uses the private segment and keeps the
  existing receipt and provider checks. The repository does not commit these
  controls, and `ordinarySegment` is private.

- **Message entry preparation.** `MessageEntryControls.lean` checks the
  complete literal run equation with only `Monad`, plus actual State transfers
  and ordered provider calls. It checks false and zero bypasses, self-transfer
  with no new log, distinct transfers with independently varied address and
  topic, and the original snapshot, meter and other frame fields. Fault
  controls cover sender and recipient witness failures, insufficient balance
  and recipient overflow. They retain exactly the effects reached before the
  failure. These are local preparation controls, not `processCall` execution.

- **Private nested creation preparation.** Same-file controls check both
  request shapes at nonzero endowment. The outer snapshot retains the pending
  writes, including an explicit zero, and the inner snapshot records the
  cleared storage and incremented nonce before transfer. The reached state
  keeps the created mark and both slot reads. The controls compare the
  provider order, all six child meter fields and the log count. Separate
  cases check the zero-endowment bypass, a reset witness fault, an endowment
  witness fault and insufficient balance. They stop before init execution.

- **Private non-top code deposit.** Same-file guards cover prior revert,
  prefix rejection before the size check, size and execution rejection, and
  late state rejection after the hash debit. On deposit failure they check
  empty output, the complete settled meter, restored writes and no provider
  action. Successful installation checks all six meter fields, exact queried
  bytes and digest, and the reached account. A typed account fault retains the
  query and account-read trace but returns no child or world. The controls
  supply a settled init result and do not run the create caller.

- **Private CREATE parent resume.** Same-file controls supply settled init
  results for installation, prior revert, prefix rejection and a state charge
  denied after the hash gas debit. They check all six parent meter fields,
  the result word and existing stack tail, the PC increment, return bytes,
  held memory, log data and address observations. They also check restored
  writes and retention of the created mark. The installation fault returns the
  exact witness error with one query and the reached account read.

- **Fetched CREATE deployment.** The same-file control uses the counted
  ordinary segment to fetch six instructions from the prepared child. They
  are `PUSH1`, `PUSH0` and `TSTORE`, then `PUSH1`, `PUSH0` and `RETURN`. The
  child's one-byte output passes through settlement, code installation and
  parent resume. The control checks the child memory and both complete
  meters, the result address and PC, the held stack tail and memory, the
  empty return buffer, and the installed account and code. The transient
  write appears in the reached child world and in the final world, so
  settlement must start from the reached world. The sender keeps nonce 5 and
  pays the endowment of 2. At fuel six and nine, the control repeats the
  complete observation and checks residuals zero and three. The private
  payload equality at fuel six includes the complete reached and final
  worlds.

- **Private message selection.** `MessageDispatch.lean` checks a supplied
  table with an instrumented provider and arbitrary unused VM configuration.
  An absent code address and a miss with the disabled flag both keep the
  supplied entry snapshot and reached frame even when the transfer target is an
  installed entry. A disabled hit on invalid ordinary code leaves the reached
  frame and produces empty output without a provider call. Enabled payment and
  denial check the single provider invocation, complete input and meter,
  complete returned frame and separate output. Denial restores the supplied
  transaction snapshot without discarding the rest of the world. The
  preparation proof preserves the original snapshot, reached frame and world.
  A concrete transfer fault skips the provider. The incoming PC
  on the ordinary branch is not a post-STOP observation.

- **Private checked message continuation.** The same module checks the
  prepared action with traced account reads and provider calls. Both
  ordinary cases retain the entry snapshot, reached frame and transferred
  balances without a finished result. A disabled hit retains that frame
  and empty success. Enabled success and denial use one provider call
  after both account reads, with the original input and all six meter
  fields. Denial restores the saved writes and keeps the local frame log.
  An underfunded transfer stops after the sender read. The balance and
  read-order proofs use equations of the public State actions and the U256
  observer laws. Two disabled frames distinguish the F11 postcondition
  from the return-grant bound.

- **Private selected top output (R-TOP-3).** The same module checks every
  output field on disabled success and enabled success and halt. The
  reservoir differs from the opening baseline, and all three retain
  positive committed spill. The controls compare complete frames, output
  bytes, the retained or suppressed logs and deletions, and the ordered
  read and provider trace. The halt restores the message snapshot.
  An ordinary miss keeps its reached frame and snapshot and produces no
  selected output, even with a negative opening refund. Separate raw
  controls distinguish both selected refund faults from this absence
  and check negative signed usage. The fitting-refund controls use
  `projectTopLevelOutput_ok` for the complete selected output. The
  raw cases leave the reachability of their meters to top preparation.

- **Signed STOP transaction.** `GoldenStopTransactionControls.lean` checks the
  Amsterdam EEST `test_existing_account_no_refund` transaction through sender
  recovery, gas allocation, prepayment, frame preparation, STOP and settlement.
  The test checks the terminal PC and all six meter fields, the four settlement
  amounts and both credits. It carries the live State through the final writes
  and checks the account and code effects and the complete provider order.
  The finite provider distinguishes observed absence from an unrecorded lookup.
  This is a transaction-stage control, not a Lean witness or guest execution.

- **Top-level value-transfer charge.** `ChargeValueTransferControls.lean`
  checks the complete six-field meter and read observations through the
  Runner facade in the zero, live, empty, absent and tombstoned cases.
  The dead-account controls cover an exact execution spill and an inner
  `outOfGas` with the observed world intact. The witness failure uses
  the outer `VmFault.state` route. Pinned source controls in normal and
  optimized Python compare the complete reached results, account reads
  and provider calls in eight cases. Further repricing controls compare
  the standalone charge in both Python modes when the reached binding
  agrees with the product or the charge is bypassed. A stale binding
  distinguishes inputs-only repricing from changing the reached amount.

- **Supplied terminal settlement controls.** `SettlementControls` proves all three observations at `StateT σ Id`, including the entire frames and world, and retains the effect state. Executable guards use different saved and current writes, a retained read and block write, and distinct output and frame return data. They distinguish successful return, revert, out of gas and an invalid opcode.
- **Supplied raw precompile adapter controls.** `RunPrecompileControls` uses the actual Runner facade. Private ordinary proofs check the complete literal action and Id branches, the conditional settlement equality after an execution-only debit, the Q83 successful installed Id bound and an underlying `Option` failure. Complete frame controls check one stateful invocation with the incoming bytes and all meter fields, the returned meter and output, and three nominal halt payloads. The output and frame return data have distinct inputs. A pinned `process_call` comparison checks identity success and gas denial and BLAKE2F invalid-flag halts with and without an initial execution debit, in both source modes.

- **Q138 precompile adapter.** `RunCertifiedPrecompileControls` checks the
  complete raw-route and F14 action equations and the separate local F11 and
  grant handoffs. A selected ECRECOVER entry returns all 32 output bytes with
  one exact 64-byte key query. Paid signature rejection gives empty output
  and no query. Gas denial keeps `outOfGas`, settles gas and restores the
  distinct saved writes. The cases check all six meter fields, frame return
  data, the reached observations, block fields and the effect trace. A lawful
  `Option` provider with no result supplies no frame or world. A nonlawful
  bind counter distinguishes the checked and raw action sequences. A separate
  pinned `process_call` probe checks the same three ECRECOVER outcomes in
  both source modes, including the reached value transfer and its rollback
  on halt. This is not a composed Lean caller test.

- **Supplied entry-kind clients:** `ExecKindCallerProofs` imports the public Runner
  facade and privately checks all three nullary constructor types, exhaustive
  symbolic case coverage, dependent elimination into an arbitrary `Sort`, each of
  the three branch equations and all six ordered unequal-constructor pairs.
  Ordinary proofs require no equality instance. These clients are imported through
  the Conformance facade; they assert no frame/call/create execution semantics.
- **Supplied budget controls:** `BudgetGuards` checks zero, independent unit potential
  inputs, combined spills, unrelated reservoir/baseline, signed refunds and constant zero.
  `BudgetCallerProofs` supplies private all-meter defining/callback/positive/transport
  proofs without unfolding foreign semantics. `BudgetPolicyNativeTests` consumes input-only
  TSV controls and emits all six meter fields, the chosen constant and all three natural
  observations (`phi`, `phiBudget`, `constBudget`). The independent Python integer model
  `budget_policy_model.py` checks 64 complete cases: all three potential fields separately
  and combined, zero/one/beyond-word/4096-bit amounts, mutually independent reservoir and
  baseline, negative and huge positive refunds, and four constants including zero and a
  4096-bit value across multiple meters. Interpreted/native stdout is compared completely;
  the strict recursive parser rejects Bool/float/nonfinite numbers, duplicate/missing/extra
  keys, bad IDs/count/order/framing and changed payloads through actual normal/`-O` CLIs.
  These controls model only the mathematical definitions; they execute no original budget
  function and establish no runner progress or sufficiency.

- **Supplied raw-output clients:** `OutputCallerProofs` imports the public Runner
  facade and privately checks exact constructor/projection signatures, arbitrary
  complete construction/reconstruction and all eleven isolated field updates.
  `OutputControls` retains complete raw ropes and sets, all optional error
  alternatives and arbitrary opcode/String payloads, independent output/frame
  return data, nonempty logs/deletions on failure, independent gas/refund values
  above the word range and negative state usage. Ordinary proofs and public-model
  guards check storage only; no EELS execution or producer refinement is claimed.

- **Supplied child outcome conversion clients.** The same public-facade modules
  check the dependent signature, all three data projections, the settlement
  projection, proof irrelevance and construction from an arbitrary settled
  success. The controls check complete success and failure fields, including
  arbitrary frame errors. Success, revert and invalid-opcode halt keep the
  nonempty output and frame return data distinct. These controls use raw settled
  frames. Clearing the output of an executed halt belongs to R-CALL-4.

- **Supplied runner-environment clients:** `EnvironmentCallerProofs` imports the public
  Runner facade and privately checks the exact Monad-only type/constructor/projection
  signatures, arbitrary whole-field preservation, complete reconstruction and all three
  whole-field updates retaining the other two fields. Supplied generic domain and actual
  action witnesses remain accessible through the stored table. A local Id singleton
  varies address, cost, input/output and arbitrary raw meter; the complete literal
  result retains signed refund and both spill pools. Full arbitrary GasCosts and raw
  independent state costs/limits include zero and beyond-word values. Distinct
  nonliteral addresses retain all twenty bytes and byte order. These are carrier
  controls; the actual construction/producer and runtime controls below remain
  unimplemented.

- **Supplied checked-carrier clients:** `CheckedCallerProofs` imports the public Runner
  facade and privately checks both aliases' exact Type domains without class premises,
  complete arbitrary error/success payloads, arbitrary depth and the underlying base
  action through actual `.run.run` nesting. Complete tagged observations distinguish
  internal failure (including depth zero and `2^300 + 71`), structured inner rejection
  and structured success. Actual local Id binds show that each first failure suppresses
  a later failure in the other channel, and successful binds can retain each of the
  three alternatives. These are control-carrier examples, without an EELS operation or
  runtime-runner claim.

- **Supplied checked-adapter clients:** `RunCheckedCallerProofs` imports only the
  public Runner facade. Private proofs check class-free `RunM` formation, its
  complete run shape with a contravariant base, the exact Monad-only adapter type
  and generic use of `runVmChecked_eq`. Arbitrary whole Id payloads and worlds
  cover all three channels, including StateError and nested WitnessError faults,
  changed success world and internal-result world erasure. Actual VM binds over
  lawful `StateT (List Nat) Id` retain ordered base effects on success, VM fault
  and internal failure; a VM fault suppresses later effects. Option no-result and
  arbitrary structured base Except failure remain base failures. A private
  deliberately nonlawful Monad yields mark 18 under the literal bind/pure and
  mark 107 under a map shortcut. These are ordinary proof clients of the project
  adapter, without EELS execution or rollback claims.

**Top-level preparation controls (R-TOP, F8, F12).**
`CreateEvmControls.lean` checks complete selected frame fields and the observed
world for creation and call, both delegation tariffs and typed payment failures.
It checks that an outer State fault and the Q121 creation fault stay outer.
The empty authorization case leaves an inconsistent supplied meter unchanged
when no preparation charge is reached.
Thirteen direct source cases at `59c1473d` match the interpreted Lean projection
under both Python modes. They include current versus pre-state creation pricing,
a signed authorization, successful and denied dispatch preparation after commit,
and one controlled code-provider rejection. The whole observation retains
reached provider and Keccak calls. The tested provider rejection compares order
and payload at the outer boundary, not Python exception types with Lean constructors.
No fixture, opcode dispatch, rollback or emitted log is exercised here.

A same-file guard checks that committing a supplied post-fold meter sets the
baseline to its reservoir, moves nonzero pending spill to committed spill,
and keeps execution gas, reservoir and signed refund. The private
`createEvm_with_authorizations` equation covers the complete action on the
nonempty authorization branch for lawful monads.

**Checked preparation-halt controls (Q137).**
`TopPreparationControls.lean` uses a nonempty entry set and an authority
outside it. It checks account-write denial before insertion, a halt after
insertion but before the authorization writes, and later preparation
denial after commit. Each halt compares all eight output fields, the entry
set, the restored writes and the retained provider trace. Pinned EELS in
ordinary and optimized modes agrees on the three halt outputs, the
restored State and the reached provider observations. The source's
retained set differs in the two paths that already inserted the authority,
as Q137 specifies. Separate cases check a successful preparation and an
outer creation fault. The prepared invalid byte is not dispatched. The
successful preparation set through a later dispatch halt or revert remains
open.

**Dispatched output projection controls (R-TOP-3).**
`TopOutputControls.lean` checks all eight output fields on success, revert
and halt. It covers the fitting maximum and both non-fitting refund
boundaries. The four fitting cases have a spill of 1 and no committed
spill, and they check the negative signed state usage −2. A separate case
checks distinct nonzero spill pools (5 and 11) and the positive usage 13.
The revert with refund 19 and the revert with refund `2^256` are
perturbations of a supplied frame. EELS cannot reach them, because a
reverted top frame has refund 0 (R-TOP-3). A separate bounded comparison
checks every output field on frames observed after actual pinned RETURN,
REVERT and invalid-opcode dispatch. Four labelled raw perturbations check
the refund bounds and negative usage. The Lean helper consumes those
frames. It does not execute their bytecode.

**Open F8 producer controls.** Vary the supplied system address independently
of the F20 topic and check complete logs through user and system entry, nested
CALL/CREATE and `processCreate` to `processCall`. Include zero/self-transfer
suppression and discard after child success and outer revert or halt.

- **EEST fixture areas:** depth and recursion: `ported_static/stCallCreateCallCodeTest`, `stDelegatecallTestHomestead`, `stSystemOperationsTest`, `stRecursiveCreate`, `stCallCodes`; creation: `stCreateTest`, `stCreate2`, `stInitCodeTest`, `stCodeSizeLimit`, `frontier/create`, `amsterdam/eip7954_increase_max_contract_size`, `amsterdam/eip7997_deterministic_factory_contract`; top frame and authorizations: `prague/eip7702_set_code_tx` (86), `amsterdam/eip2780_reduce_intrinsic_tx_gas` (`test_top_frame_charges.py`), `amsterdam/eip8037_state_creation_gas_cost_increase` (`test_state_gas_set_code.py`, `test_state_gas_reservoir.py`, `test_state_gas_system_calls.py`, `test_state_gas_cross_frame_refund.py`), `amsterdam/eip8038_*` (`test_set_code_auth_gas.py`, `test_set_code_auth_refunds.py`), `ported_static/stEIP3607`, `stTransactionTest`; revert/halt settlement: `stRevertTest`, `stZeroCallsRevert`, `stReturnDataTest`; precompile dispatch: `frontier/precompiles`, `ported_static/stPreCompiledContracts`, `stPreCompiledContracts2`, the BLS/BN/P256/KZG/modexp/blake2 areas (`prague/eip2537_bls_12_381_precompiles`, `byzantium/eip196_ec_add_mul`, `eip197_ec_pairing`, `osaka/eip7951_p256verify_precompiles`, `istanbul/eip152_blake2`, `osaka/eip7883_modexp_gas_increase`); transfer logs at frame entry: `amsterdam/eip7708_eth_transfer_logs`; time-sensitive: `stQuadraticComplexityTest`, `stAttackTest`, `paris/security`.
- **Authorization recovery controls (Q129):**
  `STFSpec/Conformance/Vm/Runner/RecoverAuthorityControls.lean` checks the
  complete result and ordered query preimages through the Runner facade.
  Five pinned source cases reject parity or scalars without hashing. The
  half-order `s` case reaches a curve rejection after one query. Two
  successes check the full RLP inputs, the 64-byte public key, and the 20-byte
  returned address. They vary both chain ID and nonce, including their
  maximum values. Two scripted oracle cases check a supplied signing digest
  that yields infinity and a supplied second answer whose 20-byte suffix
  begins with zero.
- **Authorization validator controls (R-AUTH-2):**
  `STFSpec/Conformance/Vm/Runner/ValidateAuthorizationControls.lean`
  checks the returned option and complete authority set, all four
  transaction observation sets, and the ordered query and read trace.
  Eight pinned source cases cover both chain routes, a chain with high
  bits set, maximum nonce, malformed and curve-rejected signatures,
  empty code, a valid designator, wrong designator length and nonce
  mismatch. Two State-provider failures check exact outer faults and
  the reached trace prefix.
- **Authorization fold controls (R-AUTH-3, F12, Q121):**
  `STFSpec/Conformance/Vm/Runner/SetDelegationControls.lean` checks 13
  pinned cases. Direct empty and nonempty creation entries fault before
  any effect. Call cases check rejected authorizations, new accounts,
  repeated paid writes, delegation and clearing, an existing designator,
  and failure at each of the three payment sites. Compare the complete
  successful meter, both returned sets, account and code writes, storage
  clears, observations and ordered query and provider trace. The raw
  empty and wrong-chain cases retain a reservoir above its baseline.
- **EELS unit tests:** none for `interpreter.py` or `eoa_delegation.py` at e1a316a0 [V]; `tests/json_loader/test_trace.py` checks only trace hooks.
- **`core` `#guard` cases:** top-level call to a precompile; call to an EOA delegated to a precompile (runs nothing, succeeds, empty output); delegation chain of length 2 (halts with InvalidOpcode 0xEF); preparation OOG in `setDelegation` (delegations reverted, `restoreStateGasToEntry`, all gas forfeited); create transaction to a collision address; code deposit of exactly `0x10000` and `0x10001` bytes; code starting with `0xEF`; revert in init code (parent sees revert data); value transfer to self (no transfer log); `refundCounter` negative in a child that later succeeds.
- **Adversarial:** a call chain to depth 1024 (the 1025th frame is refused by preflight, returns 0, no child); recursion with 63/64 decay to exhaustion; 10⁴ sibling calls from one parent (warm-set persistence, rope logs); inner success followed by outer revert; child halts at the first instruction; a frame with `gas_left = 0` running JUMPDEST; a test-only policy `constBudget 1` that must produce `InternalError.fuelExhausted` (and never EVM out-of-gas) to test the O11 separation.
- **Property/differential:** the checked runner under `phiBudget` and under `constBudget n` for growing `n` agree on every fixture (guarantees 2–3 empirically); budget usage never exceeds `phi + 1` per frame (G6 empirically); trace on/off yields identical outputs; compiled `lake build` executable for the linearity canary (ARCHITECTURE §7).

## 5. Interface

Core §3/§4/§5/§7 supplies nominal OverflowSite and VmFault values, including `.u256Overflow .refundCounter`. The supplied R-TOP-2 result has zero refund. The R-TOP-3 local projection checks the signed refund bounds before computing signed usage. Actual dispatched refund reachability after a successful return, checked propagation, the F11 producer proof and G2–G7 remain open.

```lean
-- PrecompileResult, PrecompileFn, PrecompileTable and VmConfig are imported from EthVmCore.
-- Execution interfaces that hash are generic in `{m} [Monad m] [KeccakQuery m]` (D5).
-- The supplied raw RunnerEnv below needs only Monad; public execution callers use `m := Id`.
-- Raw storage is supplied; actual parameter assembly by EthFork remains open.
-- Recovery calls EthCurve directly (D26).
structure RunnerEnv (m : Type → Type) [Monad m] where
  precompiles : PrecompileTable m
  vm : VmConfig
  systemAddress : Address     -- Fork-owned value, supplied by the block projection (F8)

-- Internal errors and checked carriers (supplied; source-free; O11/F14)
inductive InternalError | fuelExhausted (depth : Nat)
abbrev CheckedResult (ε α : Type) := Except InternalError (Except ε α)
abbrev CheckedT (ε : Type) (m : Type → Type) := ExceptT ε (ExceptT InternalError m)   -- F14; `.run.run : m (CheckedResult ε α)`
-- Runner monad and checked adapter (supplied; F14)
abbrev RunM (m : Type → Type) := ExceptT InternalError (VmM m)
def runVmChecked {m : Type → Type} [Monad m] {α : Type}
    (action : VmM m (Except InternalError α)) (world : VmWorld m)
    : m (CheckedResult VmFault (α × VmWorld m))  -- explicit adapter, in `m` (F14); equations in COMPOSITION.md
-- Supplied selectable vocabulary; no default installation or adequate-policy claim.
abbrev BudgetPolicy := GasMeter → Nat
def phiBudget : BudgetPolicy := fun m => m.phi + 1
def constBudget (n : Nat) : BudgetPolicy := fun _ => n

-- Frame results and proof-taking conversion (supplied)
structure FrameResult where frame : Frame; output : Bytes; error : Option FrameError
def FrameResult.toChildOutcome (r : FrameResult) (h : ChildSettled r.frame r.error.isSome) : ChildOutcome
-- Pure field-preserving adapter. The continuation takes `h` from the internal
-- non-top CALL/CREATE return after settlement (F11, §7).
structure TransactionOutput where
  gasLeft : Nat; refundCounter : Nat; logs : LogRope; accountsToDelete : AddrSet
  error : Option FrameError; returnData : Bytes; stateGasLeft : Nat; stateGasUsed : Int

-- The runner (public). `runFrame` is supplied (§7). It recurses through the private
-- explicit-budget schedulers, which terminate by (1024 − depth, stage, fuel).
-- `processCall` and `processCreate` are not yet supplied.
def runFrame      (env : RunnerEnv m) (b : BudgetPolicy) (ctx : FrameCtx) (f : Frame) (fuel : Nat) : RunM m FrameResult
def processCall   (env : RunnerEnv m) (b : BudgetPolicy) (ctx : FrameCtx) (f : Frame) : RunM m FrameResult
def processCreate (env : RunnerEnv m) (b : BudgetPolicy) (ctx : FrameCtx) (f : Frame) : RunM m FrameResult
-- The internal non-top CALL/CREATE return carries
-- {r : FrameResult // ChildSettled r.frame r.error.isSome} (F11, §7).
-- Supplied settlement producer in Runner.Internal. The caller takes the snapshot.
def settleNonTop {m : Type → Type} [Monad m] (saved : TxRevertible) (raw : FrameResult)
    (zero : raw.frame.gasMeter.stateGasCommittedSpill = 0) :
    VmM m {r : FrameResult // ChildSettled r.frame r.error.isSome}
-- Supplied internal message-entry preparation (R-CALL-2).
def prepareMessageTransfer {m : Type → Type} [Monad m] (ctx : FrameCtx) (f : Frame) :
    VmM m (Frame × TxRevertible)
-- Supplied raw adapter. The action stays in base m (R-LOOP-3).
def runPrecompile {m : Type → Type} [Monad m]
    (p : PrecompileFn m) (f : Frame) (input : Bytes) : m FrameResult
-- Supplied Q138 precompile adapter in Runner.Internal (R-LOOP-3).
-- The returned frame and the local facts needed at a top or non-top return.
structure CertifiedPrecompileResult (entry : Frame) where
  result : FrameResult
  baseline : result.frame.gasMeter.stateGasBaseline = entry.gasMeter.stateGasBaseline
  committed : result.frame.gasMeter.stateGasCommittedSpill = entry.gasMeter.stateGasCommittedSpill
  within : result.frame.gasMeter.phi ≤ entry.gasMeter.phi
  failedReset : if result.error.isSome then
    result.frame.gasMeter.stateGasSpilled = 0 ∧ result.frame.gasMeter.refundCounter = 0 ∧
      result.frame.gasMeter.stateGasLeft = result.frame.gasMeter.stateGasBaseline else True
-- The F11 carrier from zero entry committed spill, and the separate grant bound.
def CertifiedPrecompileResult.toNonTop {f : Frame} (returned : CertifiedPrecompileResult f)
    (zero : f.gasMeter.stateGasCommittedSpill = 0) :
    {r : FrameResult // ChildSettled r.frame r.error.isSome}
theorem CertifiedPrecompileResult.returned_le_grant {f : Frame}
    (returned : CertifiedPrecompileResult f) (grant : Nat) (opening : f.gasMeter.phi ≤ grant) :
    returned.result.frame.gasMeter.phi ≤ grant
-- Private raw result: the frame result that `runPrecompile` returns for the same answer.
private def rawFrame (f : Frame) : PrecompileResult → FrameResult
-- Private reconstruction, applied only to results of the selected table action.
-- Success keeps the entry meter with the smaller execution gas and the output.
-- Halt restores state gas, forfeits execution gas and keeps the cause.
private def certifyResult (f : Frame) : PrecompileResult → CertifiedPrecompileResult f
-- Private identity law on certified values.
private theorem erase_certifyResult (f : Frame) (raw : PrecompileResult)
    (ok : MeterOk f.gasMeter raw) : (certifyResult f raw).result = rawFrame f raw
-- One base bind on the input and entry meter. On halt, restore `saved` through liftState.
def runCertifiedPrecompile {m : Type → Type} [Monad m] (table : PrecompileTable m)
    (address : Address) (p : PrecompileFn m) (_ : table.lookup address = some p)
    (f : Frame) (input : Bytes) (saved : TxRevertible) : VmM m (CertifiedPrecompileResult f)
-- Erasure to the R-CALL-3 route through runPrecompile with the same restore (§7).
theorem runCertifiedPrecompile_erases {m : Type → Type} [Monad m] [LawfulMonad m]
    (table : PrecompileTable m) (address : Address) (p : PrecompileFn m)
    (hit : table.lookup address = some p) (f : Frame) (input : Bytes)
    (saved : TxRevertible) (world : VmWorld m) :
    (fun r : Except VmFault (CertifiedPrecompileResult f × VmWorld m) =>
      r.map fun v => (v.1.result, v.2)) <$>
        ((runCertifiedPrecompile table address p hit f input saved).run world).run = (do
      let answer ← runPrecompile p f input
      if answer.error.isSome then
        let restored ← ((liftState (m := m) (restoreTxState saved)).run world).run
        pure (restored.map fun returned => (answer, returned.2))
      else pure (.ok (answer, world)))

-- Top level (public, preparation supplied)
def chargeValueTransferToNonAliveAccount (cfg : VmConfig) (g : GasMeter) (recipient : Address) (value : U256) : VmM m (Except ExceptionalHalt GasMeter)
def createEvm {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter)
    (entryBound : te.authorizations.isEmpty = false → g.stateGasLeft ≤ g.stateGasBaseline) :
    VmM m (Except ExceptionalHalt (FrameCtx × Frame × AddrSet))
-- Supplied internal preparation in Runner.Internal. A typed halt restores the
-- saved writes and returns the entry set (R-TOP-2, Q137).
def prepareTopLevel {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment) (paid : AddrSet) :
    VmM m (Except (TransactionOutput × AddrSet) (FrameCtx × Frame × AddrSet))
-- Supplied internal projection in Runner.Internal, after dispatch (R-TOP-3).
def projectTopLevelOutput (result : FrameResult) (reservoir : Nat)
    (bounded : result.frame.gasMeter.stateGasBaseline ≤ reservoir) :
    Except VmFault TransactionOutput
def processTopLevelChecked {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (budget : BudgetPolicy) (block : BlockEnvironment)
    (tx : TransactionEnvironment) (paid : AddrSet) :
    VmM m (Except InternalError (TransactionOutput × AddrSet))
-- Supplied checked entry. A typed preparation halt follows R-TOP-2 (F12, Q137).

-- EIP-7702, transaction side (public)
def SET_CODE_TX_MAGIC : Bytes
def NULL_ADDRESS : Address  -- R-AUTH-3, supplied
def recoverAuthority {m : Type → Type} [Monad m] [KeccakQuery m]
    (auth : Authorization) : m (Except SignatureError Address)  -- Q129, R-AUTH-1, supplied
def validateAuthorization {m : Type → Type} [Monad m] [KeccakQuery m]
    (_env : RunnerEnv m) (be : BlockEnvironment) (warmAuth : AddrSet) (a : Authorization) :
    VmM m (Option Address × AddrSet)  -- R-AUTH-2, supplied
def setDelegation {m : Type → Type} [Monad m] [KeccakQuery m]
    (env : RunnerEnv m) (be : BlockEnvironment) (te : TransactionEnvironment)
    (paidWrites : AddrSet) (g : GasMeter) :
    VmM m (Except ExceptionalHalt (AddrSet × AddrSet × {g' : GasMeter //
      g.stateGasLeft ≤ g.stateGasBaseline → g'.stateGasLeft ≤ g'.stateGasBaseline}))   -- F12, supplied

-- Semantic relation and fuel guarantees (public, Prop-valued; stated at m := Id)
inductive ExecKind | frameLoop | call | create   -- supplied nominal carrier only
inductive Exec (env : RunnerEnv Id) (kind : ExecKind) : FrameCtx → Frame → VmWorld Id → FrameResult → VmWorld Id → Prop   -- big-step, built from Step and the resume ops
```

`processTopLevelChecked` requires the caller to pass a policy. B11 selects `phiBudget` for the configured Amsterdam caller.

`Exec` is parameterised by the runner environment and entry kind, so precompile dispatch and call/create settlement are fixed rather than hidden existential choices. The call laws below use `.call`; corresponding laws are required for `.create` and the raw `.frameLoop`. `Exec` is defined by the same `step` function (through `Step`, EthVmInstructions) and the same resume operations and settlement functions; it is not a second semantics ([REVIEW §7](../REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks), "Scope and evidence").

## 6. Data structures

| Type | Representation | Model | Invariant | Persistence | Cost |
|---|---|---|---|---|---|
| Runner call stack | Lean recursion (D13) | list of suspended `(FrameCtx, Frame, request)` | EVM logical depth ≤ 1024, hence ≤ 1025 active EVM frames including depth 0; each suspended parent is uniquely owned | linear | host stack includes multiple helper activations per EVM frame and must be measured |
| Transaction snapshot | `TxRevertible` value kept by `processCall`/`processCreate` | EthState model | restores only writes, clear/order metadata and transient storage; observations survive | worst-case persistent (D22) | O(1) to take; restore = select saved root |
| `PrecompileTable` | imported from EthVmCore; `match` over the 18 addresses | partial map | `lookup_iff`, `meter_law` | read-only | lookup O(log 18) or a compiled decision tree |
| `TransactionOutput` | raw record | complete eight-field tuple | Nat refund; no word-range or field relation; producer conversion remains open (Q66) | value | fixed field storage |
| fuel | `Nat` per frame | — | decreases by 1 per iteration | — | — |

## 7. Contract and laws

**Raw output storage (supplied).** §3/§5 own exactly FrameResult and
TransactionOutput, with ordinary generated structure support. Private facade
clients retain every complete field, reconstruct both records and replace each
field independently. No settlement, relation between output and frame.returnData,
error/effect relation, refund range, hash/class premise or authored public law is
added. Source casts and actual producers remain open.

**Child outcome conversion (supplied).** For every `r` and supplied settlement
proof `h`, `r.toChildOutcome h` reduces to `ChildOutcome.mk r.frame r.output r.error h`.
The adapter uses the complete frame and retains its return data independently of
`r.output`. F11 specifies `{r : FrameResult // ChildSettled r.frame r.error.isSome}`
for the internal non-top CALL/CREATE return. The continuation
passes that result's proof to `FrameResult.toChildOutcome` before resuming the
parent. The public raw runner signatures and top-level carriers retain their
specified types (F11).

**Internal non-top terminal settlement (supplied).** `settleNonTop` leaves a
successful frame, output and world unchanged. Revert restores state gas to
the baseline, resets the refund and moves pending spill into the execution
balance. It returns the supplied output. Exceptional halt then forfeits
execution gas and returns empty output with the original error. Both failures
install only the supplied `TxRevertible` snapshot, retaining observations and
the current block. The operation performs no provider query and uses only the
local zero-committed-spill premise. It preserves frame return data separately
from output. The private control equations specify its complete action at
`StateT σ Id`. The caller must pass the reached result and snapshot once.

For the producer proof, take zero committed spill from `childFrame` at admitted
non-top entry and maintain it through child execution to return. On failure,
ordinary meter rollback clears pending spill and the signed refund and
restores the reservoir to its baseline. The producer must preserve zero
committed spill through rollback as well. The CALL and CREATE snapshot,
revert, halt and code deposit contracts still apply. Share the operation
bodies wherever the top-level and child routes have the same semantics. The
exact private recursion, wiring the local producers into CALL and CREATE,
and the Q138 precompile adapter handoff remain implementation work. The CALL
copied-window proof uses the separate suspension handoff in R-LOOP-2, not the
F11 settlement evidence.
The returned-child potential bound and strict parent-iteration progress are
separate G2 obligations.

**Private top message settlement (supplied).** The complete `Id` equation
leaves success unchanged. Failure updates the supplied terminal result and
installs the snapshot in the current world, so the reached block and
observations survive. Revert preserves output and uses `restoreStateGas`.
Halt uses the same restoration before `forfeitRemainingGas`, clears the
result output and preserves the frame's separate return data. Both branches
retain the original error. The baseline and committed spill agree with the
incoming meter on all results. At zero committed spill, the complete `Id`
action agrees with `settleNonTop` after erasing its child proof.
`settleTopMessageWith` carries the baseline equality for callers that need it.

**Private ordinary top-message continuation (supplied).** The selector takes
`.loop` from `prepareTopDispatch` with its saved snapshot, reached context and
frame, and reached paid set. Run the supplied `CheckedT` executor once in the
reached world. An internal error or VM fault returns before settlement. A
successful executor return carries its raw terminal frame and the proof that
its state gas baseline fits the transaction reservoir. Settlement preserves
that baseline, so `projectTopLevelOutput` applies its usual refund check and
returns the complete output with the paid set and settled world. The executor
must derive the baseline proof for actual recursive returns. The private
checked routing below binds the corresponding continuation. Trace emission
and fuel guarantees remain open.

**Private checked top routing (supplied).** `processTopLevelThrough` runs
`prepareTopDispatchBounded` once. For a lawful base monad,
`processTopLevelThrough_reached` sends a reached VM fault to the typed checked
channel and otherwise passes the exact dispatch and world to the continuation
in that monad. The complete `Id` equation specializes this law. A typed
preparation halt returns its entry paid set. A selected precompile result
projects the reached certified output. A disabled hit projects empty output on
the reached frame. Both selections proceed directly to the output projector
after preparation. The ordinary and creation branches invoke the supplied
frame executor on the reached frame with the caller's budget. Its successful
terminal proof relates the baseline to the opening meter, which gives the
reservoir bound for the existing projector. Ordinary settlement uses the saved
snapshot from selection. Creation uses the inner snapshot for settlement and
the outer snapshot for deposit and rollback. Internal failures and VM faults
end the action in their existing channels. The private supplied-fetch
scheduler below can serve as the recursive provider. The private
`completeCertifiedFetch` below supplies the concrete fetch. Its installation
in the generic entry is supplied by `processTopLevelChecked`. The configured
Block caller and trace binding remain open.

**Private certified fetch adapter (supplied).** A supplied instruction action
returns the existing `StepResult` and a proof that its reached meter retains
the opening baseline and committed spill. CALL also provides the F10 copied
window proof for every child output. `fetchCertifiedOpcode` handles end of
code and invalid bytes locally and translates the six result constructors
to the scheduler carrier. Under `LawfulMonad`, the whole action erases to
`step` when each supplied producer erases to `opImplementation`.

**Private STOP and JUMPDEST producers (supplied).** After decoding, the
adapter selects the two concrete actions and uses the caller's producer for
all other recognized opcodes. The whole-action erasure law requires the
caller's erasure proof only for the opcodes delegated to it. Its `StateM`
consequence preserves typed VM faults, the reached world and the reached outer
state. A continuing JUMPDEST strictly reduces Φ when its selected tariff is
positive.

**Private JUMP and JUMPI producers (supplied).** The four-opcode selector
extends the STOP and JUMPDEST selector with JUMP and JUMPI. The runner
uses the public EthVmInstructions run laws to establish complete action
erasure for each added instruction. With the delegated producer laws,
`jumpOpcodeFetchErases` and its `StateM` specialization preserve the raw
`step` result, typed VM fault, reached world and reached outer state.

**Private PUSH0–PUSH32 producers (supplied).** A single private width
selector and producer extend the existing control-flow selector. The
EthVmInstructions PUSH run laws establish shortage, paid overflow and
successful continuation for every width. The reached frame retains the
opening baseline and committed spill. With the delegated producer laws,
`pushOpcodeFetchErases` and its `StateM` specialization preserve the raw
`step` reply and reached outer state. The reply retains the reached world
on success and the typed VM fault on error. The whole action agrees with
the raw Nat-window instruction, and Q91 governs the fitting-start premise
for source correspondence.

**Private fixed DUP and SWAP producers (supplied).** The shared paid worker
selects the family and bounded depth. The EthVmInstructions fixed DUP and
SWAP run laws identify the reached action after payment and preserve the
opening baseline and committed spill. With the delegated producer laws,
`fixedStackOpcodeFetchErases` and its `StateM` specialization preserve the raw
reply, reached world and external state.

**Private binary arithmetic producers (supplied).** The shared worker follows
ordered pops, payment and word operation. The erasure law equates the certified
actions with the existing raw handlers. The reached frame retains the opening
baseline and committed spill. With the delegated producer laws,
`basicArithmeticFetchErases` and its `StateM` specialization preserve the raw
reply, reached world and external state.

**Private ADDMOD and MULMOD producers (supplied).** The worker reuses the
certified two-pop sequence after the first pop and proves that the initial
stack edit preserves the settlement coordinates. The private fetch law
agrees with the complete raw reply and reached external state, with the
existing fallback premise for other recognized bytes.

**Private EXP and SIGNEXTEND producers (supplied).** EXP selects its
execution charge from the reached second operand. SIGNEXTEND reuses the
fixed-price worker. The private fetch law identifies the complete raw reply and
reached external state, with the supplied fallback premise.

**Private comparison and bitwise producers (supplied).** The binary worker
checks emptiness before each pop. The unary worker checks emptiness before
its pop. Both use the room left by the pops for the result, preserve the
opening settlement coordinates and agree with the corresponding reference paths.
The corresponding run laws of EthVmInstructions identify the complete raw
actions. With the supplied fallback premise, the private fetch erasure law
preserves the reached raw reply, world and external StateM state.

**Private POP and immediate stack producers (supplied).** POP checks
emptiness before taking the stack. The immediate workers check the reached
depth and DUPN capacity before changing the stack. Stack's public laws
eliminate the unreachable pop, push and swap errors after the relevant
checks. The public EthVmInstructions run laws identify the full raw actions
with their retained settlement coordinates. The supplied fallback still
determines other instructions, and the StateM specialization observes the
complete reply, world and outer state.

**Private context word producers (supplied).** Each of the nine selected
opcodes charges its own configured execution price and retains the opening
settlement coordinates. Payment denial keeps the entry frame. The worker
checks capacity before taking the stack, then pushes the selected word and
advances the PC by one. The existing EthVmInstructions run laws identify the
full raw action. With the supplied fallback premise, erasure preserves the
complete reply, world and external StateM state.

**Private BALANCE producer (supplied).** The producer retains the opening
settlement coordinates. It pops and masks the operand, inserts the cold
address before charging, then calls the existing lifted defaulted account
read after payment. A provider error propagates through that lift. The
EthVmInstructions run laws identify the full raw action. With the supplied
fallback premise, erasure preserves the complete result and StateM state.

**Private RETURN and REVERT producers (supplied).** The producer pops
offset then length, quotes on the original memory, and applies the Q92
charge before expansion and the admitted read. On denial it retains both
pops. On payment, RETURN gives the window to `.stop` and REVERT gives it to
`.revert`. Both retain the PC, frame `returnData`, state-gas baseline and
committed spill. Terminal gas potential is nonincreasing, including when
the charge is zero. The eight public Q92 run laws identify the full
action. With the supplied fallback premise, erasure preserves the result,
world and outer StateM state.

**Private byte-size word producers (supplied).** The worker charges before
converting the selected Nat byte count to a word. It preserves the opening
settlement coordinates and charges the exact price from the potential of
every continuing frame. The private erasure proof uses the public
EthVmInstructions handlers. With the supplied fallback premise, erasure
preserves the full result, reached world and outer StateM state.

**Private transient storage producers (supplied).** The workers charge
only after the required pops, and TSTORE checks static mode before either
pop. The paid State actions read or update the current target’s transient
slot. The erasure proof unfolds the existing public handlers and proves
equality through a local plain reference for their dependent stack matches.
Both workers retain the opening settlement coordinates. With the supplied
fallback premise, the fetch preserves the complete result, reached world
and outer StateM state. EthState owns the surrounding transaction and
snapshot rules.

**Private call-data producers (supplied).** The workers charge only after
the required pops. CALLDATALOAD reads the complete padded word after payment.
CALLDATACOPY writes an admitted window after expanding by exactly the quoted
amount. On denial both retain completed pops and the opening memory. The
private laws preserve the opening settlement coordinates and erase to the
public actions. The fetch law identifies the complete reply, world and
outer StateM state with the supplied fallback premise.

**Private executing-code and return-data copy producers (supplied).** Both
use the full destination expansion quote for payment. CODECOPY writes the
padded executing-code window. RETURNDATACOPY admits its source window before
expanding memory and writing the exact returned bytes. Both preserve the
opening settlement coordinates and advance the PC after a successful write.
The private fetch erases to the existing public handlers, with the supplied
fallback premise for the remaining opcodes. The complete StateM equation
preserves the reached world and outer cache.

**Private ancestor, blob and account word producers (supplied).** The five
providers preserve the opening baseline and committed spill. BLOCKHASH
records R27 only after a successful ancestor selection. BLOBHASH executes its
pure producer when the selected VM action runs. SELFBALANCE, EXTCODEHASH and
EXTCODESIZE retain the existing reached State lookups and their faults. The
private fetch equations preserve the complete reply, world and outer cache
under the supplied fallback equality. The outer caller and general progress
obligations remain in §10.

**Private SLOAD producer (supplied).** The paid storage read uses the
current target and the full 32-byte slot. Erasing the certificate gives
the existing instruction action. The fetch preserves the reached reply,
world and outer cache under the fallback equality. The producer preserves
the opening baseline and committed spill on a returned instruction step.

**Private checked word, MCOPY and KECCAK producers (supplied).** The
checked word workers pay before conversion and stack access. MCOPY retains
both paid memory windows and copies from the expanded source snapshot.
KECCAK issues one query after payment and the exact read, then pushes the
actual reply. These workers preserve the opening baseline and committed
spill on every returned step. Erasing each fetched certificate yields the
raw action with the same reached world and outer cache under the fallback
agreement.

**Private SSTORE, memory-word and SELFDESTRUCT producers (supplied).**
Each fetched certificate records the opening baseline and committed spill.
Each certified action erases to its raw handler, so it returns the same
reached transaction, stack and memory. The intermediate SELFDESTRUCT result
also bounds the terminal gas potential by the opening gas potential. A
private theorem proves this bound at `Id`, but the fetched certificate does
not carry it. Erasure of the fetched certificate preserves the raw action,
reached world and outer cache under the fallback agreement.

**Private LOG fetch (supplied).** Each of the five LOG bytes selects its
own topic count. The instruction's internal result proof gives the
opening baseline and committed spill on a continuation or halt. The
runner packs those facts into `OpcodeCoordinates` and lets the existing
fetch supply the certificate to the scheduler. Erasure gives the whole
selected handler action. The fallback covers opcodes outside the selected
set. Complete fork dispatch and reached payment are separate obligations.

**Private EXTCODECOPY fetch (supplied).** The certified provider keeps
both opening settlement coordinates across payment and the reached State
reads. The runner uses this proof for byte `0x3c` and sends other bytes
through the earlier selection and supplied fallback. The erasure law
compares the complete actions, including a failure of either State read.

**Private CALL-family fetch (supplied).** The certified provider keeps
both settlement coordinates across payment and the reached State reads.
On suspension it also returns the F10 proof for the actual output
window. The four-byte selector passes other opcodes to the earlier
selection and supplied fallback.

**Private complete certified fetch (supplied).** The CREATE and CREATE2
provider retains both opening settlement coordinates on reached
continuations, halts and suspensions. Its action erases to the existing
CREATE or CREATE2 handler. The selector adds these two bytes to the
earlier 151 and proves that every recognized opcode selects an action.
Erasing the full fetch recovers `step`, including rejected opcodes and
the end-of-code case. The public raw frame entry uses this fetch. The
checked top-level entry and G2–G7 proof obligations stay with their
respective owners.

**Raw frame entry (supplied).** `runFrame` selects the complete certified fetch
and maps the terminal certificate to its `FrameResult`. A terminal return keeps
all reached fields, and the raw entry retains the checked VM and fuel error channels.
The caller gives the starting frame fuel and the budget function used at reached
ordinary child entries. The entry begins at the frame loop after message
preparation. Checked top-level wiring and installation of the B11 policy
remain open.

**Private scheduler for a certified fetch (supplied).** The fetch certifies
that each terminal, continuing or held frame retains its opening baseline and
committed spill. A CALL suspension also carries strict depth, stack room and a
copied window that fits for every possible child output. CREATE carries depth
and stack room. Zero fuel returns the existing internal error before fetching.
Each reached fetch consumes one unit, including a terminal fetch. The next
frame or a resumed parent uses the remaining fuel.

An ordinary child starts a new budget on its reached entry meter. A CALL
that completes in the precompile selector uses its certified result. During
ordinary execution, the baseline and committed-spill equalities compose along
the reached frames. For CALL and CREATE they transport the entry's zero
committed spill to the terminal, allowing settled child return through F11.
CALL resumes using the actual output and its window proof. CREATE settles the
init result against the saved inner snapshot and passes it to deposit and
parent resume against the saved outer snapshot. VM faults and checked errors
propagate before those continuations. The top adapter uses the reached
opening budget and returns the terminal baseline equality to the checked
router. The mutual recursion decreases the remaining depth at a child
handoff, the stage at the entry-to-loop handoff, or fuel at a parent iteration.

**Private nested creation preparation (supplied).** The stage takes the held
parent frame, the creation request and its existing depth proof. It saves the
outer snapshot from the supplied world, which is the reached world of the
suspension when used by a caller. The ordered reset uses the State operations
for storage clear, the created-account observation and nonce increment. The
ordinary entry action then saves the inner snapshot from the reset world and
handles endowment. Its successful result keeps the complete reached frame and
world, with an ordinary proof that the child meter is unchanged.

A lawful-monad law erases the certificate to the complete action with the
same resets and entry transfer. An `Id` success law identifies the worlds at
each reset and both snapshot boundaries. Marking creation leaves the reversible
record unchanged. An `Id` failure law identifies the same typed fault at the
reset or the reached entry transfer. It does not return a world or synthesize a
snapshot. Init execution, failure rollback, the caller's selection of the
snapshots and the withheld-grant proof remain separate.

**Private non-top code deposit (supplied).** The stage reads the code size
limit, Keccak word price and state byte rate from the supplied config.
A denied state charge returns the meter after the execution charge.
The ordinary-failure action matches `settleNonTop` in `Id` on the complete
returned child and world, using that cut-point meter and the supplied outer
snapshot. A previously failed init keeps its already settled child and
restores the outer snapshot without quoting. Failure preserves the frame's
separate return data.

On success the stage runs one Keccak query on the exact output bytes, then
calls State `setCode` with the returned digest and those bytes. A reached
typed State fault remains an outer fault. Both successful and ordinary
failed returns preserve the init result's baseline and committed spill,
and do not increase its potential. The result carries these facts along
with its child settlement proof. The stage does not derive the init
result's withheld-grant bound or select a snapshot, execution policy or
top-level settlement route.

**Private CREATE parent resume (supplied).** The complete action runs deposit
on the supplied world using the outer snapshot in the preparation. An ordinary
returned child, including a rejected child, reaches the existing pure resume.
The resumed frame retains held memory, advances the PC once and records the
result word and return data. A typed installation fault retains the reached
base effects and ends the action in the VM fault layer. With a lawful base
monad, erasing the returned proof gives the complete deposit-then-resume action
with the same frame and reached world.

The returned parent retains its held baseline and committed spill. Its
potential is at most the held parent's potential plus the settled init's
potential. An init bound by the requested grant also bounds the child after
deposit. If the held potential plus the grant and CREATE access price fits
within the opening potential, the returned parent's potential plus that price
fits too. Positive selected access price gives strict decrease. The caller
supplies the suspension, preparation and settled init for the same reached
creation, and relates the held meter to the opening meter.

**Supplied entry-kind carrier.** `ExecKind` has exactly the three nullary
constructors specified in §5, with exhaustive dependent elimination and pairwise
disjointness checked by private ordinary facade clients. There are no parameters
and no authored instance, default or observer. The `Exec` relation and execution
laws, the D13 and F11 producer proofs, and G2–G7 remain open.

**Checked control storage (supplied).** §3/§5 own exactly `InternalError` with
`fuelExhausted (depth : Nat)`, `CheckedResult` and `CheckedT`, with ordinary
inductive infrastructure and no authored public law/default/instance package.
Private facade proofs preserve arbitrary complete payloads, both exact alias
unfoldings and the entire underlying `m` action without a Monad, KeccakQuery or
lawful-monad premise. Local Id binds exercise distinct short-circuit channels.
F11 uses the internal settlement proof described above. Actual caller
propagation, checked execution wiring, B11 policy installation, G2–G7 and
O11 guest projection remain open.

**Checked VM action routing (supplied/discharged; F14).** `RunM` is the
class-free alias in §5. The sole public law `runVmChecked_eq` is the complete
literal equation, for every supplied Monad and arbitrary whole values:

```lean
runVmChecked action world = (do
  match ← (action.run world).run with
  | .error vf => pure (.ok (.error vf))
  | .ok (.error i, _) => pure (.error i)
  | .ok (.ok a, after) => pure (.ok (.ok (a, after))))
```

One base bind runs the action and one pure returns the selected checked result.
No lawful-monad premise is required; no map replacement or successful-result
observation for arbitrary m follows. At Id the complete three routing results
hold by reduction, retaining the updated world only on success. Base failure or
absence remains in m, without reclassification as InternalError or a rollback
claim. The Q138 precompile adapter has its own erasure law, which a private
client lifts through `runVmChecked` (below).

**Raw RunnerEnv storage (supplied).** §3/§5 own the exact three-field record,
with ordinary generated structure support and no authored public law package.
Private facade proofs retain arbitrary complete fields, reconstruct the record
and update each whole field independently, preserving the other fields exactly.
The table includes its actual domain/certification proofs; clients obtain its
existing generic factorization witness and exact Id consequence through Core's
public contract. This storage introduces no effects, hash query, failure,
coherence/global invariant, KeccakQuery or lawful-monad premise. It establishes
no successful createEvm copy, child inheritance, emission, installed-table/config
assembly, transformer/dispatch/settlement bridge, F11 producer proof or G2–G7 result.

**Supplied budget definitions.** For every raw meter `m` and every `n : Nat`,
`phiBudget m = m.phi + 1` and `constBudget n m = n` by their ordinary definitions.
The alias accepts ordinary `GasMeter → Nat` callbacks without Monad, Keccak, WF or
local proof premises. Every field is unrestricted, including signed refunds and
independent reservoir/baseline/spills. These are pure total observations, with no
failure channel or state effect. Private clients derive positivity, constant-input
independence and potential-equality transport; `addRefund_phi` and
`drainStateGasReservoir_phi` give the corresponding unused-field cases without
unfolding Core semantics. No public equation theorem, monotonicity, execution,
termination or fuel-adequacy result is added. The remaining laws below are planned.

**Context construction (F8, supplied for top-frame preparation).** The private
whole-construction law for a successful Id `createEvm` result gives
`ctx.config = env.vm` and `ctx.systemAddress = env.systemAddress`, with both
environments and the original transaction target. The jump destination map uses
the acquired code. Both child constructors preserve `systemAddress` exactly
(EthVmInstructions §7). Actual child transport and `processCall` emission remain
open, including when `processCreate` delegates to it. Intended block assembly
supplies `env = cfg.runnerEnv`. Pinned-source refinement then selects Fork's
pinned value and the separately coherent F20 topic. This adds no admission
predicate on arbitrary raw RunnerEnv/FrameCtx, Step/Exec, independent gas laws or
StateT actions.

**Private ordinary segment (supplied).** One structural recursion follows the
reached continuations. At a boundary, a pure completion function takes the
residual fuel and the indexed result. The identity specialization preserves
the complete reference action with `[Monad m]` and `[KeccakQuery m]`. The
counted specialization also returns the fuel left after the boundary fetch. At
`Id`, the zero and successor equations characterize the complete action
through `runVmChecked`. A VM fault keeps its exact payload inside the checked
result. A successful frame exit or suspension keeps the exact reached world.
Increasing fuel preserves a completed result of the uncounted identity
specialization, including a typed VM fault. For a counted run whose checked
result is `.ok`, increasing fuel preserves the complete fault or the exact
indexed boundary and reached world. A boundary's residual increases by the
added fuel. The segment stops at the first child request. The counted CREATE
stop projection preserves the reference terminal frame, output and reached
world. Increasing fuel keeps them and adds exactly the extra fuel to the
residual. The composed caller still supplies settlement, child execution,
resumption and the per-frame policy.

**Structural** [T]: the mutual definition is accepted by `termination_by` with the measure of R-TERM-1 (G3). No `partial`, no global fuel, no helper without its own measure.

**Settlement** [C]: after `processCall`/`processCreate` returns `r` with `r.error = some _`: for non-top frames, `ChildSettled r.frame true` (spill 0, refund 0, reservoir = baseline, committed spill 0 for non-top frames), the transaction state equals the snapshot taken at entry of that call (processCall) or of the create (processCreate), and observations are a superset of those at entry (EthState). On `r.error = none`, the non-top child satisfies `ChildSettled r.frame false`. Top-level settlement has its separate entry/committed-spill law. Halts additionally have `r.frame.gasMeter.gasLeft = 0` and `r.output = ∅`.

**Φ obligations for configured Amsterdam** (B11, G2). The configuration owner supplies `env.vm = STFSpec.Fork.Amsterdam.vmConfig`. The tracked integration proofs remain open.

- *Frame non-increase.* Every reached child satisfies `Φ(final meter) ≤ Φ(entry meter)`. The induction uses EthVmInstructions' gas-progress lemmas, EthVmCore's Φ table, and settlement. Restoration preserves Φ. Forfeiture and code-deposit payments preserve or decrease it.
- *Whole-iteration progress.* At each reached CALL or CREATE suspension, the held parent's Φ plus the actual child grant is less than the opening Φ. Use the child return and resume bounds to prove that every continuing iteration, including one that runs a child, decreases Φ by at least 1. A terminal step may preserve Φ. The extra unit in `phiBudget` allows that fetch.
- *Top frame.* Measure the entry meter after preparation payments. The top frame's Φ includes committed spill, which never increases.

**Fuel guarantees** (the four of ARCHITECTURE §5.5; G4–G7), stated at `m := Id` and quantified over well-formed inputs (`Wf` frames and meters, a `VmWorld` satisfying EthState's invariants):
1. *Soundness* [T/R]: `processCall env b ctx f w = .ok (.ok r, w') → Exec env .call ctx f w r w'` for **every** policy `b`.
2. *Completeness* [T]: `Exec env .call ctx f w r w' → ∃ N, ∀ n ≥ N, processCall env (constBudget n) ctx f w = .ok (.ok r, w')`.
3. *Fuel monotonicity at fixed semantic gas* [T]: `processCall env (constBudget n) ctx f w = .ok (.ok r, w') → processCall env (constBudget (n + k)) ctx f w = .ok (.ok r, w')`; similarly for pointwise-larger policies.
4. *Fuel sufficiency* [T]: `env.vm = STFSpec.Fork.Amsterdam.vmConfig → processCall env phiBudget ctx f w ≠ .ok (.error (.fuelExhausted _), w')` for all `w'`, including executions ending in revert, exceptional halt or EVM out-of-gas. Carry this bound through `processTopLevelChecked`. G7 separately asks for internal-error freedom of the complete checked byte entry, `∀ input, ∃ out, runStatelessGuestChecked input = .ok out`.

B11's configured stability target takes two policies, each satisfying `∀ meter, meter.phi < budget meter`. Fix the Amsterdam environment, block, transaction, paid set, opening world and memo. Both policies give the same complete checked result and reached memo. The result retains the returned VM fault or the successful value with its reached world. The raw entry still accepts supplied policies.

Completeness gives an adequate threshold, while sufficiency identifies a computable policy. Agreement with `Exec` is the soundness obligation. These guarantees keep semantic gas fixed because changes to gas can affect GAS and call forwarding.

**Resume and depth** [C]: `childCtxOf*` produces `depth + 1 ≤ 1024`; the EELS depth guard is provably dead (R-CALL-1).

**Message-entry preparation (supplied).** A private literal run equation
covers arbitrary supplied contexts, frames and worlds under `Monad`. Return the
entry snapshot with the complete original frame and world when transfer is
not selected or the value is zero. On the nonzero transfer route, use the
existing `liftState (moveEther ...)` without a self-transfer shortcut.
Its fault returns no frame or world and retains the underlying effects already
reached. Its success returns the reached world and the original snapshot.
For a distinct sender and recipient, use the supplied `ctx.systemAddress` and
reached `world.tx.block.consts.transferTopic` to append a log with
`emitTransferLog`. All other frame fields remain unchanged. The helper adds no
hash query, execution or state charge, depth check, dispatch or rollback.

**Top-level value-transfer charge (supplied).** The private complete
run equations give the zero-value result under `Monad` and the nonzero
liveness cases at `Id`. The generic action agrees for configurations
with the same `stateCosts.newAccount`, regardless of unselected fields.
A successful charge preserves baseline, refund and committed spill.
Use EthVmCore §7 for affordability and the exact reservoir and
pending-spill change. The R-TOP-2 proof still has to establish the
preparation-meter conditions for the actual call.

**Raw precompile adapter (supplied).** `runPrecompile` binds `p input f.gasMeter` and returns the branch via `pure`. Success replaces the complete meter and sets the output with an empty error. Halt replaces the meter with `forfeitRemainingGas (restoreStateGas f.gasMeter)`, using the zero-pending-spill postcondition of the restore. The reservoir returns to its baseline, execution gas, pending spill and refund become zero, and the baseline and committed spill are retained. Output is empty and the error is `.halt e`. Both branches preserve every other frame field, including `returnData`. The halted result is equal for two entry meters related by changing only execution gas. At Id, Q83 bounds successful installed actions and shows that their returned meters differ only in execution gas. The arbitrary-monad equation retains underlying effects and failure. These checks are private Conformance clients.

**Q138 precompile adapter (supplied).** `runCertifiedPrecompile_erases`
proves erasure to `runPrecompile` followed by the same lifted restore on
halt, with the same supplied world and snapshot. The table's `meter_law`
factors the selected action through `MeterOk` results. For those results,
`MeterOk` makes the minimum equal to the reported execution gas and
identifies the other meter fields with the entry. Lawful map and bind
then give equality of the complete actions. The law preserves the frame,
output, original halt, underlying effects or absence, and returned world.
A private client lifts the equality through `runVmChecked`. The executable
action does not extract a witness from the logical existential. The law
neither assumes nor proves that the underlying action returns.

The local return retains the entry baseline for a top caller. For a non-top
caller, zero entry committed spill gives `ChildSettled` for the exact
returned frame and error. The opening bound gives the separate potential
bound for that frame. These facts do not prove the reached premises. The
private selector supplies the local entry handoff below. The composed caller
proofs remain open. See `interpreter.py:432–436,467–468`.

**Private message selection (supplied).** The four `Monad` branch equations
cover an absent code address, a table miss and both hit branches. The
ordinary handoff keeps the snapshot from before transfer, not a snapshot of
the reached world. The disabled tag carries no result payload. Its
certificate keeps the exact reached frame and separately supports the
zero-spill non-top return and the opening grant bound. In the reached
source constructors, output and error are initially empty. A disabled hit
does not overwrite stale output or error on an arbitrary Python frame.

The complete prepared-action erasure under `LawfulMonad` agrees with the
raw selection after the same transfer. It preserves the world, original
snapshot on an ordinary handoff, complete returned frame and output on
precompile completion, and underlying effects or absence. An outer
transfer fault is passed through unchanged. This law does not classify
the corresponding Python exception. The frame transfer log can remain
after a local halt. Top output and child incorporation discard failed
logs at their respective boundaries. The selector neither executes the
ordinary loop nor supplies the composed caller, reached F11 premises or
whole-call progress.

**Private checked message continuation (supplied).** Run the same transfer
once. On success, rebuild only the reached frame's unchanged opening
meter and retain its equality proof, the original snapshot and the
reached world. The transfer-log equations preserve that field. Use the
existing selector once on the reached frame. Under `LawfulMonad`, dropping
the proof gives the complete `prepareAndDispatch` action, including nominal
preparation faults and base-monad failures. This introduces no extra
admission check. An ordinary handoff has no finished result. For a disabled
or enabled completion, transport zero opening committed spill and the
opening potential bound separately through the meter equality. Apply
`toNonTop` for F11 and `returned_le_grant` for the additional bound, retaining
the exact selected result. The reached premises and actual caller proofs
remain open.

**Private top dispatch handoff (supplied).** The complete `Id` equation for
`prepareTopDispatch` binds checked preparation before inspecting the creation
flag. A typed halt returns the original paid set and the restored world. A
successful creation retains its context, opening frame, paid set and world
for R-CRE-1. A successful call uses that world for `prepareMeteredDispatch`;
its result carries the original opening frame and reached selection. The
private handoff leaves execution and final output projection to the caller.

**Generic checked opening (supplied).** The authorization loop keeps the
reached reservoir and execution-potential bounds. Each execution debit
decreases potential by exactly its amount, each state debit preserves it,
and F12 commit preserves it when moving pending spill to committed spill.
The actual creation or call preparation carries the bound across its
selected charges. Delegation resolution keeps its account read, code read
and chosen payment. The existing message transfer meter equality passes
the bound to the actual selected frame.

The entry meter has zero spill and potential equal to the execution
grant. Each reached creation or call branch carries its actual configured
context, the reservoir bound on its baseline, and potential at most that
grant. The complete erasure in a lawful base monad gives the original
checked preparation and dispatch, including typed halts, outer faults,
the reached world and effects. Terminal execution and the combined
returned gas and signed credit bounds remain caller obligations.

**Private top-level creation stages (supplied).** R-CRE-1 takes the reached
top context and opening. It shares destination reset and message preparation
with the nested creation stage. Its lawful erasure keeps the two snapshots,
complete frame, reached world and failure order. R-CRE-2 takes the supplied
init result whose baseline fits the supplied reservoir. Settle the init
against the inner snapshot before deposit. Restore the outer snapshot on a
prior init failure or a denied deposit, keeping the created observation.
Apply the existing ordered prefix and size checks, execution charge and
state charge. Installation uses the bytes of the returned code and the
digest of its single query. A reached State fault stays in the VM fault
channel. The lawful erasure keeps the complete settle-then-deposit action,
including both failure and world observations. Actual init execution and its
caller projection remain open.

**Authorization recovery (Q129, supplied).** The operation follows the
R-AUTH-1 branches in `eoa_delegation.py:132–152` at `59c1473d`. The two
queries consume their supplied answers in order. The first is the signing
digest for the pure recovery call. The second determines the returned
address. `Address.toBytes_ofNat_toNat` gives the exact 20-byte suffix.

**Authorization validation (R-AUTH-2, supplied).** The validator lifts
the raw recovery action into `VmM`. A signature error becomes `none`
before the first authority insertion. Once recovery succeeds, an
ordinary code or nonce rejection retains that insertion and both
reached State reads. An outer State error propagates through
`liftState` with its exact payload and suppresses later reads.
`RunnerEnv` provides the guided runner entry signature. The validator
reads the block chain ID and obtains account and code data from the
current world.

**Authorizations and commit (F12).** Each successful execution charge
preserves the reservoir, baseline and refund. Each successful state
charge preserves the baseline and refund and decreases the reservoir
or leaves it unchanged. These facts transport the returned implication
through the authorization loop, including skipped and rejected items.
The supplied `createEvm` branch applies it to the entry proof before dispatch preparation.
The private `prepareAuthorizedOpening` uses the same fold and commits
only on success. Its committed meter's baseline and reservoir are
both the fold's reached reservoir. The result carries their equality.
Under `LawfulMonad`, erasing that proof gives the complete original fold
action with the same commit, authority and paid-write sets, typed halt,
outer fault, reached world and underlying effects. A second private
equation composes the certificate with the existing dispatch preparation
on the nonempty branch of `createEvm`.
A consumer that accepts inconsistent entries needs its own evidence to
obtain an unconditional result bound from those calls.
`createEvm` requires that entry proof on every nonempty authorization
branch. This is a sufficient domain for the reached commit assertion.
Normal EELS can accept raw entries whose authorization charges repair
the bound, or halt before the assertion, on a wider nonempty domain.
The selected wrapper covers the bounded R-TOP-1 entry.

The supplied `setDelegation` fold carries proofs that the current
baseline and refund equal the entry values and the reservoir has not
increased. The returned subtype needs only the local implication from
the entry bound to the returned bound. It can return a complete raw
meter even when the input bound is unavailable.

`Internal.setDelegation_stateGasLeft_le_of_success` gives the
reservoir inequality for the meter actually returned by a successful
`Id` invocation. `Internal.createEvm_stateGasBaseline_le_of_success`
bounds the returned frame's baseline by the entry meter's baseline.
On the nonempty branch, commit uses the reached reservoir, which is at
most the entry reservoir and therefore at most the entry baseline by
F12. The reached creation or call preparation preserves the selected
baseline. The empty branch uses the entry baseline directly.

The only typed authorization halt is `outOfGas`. A reached State fault
uses the outer VM fault channel. R-TOP-2 restores the snapshot and
state gas after a typed preparation halt, including a halt in later
call preparation after a successful authorization commit. The claim
that `AUTH_BASE` is charged at most once per authority and never credited
back still needs its production proof (`eoa_delegation.py:253–258`).

**Checked preparation-halt projection (Q137).** The paid-write
set can change before a later preparation halt
(`eoa_delegation.py:298–319`). The source halt handler restores
transaction State but not the separately retained environment set
(`interpreter.py:267–288`). The checked Lean pair instead uses the entry
set as specified in R-TOP-2.

`Internal.prepareTopLevel` returns the complete prepared context, frame
and reached set, or the complete settled halt and entry set. It uses
the bounded entry meter and the State snapshot operation directly.
`prepareTopLevel_run` gives the complete single-`createEvm` action
for a lawful base monad, including the reached world and both result
channels. The settled refund is exactly zero, so the source cast
cannot fail at this boundary. This helper dispatches no frame.

Compare the pinned ordinary and system halt routes through the returned
transaction output, restored State and reached read observations. Only
`set_delegation` reads the set (`eoa_delegation.py:298`), and neither
caller observes it after that halt
(`src/ethereum/forks/amsterdam/fork.py:709–721,774–780,965–1001,1051–1093`).
The system constructor also supplies no authorizations (`fork.py:750–772`).
This projection does not assert equality with an arbitrary caller's
retained mutable source alias. It does not change set use during preparation or
the set propagated by successful preparation (R-TOP-3). An outer `VmFault`
or checked `InternalError` does not return the preparation-halt pair.

**Dispatched output projection (R-TOP-3).**
`projectTopLevelOutput_error_iff` states that a negative refund or a
refund whose Nat view is at least `2^256` gives the existing conversion
fault. Only the fitting branch computes signed state usage.
`projectTopLevelOutput_ok` gives all eight fields with both refund bounds
and the returned baseline bound. Success keeps logs and deletions.
Revert and halt clear both and still use the frame result's output,
not the frame's last child return data.

For the private selected message result, `MeteredDispatch.projectSelectedTop?`
uses the preserved meter equality and the selected certificate's baseline
equality to supply the projector's proof from the opening bound. It needs
no F11 or return-grant premise. Its three equations preserve `none` for
an ordinary handoff, project the complete reached disabled result and
project the exact certified enabled result. Neither selected equation
removes the refund check, and neither replays the message action.
Successful `Id` checked preparation passes its actual initial meter to
`createEvm`. That meter's baseline equals the transaction reservoir. The
reached dispatch keeps the bound on creation and call openings.
`reachedCallProjection` uses that observation to supply the selected
projection's local proof. The private checked router uses the bounded
preparation. Actual recursive dispatch, tracing and the refund range after
a successful return remain open (R-TOP-3).

**Authorization creation fault (Q121).** A reached creation entry to
`setDelegation` fails through `VmM` on any raw meter. The supplied
`createEvm` reaches it only with a nonempty list in its F12 entry domain.
The private Id law gives the exact outer fault. Empty-list creation bypasses
authorization and proceeds with ordinary frame preparation. The future
`processTopLevelChecked` must construct the F12 bound and forward the fault. The outer result carries no returned
world or frame. R-TOP-2 handles only a typed preparation halt and the
checked runner retains its separate `InternalError` channel. The
Block adapter and the proof for the actual decoded caller belong to
EthBlock §7.

**Relational view for consumers** [R]. The target relation `Exec` is
deterministic. For configured Amsterdam, per-transaction refinement targets
`processTopLevelChecked` under `phiBudget` with guarantee 4.

### Informal correctness argument

**Claim.** Completed checked runs implement Exec; sufficiently large fuel reproduces any finite Exec derivation; larger fuel at fixed semantic gas preserves the result. Under whole-iteration gas progress, phiBudget never exhausts internally.

**Premises.** Source-correct step/resume functions, snapshot and settlement contracts, shared precompile meter_law, bounded logical depth, and the unproved whole-CALL/CREATE potential inequality.

**Argument.** Structural termination uses the lexicographic depth/stage/fuel measure: loops decrease fuel, while child recursion decreases remaining depth. Soundness follows by induction over the checked run, appending the corresponding Step/child/settlement derivation. For completeness, a finite Exec derivation has finitely many frame iterations; choose a budget exceeding their maximum and induct over that derivation. The same induction shows monotonicity because extra fuel is observed only by the exhaustion guard. For computable sufficiency, strengthen the induction with child-final Φ ≤ child-entry Φ. Every continuing step, including a child round trip, must reduce the parent's Φ by at least one after accounting for withholding, stipends and returned gas. Thus at most entry Φ continuing iterations plus one terminal iteration are needed. Exceptional halts and reverts are terminal cases; they are semantic results, not internal fuel exhaustion. Restore only TxRevertible and retain observations.

**Open obligations.** Complete the measure, every call/create/preflight/settlement inequality and all four actual theorem statements. Numeric schedule positivity alone does not prove whole-iteration progress. Propagate InternalError through every caller before claiming the guest's O11 branch unreachable.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Supplied entry-kind seam:** the Runner facade exports the owned `ExecKind`;
  Conformance imports its private constructor/elimination/disjointness clients.
  Consumers reuse this carrier when the prospective `Exec` interface is defined;
  its exact relation form and every execution/termination obligation remain open.
- **Supplied budget seam:** reuse the existing `EthVmCore.GasMeter` and its `phi`
  directly; the public Runner facade exports the three policies and EthConformance
  imports their private clients and guards. Callbacks accept every raw meter.
  `runFrame` uses the caller's policy at reached ordinary CALL and CREATE entries.
  The checked top-level entry also uses the supplied policy at its reached opening meter.
  The configured Block caller and O11 guest guarantee remain open.
- **Supplied checked-carrier seam:** the Runner facade exports `InternalError`,
  `CheckedResult` and `CheckedT`; EthConformance imports their private clients. The
  F14 RunM/runVmChecked adapter and ordinary equation are supplied. The raw
  frame entry keeps the checked result channels and uses the F11 producer in
  ordinary children. The checked top-level entry retains those channels.
  Configured caller propagation and O11 projection remain open.
- **Depends on:** `EthVmInstructions`, `EthCurve` (secp256k1 recovery for EIP-7702 authorities, D26; the runner calls `secp256k1Recover` directly, as EELS does).
- **Used by:** `EthBlock` (`processTopLevelChecked` for user and system transactions; `TransactionOutput`), transitively `EthFork` (supplies `RunnerEnv`: the precompile table from `EthPrecompiles`, one `VmConfig` and `systemAddress` through BlockConfig.runnerEnv; recovery is a direct `EthCurve` call).
- **Seams:** consumes `step`, the request/resume operations and delegation resolution (EthVmInstructions), the meter and settlement laws (EthVmCore), EthState snapshot/restore and account operations; provides the transaction-level execution function and the four fuel guarantees. Cross-module invariants relied on: `EthBlock` validates the transaction before calling (intrinsic gas affordable, sender balance and nonce, `is_create → authorizations = ()`); `EthFork`'s table satisfies `lookup_iff`/`meter_law`. Guaranteed: settlement post-conditions above; `InternalError` is the only non-`VmFault` failure.

## 9. Open decisions

- **D13** (call-frame structure): recursion, EELS-shaped, is specified; an explicit continuation stack would need a measure over the whole stack. The fuel-adequacy investigation ([REVIEW §7](../REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) G2–G7) decides.
- **D5** (broad scope, monad-parametric): the runner, `recoverAuthority` and `runPrecompile` are in `m`; `CheckedT` and `runVmChecked` return in `m` (F14).
- **D14** (accepted): O8/O9/O11 as used here. EthVmCore R-EXC-2 owns the
  named VM diagnostics. CONTRACT O13 owns classification of guest faults.
- **D17**: accepted; this module is the only recursive one.
- **D22/D23**: snapshots are persistent `TxRevertible` values; `created_accounts` and read observations survive restore.
- **D24**: child logs merge as a rope append.
- NEW-VM-5: resolved by D26 (DECISIONS Q27).
- **NEW-VM-6** (DECISIONS B11, Q28) records the configured Amsterdam policy and stability domain. The generic checked entry takes an explicit policy. Installation and the tracked G2–G7 proofs remain open.
- **Q137** (accepted): R-TOP-2 fixes the checked result's entry set on a
  typed preparation halt. R-TOP-3 retains the successfully prepared set
  on the dispatched path. §7 owns the pinned caller-outcome projection.
- **Q138** (accepted): R-LOOP-3 specifies the checked runner's precompile adapter.
  Section 7 supplies the local adapter and its erasure law, and §10 tracks
  the remaining composition.
- **F11** (adopted): carry the settlement proof at the internal non-top
  CALL/CREATE return (§7). The local producer `settleNonTop` and the Q138
  precompile adapter's local return `toNonTop` are supplied.
  Snapshot selection, wiring them into CALL and CREATE and the end-to-end
  proofs remain open.

## 10. Gaps

- **Top-level value-transfer charge.** The helper uses the shared Q132
  price, and `createEvm` calls it in call preparation. The local R-TOP-2
  rollback is supplied. Prove its reached source premises in the checked
  caller.

- **Authorization meter transport (F12):** the standalone `createEvm` uses
  the supplied conditional certificate at commit. The generic checked
  opening also carries the reached reservoir and potential bounds.
  Prove the reached State and partial-meter conditions needed for R-TOP-2
  and its source agreement in the checked caller.

- **Authorization fold in the runner:** `createEvm` composes `setDelegation`
  with frame preparation. `Internal.prepareTopLevel` restores the saved writes
  on a typed halt. The checked top-level entry uses this preparation. General
  reached State and authority-set correspondence remains open.

- **Checked preparation-halt paid-write result (Q137):** the internal helper
  supplies the checked pair in R-TOP-2 and returns the successful preparation
  unchanged. The private checked router passes the reached creation and call
  inputs to the supplied frame executor. It returns the entry or prepared paid
  set with the projected result. The private fetch adapter supplies the byte
  and result routing. STOP, JUMPDEST, JUMP, JUMPI, PUSH0–PUSH32, DUP1–DUP16,
  SWAP1–SWAP16, the eleven arithmetic opcodes, the fifteen comparison and
  bitwise opcodes, POP, DUPN, SWAPN and EXCHANGE have concrete fetch proofs.
  The same private fetch covers
  ADDRESS, ORIGIN, CALLER, CALLVALUE, COINBASE, TIMESTAMP, PREVRANDAO, CHAINID
  and SLOTNUM. BALANCE has the same private fetch proof, including its paid
  account read. RETURN and REVERT have private fetch proofs for the ordered
  pops, Q92 charges and terminal output. CALLDATASIZE, CODESIZE,
  RETURNDATASIZE and MSIZE have private fetch proofs for the Q94 and Q130 paid
  size words. TLOAD and TSTORE have private fetch proofs for the ordered pops,
  payment and transient State action. CALLDATALOAD and CALLDATACOPY have
  private fetch proofs for the paid padded reads and the admitted copy.
  CODECOPY and RETURNDATACOPY have private fetch proofs for ordered pops,
  payment, the respective source windows and the reached copy or bounds fault.
  The same private fetch covers BLOCKHASH, BLOBHASH, SELFBALANCE, EXTCODEHASH
  and EXTCODESIZE, including reached ancestor and State effects. SLOAD has the
  same fetch proof for its reached storage read and warmth. The private fetch
  also covers GASPRICE, NUMBER, GASLIMIT, BASEFEE, BLOBBASEFEE, PC, GAS, MCOPY
  and KECCAK. It also covers SSTORE, MLOAD, MSTORE, MSTORE8, SELFDESTRUCT,
  LOG0–LOG4, EXTCODECOPY, the four CALL-family opcodes, and CREATE and CREATE2.
  The private `completeCertifiedFetch` therefore selects a certified action
  for every recognized opcode and needs no supplied producer.
  The SSTORE and SELFDESTRUCT producers restate private helpers of
  EthVmInstructions. From `STFSpec/Vm/Instructions/Sstore.lean` they restate
  `payCharges`, `readChargeWrite`, `sentryPrice`, `afterPops` and
  `pop_failure_impossible`. From `STFSpec/Vm/Instructions/Selfdestruct.lean`
  they restate `recordSweep`, `logKeepsMeterAndPc`, `recordSweepMeterAndPc`,
  `afterPaid`, `afterPaid_run`, `requiresCreation`, `payAndSweep`,
  `completeQuote` and `afterPop`. Exporting a shared owner for these helpers
  remains open. Install the checked top-level entry in the configured caller
  and prove the pinned ordinary and system projections with the reached reads
  and restored State. Q137 specifies the returned set at the call boundary.

- **Authorization creation fault (Q121):** the standalone wrapper proves the
  exact reached outer fault at Id and the empty-list bypass. Prove the reached
  correspondence through `processTopLevelChecked` and EthBlock's decoded caller.

- **Core settlement assertion boundary:** EthVmCore §3/§5/§7 supplies the raw
  ChildSettled predicate and constructive Decidable instance. EthVmInstructions §7
  supplies the committed-spill clause at child entry. The local terminal
  producer is supplied. The supplied-fetch scheduler uses the reached CALL
  snapshot and the two CREATE snapshots, transports the entry's zero committed
  spill, and passes the proof-carrying settled result to resume. The private
  `completeCertifiedFetch` carries the settlement-coordinate and F10
  copied-window premises for every recognized opcode. The generic top-level entry
  uses it. The configured caller, the opening bound of `returned_le_grant` and the general child-return
  Φ bound still require caller proofs (G2).

- **Creation wiring (R-CRE-1/2).** The private stages in §7
  prepare a supplied suspension and resume its parent after deposit. The
  private scheduler connects init to those stages through a supplied fetch.
  The private top router uses the same scheduler for init before deposit and
  output projection. Bind the concrete fetch and discharge its grant and
  held-frame premises, source agreement, oracle and resource obligations.

- **Checked carriers are supplied:** §3/§5/§7 own the minimal source-free error/result/transformer shapes and private complete facade clients. RunM/runVmChecked and their sole ordinary routing equation are supplied in §3/§5/§7. Caller propagation, checked execution wiring, B11 policy installation and guest projection remain open. End-to-end F11 and G2–G7 proofs remain open, including exhaustion unreachability.

- **Q138 precompile adapter.** The local R-LOOP-3 action, lawful erasure
  and local F11 and returned-potential facts are supplied (§7). The private
  selector supplies the local message-entry and snapshot handoffs. Its
  checked continuation transports the two separate opening premises to
  selected non-top completions. Installed tables and provider proofs,
  routing through the composed caller, reaching those premises and
  composing settlement and returned-potential proofs remain open. F10,
  F11 and F14 caller proofs, D5 coupling and G2–G7 remain separate.

- **Output records and child outcome conversion are supplied.** §3/§4/§5/§7 own
  the records, proof-taking adapter and private facade clients. The raw
  frame and checked top-level entries supply explicit-budget recursion.
  Configured caller wiring, fuel, resource and readiness gates remain open.

- **Raw RunnerEnv is supplied:** §3/§5/§7 own its exact three-field Monad-only storage and private complete facade clients. Top-frame copying is supplied. Configured top-level invocation, composed F11 proofs, D5 coupling, fuel, resource and guest/readiness remain open.

- **F8 immutable address transport.** EthVmCore §3/§7 supplies the transfer-log
  helper. EthVmInstructions §7 supplies local CALL and CREATE inheritance. The
  supplied `createEvm` copies the raw `RunnerEnv.systemAddress` storage.
  Message-entry preparation supplies local emission, zero and self-transfer
  suppression, and independent address and topic controls. Wiring through
  user and system entry, nested CALL/CREATE and `processCreate` to
  `processCall` remains open. Check complete emitted logs through those
  callers and their discard after child success and outer revert or halt.
  G2–G7, S2, F20 lifetime and resource obligations remain separate.

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Recursive runner termination.** The private ordinary segment terminates
  on its supplied fuel and stops at the first child suspension (§7). The
  supplied-fetch scheduler uses the staged measure. Prove that a complete
  concrete parent iteration, including child execution and resume, decreases
  Φ. G2–G7 remain open for the composed runner and guest.
- **Configured frame progress.** For the B11 policy, the runner proof needs a
  strict Φ decrease on each reached continuing iteration and the grant, return
  and resume bounds for CALL and CREATE, including the stipend returned
  through `restore_child_gas` or granted inside `sub_call`. G6 tracks their
  installation in the configured Amsterdam entry.
- **Top-level refund range.** The R-TOP-3 helper supplies the local
  check and existing conversion fault. The private selected projection
  transports the opening baseline bound. The ordinary continuation carries
  the supplied terminal baseline bound through settlement. Successful
  `Id` frame preparation bounds the returned baseline by the entry
  meter's baseline (§7). The successful `Id` checked preparation sets the
  initial baseline to the transaction reservoir and supplies that bound to
  the reached dispatch. Supply the terminal baseline proofs from actual
  ordinary and creation execution. Top message settlement clears the
  refund on failure. Establish whether the fault is reachable after an
  actual successful return (EthVmCore §10). The preparation cast at
  `interpreter.py:279` still executes, but its failure is unreachable as
  R-TOP-2 explains.
- **Host resources.** Gas and fuel do not bound Lean stack depth, allocation or zkVM cycles (ARCHITECTURE §4). 1025 nested runner activations in compiled Lean have not been measured. In the guest process the Python recursion limit is 100,000 (py_ecc raises it; `import ethereum` alone gives 12,288, `src/ethereum/__init__.py:28–30`); deeper host limits are DISC-001 territory (O12).
- **`move_ether` preconditions**: the sender-balance assertion in EthState's `move_ether` is unreachable only because of preflight checks (CALL/CREATE) and transaction validation (top level). EthVmRunner owns the CALL/CREATE caller proof; EthBlock owns the top-level admission proof; both consume EthState's checked `moveEther` contract. Record both proofs before treating the assertion as unreachable.
- **System transactions** (`fork.py:724–780`) run with 30 M execution gas and a 16-SSTORE reservoir; `phiBudget` gives ≈ 3·10⁷ fuel, which is fine as a bound but the error path (`fork.py:715–719` raises on a failed system call) belongs to EthBlock.
- **Trace schema** (ARCHITECTURE §12) is undecided; the event order of `OpStart`/`OpEnd`/`OpException`/`EvmStop` is specified only as "EELS order".
- **The `Exec` relation** is not yet defined; the supplied `ExecKind` carrier settles only its entry-tag vocabulary; `Exec`'s exact form (big-step over frames with nested `Exec` premises for children) must be fixed before G4/G5 can be stated precisely.
- **EIP-8037 cross-frame refunds** (`test_state_gas_cross_frame_refund.py`) exercise the repay path whose Φ-neutrality is only source-checked.
- **Pre-dispatch vs dispatch rollback** (delegations kept after a dispatched failure, reverted after a preparation failure) is specified from comments and code (`gas.py:459–490`, `interpreter.py:270–276`); no targeted `#guard` exists yet.
