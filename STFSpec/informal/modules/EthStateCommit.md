# `EthStateCommit`: account and storage encodings, the state-root law, code-hash agreement, `Models`

*Status: informal specification, draft. Account and storage leaf encoders, lenient account and strict storage decoders, code agreement predicates and mathematical root actions supplied. The concrete `ModelsRoot` and `Models` predicates are supplied. Witness agreement remains open. Date: 2026-12-27. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: interface findings F1, F2, F4, F16, F20 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: D5, D9, D16, D20 · questions: B2 (Q30), Q16, Q53, Q55, Q57.*

EELS `file:line` citations are at `59c1473d` except where marked and those listed in `STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0` (`tests-zkevm@v21.0.0`); verified observations are at `e1a316a0` unless marked as at `59c1473d` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthStateCommit` is the small integration component (ARCHITECTURE §3, v2.1; D20) between state semantics (`EthState`) and the generic trie (`EthCommit`). It owns the account and storage leaf encodings and their lenient account and strict storage witness decodings, the state root of a mathematical state `mathStateRoot`, code-hash agreement, and the binary full backend contract `Models ps σ := MathState.WF σ ∧ CodeAuthentic σ ∧ ModelsLookups constsId ps σ ∧ ModelsCode ps ∧ ModelsRoot ps σ`. Here `constsId` names `Id.run (HashConsts.query (m := Id))`, the existing concrete interpretation in SC7/§7.3 (Q57). Both backends prove `Models` against these definitions; neither `EthState` nor `EthCommit` imports the other.

## 2. Requirements

- SC1. **Account leaf encoding** (`merkle_patricia_trie.py:193–210`): `rlp [nonce, balance, storageRoot, codeHash]`, integers as minimal big-endian RLP strings, `storageRoot` and `codeHash` as 32-byte strings. The same function appears in `forks/amsterdam/fork_types.py` (claimed here); the two must be one Lean definition or proved equal.
- SC2. **Storage leaf encoding**: `encode_node(U256)` is `rlp.encode` of the integer (`merkle_patricia_trie.py:268–269`), i.e. the minimal big-endian bytes as an RLP string; value `0` is never stored (the trie default, `state_mpt.py:106`, `witness_state.py:166`).
- SC3. **Secured keys**: account keys are `keccak256(address)`, storage keys `keccak256(slot)` (`Trie(secured=True, …)`, `state_mpt.py:40`, `:106`; `witness_state.py:91`, `:168`, `:191`).
- SC4. **Mathematical roots** (Q100). The four operations in §5 construct
  actions for every finite raw `MathState` using `Monad` and `KeccakQuery` (D5).
  `storageTrieMap` traverses the selected address's stored slots in ascending
  slot order. Skip zero words before querying the slot key. For each nonzero
  word, insert its complete `encodeStorage` result at the digest path.
  `storageRoot` applies `mathRoot` to that map with the supplied
  `HashConsts.emptyTrieRoot`. `accountTrieMap` traverses present accounts in
  ascending address order. Complete each account's storage root, encode the
  account with that root, then query the address and insert the complete leaf
  at its digest path. In both maps a later raw key replaces the previous leaf
  at the same digest path. `mathStateRoot` applies `mathRoot` with the same
  supplied empty root to the prepared account map. Whole-state calculation
  ignores the raw code table and storage of absent accounts. A per-address
  storage operation still uses the selected storage map. Underlying oracle
  failures propagate through the existing monad. The source boundary is §7.2.
- SC5. **Account leaf decoding** (`witness_state.py:38–62`), lenient [executed against pinned `ethereum_rlp`]: the leaf must RLP-decode to a list of exactly 4 items (else malformed); each field that is falsy (the empty string **or the empty list**) takes its default (`0`, `0`, `EMPTY_TRIE_ROOT`, `EMPTY_CODE_HASH`, i.e. the `HashConsts` fields, which the decoder therefore takes as a parameter); otherwise nonce and balance are big-endian with **leading zeros accepted**, nonce unbounded, balance ≥ 2²⁵⁶ fails (`OverflowError`); a non-empty storage root or code hash of length ≠ 32 fails (`ValueError`); a non-empty list in any field fails (`TypeError`). An empty leaf value fails (`rlp.decode(b"")`). All failures are witness failures (O4).
- SC6. **Storage leaf decoding** (`witness_state.py:127`): complete canonical RLP parsing first, then reject lists; for byte strings, reject a first zero byte before checking the payload width ≤32. An admitted payload yields its full unsigned big-endian U256 value, with the empty payload yielding zero. Raw empty input, malformed RLP, trailing bytes and every typed rejection map to `.malformed .leaf` (CONTRACT O4(e)). The caller's empty-root and absent-leaf zero cases precede this helper and are separate.
- SC7. **Code-hash agreement**: the empty constants are `HashConsts` fields (`EthBase`; D5), and `EthHash` checks that `HashConsts.query` at `Id` yields `HashConsts.literals`, in particular `emptyCodeHash = keccak256 ByteArray.empty` (`state.py:30`) and `emptyTrieRoot = keccak256 (rlp b"")` (`EthHash` §7); a code DB entry is keyed by the keccak of its bytes (`witness_state.py:33–35`; `state_mpt.py:168–170`); `EthState.setCode` callers pass `keccak256 code` (ARCHITECTURE §5.3). `ModelsCode ps` (for `ps : PreState Id`; B2: `getCode` has no absent case): `ps.getCode consts.emptyCodeHash = .ok ByteArray.empty` (with `consts = Id.run HashConsts.query`) and `ps.getCode h = .ok c → keccak256 c = h`. Missing code is `.error`, which `ModelsCode` leaves unconstrained (a progress question).
- SC8. **`ModelsRoot ps σ`** (for `ps : PreState Id`): for every `d` with `BlockDiff.WF σ d`, `ps.stateRoot d = .ok r → r = Id.run (mathStateRoot (m := Id) constsId (σ.apply d))`. This spells out the existing concrete root interpretation. `code_changes` never affects the root (the MPT commits to code hashes only, `state_mpt.py:87–89`; `state.py:123–129`).
- SC9. **`Models ps σ`** is stated for `ps : PreState Id` (D5, F1); the oracle coupling for a generic `m` is open (D5, `EthSecurity`). It requires `MathState.WF σ` and `CodeAuthentic σ`. For a witness backend with authenticated node/code DBs, coherent HashConsts and the specified Id-run decoder/thunk agreement via the existing error-adapter obligation (WitnessBackend.WF, Q55), it holds **up to a computable collision** (§7): for every structurally WF, code-authentic σ whose `mathStateRoot` is the parent root, `Models ps σ` or a Keccak collision is found among node/key/code preimages, including the witness code DB and σ’s code bytes. Backend **progress** is separate (ARCHITECTURE §5.3) and stated in each backend.
- SC10. The encodings are canonical: for every supplied `consts`, `decodeAccountLeaf consts (encodeAccount a r) = .ok (a, r)` under complete assembled `Rlp.Encodable (.list [Rlp.ofNat a.nonce, Rlp.ofNat a.balance.toNat, .bytes r.toBytes.toByteArray, .bytes a.codeHash.toBytes.toByteArray])` (Q47), and `decodeStorageLeaf (encodeStorage v) = .ok v` for `v ≠ 0`; lenient account decodings of non-canonical leaves are reachable only under a collision (§7.2).

## 3. EELS source map

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `merkle_patricia_trie.py::encode_account` | 193 | `encodeAccount` | also `fork_types.py`; supplied by the same Lean definition |
| `forks/amsterdam/fork_types.py::encode_account` | 67 | `encodeAccount` | the fork-local copy; same RLP `(nonce, balance, storage_root, code_hash)` as the shared one (verified by reading both); one Lean definition serves both |
| `forks/amsterdam/witness_state.py::_decode_account_from_leaf` | 38 | `decodeAccountLeaf` | lenient, SC5 |

Also specified here without their own inventory items: the storage-leaf decoding inlined in `WitnessState.get_storage` (`witness_state.py:127`, `decodeStorageLeaf`), contextual `Account` encoding in `encode_node` (`merkle_patricia_trie.py:263–265`) and the storage-root callback of `root`/`_prepare_data` (`merkle_patricia_trie.py:410`, `:430–433`). Q53 does not supply a bare Account class instance.

**External semantics.** `ethereum_rlp.rlp` (strict decode; integer encoding of `Uint`/`U256` as minimal big-endian strings); `int.from_bytes(·, "big")` (leading zeros allowed); `ethereum_types` `U256`/`Uint` constructors (`U256` rejects ≥ 2²⁵⁶ with `OverflowError`) and `Bytes32`/`Hash32` constructors (reject wrong lengths with `ValueError`) — all [executed].

### Implemented total storage encoder (SC2, Q53)

`STFSpec/StateCommit/Storage.lean` supplies exactly `encodeStorage`,
`encodeStorage_eq`, `encodeStorage_ne_empty`, `encodeStorage_inj` and
`TrieValue U256`. All supporting
codec-domain/composition proofs are private and consume public provider laws.

| Source at the pin | Public declaration/type and status | Domain, success and effects | Ordered failures | Public laws and evidence |
|---|---|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:268–269`; `ethereum_rlp/rlp.py:66–109` (0.1.6); `ethereum_types/numeric.py:477–484` (0.4.1) | `STFSpec.StateCommit.encodeStorage : U256 → ByteArray`; **discharged total composition** | Every U256: `Rlp.encodeBytes v.toBeBytes.toByteArray`; minimal unsigned payload, zero wire `80`, ≤32 payload bytes/≤33 wire bytes; pure, no state/hash effects | None: total on every U256; host resource failures are O12 | `encodeStorage_ne_empty (v : U256) : encodeStorage v ≠ ByteArray.empty`; `encodeStorage_inj (a b : U256) : encodeStorage a = encodeStorage b ↔ a = b`; private Q47 domain proof, public-only symbolic clients and complete-wire guards |
| Q53 adapter of the same source dispatch | `TrieValue U256`; **discharged** | `encode = encodeStorage`, `Valid := True`; ordinary all-value nonempty proof including zero and supplied defaults | No deletion/validity branch in encoding; setter deletion follows supplied-default equality separately | `StorageCallerProofs` consumes every law/instance field and public Trie safety/deletion/NoDefault contracts; `StorageGuards` checks nonzero supplied-default deletion, zero insertion and directly stored defaults |

`StorageGuards.lean` checks complete bytes at 0/1/127/128/255/256,
2^(8k)−1/2^(8k)/2^(8k)+1 for k = 1–31, every bit in 0–255, the maximum,
asymmetric full-width and interior/trailing-zero payloads. Expected payloads use
explicit unsigned radix-256 patterns and independently constructed RLP tags.
`StorageCallerProofs.lean` uses ordinary all-value laws, recovers value equality
from wire equality, and proves the 33-byte bound through public provider sizes.
These committed guards compare complete wires; the symbolic clients consume public
provider laws on every U256. They supply component encoding and typed-trie evidence.
EEST guest and assembled-root coverage and whole-source/host agreement remain open.
The strict storage decoder and nonzero storage SC10 are supplied below.
Encoding zero does not authorize storing zero in a trie.

`encodeStorage_eq` states the exact `Rlp.encode (Rlp.ofNat v.toNat)` equation.
The adjacent private List-wire reference has an ordinary equality proof on every
U256 using public Base/Codec laws. `StorageEncodingCallerProofs.lean` consumes the
equation and existing instance/nonempty/injectivity contracts without exposing the
encoder's implementation. `StorageEncodingGuards.lean` checks complete boundary
and patterned wires and emits JSONL frames. The committed
`storage_encoding_differential.py` compares those complete frames with unchanged
pinned `encode_node(U256)` and locked integer RLP dispatch. At `59c1473d`,
the driver matched all 804 frames in normal and optimized Python. Fresh runs at
`e1a316a0` on the same frames produced identical observations. Strict parser controls
run in both modes. Source snapshots bind live functions/classes/aliases,
source bytes and locked raw wheels before and after each finite comparison.
Code-content digests use explicit marshal format 2 within that authenticated runtime.
These comparisons retain actual U256 construction/dispatch and finite-host premises;
they add no callback, secured-root, whole-source or guest conformance claim.


### Implemented contextual account encoder (SC1, Q47, Q53)

`STFSpec/StateCommit/Account.lean` supplies exactly `encodeAccount`, `encodeAccount_eq`,
`encodeAccount_ne_empty` and `encodeAccount_inj`; all proof support is private.
One definition implements both shared and Amsterdam source functions.

| Source at the pin | Public declaration/type and status | Domain, success and effects | Ordered failures | Public laws and evidence |
|---|---|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:193–210`; `src/ethereum/forks/amsterdam/fork_types.py:67–81`; `ethereum_rlp/rlp.py:66–135` (0.1.6); `ethereum_types/numeric.py:477–484` (0.4.1) | `STFSpec.StateCommit.encodeAccount : Account → Hash32 → ByteArray`; **discharged total composition** | Every account and supplied complete 32-byte root: RLP list of minimal unbounded nonce, minimal balance, complete root and complete code hash, in that order. Pure; no hashing, callback, traversal or state effects. Existing Q47 completion applies outside Encodable | No typed error or nonce rejection. Python correspondence covers supplied 32-byte roots, supported Uint/U256 dispatch and bounded host execution; source itself accepts a broader Bytes root parameter | `encodeAccount_ne_empty (a : Account) (r : Hash32) : encodeAccount a r ≠ ByteArray.empty`, unconditional; `encodeAccount_inj` below, with both exact assembled domain premises. Private public-law clients and complete-wire guards |

The exact binding law is:

```lean
theorem encodeAccount_inj (acc₁ acc₂ : Account) (root₁ root₂ : Hash32)
    (h₁ : Rlp.Encodable (.list [Rlp.ofNat acc₁.nonce, Rlp.ofNat acc₁.balance.toNat,
      .bytes root₁.toBytes.toByteArray, .bytes acc₁.codeHash.toBytes.toByteArray]))
    (h₂ : Rlp.Encodable (.list [Rlp.ofNat acc₂.nonce, Rlp.ofNat acc₂.balance.toNat,
      .bytes root₂.toBytes.toByteArray, .bytes acc₂.codeHash.toBytes.toByteArray])) :
    encodeAccount acc₁ root₁ = encodeAccount acc₂ root₂ ↔ acc₁ = acc₂ ∧ root₁ = root₂
```

Each premise includes every child and the total **encoded** child-payload length
<2^64 (`Rlp.encodable_list_iff`), not just child widths. There is no nonce cap
or public account-domain helper. Nonempty uses the public list-size equation;
binding uses public RLP injectivity, integer round trips, byte-export injectivity
and Account extensionality. Neither law unfolds foreign provider internals.

`AccountCallerProofs.lean` consumes both laws on arbitrary accounts/roots and
independently varies nonce, balance, root and code hash under the explicit domains.
The shared conformance helper `AccountDomain.empty_domain` proves the complete
assembled domain for every supplied emptyAccount and Hash32 root. The private
`empty_account_binding` client consumes it without a domain hypothesis.
`AccountGuards.lean` compares complete bytes to an independent unsigned division
and RLP-prefix model, plus literal exact expansions: supplied/literal emptyAccount,
zero/max balance, separate 127/128 fields, nonce 2^256 and 2^1024+17, nonce payload
55/56, reachable outer payload 255/256, byte boundaries through nonce width 188,
balance widths 1–32, every fixed-byte position with 00/01/7f/80/ff markers, swapped
roots/hashes and asymmetric/interior/leading/trailing zeros. Both hash items
contribute 66 bytes, so account payload ≥68; outer 55/56 is impossible here.
These committed guards compare complete wires; the private symbolic clients compose
the public laws with their exact assembled premises. The lenient account decoder
and conditional SC10 are supplied below. Whole-source/host agreement and contextual
callback/root integration remain open.

The exact `encodeAccount_eq` equation exposes all four complete fields in source
order. Its adjacent private List-wire reference has an ordinary all-input equality
proof using public Base/Codec laws. `AccountEncodingCallerProofs.lean` consumes that
equation; `AccountEncodingGuards.lean` checks independent assembled framing, balance
widths 1–32, selected nonce/RLP boundaries, complete asymmetric hashes and an
8,193-bit nonce.
The committed `account_encoding_differential.py` compares complete frames with both
unchanged pinned account encoders and independent unsigned/RLP framing. At
`59c1473d`, both encoders matched all 195 frames in normal and optimized Python.
Fresh runs at `e1a316a0` on the same frames produced identical observations.
The driver captures live functions, classes, aliases, loaded source and locked raw
wheels before and after the comparison. Strict parser controls run in both modes.
Code-content digests use explicit marshal format 2 within the authenticated runtime.
Source agreement retains actual typed field construction, complete standard
assembly and finite-host premises.
The existing unconditional nonempty, complete-domain binding and conditional
account SC10 laws remain supplied. This pure operation acquires no defaults or
storage root and supplies no callback, secured-root or whole-backend bridge.

### Implemented strict storage decoder (SC6, nonzero storage SC10)

`STFSpec/StateCommit/StorageDecode.lean` supplies exactly `decodeStorageLeaf`
and four public laws below (five declarations). Supporting domain proofs are
private. The nominal `State.WitnessError` carrier is owned by
[EthState §3/§5](EthState.md#3-eels-source-map).

| Source at the pin | Public declaration/type and status | Domain, success and effects | Ordered failures | Laws and tests |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/witness_state.py:127`; ethereum-rlp 0.1.6 `ethereum_rlp/rlp.py:162–171,268–275`; ethereum-types 0.4.1 `ethereum_types/numeric.py:566–577` | `decodeStorageLeaf : ByteArray → Except State.WitnessError U256`; **discharged local composition** | Every finite raw leaf; success exactly on canonical RLP byte strings with no first zero byte and width ≤32; complete unsigned value, empty payload zero. Pure, no state/hash/cache effects | Complete RLP parse, including nested children and trailing bytes; list shape; first-zero rejection; width; full value construction. Every failure maps to `.malformed .leaf`; no global adapter or diagnostic freeze | `decodeStorageLeaf_of_rlp_error`, `_of_rlp_list`, `_of_rlp_bytes`; private symbolic clients, exact provider diagnostics and complete finite observations |
| SC10 of the same operation | `decodeStorageLeaf_encodeStorage (v : U256) (h : v ≠ U256.zero) : decodeStorageLeaf (encodeStorage v) = .ok v`; **discharged** | Exactly the existing nonzero public domain; local Q47 byte domain follows the public 32-byte bound | None on this domain | Private all-word roundtrip includes encoded zero; no new stored-zero policy or instance |

The three behavior statement types are:

```lean
theorem decodeStorageLeaf_of_rlp_error (leaf : ByteArray) (e : RlpError)
    (h : Rlp.decode leaf = .error e) :
    decodeStorageLeaf leaf = .error (.malformed .leaf)
theorem decodeStorageLeaf_of_rlp_list (leaf : ByteArray) (items : List RlpItem)
    (h : Rlp.decode leaf = .ok (.list items)) :
    decodeStorageLeaf leaf = .error (.malformed .leaf)
theorem decodeStorageLeaf_of_rlp_bytes (leaf payload : ByteArray)
    (h : Rlp.decode leaf = .ok (.bytes payload)) :
    decodeStorageLeaf leaf =
      if payload[0]? = some 0 then .error (.malformed .leaf)
      else if payload.size ≤ 32 then
        .ok (U256.ofNat (Uint.ofBeBytes (Bytes.ofByteArray payload)))
      else .error (.malformed .leaf)
```

The executable composes public `Rlp.decode`, `Rlp.toNatBounded 32` and
`U256.ofNat`. The shared typed integer provider owns shape, first-zero and width
checks; numeric construction sees at most 32 bytes. Proofs consume public provider
laws without opening foreign instances or representations. The superseded storage
packed fold and lenient reference have been removed; account support is separate.
Full parser allocation/traversal and host failures remain upstream; no composed
resource or C1–C4 result follows from the numeric width bound.

`StorageDecodeCallerProofs.lean` derives, for arbitrary parsed byte payloads,
success iff minimality, width and the complete value agree, and error iff first
zero or excess width. It also proves whole-wire success iff `leaf = encodeStorage v`
and privately covers encoded zero. `StorageDecodeGuards.lean` preserves exact raw
parser diagnostics and local results for empty input versus empty payload, lists,
first zeros, 31/32/33-byte and 55/56/57/255/256/257 framing boundaries, every bit,
maximum and asymmetric/interior/trailing-zero payloads. Separate typed-provider
observations retain `integer leading zero` before `integer width`, and raw parsing
before typed list or integer checks; coarse leaf errors alone cannot show this order.

The committed `storage_decode_recipe.py` reconstructs independently frozen
mathematical expectations without a decoder or source/target import.
`storage_decode_inputs.jsonl` and `storage_decode_expected.jsonl` retain 635 complete
ordered rows (332 successes, 303 errors), including four exact duplicate tail rows.
`StorageDecodeNativeTests.lean` emits every raw byte and full result through the
public decoder, natively and interpreted. `storage_decode_differential.py`
authenticates the frozen input/expectation bytes and checks complete framing,
cardinality, order, duplicates and full U256 integers. Its parser controls run
normally and with `-O`, rejecting booleans as integers, floats, duplicate keys,
byte/value changes and malformed framing.

The following source-side evidence is out of tree: nothing for it is committed, so
it cannot be reproduced from this repository. Separate original-source observations
at `59c1473d`, acquired on 2026-11-06 through the frozen interpreter in normal and
optimized profiles, matched every full row. They used the original
`rlp.decode_to(U256, leaf)` binding from `get_storage`, with exact original U256
successes and DecodingError cause/trace records. Those traces retain raw parsing
before typed conversion, list/type rejection, first-zero rejection and
width-before-construction. Checkout source and installed RECORD consistency were
checked before/after; raw wheel archives were not independently authenticated. The
committed checker runs no EELS source. These are finite observations under the
recorded runtime and dependency trust inputs, not a universal Python refinement or
host/resource result. Empty-root, absence, account lookup, trie/cache phases, secure
roots/callbacks, authentication, backend progress, generic coupling and guest/EEST
acceptance remain open.

### Implemented lenient account decoder (SC5, conditional account SC10)

`STFSpec/StateCommit/AccountDecode.lean` supplies exactly `decodeAccountLeaf`
and five public laws. All field, reference, packed-fold, equality and domain
support stays private; existing nominal Account, WitnessError and HashConsts
retain their owners.

| Source at the pin | Declaration/type and status | Domain, success and effects | Ordered failures | Laws and evidence |
|---|---|---|---|---|
| `src/ethereum/forks/amsterdam/witness_state.py:38–62`; `ethereum_rlp/rlp.py:143–156,387–543` (0.1.6); `ethereum_types/numeric.py:44–48,523,611–612,690–712` and `ethereum_types/bytes.py:29–51,109–112` (0.4.1) | `decodeAccountLeaf : HashConsts → ByteArray → Except WitnessError (Account × Hash32)`; **discharged local composition** | Every finite raw leaf; complete strict RLP followed by exact list-of-four shape. Empty bytes/lists take 0/0/supplied empty root/supplied empty code. Nonce is complete unbounded unsigned; balance accepts exactly the numerical U256 range, regardless of length/leading zeros. Explicit hashes retain all 32 bytes, including zero. Pure, no state/hash/cache effects | Strict RLP error; wrong outer shape/arity; nonce nonempty list; balance nonempty list/overflow; root nonempty list/wrong nonempty width; code nonempty list/wrong nonempty width. Helpers execute sequentially nonce → balance → root → code. All map only to `.malformed .leaf` (local O4(e)); this coarse value exposes no failed-field diagnostics | `decodeAccountLeaf_eq_ok_iff`, `_eq_error_iff`, `_empty`, `_encodeAccount`, `_congr_consts`; ordinary private bounded/reference equality and prefix/absorbing/retained-bound proofs, public-contract clients and complete-wire guards |
| Conditional account SC10 | `decodeAccountLeaf_encodeAccount consts acc storageRoot h`; **discharged on complete assembled Q47 domain** | Every supplied constants record; caller supplies the complete four-field `Encodable` below; the shared conformance empty-account helper named below discharges it for that family. Explicit hashes never default. Nonce has no cap or runtime domain guard | None on that domain; no inverse claim outside Q47 | Arbitrary-input symbolic roundtrip client, huge nonce and explicit zero hashes; canonical execution pairs |

The exact five statement types are:

```lean
theorem decodeAccountLeaf_eq_ok_iff
    (consts : HashConsts) (leaf : ByteArray) (acc : Account) (storageRoot : Hash32) :
    decodeAccountLeaf consts leaf = .ok (acc, storageRoot) ↔
      ∃ n b r c : RlpItem,
        Rlp.decode leaf = .ok (.list [n, b, r, c]) ∧
        ((∃ bs : ByteArray,
            n = .bytes bs ∧ Uint.ofBeBytes (Bytes.ofByteArray bs) = acc.nonce) ∨
          (n = .list [] ∧ acc.nonce = 0)) ∧
        ((∃ bs : ByteArray,
            b = .bytes bs ∧ Uint.ofBeBytes (Bytes.ofByteArray bs) = acc.balance.toNat) ∨
          (b = .list [] ∧ acc.balance = U256.zero)) ∧
        ((((r = .bytes ByteArray.empty) ∨ (r = .list [])) ∧
            storageRoot = consts.emptyTrieRoot) ∨
          r = .bytes storageRoot.toBytes.toByteArray) ∧
        ((((c = .bytes ByteArray.empty) ∨ (c = .list [])) ∧
            acc.codeHash = consts.emptyCodeHash) ∨
          c = .bytes acc.codeHash.toBytes.toByteArray)
theorem decodeAccountLeaf_eq_error_iff (consts : HashConsts) (leaf : ByteArray) :
    decodeAccountLeaf consts leaf = .error (.malformed .leaf) ↔
      ¬ ∃ acc : Account, ∃ storageRoot : Hash32,
        decodeAccountLeaf consts leaf = .ok (acc, storageRoot)
theorem decodeAccountLeaf_empty (consts : HashConsts) :
    decodeAccountLeaf consts ByteArray.empty = .error (.malformed .leaf)
theorem decodeAccountLeaf_encodeAccount
    (consts : HashConsts) (acc : Account) (storageRoot : Hash32)
    (h : Rlp.Encodable (.list [Rlp.ofNat acc.nonce, Rlp.ofNat acc.balance.toNat,
      .bytes storageRoot.toBytes.toByteArray, .bytes acc.codeHash.toBytes.toByteArray])) :
    decodeAccountLeaf consts (encodeAccount acc storageRoot) = .ok (acc, storageRoot)
theorem decodeAccountLeaf_congr_consts
    (consts₁ consts₂ : HashConsts) (leaf : ByteArray)
    (hroot : consts₁.emptyTrieRoot = consts₂.emptyTrieRoot)
    (hcode : consts₁.emptyCodeHash = consts₂.emptyCodeHash) :
    decodeAccountLeaf consts₁ leaf = decodeAccountLeaf consts₂ leaf
```

The executable balance path folds over packed `Bytes` with `Option Nat`, starting
at `some 0`. Before multiplication it requires the prefix <2^248; each retained
value stays <2^256, while `none` absorbs every suffix without growing integers.
The adjacent legible checked unsigned reference is proof-facing. Ordinary
all-input equality, a generalized Horner-prefix invariant, absorbing rejection
and retained-state bounds use only public Base models/laws. Production performs
no List conversion or unbounded balance-reference evaluation. Long zero prefixes
remain accepted. Nonce's complete Nat result inherently entails output-dependent
integer work; this supplies no parser-allocation, measured throughput or C1–C4 gate.

`AccountDecodeCallerProofs.lean` consumes all five contracts on arbitrary leaves,
accounts, supplied defaults and irrelevant constants, with explicit whole-domain
roundtrips and nonce 2^1024+17. The shared conformance helper
`AccountDomain.empty_domain` proves the complete assembled domain for every supplied
emptyAccount and Hash32 root. The private `empty_account_roundtrip` consumes that
proof for every decoder constants record. `AccountDecodeGuards.lean` observes full
parser trees, all returned values, all 16 falsy mixtures, outer shape/arity 0/1/3/5,
every nonempty list field/nested empty list, huge/leading-zero nonce, fitting/overflow balances,
long zero prefixes/absorbing suffixes, hash widths 0/1/31/32/33/long, explicit all-zero
hashes, asymmetric bytes and canonical pairs. Competing invalid early fields and
malformed late children retain the complete parser error before coarse mapping.

These committed complete-wire guards and ordinary public-law clients establish
local component behavior on their stated domains. Witness DB authentication,
triggered lookup/root contexts, callbacks, secure roots, backend progress,
collision/source-history, generic coupling, global errors/O12/resources and C1–C4
remain open.

### Implemented code agreement predicates (SC7, Q57)

`StateCommit/CodeAgreement.lean` supplies three propositions at the concrete Id
interpretation of `KeccakQuery`. The source correspondences below are verified at
`59c1473d`. The propositions describe the source's code storage and read obligations.

| EELS at `59c1473d` | Lean declaration | Domain, agreement and evidence |
|---|---|---|
| `state_mpt.py:45–57`, `:164–170`; `forks/amsterdam/witness_state.py:33–35` | `CodeAuthentic : MathState → Prop` | Every raw key/bytes pair must satisfy the digest equation, including entries hidden by the reserved-hash bypass. The finite table may be empty. Private field and reserved-entry controls (§4, §7.3). |
| `state_mpt.py:133–161` | `CodeChangesAuthentic : BlockDiff → Prop` | Every raw change must satisfy the same digest equation. The source applies all entries by dictionary update, including one at the reserved hash if supplied. The private preservation proof and wrong-digest control use the public `MathState.apply_code_lookup` equation (§4, §7.3). |
| `state_mpt.py:49–57`; `forks/amsterdam/witness_state.py:129–137` | `ModelsCode : PreState Id → Prop` | Both pinned EELS reads return empty bytes at the reserved hash before consulting the code dictionary. The predicate requires a successful empty answer at the queried Id empty-code hash and authentic bytes on every success. A nonreserved absence raises `KeyError` at either source dictionary lookup. The predicate leaves nonreserved provider errors unconstrained. Private field, success and error controls (§4, §7.3). |

### Implemented concrete provider agreement (SC8, SC9, Q57)

`STFSpec/StateCommit/BackendAgreement.lean` defines `ModelsRoot` and
`Models` at `PreState Id`. The first identifies each successful provider
root on a well-formed diff with the mathematical post-state root. The
second combines this clause with structural well-formedness, raw code
authenticity, lookup agreement and the code-answer contract. Both
predicates use the concrete Id interpretation named in §5.

| EELS operation | Lean declaration | Complete local behavior |
|---|---|---|
| `state_mpt.py:82–120` | `ModelsRoot` | A successful provider root on a `BlockDiff.WF` diff equals the concrete mathematical root after applying that diff. |
| `state_mpt.py:34–120` | `Models` | Assemble the concrete root, code and lookup clauses with the mathematical state invariants. |

### Implemented mathematical state roots (SC4, Q100)

`STFSpec/StateCommit/MathStateRoot.lean` supplies the four §5 actions.
Each uses the base `Monad` and the supplied `KeccakQuery`. The following
rows describe the raw Lean actions and the corresponding source stages.
Generic actions retain the effects of the supplied bind. The failure
prefixes below apply to the observing `ExceptT` control or to an
interpretation whose bind stops on failure. Universal source agreement
remains an obligation of §7.2.

| Source at the pin | Declaration and status | Raw success and effects | Failure order and evidence |
|---|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:325–338,407–475` | `storageTrieMap (σ : MathState) (a : Address) : m (Std.ExtTreeMap Nibbles ByteArray)`, implemented | Visit the selected slot map in ascending raw order. Skip explicit zero. Query the complete slot bytes, expand the digest to nibbles and replace the full encoded value at the resulting path. | In the observing `ExceptT` control, a failed reached slot query skips its insertion and all later queries. The control checks the complete map and preimages, including the later collision winner and a skipped zero. |
| `src/ethereum/state_mpt.py:113–116`, `src/ethereum/merkle_patricia_trie.py:478–504` | `storageRoot (consts : HashConsts) (σ : MathState) (a : Address) : m Hash32`, implemented | Bind the selected prepared map to `mathRoot consts.emptyTrieRoot`. This also handles a raw slot map under an absent account when called directly. At `Id`, the empty map returns the supplied root. | Preparation precedes canonical trie queries. The direct orphan-storage and reached storage-root controls check the complete query prefix and value. |
| `src/ethereum/state_mpt.py:113–118`, `src/ethereum/merkle_patricia_trie.py:407–448` | `accountTrieMap (consts : HashConsts) (σ : MathState) : m (Std.ExtTreeMap Nibbles ByteArray)`, implemented | Visit the present accounts in ascending raw order. Compute the chosen storage root before querying the full address bytes. Replace the complete contextual account leaf at a repeated path. | Under short-circuiting bind, a failed storage action skips the account query, and a failed address query skips its insertion and later traversal. The observing control checks these positions, the whole leaf using the returned storage root and the later collision winner. |
| `src/ethereum/state_mpt.py:82–120`, `src/ethereum/merkle_patricia_trie.py:478–504` | `mathStateRoot (consts : HashConsts) (σ : MathState) : m Hash32`, implemented | Bind prepared accounts to `mathRoot consts.emptyTrieRoot`. Account traversal visits only their corresponding storage and uses the account's code hash. | The final trie queries are in the continuation of account preparation. Controls compare eight whole roots with pinned source observations and check the complete successful trace and all reached `ExceptT` failure prefixes on a synthetic collision path. |

| Source at the pin | Private Lean proof | Domain and evidence |
|---|---|---|
| `src/ethereum/merkle_patricia_trie.py:325–338,407–475` | `preparedStorage_lookup_winner`, `preparedStorage_lookup_widths`, `preparedStorage_lookup_wire_size_le` | A successful concrete `Id` prepared-storage lookup comes from the last contributing raw slot in Lean's ascending order. The proof identifies its exact slot lookup, nonzero value, concrete digest path and complete wire. The path has 64 nibbles and the wire is nonempty. The wire cap follows from the U256 payload width (§7.2). |
| `src/ethereum/state_mpt.py:113–118`, `src/ethereum/merkle_patricia_trie.py:325–338,407–475` | `preparedAccounts_lookup_winner`, `preparedAccounts_lookup_widths`, `preparedAccounts_lookup_wire_size_le` | A successful concrete `Id` prepared-account lookup comes from the last matching raw address in Lean's ascending order. The proof identifies the present account, its concrete digest path and its complete wire with the storage root computed for that address. The path has 64 nibbles and the wire is nonempty. The wire cap uses only that account's nonce (§7.2). |
| `src/ethereum/state_mpt.py:113–118`, `src/ethereum/merkle_patricia_trie.py:193–210,252–269,407–475` | `preparedStorage_bounds`, `preparedAccounts_bounds`, `retainedAccountNoncesFit_of_present` | In concrete `Id`, every stored entry of a prepared storage map has a 64-nibble digest path and a nonempty wire of at most 33 bytes. Every stored entry of the prepared account map has a 64-nibble digest path and a nonempty wire of at most 134 bytes if, at each stored path, the account of the last matching raw address has nonce `< 2^256`. A nonce bound on every present raw account implies that premise (§7.2). |
| `src/ethereum/merkle_patricia_trie.py:213–249,325–338,407–475,478–504,531–539` | `preparedStorage_one_nonzero`, `storageRoot_one_nonzero`, `preparedStorage_all_zero`, `storageRoot_all_zero` | One present nonzero raw slot and zero values at all other present slots give the exact singleton prepared map and the hash of its complete leaf wire. If every present slot has value zero, the prepared map is empty and the root is the supplied constant (§7.2). |
| `src/ethereum/state_mpt.py:133–161`, `src/ethereum/merkle_patricia_trie.py:325–338,407–475` | `preparedStorage_apply_one_write`, `preparedStorage_apply_one_delete` and their `storageRoot` corollaries | Use the actual raw `MathState.apply` slot effects and strict ascending slot order. The proof gives equality of the entire prepared map and rewrites the canonical root in `Id` under the local premises in §7.2. Away from the edited digest, both ordered contributor lists have the same entries. |

The private SC4 observer law compares the complete root action at fixed
constants and oracle. It uses optional accounts and the storage words at
present accounts. See §7.1 for the exact premises.

## 4. Tests

- **Mathematical roots (SC4):** `MathStateRootGuards.lean` compares eight
  complete roots from the pinned source, including empty and present-empty
  states, reversed insertion, orphan storage, code-only changes and zero
  removal. The synthetic controls reverse source insertion at shared account
  and storage digest paths. `MathStateRootEffects.lean` compares complete
  prepared maps, the supplied empty root, the successful query preimages and
  all six failure prefixes of its observed root call. Its ordinary code-field
  equality applies to the complete action. The private ordinary proofs in
  §7.2 check the prepared-map update and canonical storage root for one
  explicit write or zero deletion. The SC4 storage provenance proof
  identifies the last contributing raw slot in ascending order for every
  successful concrete prepared storage lookup. The SC4 account provenance
  proof identifies the last matching raw address in ascending order and its
  complete wire, including its computed storage root.
  `STFSpec/Conformance/StateCommit/StorageGuards.lean` and
  `STFSpec/Conformance/StateCommit/AccountGuards.lean` compare complete
  storage and account wires with independent RLP models. They include the
  maximal storage word and accounts with nonce and balance `2^256 - 1`. A
  one-off check with pinned EELS in both Python modes gave 33-byte storage
  wires for `2^255` and `2^256 - 1`. With maximal balance and 32-byte roots,
  it gave a 134-byte account wire at nonce `2^256 - 1` and a 135-byte wire
  at nonce `2^256`. Both caps in §7.2 are therefore tight, and the account
  cap needs its nonce premise.

  Out-of-tree comparisons with pinned EELS check the singleton and empty
  storage roots. The singleton cases compare every prepared path and wire,
  the complete top leaf wire and root, and both reached hash inputs. They
  include one nonzero slot between explicit zeros and the maximal storage
  word. The empty cases cover absent, present-empty and all-zero slot maps
  and check the supplied constant with no Lean hash query. The repository
  does not commit these comparisons.

- **Code agreement (SC7):** `CodeAgreementCallerProofs.lean` checks all three
  field contracts, preservation under raw diff application, and agreement from
  the empty answer and mathematical lookup at coherent Id constants.
  `CodeAgreementGuards.lean` admits an authentic empty entry at the reserved
  hash, rejects a wrong digest there before and after raw application, and
  verifies that the mathematical observer still returns empty bytes there.
  Provider controls require the reserved answer, allow every nonreserved query
  to fail, and reject any success with an incorrect digest. Two full code
  digests are checked against pinned EELS observations.

- **Planned EEST coverage.** Every blockchain fixture's post-state root will exercise `mathStateRoot` through `EthStateFull` and the witness root through `EthStateWitness`. Use `amsterdam/eip8025_optional_proofs` for leaves read from witnesses and `prague/eip7702_set_code_tx` and `cancun/create` for code-hash handling.
- **EELS unit tests:** `tests/json_loader/test_witness_state.py` `TestGetAccountOptional`, `TestGetStorage`, `TestComputeStateRoot` (leaf decoding and roots through the backend).
- **`core` `#guard` cases** (all dependencies must be implemented before evaluation, F16; core proof holes are banned): `encodeAccount (emptyAccount consts) consts.emptyTrieRoot` bytes, with `consts = HashConsts.literals`; `mathStateRoot` of the empty state is `emptyTrieRoot`; a one-account, one-slot state against a fixture root; round trips SC10; lenient account SC5 cases (all-empty-string and all-empty-list account fields take defaults; nonce `0x0001`; 31-byte storage root fails; balance ≥ 2^256 fails, although longer leading-zero encodings can fit); strict storage SC6 cases (empty payload zero, raw empty failure, list/first-zero/width rejection and full-value boundaries).
- **Property tests:** round trips on random accounts and values; equal raw
  account and slot maps across input insertion histories yield the same
  `mathStateRoot`; adding storage for an absent account leaves the whole-state
  result unchanged. Source preparation order across a shared digest path is
  governed by §7.2.

## 5. Interface

```lean
-- public. Encodings and leaf decodings are pure; anything that hashes is generic in the
-- oracle monad (D5). The model roots are parametric in m and are used at m := Id, where
-- mathStateRoot etc. abbreviate their Id.run values; Models is stated at PreState Id.
variable {m : Type → Type} [Monad m] [KeccakQuery m]
def encodeAccount (acc : Account) (storageRoot : Hash32) : ByteArray
theorem encodeAccount_eq (acc : Account) (storageRoot : Hash32) :
  encodeAccount acc storageRoot =
    Rlp.encode (.list [Rlp.ofNat acc.nonce, .bytes (U256.toBeBytes acc.balance).toByteArray,
      .bytes storageRoot.toBytes.toByteArray, .bytes acc.codeHash.toBytes.toByteArray])
def encodeStorage (v : U256) : ByteArray                      -- total; storage maps omit zero
theorem encodeStorage_eq (v : U256) :
  encodeStorage v = Rlp.encode (Rlp.ofNat v.toNat)
def decodeAccountLeaf (consts : HashConsts) (leaf : ByteArray) : Except WitnessError (Account × Hash32)  -- SC5 defaults from consts
def decodeStorageLeaf (leaf : ByteArray) : Except WitnessError U256                 -- SC6
def storageTrieMap (σ : MathState) (a : Address) : m (Std.ExtTreeMap Nibbles ByteArray)   -- secure keys
def storageRoot (consts : HashConsts) (σ : MathState) (a : Address) : m Hash32
def accountTrieMap (consts : HashConsts) (σ : MathState) : m (Std.ExtTreeMap Nibbles ByteArray)
def mathStateRoot (consts : HashConsts) (σ : MathState) : m Hash32
def CodeAuthentic (σ : MathState) : Prop -- every stored (h,c) has keccak256 c = h; no availability claim
def CodeChangesAuthentic (d : BlockDiff) : Prop -- same property for codeChanges
-- constsId names Id.run (HashConsts.query (m := Id)); a proof interpretation,
-- not State execution-time acquisition or a new public constants definition (Q57).
def ModelsCode (ps : PreState Id) : Prop :=                    -- SC7
  ps.getCode constsId.emptyCodeHash = .ok ByteArray.empty ∧
  (∀ h code, ps.getCode h = .ok code → keccak256 code = h)
def ModelsRoot (ps : PreState Id) (σ : MathState) : Prop :=     -- SC8
  ∀ d r, BlockDiff.WF σ d → ps.stateRoot d = .ok r →
    r = Id.run (mathStateRoot (m := Id) constsId (σ.apply d))
def Models (ps : PreState Id) (σ : MathState) : Prop :=
  MathState.WF σ ∧ CodeAuthentic σ ∧
  ModelsLookups constsId ps σ ∧ ModelsCode ps ∧ ModelsRoot ps σ
-- The Id check HashConsts.query (m := Id) = HashConsts.literals is EthHash's (EthHash §7).
-- for the witness backend and EthSecurity
def StateCollision (db : NodeDB) (codes : List (Hash32 × ByteArray)) (σ : MathState)
    : Option (ByteArray × ByteArray) -- include node, secure-key AND code preimages
instance : TrieValue U256   -- discharged Q53: encodeStorage; Valid v := True
                           -- ordinary encode_ne_empty for every v, including RLP zero
```

These decoding and model-root helpers receive the caller's record (F20), using `variable (consts : HashConsts)` and local EELS notation for defaults. Backend callers with an existing constants field project that field; the helpers never acquire constants or substitute `HashConsts.literals` in generic execution. The Id laws here keep their concrete interpretation premise; F20 does not discharge generic oracle coupling.

Q57 leaves full `Models` and `ModelsRoot` binary and `ModelsCode` unary at this
concrete Id interpretation. When the execution record equals `constsId`, rewriting its lookup
conjunct supplies `ModelsLookups` at that record. Only `emptyCodeHash` affects the
local lookup predicate; equality of that field alone cannot establish the full
record/root/decoder coherence premises. Arbitrary-record lookup agreement gives
no concrete root/hash agreement for a noncoherent record.

Q53's supplied U256 instance proves `encodeStorage v ≠ empty` for every value: zero
encodes as `80`, independently of supplied-default deletion. Actual storage maps omit
zero by their caller semantics (SC2); that is a `NoDefault` obligation, distinct from
stored-value `PrepareSafe`. The U256 instance and its all-value encoding laws, plus
the contextual Account encoder and its complete-domain binding law, are discharged;
callback/traversal and complete
root/source bridges remain unimplemented.
Bare `Account` requires the per-address storage root/callback (`merkle_patricia_trie.py:429–433`);
EthStateCommit owns that contextual integration, its exact encoding, address/callback
ordering and source correspondence. `TrieValue.encode : Account → ByteArray` alone
cannot supply the missing context. This clarification invents no Account instance,
root API or secured traversal/collision policy. Concrete source agreement retains
supported non-`None` interpretation, exact equality/dispatch, complete source-schema
and assembled-node `Encodable` (Q47), coherent F20 constants and host premises.

Q55's supplied complete decoder is a generic `KeccakQuery` action, with
its cache/acquisition contract owned by EthCommit C13–C14/§7.6. Concrete witness
agreement uses `Id.run (decodeRoot consts.emptyTrieRoot db r) = .ok t` and the
actual Id interpretation with coherent caller-supplied F20 constants. A decoded
cache equals a referenced DB key only under authenticity and raw length ≥32;
arbitrary alias-keyed DB admission still retains the actual raw-preimage digest.
The Id witness thunk is not a generic result-cache representation. Generic
`PreState m` agreement needs a real query interpretation/action-lifetime bridge;
Q55 chooses none and adds no local constants acquisition.

## 6. Data structures

The storage decoder uses the public strict RLP parser and bounded integer provider
(§3), with numeric construction limited to admitted payloads of at most
32 bytes. `accountTrieMap` and `storageTrieMap` build
`ExtTreeMap Nibbles ByteArray` views on demand. The full-state provider
uses these views through SC4 (EthStateFull §3). For a map with
`n` visited raw entries, the ordered-list traversal takes O(n) time
and O(n) list space. It materializes one account list and one slot
list per reached raw storage map. The prepared-map insertions use an
estimated O(n log(n+1)) key comparisons for that traversal. Leaf
encoding, secure-key hashing, the per-account storage roots and the
final canonical trie root have separate costs. Full-state cost remains
open. A direct ordered-tree fold is a separate optimization under
`LawfulMonad`.

## 7. Contract and laws

### 7.1 Encoding laws [C], feeds [S]

- Storage-wire nonempty and injectivity laws are discharged in §3 on every U256, with the Q47 domain proved from the public 32-byte payload bound. Account-wire nonempty is unconditional; injectivity in `(acc, root)` is discharged under both exact assembled Q47 premises in §3. Storage SC10 is discharged above on nonzero words. Account SC10 is discharged as `decodeAccountLeaf consts (encodeAccount acc root) = .ok (acc, root)` for every supplied `consts`, under complete assembled `Rlp.Encodable (.list [Rlp.ofNat acc.nonce, Rlp.ofNat acc.balance.toNat, .bytes root.toBytes.toByteArray, .bytes acc.codeHash.toBytes.toByteArray])` (Q47, §3). This premise includes child and joined encoded-payload bounds; it supplies no inverse outside that domain.
- `storageRoot σ a = emptyTrieRoot ↔ σ.storage a` is empty (given `WF`; ⇐ by definition, ⇒ needs collision freedom and is stated as "or collision").
- `mathStateRoot` depends on the optional account observations and the storage
  words at present accounts. Equal observations give equal complete actions
  with the same constants and instances. The private proof,
  `mathStateRoot_congr_observers` in `MathStateRoot.lean`, follows the ordered
  account traversal and compares the selected slot lists after dropping zero
  values. Missing, empty and zero-only storage maps have the same effect. The
  code table and storage at absent accounts have no effect on the action.

### 7.2 Root and apply [C], [R]

- **SC4 prepared storage provenance (proved in `Id`).** For every successful
  lookup in `Id.run (storageTrieMap (m := Id) σ addr)`, the last contributing
  raw slot in the ascending traversal of the selected raw slot map gives the
  stored wire. The raw lookup at that slot returns the same nonzero value.
  Concrete Keccak over the slot's full 32 bytes gives its digest path, which
  has size 64. The stored wire is exactly `encodeStorage` of that value and
  is nonempty. These private laws concern the prepared map. Generic oracle
  coupling and canonical source root agreement remain separate.
- **SC4 prepared account provenance (proved in `Id`).** For every successful
  lookup in `Id.run (accountTrieMap (m := Id) consts σ)`, take the last row in
  the ascending traversal of present raw accounts whose address has the
  selected digest path. Its address is the last matching raw address, and
  the raw lookup at that address returns the row's account. Concrete Keccak
  over the full 20-byte address gives the digest path, of size 64. The
  stored wire is exactly `encodeAccount` of that account with its concrete
  `storageRoot` under the supplied constants, and the wire is nonempty. These
  private laws concern the prepared map. Generic oracle coupling and
  canonical source root agreement remain separate.
- **SC4 prepared leaf wire caps (proved in `Id`).** A stored storage wire
  has at most 33 bytes because its minimal U256 payload has at most 32 bytes.
  If the account of the last matching raw address has nonce `< 2^256`, the
  stored account wire has at most 134 bytes. Each of its four encoded fields
  has at most 33 bytes, and the complete list prefix has at most two bytes.
- **SC4 prepared map bounds (proved in `Id`).** Every entry in a prepared
  storage map pairs a 64-nibble digest path with a nonempty wire of at most
  33 bytes. Every entry in the prepared account map pairs a 64-nibble digest
  path with a nonempty wire of at most 134 bytes if, at each stored path,
  the account of the last matching raw address has nonce `< 2^256`. That
  account is present in the raw account map, so the same bound on every
  present raw account implies the premise. No proof uses these bounds yet.
  They describe the prepared maps that `mathStateRoot` and `storageRoot`
  pass to `mathRoot` (EthCommit C8), which runs C7 only when the map is
  nonempty.
- **SC4 singleton and empty storage roots (proved in `Id`).** If one present
  nonzero slot is the only nonzero value at the selected address, its digest
  path maps to the complete storage wire and every other prepared lookup is
  absent. The root hashes the two-item RLP list of that compact leaf path and
  the complete storage wire. When every present slot is zero, the prepared map
  is empty and the root is the supplied empty trie constant. Both laws concern
  the storage map of the selected address.
- **One selected storage write.** Assume an explicit write at one slot,
  with no other slot writes and no storage clear at that address. In the
  concrete `Id` interpretation, the prepared map inserts the complete
  encoded nonzero value if no later raw slot with a nonzero value has the
  same digest path. A zero write erases the path if no other raw slot with
  a nonzero value has that path. Every other prepared lookup is unchanged.
  Each equality gives the canonical storage root of the edited prepared
  map, using the supplied empty trie root. These laws stay private until the
  source root agreement proof below uses them.
- **Source root agreement (open).** The full backend must prove the commuting
  equation for `mathStateRoot (σ.apply d)`, the root after
  `apply_changes_to_state` (`state_mpt.py:133–161`) or
  `State.compute_state_root` (`state_mpt.py:82–120`). EELS prepares each raw
  dictionary in insertion order (`merkle_patricia_trie.py:407–475` at
  `59c1473d`). Different complete leaves at a shared digest path can therefore
  give different roots under source and SC4 traversal. Under a fixed hash
  interpretation, equal complete encoded leaves wherever prepared paths
  coincide suffice to compare reordered writes. This includes distinct
  digest paths. Apply that condition to storage writes first and then to
  account writes with the resulting storage roots. The proof needs the source
  and encoding premises and coherent caller-supplied F20 constants. In
  particular, `emptyTrieRoot` must agree with EELS's `EMPTY_TRIE_ROOT`.
  Equal prepared maps can have different query order. Generic ordered-action
  agreement and `ModelsRoot` require separate proofs.
- **Secure-key collision evidence.** Last-write replacement can remove an
  earlier leaf from the final prepared map. Extraction must preserve both
  relevant preimages and their actual answers through recorded observations
  or justified replay under the same interpretation.
- **Lenient decodings are collision-guarded:** if a leaf decoded by `decodeAccountLeaf` is not the canonical encoding of the result, then no WF σ with the same root has it without a collision, since the leaf bytes are part of an authenticated node.
- **Witness agreement (lifting `EthCommit.decode_agreement`):** for the witness backend `ps` built from authenticated `db` and `codes`, coherent HashConsts, explicit `Id.run (decodeRoot consts.emptyTrieRoot db r) = .ok t` premises at the triggered roots, and parent root `r`, and every structurally WF, code-authentic σ with `mathStateRoot σ = r`: `Models ps σ ∨ (StateCollision db codes σ).isSome`. The storage-trie part applies `decode_agreement` per account, with the storage root taken from the authenticated account leaf. Code-store authenticity is an additional premise because the state root does not commit to the code store's values.

### 7.3 Code [C]

- **Empty constants.** Under D5 the constants are `HashConsts` fields queried through the oracle; the literals (`HashConsts.literals`, `EthBase`) are only their values at `Id`. This subsection's hash-agreement laws use `consts = Id.run HashConsts.query`. `EthHash` owns the check `HashConsts.query (m := Id) = HashConsts.literals` (`EthHash` §7), so this module states no separate literal-equality theorem.
- **Raw application.** If `CodeAuthentic σ` and `CodeChangesAuthentic d`
  hold, `CodeAuthentic (σ.apply d)` follows. A raw lookup in the result
  takes the changed bytes when present and the old bytes otherwise.
  This private proof includes the reserved key. The separate
  `MathState.code?` observer returns empty bytes at that key.
- **Provider success.** At coherent Id constants, an authentic mathematical
  state supplies the digest equation for every successful provider answer
  that agrees with its mathematical code lookup. The reserved query must
  also have an explicit successful empty answer. The private client proves
  `ModelsCode` from these premises.
- **Open `setCode` agreement.** If every `EthState.setCode` call passes
  `keccak256 code`, every `BlockDiff.codeChanges` entry `(h, c)` must have
  `keccak256 c = h` and `h ≠ consts.emptyCodeHash`.

### Informal correctness argument

**Claim.** The account/storage adapters connect successful provider answers and roots to MathState, with code authenticity and collisions treated explicitly rather than inferred from structural state well-formedness.

**Premises.** EthState structural laws, EthCommit canonical root laws, exact account RLP field order, CodeAuthentic σ, and CodeChangesAuthentic for updates that introduce code.

**Argument.** Canonical account encoding is injective under both complete assembled Q47 domains by the four field codecs; storage maps omit zero values, while the total storage encoder preserves the canonical integer encoding even at zero. Apply the trie equation first to each storage map, then to the account map whose leaves include those storage roots. This yields mathStateRoot and the root clause of Models. Code storage is a separate map: state roots bind account code hashes, but do not authenticate the bytes stored under them. CodeAuthentic supplies that missing equation. Compare successful witness paths with the mathematical paths: equal encoded preimages permit descent; differing preimages with equal hashes yield a collision. The extractor must include trie nodes, secure-key preimages and code preimages from both the witness and σ, not only node DB entries.

**Open obligations.** Complete the collision extractor and its finite query set,
lenient leaf-decoding refinement, and backend code and root agreement. The
reserved-hash success required by `ModelsCode` gives no availability guarantee
for other hashes. Backend progress is a separate obligation.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Depends on:** `EthState`, `EthCommit`
- **Used by:** `EthStateFull`, `EthStateWitness`, `EthSecurity` (proofs).
- **Seams:** the `Models` predicate is the contract every backend proves and every refinement theorem over `executeBlock` assumes; `mathStateRoot` is what `EthBlock`'s state-root check means semantically.
- **Relies on:** `EthCommit`'s `mathRoot`, `represents` and `decode_agreement`; `EthState`'s `apply`, full `BlockDiff.WF` and `ModelsLookups constsId ps σ`; RLP injectivity from `EthCodec`. Q58's structural-only premise does not replace full WF in the root law.
- **Typed encoding seam (Q53):** U256 `Valid`/nonempty laws and storage-wire injectivity are supplied in §3 independently of zero deletion. Contextual Account/storage-root encoding and binding under both complete Q47 domains are supplied in §3; callback/root/source composition remains open. The initial unsecured typed root domain supplies no secured state/storage root implementation; secure traversal, collisions, source history and generic coupling retain their existing obligations.

## 9. Open decisions

- D5 (broad scope, monad-parametric): the model roots hash through `KeccakQuery` and take `HashConsts`; `Models`, `ModelsCode` and `ModelsRoot` are stated at `PreState Id`. Open: the coupling at generic `m`, and phrasing `StateCollision` over the same oracle as the trie.
- D9, D20 (accepted): `Models` is split exactly as here.
- D16 (accepted): this is the only place encodings meet semantics.
- NEW-STATE-2 (from `EthState`): resolved: DECISIONS B2 (Q30); SC7 has no `.ok none` case.
- Q53: U256 preparation validity and contextual Account integration follow §5/§8, with no bare Account instance or secured policy supplied.
- Q57: the explicit lookup record follows §5; full model/code/root contracts retain the existing concrete Id interpretation and all authentication/collision/progress premises.
- Q100: SC4 traverses the existing ascending raw key order. Section 7.2 owns
  the remaining source correspondence and collision obligations.

## 10. Gaps

- **Decoder consumer bridge (Q55):** implement the explicit concrete Id-run agreement premises and existing error adaptation; prove cache provenance under authenticity/eligible length. Generic action ownership/lifetime, oracle interpretation/coupling and whole state agreement remain open.

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Code agreement integration:** §3 and §7.3 supply the raw graph and Id provider
  predicates and private preservation under raw diff application. Prove
  authenticity of reachable tracker-produced changes and the code clause for
  each backend. Code availability remains a backend progress obligation.

- **Typed encoding integration (Q53):** §3 supplies the U256 encoder,
  instance and wire injectivity, contextual Account encoding with its
  unconditional nonempty and conditional binding laws, and its use
  in mathematical root preparation. Prove callback and root source
  agreement without assuming a bare Account instance. Whole source
  equality/schema/dispatch, assembled-node `Encodable`, F20 and host
  premises remain open, along with the secured traversal source comparison
  proof and the collision, history and generic coupling obligations.

- **Mathematical root agreement (SC4, Q100):** §3 supplies all four §5
  actions with the ordered-list reference. Section 7.2 supplies the private
  selected-slot preparation and canonical storage root laws. Section 7.1
  supplies the private observer congruence. Prove source
  preparation agreement, generic query order, witness root agreement and
  collision extraction (§7.2). Section 3 supplies `ModelsRoot` and
  `Models`, and EthStateFull §7 proves the concrete full provider
  contract. Caller integration and cost checks remain open.

- **Leaf decoding integration:** local lenient account SC5, strict storage SC6 and conditional account/nonzero storage SC10 are discharged in §3. Complete RLP-first order, storage typed admission, statically sequential account-field order, coarse `.malformed .leaf` results and malformed-wire regressions are supplied; account bounded/reference proofs remain separate. Triggered backend lookup/root contexts, authentication/progress, collision-guarded agreement, shared error adaptation/granularity and the remaining X1 failure ledger are open.
- **Falsy empty lists** in account leaves (SC5) look accidental; not reported upstream (P2/§6 discrepancy policy).
- **`StateCollision`** is not yet defined: which pairs (DB entries, inline subterms, canonical encodings of both trie levels) and in which order; its computability and its connection to VCV-io's collision games are open.
- **`storageRoot = emptyTrieRoot ⇒ empty`** needs a collision disjunct; proof strategy follows the trie theorem but is not written.
- **Blockchain-test pre-states** (`EthStateFull`) must satisfy `MathState.WF` (no orphan storage); this is argued from `state_mpt.set_storage`'s assertion (`state_mpt.py:198`) and genesis loading, not checked on the corpus.
- **Re-pin evidence (GAPS-CROSSCUTTING X16)**. Section 3 supplies SC1 and SC2 encoder observations and the strict storage decoder migration at `59c1473d`. SC5 remains lenient. Backend and trie re-pin work remains open.
