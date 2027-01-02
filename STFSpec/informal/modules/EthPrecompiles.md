# `EthPrecompiles`: the Amsterdam precompiled contracts

*Status: informal specification, draft. The standalone SHA256, RIPEMD160, IDENTITY, BLAKE2F, ECRECOVER, P256VERIFY, BN254 ECADD, BN254 ECMUL, BLS12-381 G1ADD, G2ADD, G1MSM, G2MSM, MAP_FP_TO_G1, MAP_FP2_TO_G2 and MODEXP entries and the KZG versioned-hash helper are supplied. The address identifiers, the PointEvaluation constants, private wire helpers and private route with a supplied verifier, private BN254 ECPAIRING wire, charge, ordered fold, both point readers and both subgroup tests, and private BLS map staging are supplied. Date: 2026-12-26. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: interface findings F1, F2, F3, F8, F9, F16 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: D3, D4, D5, D6, D7, D12, D14, D15, D17, D18, D21 · questions: B8/Q43, B13/Q40–Q42, Q19, Q46, Q73, Q83, Q135, Q136.*

Tags: **[V]** verified by reading the pinned source (or running the pinned dependency);
**[I]** inference, not yet checked. Paths are relative to
`src/ethereum/forks/amsterdam/vm/precompiled_contracts/` unless they start with `crypto/`,
`vm/` or a package name; `vm/` means `src/ethereum/forks/amsterdam/vm/`.
EELS `file:line` citations are at `59c1473d` except where marked and those listed in
`STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0`
(`tests-zkevm@v21.0.0`); verified observations are at `e1a316a0` unless marked as at
`59c1473d` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthPrecompiles` specifies the 18 precompiled contracts active in Amsterdam: for each, its
address, gas formula, input parsing and padding, output encoding, and which failures are an
exceptional halt and which are a successful call with empty output. It also owns the EVM byte
codecs for curve points (EIP-196/197, EIP-2537), the KZG
versioned hash, and the address → implementation table. It specifies the EIP-2537 MSM discount
tables, but their values are `GasCosts` fields defined in `EthFork` (DECISIONS B8). It sits beside opcode stepping in layer
L3 (ARCHITECTURE §2, §5.5): it depends on `EthVmCore` for the gas meter and halt type, on
`EthPairing` (hence `EthCurve`, `EthField`) for the mathematics, and on `EthHash`. The runner
reaches it only through the table that `EthFork` installs (D17), so no opcode proof depends on
it. D12 puts three deliverables in scope: this executable behaviour (i), mathematical
correctness through the Mathlib partners (ii), and cryptographic-security statements (iii).

## 2. Requirements

### 2.1 Calling convention (all precompiles)

- **Dispatch.** If the message's `code_address` is a key of `PRE_COMPILED_CONTRACTS` and
  precompiles are not disabled for this frame, the runner calls the implementation instead of
  interpreting code (`vm/interpreter.py:432–435`) [V]. Value transfer happens first (`:418–431`).
  `disable_precompiles` is set when the target is an EIP-7702 delegation
  (`vm/interpreter.py:189`); that is the runner's concern (`EthVmRunner`). All precompile
  addresses are pre-warmed (`vm/interpreter.py:167`); `EthPrecompiles` exports the address set.
- **Effects.** Every implementation reads only `evm.call_data`, calls `charge_gas` (execution
  gas only, `vm/gas.py:396–410`, `:379–393`) and assigns `evm.output`, or raises [V: every file
  read]. No precompile touches state, logs, refunds, state gas, return data or memory.
- **Failure → outcome** (`STFSpec/informal/CONTRACT.md` O8/O9). Any `ExceptionalHalt` (including
  `OutOfGasError`, `InvalidParameter`, `KZGProofError`, `vm/exceptions.py:51`, `:110`, `:134`)
  is handled by the runner: state gas restored, remaining gas forfeited, output `b""`, tx state
  restored to the pre-call snapshot, so value transfer is undone (`vm/interpreter.py:450–468`)
  [V]. The error class is not otherwise observable in the guest output [I: only success/failure
  reaches the parent or the receipt]. "Empty output" failures (ECRECOVER, P256VERIFY) are
  **successful** calls with `output = b""`.
- **Normal form.** Every precompile is equivalent to: *(a)* pre-charge validity checks,
  *(b)* `charge_gas(cost(data))`, *(c)* a computation that returns output or halts. Pre-charge
  failures and post-charge failures are both exceptional halts and forfeit all gas, so the
  position of a check relative to the charge is unobservable [I, relies on the previous point];
  the gas *amount* on success paths is observable exactly.
- **Padding.** `buffer_read(data, start, size)` returns `data[start:start+size]` right-padded
  with zeros to `size` (`vm/memory.py:63–83`) [V]. ECRECOVER, MODEXP,
  ECADD and ECMUL use their padded input windows. P256VERIFY checks the
  complete input length before reading its words.
- **Arithmetic types.** Lengths and word counts are `Uint` (unbounded); `ceil32(len)//32` is
  `⌈len/32⌉` (`utils/numeric.py`); gas values are `ExecutionGas` (`Nat` in the spec, never
  wrapping).

### 2.2 Address, gas, input and output per precompile

Addresses from `__init__.py:38–55`; gas constants from `vm/gas.py:103–128` [V]. "Halt" means
exceptional halt; `⌈n⌉₃₂ := ⌈len(data)/32⌉`.

| Addr | Name (EELS) | Gas | Pre-charge checks (halt) | Output / post-charge failures |
|---|---|---|---|---|
| `0x01` | `ecrecover` | 3000 | — | 32-byte left-padded address, or **empty** on any invalid input |
| `0x02` | `sha256` | `60 + 12·⌈n⌉₃₂` | — | `SHA-256(data)`, 32 bytes |
| `0x03` | `ripemd160` | `600 + 120·⌈n⌉₃₂` | — | `RIPEMD-160(data)` left-padded to 32 bytes |
| `0x04` | `identity` | `15 + 3·⌈n⌉₃₂` | — | `data` |
| `0x05` | `modexp` | EIP-7883 (§2.3) | any length `> 1024` | `mod_len` bytes (§2.3) |
| `0x06` | `alt_bn128_add` | 150 | — | 64 bytes `x‖y`; invalid point → halt |
| `0x07` | `alt_bn128_mul` | 6000 | — | 64 bytes; invalid point → halt |
| `0x08` | `alt_bn128_pairing_check` | `45000 + 34000·⌊len/192⌋` | — | 32-byte `1`/`0`; `len mod 192 ≠ 0`, invalid point, G2 not in subgroup → halt |
| `0x09` | `blake2f` | `rounds` | `len ≠ 213` | 64 bytes; `f ∉ {0,1}` → halt |
| `0x0a` | `point_evaluation` | 50000 | `len ≠ 192` | 64 bytes `4096‖BLS_MODULUS`; any verification failure → halt |
| `0x0b` | `bls12_g1_add` | 375 | `len ≠ 256` | 128 bytes; invalid point → halt |
| `0x0c` | `bls12_g1_msm` | `k·12000·disc₁(k)/1000` | `len = 0` or `len mod 160 ≠ 0` | 128 bytes; invalid point or not in G1 → halt |
| `0x0d` | `bls12_g2_add` | 600 | `len ≠ 512` | 256 bytes; invalid point → halt |
| `0x0e` | `bls12_g2_msm` | `k·22500·disc₂(k)/1000` | `len = 0` or `len mod 288 ≠ 0` | 256 bytes; invalid or not in G2 → halt |
| `0x0f` | `bls12_pairing` | `32600·k + 37700` | `len = 0` or `len mod 384 ≠ 0` | 32-byte `1`/`0`; invalid or not in subgroup → halt |
| `0x10` | `bls12_map_fp_to_g1` | 5500 | `len ≠ 64` | 128 bytes; `fp ≥ q` → halt |
| `0x11` | `bls12_map_fp2_to_g2` | 23800 | `len ≠ 128` | 256 bytes; component `≥ q` → halt |
| `0x100` | `p256verify` | 6900 | — | 32-byte `1`, or **empty** on any invalid input or length `≠ 160` |

### 2.3 Details

**ECRECOVER** (`ecrecover.py:26–64`, supplied) [V at `59c1473d`]. Charge
`cfg.costs.precompileEcrecover` before reading the input. Amsterdam sets it to
3000 (`:40`). Read `h = data[0:32]`,
`v = data[32:64]`, `r = data[64:96]`, `s = data[96:128]` with zero padding (`:43–47`). Return
empty unless `v ∈ {27, 28}` (the full 32-byte word, so `v = 27 + 2^8` fails), `0 < r < n`,
`0 < s < n` (`:49–54`); high `s` is accepted. Call `EthCurve.Secp256k1.recover r s (v = 28) h`;
on `SignatureError` return empty (`:56–60`). Output
`0¹² ‖ (← KeccakQuery.keccak pub)[12:32]` (`:62–64`): the public-key hash is an oracle query
(D5), so ECRECOVER is a `PrecompileFn m`.

**SHA256 / RIPEMD160 / IDENTITY** (`sha256.py:25–48`, `ripemd160.py:26–51`, `identity.py:23–46`)
[V]. The hashes are Python `hashlib.sha256` and `hashlib.new("ripemd160")`, i.e. host OpenSSL
(`reference.toml` note) [V]; RIPEMD-160 output is 20 bytes, left-padded to 32.
SHA256 charges its base and per-word prices on the original input count,
then hashes the complete input and returns all 32 digest bytes. SHA-256
padding does not affect the charged count. EELS `sha256.py:35–48`.
RIPEMD160 charges on the same rounded input word count with its own
base and per-word prices. After payment it computes a complete 20-byte
digest and pads it on the left to 32 bytes. The prefix preserves any zero
bytes already in the digest. EELS `ripemd160.py:36–51`.

**MODEXP** (`modexp.py:24–176`) [V], EIP-198 as amended by EIP-2565, EIP-7823 and EIP-7883.
1. Read the padded 32-byte big-endian words `bl, el, ml` at offsets 0, 32, 64, in that order.
   Check each before reading the next. The first width greater than 1024 halts without charging.
   The corresponding `.precompileHalt` reasons are `Mod-exp base length is too large`,
   `Mod-exp exponent length is too large` and `Mod-exp modulus length is too large` (`:32–42`).
2. `head` = the first `min(32, el)` bytes of the exponent at offset `96 + bl`, as an integer of
   that many bytes, zero-padded past the end of input (`:44–48`).
3. Pinned gas (`:143–176`): `max(500, complexity(bl, ml) · iterations(el, head))` where, with
   `L = max(bl, ml)` and `w = ⌈L/8⌉`, `complexity = 16` if `L ≤ 32` else `2·w²` (`:94–99`), and
   `iterations = max(1, c)` with `c = 0` if `el ≤ 32 ∧ head = 0`; `c = max(bitlen(head) − 1, 0)`
   if `el ≤ 32`; else `c = 16·(el − 32) + max(bitlen(head) − 1, 0)` (`:122–140`).
4. After payment, if `bl = 0 ∧ ml = 0`, output empty (`:56–58`). Otherwise read `base`, `exp`, `mod` (padded,
   `:60–66`); if `mod = 0`, output `ml` zero bytes (so empty when `ml = 0`) (`:68–69`); else
   output `base^exp mod mod` as exactly `ml` big-endian bytes (`:71–73`).

**Supplied configured MODEXP quote (Q135).** EthVmCore supplies the raw tariff
group and EthFork R-F4 supplies the Amsterdam values. The three public pinned
pricing helpers keep the fixed formula above. The standalone action reads
only `p = cfg.costs.modexp` from its configuration and uses a private quote. For
`L = max(bl, ml)` and `w = ⌈L/8⌉`, select `p.shortComplexity` if
`L ≤ p.shortWidthLimit`, otherwise `p.longComplexityFactor · w²`. Let
`excess = max(el − 32, 0)` and `bits = max(bitlen(head) − 1, 0)`. The
iteration count is `max(1, p.exponentTailFactor · excess + bits)`.
Charge the greater of `p.minimum` and the product of the selected
complexity and iteration count. The configured and fixed quotes agree at
the Amsterdam values for all Nat widths and exponent heads (§7).

The short-width limit affects only the base/modulus complexity branch. It does
not change the 32-byte exponent-head read or the tail breakpoint. The eight-byte
word conversion, long-branch square and one-iteration clamp stay fixed. The
1024-byte limit and the three ordered descriptor failures come before the head
read or payment, independent of price. On the admitted route, the action reads
the padded head before charging. A denial returns `.outOfGas`. Only after
payment does the action test for empty output or read the full operands.
Neither a public raw power operation nor a supported-policy claim for
arbitrary supplied tariffs follows.

**BN254 codec** (`alt_bn128.py:40–137`) [V]. G1: 64 bytes, `x = [0:32]`, `y = [32:64]`
big-endian. Reject `x ≥ q` or `y ≥ q` with `InvalidParameter`. Import `(0, 0)` as the
raw infinity `(0, 0, 0)` and set the third coordinate of every other candidate to one.
Reject an off-curve candidate with `InvalidParameter`. The G1 decoder performs no subgroup
check. G2: 128 bytes in the order
`x_im, x_re, y_im, y_re` (`FQ2((x1, x0))`, `:124–125`); each `< q`; `(0,0,0,0)` ↦ infinity;
on-curve against the twist. Encoding of results: `x‖y`, 32 bytes each, of `toXY` (infinity ↦
64 zero bytes, `EthCurve` R2). In ECADD/ECMUL/ECPAIRING an `InvalidParameter` from decoding is
re-raised as `OutOfGasError` (`:159–160`, `:186–187`, `:225–226`) — still a halt.
- ECADD: decode `data[0:64]`, `data[64:128]` (padded), output `P + Q` (`:153–165`).
- ECMUL: decode `data[0:64]`; scalar `n = data[64:96]` (padded), **not reduced**; output `n·P`
  (`:181–193`).
- ECPAIRING: charge `34000·⌊len/192⌋ + 45000` *before* the length check (`:209–215`); then
  `len mod 192 ≠ 0` halts (`:218–219`); for each 192-byte chunk decode G1 (64) and G2 (128), halt
  if `r·P ≠ ∞` or `r·Q ≠ ∞` (`:227–230`; the G1 check never fails for on-curve points [I]);
  output 32-byte `1` iff the product of pairings is one (`EthPairing.Bn254.pairingCheck`), else
  `0`. Empty input: output `1`.

**BLAKE2F** (`blake2f.py:21–42`) [V]. `len ≠ 213` halts (`:32–33`). Parameters
(`crypto/blake2.py:133–150`, owned by `EthHash`): `rounds` = big-endian `u32` at `[0:4]`;
`h` = 8 little-endian `u64` at `[4:68]`; `m` = 16 at `[68:196]`; `t₀, t₁` at `[196:212]`;
`f = data[212]`. Charge the configured per-round price times `rounds` (`:38`).
The pinned price is one (`vm/gas.py:113`). After payment, `f ∉ {0, 1}` halts
(`:39–40`), and either valid flag selects the corresponding 64-byte F compression
(`EthHash`).

**POINT_EVALUATION** (`point_evaluation.py:32–72`) [V]. `len ≠ 192` halts before charging
(`:44–45`). Fields: `vh = [0:32]`, `z = [32:64]`, `y = [64:96]`, `C = [96:144]`, `π = [144:192]`
(`:47–51`). Charge 50000 (`:54`). Halt unless `vh = 0x01 ‖ SHA-256(C)[1:32]`
(`kzg_commitment_to_versioned_hash`, `crypto/kzg.py:65–74`; `:55–56`). Call
`EthPairing.Kzg.verifyKzgProof C z y π`; **any** exception (`except Exception`, `:59–62`) or
`false` (`:64–65`) halts with `KZGProofError`. Output `U256(4096).to_be_bytes32() ‖
U256(BLS_MODULUS).to_be_bytes32()` (`:69–72`).

**EIP-2537 codec** (`bls12_381/__init__.py`) [V].
- `Fp` element: 64 bytes big-endian, value `< q` (implies 16 leading zero bytes) (`bytes_to_fq`,
  `:426–454`). `Fp2`: `c0 ‖ c1`, 64 bytes each (`bytes_to_fq2`, `:457–487`) — note the order is
  the reverse of BN254's.
- G1: `x ‖ y` (128 bytes); `(0, 0)` ↦ infinity; on-curve; subgroup check only when requested
  (`_bytes_to_g1_cached`, `:309–338`). G2: 256 bytes, `x ‖ y` as `Fp2`s (`:495–520`). The
  redundant `x ≥ field_modulus` tests at `:322–325` compare an `FQ` with an `int` and are always
  false after `bytes_to_fq` [V: evaluated]; the spec omits them.
- The `lru_cache` wrappers (`:308`, `:494`) are caches and **not semantic** (ARCHITECTURE §7).
- Encoding: `toXY` coordinates as 64-byte big-endian, infinity ↦ zeros (`g1_to_bytes`, `:372–391`;
  `fq2_to_bytes`, `g2_to_bytes`, `:554–591`).
- Scalar pairs: 160 bytes = G1 (with subgroup check) ‖ 32-byte scalar; 288 bytes = G2 (with
  subgroup check) ‖ 32-byte scalar; scalars unreduced (`decode_g1_scalar_pair`, `:394–423`;
  `decode_g2_scalar_pair`, `:594–622`).
- Discounts: `G1_K_DISCOUNT` (`:37`, 128 entries, 1000 … 519), `G2_K_DISCOUNT` (`:168`, 128
  entries, 1000 … 524), `G1_MAX_DISCOUNT = 519`, `G2_MAX_DISCOUNT = 524`, `MULTIPLIER = 1000`
  (`:299–301`) [V: lengths evaluated]. Index `k − 1` for `k ≤ 128`. These are pricing
  dependencies, so they are `GasCosts` fields (`blsG1KDiscount`, `blsG2KDiscount`,
  `blsG1MaxDiscount`, `blsG2MaxDiscount`, `blsMultiplier`; DECISIONS B8, F9) read from `cfg`; the
  Amsterdam values live in `EthFork`.

**EIP-2537 operations** (`bls12_381_g1.py`, `bls12_381_g2.py`, `bls12_381_pairing.py`) [V].
- G1ADD/G2ADD: require exactly 256 or 512 input bytes respectively before charging.
  Charge the selected `precompileBlsG1Add` or `precompileBlsG2Add` tariff, then
  decode the left and right points in order **without** subgroup checks.
  An invalid length or point gives `.invalidParameter`. Denied payment
  gives `.outOfGas`. Success returns the normalized sum in 128 or 256 bytes
  (`g1.py:39–67`, `g2.py:40–68`).
- G1MSM/G2MSM use the standalone boundary below (Q136). The one-pair
  case is the former G1MUL/G2MUL. EEST `bls12_g1mul` and `bls12_g2mul`
  target the MSM addresses.
- PAIRING: gas `32600·k + 37700` (literals in EELS, `pairing.py:45–47`; here the `GasCosts`
  fields `blsPairingPerPair` and `blsPairingBase`, B8, F9). Require a
  nonempty multiple of 384 bytes before payment. For each chunk, decode the
  128-byte G1 point and check its subgroup, then decode the 256-byte G2
  point and check its subgroup (`:51–63`). The output is `0³¹‖01` when
  the product of pairings is one and `0³²` otherwise (`:67–70`).
- MAP_FP_TO_G1: require 64 bytes, pay the configured price and decode a
  canonical field residue. The standalone entry calls the EthCurve R8 bridge
  for the once-cleared point and returns all 128 normalized bytes. An isogeny
  kernel input can return the all-zero infinity encoding as a paid success
  (`g1.py:136–149` at `59c1473d`).
- MAP_FP2_TO_G2: require 128 bytes, pay the configured price and decode
  the canonical field pair in c0, c1 order. The standalone entry calls the
  EthCurve R8 bridge for the once-cleared point and returns all 256 normalized
  bytes. EELS repeats its pure field decode before mapping
  (`g2.py:137–151` at `59c1473d`).

**Standalone BLS12-381 MSM pricing (Q136).** Each constructor
takes the two local proofs in §5. It does not need the other curve's array.
No proof bounds the selected array from above, requires monotonic discounts
or requires a positive price. The raw `VmConfig` and its fields stay
unrestricted by this boundary.

Reject empty inputs and lengths not divisible by the selected pair width
with `.invalidParameter` before quoting or decoding. For valid length,
let `k = len / pairLength`, with widths 160 for G1 and 288 for G2.
For `k ≤ 128` select slot `k - 1` in the selected array. For `k > 128`
use the selected fallback without indexing the array. Use the selected
`precompileBlsG1Mul` or `precompileBlsG2Mul` and compute
`k * mulCost * discount / cfg.costs.blsMultiplier` with natural division.
The source uses its pinned `MULTIPLIER`. The standalone closure uses the
configured counterpart. EthFork R-F4 owns the Amsterdam prices. In the
source with overridden tariff constants, a missing reached slot fails
before division, and a zero divisor fails before payment. The construction
proofs exclude both cases without adding a nominal halt.

Pay before decoding any pair, and return `.outOfGas` if payment is denied.
After payment, visit the pairs in input order. Check point fields, curve
membership and subgroup membership, then use the full unreduced scalar.
Stop at the first invalid pair with `.invalidParameter`. On success return
the encoded sum `Σ mᵢ·Pᵢ` and the complete paid meter. The source interleaves
each pair's decode with its multiplication and accumulation. The executable
keeps the first rejected pair and all returned values. For G1, both paid
paths use the projective subgroup comparison of §7 after curve admission.
The reference retains the order multiplication. The executable keeps the
reference fold for one pair and uses the Array bucket kernel on larger
lists. The selected width depends only on the admitted count and does not
affect pricing or wire admission. The complete result laws are in §7.
See `bls12_381/bls12_381_g1.py:89–118`,
`bls12_381/bls12_381_g2.py:90–119` and
`bls12_381/__init__.py:394–423,594–622` [V at `59c1473d`].

**P256VERIFY** (`p256verify.py:31–90`) [V], EIP-7951. Charge 6900 **first** (`:44`); then
`len ≠ 160` → empty (`:46–47`). Read `h, r, s, qx, qy` (32 bytes each, `:50–59`). Empty unless
`0 < r < n`, `0 < s < n`, `qx < p`, `qy < p`, `(qx, qy) ≠ (0, 0)`, on curve (`:63–83`), and
`EthCurve.P256.verify` succeeds (`:85–88`). The coordinate bounds apply
before Q128's raw verifier. On success write `0³¹‖01` (`:90`). A paid
rejection retains the current output, initially empty in the reached
frame (`vm/interpreter.py:229–230`).

**R-total.** Every function is total on all byte inputs and all gas values; no Python exception
other than `ExceptionalHalt` is reachable from these files on EELS's own paths [I: checked by
reading for each file; residual risk is host-level, §10]. The MSM totality
requirement concerns the standalone closures constructed with Q136's proofs.
It does not extend to modified source tables or divisors. The failure ledger (maintained outside this repository)
holds the conservative superset of candidate sites: the
frame-exit consumer set is fully witnessed on the fixture corpus, and some static
sites remain unresolved.

### 2.4 Raw KZG versioned-hash helper

The supplied pure helper is separate from the precompile calling convention.
EELS crypto/kzg.py:65–74 directly hashes its raw byte argument, constructs Bytes32,
drops SHA byte zero, prepends the global one-byte tag and constructs VersionedHash.
The annotation does not invoke the separate KZGCommitment constructor.
The raw helper has no 48-byte guard, curve/proof check, gas charge, configuration,
state or hashing effect. Its result is Base.VersionedHash, the existing Hash32
semantic domain; there is no competing Kzg type.

The complete all-input equation in §7 uses Q46's total SHA-256 extension.
Pinned source/FIPS correspondence separately requires actual 8 * commitment.size < 2^64
and successful host/hash/constructor operations. Typed callers constructing KZGCommitment
retain their separate 48-byte admission. Frozen source observations exercise 917 raw
inputs (262 of width 48 and 655 of other widths); all raw calls return. Separate
constructors admit the 262 and reject the 655. Finite observations and source inspection
do not establish universal Python-host execution.

The wire tag is the fixed global algorithm value at `crypto/kzg.py:54`, already owned
here. Under adopted F2 and accepted Q73, shared algorithm values stay outside Fork;
D3/B8/F8 concern selected Amsterdam parameters. This interpretation needs no new
configuration field, public version argument or decision. There is no explicit KZG
exemption, and none is claimed. The supplied PointEvaluation tag aliases the canonical
Kzg value. The pinned source repeats the same byte in
`point_evaluation.py:29` and in `forks/amsterdam/transactions.py:64`, which EthBlock §3
plans as `versionedHashVersionKzg`; both are source duplicates of this one value, not
competing owners. EthBlock cannot import EthPrecompiles (`scripts/boundaries.toml`), so
a shared lower owner for the tag remains open.

## 3. EELS source map

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::ECRECOVER_ADDRESS` | 38 | `ecrecoverAddress : Address` | `0x01`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::SHA256_ADDRESS` | 39 | `sha256Address` | `0x02`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::RIPEMD160_ADDRESS` | 40 | `ripemd160Address` | `0x03`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::IDENTITY_ADDRESS` | 41 | `identityAddress` | `0x04`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::MODEXP_ADDRESS` | 42 | `modexpAddress` | `0x05`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::ALT_BN128_ADD_ADDRESS` | 43 | `altBn128AddAddress` | `0x06`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::ALT_BN128_MUL_ADDRESS` | 44 | `altBn128MulAddress` | `0x07`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::ALT_BN128_PAIRING_CHECK_ADDRESS` | 45 | `altBn128PairingCheckAddress` | `0x08`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::BLAKE2F_ADDRESS` | 46 | `blake2fAddress` | `0x09`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::POINT_EVALUATION_ADDRESS` | 47 | `pointEvaluationAddress` | `0x0a`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::BLS12_G1_ADD_ADDRESS` | 48 | `bls12G1AddAddress` | `0x0b`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::BLS12_G1_MSM_ADDRESS` | 49 | `bls12G1MsmAddress` | `0x0c`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::BLS12_G2_ADD_ADDRESS` | 50 | `bls12G2AddAddress` | `0x0d`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::BLS12_G2_MSM_ADDRESS` | 51 | `bls12G2MsmAddress` | `0x0e`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::BLS12_PAIRING_ADDRESS` | 52 | `bls12PairingAddress` | `0x0f`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::BLS12_MAP_FP_TO_G1_ADDRESS` | 53 | `bls12MapFpToG1Address` | `0x10`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::BLS12_MAP_FP2_TO_G2_ADDRESS` | 54 | `bls12MapFp2ToG2Address` | `0x11`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/__init__.py::P256VERIFY_ADDRESS` | 55 | `p256verifyAddress` | `0x100`. Supplied. |
| `forks/amsterdam/vm/precompiled_contracts/mapping.py::PRE_COMPILED_CONTRACTS` | 59 | `preCompiledContracts : List (Address × Precompile)`, `lookup`, `addresses` | installed by `EthFork` |
| `forks/amsterdam/vm/precompiled_contracts/ecrecover.py::ecrecover` | 26–64 | `ecrecover (cfg : VmConfig) : PrecompileFn m` in `STFSpec/Precompiles/Ecrecover.lean` | Supplied. Charges before padded reads and recovery. Only a recovered key reaches the D5 query. |
| `forks/amsterdam/vm/precompiled_contracts/sha256.py::sha256` | 25 | `sha256 (cfg : VmConfig) : PrecompileFn m` | Supplied. Charges through Core and returns the complete EthHash digest. Q46 supplies the source domain. The private lawful Q83 certificate is in §7. |
| `forks/amsterdam/vm/precompiled_contracts/ripemd160.py::ripemd160` | 26 | `ripemd160 (cfg : VmConfig) : PrecompileFn m` | Supplied. Charges through Core, then pads the complete EthHash digest with 12 leading zero bytes. Host correspondence uses Q19 and DISC-005. |
| `forks/amsterdam/vm/precompiled_contracts/identity.py::identity` | 23 | `identity (cfg : VmConfig) : PrecompileFn m` | Supplied. Charges through Core and returns the original bytes. The private lawful Q83 certificate is in §7. |
| `forks/amsterdam/vm/precompiled_contracts/modexp.py::modexp` | 24–73 | `modexp (cfg : VmConfig) : PrecompileFn m` in `STFSpec/Precompiles/Modexp.lean` | Supplied, standalone. Ordered descriptor checks precede the head read and private Q135 quote. Core charges before the full operand reads or empty result. The private arithmetic uses `PrimeFieldRef.pow` above modulus one (§7), without the separate public `powMod` of EthField R7. |
| `forks/amsterdam/vm/precompiled_contracts/modexp.py::complexity` | 76 | `Modexp.complexity : Nat → Nat → Nat` | Supplied. Use the larger width and the eight-byte word count. |
| `forks/amsterdam/vm/precompiled_contracts/modexp.py::iterations` | 102 | `Modexp.iterations : Nat → Nat → Nat` | Supplied. Complete zero-safe bit count and the exact term for exponent widths above 32. |
| `forks/amsterdam/vm/precompiled_contracts/modexp.py::gas_cost` | 143 | `Modexp.gasCost : Nat → Nat → Nat → Nat → Nat` | Supplied. Multiply complexity by iterations and take the maximum with 500. |
| `forks/amsterdam/vm/precompiled_contracts/alt_bn128.py::bytes_to_g1` | 40–83 | Private `bytesToG1` in `STFSpec/Precompiles/Bn254G1.lean` and private `bytesToG1` in `STFSpec/Precompiles/Bn254PairingWire.lean` | The standalone entries use the checked field decoder and on-curve test. The ECPAIRING reader uses the same canonical words and curve on the admitted 64-byte field. The two private decoders duplicate one source function. The public raw adapter remains open. |
| `forks/amsterdam/vm/precompiled_contracts/alt_bn128.py::bytes_to_g2` | 86–137 | Private `bytesToG2` in `STFSpec/Precompiles/Bn254PairingWire.lean` | Read the four canonical field words from the packed 128-byte field, construct the exact homogeneous triple and test the twist equation. |
| `forks/amsterdam/vm/precompiled_contracts/alt_bn128.py::alt_bn128_add` | 140–165 | `altBn128Add (cfg : VmConfig) : PrecompileFn m` in `STFSpec/Precompiles/Bn254G1.lean` | Supplied. Charge `cfg.costs.precompileEcAdd`, decode the left and right padded points in order and return the complete normalized sum. Paid point rejection gives `.outOfGas`. |
| `forks/amsterdam/vm/precompiled_contracts/alt_bn128.py::alt_bn128_mul` | 168–193 | `altBn128Mul (cfg : VmConfig) : PrecompileFn m` in `STFSpec/Precompiles/Bn254G1.lean` | Supplied. Charge `cfg.costs.precompileEcMul`, decode the padded point, read the whole padded scalar as a natural and return the complete normalized product. Paid point rejection gives `.outOfGas`. |
| `forks/amsterdam/vm/precompiled_contracts/alt_bn128.py::alt_bn128_pairing_check` | 196–237 | Private `prepare`, `pairFields`, `route` and `pairingOutput` in `STFSpec/Precompiles/Bn254PairingWire.lean` | Charge precedes width validation (`:206–219`). The route passes the two packed windows to supplied point readers, checks both subgroups and accumulates the pair in source order (`:220–232`). The final predicate selects the full Boolean word (`:234–237`). Both concrete point readers and subgroup predicates are supplied. The concrete pairing accumulator and installed entry remain open. |
| `forks/amsterdam/vm/precompiled_contracts/blake2f.py::blake2f` | 21 | `blake2f (cfg : VmConfig) : PrecompileFn m` | Supplied, total on raw inputs. Reject a wrong length, parse 213 bytes, charge through Core, then reject an invalid flag or return the whole paid meter and the 64-byte EthHash result. The four case equations and complete byte law are discharged in §7. §4 exercises every branch. Runner dispatch and halt settlement remain open. |
| `forks/amsterdam/vm/precompiled_contracts/point_evaluation.py::FIELD_ELEMENTS_PER_BLOB` | 27 | `PointEvaluation.fieldElementsPerBlob : Nat` | Supplied, exactly `4096`. |
| `forks/amsterdam/vm/precompiled_contracts/point_evaluation.py::BLS_MODULUS` | 28 | `PointEvaluation.blsModulus : Nat` | Supplied as an alias of `STFSpec.Field.Bls12381.r`. |
| `forks/amsterdam/vm/precompiled_contracts/point_evaluation.py::VERSIONED_HASH_VERSION_KZG` | 29 | `PointEvaluation.versionedHashVersionKzg : UInt8` | Supplied as an alias of `Kzg.versionedHashVersionKzg`. |
| `forks/amsterdam/vm/precompiled_contracts/point_evaluation.py::point_evaluation` | 32–72 | Private `splitInput`, `successOutput` and `route` in `STFSpec/Precompiles/PointEvaluationWire.lean` | The five input slices (`:47–51`) and two output words (`:69–72`) have exact byte laws. The route takes a pure typed verifier. Width rejection precedes charging. On payment, a matching versioned hash reaches the verifier. A true result returns the paid meter and all 64 bytes. A false result or a typed error halts. Concrete verifier selection remains open. |
| `crypto/kzg.py::VersionedHash` | 48 | `Base.VersionedHash` (existing Hash32) | semantic domain reused; no new declaration |
| `crypto/kzg.py::VERSIONED_HASH_VERSION_KZG` | 54 | `Kzg.versionedHashVersionKzg : UInt8 := 0x01` | implemented; fixed global wire tag |
| `crypto/kzg.py::kzg_commitment_to_versioned_hash` | 65 | `Kzg.commitmentToVersionedHash : ByteArray → Base.VersionedHash` | implemented in Precompiles/KzgVersionedHash.lean; pure SHA provider |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::G1_K_DISCOUNT` | 37 | field `GasCosts.blsG1KDiscount` | 128 entries; value in `EthFork` (B8) |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::G2_K_DISCOUNT` | 168 | field `GasCosts.blsG2KDiscount` | 128 entries; value in `EthFork` (B8) |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::G1_MAX_DISCOUNT` | 299 | field `GasCosts.blsG1MaxDiscount` (519) | value in `EthFork` (B8) |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::G2_MAX_DISCOUNT` | 300 | field `GasCosts.blsG2MaxDiscount` (524) | value in `EthFork` (B8) |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::MULTIPLIER` | 301 | field `GasCosts.blsMultiplier` (1000) | value in `EthFork` (B8) |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::_bytes_to_g1_cached` | 309 | folded into private `bytesToG1` in `STFSpec/Precompiles/BlsAdd.lean`, with the subgroup branch in the MSM pair decoder | cache dropped (§7 of ARCHITECTURE) |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::bytes_to_g1` | 341 | Private `bytesToG1` in `STFSpec/Precompiles/BlsAdd.lean` | The standalone G1ADD and G1MSM entries use the checked field decoder and the on-curve test. The subgroup test is in the MSM pair decoder. The public `Bls12.bytesToG1` adapter remains open. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::g1_to_bytes` | 372 | `Bls12.g1ToBytes` | |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::decode_g1_scalar_pair` | 394 | Private `Msm.decodeG1Pair` in `STFSpec/Precompiles/BlsAdd.lean` | Subgroup-checked by order multiplication. The G1MSM reference fold uses it after payment. The executable entry uses an equal decoder with the projective subgroup comparison of §7. The public `Bls12.decodeG1ScalarPair` adapter remains open. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::bytes_to_fq` | 426 | `Bls12.bytesToFq` | |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::bytes_to_fq2` | 457 | `Bls12.bytesToFq2` | `c0` first |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::_bytes_to_g2_cached` | 495 | folded into private `bytesToG2` in `STFSpec/Precompiles/BlsAdd.lean`, with the subgroup branch in the MSM pair decoder | cache dropped |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::bytes_to_g2` | 523 | Private `bytesToG2` in `STFSpec/Precompiles/BlsAdd.lean` | The standalone G2ADD and G2MSM entries use the checked field decoder and the on-curve test. The subgroup test is in the MSM pair decoder. The public `Bls12.bytesToG2` adapter remains open. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::fq2_to_bytes` | 554 | `Bls12.fq2ToBytes` | |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::g2_to_bytes` | 573 | `Bls12.g2ToBytes` | |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/__init__.py::decode_g2_scalar_pair` | 594 | Private `Msm.decodeG2Pair` in `STFSpec/Precompiles/BlsAdd.lean` | Subgroup-checked. The standalone G2MSM entry uses it after payment. The public `Bls12.decodeG2ScalarPair` adapter remains open. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g1.py::LENGTH_PER_PAIR` | 36 | `Bls12.g1PairLength = 160` | |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g1.py::bls12_g1_add` | 39–67 | `bls12G1Add (cfg : VmConfig) : PrecompileFn m` in `STFSpec/Precompiles/BlsAdd.lean` | Supplied. Require 256 bytes before payment, then decode the two canonical G1 points in order and return the complete normalized sum. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g1.py::bls12_g1_msm` | 70–118 | `bls12G1Msm` in `STFSpec/Precompiles/BlsAdd.lean` | Supplied under Q136. Use the selected G1 discount-array and divisor proofs. Admit 160-byte pairs, quote, pay and decode in that order. After curve admission, both paid paths use the equivalent subgroup test of §7. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g1.py::bls12_map_fp_to_g1` | 136–149 at `59c1473d` | `bls12MapFpToG1` in `STFSpec/Precompiles/BlsAdd.lean` | Supplied standalone entry. Use the private width, payment, canonical field decode and encoding stages with the EthCurve once-cleared bridge. Table installation remains open. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g2.py::LENGTH_PER_PAIR` | 37 | `Bls12.g2PairLength = 288` | |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g2.py::bls12_g2_add` | 40–68 | `bls12G2Add (cfg : VmConfig) : PrecompileFn m` in `STFSpec/Precompiles/BlsAdd.lean` | Supplied. Require 512 bytes before payment, then decode the two canonical G2 points in order and return the complete normalized sum. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g2.py::bls12_g2_msm` | 71–119 | `bls12G2Msm` in `STFSpec/Precompiles/BlsAdd.lean` | Supplied under Q136. Use the selected G2 discount-array and divisor proofs. Admit 288-byte pairs, quote, pay and decode in that order. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g2.py::bls12_map_fp2_to_g2` | 137–151 at `59c1473d` | `bls12MapFp2ToG2` in `STFSpec/Precompiles/BlsAdd.lean` | Supplied standalone entry. Use the private width, payment, canonical pair decode and encoding stages with the EthCurve once-cleared bridge. Table installation remains open. |
| `forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_pairing.py::bls12_pairing` | 25, 40–70 | Private `preparePairing` and `pairingWireConfigured` in `STFSpec/Precompiles/BlsAdd.lean` | The paid wire stage and meter law are supplied for a caller-provided fold. The standalone `bls12Pairing` entry remains open. |
| `forks/amsterdam/vm/precompiled_contracts/p256verify.py::p256verify` | 31–90 | `p256verify (cfg : VmConfig) : PrecompileFn m` in `STFSpec/Precompiles/P256Verify.lean` | Supplied charge, exact-width input, ordered checks, Q128 verification and complete output. Amsterdam selects 6,900 through configuration. |

The 18 identifiers live in `STFSpec/Precompiles/Addresses.lean` and are
available through `STFSpec.Precompiles`. Each uses `Address.ofNat` and has
the complete 20-byte big-endian value from EELS
`forks/amsterdam/vm/precompiled_contracts/__init__.py:38–55` at `59c1473d`.

**External semantics.** Specified here: `hashlib.sha256` and `hashlib.new("ripemd160")`
(delegated to `EthHash` functions with KATs; the host-OpenSSL dependence is a discrepancy
candidate, §10); `ethereum_types.numeric.{U256, Uint, ulen}` and `ethereum_types.bytes.{Bytes,
Bytes32, Bytes48}` conversions (via `EthBase`). The `py_ecc` names imported by these files
(`optimized_bn128.optimized_curve.*`, `optimized_bn128.optimized_pairing.pairing`,
`optimized_bls12_381.*`, `bls.hash_to_curve.*`, `py_ecc.typing.Optimized_Point3D`) are
specified in `EthField`, `EthCurve` and `EthPairing`; this library uses them only through those
libraries' public API.

The KZG slice supplies exactly these two operations and the ordinary complete law
Kzg.commitmentToVersionedHash_toBytes (§7), all discharged. Private conformance clients
derive size, tag, every suffix position and extensional result determination using only
public Base/Hash/Kzg contracts. The three PointEvaluation constants live in
`STFSpec/Precompiles/PointEvaluationConstants.lean`. They take no inputs and have
no effects or failure branches. `STFSpec/Precompiles/PointEvaluationWire.lean`
supplies the private route with a verifier argument. The route uses the selected
`VmConfig` tariff. Its worker carries the `MeterOk` certificate, and
`routeSatisfies` gives the Q83 witness. Concrete KZG proof verification, table
installation, frame composition and security remain open.

The standalone IDENTITY entry uses Core's `chargeGas` with
`cfg.costs.precompileIdentityBase + cfg.costs.precompileIdentityPerWord * (ceil32 data.size / 32)`.
On payment it returns the complete charged meter and the caller's bytes. On shortage it
returns the nominal Core out-of-gas halt. The grouped §5 binders stay in place, and this
entry makes no Keccak query. Section 7 describes the private exact laws.

### Certified table assembly

EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/mapping.py:59–78`
at `59c1473d` supplies the 18 address-to-entry associations.
`STFSpec/Precompiles/Table.lean` supplies the private `assembleTable` over
the named actions and their Core meter certificates. It consumes the
address declarations in `Addresses.lean` and constructs the existing
`PrecompileTable` fields. The module supplies the exact named lookup and
complete address-domain laws. Selecting each concrete provider and
certifying its full action remain separate work.

## 4. Tests

**Address identifier controls.**
`STFSpec/Conformance/Precompiles/AddressControls.lean` checks all 18 complete
20-byte values through the facade in EELS declaration order. The P-256
identifier has the final bytes `01 00`.

**PointEvaluation constant controls.**
`STFSpec/Conformance/Precompiles/PointEvaluationConstantsControls.lean` checks the
complete field count, scalar modulus and version byte through the facade. Two
private ordinary equalities check the aliases against their owners. Fresh EELS
observations at `59c1473d` in normal and optimized Python modes agree on all
three values. A private client serializes both natural constants as ordered
32-byte big-endian words and checks all 64 bytes. They match the returned words
of a direct pinned success case, with no Lean precompile action under test.

**PointEvaluation wire controls.**
Same-module guards in `STFSpec/Precompiles/PointEvaluationWire.lean` check every
byte of the five fields on the 192-byte sequence `0` through `191`. They also
check all 64 bytes of the actual private `successOutput` against the pinned
success output. The checks exercise the wire helpers on admitted input.

**PointEvaluation paid-route controls.**
Same-module guards exercise the selected-price worker with controlled pure
verifier results. They cover width rejection with zero gas, shortage before a
hash mismatch, a paid mismatch, verifier false and typed error, and success with
the exact callback arguments, six meter fields and 64 output bytes. The success
bytes use the literal wire check above. The tests use prices 50,000 and three.
The private configuration entry passes `cfg.costs.precompilePointEvaluation` to
this worker. An out-of-tree pinned comparison with a controlled verifier matches
all eight projected results in normal and optimized Python modes. The
repository does not commit it.

The direct P256VERIFY controls in `Conformance/Precompiles/P256VerifyControls.lean`
check the nominal halt, all six paid meter fields and every output
byte. They cover length 159, 160 and 161, valid and lifted key pairs,
scalar and point rejection, infinity, selected raw prices and the
unchanged query counter. The direct facade also reproduces 324 retained
pinned observations across the focused caller cases, Wycheproof vectors
and coordinate-alias pairs, including one out-of-gas halt.

**Standalone IDENTITY controls.**
`STFSpec/Conformance/Precompiles/IdentityControls.lean` checks the actual facade with
all six meter fields, complete output bytes and the nominal halt. Cases include empty
input, exact and insufficient budgets, both sides of word boundaries, and custom zero
and large tariffs. Two controls check that a supplied query counter stays unchanged
on payment and denial. The standalone differential comparison uses the pinned EELS
body in both Python modes and both interpreted and compiled Lean facades. The EEST
fixture areas below still govern guest replay.

**Standalone BN254 controls.**
`STFSpec/Conformance/Precompiles/Bn254G1Controls.lean` checks `altBn128Add` and
`altBn128Mul` through the facade. The checks cover all six success meter fields,
all 64 output bytes, short and excess inputs, both addition point failures,
out-of-range coordinates, off-curve points, infinity, a short scalar, the maximum
scalar and the selected gas prices. The separate pinned comparison covers 170
complete caller results in normal and optimized Python modes. The private
codec comparison includes eight raw records.

**Standalone BLS12-381 addition controls.**
`STFSpec/Conformance/Precompiles/BlsAddControls.lean` checks length before
payment, denied charges, canonical and off-curve rejection, infinity,
non-subgroup points, doubling, custom tariffs, complete output bytes and all
six success meter fields. The separate pinned archive comparison covers 188
reached addition leaves from eight golden block members. It checks all
16,512 successful output bytes, nominal halt tags and raw meter observations
at the payment boundary in both reference modes.

**Private BLS12-381 pairing wire controls.** The same-file guards
exercise empty and unaligned inputs, denied payment before point decoding,
and an invalid paid point. A supplied count fold checks visitation of one
and two pairs. Success checks both 32-byte Boolean words and all six meter
fields. An out-of-tree pinned comparison of 82 reached inputs matches 55
invalid results, one out-of-gas result and all meter fields of 26 paid
calls. The repository does not commit it. The concrete pairing operation is
a separate provider.

**Private BLS12-381 map staging controls.** `STFSpec/Precompiles/BlsAdd.lean`
checks wrong width with no funds, denial before canonical admission and
paid rejection at the field bound. G2 exercises both coefficient positions.
Exact, altered and zero tariffs check the paid meter. Marker callbacks use
unequal coordinates, nonunit scale and zero scale to check the complete
normalized bytes and all six success meter fields. These are wrapper controls,
not outputs of the actual maps or a fixture replay. The equations in §7
identify the exact configured price of each specialization.

**BN254 ECPAIRING wire and charge controls.**
Same-module guards check the configured-price formula at widths from zero through
385, shortage and paid width rejection, and the complete paid meter. They also
check both exact pair windows on two consecutive pairs and the 32-byte zero and
one words. An out-of-tree pinned comparison checks the same charge and width
stages, meters and bytes using the actual Amsterdam fields and a 7/11 tariff.
Same-module fold controls also check the two indexed pairs and the exact
visited prefix when the second pair fails G2 decoding. An out-of-tree pinned
ordered comparison covers the empty result, both Boolean words, each reached
decode and subgroup failure, and a later failure after a first non-one
contribution. The repository does not commit these comparisons.

**BN254 ECPAIRING G1 controls.**
Same-module guards check the generator and infinity triples and subgroup results,
a coordinate at the field modulus in either slot, and an off-curve canonical
pair of words. A bad second G1 field stops the ordered fold before the second
G2 reader. The G2 fold controls also exercise the concrete G1 reader and check.

**BN254 ECPAIRING G2 controls.**
Same-module guards check the exact zero and generator triples, the field
modulus in each of the four positions, and reached curve rejection for
canonical words. A pinned on-curve point passes the reader before the
separate subgroup stage (§2.3). The ordered fold uses the reader on two
packed pairs. It records the exact stop at a rejected second G2 field and at
a decoded second point that fails the G2 subgroup test.

**Standalone BLS12-381 G1 map controls.**
`STFSpec/Conformance/Precompiles/BlsAddControls.lean` checks both wrong
widths, payment priority over a noncanonical residue, the accepted upper
bound, the isogeny kernel, and zero and large configured tariffs. It compares
all 128 output bytes and all six success meter fields. An out-of-tree raw
comparison checks 14 cases in both pinned modes, including six successes
and 768 successful bytes. An out-of-tree authenticated archive comparison
checks 38 reached G1 calls, including 20 successes and 2,560 successful
bytes, through the standalone Lean facade. Nine successful wires encode
infinity, including eight cases from the named isogeny-kernel fixtures. The
repository does not commit these comparisons.

**Standalone BLS12-381 G2 map controls.**
`STFSpec/Conformance/Precompiles/BlsAddControls.lean` checks both wrong
widths, payment priority over component rejection, each coefficient bound,
complete normalized bytes for the zero pair and the two unequal unit
pairs, and a configured large tariff. It compares all six success meter
fields. An out-of-tree raw comparison checks 12 cases in both pinned modes,
including six successful results and 1,536 bytes. An out-of-tree
authenticated archive comparison checks 35 reached G2 calls, including 12
successes and all 3,072 successful bytes, through the standalone Lean
facade. The repository does not commit these comparisons.

**Standalone MSM controls (Q136).**
`STFSpec/Conformance/Precompiles/BlsMsmControls.lean` uses both standalone
signatures with an empty opposite array. Construction checks distinguish
a selected array with 127 entries and a zero divisor from runtime halts.
Examples at `k = 1, 128, 129` distinguish the reached slot from fallback.
They use arrays longer than 128, non-pinned positive divisors and legal
zero prices. The controls check length before payment, denial before
point decoding and unchanged optional query counters. For G1 they reject
an on-curve point outside the subgroup even with scalar zero, both alone
and in a larger input. A valid preceding pair does not hide that rejection.
For G2 they reject an on-curve point outside the subgroup at the exact
two-pair price.
Successful controls compare every byte and all six meter fields.
The ordinary equality in §7 covers the first invalid paid pair.

The pinned archive comparison covers 425 successful single-call MSM and
MUL fixtures over both curves, with every pair count from 1 through 149.
It checks the selected quote, all six paid meter fields and archived output
digests over 81,664 returned bytes. The eleven selected fixture rows also
match complete raw source bytes in both pinned Python modes. Sixteen fresh
raw source controls distinguish malformed length, denied payment and
paid subgroup failure, and compare complete bytes on success. These
comparisons exercise the standalone calls, not guest fixture replay.

- **EEST fixture areas** (`blockchain_tests`, from `STFSpec/informal/eest-fixture-index.txt`; the
  `blockchain_tests_engine` copies cover the same areas with their own guest records,
  GAPS-CROSSCUTTING X5):
  - `0x01`: `frontier/precompiles` (`ecrecover/*`), `ported_static/stPreCompiledContracts2`
    (`call[code]_ecrecover*`, `ecrecover_short_buff`);
  - `0x02`/`0x03`: `frontier/precompiles` (`ripemd/*`), `stPreCompiledContracts2`
    (`call[code]_sha256_*`, `call[code]_ripemd160_*`);
  - `0x04`: `frontier/identity_precompile`, `homestead/identity_precompile`;
  - `0x05`: `byzantium/eip198_modexp_precompile` (1 file), `osaka/eip7823_modexp_upper_bounds`
    (1), `osaka/eip7883_modexp_gas_increase` (12), `stPreCompiledContracts2` (`modexp_*`);
  - `0x06`–`0x08`: `byzantium/eip196_ec_add_mul` (6), `byzantium/eip197_ec_pairing` (11);
  - `0x09`: `istanbul/eip152_blake2` (5);
  - `0x0a`: `cancun/eip4844_blobs` (`point_evaluation_precompile/*`, `point_evaluation_precompile_gas/*`);
  - `0x0b`–`0x11`: `prague/eip2537_bls_12_381_precompiles` (52);
  - `0x100`: `osaka/eip7951_p256verify_precompiles` (12);
  - cross-cutting: `frontier/precompiles` (`precompiles`, `precompile_absence`,
    `precompile_as_coinbase`), `ported_static/stPreCompiledContracts` (`precomps_eip2929_cancun`,
    `sec80`), `byzantium/eip214_staticcall`, the call-family `ported_static` suites.
- **EELS unit tests:** none for precompiles at e1a316a0 (`tests/json_loader/` has only
  guest/state/codec tests) [V].
- **`core` `#guard` cases** (per precompile; a `#guard` evaluates only once every leaf it
  reaches is implemented, F16; the EEST source vectors are directly reusable:
  `tests/prague/eip2537_bls_12_381_precompiles/vectors/*.json`,
  `tests/cancun/eip4844_blobs/point_evaluation_vectors/go_kzg_4844_verify_kzg_proof.json`, and
  the Wycheproof data behind `eip7951`):
  - gas: every formula at its boundaries — `⌈n/32⌉` at `n = 0, 1, 32, 33`; MODEXP at `L = 32/33`,
    `el = 32/33`, `head = 0/1`, the 500 floor, lengths 1024/1025; MSM at `k = 1, 2, 128, 129`;
    ECPAIRING at `len = 191, 192, 193`;
  - padding: ECRECOVER/ECADD/ECMUL/MODEXP with short and over-long input;
  - edge: ECRECOVER `v = 27 + 2^8`, `r = n`, high `s`; MODEXP `bl = ml = 0`, `ml = 0 < bl`,
    `mod = 0`, `mod = 1`, `0^0`; BN254 `(0,0)` points, `P + (−P)`, scalar `2^256 − 1`; empty
    ECPAIRING; BLAKE2F `rounds = 0`, `f = 2`; POINT_EVALUATION wrong version byte, `z = r`;
    EIP-2537 infinity inputs, non-zero top padding bytes, `k = 1` MSM, all-infinity pairing;
    P256VERIFY length 159/161, `(0,0)` key, `qx = p`;
  - adversarial: on-curve but not-in-subgroup points for G1MSM/G2MSM/PAIRING/ECPAIRING G2 (must
    halt) and for G1ADD/G2ADD (must *succeed*: no subgroup check); `fail-*` EIP-2537 vectors.
- **Law tests:** the normal form of §2.1 checked on random inputs (outcome equals
  precheck-charge-compute); output-size laws of §7.
- **Differential checks (bug-finding, CONTRIBUTING §1):** each precompile against EELS itself
  (Python harness calling the functions with a stub `Evm`), and against evmone/revm precompile
  suites; disagreements are settled by fixtures or pinned EELS.

**Supplied ECRECOVER controls.**
`STFSpec/Conformance/Precompiles/EcrecoverControls.lean` checks the complete
query input, every output byte, all six meter fields and the nominal halt
through the facade. Cases cover denial, configured prices, full-word
parity admission, both scalar bounds, high s, two recovery failures,
right padding of a short input and an ignored nonempty suffix. The
effectful controls use a supplied digest with distinct bytes, and the
concrete Id control checks the resulting address under Keccak.

The focused differential exercises 60 direct pinned-source calls and
221 distinct input and meter pairs observed in the pinned EEST fixture
replay. It compares all returned meter fields, output bytes and complete
query arguments. The fixture replay is scoped to the reached standalone
entry and its nominal halt.

**Supplied SHA256 controls.** `STFSpec/Conformance/Precompiles/Sha256Controls.lean`
checks complete output bytes, all six meter fields and the nominal halt
through the public facade. It covers empty input, gas word boundaries at
31/32/33 and 64/65, SHA-256 padding boundaries at 55/56/63/64/65,
a leading-zero digest and zero, flat, per-word and larger-than-U256 tariffs.
Two guards check the absence of Keccak queries on payment and denial.

The original instrumented comparison matches 36 direct cases per
pinned Python mode. Each comparison uses the complete charged meter and
output bytes on success, or the OOG tag on denial. Native observation
records the actual charge call in all 36 cases and exactly one complete
input digest call after each of the 24 successful charges. The separate
orchestrator comparison exercises 14 cases per mode.

**Supplied RIPEMD160 controls.**
`STFSpec/Conformance/Precompiles/Ripemd160Controls.lean` compares the full
32 output bytes and all meter fields through the facade. Controls cover
empty, gas-word and compression-padding boundaries, a leading-zero digest,
and independent configured tariffs, including zero and above-U256 values.
The paid and denied query-counter controls retain the supplied counter.

The original instrumented comparison matches 36 direct pinned source cases under normal and
optimized Python with the working host provider. The linked observations
verify a charge in each case. Each of the 24 paid calls hashes the complete
input and pads the 20-byte digest to 32. Each denied call skips both operations.
The separate orchestrator comparison exercises 15 cases per mode.

**Supplied BLAKE2F controls.**
`STFSpec/Conformance/Precompiles/Blake2fControls.lean` covers the complete
64-byte outputs and the paid meter, wrong lengths, denial before flag
rejection, both valid flags, zero and ordinary rounds, and configurable zero
and above-U256 tariffs. The maximum UInt32 round count is parsed and rejected
by the charge or flag check. Four query-counter guards cover the four
branches through the facade.

The original instrumented comparison matches 23 direct source cases in normal and optimized Python.
The linked observations record no parsing on the four wrong lengths, one
parse and charge on each sized input, and eight compression calls, all after
payment and with their complete parsed words and counters. The separate
orchestrator comparison exercises 15 cases per mode.

**Supplied KZG controls.** The single canonical catalog
`STFSpec/Conformance/Precompiles/kzg-versioned-hash-cases.json` retains every byte of
917 preimplementation frozen inputs and mathematical outputs. The original source
records retain their `e1a316a0` provenance, raw and typed constructor results and
complete traces. Fresh normal and optimized runs at both `e1a316a0` and `59c1473d`
matched all 917 results. A separate campaign at both commits also matched the
nine supplementary raw inputs of lengths 55/56/63/64/65/119/120/127/128.
Each supplementary input produced a versioned hash and failed the separate
width-48 commitment constructor. The host expectations and EELS can share
OpenSSL through hashlib. Interpreted and compiled runs of
`scripts/KzgVersionedHashNativeTests.lean` each emit all 926 complete inputs and
results. The strict comparator checks framing, field types, record sets, IDs,
order, input bytes and all 32 output bytes against the catalog. It rejects
Booleans in integer fields. Optional paired-source mode binds the exact adopted
historical row hash and supplied sidecar bytes. The source gate authenticates
the runtime and environment separately. The adopted source observations and sidecar
are out of tree, so paired-source mode cannot be exercised from this repository; the
in-tree checks compare interpreted and compiled output with the catalog. Generated
guards supply 41 literal anchors, including searched zero-suffix cases; generator
freshness and the parser's actual CLI/library malformed-record tests run in normal and
optimized Python. The suite covers empty/non48/48 inputs, every input byte, order, SHA
block boundaries and leading/trailing suffix zeros. The all-input ordinary theorem
remains the primary specification.

**Supplied MODEXP pricing controls.** `ModexpPricingControls.lean`
checks the public facade at the 32/33 and 40/41 width boundaries, the
exponent width discontinuity, zero and nonzero heads, the floor at 500,
and wide Nat inputs. A private client uses the ordinary floor law on
arbitrary inputs. The guide records a thirty-case helper comparison. The
separate orchestrator replay covers 29 source cases per mode and three
mathematical cases. The thirty-case comparison agrees with both pinned
Python modes through interpreted and native Lean. Three further
comparisons use an independent integer model for inputs above the
U256 domain of the source helpers. The 1024/1025 cases exercise
unrestricted pricing helpers. Section 2.3 governs handler admission
before its quote.

**Supplied standalone MODEXP controls.** `ModexpControls.lean` checks the
exact first descriptor reason, denied payment, the 1024-byte limit, truncated
exponent heads and exact-width output at zero, one and a composite modulus.
The guards vary each of the five Q135 fields, check a width equal to
`shortWidthLimit`, and compare all six success meter fields and every output
byte. Changing an unrelated price leaves the complete result unchanged. A
counting oracle records no queries on descriptor rejection, denial or success.

Both pinned EELS modes agree on 23 direct cases and 46 fixture-bound raw calls
from the Amsterdam `vectors_from_eip.json` member. The Lean facade matches
their exact nominal failures or complete successful meters and outputs,
including all 8,235 fixture output bytes. The archive comparison uses the
wrapper's calldata, grant and post-state observations for success, returned
length, debit and output digest. It does not replay the guest or validate
table routing.

### Certified table assembly controls

The private controls in `STFSpec/Precompiles/Table.lean` select all 18
installed addresses with independently tagged test actions. Each check
compares the complete returned byte buffer, all six meter fields and the
ordered action trace. The address set lists exactly the chart, in order.
Lookups outside that chart return no action, including addresses with
larger high bytes and the same low byte as an installed key.

## 5. Interface

Public unless marked internal. Namespace `STFSpec.Precompiles`.

```lean
-- calling convention (GasMeter, ExceptionalHalt, bufferRead from EthVmCore)
-- Imported from EthVmCore; these are aliases, never new result/table declarations.
-- Everything below is generic in `{m} [Monad m] [KeccakQuery m]` (D5); only ECRECOVER queries.
abbrev Precompile (m : Type → Type) := PrecompileFn m

-- Intended normal form (§2.1); per-entry proofs and executable adapter equations remain open.
-- Fixing the meter before the monadic body is insufficient for generic erasure equality (Q83).
structure PrecompileSpec (m : Type → Type) where
  precheck : ByteArray → Option ExceptionalHalt        -- pre-charge failures
  gasCost  : ByteArray → Nat
  run      : ByteArray → m (Except ExceptionalHalt ByteArray)
def PrecompileSpec.toPrecompile : PrecompileSpec m → Precompile m

-- Supplied address identifiers listed in §3.
def ecrecoverAddress … p256verifyAddress : Address

-- Planned table interface.
def preCompiledContracts (cfg : VmConfig) : List (Address × Precompile m)
def lookup (cfg : VmConfig) : Address → Option (Precompile m)
def addresses : AddrSet                                  -- for pre-warming; equals the lookup domain
def table (cfg : VmConfig) : PrecompileTable m           -- closures capture costs; exact address set and meter law

-- Standalone entries supplied.
def identity {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def sha256 {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def ripemd160 {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def blake2f {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def ecrecover {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def p256verify {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def altBn128Add {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def altBn128Mul {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def bls12G1Add {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def bls12G2Add {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m

def modexp {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m

-- Supplied standalone MSM entries (Q136).
def bls12G1Msm {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG1KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) : PrecompileFn m
def bls12G2Msm {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig)
    (discountReady : 128 ≤ cfg.costs.blsG2KDiscount.size)
    (divisorReady : 0 < cfg.costs.blsMultiplier) : PrecompileFn m

-- Supplied standalone BLS12-381 map entries.
def bls12MapFpToG1 {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m
def bls12MapFp2ToG2 {m : Type → Type} [Monad m] [KeccakQuery m] (cfg : VmConfig) : PrecompileFn m

-- Remaining precompile entries.
def altBn128PairingCheck pointEvaluation bls12Pairing (cfg : VmConfig) : Precompile m
def ecrecoverSpec … p256verifySpec (cfg : VmConfig) : PrecompileSpec m   -- normal forms (public, for proofs)

-- Q83 preserves these Monad-only sketches; no constructor strengthening is selected.
-- SatisfiesM factors actions; actual toPrecompile equations/witness equality remain open.

namespace Modexp
def complexity (baseLength modulusLength : Nat) : Nat
def iterations (exponentLength exponentHead : Nat) : Nat
def gasCost (baseLength modulusLength exponentLength exponentHead : Nat) : Nat
theorem gasCost_ge_500 (baseLength modulusLength exponentLength exponentHead : Nat) :
    500 ≤ gasCost baseLength modulusLength exponentLength exponentHead
end Modexp

namespace AltBn128                                      -- EIP-196/197 codec
def bytesToG1 : ByteArray → Except ExceptionalHalt Bn254.G1Proj
def bytesToG2 : ByteArray → Except ExceptionalHalt Bn254.G2Proj
def g1ToBytes : Bn254.G1Proj → ByteArray                -- internal
end AltBn128

namespace Bls12                                         -- EIP-2537 codec (pricing tables are GasCosts fields, B8)
def g1PairLength g2PairLength : Nat
def bytesToFq : ByteArray → Except ExceptionalHalt Bls12381.Fq
def bytesToFq2 : ByteArray → Except ExceptionalHalt Bls12381.Fq2
def bytesToG1 (data : ByteArray) (subgroupCheck : Bool := false) : Except ExceptionalHalt Bls12381.G1Proj
def bytesToG2 (data : ByteArray) (subgroupCheck : Bool := false) : Except ExceptionalHalt Bls12381.G2Proj
def g1ToBytes : Bls12381.G1Proj → ByteArray
def fq2ToBytes : Bls12381.Fq2 → ByteArray
def g2ToBytes : Bls12381.G2Proj → ByteArray
def decodeG1ScalarPair : ByteArray → Except ExceptionalHalt (Bls12381.G1Proj × Nat)
def decodeG2ScalarPair : ByteArray → Except ExceptionalHalt (Bls12381.G2Proj × Nat)
end Bls12

namespace PointEvaluation
def fieldElementsPerBlob blsModulus : Nat
def versionedHashVersionKzg : UInt8   -- reuses or aliases Kzg.versionedHashVersionKzg (§2.4)
end PointEvaluation

namespace Kzg
def versionedHashVersionKzg : UInt8
def commitmentToVersionedHash (commitment : ByteArray) : Base.VersionedHash
end Kzg
```

`ExceptionalHalt` constructors used: `outOfGas`, `invalidParameter`, `kzgProofError` (owned by
`EthVmCore`). Gas constants (`PRECOMPILE_*`) are read from `EthVmCore`'s gas parameter record
(ARCHITECTURE §8). The EIP-2537 pairing literals (`bls12_381_pairing.py:46`), the MSM discount
tables, the maximum discounts and the multiplier are `GasCosts` fields too (DECISIONS B8, F9), with
their Amsterdam values in `EthFork`.

`splitInput` takes packed `Bytes` and a proof that its size is 192. It returns
five packed fields with erased width proofs, in the order and at the widths of
§2.3. `splitInput_toList` gives the complete byte list of every field on that
domain. `successOutput_eq` gives each byte of the two 32-byte big-endian
words using the existing constants, and `successOutput_size` gives size 64.
The helpers and their laws are private to `STFSpec/Precompiles/PointEvaluationWire.lean`.
The private `route` takes a pure verifier of four `ByteArray` inputs in
commitment, `z`, `y`, proof order, returning `Except ε Bool` for the supplied
error type `ε`. It retains the existing `VmConfig` and `PrecompileFn m`
carriers and establishes the length proof at the raw check (§2.3). Its worker
receives the configured price and constructs a result carrying `MeterOk`. The
route erases that proof through `map` in the supplied monad.

For Kzg these are the complete authored public declarations together with the §7
byte-result law. The helper is pure and does not use the precompile monad, configuration
or error vocabulary above.

The private BN254 ECPAIRING `prepare` takes `VmConfig`, packed input and the
entry meter. It returns `Except ExceptionalHalt` of the paid meter and the
original bytes carrying an erased divisibility proof. `pairFields` takes an
index below the floor pair count and returns packed 64-byte G1 and 128-byte G2
windows with erased width proofs. `pairingOutput` encodes a supplied `Bool`.
The private `route` takes the supplied point readers, subgroup predicates,
accumulator identity and multiplication, and the final identity predicate.
Each reader receives its packed field and width proof. Decoder errors and
subgroup rejection produce the nominal out-of-gas halt. The standalone
route still needs the pairing provider and table installation. The private
`bytesToG1` and `bytesToG2` take the corresponding packed field and return
a homogeneous point in the BN254 reference prime or quadratic field, or
an `ExceptionalHalt`. The selectors supply the width proofs. The private
`g1InSubgroup` and `g2InSubgroup` fit the separate subgroup fields.

The configured MSM quote is private. Q136 adds no pricing diagnostic to
`PrecompileResult`, no invariant to raw `VmConfig`, and no new table
contract. The table sketches above do not supply the proof inputs for
installing these closures.

## 6. Data structures

| Type | Representation | Model | Invariant | Persistence | Complexity |
|---|---|---|---|---|---|
| `preCompiledContracts` | constant `List (Address × Precompile)`; `lookup` by `match` on the address (18 cases) | finite map `Address ⇀ Precompile` | keys distinct; equals the EELS dict | immutable constant, shared | `lookup` O(1) with a `match` on the low bytes after an "upper 18 bytes zero" test [I] |
| discount tables | raw `GasCosts` arrays read from `cfg` | ordered Nat arrays | the selected MSM closure requires at least 128 entries (Q136) | immutable inputs | O(1) index |
| call data | `ByteArray` slice from the frame (read-only) | byte list | — | shared read-only; never updated | `extract` O(len) per field |
| output | fresh `ByteArray` | byte list | size laws (§7) | linear, handed to the runner | O(size) |
| points, scalars | `EthCurve`/`EthField` values | as there | on-curve after decoding | immutable | as there |

The raw KZG helper hashes once, then packs exactly 32 bytes through the public checked
Hash32.ofBytes? constructor with a proof that failure is impossible. Packing is constant
width; SHA cost and its total-length domain remain owned by EthHash. No performance
exception or host allocation bound is claimed.

No precompile keeps state across calls. The EELS `lru_cache` (maxsize 128) is omitted; if a
cache is ever added it must satisfy the memoisation-consistency invariant (ARCHITECTURE §7).

**Cost envelope** [I: analytical, unmeasured]. Payment precedes heavy work,
but a raw schedule can quote zero. The following estimates describe the work,
not a bound from forwarded gas on every raw configuration. MODEXP uses up to
three 8192-bit operands; BLS12-381 MSM of `k` pairs, about `O(k·256/c + 2^c·256/c)` G1/G2 operations with Pippenger (`EthCurve` §6; naive would be `O(k·256)`) plus `k`
subgroup checks; pairings. These dominate guest runtime on precompile-heavy fixtures.

**Measured standalone MSM cost (Q136).** In four alternating native
samples on one host, the dense 128-pair G1 median fell from 1,030 ms to
540 ms and G2 from 5,167 ms to 2,674 ms. A varied eight-pair G1 fixture
improved from 50.6 ms to 37.3 ms. The 149-pair zero fixtures were
effectively flat. Some small sparse cases were slower. These timings do
not change the pinned tariff or establish a universal cutoff.

On the 220-row paid G1 workload, the projective subgroup comparison
reduced the median summed native time from 8.54 s to 4.05 s. The median
paired speedup was 2.11×, with both public handlers checked against the
same complete results. Six process pairs alternated order on one pinned
x86-64 host core. The sample includes zero-scalar inputs and larger finite
inputs. This measures standalone calls and does not establish a dispatcher,
whole-guest or resource bound.

## 7. Contract and laws

**Supplied standalone ECRECOVER laws.** Private equations state the three
actions for every supplied Monad and `KeccakQuery`. Execution shortage
returns `pure (.halt .outOfGas)` before parsing. A paid rejection
returns `pure` of the complete paid meter and empty bytes. A paid
recovery issues one query on the complete 64-byte key and returns the
same paid meter with twelve zero bytes followed by the last twenty
digest bytes. The parsing proof fixes the four padded 32-byte windows.
For a fixed meter and query interface, the complete action depends on the
padded 128-byte input prefix and the selected execution price. At Id, the
successful outputs have
size zero or 32. The private Q83 factorization under `LawfulMonad`
retains the query and carries the complete `MeterOk` certificate.

**Supplied standalone IDENTITY laws** (private ordinary Lean theorems).
For every input, `ceil32 data.size / 32 = (data.size + 31) / 32`, so the
configured base and per-word price determine the exact Nat tariff. When the meter
covers it, the action is `pure` of the original bytes and the meter with exactly
that amount subtracted from `gasLeft`. When execution gas is short, the action is
`pure (.halt .outOfGas)`. At `Id`, a successful result returns exactly the meter
from the Core charge and the unchanged input bytes, so every other meter field
and the output length are preserved.

The private `identity_satisfies_meter` theorem proves the Q83 factorization
under `LawfulMonad`. The paid witness carries the returned meter and original
bytes. The denial witness carries the nominal out-of-gas halt. `map_pure` erases
each witness to the existing action.

**Supplied SHA256 laws.** The private tariff equation uses
`cfg.costs.precompileSha256Base + cfg.costs.precompileSha256PerWord * ((data.size + 31) / 32)`
on all input sizes. The paid action returns `pure` of the whole Core paid
meter and the full `STFSpec.Hash.sha256 data.toByteArray` digest as `Bytes`.
Shortage returns `pure (.halt .outOfGas)`. At `Id` the successful result
identifies the complete charge and digest exactly and the output size is 32.
The input conversion retains the original size, so under Q46's
`8 * data.size < 2^64` premise the successful output satisfies the provider's
FIPS digest model. Every input uses the provider's total extension, including
sizes outside that proof domain.

The private `sha256_satisfies_meter` theorem proves the Q83 factorization
under `LawfulMonad` for every input. The paid witness carries the complete
digest and paid meter. The denial witness carries the nominal out-of-gas
halt. `map_pure` erases each witness to the existing action.

Table and normal-form proofs remain open.

**Supplied RIPEMD160 laws.** The private tariff equation uses
`cfg.costs.precompileRipemd160Base + cfg.costs.precompileRipemd160PerWord * ((data.size + 31) / 32)`.
Denial gives `pure (.halt .outOfGas)`. Payment gives `pure` of the complete
charged meter and all bytes of the padded digest. At `Id` success identifies
the complete returned meter and output. The Base padding model and EthHash
digest law give the exact 12 zero bytes followed by all 20 digest bytes,
including original leading zeros. The result has size 32 on every input.
The pure provider accepts every finite input. A comparison with EELS
assumes a working host RIPEMD160 provider as in Q19 and DISC-005.

**Supplied BLAKE2F laws.** A wrong input length gives
`pure (.halt .invalidParameter)`. At length 213, the EthHash parser receives
the exact input and its size proof. Charge
`cfg.costs.precompileBlake2FPerRound * rounds.toNat` using the parsed UInt32
count. Shortage gives `pure (.halt .outOfGas)` for every flag. With sufficient
gas, a flag outside 0 and 1 gives `pure (.halt .invalidParameter)`. With
sufficient gas and either valid flag, the action returns `pure` of the
complete meter with only `gasLeft` debited and the full compression result as
`Bytes`. The private output law gives size 64 and equality to the EthHash
compression model on the parsed words and counters, with the final flag
equal to the test `f == 1`. The provider accepts every UInt32 round count.
The raw action uses Core's nominal halt. Runner settlement and practical
resource bounds for paid inputs are separate obligations.

**Supplied standalone BN254 laws.** Each entry calls Core’s execution charge
with its selected price before decoding. Denial gives `pure (.halt .outOfGas)`.
After payment, an invalid G1 input gives the same halt. A successful decode
passes the raw on-curve predicate. ECADD decodes both padded points in order.
ECMUL decodes its point before reading the complete padded natural scalar.
On success, the action returns `pure` of the meter with precisely the selected
price debited from `gasLeft` and the normalized operation result. The private
byte law supplies 32 left-padded big-endian bytes of X followed by 32 of Y,
using Q89 and `Proj.toXY`. Infinity therefore encodes to 64 zero bytes. The
concrete field interpretation in the affine group remains open.

**Supplied standalone BLS12-381 addition laws.** The private case equations
cover wrong length, denied payment, rejection in either operand and success.
A wrong length gives `pure (.halt .invalidParameter)` before payment. For an
admitted length, denial gives `pure (.halt .outOfGas)` before decoding.
After payment, the left and right canonical decoders run in order. Either
point rejection gives `pure (.halt .invalidParameter)`. Success returns the
complete meter with only `gasLeft` debited and the normalized sum. Q89 supplies
the 64-byte big-endian field encoding. G1 concatenates X and Y. G2 concatenates
X and Y with each coordinate's real coefficient first. Infinity encodes to
all zeros. The private quadratic arithmetic uses the nonresidue −1.
Transport of the concrete arithmetic to the Mathlib group model remains open.

**Supplied BLS12-381 pairing wire stage.** The private prepare worker
checks the nonempty 384-byte alignment before charging the selected price.
The slice law proves the operand widths of 128 and 256 bytes at every
selected position. The loop visits chunks in wire order without allocating
a list of indices. Each chunk passes the G1 decoder and subgroup test
before reaching G2, then supplies both points to the caller's fold. The
output law fixes the 32-byte width for either Boolean. The complete
`MeterOk` law limits successful payment to the execution balance, and the
configured price law depends only on the two BLS pairing tariffs.
`certifiedBlsPairingSatisfies` factors the supplied fold's configured action
through `MeterOk` in any monad. In a lawful monad,
`certifiedBlsPairingAction_eq_pure` gives the complete configured wire result.
The concrete pairing predicate and configured table entry remain open.

**Supplied private BLS12-381 map stages.** The private specializations use
the 64-byte width and `cfg.costs.precompileBlsG1Map` for G1 and the 128-byte
width and `cfg.costs.precompileBlsG2Map` for G2. Neither needs a pricing
premise. Wrong width returns `.invalidParameter` before payment. For an
admitted width, denied payment returns `.outOfGas` before decoding. Paid
inputs use the same canonical field codecs as addition. G2 checks c0
before c1. A paid decoder rejection returns a nominal halt, with no
partial meter or output. On success the stage returns all normalized
bytes of the supplied cleared point and the entry meter with precisely
the selected price debited from `gasLeft`. The `MeterOk` proof covers all
branches. A pure lift of this result has the private Q83 witness under
`LawfulMonad`. This stages the boundaries in `bls12_381/bls12_381_g1.py:136–149`
and `bls12_381/bls12_381_g2.py:137–151` at `59c1473d`.

**BN254 ECPAIRING wire and charge laws.** The private worker takes the
selected base and per-point fields. The denial equation applies at any width.
The paid width equation halts with `.outOfGas`, and the admitted equation
returns the complete meter with only the quoted execution debit and the
original bytes. `pairFields_toList` gives the complete windows for each admitted
index. `pairingOutput_toList` gives 31 leading zero bytes and the Boolean byte,
and `pairingOutput_size` gives size 32. The ordered observation records both
decodes, both subgroup tests and the pair multiplication in that order.
`routeRefinesOrdered` projects its complete result to the executable finite
fold. `firstPairFailure` gives the exact reached prefix and stops at the
failed stage. `routeEmpty` gives the paid one word without consulting the
supplied final predicate. `routeMeterOk` proves that every successful route
result preserves all meter fields except execution gas, which can only
decrease. `certifiedPairingSatisfies` factors the private action through this
result in any monad. `certifiedPairingAction_eq_pure` gives the complete raw
result in a lawful monad. Concrete pairing and installed-entry laws remain
open.

**BN254 ECPAIRING G1 laws.** The two words use the same packed coordinate
reader as G2. On success `bytesToG1_eq_ok_iff` gives the decoded triple and
the reached curve test. The third coordinate is zero for two zero words
and one otherwise. `g1InSubgroup_eq` tests infinity after multiplication
by the pinned group order, at the separate stage after both readers.

**BN254 ECPAIRING G2 laws.** Each selected word has the exact packed
32-byte window and decodes only below `Bn254.q`, retaining the original
big-endian value. The success law fixes all four real and imaginary
coefficients, the zero or one third coordinate, and the reached twist
test. The failure law returns `.invalidParameter` for an out-of-range word
or a rejected twist test. The separate `g2InSubgroup_eq` law tests infinity
after multiplication on the same twist by the pinned group order. The fold
runs it after both readers and the G1 subgroup check (§2.3).

**Supplied standalone G1 map laws.** `bls12MapFpToG1` specializes the
private stage to the named EthCurve canonical G1 bridge. Its private
action only uses the monad and makes no Keccak query. The full equation
fixes the exact width, configured price, canonical decoder and complete
encoder. Separate laws cover wrong width, denied payment, paid decoder
rejection, success and its 128-byte output. Successful execution debits
only `gasLeft`. The lawful-monad meter proof covers every branch. The
all-input semantic correspondence and installed table remain open.

**Supplied standalone G2 map laws.** `bls12MapFp2ToG2` specializes the
private stage to the named EthCurve canonical G2 bridge. Its private
action only uses the monad and makes no Keccak query. The full equation
fixes the exact width, configured price, ordered decoder and complete
encoder. Separate laws cover wrong width, denied payment, paid decoder
rejection, success and its 256-byte output. Successful execution debits
only `gasLeft`. The lawful-monad meter proof covers every branch. The
all-input semantic correspondence and installed table remain open.

**Supplied standalone MSM laws (Q136).** Valid length gives a positive
pair count. At `k ≤ 128` the selected proof gives the slot `k - 1`. Above
128, the private quote uses the selected fallback. The exact length,
price and paid-decode equations follow the order in §2.3. The other
curve's schedule and unrelated fields do not affect the action. The
standalone bodies lift their pure results without a Keccak query.

`STFSpecMathlib/STFSpecMathlib/Precompiles/BlsMsm.lean` proves
`bls12G1Msm_eq_reference` and `bls12G2Msm_eq_reference` under the
constructor's existing proofs and class arguments. The ordinary
equations identify the complete `PrecompileFn m` with its reference.
For G1, successful point decoding supplies curve validity before the
subgroup comparison. The executable compares the beta image with the
negative multiple by the square of the BLS parameter. It compares
projective cross products without normalizing either point. The core
premise `Msm.Internal.G1SubgroupAgreement` states that this Boolean equals
the reference order multiplication on every on-curve point.
`STFSpecMathlib/STFSpecMathlib/Precompiles/BlsMsm/Internal/G1Subgroup.lean`
proves it as `STFSpecMathlib.Internal.BlsG1Subgroup.agrees`. With this
premise, both paid paths use a pair decoder equal to the reference
decoder, and the raw `Proj.inSubgroup` contract does not change.

The Array kernel and the readable first-product fold agree after
affine normalization, retaining the infinity tag and both coordinates.
The shared encoder then preserves every byte. The result equality also
retains the complete paid meter and the nominal halt on the first invalid
pair. No equality of raw projective representatives is needed. The
executable has no Mathlib import. The Q83 certification and installed
table remain separate.

**Supplied raw KZG law** (ordinary Lean theorem; discharged):
`Kzg.commitmentToVersionedHash_toBytes (commitment : ByteArray)` states
`(commitmentToVersionedHash commitment).toBytes.toList =
versionedHashVersionKzg :: (STFSpec.Hash.sha256 commitment).toBytes.toList.drop 1`,
with both helper and constant in namespace Kzg. Private packing proofs establish exact
width and checked-constructor success using public Base laws. The equation determines
every result byte, including all 31 ordered suffix bytes and zeros, with no input-width
premise or failure/effect channel. Private consumer clients derive size 32, first byte
0x01, every suffix position and extensional result determination. SHA byte zero is
deliberately discarded; no injectivity, full-SHA binding, collision-resistance or
KZG-security result follows.

**Supplied MODEXP pricing laws.** `ModexpPricing.lean` provides the
three fixed-source Nat formulas in §2.3 and the ordinary `Modexp.gasCost_ge_500`
law. The iteration formula uses saturating subtraction for the
width beyond 32. The private equality identifies `Nat.log2 head`
with the predecessor of the exact bit length, including zero.
Pinned source-helper comparisons concern arguments that fit U256. The
ordinary 500 floor law concerns only the fixed helper.

**Supplied standalone MODEXP entry.** `Modexp.lean` privately proves
`configuredGasCost_eq_pinned` for every Nat width and exponent head at
EthFork's Amsterdam tuple. For an arbitrary raw group,
`configuredGasCost_minimum` proves that its own `minimum` bounds the quote
from below. `modexp_tariff_congr` gives equality of the whole action when
the tariff groups agree. The entry makes no query.

The private descriptor law gives the three width bounds on admission. The
admitted window bound and padded-read equation keep the reached byte windows
within Core's fixed-width read domain. Private rejection, denial and payment
equations retain the exact raw halt or the complete paid meter. The
positive-modulus model gives the left-padded bytes of the mathematical
residue. It uses zero residue at modulus one and `PrimeFieldRef.pow` above
one, including even composite moduli. The zero-modulus route does not use
power. The paid output has exactly the declared modulus width, including
the empty shortcut at width zero.

The private Q83 certificate factors the `pure` action for `MeterOk` with
`LawfulMonad`. This premise is not on `modexp`. The normal-form adapter,
generic table construction, installation and Runner settlement remain open.

**Supplied P256VERIFY entry.** `P256Verify.lean` uses only
`cfg.costs.precompileP256Verify` for the gas charge. A private action
equation gives the complete denial and paid results without a
`LawfulMonad` premise. The body issues no query. Private proofs give the
exact five decodes on every 160-byte input, all six checks for reaching
Q128, the two complete output forms and empty output for paid wrong
length. The private Q83 meter certificate uses `LawfulMonad`. Public
normal form, installation and caller settlement remain separate.

Per precompile operation (the raw helper is separate):
- [C] **Frame law.** At `m := Id`: `p data g = .ok g' out → chargeGas g c = .ok g'` for the
  precompile's `c`. For general `m`, state the stronger charge relation through Core's
  action-factorization predicate `SatisfiesM` (Q83). ECRECOVER supplies
  its private witness and erasure equality for lawful monads. Only `gas_left` changes
  (no state gas, refund or other field) [V: all files call only `charge_gas`]. At Id
  this implies `EthVmCore`'s `meter_law`; a generic factorization for each relation
  still needs its own witness/erasure proof. Supports the runner's potential Φ
  (ARCHITECTURE §5.5): a precompile frame never
  increases Φ at Id; a generic observed-result consequence additionally needs an
  actual bridge for the action/effects used by the consumer. The checked runner
  must use the local Q138 precompile adapter, whose erasure law consumes
  `meter_law` (EthVmRunner R-LOOP-3 and §7). Its composition into the checked
  caller remains open.
- [C] **Normal form.** `p = (pSpec).toPrecompile` up to the halt constructor, for every `p`.
  Proved per precompile against an EELS-shaped definition (check order as in EELS).
- [C] **Gas laws.** Closed forms of §2.2/§2.3, e.g. `sha256Gas n = 60 + 12 * ((n + 31) / 32)`;
  MODEXP's fixed-source and configured minimum laws are supplied above. The configured MSM gas law is the ordered quote of §2.3 under Q136. Do not claim MODEXP monotonicity in each length independently: changing `baseLength` moves the exponent-head window. Any monotonicity theorem must hold that head fixed and check the formula's boundary cases.
- [C] **Padding laws.** For ECRECOVER, ECADD, ECMUL, MODEXP: the result depends only on
  `data ++ zeros` (any number of zeros) truncated to the bytes read.
- [C] **Output-size laws** (for consumers such as evm-asm): ECRECOVER `∈ {0, 32}`; SHA256,
  RIPEMD160, ECPAIRING, BLS12_PAIRING `= 32`; IDENTITY `= len`; MODEXP `= ml`; ECADD, ECMUL,
  BLAKE2F, POINT_EVALUATION `= 64`; G1ADD, G1MSM, MAP_FP_TO_G1 `= 128`; G2ADD, G2MSM,
  MAP_FP2_TO_G2 `= 256`; P256VERIFY `∈ {0, 32}`.
- [C] **Codec laws.** `bytesToG1 (g1ToBytes P) = .ok P'` with `toAffine P' = toAffine P` for
  on-curve `P` (BN254 and EIP-2537); decoding rejects every `x ≥ q`; the all-zero encoding is the
  only encoding of infinity.
- [C] **Mathematical correctness (D12 (ii)),** stated on the Mathlib models: ECADD/G1ADD/G2ADD
  return the encoded group sum; ECMUL and MSMs return `Σ mᵢ • Pᵢ`; ECPAIRING/BLS12_PAIRING return 1
  iff `∏ e(Pᵢ, Qᵢ) = 1`; MAP_* return `h_eff • iso(sswu(u))`. The MODEXP residue law
  above concerns positive modulus. The zero-modulus branch returns `ml` zero bytes. On successful recovery at `m := Id`, ECRECOVER returns all 32 bytes
  `0¹² ‖ keccak(X‖Y)[12:32]`, where `X‖Y` encodes the recovered key `Q`.
  EthCurve R10 selects `R.x = r` and `R.y` parity `v − 27` to determine `Q`.
  P256VERIFY returns 1 iff FIPS 186-5 verification holds on an admitted input;
  POINT_EVALUATION succeeds iff the versioned hash matches and the KZG check holds.
- [T] every precompile is total; loops are bounded by the input length or by `rounds`
  (structural), independent of gas.
- [R] ZisK/evm-asm bridge: evm-asm's software RIPEMD-160, SHA-256 wrapper and P-256 over
  `Arith256Mod` (per `ZiskAccel.lean:14–17`) must refine these functions.
- [S] (statements only, D12 (iii)): KZG binding (`EthPairing`), ECDSA unforgeability
  (`EthCurve`), SHA-256/RIPEMD-160 collision resistance where a consumer relies on it. None is
  needed for the guest's witness-soundness theorem.

**Derived laws** callers use: "a failing precompile call is an exceptional halt with empty
output and zero returned gas" (via the runner's halt law), and "a successful call returns
`gas − cost(data)`".

**Supplied private PointEvaluation route.**
`certifiedRoute` constructs a proof on each return. On success, the Core charge
law fixes the debit and every other meter field. `routeProjection` equates its
complete erased result with `rawRoute` for every selected price and callback.
`routeSatisfies` gives the Q83 witness with `Monad` alone. In a lawful monad,
`routeToPure` identifies the entry with the pure raw action using the configured
price. The wrong-width, shortage, paid hash mismatch and paid verifier equations
preserve the ordered branches. The final equation returns all success bytes on
true and projects false and each typed error to `.kzgProofError`. The caller still
supplies the verifier and the evidence relating its result to the source verifier.

### Informal correctness argument

**Claim.** Every installed precompile has the same input acceptance, output bytes, gas charge and exceptional-halt behaviour as the pinned reference, and satisfies the shared meter contract.

**Premises.** Concrete hash/field/curve/pairing correspondence, exact gas constants and length rules, and a host-capability assumption for reference RIPEMD execution.

**Argument.** Split execution at each ordered input/length/field/subgroup check. For accepted inputs, adapter inverses transfer bytes to the mathematical inputs; the lower component's correctness gives the output, and the encoding law returns the same bytes. Mirror the reference's placement of gas charging relative to validation, since swapping them changes which exception wins. On success chargeGas changes only execution gas, hence the returned meter satisfies meter_law; on halt the runner performs ordinary halt settlement. ECRecover's accepted invalid signatures may return empty output rather than halt, and KZG/pairing require their distinct infinity/subgroup rules. Mapping precompiles apply clearCofactor exactly once to mapToCurve. MODEXP complexity/gas uses the reference exponent head at the offset determined by baseLength; varying that offset invalidates an unconditional monotonicity claim.

**Open obligations.** The raw KZG byte equation is discharged; its SHA premises are
owned by EthHash. Concrete PointEvaluation verifier selection and integration
remain open, alongside the remaining precompile adapter, error and pricing
proofs. Pairings' algebraic proofs remain conditional. Tests of valid outputs do
not establish rejection order or justify replacing a cryptographic algorithm by
any function satisfying a weaker abstract property.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

### Certified table assembly

**Claim.** With one supplied certified action per named precompile,
`assembleTable` installs exactly the pinned address chart and returns the
original selected action. Its Core meter-law field forwards that action's
certificate.

**Premises.** Each entry carries a `SatisfiesM` witness for each input and
entry meter. The table assembly uses only the existing `Monad` premise.

**Argument.** The full unsigned address selects the chart slot. The named
lookup equations give every reached action. The same slots describe the
ordered address facts used to build the pre-warming set. On each successful
lookup, the certificate comes from that exact supplied entry.

**Open obligations.** Produce certificates over each full concrete
precompile action and install them under the selected fork schedule.
The supplied-entry proof covers neither the standalone providers'
semantics nor the configured guest.

## 8. Composition

- **Depends on:** `EthVmCore`, `EthPairing`, `EthHash`
- **Used by:** `EthFork` (installs `preCompiledContracts` into the runner's table and exports
  the warm-address set). The runner (`EthVmRunner`) and instructions never import it (D17).
  `EthPrecompilesMathlib` proves the standalone BLS MSM equalities
  (EthPrecompilesMathlib §7).
- **Seams consumed:** from `EthVmCore`: `GasMeter` with `chargeGas` and its law,
  `ExceptionalHalt` constructors (`vm/exceptions.py`), `bufferRead` and its padding law, the gas
  parameter record (`vm/gas.py:103–128`, plus the B8 pricing fields). From `EthHash`: `sha256`, `ripemd160`, the `KeccakQuery` class (ECRECOVER),
  and the BLAKE2 F compression with parameter extraction (`crypto/blake2.py`, including
  `Blake2b`'s `get_blake2_parameters` and `compress`). From `EthPairing`/`EthCurve`/`EthField`:
  everything mathematical, with their subgroup and predicate preconditions discharged here.
- **Raw KZG seam:** the existing Base VersionedHash domain, fixed global tag, pure helper
  and complete byte-result law are supplied. The private PointEvaluation route
  uses those operations and supplies a meter certificate. It takes the verifier
  as an argument. Table and frame integration remain open.
- **Seams provided:** the `Precompile` calling convention and the frame, normal-form and size
  laws. **Cross-module invariants:** the runner must treat `.halt` exactly like an opcode
  exceptional halt (O8), and must not call a precompile when precompiles are disabled for the
  frame (EIP-7702 delegation). The `EthVmCore` gas record must contain the `PRECOMPILE_*`
  constants and every other pricing dependency (B8); this library must not duplicate them.

## 9. Open decisions

- **D12** (accepted): all three deliverables; this file is (i), with (ii)/(iii) statements in §7.
- **D14** (accepted): precompile failures map to O8/O9 only. The frame-exit consumer set is
  fully witnessed on the fixture corpus (by running the pinned EELS over it); the unresolved static sites, and the host-level escapes of §10 (O12, DISC-001), remain.
- **D17**: precompiles reachable only through the table; `EthFork` owns installation.
- **D3**: Amsterdam only; the table is not fork-parameterised.
- **D4**: SHA-256/RIPEMD-160/BLAKE2 are `EthHash` references; their fast paths are D4's.
- **D5** (broad scope, monad-parametric): ECRECOVER's keccak of the public key goes through
  `KeccakQuery`, so every precompile is a `PrecompileFn m`. Q83 defines the generic
  meter predicate; it does not construct the table for every Monad
  (F3's pure form is not adopted). The concrete reference uses `m := Id`. The concrete
  witness runtime uses the internal F6 carrier with the same Keccak interpretation
  (EthStateless R5).
- **D18** (accepted): MSM and pairings must use performance-appropriate executables (Pippenger-class MSM; Montgomery fields; easy/hard-part final exponentiation), with the naive or plain forms kept as legible references. Any exception is recorded in `STFSpec/informal/DEBT.md` with its justification.
- **D6**, **D7**, **D15**: via the crypto libraries.
- **D21** (accepted, 2026-09-28): no `@[csimp]` and no axiom-adding tactics (`native_decide`, `bv_decide`). A fast path is either a representation replacement proved against this module's contract (D25), or an executable definition with a legible reference beside it and an ordinary equality proof (`CONTRIBUTING.md` §4).
- Host-dependent RIPEMD-160: tracked as DISC-005 (DECISIONS Q19).
- NEW-CRYPTO-6 (precompile gas constants): resolved by DECISIONS B8 (Q43) and F9.
  Q135 owns the MODEXP tariff disposition. §§2.3 and 7 describe its supplied consumer.
  Q136 owns the standalone MSM boundary in §5.
- **B13:** consume the pairing checks and KZG result in EthPairing §5 (DECISIONS Q40).
  Q41 covers recovery and verification. Q42 covers setup representation. The cofactor working
  position is uncleared `mapToCurve*` and one clearing in `mapFp*` (EthCurve R8).

## 10. Gaps

- **Certified table assembly:** The private assembler and its exact domain,
  lookup and meter-witness forwarding are supplied (§§3, 4 and 7). The
  configured table still needs the concrete provider installations and their
  proofs.

- **Supplied slices:** §§3–5 and §7 describe the two Kzg operations and their
  complete byte-result law, and the standalone SHA256, RIPEMD160, IDENTITY, BLAKE2F, ECRECOVER, P256VERIFY,
  BN254 ECADD, BN254 ECMUL, BLS12-381 G1ADD and BLS12-381 G2ADD entries and
  their local laws. The public point adapters, concrete field interpretation,
  pairing entries and production cost measurements remain open. The standalone MODEXP
  action, private configured quote and local laws are supplied (§§2.3 and 7),
  alongside the three fixed pricing helpers and their minimum law. The separate
  public `powMod` of EthField R7 remains open. The 18 address
  identifiers, three PointEvaluation constants and the admitted-input and
  success-output wire helpers are supplied (§§3–5). The private PointEvaluation
  route supplies the checked width, payment, versioned-hash comparison, typed
  result projection and meter certificate (§§3–5 and 7). The concrete verifier,
  remaining normal forms, active-set selection, table installation, runner
  settlement and guest integration remain open. The 917-source and 926
  interpreted/native Kzg comparisons and the standalone controls leave the host,
  security and resource gates open.

- **BN254 ECPAIRING:** The private charge before width, packed pair windows,
  ordered fold, both concrete point readers and subgroup tests, and Boolean
  word encoding are supplied (§§3–5 and 7). The complete standalone action
  still needs a concrete pairing accumulator, its laws and table installation.
  The private `bytesToG1` decoder with its field, curve and candidate helpers
  duplicates the one in `STFSpec/Precompiles/Bn254G1.lean`, and the private
  `WireField` duplicates the one in
  `STFSpec/Precompiles/PointEvaluationWire.lean`. A shared owner for each
  remains open.

- **Standalone BLS12-381 pairing:** The paid wire, exact slice and meter
  stage is supplied with a caller-provided fold. The actual predicate,
  unconditional admitted-domain correspondence and installed table
  entry remain open.

- **Standalone BLS12-381 MSM composition (Q136):** The standalone
  entries and complete source-fold equations are supplied (§§3–7).
  Q83 certification, table installation, full runner/guest composition
  and production-client and resource cost gates remain open.

- **BLS12-381 map entries:** The standalone G1 and G2 entries compose the
  private width, payment, canonical decoding and normalized output stages
  with the respective once-cleared reference. Their local meter laws and
  focused controls are supplied (§§3–4 and 7). The installed table, all-input
  map correspondence, Q83 normal forms and whole-precompile gates remain open.

- **KZG tag owner:** The PointEvaluation tag aliases `Kzg.versionedHashVersionKzg`.
  Pinned EELS also defines the tag in `forks/amsterdam/transactions.py:64`.
  EthBlock §3 plans its own name without an EthPrecompiles dependency. A shared
  lower owner for the tag is not yet chosen.

- **Generic construction (Q83):** Core supplies only the raw result/function/MeterOk/
  certified-table carriers (Core §3/§5) and the Q83 predicate and Id law (EthVmCore §7).
  The private lawful IDENTITY and SHA256 certificates are supplied in §7.
  `toPrecompile` equations, further per-entry source/normal-form proofs and the meaning of
  equality up to the halt constructor remain open. A map-shaped adapter needs actual
  local map-pure/composition laws (`LawfulApplicative` suffices, Monad alone does not);
  bind-pure/map agreement needs its own law. Public constructor assumptions,
  erasure-first computation, observers and transformer bridges remain unselected. The
  supplied four-field Monad-only table carrier does not construct this installed table.

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Host-level escapes (O12).** A Python exception that is not an `ExceptionalHalt` inside a
  precompile — `RecursionError` from `py_ecc`'s recursive `multiply` at depth, `MemoryError`,
  or a missing RIPEMD-160 provider — escapes the frame and makes the block fail at the inner
  handler. None is shown reachable; none is excluded by proof. The guest-process recursion limit
  is 100,000 (py_ecc raises it; 12,288 applies only after `import ethereum` alone). See DISC-001
  and DISC-005.
- **Error-class observability** (§2.1) is inferred: that the exceptional-halt *class* never
  reaches the guest output needs confirmation from `EthVmRunner`/`EthBlock` (receipt status,
  `incorporate_child`, tracing only).
- **Thin or missing EEST coverage:** MODEXP has one `eip198` file and one `eip7823` file; no
  EIP-2565 area is present (its formula is superseded by EIP-7883, but boundary cases between the
  two are only in `eip7883`); the `ported_static/stZeroKnowledge` BN254
  suite exists in EEST sources but not in the zkevm corpus; `test_bls12_precompiles_before_fork`
  and `test_eip_mainnet` fixtures are absent; there is no ECRECOVER area beyond `frontier` and
  `stPreCompiledContracts2` [V: fixture index and file list].
- **Performance scope.** Pure-Lean MODEXP at 8192 bits and pairing costs
  remain unmeasured. The standalone MSM measurements in §6 are bounded
  host observations, not a production-client or resource comparison.
- **Mathematical-correctness proofs (ii)** inherit every gap of `EthCurveMathlib` and
  `EthPairingMathlib` (group orders, pairing bilinearity).
- **Discount-table monotonicity** and exact agreement with EIP-2537's published table are not
  checked (only lengths and endpoints were evaluated).
- **`disable_precompiles` semantics** (EIP-7702 delegation to a precompile address) belong to
  `EthVmRunner`; this spec assumes they are specified there.
- **Tracing** (`evm_trace(PrecompileStart…)`, `vm/interpreter.py:434–436`) is not semantic and
  is left to the diagnostic event interface (ARCHITECTURE §7).
