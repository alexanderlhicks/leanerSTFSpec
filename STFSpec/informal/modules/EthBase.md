# `EthBase`: primitive words, integers, bytes and the envelope

*Status: informal specification, draft; §3 lists the supplied declarations and §10 the remaining work. Date: 2026-11-05. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: interface findings F2, F19, F20 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: D1, D2, D5, D14, D18, D21 · questions: B6/Q17, B14/Q15, Q16, Q18, F2, F19, Q51, Q54, Q84.*

Paths without a prefix are relative to `src/ethereum/` at the pin. `ethereum_types/…` paths refer to the installed `ethereum-types` 0.4.1 (the version locked in `uv.lock`; `reference.toml`), installed under `site-packages/ethereum_types/`. EELS `file:line` citations are at `59c1473d` except where marked and those listed in `STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0` (`tests-zkevm@v21.0.0`); verified observations are at `e1a316a0` unless marked as at `59c1473d` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthBase` is layer L0 (ARCHITECTURE §2): the primitive value types every other library uses. These are the EVM word `U256` with its full EVM arithmetic API, bounded and unbounded integers (`Uint`, `U8`…`U64`), byte sequences (`Bytes`) with their content order (Q54), fixed-width byte types (`Address`, `Hash32`, `Bytes32`, `Bloom`, …) with their lawful orderings, big/little-endian conversions, a few numeric helpers from `utils/`, the `HashConsts` record of keccak-derived constants (D5; values only, computed by `EthHash`), and the `Envelope` record of implementation limits. It contains no fork policy, no protocol or cryptographic hashing and no codecs. Q51 and Q84 permit the explicitly named nonprotocol Hash32 and Address/Bytes32 table-support instances; every Keccak query still belongs to EthHash under D5. Its main architectural job is to make replacement exercise 4 (ARCHITECTURE §1) pass: callers see `U256` only through stable observers and representation-independent laws.

## 2. Requirements

**R1. `U256` is a `structure`, never an `abbrev`** (ARCHITECTURE §1, §5.1; D1). Callers must use only the observers `toBitVec`/`toNat`/`toInt` and the operation laws of §7. The stored field is internal by convention; exercise 4 checks this.

**R2. Two arithmetic families, not one.** The pinned `ethereum_types` has two kinds of arithmetic on fixed-width integers, and a naive reading can mix them up:
- *Checked (Python operator) arithmetic.* `+`, `-`, `*`, `//`, `%`, `**`, `<<` on `U256`/`U64`/… construct a result of the same class and **raise `OverflowError` if it is out of range** (`ethereum_types/numeric.py:91–135`, `_in_range` at `:611`). `a - b` with `a < b` raises (`:103–111`). `//` and `%` by zero raise `ZeroDivisionError`. `U256(1) << U256(256)` raises `OverflowError`, which I checked on the installed library. Constructing `U256(n)` from an out-of-range `int`/`Uint` raises (`:44–48`).
- *Wrapping arithmetic.* `wrapping_add/sub/mul/pow` reduce mod 2^256 (`:614–667`), and `~x` is masked (`:670`).

The EVM opcodes use wrapping ops or explicit `Uint` intermediates (`forks/amsterdam/vm/instructions/arithmetic.py:25–364`, `bitwise.py:120–271`). **Everything else (balances, gas, fees, nonces, SSZ/RLP field construction) uses checked ops.** Their failure is *not* an EVM exceptional halt: the interpreter catches only `ExceptionalHalt`/`Revert` (`vm/interpreter.py:270,380,450,460`). So an `OverflowError` or `ZeroDivisionError` propagates to `verify_stateless_new_payload`'s catch-all (`stateless.py:294`) and makes the whole block invalid with the output `(root, false, chain_id, 0x1501)`. Each such site reachable from guest input is an enumerated CONTRACT O13 fault with a named constructor (the output is the same as O6/O7), unless a local handler consumes it first (for example `execution_engine/new_payload.py:55–63`, which makes it O6). `EthBase` must therefore expose **checked** operations returning `Option`/`Except` alongside the total EVM operations. It must never silently wrap or saturate where EELS raises.

**R3. `Uint` is unbounded** (`ethereum_types/numeric.py:517–540`): `_in_range` is `value ≥ 0`, so subtraction below zero raises `OverflowError` and addition never overflows. It is modelled by `Nat`, with `Nat.sub` truncation **forbidden** at call sites that mirror EELS `Uint` subtraction: use `Uint.sub? : Nat → Nat → Option Nat`.

**R4. Cross-type behaviour.** `U256(1) == Uint(1)` and `U256(1) == 1` are `True` (`__eq__` compares numbers, `:325–341`), but `U256(1) < Uint(2)` and `U256(1) + Uint(1)` raise `TypeError` (both checked on the installed library). The spec is typed, so the `TypeError` cases are unreachable in well-typed EELS paths. The cross-type equality means that an EELS test like `divisor == 0` is numeric equality.

**R5. EVM word semantics (normative definitions, EELS argument order: first popped operand first).**
- `add/sub/mul`: mod 2^256 (`arithmetic.py:25,52,79`).
- `div a b = 0` if `b = 0`, else `⌊a/b⌋` (`:106`). `mod a b = 0` if `b = 0`, else `a % b` (`:172`).
- `sdiv`: on the two's-complement values, `0` if the divisor is 0. `−2^255 / −1 = −2^255` is an explicit case (`:136–166`; `from_signed(2^255)` would otherwise raise). Otherwise it is truncated division (`sign(a·b)·(|a| div |b|)`, i.e. `Int.tdiv`).
- `smod`: `0` if the divisor is 0, else `sign(a)·(|a| mod |b|)` (`Int.tmod`) (`:202–226`).
- `addmod/mulmod a b n`: `0` if `n = 0`, else `(a+b) mod n` / `(a·b) mod n` over **unbounded** intermediates (`:232–286`: operands are converted to `Uint`).
- `exp a b = a^b mod 2^256` (`:294–323`, three-argument `pow` over `Uint`). The spec must use square-and-multiply mod 2^256, not the full power.
- `signextend k x`: `x` if `k > 31`, else sign-extend from byte `k` counted from the least-significant end (`:331–364`).
- `lt/gt/eq/iszero` return the word 0 or 1; `slt/sgt` compare `to_signed` values (`comparison.py:21–174`).
- `and/or/xor/not` bitwise (`bitwise.py:21–114`).
- `byte i x`: `0` if `i ≥ 32`, else byte `i` counted from the most-significant end (`:120–150`).
- `shl s v`: `0` if `s ≥ 256`, else `(v << s) mod 2^256`, computed over `Uint` (`:156–180`). `shr` works the same way with `>>` (`:186–210`).
- `sar s v`: `from_signed(to_signed v >> s)` if `s < 256`; otherwise `0` for non-negative `v` and `2^256−1` for negative `v` (`:216–242`).
- `clz x = 256 − bitLength x` (`:248–271`, EIP-7939, new since Osaka; easy to miss).

**R6. Signed conversions.** `to_signed` (`ethereum_types/numeric.py:675–686`) is two's complement at 256 bits. `from_signed` (`:594–608`) **raises** for values outside `[−2^255, 2^255)`: `from_signed(−2^255)` succeeds, `from_signed(2^255)` raises (checked). The spec provides a checked `ofInt?` and proves that every EVM use is in range.

**Byte-sequence representation boundary.** `Bytes` is a structure over private packed
storage (CONTRIBUTING §7.4), with the `List UInt8` model observed by `toList`.
Callers construct values explicitly and use the public size/access/operation laws;
raw fields, container instances and implicit representation conversions are unavailable.
Padding and padded-read builders use packed buffers (D18), with ordinary model
proofs; a boxed per-byte temporary array is not an implementation exception.

**R7. Byte conversions.**
- `to_be_bytes()` is minimal big-endian, and `Uint(0).to_be_bytes() = b""` (`:477–484`). This is load-bearing for RLP integer encoding.
- `to_be_bytes32()` raises `OverflowError` for values ≥ 2^256 (`:424`); this is only reachable for `Uint`.
- `FixedUnsigned.from_be_bytes(buf)` rejects `len(buf) > byteWidth` **by length, not value**: 33 zero bytes raise `ValueError` for `U256` (`:566–577`; checked).
- `Uint.from_be_bytes` accepts any length (`:523`).
- `U32.from_le_bytes` and the other little-endian variants are analogous.

**R8. Byte sequences and fixed-width bytes.** Q54 specifies unsigned byte
lexicographic order on every finite existing `Bytes`: the first differing UInt8
determines comparison; when all shared bytes agree, the proper prefix precedes
the longer sequence. Empty values and significant leading zeros remain in the
domain, with no maximum length or canonical-encoding premise.
`ethereum_types/bytes.py:165` aliases `Bytes` to builtin bytes, and fixed-width
subclasses inherit content comparison/equality (`:16`). Distinct source aliases
with the same content have no additional runtime tag in this model.

`FixedBytes.__new__` raises `ValueError` unless the length is exact (`ethereum_types/bytes.py:29–37`).
- `Address = Bytes20` (`state.py:27`), `Hash32 = Bytes32` (`crypto/hash.py:19`), `Root = Hash32` (`state.py:28`), `Bloom = Bytes256` (`forks/amsterdam/fork_types.py:34`), `VersionedHash = Hash32` (`fork_types.py:32`).
- *Naive-reading trap:* these are `bytes` subclasses, so slicing or concatenating them yields plain `bytes`. Equality with a plain `bytes` of the same content is `True`. The spec must use explicit conversions and `Hash32 ≠ Bytes32` only as a type distinction (D2).

**R9. Helpers from `utils/`.**
- `ceil32 n` is the least multiple of 32 that is `≥ n` (`utils/numeric.py:43`).
- `get_sign` is signum (`:19`).
- `left_pad_zero_bytes v n` / `right_pad_zero_bytes v n` are `rjust`/`ljust` (`utils/byte.py:18,40`): **no truncation** if `len v > n`.
- `taylor_exponential f n d` (`utils/numeric.py:177`) is the loop exactly as written. It is used for the blob base fee (`vm/gas.py:972`). It raises `ZeroDivisionError` if `d = 0`, so it is total only under `d > 0`.
- `to_address_masked w` is the last 20 bytes of `w.to_be_bytes32()` (`forks/amsterdam/utils/address.py:24`).

**R10. Hex utilities** (`utils/hexadecimal.py`, `forks/amsterdam/utils/hexadecimal.py`) are used in scope only to build **constants** (for example `hex_to_address` in `fork.py`, `requests.py`, `vm/eoa_delegation.py`; `hex_to_bytes` in `merkle_patricia_trie.py:72`, `crypto/kzg.py:54`) and by fixture loaders. They are never applied to guest input. The spec may write the constants as literals, provided a `#guard` checks each literal against the hex string in the source. Python quirks we do **not** reproduce, since they are not reachable from guest input:
- `bytes.fromhex` accepts whitespace between bytes;
- `int(s, 16)` accepts `_`, whitespace and `+`;
- `hex_to_address` left-pads with `rjust(40,"0")`.

**R11. `Envelope`** is a record of implementation limits used as explicit hypotheses in consumer theorems. It must never narrow the accepted input domain of the reference guest (ARCHITECTURE §5.1; CONTRACT §7).

**R12. Totality.** Every public function is total. Partiality in EELS (raises) is made explicit in `Option`/`Except` result types.

## 3. EELS source map

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `utils/numeric.py::get_sign` | 19 | `Int.sign` (reuse) / `STFSpec.Base.getSign` | used only by `sdiv`/`smod`, whose laws subsume it |
| `utils/numeric.py::ceil32` | 43 | `STFSpec.Base.ceil32 : Nat → Nat` | **discharged** below; gas and memory sizing |
| `utils/numeric.py::is_prime` | 68 | `STFSpec.Base.isPrime : Nat → Bool` (internal) | **not reachable from the guest** (no in-scope caller); candidate for `EXCLUDED.md` |
| `utils/numeric.py::le_bytes_to_uint32_sequence` | 96 | `STFSpec.Base.leBytesToU32s` (internal) | only `ethash.py` uses it: unreachable; exclusion candidate |
| `utils/numeric.py::le_uint32_sequence_to_bytes` | 122 | `STFSpec.Base.leU32sToBytes` (internal) | as above |
| `utils/numeric.py::le_uint32_sequence_to_uint` | 155 | `STFSpec.Base.leU32sToNat` (internal) | as above |
| `utils/numeric.py::taylor_exponential` | 177 | `STFSpec.Base.taylorExponential : Nat → Nat → (d : Nat) → 0 < d → Nat` | local totality and two zero-value laws supplied below; `taylorExponentialCapped` gives the exact capped observation of this reference in §7 |
| `utils/byte.py::left_pad_zero_bytes` | 18 | `Bytes.leftPadZero` | no truncation |
| `utils/byte.py::right_pad_zero_bytes` | 40 | `Bytes.rightPadZero` | memory reads |
| `utils/hexadecimal.py::*` | 20–206 | `STFSpec.Base.Hex.*` (internal, test/constant only) | `has_hex_prefix`, `remove_hex_prefix`, `hex_to_bytes{,8,32,256}`, `hex_to_hash`, `hex_to_uint`, `hex_to_u8/u64/u256` |
| `forks/amsterdam/utils/hexadecimal.py::hex_to_root` | 21 | `STFSpec.Base.Hex.toRoot` (internal) | constants only |
| `forks/amsterdam/utils/hexadecimal.py::hex_to_address` | 39 | `STFSpec.Base.Hex.toAddress` (internal) | constants only; `rjust` padding |
| `utils/__init__.py::has_field` | 9 | none (Python reflection) | no in-scope caller; exclusion candidate. Claimed so that it is visibly owned |
| `forks/amsterdam/utils/address.py::to_address_masked` | 24 | `Address.ofU256Masked : U256 → Address` | a pure conversion, so it is split from the rest of `address.py`; `compute_*` go to `EthCodec` (they need RLP and Keccak) |

| `forks/amsterdam/fork_types.py::Authorization` | 87 | `structure Authorization` | a plain record `{chainId : U256, address : Address, nonce : U64, yParity : U8, r s : U256}`. It must be visible to `EthVmCore` (`vm/__init__.py`, `vm/eoa_delegation.py`, `vm/gas.py`) and `EthBlock` (`transactions.py`, `fork.py`), and `EthBase` is their common base. `EthBlock`'s spec already expects it here. Its RLP codec is `EthBlock`'s |
| `forks/amsterdam/fork_types.py::StateGasPerByte` | 45 | `structure StateGasPerByte where rate : Nat` | an EIP-8037 rate type, deliberately not a `Uint`. Only the *type* lives here; the value (`vm/gas.py:47`, 1530) is an Amsterdam value in `EthFork` (record type in `EthVmCore`) |
| `forks/amsterdam/fork_types.py::StateGasPerByte.__mul__` | 58 | `StateGasPerByte.charge : StateGasPerByte → Nat → Nat` | `rate · numBytes`, as `StateGas`; unbounded, no failure |
| `forks/amsterdam/fork_types.py::StateGasPerByte.__rmul__` | 62 | same function (commuted operands) | Python operand-order plumbing only |

**Owned by EthStateCommit.** `encode_account` in `forks/amsterdam/fork_types.py` needs Account and RLP and is claimed by EthStateCommit; EthBase and EthCodec must not introduce duplicate implementations. ExecutionGas/StateGas are Nat aliases, and the fixed-width aliases remain here.

**External semantics.** `EthBase` specifies these `ethereum_types` items (inventory `external` entries):
- `ethereum_types.numeric.{Uint, U256, U64, U32, U16, U8, FixedUnsigned, Unsigned, ulen}`;
- `ethereum_types.bytes.{Bytes, Bytes0, Bytes8, Bytes20, Bytes32, Bytes48, Bytes64, Bytes96, Bytes256, FixedBytes}`;
- `ethereum_types.frozen.{slotted_freezable, modify}`.

Each is specified as follows:
- **Numeric types.** R2, R3, R6 and R7, with the checked and wrapping families kept separate. `ulen` is `ByteArray.size`/`List.length` as `Nat`.
- **`Bytes` and the fixed-width types.** R8.
- **`slotted_freezable`/`modify`.** Python immutability plumbing. Lean values are immutable, and `modify obj f` is functional record update. There is no semantic content, but consumers must not rely on mutation-after-freeze (none observed).

### Implemented declarations

All rows below are **discharged for operation values**: the definitions are total and
pure, with no state effects. The namespace is `STFSpec.Base.U256`, except for `Uint`
and the numeric helpers in `STFSpec.Base`. Types specify the accepted input domains;
word operations accept every word and follow EELS's first-popped argument order.
Stack admission, gas, program-counter effects and frame failures belong to
`EthVmInstructions` (O8). For checked operations, the caller maps `none` to its
enclosing EELS handler's error (D14/B14). Python cross-type errors are excluded by
the typed domains; cross-type numeric equality uses the public observers.

Regression files are under `STFSpec/Conformance/Base/`: `*Guards.lean` checks
boundaries and ordered guards, and `*CallerProofs.lean` exercises only public laws.
Their names identify the corresponding module under `STFSpec/Base/`.

| Source at the pin | Lean declaration and public type | Domain and success observation / ordered guards | Ordered failures | Public laws | Regression evidence |
|---|---|---|---|---|---|
| `ethereum_types/numeric.py:690` (`U256`) | `structure U256` | All 256-bit words | None | `ext`, `toBitVec_inj`, `toNat_inj`, `toInt_inj` | `U256CallerProofs.lean`: observer injectivity |
| `ethereum_types/numeric.py:325` (`__eq__`) | `DecidableEq U256` | All word pairs; equality is numeric equality within the word type | None; Python cross-type equality is represented by numeric observers, not heterogeneous Lean equality | `toNat_inj`, `toInt_inj` | `U256Guards.lean`: checked construction equals constants; `U256CallerProofs.lean`: injectivity |
| Lean model of `numeric.py:690` | `toBitVec : U256 → BitVec 256` | All words; stable abstraction | None | `toNat_def`, `toInt_def`, `toBitVec_inj` | `U256CallerProofs.lean`: model extensionality |
| `ethereum_types/numeric.py:321` (`__int__`) | `toNat : U256 → Nat` | All words; unsigned integer in `[0, 2^256)` | None | `toNat_lt`, `toNat_inj` | `U256Guards.lean`: 0, 1, signed-boundary words, max |
| `ethereum_types/numeric.py:675` (`to_signed`) | `toInt : U256 → Int` | All words; unsigned value below `2^255`, otherwise unsigned value minus `2^256` | None | `toInt_eq_toNat_cond`, `le_toInt`, `toInt_lt`, `toInt_inj` | `U256Guards.lean`: `2^255−1`, `2^255`, `2^255+1`, max; differential signed observations |
| Lean model constructor | `ofBitVec : BitVec 256 → U256` | All model values; bit-vector observation is the input | None | `toBitVec_ofBitVec`, `ofBitVec_toBitVec` | `U256CallerProofs.lean`: extensionality; constructor laws compiled universally |
| Lean wrapping model helper, not Python `U256(n)` | `ofNat : Nat → U256` | All natural inputs; value reduced modulo `2^256` | None | `toBitVec_ofNat`, `toNat_ofNat`, `toNat_ofNat_of_lt`, `ofNat_toNat` | `U256Guards.lean`: `2^256`, `2^256+1`; differential checked Python construction after masking |
| `ethereum_types/numeric.py:44,611` (`U256(n)`) | `ofNat? : Nat → Option U256` | Succeeds iff `n < 2^256`; unsigned observation is `n` | Unsigned overflow becomes `none` | `ofNat?_eq_some_iff`, `ofNat?_eq_none_iff`, `ofNat?_toNat` | `U256Guards.lean`: 0, 1, `2^255±1`, max, `2^256`; differential success/rejection |
| `ethereum_types/numeric.py:594` (`from_signed`) | `ofInt? : Int → Option U256` | Succeeds iff `−2^255 ≤ i < 2^255`; signed observation is `i`, unsigned observation encodes two's complement | Upper overflow first; after the source's nonnegative success branch, lower overflow; both become `none`. Lean tests the lower bound also on nonnegative inputs, where it holds | `ofInt?_eq_some_iff`, `ofInt?_eq_none_iff`, `ofInt?_toInt`, `toNat_ofInt?` | `U256Guards.lean`: signed min/min−1/max/max+1, −1/0/1; universal inverse in `U256CallerProofs.lean`; differential success/rejection |
| `ethereum_types/numeric.py:44` on `bool`; EELS `forks/amsterdam/vm/instructions/comparison.py:40` | `ofBool : Bool → U256` | All Booleans; false ↦ 0, true ↦ 1 | None | `toNat_ofBool`, `toInt_ofBool`, `ofBool_eq_ofNat` | `U256Guards.lean`: both Booleans; differential Boolean construction |
| `ethereum_types/numeric.py:44` on 0 | `zero : U256` | Unsigned and signed value 0 | None | `toNat_zero`, `toInt_zero`, `toBitVec_zero` | `U256Guards.lean`: zero |
| `ethereum_types/numeric.py:44` on 1 | `one : U256` | Unsigned and signed value 1 | None | `toNat_one`, `toInt_one`, `toBitVec_one` | `U256Guards.lean`: one |
| `ethereum_types/numeric.py:711–712` (`MAX_VALUE`) | `max : U256` | Unsigned `2^256−1`, signed −1 | None | `toNat_max`, `toInt_max`, `toBitVec_max` | `U256Guards.lean`: max; differential dependency constant |
| `ethereum_types/numeric.py:343–369` (numeric comparisons) | `Ord U256`; `Std.TransOrd U256`; `Std.LawfulEqOrd U256` | All pairs of words; compare unsigned numeric observations | None in the typed same-word domain; Python cross-type order errors are unreachable here | `compare_def`, `compare_eq_eq_iff`, `compare_eq_lt_iff`, `compare_eq_gt_iff` | `U256Guards.lean`: unsigned sign-boundary order, wrapped equality; `U256CallerProofs.lean`: laws only; differential numeric comparisons |
| EELS `forks/amsterdam/vm/instructions/arithmetic.py:25`; `ethereum_types/numeric.py:614` | `add : U256 → U256 → U256` | Sum modulo `2^256`; bit-vector addition | None at the value seam | `toBitVec_add`, `toNat_add`, `toNat_add_of_lt` | `U256ArithmeticGuards.lean`: max+1 wraps to zero; handler differential |
| EELS `forks/amsterdam/vm/instructions/arithmetic.py:52`; `ethereum_types/numeric.py:625` | `sub : U256 → U256 → U256` | First minus second modulo `2^256`; bit-vector subtraction; `(2^256−b.toNat+a.toNat) % 2^256` | None at the value seam | `toBitVec_sub`, `toNat_sub` | `U256ArithmeticGuards.lean`: 0−1 wraps to max; 7−3 and 3−7; handler differential |
| EELS `forks/amsterdam/vm/instructions/arithmetic.py:79`; `ethereum_types/numeric.py:636` | `mul : U256 → U256 → U256` | Product modulo `2^256`; bit-vector multiplication | None at the value seam | `toBitVec_mul`, `toNat_mul` | `U256ArithmeticGuards.lean`: max·max=1, `2^128·2^128=0`; handler differential |
| EELS `forks/amsterdam/vm/instructions/arithmetic.py:106`; `ethereum_types/numeric.py:158` | `div : U256 → U256 → U256` | Zero if divisor is zero; otherwise first unsigned value divided by second | EVM zero-divisor branch succeeds with zero; nonzero quotient fits, so checked dependency construction cannot overflow | `toNat_div`, `div_zero`, `toNat_div_add_toNat_mod`, `div_add_mod` | `U256ArithmeticGuards.lean`: zero divisors, asymmetric operands, max/1; handler differential |
| EELS `forks/amsterdam/vm/instructions/arithmetic.py:172`; `ethereum_types/numeric.py:178` | `mod : U256 → U256 → U256` | Zero if divisor is zero; otherwise first unsigned value modulo second | EVM zero-divisor branch succeeds with zero; nonzero remainder is below divisor and fits | `toNat_mod`, `mod_zero`, `mod_lt`, `toNat_div_add_toNat_mod`, `div_add_mod` | `U256ArithmeticGuards.lean`: max%0=0 (not Nat/BitVec remainder), asymmetric operands, decomposition; handler differential |
| EELS `forks/amsterdam/vm/instructions/arithmetic.py:232` | `addmod : U256 → U256 → U256 → U256` | Zero if modulus is zero; otherwise unbounded `(a.toNat+b.toNat) % n.toNat`, without intermediate wrapping | Zero branch before reduction; nonzero modulus proves remainder fits and constructor failure is unreachable | `toNat_addmod`, `addmod_lt` | `U256ArithmeticGuards.lean`: addmod max 1 max=1, moduli 0/1; handler differential |
| EELS `forks/amsterdam/vm/instructions/arithmetic.py:263` | `mulmod : U256 → U256 → U256 → U256` | Zero if modulus is zero; otherwise unbounded `(a.toNat*b.toNat) % n.toNat`, without intermediate wrapping | Zero branch before reduction; nonzero modulus proves remainder fits and constructor failure is unreachable | `toNat_mulmod`, `mulmod_lt` | `U256ArithmeticGuards.lean`: mulmod max max 12=9, moduli 0/1; handler differential |
| `ethereum_types/numeric.py:91,44,611` | `checkedAdd : U256 → U256 → Option U256` | Succeeds iff unreduced sum is below `2^256`, retaining that sum | OverflowError becomes `none` | `checkedAdd_eq_some_iff`, `checkedAdd_eq_none_iff` | `U256ArithmeticGuards.lean`: max+1 fails, max+0 and (max−1)+1 succeed; dependency differential |
| `ethereum_types/numeric.py:103,44,611` | `checkedSub : U256 → U256 → Option U256` | Succeeds iff second unsigned value is at most first, retaining the difference | Underflow (source OverflowError) becomes `none`; underflow guard precedes subtraction. Result constructor cannot overflow | `checkedSub_eq_some_iff`, `checkedSub_eq_none_iff` | `U256ArithmeticGuards.lean`: 0−1 fails, 0−0/max−max/max−0 succeed; dependency differential |
| `ethereum_types/numeric.py:131,44,611` | `checkedMul : U256 → U256 → Option U256` | Succeeds iff unreduced product is below `2^256`, retaining that product | OverflowError becomes `none` | `checkedMul_eq_some_iff`, `checkedMul_eq_none_iff` | `U256ArithmeticGuards.lean`: max·max and `2^128·2^128` fail; max·1/max·0 and `(2^128−1)(2^128+1)` succeed; dependency differential |
| `ethereum_types/numeric.py:158,44,611` | `checkedDiv : U256 → U256 → Option U256` | Succeeds iff divisor is nonzero, retaining unsigned quotient | ZeroDivisionError becomes `none`; quotient cannot overflow | `checkedDiv_eq_some_iff`, `checkedDiv_eq_none_iff` | `U256ArithmeticGuards.lean`: max/0 and 0/0 fail; 0/1 and max/1 succeed; dependency differential |
| `ethereum_types/numeric.py:178,44,611` | `checkedMod : U256 → U256 → Option U256` | Succeeds iff divisor is nonzero, retaining unsigned remainder | ZeroDivisionError becomes `none`; remainder cannot overflow | `checkedMod_eq_some_iff`, `checkedMod_eq_none_iff` | `U256ArithmeticGuards.lean`: max%0 and 0%0 fail; 0%1 and max%1 succeed; dependency differential |
| `forks/amsterdam/vm/instructions/comparison.py:21` (`less_than`) | `lt : U256 → U256 → U256` | 1 iff first unsigned value is less than second; otherwise 0 | None; value guards are shown in the success column | `toNat_lt_result` | `U256BitwiseGuards.lean`: 0/1 both argument orders; max/zero |
| `forks/amsterdam/vm/instructions/comparison.py:74` (`greater_than`) | `gt : U256 → U256 → U256` | 1 iff first unsigned value is greater than second; otherwise 0 | None; value guards are shown in the success column | `toNat_gt` | `U256BitwiseGuards.lean`: both argument orders; max/zero |
| `forks/amsterdam/vm/instructions/comparison.py:48` (`signed_less_than`) | `slt : U256 → U256 → U256` | 1 iff first signed value is less than second; otherwise 0 | None; value guards are shown in the success column | `toNat_slt` | `U256BitwiseGuards.lean`: −1/0 and signed boundary |
| `forks/amsterdam/vm/instructions/comparison.py:101` (`signed_greater_than`) | `sgt : U256 → U256 → U256` | 1 iff first signed value is greater than second; otherwise 0 | None; value guards are shown in the success column | `toNat_sgt` | `U256BitwiseGuards.lean`: −1/0 both orders |
| `forks/amsterdam/vm/instructions/comparison.py:127` (`equal`) | `eq : U256 → U256 → U256` | 1 iff unsigned numeric values are equal; otherwise 0 | None; value guards are shown in the success column | `toNat_eq_result` | `U256BitwiseGuards.lean`: equal and unequal pairs |
| `forks/amsterdam/vm/instructions/comparison.py:154` (`is_zero`) | `iszero : U256 → U256` | 1 iff numeric value is zero; otherwise 0 | None; value guards are shown in the success column | `toNat_iszero` | `U256BitwiseGuards.lean`: zero/max |
| `ethereum_types/numeric.py:357` (`__lt__`) | `ult : U256 → U256 → Bool` | unsigned strict comparison | None; value guards are shown in the success column | `ult_def` | `U256BitwiseGuards.lean`: max/zero; differential pair matrix |
| `ethereum_types/numeric.py:343` (`__le__`) | `ule : U256 → U256 → Bool` | unsigned non-strict comparison | None; value guards are shown in the success column | `ule_def` | `U256BitwiseGuards.lean`: equal max; reversed unequal pair |
| `ethereum_types/numeric.py:357,675` (comparison after `to_signed`) | `slt' : U256 → U256 → Bool` | signed strict comparison | None; value guards are shown in the success column | `slt'_def` | `U256BitwiseGuards.lean`: −1/0; differential pair matrix |
| `forks/amsterdam/vm/instructions/bitwise.py:21` (`bitwise_and`) | `and : U256 → U256 → U256` | bitwise conjunction | None; value guards are shown in the success column | `toBitVec_and` | `U256BitwiseGuards.lean`: disjoint bits; max/one |
| `forks/amsterdam/vm/instructions/bitwise.py:46` (`bitwise_or`) | `or : U256 → U256 → U256` | bitwise disjunction | None; value guards are shown in the success column | `toBitVec_or` | `U256BitwiseGuards.lean`: disjoint bits; max/zero |
| `forks/amsterdam/vm/instructions/bitwise.py:71` (`bitwise_xor`) | `xor : U256 → U256 → U256` | bitwise exclusive disjunction | None; value guards are shown in the success column | `toBitVec_xor` | `U256BitwiseGuards.lean`: mixed bits; max/max |
| `forks/amsterdam/vm/instructions/bitwise.py:96` (`bitwise_not`) | `not : U256 → U256` | masked bitwise complement | None; value guards are shown in the success column | `toBitVec_not` | `U256BitwiseGuards.lean`: zero/max both directions |
| `forks/amsterdam/vm/instructions/bitwise.py:120` (`get_byte`) | `byte : U256 → U256 → U256` | index ≥32 returns zero before arithmetic; else MSB-indexed positional byte | None; value guards are shown in the success column | `toNat_byte`, `byte_eq_zero_of_le` | `U256BitwiseGuards.lean`: indices 0/30/31/32/max; differential all indices |
| `forks/amsterdam/vm/instructions/arithmetic.py:331` (`signextend`) | `signextend : U256 → U256 → U256` | index >31 returns input; else retain low 8·(index+1) bits and fill from their sign bit | None; value guards are shown in the success column | `toBitVec_signextend`, `toNat_signextend`, `getLsbD_signextend`, `signextend_eq_self_of_lt`, `signextend_eq_self_of_eq` | `U256BitwiseGuards.lean`: indices 0/1/31/32/max; differential every byte sign boundary |
| `forks/amsterdam/vm/instructions/bitwise.py:156` (`bitwise_shl`) | `shl : U256 → U256 → U256` | amount ≥256 returns zero before shifting; else unsigned shift reduced mod 2²⁵⁶ | None; value guards are shown in the success column | `toBitVec_shl`, `toNat_shl`, `shl_eq_zero_of_le` | `U256BitwiseGuards.lean`: amounts 0/255/256/max; shifted-out high bit |
| `forks/amsterdam/vm/instructions/bitwise.py:186` (`bitwise_shr`) | `shr : U256 → U256 → U256` | amount ≥256 returns zero before shifting; else unsigned right shift | None; value guards are shown in the success column | `toBitVec_shr`, `toNat_shr`, `shr_eq_zero_of_le` | `U256BitwiseGuards.lean`: amounts 0/255/256/max |
| `forks/amsterdam/vm/instructions/bitwise.py:216` (`bitwise_sar`) | `sar : U256 → U256 → U256` | amount ≥256 returns zero for nonnegative input, max otherwise; else signed right shift | None; value guards are shown in the success column | `toBitVec_sar`, `toInt_sar`, `ofInt?_toInt_sshiftRight`, `sar_eq_zero_of_le`, `sar_eq_max_of_le` | `U256BitwiseGuards.lean`: both sign cases at 255/256/max; signed floor shift of −3 |
| `ethereum_types/numeric.py:509` (`bit_length`) | `bitLength : U256 → Nat` | zero ↦0; nonzero ↦floor(log₂(value))+1; result ≤256 | None; value guards are shown in the success column | `bitLength_def`, `bitLength_le`, `toNat_lt_two_pow_bitLength`, `two_pow_bitLength_sub_one_le_toNat` | `U256BitwiseGuards.lean`: zero/one/max; differential dependency method |
| `forks/amsterdam/vm/instructions/bitwise.py:248` (`count_leading_zeros`) | `clz : U256 → U256` | 256 minus bit length; no checked-subtraction underflow | None; value guards are shown in the success column | `toNat_clz`, `toNat_clz_eq`, `toNat_clz_zero`, `toNat_clz_max` | `U256BitwiseGuards.lean`: zero/one/max and signed boundary |
| `ethereum_types/numeric.py:517,539` (`Uint`) | `abbrev Uint := Nat` | All natural numbers, unbounded | Negative inputs and Python cross-type cases are excluded by the `Nat` input type | Public model is `Nat` itself | `NumericCallerProofs.lean`: clients use `Uint` as `Nat`; huge input guards |
| `ethereum_types/numeric.py:103,44,539` (`Uint.__sub__`, construction/range) | `Uint.sub? : Nat → Nat → Option Nat` | Succeeds iff `m ≤ n`, returning exactly `n−m`; equivalently result `r` satisfies `m+r=n` | Check `n < m` first; OverflowError becomes `none` without truncating underflow to zero. No result upper bound | `Uint.sub?_eq_some_iff`, `Uint.sub?_eq_none_iff`, `Uint.sub?_eq_some_iff_add`, `Uint.sub?_zero`, `Uint.sub?_self`, `Uint.sub?_add_cancel` | `NumericGuards.lean`: zero/equality/underflow, 31/32/33, `2^256` and `2^4096` cases; actual dependency differential |
| EELS `utils/numeric.py:43` (`ceil32`) | `STFSpec.Base.ceil32 : Nat → Nat` | Least multiple of 32 at least `n`; result is below `n+32`, including inputs/results above any fixed word width | Source divisor is constant 32 and remainder is below 32. Zero remainder returns input before subtraction; otherwise checked `Uint.sub? (n+32) (n%32)` always succeeds. No caller precondition beyond `Nat` | `ceil32_mod_eq_zero`, `le_ceil32`, `ceil32_lt_add`, `ceil32_le_of_mod_eq_zero`, `ceil32_eq_self_of_mod_eq_zero`, `ceil32_eq_cond`, `Uint.sub?_add32_mod32`, `ceil32_zero`, `ceil32_ceil32` | `NumericGuards.lean`: 0/1/31/32/33, 63/64/65, `2^64−1`, `2^256` and `2^4096` boundaries; actual EELS helper differential |
| EELS `forks/amsterdam/vm/instructions/arithmetic.py:139` (`sdiv`); `ethereum_types/numeric.py:675,594` (`to_signed`, `from_signed`) | `sdiv : U256 → U256 → U256` | All word pairs. First, signed divisor zero returns 0; second, signed dividend `−2^255` and divisor −1 return `−2^255`; otherwise `Int.tdiv` truncates toward zero | No failures at the value seam: `tdiv_signed_bounds` proves ordinary-branch range, and `ofInt?_sdiv` proves checked construction succeeds for the full guarded model.  | `toInt_sdiv`, `tdiv_signed_bounds`, `ofInt?_tdiv`, `ofInt?_sdiv`, `sdiv_eq_zero_of_toInt_eq_zero`, `sdiv_zero`, `sdiv_eq_left_of_min_neg_one` | `U256SignedGuards.lean`: all sign combinations, zero divisors, signed min/−1, min/1, min/min, signed max/−1, odd divisors; actual-handler differential |
| EELS `forks/amsterdam/vm/instructions/arithmetic.py:202` (`smod`); `ethereum_types/numeric.py:675,594` (`to_signed`, `from_signed`) | `smod : U256 → U256 → U256` | All word pairs. Signed divisor zero returns 0 before remainder; otherwise `Int.tmod`, whose nonzero result has the dividend's sign | No failures at the value seam: `tmod_signed_bounds` proves remainder range, and `ofInt?_smod` proves checked construction succeeds for the full guarded model.  | `toInt_smod`, `tmod_signed_bounds`, `ofInt?_tmod`, `ofInt?_smod`, `smod_eq_zero_of_toInt_eq_zero`, `smod_zero` | `U256SignedGuards.lean`: all sign combinations, zero divisors, min/±1, min/min, max/−1, negative odd remainders; actual-handler differential |

The derived modular algebra is proved by `add_comm`, `add_assoc`, `add_zero`,
`zero_add`, `mul_comm`, `mul_assoc`, `mul_one`, `one_mul`, `mul_zero`, `zero_mul`,
`mul_add`, `add_mul`, `sub_eq_add_sub_zero`, `add_sub_zero`, `sub_self`,
`add_sub_cancel` and `sub_add_cancel`. No arithmetic instances are required.

`ceil32Reference` follows the source's remainder branch with checked subtraction;
`ceil32Reference_eq_some` proves it returns `some (ceil32 n)` for every input.
Together with `Uint.sub?_add32_mod32`, this discharges the constant-divisor and
underflow sites at `utils/numeric.py:61,65`. BYTE and SIGNEXTEND guard their index
arithmetic; `ofInt?_toInt_sshiftRight` proves every signed arithmetic right shift,
for every shift amount, passes `from_signed`; `bitLength_le` discharges CLZ's
checked subtraction. The signed division/remainder rows discharge their local
conversion sites. The global X1 ledger remains open.

The `*_differential.py` drivers in `STFSpec/Conformance/Base/` compare the
public API with actual pinned EELS handlers and dependency methods. Shared
validation and invocation instructions are in `scripts/differential.py`; each
driver reports its seed, executed guards, reference versions and Lean exit status.
These are operation-value comparisons. Guest EEST records require the absent
`EthConformance` guest runner (§10).

### Shift composition laws

`STFSpec/Base/U256ShiftLaws.lean` proves composition of the existing SHL, SHR and SAR values when the natural sum of the shift amounts does not wrap. Saturation at 256 is compatible with composition. These laws are pure; callers supply the sum premise and no failure channel is added.

| Existing pinned source | Public law and premise | Equation | Evidence |
|---|---|---|---|
| `forks/amsterdam/vm/instructions/bitwise.py:156` | `shl_shl_of_add_lt (s t v : U256) (h : s.toNat + t.toNat < 2^256)` | `shl t (shl s v) = shl (add s t) v` | `U256ShiftGuards.lean`, `U256ShiftCallerProofs.lean`, `u256_shift_differential.py` |
| `forks/amsterdam/vm/instructions/bitwise.py:186` | `shr_shr_of_add_lt`, same domain and premise | `shr t (shr s v) = shr (add s t) v` | Same suites, unsigned saturation boundaries |
| `forks/amsterdam/vm/instructions/bitwise.py:216` | `sar_sar_of_add_lt`, same domain and premise | `sar t (sar s v) = sar (add s t) v` | Same suites, both signs and sign fill |

The sequence driver compares actual pinned handlers applied twice with one handler using the wrapping sum. Nonwrapping sums, including saturated shifts, compose; wrapping sums provide counterexamples to an unrestricted law.

### Modular exponentiation

`STFSpec/Base/U256Exp.lean` implements EXP by square-and-multiply with at most 256 recursive calls with a nonzero exponent. Reduced-word products have at most 512-bit intermediates; the full natural power appears only in model propositions. The public `expReferenceNat` and `expReference` multiply and reduce once per exponent unit, with ordinary equality `exp_eq_reference`.

| Pinned source | Declaration and domain | Success and guards | Public laws | Evidence |
|---|---|---|---|---|
| `forks/amsterdam/vm/instructions/arithmetic.py:294,323`; `ethereum_types/numeric.py:223` | `exp : U256 → U256 → U256`; base first, unsigned exponent second | All word pairs; `a^b mod 2^256`, including `0^0 = 1`; no value failures | `toNat_exp`, `exp_eq_reference`, `exp_zero`, `exp_one`, `one_exp`, `zero_exp` | `U256ExpGuards.lean`, `U256ExpCallerProofs.lean`, `u256_exp_differential.py` |

### Narrow unsigned values

For each `n ∈ {8,16,32,64}`, `STFSpec/Base/Un.lean` defines a separate `Un` structure with private `UIntn` storage. The table below specifies each width's implemented operations. They are total and pure over the stated domains; negative constructor inputs and cross-type operator cases are excluded by the typed inputs. Checked failures return `none`; consumer fault projection follows D14/B14. Arithmetic, literal and coercion instances do not leak from storage.

| Width | Structure source (`ethereum_types/numeric.py`) | `MAX_VALUE` source | Executable storage |
|---|---|---|---|
| 8 | 716 | 738–739 | `UInt8` |
| 16 | 743 | 765–766 | `UInt16` |
| 32 | 770 | 792–793 | `UInt32` |
| 64 | 797 | 819–820 | `UInt64` |

| Dependency/source at the pin | Public declaration and type | Domain / success observation | Ordered failures / first-handler ownership | Public laws | Tests |
|---|---|---|---|---|---|
| Width table above (`Un`) | `structure Un` over private `UIntn` | All n-bit unsigned values | None | `ext`, `toNat_inj`, `toBitVec_inj` | Observer client proofs; private-storage/instance rejection checks |
| `ethereum_types/numeric.py:321` (`__int__`) | `toNat : Un → Nat` | All values; unsigned observation < `2^n` | None | `toNat_lt`, `toNat_def`, `toNat_inj` | Zero/one/max; constructor differential |
| Lean reference observer | `toBitVec : Un → BitVec n` | All values; reference model with same unsigned observation | None | `toNat_def`, `toBitVec_inj`, `toBitVec_ofNat_toNat` | Boundary observer guards; public model client proofs |
| Lean wrapping model helper | `ofNat : Nat → Un` | All natural inputs reduced mod `2^n` | None | `toBitVec_ofNat`, `toNat_ofNat`, `toNat_ofNat_of_lt`, `ofNat_toNat` | Width overflow and `2^4096+17`; masked dependency constructor differential |
| `ethereum_types/numeric.py:44,611` (`Un(n)`) | `ofNat? : (value : Nat) → Option Un` | Success iff `value < 2^n`; observation `value` | Overflow ↦ `none`; caller maps `none` under D14/B14 | `ofNat?_eq_some_iff`, `ofNat?_eq_none_iff`, `ofNat?_toNat` | Zero/one/max/width overflow/huge input; dependency constructor success and rejection |
| `ethereum_types/numeric.py:44` on 0 | `zero : Un` | Unsigned value 0 | None | `toNat_zero` | Zero guards/differential |
| `ethereum_types/numeric.py:44` on 1 | `one : Un` | Unsigned value 1 | None | `toNat_one` | One guards/differential |
| Width table above (`MAX_VALUE`) | `max : Un` | Unsigned value `2^n−1` | None | `toNat_max` | Max guards; actual dependency constant differential |
| `ethereum_types/numeric.py:325` (`__eq__`) | `DecidableEq Un` | All same-width value pairs; numeric equality | None | `toNat_inj`, `toBitVec_inj` | Equal/wrapped/unequal differential pairs |
| `ethereum_types/numeric.py:343–369` | `Ord Un`, `Std.TransOrd Un`, `Std.LawfulEqOrd Un` | All pairs; unsigned numeric comparison | None | `compare_def`, `compare_eq_eq_iff`, `compare_eq_lt_iff`, `compare_eq_gt_iff` | Unsigned upper-half order; equality/order client proofs; dependency pair comparison |
| `ethereum_types/numeric.py:614` (`wrapping_add`) | `wrappingAdd : Un → Un → Un` | All pairs; sum mod `2^n` | None | `toBitVec_wrappingAdd`, `toNat_wrappingAdd` | Max+1, max+max; commutativity client; dependency differential |
| `ethereum_types/numeric.py:625` (`wrapping_sub`) | `wrappingSub : Un → Un → Un` | All pairs; difference mod `2^n` | None | `toBitVec_wrappingSub`, `toNat_wrappingSub` | 0−1, 1−1; cancellation client; dependency differential |
| `ethereum_types/numeric.py:636` (`wrapping_mul`) | `wrappingMul : Un → Un → Un` | All pairs; product mod `2^n` | None | `toBitVec_wrappingMul`, `toNat_wrappingMul` | Max·max and max·0; dependency differential |
| `ethereum_types/numeric.py:91,44,611` (`__add__`) | `checkedAdd : Un → Un → Option Un` | Success iff unreduced sum < `2^n`; exact unsigned sum | Overflow ↦ `none`; caller maps `none` under D14/B14 | `checkedAdd_eq_some_iff`, `checkedAdd_eq_none_iff` | Sum immediately below/at width bound; zero-identity and failure clients; actual operator differential |
| `ethereum_types/numeric.py:103` (`__sub__`) | `checkedSub : Un → Un → Option Un` | Success iff second value ≤ first; exact unsigned difference | Underflow checked before result construction ↦ `none`; caller maps `none` under D14/B14 | `checkedSub_eq_some_iff`, `checkedSub_eq_none_iff` | 0−1, max−max, max−1, 0−0; public failure client; actual operator differential |
| `ethereum_types/numeric.py:131,44,611` (`__mul__`) | `checkedMul : Un → Un → Option Un` | Success iff unreduced product < `2^n`; exact unsigned product | Overflow ↦ `none`; caller maps `none` under D14/B14 | `checkedMul_eq_some_iff`, `checkedMul_eq_none_iff` | Products immediately below/at width bound, max·max/1/0; public identity client; actual operator differential |

All rows are implemented for each width. Regression evidence is in `STFSpec/Conformance/Base/NarrowGuards.lean`, `NarrowCallerProofs.lean` and `narrow_differential.py`; the driver owns its invocation, seed and case counts. Remaining operators and consumer sites are listed in §10.

### Implemented byte sequences

`STFSpec/Base/Bytes.lean` implements `Bytes` with private packed `ByteArray` storage,
stable list observation, explicit constructors and bounds-checked byte access,
nontruncating zero padding and the public `extractPadded` Base helper. The rows are
**implemented for byte-value semantics** on all finite byte sequences and natural
parameters. They introduce no state effects or rejection limits. Correspondence to
Python is its successful byte-value semantics. On the probed 64-bit CPython 3.13
host, both padding helpers (`utils/byte.py:37,59`) raise the size-conversion
`OverflowError` at every requested size ≥ `2^63`, and "byte string is too large"
for sizes in `[2^63−33, 2^63−1]`. Lower sizes can still raise `MemoryError`;
these are observations of that Python host, not portable limits. Their reachability/first
handler (X1) and treatment under O12 remain open; the observed host bounds are not
a new rejection rule. In particular, the total `Nat` domain is not narrowed to a
host machine's index range. Negative Python `int` widths are outside the typed
`Nat` interface; the EELS consumers supply unsigned parameters.

| Dependency/source at the pin | Lean declaration and public type | Domain and success observation | Ordered failures / consumer | Public laws | Regression evidence |
|---|---|---|---|---|---|
| `ethereum_types/bytes.py:165` (`Bytes = bytes`), locked 0.4.1 | `structure Bytes` with private storage; `Bytes.toList : Bytes → List UInt8` | Every finite sequence; stable byte-list observation with its exact length | None in the pure value model; no state effects | `length_toList`, `ext`, `toList_inj`, `toList_ofList`, `ofList_toList`, `getElem_toList` | `BytesGuards.lean`: empty/mixed-byte observation and inverse; `BytesCallerProofs.lean`: observer-only equality/inverse callers |
| Lean model interface for `ethereum_types/bytes.py:165` byte values (CONTRIBUTING §7.4) | `Bytes.ofList : List UInt8 → Bytes`; `ofByteArray : ByteArray → Bytes`; `empty : Bytes` | Explicit construction retains all input bytes; no implicit representation conversion | None in the pure model; host allocation limits remain open | `toList_ofList`, `ofList_toList`, `size_ofList`, `toList_ofByteArray`, `size_ofByteArray`, `toList_empty`, `size_empty`, `size_eq_zero_iff` | Empty/mixed explicit construction, inverse callers and private-field/constructor/coercion rejection guards |
| Explicit packed adapter for `ByteArray` consumers | `Bytes.toByteArray : Bytes → ByteArray` | Same bytes and size; shares the packed buffer without a boxed-list conversion | None; explicit adapter, no coercion | `toList_toByteArray`, `size_toByteArray`, `ofByteArray_toByteArray`, `toByteArray_ofByteArray` | Packed export guards, observer-only callers and compiled roundtrip checks |
| Same byte-value model; public interface | `Bytes.size : Bytes → Nat`; `GetElem Bytes Nat UInt8 (fun b i => i < b.size)` | Exact length; byte access requires an in-bounds proof | Bounds supplied in the type; no unchecked accessor | `length_toList`, `getElem_toList` | Size, MSB/high-byte access and out-of-bounds optional lookup guards |
| Same byte-value model; public interface | `Bytes.push : Bytes → UInt8 → Bytes`; `append : Bytes → Bytes → Bytes` (`Append Bytes`) | Append one byte or concatenate sequences; empty operands preserve the other sequence | No primitive rejection; host allocation limits remain open | `toList_push`, `size_push`, `toList_append`, `size_append` | Packed push/append guards and model-only callers |
| Same byte-value model; public interface | `Bytes.extract : Bytes → (start stop : Nat) → Bytes` | Unpadded window, clipped to source size; empty for unavailable or reversed windows | None in pure byte semantics | `toList_extract`, `size_extract` | Partial/absent slice guards; public model caller |
| Lean packed builder; not a separate EELS callable | `Bytes.generate : Nat → (Nat → UInt8) → Bytes` | Exactly `n` bytes from function values at indices `0…n−1`; result indices only | None in the pure model; host allocation limits remain open | `toList_generate`, `size_generate`, `getElem_generate` | Empty/nonzero packed generation; generic model/size callers |
| Lean packed observer; not a separate EELS callable | `Bytes.foldl : (α → UInt8 → α) → α → Bytes → α` | Left fold over the complete byte sequence; no intermediate list in executable code | No additional primitive failure | `foldl_eq` | Big-endian Horner fold guard; generic model-only caller |
| Lean packed observer; not a separate EELS callable | `Bytes.foldr : (UInt8 → α → α) → α → Bytes → α` | Right fold over every byte; decreasing packed indices, without an intermediate list | No additional primitive failure | `foldr_eq` | Little-endian guards and public model-only caller |
| `utils/byte.py:18,37` (`left_pad_zero_bytes`) | `Bytes.leftPadZero : Bytes → Nat → Bytes` | Every sequence and natural width; prepend `n - b.size` zero bytes, retain oversize input, size `max b.size n` | None in the pure value model; source host size/allocation faults remain open as above; consumers own D14/B14 mapping | `toList_leftPadZero`, `size_leftPadZero`, `leftPadZero_of_le`, `leftPadZero_idempotent`, `getElem?_toList_leftPadZero` | `BytesGuards.lean`: empty, zero, equal/short/long target, 21-byte input to 20, idempotence, prefix bytes; actual pinned helper differential |
| `utils/byte.py:40,59` (`right_pad_zero_bytes`) | `Bytes.rightPadZero : Bytes → Nat → Bytes` | Every sequence and natural width; append `n - b.size` zero bytes, retain oversize input, size `max b.size n` | As left padding; no state effects | `toList_rightPadZero`, `size_rightPadZero`, `rightPadZero_of_le`, `rightPadZero_idempotent`, `getElem?_toList_rightPadZero`, `getElem_rightPadZero` | `BytesGuards.lean`: empty, zero, equal/short/long target, retained 21-byte input, suffix bytes; public-law callers; actual pinned helper differential |
| Helper model of `forks/amsterdam/vm/memory.py:63,82–83` (`buffer_read`); consumed by `vm/instructions/environment.py:177,239` | `Bytes.extractPadded : Bytes → (start len : Nat) → Bytes` (public Base helper) | Every finite sequence/natural start/length; exactly `len` bytes, source byte at `start+i` when available and zero otherwise | None in the pure model; source helper has U256 start/length, so differential correspondence uses that domain. Source host padding failures remain open. No memory expansion, gas, stack or PC effect claimed; those belong to VM owners | `size_extractPadded`, `getElem_extractPadded`, `toList_extractPadded`, `toList_extractPadded_window`, `extractPadded_zero`, `toList_extractPadded_of_size_le`, `extractPadded_eq_rightPadZero_extract`, `extractPadded_rightPadZero` | `BytesGuards.lean`: full/partial/absent windows, zero length, offsets `2^256−1` and `2^4096`; actual pinned `buffer_read` differential; `BytesCallerProofs.lean`: public model/zero/read-extension callers |

`memory_read_bytes` at `forks/amsterdam/vm/memory.py:39,60` is an **unpadded**
slice, so it agrees with this helper only on in-bounds windows; no broad source
refinement to that function is claimed. Source ownership of `memory.py` and the
calldata instruction handlers remains with their VM components. This row specifies
the Base helper model used by those consumers, not a second instruction/memory
implementation. Further `buffer_read` consumers are code/external-code copying
(`vm/instructions/environment.py:300,404`), PUSH/immediate stack instructions
(`vm/instructions/stack.py:74,233,265,301`) and precompiles including
`modexp.py:32–65`, `ecrecover.py:43–47`, `alt_bn128.py:63–224`,
`p256verify.py:50–58` and `bls12_381/__init__.py:421` (paths beneath
`forks/amsterdam/vm/precompiled_contracts/`). Their instruction effects and failure
mapping remain with `EthVmInstructions`/`EthPrecompiles`; the public Base helper
does not duplicate EthVmCore's memory ownership.

Padding builds missing zeros by recursively doubling packed halves and appending
one zero for an odd length. Its ordinary list-model theorem proves the exact
replicated-zero sequence; the measure decreases as `n / 2 < n`. This uses
geometrically sized packed copies, without a boxed array or a per-byte `Nat` loop.
Append returns the other operand when either operand is empty, avoiding a copy.
Already sufficient padding inputs are returned unchanged. The bounded extra
copying and peak-memory tradeoff are recorded under D18 in DEBT-BYTES-ZEROS.

Padded reads first compare `start` with source size in `Nat`. For an available
window they copy only `min len (b.size - start)` bytes, with both slice endpoints
within the source, then right-pad to `len`; an unavailable window goes directly
to the zero builder. The ordinary equation
`extractPadded_eq_rightPadZero_extract` relates this implementation to the legible
unpadded-window-plus-padding model. Huge unavailable offsets are not traversed or
narrowed to machine indices. Packed result/copy work is O(len) bytes; natural-number
costs depend on index bit length. `generate` separately uses a preallocated packed
push loop, with a list-range model theorem. `foldl` and `foldr` visit packed bytes
in forward and reverse order respectively, with ordinary list-fold model theorems.
Executable builders/folds do not materialize the list observer. The compiled
`bytes-native-tests` CI target checks native operations
against finite list models, including huge slice offsets and clipped endpoints;
ordinary model theorems prove the Lean equations, while `#guard` supplies evaluated
regression tests. The standalone executable adds end-to-end compiled coverage.
These structural bounds and regressions do not discharge full C1–C4 target
measurements.

Regression evidence is in `STFSpec/Conformance/Base/BytesGuards.lean`,
`BytesCallerProofs.lean` and `bytes_differential.py`. The driver uses
`scripts/differential.py` for the validated reference environment, CLI, evidence
output and provenance; its invocation, seed and observed case counts live there.
It invokes unchanged pinned padding helpers and `buffer_read` on boundary/random
sequences, target sizes, in-/out-of-bounds windows and huge U256 offsets. It checks
padding parameters of types `int`/`Uint`/`U256`, compares in-bounds
`memory_read_bytes`, and verifies its out-of-bounds unpadded distinction.
These comparisons leave host-resource policy, opcode effects, guest executions
and the remaining byte/conversion API open (§10).

### Implemented Taylor exponential

`STFSpec/Base/TaylorExponential.lean` supplies the existing positive-denominator
operation in namespace `STFSpec.Base`. It is one legible source-order reference
loop with ordinary private totality/equation proofs; every helper remains private.
Inputs and intermediates are unbounded naturals, matching the locked `Uint`
domain. The reference takes the three arithmetic inputs and a local positive
denominator proof.

| Source at the pin | Lean declaration and public type | Domain / observation / effects / failures | Ordinary public laws | Regression evidence |
|---|---|---|---|---|
| `utils/numeric.py:177–216` | `taylorExponential (factor numerator denominator : Nat) (h : 0 < denominator) : Nat` | Every natural factor/numerator and positive denominator; initial `(i,a,out)=(1,factor*denominator,0)`, add positive `a`, then `a := a*numerator/(denominator*i)`, increment `i`, stop at zero and return `out/denominator`. Retain every floor; pure immutable inputs, no failure in this typed domain. Source denominator-zero exceptions are outside it | `taylorExponential_zero_factor`, `taylorExponential_zero_numerator`; totality is discharged by the private lexicographic descent in §7 | `TaylorExponentialGuards.lean`: 28 complete literal results; `TaylorExponentialCallerProofs.lean`: 11 ordinary public-only clients; interpreted/native/source full-frame comparison below |

`STFSpec.Base.taylorExponentialCapped` adds a caller-supplied natural cap with the
same arithmetic input domain. `taylorExponentialCapped_eq` gives precisely the
minimum of that cap and the exact reference result. Its focused facade client
checks the general equation, threshold equality, zero cases and a large numerator
that reaches the cap.

The zero-factor law returns 0 for arbitrary numerator and positive denominator.
The zero-numerator law returns the complete arbitrary factor, independent of the
positive denominator. Private downstream clients derive cross-denominator
agreement, factor injectivity in the zero-numerator slice and nested full-result
composition, without unfolding the operation. A private owning-module four-step
ordinary proof gives `taylorExponential 1 2 1 = 6`; the unfloored rational prefix 7
is a different value. Initial accumulated terms can grow, so global accumulated
descent would be false.

The fixed 28-input schedule includes zeros, intermediate flooring, early growth,
large factors/intermediates beyond fixed word widths, a 257-bit denominator and
the pinned 11684671 denominator's below/equal/above boundaries.
`scripts/TaylorExponentialNativeTests.lean` emits complete observations through
only the public operation in interpreted and native modes. The committed strict
reader `STFSpec/Conformance/Base/taylor_exponential_differential.py` checks every
input/result/unchanged after-input, domain and class against handwritten literals.
It has no source mode: it neither loads EELS nor produces or authenticates source
frames. Its `--compare` mode consumes externally supplied source frames and a
caller-authenticated binding digest; checking syntax and matching the frame's
digest does not authenticate the original source/runtime environment.

Recorded external evidence dated 2026-10-19 contains 28 direct calls to the
unchanged pinned original on actual `Uint` arguments (original002, 16:55:20–21 UTC).
Those complete results agree with the handwritten literals and the corresponding
interpreted/native streams. This is retained evidence, not a source campaign
reproduced by the committed reader. Reusing it requires authenticating the packet,
pin/dependency/runtime captures and before/after bindings separately. No expected
recurrence, source repricing or original replay supplies those recorded answers.

From the repository root, reproduce the committed target checks with:

```sh
lake build taylor-exponential-native-tests --wfail
lake exe check-decls TaylorExponentialNativeTests
lake env lean --run scripts/TaylorExponentialNativeTests.lean > /tmp/taylor-id.jsonl
lake exe taylor-exponential-native-tests > /tmp/taylor-native.jsonl
uv run --no-project --python 3.12 python -B STFSpec/Conformance/Base/taylor_exponential_differential.py \
  --check-target /tmp/taylor-id.jsonl
uv run --no-project --python 3.12 python -B STFSpec/Conformance/Base/taylor_exponential_differential.py \
  --check-target /tmp/taylor-native.jsonl
cmp /tmp/taylor-id.jsonl /tmp/taylor-native.jsonl
```

The normal and `-O` parser campaigns use `--self-test --self-test-output` with a
fresh directory per run. Each exercises 122 literal parser cases and 122 actual
public CLI invocations: four accepted LF/CRLF fixtures and 118 rejected
malformed/value/type/field/order/binding cases. Raw-byte ingestion accepts uniform
LF or uniform CRLF, rejecting mixed/bare/malformed CR and missing final terminators.
Duplicate keys, booleans/floats, missing/extra fields and narrowed large values are
rejected. Source coupling remains a separate check against authenticated external
frames. This bounded evidence supplies no EEST/guest result, general source-caller
reachability, practical large-input stack/cycle bound or DISC-002 resolution.

### Implemented variable-length Bytes order (Q54)

EthBase owns the following provider declarations on the existing private packed
`Bytes`, implemented in `STFSpec/Base/BytesOrder.lean`. The functional model
and public laws are **discharged**; each row is pure and total on its stated
domain, with no query, state effect or failure channel.

| Source / support authority | Public declaration / domain | Observation / ordinary law / status | Validation |
|---|---|---|---|
| Locked `ethereum-types` 0.4.1 `bytes.py:165,16` (builtin/inherited content order); Q54 | `Bytes.compareReference : Bytes → Bytes → Ordering`; every finite pair | `Ord.compare a.toList b.toList`, using unsigned UInt8 lexical order and proper-prefix order; model **discharged** | `BytesOrderGuards.lean`: empty/equal/prefix, leading zeros, all 65,536 unsigned singleton pairs, early/late differences and 4096-byte shared prefixes; authenticated unchanged source byte comparisons |
| Q54; D25 executable/reference seam | `Bytes.compare : Bytes → Bytes → Ordering`; same full domain | Direct bounded packed access, beside the legible List reference; `Bytes.compare_eq_reference` for every pair; **discharged** | Ordinary all-input proof; evaluated guards and `BytesNativeTests.lean` complete compiled/model results; private scanner/bounded helper declaration audit |
| Q54; existing actual Bytes equality | `Ord Bytes`, `Std.TransOrd Bytes`, `Std.LawfulEqOrd Bytes` | Instance comparison is `Bytes.compare`; `Bytes.compare_toList` and `Bytes.compare_eq_eq_iff`; **discharged** | `BytesOrderCallerProofs.lean`: named symbolic public-only clients for every new law, lawful order, equal-content reconstruction and public Std map insert/overwrite/different-key behavior |
| Q54; existing packed export and Lean core list observation | `Bytes.toByteArray_toList (b : Bytes)`; every finite Bytes | `b.toByteArray.toList = b.toList`; **discharged** | Ordinary core ByteArray-toList bridge and named public-only client; evaluated/compiled empty, leading-zero and 4096-byte packed outputs |

The list reference may be unfolded locally; consumers use these public equations,
existing inverse/export and extensionality laws, never private storage or scanner
equations. Existing `Bytes.toList_toByteArray` observes the data-array list; the
new `toByteArray_toList` law connects the core ByteArray `toList` API exactly.
Existing DecidableEq remains actual byte-content equality. No additional container,
raw ByteArray order, new BEq, LT/LE, Hashable, coercion or replacement DecidableEq
is authorized. Fixed-width/domain orders retain their existing boundaries.

Validation must distinguish `[0] < [0,0]`, `[0,1] < [1]`, and `[255] > [0,0]`.
Locked `ethereum-rlp` 0.1.6 `rlp.py:66–108` and pinned EELS
`forks/amsterdam/fork.py:1038–1042,1077–1084,1106–1111` supply actual RLP ordinal
byte keys: zero encodes as `[128]`, greater than one's `[1]` in byte order.
Those observations do not supply transaction/receipt/withdrawal value encoders,
schema or root agreement. The scan is structurally bounded by the shorter size
and stops at the first mismatch; it constructs no list or byte buffer. Natural-index work depends on
index bit length. Fresh source observations compare complete results for 3254 byte
pairs and 1028 actual RLP ordinal keys, including inherited fixed-byte alias
equality. These finite regressions and the ordinary model proofs supply no cost
measurement. Correctness-gated comparator measurements must include conversions
and allocation evidence; actual ordered-map construction, preparation,
root composition, retention, replacement and C1–C4 costs remain open. Reassess the
implementation under D18/D25 when consumer measurements show a material limitation.

### Implemented fixed bytes and domain keys

`STFSpec/Base/FixedBytes.lean` implements the following API in `STFSpec.Base`.
The listed declarations and laws are implemented for every natural width, including zero.
`FixedBytes n`, `Address` and `Hash32` have private BitVec representations and distinct
types. Byte contents, rather than those type distinctions, model EELS cross-type byte
equality. Checked source constructors accept a `Bytes` input; other Python constructor
parameter forms are outside this typed interface. The total numeric constructors below
are Lean model adapters (D25), not additional Python constructor forms. Values are
immutable and have no state effects.
Every `none` is an exact-length `ValueError` at `ethereum_types/bytes.py:29–37`;
its first consuming handler/outcome belongs to the consumer under D14/B14.
No primitive fault constructor or global X1 classification is added.

| Source at the pin (dependency: `ethereum-types` 0.4.1) | Lean declaration and public type | Domain / success observation / ordered failures | Public laws | Regression evidence |
|---|---|---|---|---|
| `ethereum_types/bytes.py:16,29` (`FixedBytes`) | `structure FixedBytes (n : Nat)` | All natural widths; model is exactly `n` bytes, including empty at `n=0` | `size_toBytes`, `toNat_lt`, `toBytes_inj`, `toNat_inj` | `FixedBytesGuards.lean`: zero, one, two and all specified alias widths; `FixedBytesCallerProofs.lean`: generic all-width clients; private storage/coercion rejection guards |
| `ethereum_types/bytes.py:29` (`FixedBytes.__new__`) | `FixedBytes.ofBytes? : Bytes → Option (FixedBytes n)` | Check `b.size=n` before any value decoding. Success retains all bytes; wrong length fails even for all-zero input | `ofBytes?_eq_some_iff`, `ofBytes?_eq_none_iff`, `ofBytes?_toBytes` | Exact/short/long lengths, leading zeros, width zero, wrong-length input at width `2^4096`; actual dependency constructors |
| Lean numeric model adapter (D25) | `FixedBytes.ofNat : Nat → FixedBytes n` | All natural values and widths; big-endian value reduced modulo `2^(8*n)`, including zero width | `toNat_ofNat`, `toNat_ofNat_of_lt`, `ofNat_toNat`, `toBytes_ofNat` | Integer conversion guards and generic public-law callers |
| Lean little-endian model adapter (D25) | `FixedBytes.ofLeNat : Nat → FixedBytes n` | All natural values and widths; byte i is the low byte of `v >>> (8*i)`; zero width is empty | `toBytes_ofLeNat`, `toBytes_ofLeNat_eq_reverse` | Fixed little-endian guards and public-law callers |
| `ethereum_types/bytes.py:16` (inherited bytes content) | `FixedBytes.toBytes : FixedBytes n → Bytes` | Exact big-endian bytes; no trimming, padding or truncation | `size_toBytes`, `toBytes_inj`, `ofBytes?_toBytes`, `ofBytes?_eq_some_iff` | All-zero/all-255/indexed patterns and leading-zero markers |
| `ethereum_types/bytes.py:16` (positional model of content; Lean observer) | `FixedBytes.toNat : FixedBytes n → Nat` | Big-endian radix-256 fold; result below `2^(8*n)` | `toNat_eq_fold`, `toNat_lt`, `toNat_inj` | MSB/LSB markers, `01 00` versus `00 ff`, big-endian model differential |
| `ethereum_types/bytes.py:16` (inherited bytes comparison) | `Ord (FixedBytes n)`, `DecidableEq (FixedBytes n)` | Numeric big-endian order equals lexical bytes; comparison equality is actual equality | `compare_toNat`, `compare_toBytes`; `ReflOrd`, `OrientedOrd`, `TransOrd`, `LawfulEqOrd` | Equal/reversed/mixed byte patterns; boundary and random lexical differential |
| EELS `state.py:27` (`Address = Bytes20`) | `structure Address` | Distinct type; 20-byte content model | `Address.size_toBytes`, `toNat_lt`, `toBytes_inj`, `toNat_inj` | Domain guards and public-law clients |
| EELS `state.py:27`; `ethereum_types/bytes.py:29` | `Address.ofBytes? : Bytes → Option Address` | Exact size 20 before decoding; mismatch returns `none` | `Address.ofBytes?_eq_some_iff`, `ofBytes?_eq_none_iff`, `ofBytes?_toBytes` | 19/20/21 bytes, including all zeros |
| Lean numeric model adapter (D25) | `Address.ofNat : Nat → Address` | All natural values; retain the low 160 bits | `Address.toNat_ofNat`, `toNat_ofNat_of_lt`, `ofNat_toNat` | Masked-address guards and public-law callers |
| EELS `state.py:27`; `ethereum_types/bytes.py:16` | `Address.toBytes : Address → Bytes` | Preserve exactly 20 bytes | `Address.size_toBytes`, `toBytes_inj`, `ofBytes?_toBytes` | Indexed, all-zero and all-255 contents |
| EELS `state.py:27` (Lean observer of byte content) | `Address.toNat : Address → Nat` | Big-endian fold below `2^160` | `Address.toNat_eq_fold`, `toNat_lt`, `toNat_inj` | Zero/one/max and model differential |
| EELS `state.py:27`; `forks/amsterdam/block_access_lists.py:685`; `ethereum_types/bytes.py:16` | `Ord Address`, `DecidableEq Address` | Lexical byte order and actual equality | `Address.compare_toNat`, `compare_toBytes`; lawful order instances | Address lexical matrix; pair clients |
| EELS `crypto/hash.py:19` (`Hash32 = Bytes32`) | `structure Hash32` | Distinct type only; 32-byte content model | `Hash32.size_toBytes`, `toNat_lt`, `toBytes_inj`, `toNat_inj` | Domain guards and clients |
| EELS `crypto/hash.py:19`; `ethereum_types/bytes.py:29` | `Hash32.ofBytes? : Bytes → Option Hash32` | Exact size 32 before decoding; mismatch returns `none` | `Hash32.ofBytes?_eq_some_iff`, `ofBytes?_eq_none_iff`, `ofBytes?_toBytes` | 31/32/33 bytes, including all zeros |
| EELS `crypto/hash.py:19`; `ethereum_types/bytes.py:16` | `Hash32.toBytes : Hash32 → Bytes` | Preserve exactly 32 bytes | `Hash32.size_toBytes`, `toBytes_inj`, `ofBytes?_toBytes` | Indexed, all-zero and all-255 contents |
| EELS `crypto/hash.py:19` (Lean observer of byte content) | `Hash32.toNat : Hash32 → Nat` | Big-endian fold below `2^256` | `Hash32.toNat_eq_fold`, `toNat_lt`, `toNat_inj` | Zero/one/max and model differential |
| EELS `crypto/hash.py:19`; `ethereum_types/bytes.py:16` | `Ord Hash32`, `DecidableEq Hash32` | Lexical byte order and actual equality | `Hash32.compare_toNat`, `compare_toBytes`; lawful order instances | Hash lexical matrix and clients |
| EELS `crypto/hash.py:19`; D2 type adapter | `Hash32.toBytes32 : Hash32 → Bytes32` | Forget only the domain distinction | `toBytes32_ofBytes32`, `ofBytes32_toBytes32`, `toBytes_toBytes32`, `toNat_toBytes32` | Cross-type byte equality, inverse/content clients and differential |
| EELS `crypto/hash.py:19`; D2 type adapter | `Hash32.ofBytes32 : Bytes32 → Hash32` | Introduce only the domain distinction | `ofBytes32_toBytes32`, `toBytes32_ofBytes32`, `toBytes_ofBytes32`, `toNat_ofBytes32` | Inverse/content clients and differential |
| `ethereum_types/bytes.py:85` (`Bytes8`) | `abbrev Bytes8 := FixedBytes 8` | Exact 8 bytes | Generic fixed-byte laws | Alias elaboration and exact/short/long width guards |
| `ethereum_types/bytes.py:109` (`Bytes32`) | `abbrev Bytes32 := FixedBytes 32` | Exact 32 bytes; distinct from Hash32 | Generic fixed-byte laws; Hash32 adapters | Alias elaboration, domain conversion and width guards |
| `ethereum_types/bytes.py:121` (`Bytes48`) | `abbrev Bytes48 := FixedBytes 48` | Exact 48 bytes | Generic fixed-byte laws | Alias elaboration and width guards |
| `ethereum_types/bytes.py:130` (`Bytes64`) | `abbrev Bytes64 := FixedBytes 64` | Exact 64 bytes | Generic fixed-byte laws | Alias elaboration and width guards |
| `ethereum_types/bytes.py:142` (`Bytes96`) | `abbrev Bytes96 := FixedBytes 96` | Exact 96 bytes | Generic fixed-byte laws | Alias elaboration and width guards |
| EELS `forks/amsterdam/fork_types.py:34`; `ethereum_types/bytes.py:154` | `abbrev Bloom := FixedBytes 256` | Exact 256 bytes | Generic fixed-byte laws | Alias elaboration and width guards |
| EELS `crypto/hash.py:20` | `abbrev Hash64 := FixedBytes 64` | Same byte type as Bytes64 | Generic fixed-byte laws | Alias/content guard; actual source alias assertion |
| EELS `state.py:28` | `abbrev Root := Hash32` | Same hash domain | Hash32 laws | Alias elaboration and source assertion |
| EELS `forks/amsterdam/fork_types.py:32` | `abbrev VersionedHash := Hash32` | Same hash domain | Hash32 laws | Alias elaboration and source assertion |
| F19; `EthState` §5 ordered transient-storage keys | `Ord (Address × Bytes32)` | Lexical address first, then slot; address comparison dominates | `compare_address_slot_eq_then`, `compare_address_slot_toBytes`; Lean-supplied `TransOrd` and `LawfulEqOrd` | Reversed-slot/address cases, equal-address slot cases, pair equality/transitivity clients and actual Python tuple differential |

The private positional references decode a head byte times `256^tailLength`
and encode quotient/remainder digits at each position. The executable decoder
folds directly over packed bytes; the encoder selects each big-endian digit by
shifting and writes it directly into packed storage. Ordinary equality theorems
connect both paths to the legible references. Neither conversion allocates an
intermediate byte list. Inverse/range and equal-width lexical-order proofs include
width zero. Growing generic widths still incur bignum work; representation and
composition cost gates remain open under D2/C1–C4. The compiled
`bytes-native-tests` gate exercises conversion correctness, not guest performance.

The pair law implements F19's ordered-key contract, including `EthState`'s
transient-storage map. Its differential compares Python tuples; it executes no
BAL pair sort. At the pin, BAL `block_access_lists.py:671,672` sorts `U256` slots,
while `:685` sorts addresses alone. The conversion rows below provide the
Bytes32-to-U256 value bridge. Applying its observer equations to actual BAL slot sorting remains a consumer obligation
owned by `EthBlock`.

Regression evidence is in `STFSpec/Conformance/Base/FixedBytesGuards.lean`,
`FixedBytesCallerProofs.lean` and `fixed_bytes_differential.py`, including generic
width-zero and lawful lexical pair clients. The driver reuses
`scripts/differential.py` and owns its invocation, seed and observed case counts.
It loads actual EELS aliases and calls unchanged dependency constructors and
inherited Python byte ordering; the numeric observer is checked against the
explicit big-endian `int.from_bytes` model. Coverage includes widths
0/1/4/8/20/32/48/64/96/256, exact/short/long and zero-length construction,
boundary/indexed/random contents, domain conversion, cross-type content equality
and address/slot tuple order. Generated evidence is executed outside both
repositories and remains uncommitted. The following rows specify integer
endian/minimal encodings, masked addresses and primitive records. Protocol hashing and consumer BAL sorting remain separate work (§10).

### Implemented Hash32 table support

Q51's nonprotocol table-support provider lives in `STFSpec/Base/FixedBytes.lean`.
It uses the complete public `Hash32.toNat` observer and processes exactly 32
big-endian digits, including leading zeros. For `i = 0,…,31`,
`byte_i = UInt8.ofNat (x.toNat >>> (8 * (31 - i)))`; begin with
`14695981039346656037 : UInt64` and take
`(acc xor byte_i.toUInt64) * 1099511628211`, wrapping modulo `2^64`.
The executable extracts four 64-bit words from the numeric observer, from most
significant to least significant, then processes the eight bytes of each word in
big-endian order. The equality proof identifies each word's bytes with its
consecutive eight positions in the reference and composes the four folds. The
reference's numeric digit model may be unfolded. Callers use public observer and
equality laws for Hash32.

| Source / support authority | Lean declaration and public type | Domain / effects / failures | Public law / status | Regression evidence |
|---|---|---|---|---|
| Q51; nonprotocol Lean support, no EELS hash counterpart | `Hash32.tableHashReference : Hash32 → UInt64` | All Hash32 values; exact 32-digit model above; no state/oracle effect or failure channel | Functional model **discharged** | `Hash32TableGuards.lean`; independent Python arithmetic in `STFSpec/Conformance/Base/hash32_table_support.py` |
| Q51; D25 executable/model seam | `Hash32.tableHash : Hash32 → UInt64` | All Hash32 values. Four 64-bit words supply all 32 digit positions without allocating an intermediate byte list or buffer. | `Hash32.tableHash_eq_reference (x : Hash32) : tableHash x = tableHashReference x`; **discharged** | Zero/all-255, every bit and byte position, leading-zero/indexed/random inputs; complete UInt64 comparisons |
| Q51; Std table adapter | `Hashable Hash32`; `hash_eq_reference (x : Hash32) : hash x = tableHashReference x` | Actual equality retained; no additional BEq, seed, dependency or rejection | Generic `LawfulBEq`, `EquivBEq`, `LawfulHashable`; functional compatibility **discharged** | `Hash32TableCallerProofs.lean`: model, numeric/byte congruence and public Std insertion/overwrite/different-key/equal-observer clients; guards synthesize Q84 Address/Bytes32 support and reject unapproved widths |

The actual Hash32 instance supplies the prerequisites of public Std map laws.
Distinct keys retain independent lookups even when support hashes or buckets
collide; equal keys overwrite with the latest value. These facts require no
cryptographic or distribution premise. Root and VersionedHash inherit this
instance as Hash32 aliases. NodeDB construction/authenticity remains EthCommit's
obligation: support hashing supplies no Keccak query or authentication proof.

Run the manual whole-value driver after building the core:

```sh
uv run --no-project --python 3.12 python STFSpec/Conformance/Base/hash32_table_support.py --output /tmp/hash32-table-evidence
```

It retains complete current-source and compiled observations with independent
Python comparisons. The cases cover zero/all-255 values, every bit and byte
position, indexed and seeded random keys, equal-modulo and reconstructed keys,
large maps, overwrites, misses, sizes, sibling versions and retained-parent checks.
The emitted evidence summary owns the observation counts. These are functional
regressions; they do not establish physical release or recommend HashMap for
revertible snapshots. Public lookup laws apply regardless of support-hash or
bucket collisions; the driver does not depend on an internal bucket layout.

The word fold extracts the bytes within each word with `UInt64` shifts. It
shifts the complete Nat observer four times, where the position fold shifted it
32 times, so Nat shifts can still allocate. An out-of-tree standalone
comparison measured 5.4 µs per call for the earlier callback form and 4.0 µs
per call for the position fold after validating 4,098 whole values.

An out-of-tree native comparison of the position fold and the four-word fold
checked every binding and bucket occupancy array on 896 authenticated NodeDB
witnesses with 15,812 preimages. With the protocol keys prepared before timing,
eight paired samples of 16 corpus repetitions gave median construction times of
1.988 s for the position fold and 0.510 s for the four-word fold. The median
paired ratio was 3.92. These times describe construction and release of the
measured small tables. The repository does not commit these comparisons.
Actual NodeDB construction, adversarial-distribution and allocation
measurements remain open (§10), as do the broader C1–C4, D2 fixed-byte
representation and end-to-end comparisons in ARCHITECTURE §5.0.

### Implemented observation-key table support (Q84)

`STFSpec/Base/FixedBytes.lean` supplies exactly these ten additive public declarations.
For Address let `w = 20` and use `Address.toNat`; for Bytes32 let `w = 32` and
use `FixedBytes.toNat`. Enumerate `i = 0,…,w−1`, including all leading zeros, with
`byte_i = UInt8.ofNat (x.toNat >>> (8 * (w - 1 - i)))`. The List-range/map/left-fold
reference starts at `14695981039346656037 : UInt64` and steps by
`(acc xor byte_i.toUInt64) * 1099511628211`, modulo `2^64` after each step.
There is no EELS numeric hash counterpart: Q84 owns this nonprotocol support.
All existing values are admitted, with no state/query effect, failure or extra premise.

| Support authority | Public declaration and type | Model / law / status | Regression evidence |
|---|---|---|---|
| Q84; no EELS operation | `Address.tableHashReference : Address → UInt64` | Complete 20-digit model above; **discharged** | `ObservationHashGuards.lean`: complete independent literals |
| Q84; D25 | `Address.tableHash : Address → UInt64` | Structural 20-step streaming; no intermediate byte list/buffer; **discharged** | Same guards: 19 literal whole-UInt64 vectors (interpreted `#guard`) |
| Q84; D21 | `Address.tableHash_eq_reference (x : Address) : Address.tableHash x = Address.tableHashReference x` | Ordinary all-input equality; **discharged** | `ObservationHashCallerProofs.lean`: private public-facade client |
| Q84; canonical Std dictionary | `Address.instHashable : Hashable Address` with `hash := Address.tableHash` | Existing actual equality retained; **discharged** | Canonical identity, lawful classes and actual Std clients |
| Q84 | `Address.hash_eq_reference (x : Address) : hash x = Address.tableHashReference x` | Ordinary canonical-hash model equation; **discharged** | Private model/numeric/byte reconstruction clients |
| Q84; no EELS operation | `Bytes32.tableHashReference : Bytes32 → UInt64` | Complete 32-digit model above; **discharged** | `ObservationHashGuards.lean`: complete independent literals |
| Q84; D25 | `Bytes32.tableHash : Bytes32 → UInt64` | Structural 32-step streaming; no intermediate byte list/buffer; **discharged** | Same guards: 19 literal whole-UInt64 vectors (interpreted `#guard`) |
| Q84; D21 | `Bytes32.tableHash_eq_reference (x : Bytes32) : Bytes32.tableHash x = Bytes32.tableHashReference x` | Ordinary all-input equality; **discharged** | `ObservationHashCallerProofs.lean`: private public-facade client |
| Q84; canonical Std dictionary | `Bytes32.instHashable : Hashable Bytes32` with `hash := Bytes32.tableHash` | Covers FixedBytes 32 and definitionally equal aliases; **discharged** | Alias identity, lawful classes and actual Std clients |
| Q84 | `Bytes32.hash_eq_reference (x : Bytes32) : hash x = Bytes32.tableHashReference x` | Ordinary canonical-hash model equation; **discharged** | Private model/numeric/byte reconstruction clients |

Private digit/step/fold helpers and their ordinary structural proof add no public
width, seed or general-Nat API. Hash32's public API and model are preserved; its
private loop is now shared with Address/Bytes32. No new equality, order, pair-hash,
coercion, default, dependency or protocol-hash interface is added. Nominal Address
supplies no FixedBytes 20 instance; all other widths and variable-width support
remain absent. Both guard suites preserve that boundary. Existing DecidableEq and
generic LawfulBEq/EquivBEq/LawfulHashable supply compatibility with actual equality,
without a distinct-hash assumption.

The private public-Base-facade clients consume each ordinary execution/model and
canonical-hash law, complete numeric/byte injectivity and reconstruction. Public
Std clients cover member/insert/union/duplicate and unequal-key preservation plus
complete lookup/overwrite equations for Address, Address × Bytes32 and
Address × Hash32; evaluated guards vary each pair component independently.
In tree, 19 literal vectors per type compare entire executable/reference/actual
UInt64 results for zero, max, selected bit positions, high words, leading zeros and
indexed/reversed inputs as interpreted `#guard`s; their values were computed with
independent integer arithmetic. The wider every-bit/byte, seeded-random and
compiled-mode comparisons are out of tree: nothing for them is committed, so they
cannot be reproduced from this repository.
No EELS runtime oracle is needed for this support model.

State §5 uses these canonical dictionaries for its supplied raw TxObs and
supplied BlockState raw Std fields; State §3 owns the bounded carrier status. The
dictionary is part of the Std type. Same-name/model replacement after
recompilation is intended to preserve public-law consumer proof source; old binary
reuse is not promised. Concurrently different dictionaries require explicit
identity, transport or rehashing; scope alone does not identify them. Clients never
unfold private fixed-byte storage or Std buckets. Streaming permits Nat shifts,
captured callbacks and UInt64 boxing to allocate. Actual distributions,
construction, duplicates/resizing, ownership/retention, replacement and C1–C4 costs
remain open; these functional results supply no benchmark, security or lifecycle
theorem.

### Integer byte conversions

`STFSpec/Base/IntegerBytes.lean` implements the following operations under
namespaces `STFSpec.Base.Uint`, `U256`, `U64` and `Address`.
All operations are pure, total and have no state effects. Inputs are typed natural
numbers, words or immutable bytes; negative Python integers and other Python
object types are outside these domains. The rows correspond to locked
`ethereum-types` 0.4.1 and the pinned EELS address helper. `toBeBytes` is the minimal
big-endian family, while suffixes `32` and `8` denote exact-size output. The
`ofBeBytes32` input type already guarantees the fixed-width source length check.

`FixedUnsigned.from_be_bytes` and `from_le_bytes` check the byte length before
numeric interpretation, rejecting an over-width string even when every byte is
zero. Accepted strings may be empty or have leading zero bytes. Their positional
value fits the word width, so the subsequent checked Python constructor cannot
raise `OverflowError`. `Uint` decoding accepts every byte length; fixed-32 output
checks its complete value before encoding. Each checked primitive returns `none`
for its stated failure, leaving the named fault and first consuming handler to
its consumer under D14/B14. These rows do not close global X1 or guest outcomes.

| Source at the pin | Lean declaration and public type | Domain and success observation / ordered guards | Ordered failures | Public laws | Regression evidence |
|---|---|---|---|---|---|
| `ethereum_types/numeric.py:523–528` | `Uint.ofBeBytes : Bytes → Nat` | Big-endian radix-256 positional value; leading zeros accepted | None | `Uint.ofBeBytes_eq_fold`, `Uint.ofBeBytes_lt` | empty, 33 zeros, 65-byte leading zeros, 512-byte inputs |
| `ethereum_types/numeric.py:531–536` | `Uint.ofLeBytes : Bytes → Nat` | Big-endian value of reversed bytes; leading zeros accepted | None | `Uint.ofLeBytes_eq_reverse`, `Uint.ofLeBytes_lt` | asymmetric [1,0]/[0,1], 512-byte inputs |
| `ethereum_types/numeric.py:477–484` | `Uint.toBeBytes : Nat → Bytes` | Minimal big-endian; zero ↦ empty; size ≤ k iff value < 2^(8k) | None; no width bound | `Uint.ofBeBytes_toBeBytes`, `Uint.size_toBeBytes_le_iff`, `Uint.toBeBytes_eq_empty_iff`, `Uint.toList_toBeBytes_head_ne_zero`, `Uint.toBeBytes_eq_reference` | 0/255/256, above 2^256, 4097-bit values |
| `ethereum_types/numeric.py:424–429` | `Uint.toBeBytes32? : Nat → Option Bytes32` | Exactly 32 bytes with complete input value | OverflowError ↦ none iff n ≥ 2^256; checked before output | `Uint.toBeBytes32?_eq_some_iff`, `Uint.toBeBytes32?_eq_none_iff` | 2^256−1 succeeds; 2^256 and 2^4096 reject |
| `ethereum_types/numeric.py:424–429` | `U256.toBeBytes32 : U256 → Bytes32` | Exactly 32 bytes, complete unsigned value | None; typed range discharges source OverflowError | `U256.toNat_toBeBytes32`, `U256.size_toBeBytes32`, `U256.ofBeBytes_toBeBytes32` | zero/max and ascending endian markers |
| `ethereum_types/numeric.py:566–577` | `U256.ofBeBytes32 : Bytes32 → U256` | Complete fixed-byte numeric value | None; type discharges length/range checks | `U256.toNat_ofBeBytes32`, `U256.ofBeBytes32_toBeBytes32`, `U256.toBeBytes32_ofBeBytes32` | fixed zero/max and caller inverse proofs |
| `ethereum_types/numeric.py:566–577` | `U256.ofBeBytes? : Bytes → Option U256` | Complete big-endian value when size ≤ 32 | ValueError ↦ none iff size > 32, before decoding; later numeric overflow proved unreachable | `U256.ofBeBytes?_eq_some_iff`, `U256.ofBeBytes?_eq_none_iff` | empty, [0,1], 32 zeros accepted; 33 zeros rejected |
| `ethereum_types/numeric.py:477–484` | `U256.toBeBytes : U256 → Bytes` | Minimal big-endian, zero ↦ empty, at most 32 bytes | None | `U256.ofBeBytes?_toBeBytes`, `U256.size_toBeBytes_le`, `U256.toList_toBeBytes_head_ne_zero`, `U256.toBeBytes_zero` | 0/255/256/max; every byte-boundary differential |
| `ethereum_types/numeric.py:495–500` | `U256.toLeBytes32 : U256 → Bytes32` | Exactly 32 bytes; reverse of big-endian output | None; typed range discharges source OverflowError | `U256.toBytes_toLeBytes32`, `U256.size_toLeBytes32`, `U256.ofLeBytes_toLeBytes32` | zero/max and asymmetric endian markers |
| `ethereum_types/numeric.py:459–464` | `U64.toBeBytes8 : U64 → Bytes8` | Exactly 8 bytes, complete unsigned value | None; typed range discharges source OverflowError | `U64.toNat_toBeBytes8`, `U64.size_toBeBytes8`, `U64.ofBeBytes?_toBeBytes8` | zero/max and ascending endian markers |
| `ethereum_types/numeric.py:452–457` | `U64.toLeBytes8 : U64 → Bytes8` | Exactly 8 bytes; reverse of big-endian output | None; typed range discharges source OverflowError | `U64.toBytes_toLeBytes8`, `U64.size_toLeBytes8`, `U64.ofLeBytes?_toLeBytes8` | zero/max and asymmetric endian markers |
| `ethereum_types/numeric.py:566–577` | `U64.ofBeBytes? : Bytes → Option U64` | Complete big-endian value when size ≤ 8 | ValueError ↦ none iff size > 8, before decoding; later numeric overflow proved unreachable | `U64.ofBeBytes?_eq_some_iff`, `U64.ofBeBytes?_eq_none_iff` | empty, [0,1], 8 zeros accepted; 9 zeros rejected |
| `ethereum_types/numeric.py:580–591` | `U64.ofLeBytes? : Bytes → Option U64` | Complete little-endian value when size ≤ 8 | ValueError ↦ none iff size > 8, before decoding; later numeric overflow proved unreachable | `U64.ofLeBytes?_eq_some_iff`, `U64.ofLeBytes?_eq_none_iff` | empty, [1,0], 8 zeros accepted; 9 zeros rejected |
| `ethereum_types/numeric.py:477–484` | `U64.toBeBytes : U64 → Bytes` | Minimal big-endian, zero ↦ empty, at most 8 bytes | None | `U64.ofBeBytes?_toBeBytes`, `U64.size_toBeBytes_le`, `U64.toList_toBeBytes_head_ne_zero`, `U64.toBeBytes_zero` | 0/255/256/max; every byte-boundary differential |
| `forks/amsterdam/utils/address.py:24,39` | `Address.ofU256Masked : U256 → Address` | Last 20 fixed-32 bytes; numeric value x.toNat % 2^160 | None; typed U256 input discharges to_be_bytes32 overflow, exact tail length discharges Address construction | `Address.toBytes_ofU256Masked`, `Address.toNat_ofU256Masked` | 2^160/2^160+1, high-bit markers, max |
| Derived fixed-width address/hash conversion | `Address.toBytes_ofNat_toNat (hash : Hash32)` | `(Address.ofNat hash.toNat).toBytes` is exactly `hash.toBytes.toList.drop 12`, including leading zeros; fixed width 20 | None; public numeric and fixed-byte laws | `Address.toBytes_ofNat_toNat` | `STFSpec/Conformance/Codec/AddressCallerProofs.lean` public suffix/padding callers and `AddressGuards.lean` leading-zero cases |
| `forks/amsterdam/vm/instructions/environment.py:52,107,130` | `Address.toU256 : Address → U256` | Word with the complete address numeric value; source `U256.from_be_bytes(address)` | None; address range proves word fits | `Address.toNat_toU256`, `Address.ofU256Masked_toU256`, `Address.toNat_toU256_ofU256Masked` | public caller roundtrip and low-160-bit proofs |

Big- and little-endian decoding use the public packed `Bytes.foldl` and `foldr`,
respectively, with public equations to the corresponding byte-list folds. Neither
decoder materializes a list. Minimal output computes its byte width from `Nat.log2` (zero
uses width zero), then observes `FixedBytes.ofNat` as packed bytes. The public
`Uint.toBeBytesReference` retains the divide-by-256 digit-list implementation;
`Uint.toBeBytes_eq_reference` proves equality on every natural input.

Fixed big-endian output and masked addresses use the providers' numeric model
constructors directly. Fixed little-endian output builds its numeric model by
visiting low-to-high digits, without an intermediate byte buffer; its ordinary
equality theorem relates it to checked construction of packed digits. Observing
that result as bytes is a separate pass. Every byte loop visits only the input or
output width; natural-number arithmetic costs depend on operand bit length.
Fixed-32 overflow and bounded input-length rejection still precede conversion.
No stored fields are available to this file or the caller proofs, and these local
cost properties do not discharge the full C1–C4 target measurements.

The local [benchmark](../../../scripts/FixedEndianBench.lean) retains 200,000 complete
packed outputs from runtime-loaded boundary, asymmetric and seeded inputs. The
measured conversion source is `aa713bb74e39720a4028b47cb6f8c18ada1e44c6`; the
retained benchmark was introduced in `2dc466bfb48a026fe95327fee01011b9fdb7e122`.
On 2026-09-30, Lean 4.34.0, clang 22.1.4 (`-O3`), Linux x86-64 and an Intel Core
Ultra 7 165U, five paired samples gave these construction times. The shared host
was not isolated. Each ratio divides current by direct time within the same pair:

| Output | Current | Direct | Paired current/direct |
|---|---|---|---|
| `U256.toLeBytes32` (517 inputs) | 3,500–8,056 ms | 1,002–1,781 ms | 3.49–5.54× |
| `U64.toLeBytes8` (325 inputs) | 350–793 ms | 125–364 ms | 2.18–2.96× |

Both paths passed full-byte, width and decode checks before timing, with matching
checksums afterward. Input loading, correctness checks, checksum and output cleanup
are outside the timed batch. The artifact includes exact input-generation, build
and run commands. These bounded 32/8-byte measurements identify the extra pass's
local cost; they establish no universal ratio, opcode cost or guest resource bound.
Excluding cleanup means this diagnostic does not satisfy the composed lifetime
cost methodology in [REVIEW §7.5](../REVIEW.md#75-composed-cost-checks).
Pinned EELS `forks/amsterdam/execution_engine/requests.py:123,125,133,149` uses
`U64` little-endian output in request serialization. Reassessment belongs to the
D1/D2 cost obligation in [§10](#10-gaps).

Regression evidence is in `STFSpec/Conformance/Base/IntegerBytesGuards.lean`,
`IntegerBytesCallerProofs.lean` and `integer_bytes_differential.py`. The driver
compares actual locked dependency methods and `to_address_masked` for boundary
and random inputs, including length rejection and fixed-output overflow. It owns
its seed and observed case counts.

### Primitive records

`STFSpec/Base/ValueRecords.lean` hosts the exact public record constructors and projections
in namespace `STFSpec.Base`. The operations are total, immutable and have no state
effects. Hashing and acquisition belong to EthHash and the F20 callers; codecs,
authorization validity and fork rates belong to their consumers.
Regression paths below are under `STFSpec/Conformance/Base/`.

| Source at the pin | Lean declaration and public type | Domain and success observation / ordered guards | Ordered failures | Public laws | Regression evidence |
|---|---|---|---|---|---|
| `state.py:30`, `merkle_patricia_trie.py:71`, `forks/amsterdam/fork.py:102`, `forks/amsterdam/vm/__init__.py:35` (D5 value carrier) | `structure HashConsts`; `mk : Hash32 → Hash32 → Hash32 → Hash32 → HashConsts`; projections `emptyCodeHash`, `emptyTrieRoot`, `emptyOmmerHash`, `transferTopic : HashConsts → Hash32` | All four-field records; each field retained exactly, with no equality-to-literals invariant | None; EthHash provides acquisition, F20 callers own threading; generic consumers use their supplied record | Each named `*_mk` projection equation, `ext`, `eta` | `ValueRecordsGuards.lean`: permuted arbitrary record and field update; `ValueRecordsCallerProofs.lean`: projection-only reconstruction/extensionality |
| `state.py:30`, `merkle_patricia_trie.py:71`, `forks/amsterdam/fork.py:102`, `forks/amsterdam/vm/__init__.py:35` | `HashConsts.literals : HashConsts` | Concrete `Id` vectors owned by `HashConsts.literals` in `STFSpec/Base/ValueRecords.lean`, in field order | None; checked `Hash32.ofBytes?` construction has a proof of exact length before extraction. Concrete Id acquisition is checked by four byte-field guards in EthHash §3; no universal equality-to-literals theorem is supplied | `toBytes_literals_emptyCodeHash`, `toBytes_literals_emptyTrieRoot`, `toBytes_literals_emptyOmmerHash`, `toBytes_literals_transferTopic` | `ValueRecordsGuards.lean`: distinct fields and byte widths; source driver reads the four actual pinned globals and compares all 32 bytes |
| `forks/amsterdam/fork_types.py:87` | `structure Authorization`; `mk : U256 → Address → U64 → U8 → U256 → U256 → Authorization`; projections `chainId : Authorization → U256`, `address : Authorization → Address`, `nonce : Authorization → U64`, `yParity : Authorization → U8`, `r s : Authorization → U256` | All well-typed six-field records; exact source fields and widths, without signature-validity restrictions | None; EthVmCore/EthBlock consume values; RLP codec and authorization validity belong to their consumers | Each named `*_mk` projection equation, `ext`, `eta` | `ValueRecordsGuards.lean`: zero/max fields and functional updates; clients: model-observer extensionality; source driver: actual source dataclass field order/types and record projections |
| `forks/amsterdam/fork_types.py:45` | `structure StateGasPerByte`; `mk : Nat → StateGasPerByte`; `rate : StateGasPerByte → Nat` | Every unbounded natural rate; exact rate projection | None; Amsterdam rate value belongs to EthFork | `rate_mk`, `ext`, `eta` | `ValueRecordsGuards.lean`: zero and `2^4096` rate roundtrips; public-law examples |
| `forks/amsterdam/fork_types.py:58` (`__mul__`) | `StateGasPerByte.charge : StateGasPerByte → Nat → Nat` | All rates and byte counts; exact unbounded `rate * numBytes` | None; consumers use the resulting state-gas amount, with no primitive overflow | `charge_eq`, `charge_zero`, `charge_mk_zero` | Zero, one, width boundaries and charges through `2^8192`; source driver: actual multiplication on boundary and random pairs |
| `forks/amsterdam/fork_types.py:62` (`__rmul__`) | `StateGasPerByte.charge : StateGasPerByte → Nat → Nat` | Same domain and observation; source reverse operand order agrees | None; Python operand-order plumbing becomes the same typed function | `charge_eq_mul_rate` | Source driver invokes the actual reverse operand order on the same pairs |

`ValueRecordsGuards.lean` checks field boundaries, functional updates, arbitrary
constant records, vector widths and unbounded charges. `ValueRecordsCallerProofs.lean`
uses public record laws and the providers' model observers. The
`value_records_differential.py` driver reads actual pinned dataclass field
names/order/types, observes all six Authorization fields, invokes both source
multiplication orders and compares every byte of the four source hash globals.
It owns its seed and observed case counts.

Both drivers use `scripts/differential.py`, which owns invocation safeguards and
the reference execution trust boundary. Run them with the pinned EELS venv's
Python and `-I`; isolated mode ignores `PYTHON*` environment settings and excludes
user-site packages and their startup hooks. The shared driver verifies pinned
source bytes, bypasses cached bytecode, checks the venv prefix and installed
`ethereum-types` RECORD entries, and rechecks source bytes after execution.
The interpreter and installed venv packages, including their RECORD and startup
hooks, remain trusted; these checks do not authenticate a hostile host or installation.
Generated observations are written outside both repositories and remain
uncommitted bug-finding evidence. Primitive comparisons execute no EEST guest
record and establish no composed performance result. Remaining APIs and caller
obligations are listed in §10.

## 4. Tests

- **EEST fixture areas:**
  - `ported_static/vmArithmeticTest` (19), `vmBitwiseLogicOperation` (11), `stShift` (40);
  - `constantinople/eip145_bitwise_shift`, `osaka/eip7939_count_leading_zeros`;
  - `frontier/opcodes`, `ported_static/vmTests`, `stRandom`, `stRandom2`;
  - `cancun/eip7516_blobgasfee` and `cancun/eip4844_blobs` (for `taylor_exponential`).

  All run through the guest; the guest records are all in the `blockchain_tests` format.
- **EELS unit tests** (`tests/json_loader/` at the pin): none target `ethereum_types` or `utils/numeric.py` directly. `test_withdrawal_codec.py::test_decode_oversized_withdrawal_amount` exercises the U64 range check through RLP/SSZ decoding.
- **`core` `#guard` cases.**
  - Words:
    - `div x 0 = 0` and `mod x 0 = 0`;
    - `sdiv (−2^255) (−1) = −2^255`, `smod (−7) 2 = −1`, `sdiv 7 (−2) = −3` (truncation);
    - `addmod (2^256−1) 1 (2^256−1) = 1`, i.e. no wrap before the reduction; `mulmod max max 12`;
    - `exp 2 256 = 0`, `exp 0 0 = 1`, `exp 3 (2^256−1)` (performance);
    - `signextend 31 x = x`, `signextend 32 x = x`, `signextend 0 0x80 = max − 0x7f`;
    - `byte 31 x = x & 0xff`, `byte 32 x = 0`;
    - `shl 255 1 = 2^255`, `shl 256 1 = 0`, `sar 256 (−1) = max`, `sar 256 1 = 0`, `sar 255 (−1) = max`;
    - `clz 0 = 256`, `clz 1 = 255`, `clz max = 0`;
    - `slt (−1) 0 = 1`.
  - Checked arithmetic: `checkedAdd max 1 = none`, `checkedSub 0 1 = none`, `ofNat? 2^256 = none`, `ofInt? 2^255 = none`, `ofInt? (−2^255) = some 2^255`.
  - Bytes: `Uint.toBeBytes 0 = empty`, `U256.ofBeBytes? (33 zero bytes) = none`, `ceil32 0 = 0`, `ceil32 33 = 64`, `leftPadZero` of a 21-byte value to 20 returns it unchanged.
  - `taylorExponential 1 0 1 = 1`, plus the blob base fee values from EIP-4844's table.
  - Byte sequences: empty input and zero width; equal/short/long target widths; no truncation of oversize inputs; left/right padding idempotence and per-byte prefix/suffix observations; in-bounds, partially and fully unavailable windows; exact padded-read length; zero-length and small reads at huge natural offsets (`2^256−1`, `2^4096`). The byte-sequence, fixed/domain and scoped Uint/U256/U64 integer endian/minimal suites are implemented; unspecified U8/U16/U32 byte cases remain open.
  - Adversarial: `exp` with a 256-bit exponent completes in bounded time.
- **Observation-key support (Q84).** Complete 20/32-digit UInt64 literal guards,
  public-facade ordinary model clients, canonical/alias/lawful synthesis and negative
  other/variable-width guards; actual Std member/insert/overwrite/union/duplicate
  observations for all three State read-key domains. In tree, 19 literal whole-value
  vectors per type cover zero, max, selected bits, high words, leading zeros and indexed
  inputs; the every-bit/byte, seeded and native comparisons are out of tree: nothing for
  them is committed, so they cannot be reproduced from this repository.
  Q51 Hash32 models and existing regression expectations remain unchanged.
- **Property / differential tests.**
  - Public universal model laws (§7), plus the external differential drivers for random and boundary inputs (0, 1, 2^255±1, 2^256−1).
  - A differential harness against `ethereum_types` at the pinned dependency version (bug-finding only; CONTRIBUTING §1).
  - Each constant written as a literal is compared with its actual pinned EELS source value.

## 5. Interface

Reference field order, widths and inherited records are catalogued in [REFERENCE-RECORDS](../REFERENCE-RECORDS.md), generated from the exact pin. Wire-schema owners must use those layouts and prove their codec instances. Runtime records may use the explicit abstraction below; omitted fields or `…` remain implementation blockers, not implicit freedom to choose semantics.

All items are public unless marked internal. The namespace is `STFSpec.Base`.

```lean
-- Words (D1(a) initial representation; field internal by convention)
structure U256 where
  private ofBitVecRaw :: val : BitVec 256           -- internal
namespace U256
  def toBitVec : U256 → BitVec 256                  -- stable observer
  def toNat    : U256 → Nat                         -- stable observer
  def toInt    : U256 → Int                         -- two's complement (to_signed)
  def ofBitVec : BitVec 256 → U256
  def ofNat    : Nat → U256                         -- wrapping (mod 2^256)
  def ofNat?   : Nat → Option U256                  -- checked: Python U256(n)
  def ofInt?   : Int → Option U256                  -- checked: from_signed
  def ofBool   : Bool → U256
  def zero one max : U256
  instance : DecidableEq U256; instance : Ord U256  -- unsigned order
  -- EVM operations (total); argument order = EELS pop order
  def add sub mul div sdiv mod smod exp : U256 → U256 → U256
  def addmod mulmod : U256 → U256 → U256 → U256
  def signextend (k x : U256) : U256
  def lt gt slt sgt eq : U256 → U256 → U256         -- 0/1 words
  def iszero not clz : U256 → U256
  def and or xor : U256 → U256 → U256
  def byte (i x : U256) : U256
  def shl shr sar (shift value : U256) : U256
  def ult ule slt' : U256 → U256 → Bool             -- Bool-valued comparisons
  -- Checked (Python-operator) arithmetic
  def checkedAdd checkedSub checkedMul : U256 → U256 → Option U256
  def checkedDiv checkedMod : U256 → U256 → Option U256  -- none on zero divisor
  -- Conversions
  def toBeBytes32 : U256 → Bytes32
  def ofBeBytes32 : Bytes32 → U256
  def ofBeBytes?  : Bytes → Option U256             -- none iff size > 32
  def toBeBytes   : U256 → Bytes                    -- minimal; 0 ↦ empty
  def toLeBytes32 : U256 → Bytes32
  def bitLength   : U256 → Nat
end U256

-- Bounded integers: same pattern, structure over BitVec n; checked + wrapping families
-- executable (unboxed); and U8/U16/U32 over UInt8/16/32
structure U64 where private val : UInt64
-- model: Nat < 2^64 via toNat; reference semantics via toBitVec : U64 → BitVec 64 (the abstraction)
-- U64.toNat, ofNat?, ofNat (wrapping), checkedAdd/Sub/Mul, wrappingAdd/Sub/Mul,
-- conversions in namespace U64:
-- toBeBytes8, toLeBytes8 : U64 → Bytes8
-- ofBeBytes?, ofLeBytes? : Bytes → Option U64 (none iff size > 8)
-- toBeBytes : U64 → Bytes (minimal; 0 ↦ empty)

-- Unbounded
abbrev Uint := Nat                                  -- public model = Nat itself
def Uint.sub? : Nat → Nat → Option Nat              -- Python OverflowError on underflow
def Uint.toBeBytes : Nat → Bytes                    -- minimal big-endian; 0 ↦ empty
def Uint.toBeBytesReference : Nat → Bytes           -- legible digit-list reference
def Uint.ofBeBytes Uint.ofLeBytes : Bytes → Nat
def Uint.toBeBytes32? : Nat → Option Bytes32        -- none iff ≥ 2^256

-- Bytes
structure Bytes where private raw : ByteArray
-- raw field/constructor and representation coercions are unavailable
def Bytes.ofList : List UInt8 → Bytes
def Bytes.ofByteArray : ByteArray → Bytes           -- explicit packed ingress
def Bytes.empty : Bytes
def Bytes.size : Bytes → Nat
def Bytes.push : Bytes → UInt8 → Bytes
def Bytes.append : Bytes → Bytes → Bytes
def Bytes.extract : Bytes → (start stop : Nat) → Bytes
def Bytes.generate : Nat → (Nat → UInt8) → Bytes
def Bytes.foldl : (α → UInt8 → α) → α → Bytes → α
def Bytes.foldr : (UInt8 → α → α) → α → Bytes → α
-- GetElem Bytes Nat UInt8 requires index < size
def Bytes.toList : Bytes → List UInt8               -- stable observer (model)
def Bytes.toByteArray : Bytes → ByteArray           -- existing explicit packed export
-- Q54: implemented order/law providers, on every finite Bytes pair
namespace Bytes
  def compareReference (a b : Bytes) : Ordering := Ord.compare a.toList b.toList
  def compare (a b : Bytes) : Ordering              -- direct bounded packed scan
  theorem compare_eq_reference (a b : Bytes) :
    Bytes.compare a b = Bytes.compareReference a b
  instance : Ord Bytes                             -- comparator is Bytes.compare
  instance : Std.TransOrd Bytes
  instance : Std.LawfulEqOrd Bytes
  theorem compare_toList (a b : Bytes) :
    Ord.compare a b = Ord.compare a.toList b.toList
  theorem compare_eq_eq_iff (a b : Bytes) :
    Ord.compare a b = Ordering.eq ↔ a = b
  theorem toByteArray_toList (b : Bytes) :
    b.toByteArray.toList = b.toList
end Bytes
def Bytes.leftPadZero Bytes.rightPadZero : Bytes → Nat → Bytes
-- public Base model for memory/calldata users
def Bytes.extractPadded : Bytes → (start len : Nat) → Bytes

-- Fixed width (D2: BitVec n initially); each a distinct structure
structure FixedBytes (n : Nat) where private val : BitVec (8*n)
structure Address where private val : BitVec 160
structure Hash32  where private val : BitVec 256
abbrev Bytes32 := FixedBytes 32;  abbrev Bytes8 := FixedBytes 8
abbrev Bytes48 := FixedBytes 48;  abbrev Bytes64 := FixedBytes 64
abbrev Bytes96 := FixedBytes 96;  abbrev Bloom := FixedBytes 256
abbrev Root := Hash32;  abbrev VersionedHash := Hash32;  abbrev Hash64 := FixedBytes 64
-- each: toBytes : _ → Bytes, ofBytes? : Bytes → Option _, toNat : _ → Nat,
--       DecidableEq, a hand-written lawful `compare` (lexicographic = numeric big-endian)
def FixedBytes.ofNat : Nat → FixedBytes n           -- wrapping big-endian model
def FixedBytes.ofLeNat : Nat → FixedBytes n         -- low-to-high byte digits
def Address.ofNat : Nat → Address                  -- wrapping low 160 bits
def Hash32.toBytes32 : Hash32 → Bytes32; def Hash32.ofBytes32 : Bytes32 → Hash32
def Address.ofU256Masked : U256 → Address           -- to_address_masked
def Address.toU256 : Address → U256

-- Fork-typed records hosted here (see §3)
structure Authorization where
  chainId : U256; address : Address; nonce : U64; yParity : U8; r : U256; s : U256
structure StateGasPerByte where rate : Nat
def StateGasPerByte.charge (g : StateGasPerByte) (numBytes : Nat) : Nat := g.rate * numBytes

-- Numeric helpers
def ceil32 : Nat → Nat
def taylorExponential (factor numerator denominator : Nat) (h : 0 < denominator) : Nat
theorem taylorExponential_zero_factor (numerator denominator : Nat) (h : 0 < denominator) :
  taylorExponential 0 numerator denominator h = 0
theorem taylorExponential_zero_numerator (factor denominator : Nat) (h : 0 < denominator) :
  taylorExponential factor 0 denominator h = factor
def taylorExponentialCapped (factor numerator denominator cap : Nat)
    (positive : 0 < denominator) : Nat
theorem taylorExponentialCapped_eq (factor numerator denominator cap : Nat)
    (positive : 0 < denominator) :
    taylorExponentialCapped factor numerator denominator cap positive =
      min cap (taylorExponential factor numerator denominator positive)
def isPrime : Nat → Bool                            -- internal, unreachable
def leBytesToU32s : ByteArray → Array U32           -- internal, unreachable
def leU32sToBytes : Array U32 → ByteArray           -- internal, unreachable
def leU32sToNat   : Array U32 → Nat                 -- internal, unreachable

-- Hex (internal: constants and conformance only)
namespace Hex
  def removePrefix : String → String
  def toBytes? : String → Option ByteArray
  def toBytesN? (n : Nat) : String → Option (FixedBytes n)  -- rjust-padded variants
  def toNat? : String → Option Nat
  def toAddress? toRoot? : String → Option _
end Hex

-- Keccak-derived constants (D5; DECISIONS §3, F2). Values only: no protocol hashing here.
-- Q51 separately permits pure nonprotocol table support:
def Hash32.tableHashReference : Hash32 → UInt64
def Hash32.tableHash : Hash32 → UInt64
-- tableHash_eq_reference and hash_eq_reference hold on all Hash32 values.
instance : Hashable Hash32
-- Q84: exactly two canonical observation-key dictionaries; full model is in §3.
namespace Address
  def tableHashReference (x : Address) : UInt64
  def tableHash (x : Address) : UInt64
  theorem tableHash_eq_reference (x : Address) : tableHash x = tableHashReference x
  instance instHashable : Hashable Address          -- hash := tableHash
  theorem hash_eq_reference (x : Address) : hash x = tableHashReference x
end Address
namespace Bytes32
  def tableHashReference (x : Bytes32) : UInt64
  def tableHash (x : Bytes32) : UInt64
  theorem tableHash_eq_reference (x : Bytes32) : tableHash x = tableHashReference x
  instance instHashable : Hashable Bytes32          -- hash := tableHash
  theorem hash_eq_reference (x : Bytes32) : hash x = tableHashReference x
end Bytes32
-- Bytes32 = FixedBytes 32, including all definitionally equal aliases.
-- Address is nominal; no FixedBytes 20/general-width support is provided.
-- Existing product Hashable combines component hashes with mixHash.
-- Acquired through `EthHash.HashConsts.query` at the caller-owned boundary (F20).
-- Consumers take the record explicitly until their state or backend holds it.
structure HashConsts where
  -- keccak256 b"" (state.py:30)
  emptyCodeHash  : Hash32
  -- keccak256 (rlp b"") = keccak256 0x80 (merkle_patricia_trie.py:71)
  emptyTrieRoot  : Hash32
  -- keccak256 (rlp []) = keccak256 0xc0  (fork.py:102)
  emptyOmmerHash : Hash32
  -- keccak256 b"Transfer(address,address,uint256)" (vm/__init__.py:35, EIP-7708)
  transferTopic  : Hash32
def HashConsts.literals : HashConsts
-- Concrete `Id` vectors are owned by `STFSpec/Base/ValueRecords.lean`.
-- Concrete Id query equality is evaluated by four byte-field guards (EthHash §3/§7).
-- A universal equality-to-literals theorem is not supplied.

-- Orderings for map and set keys (F19); all are `compareOn toNat` (numeric big-endian)
instance : Std.TransOrd Address; instance : Std.TransOrd Hash32; instance : Std.TransOrd (FixedBytes n)
instance : Std.LawfulEqCmp (compare : Address → Address → Ordering)
-- lexicographic (lexOrd): slot keys (EthState, EthCommit)
instance : Ord (Address × Bytes32)
instance : Std.TransOrd (Address × Bytes32)

-- Envelope: hypotheses of named consumer theorems only (DECISIONS B6). Fields are added only
-- when a named consumer theorem needs them; none is fixed yet (see §10).
structure Envelope where
```

## 6. Data structures

| Type | Representation | Model / abstraction | Invariant | Persistence class | Complexity |
|---|---|---|---|---|---|
| `U256` | `structure` over `BitVec 256` (D1(a)) | `BitVec 256`, α = `toBitVec`; also `toNat` (< 2^256) and `toInt` | none beyond the type | immutable value: snapshot-safe | add/sub/logic O(1) words, but `BitVec` is `Nat`-backed (bignum boxed); mul O(1) bignum; `exp` O(log b) mulmods; `addmod`/`mulmod` use a 512-bit `Nat` intermediate. **Costs are measured, not proved** ([REVIEW §7](../REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) replacement gate R4) |
| `U8`…`U64` | **executable:** `structure` over `UInt8`…`UInt64` (unboxed). *Reference:* `BitVec n` semantics | `Nat < 2^n`; `toNat`, `toBitVec` (executable → reference) | none beyond the width | immutable | O(1) native storage/wrapping; checked bounds use `Nat` intermediates ([DEBT-U64-CHECKED](../DEBT.md#debt-u64-checked--nat-intermediates-in-checked-bounds)) |
| `Uint` | `Nat` | itself | none | immutable | GMP-backed |
| `Bytes` | structure over private packed `ByteArray` | `List UInt8` via `toList` | none | **linear-only when updated** (in-place only if unshared; ARCHITECTURE §5.0). Read-only payloads (code, calldata, witness nodes) may be shared from snapshots freely | `extract`/`append` O(n); `get` O(1) |
| `FixedBytes n`, `Address`, `Hash32` | `structure` over `BitVec (8n)` (D2) | `Vector UInt8 n` (byte list of length `n`), via `toBytes` | size fixed by type | immutable: snapshot-safe; used as `Std.TreeMap` keys | `compare` uses numeric model; conversions O(n) byte steps (bignum/allocation costs open) |
| `Authorization`, `StateGasPerByte`, `HashConsts` | records | themselves | none (EthHash §3 owns the concrete Id byte-field guards and remaining oracle obligations) | immutable | O(1) field access; charge uses unbounded `Nat` multiplication |
| `Envelope` | record of `Nat` | itself | none | immutable | — |

Q84 support takes exactly 20/32 digit steps from complete bounded numeric observers.
The pinned native Lean compiler specializes the fold for both widths, with direct
byte-step calls and an unboxed accumulator. Bignum shifts can allocate. Expected
HashSet and HashMap costs depend on key distribution and the caller's ownership
discipline (ARCHITECTURE §5.0). C1 measurement scope is recorded in REVIEW §7.5.

**Representation note (D2).** `BitVec` provides numeric comparison; conversions
still need cost measurements at the consumed widths. The representation must keep
fixed-byte order equal to lexicographic order on big-endian bytes (§3).
The BAL sorts addresses directly (`block_access_lists.py:685`), but its slot sorts
use `U256` (`:671–672`), obtained from byte slots through `U256.from_be_bytes`
(`:820,841`). The big-endian conversion value bridge is implemented in §3;
applying its observer equations to BAL sorting remains a consumer obligation.
F19 separately governs EthState's ordered address/byte-slot keys; the BAL does not sort those pairs.

## 7. Contract and laws

**Commuting equations (α = `toBitVec`, or `toNat` where noted).** Each is [R]. Only these, never the definitions, are used downstream.
- `(add a b).toBitVec = a.toBitVec + b.toBitVec`; `sub`, `mul`, `and`, `or`, `xor`, `not` likewise with the `BitVec` operation.
- `(div a b).toNat = if b.toNat = 0 then 0 else a.toNat / b.toNat`; `mod` likewise with `%`.
- `(sdiv a b).toInt = if b.toInt = 0 then 0 else if a.toInt = −2^255 ∧ b.toInt = −1 then −2^255 else Int.tdiv a.toInt b.toInt`.
- `(smod a b).toInt = if b.toInt = 0 then 0 else Int.tmod a.toInt b.toInt`.
- `(addmod a b n).toNat = if n.toNat = 0 then 0 else (a.toNat + b.toNat) % n.toNat`; `mulmod` likewise with `*`.
- `(exp a b).toNat = a.toNat ^ b.toNat % 2^256`.
- `(signextend k x).toBitVec = if k.toNat > 31 then x.toBitVec else (x.toBitVec.setWidth (8*(k.toNat+1))).signExtend 256`.
- `(byte i x).toNat = if i.toNat ≥ 32 then 0 else x.toNat / 2^(8*(31 − i.toNat)) % 256`.
- `(shl s v).toBitVec = if s.toNat ≥ 256 then 0 else v.toBitVec <<< s.toNat`; `shr` with `>>>`.
- `(sar s v).toBitVec = v.toBitVec.sshiftRight s.toNat`. The equality with EELS's explicit sign-dependent ≥256 branch is proved in `toBitVec_sar`; `toInt_sar` gives the source case split, and `ofInt?_toInt_sshiftRight` discharges its checked signed conversion.
- `(clz x).toNat = 256 − x.toNat.log2 − 1` for `x ≠ 0`, and `256` for `x = 0`.
- `(lt a b).toNat = if a.toNat < b.toNat then 1 else 0`; `slt` via `toInt`; `eq`, `iszero`, `gt`, `sgt` likewise.
- Checked: `checkedAdd a b = some c ↔ a.toNat + b.toNat < 2^256 ∧ c.toNat = a.toNat + b.toNat`; likewise for `checkedSub`, `checkedMul`, `ofNat?`, `ofInt?`, `checkedDiv`, `checkedMod`.

**Observer laws** [C]:
- `toBitVec` is injective (`U256.ext`), and `ofBitVec`/`toBitVec` are inverse;
- `toNat_lt : x.toNat < 2^256`;
- `toInt` is in `[−2^255, 2^255)`, and `ofInt? x.toInt = some x`;
- `ofBeBytes32 (toBeBytes32 x) = x`;
- `ofBeBytes? (toBeBytes x) = some x`, and `toBeBytes x` has no leading zero byte (feeds RLP canonicality);
- `Uint.ofBeBytes (Uint.toBeBytes n) = n`; `(Uint.toBeBytes n).size ≤ k ↔ n < 2^(8k)`; zero is the only empty minimal output.
- U64 fixed/minimal endian inverses and exact-width length checks are implemented in §3; bounded decode rejects over-width bytes before interpreting their numeric value.
- `(Address.ofU256Masked x).toNat = x.toNat % 2^160`; its bytes are the final 20 fixed-32 bytes, and `Address.ofU256Masked a.toU256 = a`.

**Byte sequences** [R/C]:

- `Bytes.toList` is injective, has length `b.size`, and is inverse to `Bytes.ofList` construction. Explicit `ofByteArray`/`toByteArray` adapters are inverse and preserve the list model and size; consumers typed over `ByteArray` use that packed boundary.
- Q54's implemented order/law signatures are in §5. Ordinary `compare_eq_reference` holds for all finite pairs; `compare_toList` exposes unsigned byte lexical order, and `compare_eq_eq_iff` uses actual existing Bytes equality. Empty/proper-prefix/leading-zero cases require no premise. `toByteArray_toList` observes the existing packed export through core ByteArray `toList`; it complements the existing data-array observation law. The scanner and bounded helper remain private, and proofs must transfer the List model's lawful order through public injectivity.
- `Bytes.foldl` and `Bytes.foldr` equal the corresponding folds over `toList`; their executable loops traverse the packed buffer.
- Padding prepends/appends exactly `n - b.size` zeros; its size is `max b.size n`, it retains sufficient inputs and is idempotent at a fixed width. The per-byte observations specify the original bytes and zero prefix/suffix.
- `extractPadded b start len` has size `len`; byte `i < len` is the source byte at `start+i` when in bounds and zero otherwise. Its list equation is `(b.toList.drop start).take len ++ replicate (len - min len (b.size - start)) 0`. Zero-length reads are empty at every offset; wholly unavailable reads are zero lists. Appending explicit source zeros agrees with zero extension for windows contained in that extension. These laws are implemented in `Bytes.lean`; VM memory/gas effects are separate.

**Fixed bytes** [C]:
- Q84's exact ordinary all-input execution/reference and canonical-hash equations
  are given in §5. The §3 finite models process all 20/32 digits, including leading
  zeros. Actual equality supplies generic lawful hashing; all three observation-key
  domains use public Std insert/member/union/overwrite laws without distinct hashes.
  These are functional support laws, with no lifecycle, distribution or cost premise
  discharged by hashing. Consumers retain the canonical dictionary in the raw Std type.
- Q51 table support equals its all-32-digit reference for every Hash32. Existing actual equality supplies lawful hashing; public Std lookup laws need no distinct-hash assumption. This is nonprotocol support with no failure/effect channel, not a security or map-cost theorem.
- `ofBytes? b = some x ↔ b.size = n ∧ x.toBytes = b`;
- `(FixedBytes.ofNat v : FixedBytes n).toNat = v % 2^(8*n)` and `FixedBytes.ofNat x.toNat = x`. Its byte observer selects big-endian digits; `ofLeNat` selects their reversal, including empty output at width zero. These total model adapters do not replace checked source-constructor guards.
- `Address.ofNat v` observes `v % 2^160`, and `Address.ofNat a.toNat = a`.
- `compare` is a lawful total order (`Std.TransOrd`, `Std.LawfulEqOrd`), and `compare x y = compare x.toBytes.toList y.toBytes.toList` (lexicographic); the implemented instances and equations are listed in §3.
- The pair order on `(Address × Bytes32)` is lexicographic in the component orders, with `Std.TransOrd` and `Std.LawfulEqOrd` instances (F19). Its public byte-order equation is listed in §3; consumer sorting proofs remain open.

**Primitive records** [C]: each public `mk` preserves every declared field, and
`eta` reconstructs each record. `ext` determines equality from field equality.
The four `HashConsts.literals` byte-projection laws state the concrete source vectors;
arbitrary `HashConsts` values have no invariant equating them to literals. EthHash owns
the concrete Id byte-field equality guards and remaining oracle obligations (§3). `StateGasPerByte.charge_eq` gives unbounded
`g.rate * numBytes`, `charge_eq_mul_rate` the reverse operand observation, and zero
rate/count laws give zero charge. The implementation and evidence for these laws
are listed in §3.

**Derived laws** (on the model, proved once): `add`/`mul` form a commutative ring mod 2^256; `sub a b = add a (sub zero b)`; the `div`/`mod` decomposition `a = b·(div a b) + mod a b` for `b ≠ 0`; shift composition for nonwrapping natural amount sums (the §3 shift laws); `ceil32 n % 32 = 0 ∧ n ≤ ceil32 n < n + 32`.

**Taylor laws and totality** [C/T]: the two public zero-value equations are given
in §5. The private loop uses the ordinary lexicographic measure
`(numerator + 1 - i, numeratorAccumulated)` with one-based `i > 0`. While
`i ≤ numerator`, the first coordinate decreases. Otherwise both old/new first
coordinates are zero and `denominator ≥ 1` gives `numerator < denominator*i`;
every positive accumulated term therefore strictly decreases after the floor.
This proves totality on every positive denominator without computing an extra
prefix loop or fuel. The original iterated-floor recurrence is preserved; an
unfloored factorial expression is not interchangeable. The measure is logical,
not an executable budget or practical resource bound; DISC-002 remains open.

**Capped Taylor law.** Once the partial sum reaches `cap * denominator`, its
quotient and all later quotients are at least `cap`. The capped loop returns
`cap` there. Below the threshold it takes the reference recurrence step or
returns the final quotient if the term is zero. Induction on the same
lexicographic measure gives `taylorExponentialCapped_eq` for all natural factors,
numerators and caps at every positive denominator. The cap and operands are
exact naturals throughout.

**Fast path** [F]: if D1(b) moves to limbs, only this component's definitions and law proofs change. Replacement exercise 4 checks that downstream opcode proofs are unchanged.

### Informal correctness argument

**Claim.** The public observers refine the pinned integer and byte operations, distinguishing EVM wrapping arithmetic from Python checked arithmetic; the numeric helpers terminate on their stated domains.

**Premises.** Integer widths are positive; generic fixed-byte widths are arbitrary natural numbers, including zero. Checked conversions report overflow, byte order is explicit, and the Taylor denominator is positive. These are local premises; neither gas bounds nor hash assumptions are needed.

**Argument.** Interpret a word as its unsigned natural value. Modular arithmetic commutes with reduction modulo 2^256; a checked operation instead compares the unreduced result with the range and returns the corresponding error. Signed operations use the two's-complement interpretation before dividing or comparing, then reduce the result. Fixed-byte conversion is positional evaluation, so induction on the byte sequence proves its exact-width inverse/range laws and lexical-order equation, including empty sequences. Integer endian/minimal inverse, length, canonicality and ordered width-rejection equations are proved by the §3 implementations; masked-address construction preserves exactly the low 160 bits. Padded reads split the requested window into its intersection with the input and its zero suffix; this also proves the zero-length case without converting an enormous offset to a host index. For Taylor, use source one-based indexing: `a₁ = factor*denominator` and `a_(i+1) = floor(a_i*numerator/(denominator*i))`. The private lexicographic measure above handles initial term growth and proves ordinary totality. Zero factor starts in the terminal branch; zero numerator makes the next accumulated term zero, returning `(factor*denominator)/denominator = factor`. Iterated flooring must be retained; a real-valued exponential is not an interchangeable definition.

**Open obligations.** Complete Q54’s actual consumer cost/integration evidence (§3/§10). Complete the enumeration of checked-operation failure sites and their errors, Taylor practical cost analysis (DISC-002), and the Envelope domain. The ordinary Taylor totality proof does not give a usable zkVM cycle bound.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Depends on:** none (Lean core only).
- **Used by:** directly `EthHash`, `EthField`, `EthState`; transitively every core library.
- **Seams provided.** The word API (observer laws) consumed by `EthVmInstructions`. Checked arithmetic, whose `none` results consumers must map to the enclosing EELS handler: typically block-invalid at `stateless.py:294`, never an EVM halt. Fixed-width key types with lawful byte orders, consumed by `EthState` maps (F19) and the BAL address sort. The byte-to-U256 value bridge is provided in §3; BAL numeric slot sorting refinement remains a consumer obligation. `Envelope` as the hypothesis type of refinement theorems (`EthConformance`, consumers). The `HashConsts` record type, filled by `EthHash.HashConsts.query` and read by `EthState`, `EthCommit`, `EthVmCore` and `EthBlock`.
- **Guarantees.** All operations are total and deterministic. No `@[extern]`/`@[implemented_by]`, and no `@[csimp]` (D21).
- **Relies on.** Nothing, except Lean core `BitVec`/`Nat` lemmas at the pinned toolchain (P3).

## 9. Open decisions

- **D1** (U256 representation): this module is the whole of the decision. The initial choice is (a). The laws above are the D1 contract, and exercise 4 tests it.
- **D2** (address/hash representation): `BitVec n` provisional. Affects `compare` cost for `Std.TreeMap` keys and byte-conversion cost at codec boundaries.
- **D21** (accepted, 2026-09-28): no `@[csimp]` and no axiom-adding tactics (`native_decide`, `bv_decide`). A fast path is either a representation replacement proved against this module's contract (D25), or an executable definition with a legible reference beside it and an ordinary equality proof (`CONTRIBUTING.md` §4).
- **D18** (accepted): `U64` should be `UInt64`-backed (unboxed), which is performance-appropriate. A `BitVec`-backed `U64` would need a recorded legibility or proof-friendliness justification in `STFSpec/informal/DEBT.md` (the measurable limitation is boxing).
- **D14** (accepted): checked-arithmetic failures must map to explicit block-level error constructors; reachable unrowed sites are CONTRACT O13 members, each with a named constructor.
- **Q51:** the Hash32 nonprotocol table-support disposition and interface authorization are owned by DECISIONS §4; model/laws/evidence are in §3. No D5 status or routing change.
- **Q84:** canonical Address/Bytes32 support follows §3/§5/§7; DECISIONS owns its authorization and ARCHITECTURE §11 its alternatives. Dictionary identity, D22/D23, F7 and actual C1–C4 costs retain their stated boundaries.
- **D5** (provisional, broad scope): the keccak-derived constants are the `HashConsts` record here, not literals used directly (DECISIONS §3, F2).
- Implicit Python exceptions as semantics: resolved by DECISIONS B14 (Q15); the sites were enumerated by the failure ledger (maintained outside this repository); see §10.
- `fork_types.py` placement: resolved, DECISIONS Q16 (done).
- `Envelope` contents: resolved, DECISIONS B6 (Q17).
- **Open: unreachable utilities** (DECISIONS Q18). `is_prime`, `le_*uint32*` and `has_field` are outside the guest call graph (by a static call-graph pass over the pinned EELS); exclude them in `STFSpec/informal/EXCLUDED.md` with that reason. This spec claims them until then.

## 10. Gaps

- **Variable-length Bytes order (Q54).** The comparator/reference, all-input ordinary equality, lawful instances, actual-equality and packed-export model laws and source/compiled/public-only validation are discharged in §3; the conditional `instKeyBytesBytes : KeyBytes Bytes` adapter is supplied separately by [EthCommit §3/§7.0.3](EthCommit.md#pure-unsecured-typed-preparation-q53), using only these public export/inverse/order laws. Actual maps, preparation/root composition, allocation/retention, replacement and C1–C4 costs remain open; reassess under D18/D25 rather than adopting a cost bound from local comparator evidence.
- **Remaining primitive APIs.** Implemented declarations and laws, including Taylor's positive-denominator operation/two zero-value laws, are owned by §3. U8/U16/U32 byte APIs remain unspecified/unimplemented; the remaining unbounded integer helpers and Envelope remain unimplemented; hash acquisition and its concrete byte-field equality guards are owned by EthHash §3; F20 production entry seams and coherence remain open. The narrow widths still lack checked division, modulo, power and left shift, right shift, bitwise operators, wrapping power and signed conversions required by R2; §5 does not yet specify these missing APIs fully. In particular `forks/amsterdam/vm/gas.py:132,135,926,930` uses U64 operands and constants in a checked quotient. Add/Sub/Mul contracts do not discharge that consumer. Full R4 alternative-representation and opcode-loop cost evidence remains open.
- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Implicit-exception sites not all closed.** A static pass over the pinned EELS (X1) enumerates the EELS sites where a checked `U256`/`U64`/`Uint` operation or constructor can raise. Reachable, unrowed ones are O13 (CONTRACT §4): witnessed, the legacy-`v` `U64` chain-id overflow (`transactions.py:873`); argued reachable, balance overflow (`state_tracker.py:644,668`), and the parent-header `U64` blob-field overflows (`forks/amsterdam/vm/gas.py:916, 930`). EthVmInstructions §§3 and 7 supply the standalone BLOBBASEFEE conversion check. Its guest reachability remains separate. For the final addition at `forks/amsterdam/vm/gas.py:929`, see [EthBlock §2.12](EthBlock.md#212-failure-mapping). The EthBase-owned helper sites (`utils/numeric.py:204,208`, `forks/amsterdam/utils/address.py:39,60,63,93`, `utils/byte.py:37,59`) are still unresolved (neither shown reachable nor proved unreachable). Until a consumer's sites are closed, it can accidentally use wrapping or `Nat.sub` and diverge on untested inputs. The `ceil32` divisor/subtraction sites at `utils/numeric.py:61,65` are locally discharged for all `Uint`/`Nat` inputs by the source-reference equality in §3; the remaining sites stay open. This is the largest semantic risk in this module.
- **`taylor_exponential` feasibility (DISC-002).** Ordinary positive-denominator totality, the two zero-value laws and bounded source/interpreted/native controls are supplied in §3/§7. The capped helper has the exact minimum law in §7. Consumer use of the cap and practical cost remain open. The private logical lexicographic measure is not a runtime budget. The EELS loop has no bound on iterations beyond arithmetic decay, and DISC-002 measured about 2.7·(excess/11684671) iterations, extrapolating to about 4×10¹² for an adversarial parent with `excess ≈ 2^64`. Practical large-input cost/stack/cycle feasibility and actual consumer exception/reachability obligations remain open; mathematical totality and 28 finite results do not discharge them.
- **`exp` performance.** The implementation is mapped in §3; opcode-loop allocation, throughput and target-zkVM/native comparisons remain unmeasured (R4). Completing maximum-exponent guards does not establish the performance target.
- **Observation-key support costs (Q84).** The §3 functional provider and private
  public-Std/facade clients supply no actual State carrier/tracker/lifecycle code;
  the separate bounded raw TxObs and BlockState carriers are owned by EthState §3.
  Combined transaction state and tracker/lifecycle implementation remain open.
  Real key distributions, construction/duplicates/resizing, allocation, linear
  ownership/retention, representation replacement and C1–C4 remain open. A lawful
  constant-hash stress case and ordered baseline belong to later C2 measurements;
  no cost exception, security guarantee or F7 replay choice is adopted.
- **Hash32 table-support costs.** The functional seam is discharged in §3; actual NodeDB construction, adversarial-distribution and allocation/throughput measurements remain open under ARCHITECTURE §5.0/C1–C4. Fixed-byte representation replacement evidence remains open. NodeDB authenticity, eager witness decoding, root agreement and oracle/resource policy are separate consumer obligations.
- **D1/D2 benchmarks missing.** `BitVec`-backed `U256` costs (boxing, GMP) are unmeasured in an opcode loop ([REVIEW §7](../REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) replacement gate R4); the local `U64` checked-bounds allocation exception is recorded in [DEBT-U64-CHECKED](../DEBT.md#debt-u64-checked--nat-intermediates-in-checked-bounds). Native storage and that local diagnostic do not discharge aggregate cost checks.
  EthBase maintainers own reassessment of the bounded little-endian construction
  diagnostic in §3 against representative consumer and target measurements under
  C1–C4; the diagnostic does not close this obligation.
- **Consumer sorting proofs.** The lexical byte-order laws and F19 address/slot pair order are implemented in §3. EthState map consumers still need their own ordered-key proofs. The BAL address sort uses `Address.compare_toBytes`; its slot sorts use U256 numeric order and still need the big-endian Bytes32→U256 conversion/order bridge and EthBlock's sorting refinement (`block_access_lists.py:671–672,685,820,841`).
- **`Envelope` has no fields yet.** By DECISIONS B6 each field must name the consumer theorem that needs it; none has been named.
- **Hex quirks.** Python `fromhex`/`int(…,16)` leniency is deliberately not reproduced. This is justified only because all in-scope uses are constants. If a future path parses hex from input, this becomes a semantic gap.
- **EEST coverage is thin for checked-arithmetic failures.** The fixture areas exercise EVM wrapping arithmetic well. They do not exercise, for example, `U256` overflow in fee computation or `Uint` underflow, which cannot be reached in valid blocks. Some are reachable from guest input (argued from the pinned source; see the implicit-exception bullet above), so they need probe or constructed tests rather than EEST coverage.
- **`to_signed` width rule.** The rule (`8·⌈bits/8⌉`, `numeric.py:679–680`) is irrelevant for the standard widths. I infer that no non-byte-aligned `FixedUnsigned` is used; this is not verified by a grep.
- **Differential coverage.** The drivers named in §3 compare implemented operation values with pinned EELS or dependency source. Coverage for remaining primitive APIs, opcode effects and guest behavior is unimplemented.
