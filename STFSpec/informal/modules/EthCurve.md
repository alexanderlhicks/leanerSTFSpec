# `EthCurve`: elliptic-curve groups, ECDSA, hash-to-curve maps and point codecs

*Status: informal specification, draft. Raw coefficient and point carriers, projective construction, predicates, raw negation, doubling, addition, normalization, natural scalar multiplication, the raw subgroup test, the internal bounded MSM kernel, the signature error carrier, secp256k1 recovery, P-256 verification, the BLS12-381 effective cofactor constants and internal map data, the private G1 and G2 map references and their named canonical bridges are supplied. The public `Proj.msm` operations are planned. Date: 2026-12-21. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: Montgomery backend results in `EthField` §6 and D6 · interface findings F16 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: D6, D7, D12, D15, D18, D25, D26 · questions: B13/Q41, Q44, Q45, Q122, Q123, Q124, Q127, Q128.*

Tags: **[V]** verified by reading pinned source or running the pinned dependency (`esvenv`,
versions per `reference.toml`); **[I]** inference, not yet checked. Line numbers without a
path refer to `src/ethereum/crypto/elliptic_curve.py`; `py_ecc` paths are relative to
`site-packages/py_ecc/` (py-ecc 8.0.0).
EELS `file:line` citations are at `59c1473d` except where marked and those listed in
`STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0`
(`tests-zkevm@v21.0.0`); verified observations are at `e1a316a0` unless marked as at
`59c1473d` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthCurve` defines the short-Weierstrass curve groups Ethereum uses (BN254 G1/G2, BLS12-381
G1/G2, secp256k1, P-256), their group law, scalar multiplication, subgroup checks and
multi-scalar multiplication (executable Pippenger with a small-input path; the naive fold as its reference); ECDSA public-key recovery on secp256k1 and verification on P-256;
the BLS12-381 SSWU maps with cofactor clearing (EIP-2537); and the BLS12-381 compressed-point
codec that KZG needs. It is layer L0 (ARCHITECTURE §2), above `EthField` and below `EthPairing`.
EVM byte encodings of *uncompressed* points (EIP-196/197/2537) are **not** here; they belong to
`EthPrecompiles`, which owns those EELS functions. Its contract is model-based (D25): an affine
model (in `EthCurveMathlib`, Mathlib's `WeierstrassCurve.Affine.Point`) with commuting equations
for every representation-level operation.

## 2. Requirements

**R1. Curve parameters** [V, py_ecc `optimized_bn128/optimized_curve.py:16–56`,
`optimized_bls12_381/optimized_curve.py`, `:17–23`, `:79–90`]:

| Curve | Field | Equation | Group order / subgroup |
|---|---|---|---|
| BN254 G1 | `Bn254.Fq` | `y² = x³ + 3` | `Bn254.r` (cofactor 1 [I]) |
| BN254 G2 | `Bn254.Fq2` | `y² = x³ + 3/(9 + i)` (py_ecc `b2 = FQ2([3,0]) / FQ2([9,1])`) | order-`r` subgroup of the twist |
| BLS12-381 G1 | `Bls12381.Fq` | `y² = x³ + 4` | `Bls12381.r`, cofactor `h₁` |
| BLS12-381 G2 | `Bls12381.Fq2` | `y² = x³ + 4(1 + i)` (`b2 = FQ2((4, 4))`) | `Bls12381.r`, cofactor `h₂` |
| secp256k1 | `Secp256k1.Fq` | `y² = x³ + 7` (`SECP256K1B`, `:17`) | `Secp256k1.n`, prime |
| P-256 | `P256.Fq` | `y² = x³ + a·x + b`, `a = p − 3`, `b` as `:88` | `P256.n`, prime |

Generators: BN254 G1 `(1, 2)`; BN254 and BLS12-381 generators as in `py_ecc`; secp256k1 and P-256
per SEC 2 (needed only inside ECDSA).

**R2. Projective representation and infinity** (D7). The reference formulas are `py_ecc`'s
homogeneous projective ones (`(X : Y : Z)`, affine `(X/Z, Y/Z)`, curve `Y²Z = X³ + aXZ² + bZ³` (a = 0 for the py_ecc BN/BLS instances))
[V: `optimized_curve.py:65–121`]. The point at infinity is *any* triple with `Z = 0`
(`is_inf`, `:60–61`); `py_ecc` produces `(1, 1, 0)` from `add(P, −P)` (`:110`), `(0, 0, 0)`
when EELS decodes the all-zero encoding (`alt_bn128.py:73–77`, `bls12_381/__init__.py:327–330`),
and `(·, ·, 0)` from doubling a 2-torsion point. At zero `z`,
`toAffine` returns the infinity variant and `toXY` returns `(0, 0)`,
matching the pinned `normalize` pair used by EVM encoders (`:146–150`).
Q124 specifies both raw operations and their finite inverse use in §7.

**R3. On-curve predicate.** `isOnCurve P = true` if `Z = 0`, else `Y²Z = X³ + aXZ² + bZ³` (a = 0 for these py_ecc instances)
(`optimized_curve.py:65–69`) [V]. For P-256 the affine check is the literal Python formula of
`is_on_curve_secp256r1` (`:134–169`). It interprets both `U256` words as
natural numbers and compares the two sides modulo the base-field modulus.
Q128 uses this equation on all raw words. Amsterdam separately checks
both coordinate bounds before calling it.

**R4. Group law.** `add`, `double`, `neg` must, on points satisfying R3, agree with the elliptic
curve group law under `toAffine` (R2's infinity convention). `py_ecc`'s `add` handles `P = Q`
(delegates to `double`) and `P = −Q` (returns infinity) explicitly (`:107–110`) [V].
Q123 specifies the raw addition branches, including original zero-`z`
representatives and finite cross-coordinate tests (§7).
Q122 fixes the raw doubling polynomial for every coefficient `a`.
The pinned `py_ecc` doubling formulas use `a = 0`. Section 7 states
the local source comparison and the independent P-256 proof boundary.
The EELS reference for P-256 arithmetic is OpenSSL inside
`cryptography` [V: imports `:5–9`].

**R5. Scalar multiplication.** For a point satisfying R3, the affine
interpretation of `Proj.mulNat W P n` must equal `n • P` in the group
for every `n : Nat`. The scalar stays unreduced. EVM scalars are up to
`2^256 − 1` (BN254 ECMUL, `alt_bn128.py:188`; EIP-2537 MSM,
`bls12_381/__init__.py:421`, `:620`). Q127 also fixes the complete raw
triple for every supplied point and scalar (§7). A replacement for
`Proj.mulNat` must preserve the raw result. The group proof uses the
affine interpretation.

**R6. Subgroup check.** `inSubgroup r P := isInfinity (mulNat P r)` (BLS12-381:
`bls12_381/__init__.py:335`, `:517`, `bls12_381_pairing.py:57`, `:62`; BN254: `alt_bn128.py:227–230`;
`py_ecc/bls/g2_primitives.py` `subgroup_check`) [V]. The infinity point passes. Faster checks
(endomorphism-based) are admissible only with a proof of equivalence on on-curve points.

**R7. MSM.** `msm [(P₀, m₀), …, (P_{k−1}, m_{k−1})] = Σ mᵢ • Pᵢ`, for `k ≥ 1`. EELS computes the
naive left fold `((m₀P₀) + m₁P₁) + …` (`bls12_381_g1.py:106–118`) [V]; the gas schedule's
discounts assume Pippenger-style algorithms (EELS docstring `:73–76`). Order of summation is not
observable.

**R8. SSWU map to G1/G2 (EIP-2537).** `mapFpToG1 u = clearCofactorG1 (isoMapG1 (sswuG1 u))`
with the 11-isogeny, and `mapFp2ToG2 u = clearCofactorG2 (isoMapG2 (sswuG2 u))` with the
3-isogeny, as RFC 9380 §6.6.3 and Appendix E [V: `py_ecc/bls/hash_to_curve.py:80–101`,
`:146–167`; `optimized_bls12_381/optimized_swu.py`]. Cofactor clearing is multiplication by
`h_eff`: `H_EFF_G1 = 0xd201000000010001` and the 636-bit `H_EFF_G2`
(`optimized_bls12_381/constants.py:311`, `:117`; `optimized_clear_cofactor.py`) [V]. Only
`map_to_curve` and `clear_cofactor` are used; there is no `hash_to_field` and no DST in the EVM
path. SSWU's exceptional case and the sign choice through `sgn0` (`optimized_swu.py:56`, `:110`)
are normative; EEST has `bls12_map_fp_to_g1/isogeny_kernel_values.json` for inputs whose image
hits the isogeny kernel [V: fixture name]. At `59c1473d`, the EELS callers
`src/ethereum/forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g1.py:121–149`
and `src/ethereum/forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g2.py:122–151`
reach these maps through `py_ecc/bls/hash_to_curve.py:91–92,157–158` [V].
EELS `uv.lock:2236–2246` pins the py-ecc 8.0.0 constants used here (§3).

**R9. BLS12-381 compressed points (ZCash format), for KZG only.** `G1.decompress` on a 48-byte
big-endian integer `z` (`py_ecc/bls/point_compression.py:80–117`) [V]:
- `c_flag` (bit 383) must be 1;
- `b_flag` (bit 382) must equal "`z mod 2^381 = 0`"; if so, `a_flag` (bit 381) must be 0 and the
  result is infinity;
- otherwise `x = z mod 2^381` must be `< q`; `y = (x³ + 4)^((q+1)/4)` must square to `x³ + 4`;
  `y` is replaced by `q − y` unless `⌊2y/q⌋ = a_flag` (the lexicographically larger root has
  `a_flag = 1`).

`keyValidate b` (`py_ecc/bls/ciphersuites.py:113–125`) succeeds iff decompression succeeds, the
point is not infinity, and it is in the subgroup [V]. A consequence: `x = 0` with `b_flag = 0`
is rejected by the flag rule although `(0, ±2)` is on `E(Fq)`; such points have order 3 and
would fail the subgroup check anyway [I], so the ZCash-spec and `py_ecc` readings agree on every
input. `G2.decompress` (96 bytes, `decompress_G2`) is needed only to decode the fixed trusted-setup
constant (`EthPairing`), so it may be replaced by a checked constant.

**R10. `Secp256k1.recover r s v msgHash`** (`:26–76`, supplied) returns the
64-byte `X‖Y` of the recovered key or a `SignatureError`, in source order.

1. Return `.notOnCurve` if `(r³ + 7)^((p−1)/2) mod p ≠ 1` (`:47–56`).
2. Return `.malformed` if either scalar is zero or at least `n`. EELS passes
   the 65-byte `r‖s‖v` and a 32-byte digest to `spec256k1` (`:58–74`). The
   compact parser rejects scalar overflow and the recovery routine rejects
   zero scalars. The Lean `Bool` parity supplies recovery ID 0 or 1, as
   passed by the callers.
3. Use the point `R = (r, y)` with `y` of parity `v` and the SEC 2 generator
   `G`. Reduce `e = msgHash mod n`, then compute `u₁ = −e/r mod n` and
   `u₂ = s/r mod n`. Recover `Q = u₂·R + u₁·G`. Return `.recoveredInfinity`
   at infinity. Otherwise return the two canonical 32-byte coordinates in
   big-endian order. The pinned library's `ValueError` becomes
   `InvalidSignatureError` in EELS (`:66–76`).

The checked source comprises `spec256k1` 0.2.3 `src/public_key.rs:28–48`
and the recovery code in the bundled Rust `secp256k1-sys` 0.10.1
`src/modules/recovery/main_impl.h:38–57,87–120,137–155`. These releases
match the pinned wheel SBOM. The direct operation accepts high `s` in range.
Transaction and authorization callers additionally require `s ≤ n/2`.

**R11. `P256.verify r s x y msgHash`** (`:93–131`, Q128, supplied).
Test the R3 equation on the two words. Return `.notOnCurve` when it is
false. Otherwise interpret the field residues as the affine public key
`Q`. Check `0 < r < n` and `0 < s < n`. Read the pre-hashed bytes as the
integer `e`. The order has 256 bits, so the digest width needs no bit
truncation. Compute `w = s⁻¹ mod n`, then evaluate
`R = ((e·w) mod n)·G + ((r·w) mod n)·Q`. Return `.ok ()` when `R` is
finite and `R.x mod n = r`. A scalar failure, infinite result or failed
comparison returns `.invalid`.

The pinned wrapper DER-encodes the unsigned scalars and imports the raw
public key before signature verification (`:117–131`) [V]. The locked
cryptography 45.0.7 affine setter uses the OpenSSL 3.5.2 field reduction
and curve check. Failure at the affine setter maps to `ValueError`
before the wrapper's verification `try`. The signature path uses the
pre-hashed digest and the finite x-coordinate comparison modulo n. The
pinned controls exercise a verification sum whose x coordinate is at least n.
The raw host controls also exercise lifts of either coordinate. The
Amsterdam precompile's scalar, coordinate, infinity and curve checks
precede this raw call (`p256verify.py:63–86`). [cryptography import](https://github.com/pyca/cryptography/blob/f52a3e14965fa16d03813d3ac78cd050d607794a/src/rust/src/backend/ec.rs#L481-L507) [OpenSSL reduction](https://github.com/openssl/openssl/blob/0893a62353583343eb712adef6debdfbe597c227/crypto/ec/ecp_smpl.c#L391-L406) [OpenSSL verification](https://github.com/openssl/openssl/blob/0893a62353583343eb712adef6debdfbe597c227/crypto/ec/ecdsa_ossl.c#L482-L546)

**R12. Totality.** Every function is total; no `partial`, no panicking `get!`, no FFI.
Scalar multiplication and cofactor clearing recurse structurally on the scalar's bits.

## 3. EELS source map

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `crypto/elliptic_curve.py::SECP256K1B` | 17 | `Secp256k1.b : Secp256k1.Fq := 7` | |
| `crypto/elliptic_curve.py::SECP256K1P` | 18 | `Secp256k1.p` (in `EthField`, re-exported) | modulus lives in `EthField` |
| `crypto/elliptic_curve.py::SECP256K1N` | 21 | `Secp256k1.n` (re-exported) | used by ecrecover and tx checks |
| `crypto/elliptic_curve.py::secp256k1_recover` | 26–76 | `Secp256k1.recover : U256 → U256 → Bool → Hash32 → Except SignatureError Bytes64` in `Curve/Secp256k1Recovery.lean` | Supplied R10 operation with source-order Euler and scalar checks, reduced scalar combination and fixed-width finite output. |
| `crypto/elliptic_curve.py::SECP256R1N` | 79 | `P256.n` (re-exported) | |
| `crypto/elliptic_curve.py::SECP256R1P` | 82 | `P256.p` (re-exported) | |
| `crypto/elliptic_curve.py::SECP256R1A` | 85 | `P256.a : P256.Fq` | `= p − 3` |
| `crypto/elliptic_curve.py::SECP256R1B` | 88 | `P256.b : P256.Fq` | |
| `crypto/elliptic_curve.py::secp256r1_verify` | 93–131 | `P256.verify : U256 → U256 → U256 → U256 → Hash32 → Except SignatureError Unit` in `Curve/P256Verify.lean` | Supplied Q128 and R11 key-first verification using normalized coordinates and the finite x-coordinate comparison modulo n. |
| `crypto/elliptic_curve.py::is_on_curve_secp256r1` | 134–169 | `P256.isOnCurve : U256 → U256 → Bool` in `Curve/P256Verify.lean` | Supplied R3 natural modular equation on all raw words. |
| `crypto/kzg.py::FQ` | 22 | `Bls12381.G1Proj` | EELS names a *point* type `FQ` (a triple of `FQ`) |
| `crypto/kzg.py::FQ2` | 25 | `Bls12381.G2Proj` | likewise |

### Supplied BLS12-381 effective cofactor constants

`STFSpec/Curve/BlsEffectiveCofactors.lean` supplies both R8 constants
through `STFSpec.Curve`. The dependency is py-ecc 8.0.0 from the pinned
`uv.lock`.

| Locked dependency item | Lean declaration | Complete local contract |
|---|---|---|
| R8, py-ecc 8.0.0 `optimized_bls12_381/constants.py:311`, `H_EFF_G1` | `Bls12381.hEffG1 : Nat` | The exact 64-bit natural value in R8. |
| R8, py-ecc 8.0.0 `optimized_bls12_381/constants.py:117`, `H_EFF_G2` | `Bls12381.hEffG2 : Nat` | The exact 636-bit natural value at the cited line. |

The uses in py-ecc 8.0.0 `optimized_bls12_381/optimized_clear_cofactor.py:18,27`
multiply by these values. EELS calls those multiplications through py-ecc
`clear_cofactor_G1` (`bls/hash_to_curve.py:161–167`) and `clear_cofactor_G2`
(`:95–101`). The pinned EELS callers apply the cofactor after
`map_to_curve` in
`src/ethereum/forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g1.py:148` and
`src/ethereum/forks/amsterdam/vm/precompiled_contracts/bls12_381/bls12_381_g2.py:149`.

### Supplied raw curve carriers

`STFSpec/Curve/Point.lean` supplies the three raw types through
`STFSpec.Curve`. R1 owns the curve coefficients. The locked tuple aliases
`typing.py:93–94` establish the affine and projective tuple arities.
The unpacking and return in `optimized_bn128/optimized_curve.py:146–150`
and `optimized_bls12_381/optimized_curve.py:154–158` give the coordinate
order. `Affine` adds an explicit infinity variant to the coordinate
payload used by the mathematical interface.

| Raw role | Lean declaration | Complete local contract |
|---|---|---|
| Generic coefficient storage (R1) | `Weierstrass F` | `a` and `b` are independent supplied values in that order. |
| Affine model payload (R2), with pair arity from `typing.py:93` | `Affine F` | The infinity variant has no payload. The point variant retains both coordinates in order. |
| Raw homogeneous coordinate storage (R2), triple arity from `typing.py:94` | `Proj F` | Store the complete supplied `x`, `y`, `z`, including distinct triples with the same zero third coordinate. |

The types accept every `F : Type` without a field instance. The §7 storage
contracts precede the point interpretation and arithmetic.

### Supplied projective construction and negation

`STFSpec/Curve/Point.lean` supplies these three operations through the
Curve facade. Construction uses the supplied `0` and `1` literals.
Negation uses the supplied coordinate negation.

| Source or model requirement | Lean declaration | Complete local behavior |
|---|---|---|
| R2, py_ecc `optimized_bn128/optimized_curve.py:54–56`, `optimized_bls12_381/optimized_curve.py:62–64` | `Proj.infinity` | Construct `(1, 1, 0)`. Other zero-`z` triples remain distinct raw representatives. |
| R2's affine model and the unit-`z` embedding, with examples in py_ecc `optimized_bn128/optimized_curve.py:36–52`, `optimized_bls12_381/optimized_curve.py:36–60` | `Proj.ofAffine` | Map the affine infinity variant to `Proj.infinity`. Retain both supplied coordinates of a finite affine payload and set `z` to `1`. |
| R4, py_ecc `optimized_bn128/optimized_curve.py:158–160`, `optimized_bls12_381/optimized_curve.py:166–168` | `Proj.neg` | Negate `y`, retaining the exact `x` and `z`, including at `z = 0`. |

### Supplied raw projective predicates

`Curve/Point.lean` exports both tests through the Curve
facade. They use decidable equality of the supplied coordinates and a zero
literal. The on-curve test also uses the supplied addition and multiplication.

| Source or model requirement | Lean declaration | Complete local behavior |
|---|---|---|
| R2, py_ecc `optimized_bn128/optimized_curve.py:60–61`, `optimized_bls12_381/optimized_curve.py:68–69` | `Proj.isInfinity` | Test whether the third coordinate equals zero, including every raw triple with that coordinate. |
| R3 and the `a = 0` cases of py_ecc `optimized_bn128/optimized_curve.py:65–69`, `optimized_bls12_381/optimized_curve.py:73–77` | `Proj.isOnCurve` | Return true at infinity. On the other branch, compute the complete homogeneous equation with both supplied coefficients and compare the results. |

The general `a` term follows R3. The pinned source comparisons use
`a = 0` for BN254 and BLS12-381. The P-256 section below supplies the
separate raw affine predicate `P256.isOnCurve`. Full source refinement
remains open.

### Supplied raw projective doubling

| Source or model requirement | Lean declaration | Complete local behavior |
|---|---|---|
| Q122 and the `a = 0` cases of py_ecc `optimized_bn128/optimized_curve.py:79–91`, `optimized_bls12_381/optimized_curve.py:87–99` | `Proj.double` and `Proj.double_eq` in `Curve/Point.lean` | Apply the §7 polynomial with the supplied coefficient `a` and return its complete raw triple. The formula also determines every zero-`z` result. |

**External semantics.** The direct R10 and R11 operations are supplied.
The other source entries below describe the corresponding curve and
serialization operations.
- `py_ecc.optimized_bn128.optimized_curve.{add, multiply, normalize, b, b2,
  curve_order}` and `py_ecc.typing.Optimized_Point3D` (R2–R6);
- `py_ecc.optimized_bls12_381.optimized_curve.{add, multiply, normalize,
  b, b2, curve_order, G1, G2}`, `py_ecc.optimized_bls12_381.{add, multiply,
  curve_order}` (R2–R7);
- `py_ecc.bls.hash_to_curve.{map_to_curve_G1, map_to_curve_G2, clear_cofactor_G1,
  clear_cofactor_G2}` (R8);
- `py_ecc.bls.g2_primitives.{pubkey_to_G1, signature_to_G2}` and `py_ecc.bls.G2ProofOfPossession`
  (`KeyValidate` only) (R9); `eth_typing.bls.BLSPubkey`/`BLSSignature` are byte aliases;
- `spec256k1` (R10), modeled by the supplied `Secp256k1.recover` with bounded controls (§4);
- `cryptography.hazmat.primitives.asymmetric.ec`, `.hashes`, `.asymmetric.utils.Prehashed`,
  `cryptography.hazmat.backends.default_backend`, `cryptography.exceptions.InvalidSignature` and
  `Crypto.Util.asn1.DerSequence` (R11), modeled by the supplied `P256.verify` on the raw domain.

### Supplied raw projective addition

| Source or model requirement | Lean declarations | Complete local behavior |
|---|---|---|
| R4, Q122 and Q123, py-ecc 8.0.0 `optimized_bn128/optimized_curve.py:95–121`, `optimized_bls12_381/optimized_curve.py:103–129` | `Proj.add` and `Proj.add_eq` in `Curve/Point.lean` | When either third coordinate is zero, return the original operand selected by the right-zero precedence rule. Finite equality doubles the left triple. Equal cross-`x` with different cross-`y` returns canonical infinity. The other finite inputs use the grouped secant formula. |

### Supplied raw natural scalar multiplication

| Source or model requirement | Lean declarations | Complete local behavior |
|---|---|---|
| R5, R12 and Q127, py-ecc 8.0.0 `optimized_bn128/optimized_curve.py:125–135`, `optimized_bls12_381/optimized_curve.py:133–143` | `Proj.mulNat` and `Proj.mulNat_eq` in `Curve/Point.lean` | Return canonical infinity at zero and the supplied triple at one. Recurse on the doubled point and half the scalar. For even scalars return the recursive result. For odd scalars add the original point on its right. |

### Supplied raw subgroup test

| Source or model requirement | Lean declaration | Complete local behavior |
|---|---|---|
| R6, `alt_bn128.py:227–230`, `bls12_381/__init__.py:335,517` and `bls12_381_pairing.py:57,62` | `Proj.inSubgroup` in `Curve/Point.lean` | Multiply by the supplied natural order and test the result for infinity. On-curve admission occurs in the precompile callers. |

### Supplied raw projective normalization

| Source or model requirement | Lean declarations | Complete local behavior |
|---|---|---|
| R2, Q124, py-ecc 8.0.0 `optimized_bn128/optimized_curve.py:146–150`, `optimized_bls12_381/optimized_curve.py:154–158` and `fields/optimized_field_elements.py:127–142,305–323,352–375` | `Proj.toAffine`, `Proj.toXY` and their two §7 laws in `Curve/Point.lean` | Zero `z` selects the distinct infinity variant or zero coordinate pair. On a finite triple, use one supplied inverse and the two ordered products. |

### Supplied BLS map constants

`Curve/Internal/BlsMapConstants.lean` supplies the R8 fixed data in
`STFSpec.Curve.Internal.BlsMapConstants`. Source ranges below are in
py-ecc 8.0.0 `py_ecc/optimized_bls12_381/constants.py`, locked by EELS
`uv.lock:2236–2246` at `59c1473d`.

| Source data | Lean declarations | Complete local contract |
|---|---|---|
| G1 SSWU, lines 120–130 | `g1SswuA`, `g1SswuB`, `g1SswuZ`, `g1SqrtMinus11Cubed`, `g1SqrtExponent` | Four canonical residues and the unreduced exponent `(q − 3) / 4`. |
| G2 SSWU, lines 9–26 | `g2SswuA`, `g2SswuB`, `g2SswuZ`, `g2Etas`, `g2PositiveEighthRoots`, `g2SqrtExponent` | Three canonical pairs, two ordered four-pair sequences, and the unreduced exponent `(q² − 9) / 16`. |
| G1 11-isogeny, lines 133–308 | `g1IsoXNumerator`, `g1IsoXDenominator`, `g1IsoYNumerator`, `g1IsoYDenominator` | Rows of 12, 11, 16 and 16 residues. The private evaluator multiplies the evaluated x denominator by z (`optimized_swu.py:201–203`). The factor is not a coefficient. |
| G2 3-isogeny, lines 29–114 | `g2IsoXNumerator`, `g2IsoXDenominator`, `g2IsoYNumerator`, `g2IsoYDenominator` | Four rows of four canonical pairs. Keep the final `(0, 0)` of the x denominator. It affects homogeneous evaluation even though it vanishes in the affine polynomial. |

The row names give the source order. Each row starts at the constant
coefficient. Pairs list the constant and imaginary components in that order.
A literal too wide for one line is written as `join192 high low`, which is
`high * 2 ^ 192 + low`. The G1 and G2 map references also use it for their
control data, as do the EthPrecompiles MSM controls and the G1 subgroup proof
in EthPrecompilesMathlib.

### Supplied G1 map reference and canonical bridge

`Curve/Internal/BlsG1MapReference.lean` implements the R8 G1 reference over
canonical `PrimeFieldRef` residues. Its evaluator and field instance stay
private. `STFSpec.Curve.Internal.BlsG1MapReference.mapFpToG1CanonicalRef`
returns the same once-cleared triple to EthPrecompiles. Importing the Curve
facade makes the named bridge reachable. Source paths below are in locked
py-ecc 8.0.0 unless stated otherwise.

| Source | Lean declaration | Complete local behavior |
|---|---|---|
| `optimized_bls12_381/optimized_swu.py:118–122` | `sqrtDivision` | Form the powered candidate and test its complete square relation. |
| `optimized_bls12_381/optimized_swu.py:32–61` | `sswuG1Ref` | Repair the exceptional denominator before the root test. On a primary-root miss, update both the numerator and y. Match y to the input parity before multiplying y by the denominator. Return the complete auxiliary-curve triple. |
| `optimized_bls12_381/optimized_swu.py:173–212` | `isoMapG1Ref` | Reuse the same 15 z powers for descending Horner steps on the four ascending rows. Apply the extra x-denominator z multiplier and the y and z factors for the y rows before the final cross-products. Do not canonicalize a zero-z result. |
| `bls/hash_to_curve.py:146–158` | `mapToCurveG1Ref` | Compose SSWU and the isogeny without clearing. |
| `bls/hash_to_curve.py:161–167` and EELS `vm/precompiled_contracts/bls12_381/bls12_381_g1.py:148` at `59c1473d` | `mapFpToG1Ref` | Call the existing Q127 scalar multiplication once with `hEffG1` after the map. Retain the complete cleared triple. EthPrecompiles owns admission, payment and encoding. |
| R8 canonical G1 consumer bridge | `mapFpToG1CanonicalRef` | Forward the canonical residue to `mapFpToG1Ref` and return its complete once-cleared triple. |

### Supplied G2 map reference and canonical bridge

`Curve/Internal/BlsG2MapReference.lean` implements the R8 G2 reference on
canonical `PrimeFieldRef` pairs with quadratic coefficient −1. The raw
evaluator and field instances stay private. The named
`STFSpec.Curve.Internal.BlsG2MapReference.mapFp2ToG2CanonicalRef` bridge
supplies the same once-cleared triple to EthPrecompiles. Importing the Curve
facade also makes this bridge reachable. Source paths below are in locked
py-ecc 8.0.0 unless stated otherwise.

| Source | Lean declaration | Complete local behavior |
|---|---|---|
| `optimized_bls12_381/optimized_swu.py:125–148` | `sqrtDivision` | Try the four primary factors in source order. Return the first match, if any, and retain the original gamma for fallback. |
| `optimized_bls12_381/optimized_swu.py:66–115` and `fields/optimized_field_elements.py:435–450` | `etaRoot`, `sswuG2Ref` | Repair the exceptional denominator before the root test. On a primary miss, multiply the numerator by `z·t²` and take the first matching eta. For the fixed canonical field and table, the fourth eta is the match if the first three fail. Select the parity of c0 if it is nonzero and of c1 otherwise. Match y to the input parity before multiplying y by the denominator. |
| `optimized_bls12_381/optimized_swu.py:152–170` | `horner`, `isoMapG2Ref` | Share z, z² and z³ across the four descending Horner evaluations. Include the last zero coefficient of the x denominator and do not multiply that denominator by an extra z. Multiply the evaluated y numerator by y and y denominator by z, then take the three cross-products. Retain the raw zero-z result. |
| `bls/hash_to_curve.py:91–92` | `mapToCurveG2Ref` | Compose SSWU and the isogeny without clearing. |
| `bls/hash_to_curve.py:95–101`, `optimized_bls12_381/optimized_clear_cofactor.py:24–27` and EELS `vm/precompiled_contracts/bls12_381/bls12_381_g2.py:148–151` at `59c1473d` | `mapFp2ToG2Ref` | Call Q127 scalar multiplication once with `hEffG2` and retain the complete cleared triple. The caller's admission, payment and wire encoding are outside this module. |
| R8 canonical G2 consumer bridge | `mapFp2ToG2CanonicalRef` | Forward the canonical pair to `mapFp2ToG2Ref` and return its complete once-cleared triple. EthPrecompiles owns admission, payment and encoding. |

### Supplied signature error carrier

`Curve/SignatureError.lean` supplies the four nullary §5 constructors through
the Curve facade. The recovery wrapper reports `InvalidSignatureError` at the
curve test and converts the dependency's `ValueError` to the same exception
(`crypto/elliptic_curve.py:47–56,66–74`). The P-256 wrapper constructs the key
before its verification handler and converts `InvalidSignature` raised by
verification to `InvalidSignatureError` (`crypto/elliptic_curve.py:123–131`).
R10 and R11 govern the supplied direct recovery and verification operations.
The callers own the mappings of either result.

### Supplied BLS12-381 compression error carrier

`Curve/CompressError.lean` supplies the four R9 diagnostics through the
Curve facade. They name the compression-flag, infinity, canonical-coordinate
and curve-equation failures in locked py-ecc
`bls/point_compression.py:80–117` [V].

### Supplied private compressed G1 reference

`Curve/Internal/BlsG1CompressionReference.lean` implements the R9 G1 decoder
and key validator on exact 48-byte words over canonical `PrimeFieldRef`
residues. All its declarations stay private, so the Curve facade exposes no
operation from it. Source paths below are in locked py-ecc 8.0.0.

| Source | Lean declaration | Complete local behavior |
|---|---|---|
| `bls/point_compression.py:43–55,80–117` | `decompress` | Require the compression flag. Compare the infinity flag with a zero x, and reject a sign bit at infinity. Reject x at or above q. Recover y as `(x³ + 4)^((q + 1)/4)`, reject a failed square check and select y or its negation by the upper-half bit. |
| `bls/ciphersuites.py:113–125` and `bls/g2_primitives.py:34–35,54–56` | `keyValidate` | Accept exactly a decoded finite point in the order-r subgroup. `keyValidate_iff` states this condition. |

## 4. Tests

- **Effective cofactor constants.** `Conformance/Curve/BlsEffectiveCofactorsControls.lean`
  imports the Curve facade and checks both complete natural values and
  both bit widths. The full-value guards use decimal readbacks of the
  locked literals.

- **BLS map constants (R8).** `Conformance/Curve/BlsMapConstantsControls.lean`
  imports the internal data directly. It compares all 113 ordered residue
  slots and both full exponents to independently read locked py-ecc values,
  without reduction. It checks row lengths, both candidate orders, canonical
  bounds and exact widths. Negative controls distinguish a one-unit
  coefficient change, a component swap, either candidate reorder, an
  exponent change, an in-width noncanonical alias and an oversized residue.
  The pinned normal and optimized source comparisons also distinguish
  omitting the G1 x-denominator factor and trimming the G2 trailing zero
  on complete homogeneous triples. Those source-only observations do not
  test a Lean map or a precompile result.

- **Private G1 map reference (R8).** The owner module compares the complete
  SSWU, isogeny and cleared triples on the eight ordinary root and parity
  combinations, all three repaired inputs and eight isogeny-kernel inputs.
  The pinned source comparisons retain the full triples and distinguish
  missing repair, missing x-denominator z, absent or repeated clearing,
  missing fallback and parity chosen after scaling. Raw zero-z controls
  retain the complete isogeny result. Test-only normalization compares all
  128 bytes on three finite inputs and eight kernel inputs. Both indexed
  Amsterdam `isogeny_kernel_values.json` archive members agree on the
  eight calldata cases and the committed zero outputs. EthPrecompiles §4
  records complete normalized bytes and paid meters for the standalone entry.
  The owner-local controls cover the raw stages and selected inputs.

- **Private G2 map reference (R8).** Seventeen owner-local guards compare
  the complete SSWU, isogeny and cleared triples and all 256 output bytes.
  They cover the four primary roots, four eta candidates, denominator repair
  and both parities in each active coefficient lane. Three more guards check
  the literal zero isogeny triple and the 256 zero normalization bytes on
  raw zero-z inputs. The test-only byte observation follows EELS
  `vm/precompiled_contracts/bls12_381/__init__.py:554–591` at `59c1473d`.
  The normal and optimized source comparisons cover 70 distinct inputs,
  including the eight inputs from 16 valid fixture leaves in two Amsterdam
  archive members. The fixture `fp_map_to_inf` stays finite before clearing
  and reaches infinity only after clearing. These are direct observations,
  not block or guest replay. Mutation checks distinguish missing repair,
  missing eta four, sign after scaling, imaginary-first parity, a trimmed
  x denominator, an extra G1-style z factor, absent or repeated clearing
  and swapped output lanes. The standalone G2 entry uses the named bridge.
  EthPrecompiles §4 records the byte and meter controls for that caller.

- **BLS12-381 compression diagnostics.** `Conformance/Pairing/KzgErrorControls.lean`
  exercises all four constructors through the Curve facade and the KZG
  diagnostic payload.

- **Private compressed G1 reference (R9).** The owner module checks every
  flag triple at payloads 0 and 1, the canonical coordinate boundary at
  q − 1, q, q + 1 and 2³⁸¹ − 1, the square-check failure, both finite
  ordinate signs at x = 4 and all three output coordinates. Key
  validation is false on every decoder error, on canonical infinity and on
  the two finite points outside the subgroup. It is true on both signs of
  the generator and of its double.

- **Signature error carrier.** `Conformance/Curve/SignatureErrorControls.lean`
  imports the Curve facade. Four guards exercise the distinct nullary
  constructors. A private ordinary proof checks their order against the
  constructor recursor.

- **Direct secp256k1 recovery.** `Conformance/Curve/Secp256k1RecoveryControls.lean`
  compares all 64 bytes of six recovered keys through the Curve facade.
  It covers both parities with zero and maximal digests, the high-s parity
  counterpart, and explicit Euler, malformed scalar and infinity rejections.
  The pinned normal and optimized Python comparisons cover the eleven
  direct calls and preserve the complete successful keys. An additional
  Lean control checks Euler precedence when both `r` and `s` would reject.

- **Direct P-256 verification.** `Conformance/Curve/P256VerifyControls.lean`
  checks the complete R3 Boolean and R11 result on 17 inputs. The pinned
  comparisons cover the three forms of coordinate lift and their canonical
  partners, invalid-key precedence, both scalar bounds, an infinite sum,
  and success and failure with a finite result whose x exceeds n. The
  digest controls cover zero, n and the maximal 32-byte value.

- **Raw curve carriers.** `Conformance/Curve/PointCarrierChecks.lean`
  checks the exact constructors, arbitrary whole-field projections and
  reconstruction through the Curve facade, plus arbitrary affine payload
  observations and constructor distinction. Complete finite controls cover
  asymmetric coordinates, two coefficients with different values, and
  three distinct zero-third-coordinate triples. The pinned py-ecc source
  checks both tuple arities and every coordinate in BN254 and BLS12-381
  base and extension field payloads. These comparisons concern storage.
  Curve predicates, normalization and projective equivalence have their
  own R2 and R3 requirements.

- **Projective constructors and raw negation.** `PointCarrierChecks.lean`
  proves the complete results for arbitrary coordinate types through
  the Curve facade. Its interpreted controls cover both affine variants,
  canonical infinity, and asymmetric finite and zero-`z` triples.
  Locked py-ecc source controls in normal and optimized Python cover
  canonical infinity and all three negated coordinates for BN254 and
  BLS12-381 in G1 and G2. The comparison concerns the raw operations.

- **Projective predicates.** `PointCarrierChecks.lean` checks the exact
  signatures and the zero and nonzero branches through the Curve facade.
  Its integer controls distinguish both nonzero coefficient terms at a
  non-unit third coordinate. Locked py-ecc controls compare both Boolean
  results for canonical and other zero coordinates, scaled or negated
  generators, and off-curve inputs over BN254 and BLS12-381 in G1 and G2.
  The source runs use normal and optimized Python.

- **Raw projective doubling (Q122).** `PointCarrierChecks.lean` checks
  the exact signature through the Curve facade and uses `Proj.double_eq`
  with the three local zero-coefficient facts in §7. The interpreted
  integer controls check all three result coordinates for changed
  coefficients, a finite zero-`y` point and three zero-`z` inputs.
  The pinned comparison applies the facade operation to 40 raw triples
  in modular coordinate models for BN254 and BLS12-381 in G1 and G2.
  Source observations match in normal and optimized Python. The
  separate P-256 comparison checks 15 formula-derived triples and
  their normalized coordinates against pinned cryptography's affine
  observations, as scoped in §7.

- **Addition controls (Q123).** Private clients of the Curve facade
  derive both zero-coordinate branches and both finite equal-cross-`x`
  branches from `Proj.add_eq`. Complete interpreted controls exercise
  distinct zero-`z` operands in both orders, finite equality, the
  same-cross-`x` infinity result and the grouped secant result. The
  pinned comparison covers 44 complete raw triples in each source
  mode over BN254 and BLS12-381 in G1 and G2. The separate P-256
  comparison observes valid affine expectations (§7).

- **Natural scalar multiplication controls (Q127).** A private facade
  client checks the signature and derives the zero and one cases from
  `Proj.mulNat_eq` with arbitrary coordinate operations. Complete integer
  triples check finite doubling and odd addition, zero and one, the raw
  operand order at a noncanonical infinity and a scalar above `2^256`.
  The pinned comparison checks all coordinates for 32 cases in each
  Python mode over BN254 and BLS12-381 in G1 and G2. The cases include
  noncanonical infinity, scaled generators, off-curve inputs and wide
  scalars with the reference-field operations (§7).

- **Raw subgroup test (R6).** `PointCarrierChecks.lean` checks the
  signature through the facade and evaluates orders zero and one,
  canonical and noncanonical infinity, and a finite order-three example.
  The pinned comparison checks both Boolean results for curve membership
  and the supplied order over BN254 and BLS12-381 in G1 and G2. It includes
  valid off-subgroup points and a natural order above `2^256`.

- **Normalization controls (Q124).** Private clients of the Curve facade
  derive the two complete zero and finite results from the public laws.
  Interpreted controls include a supplied inverse, an asymmetric
  zero-`z` triple and a finite zero pair. The pinned comparison covers
  40 complete normalized pairs in each source mode over BN254 and
  BLS12-381 in G1 and G2. The separate ordinary reference-provider
  client binds its named zero locally (§7).

- **EEST fixture areas:** `byzantium/eip196_ec_add_mul` (6 files), `byzantium/eip197_ec_pairing`
  (11, including `ecpairing_fuzzed/invalid_g2_subgroup.json`), `prague/eip2537_bls_12_381_precompiles`
  (52, including `bls12_map_fp_to_g1/isogeny_kernel_values.json`, `bls12_pairing/*multi_inf*`),
  `cancun/eip4844_blobs` (`point_evaluation_precompile/*`: commitment/proof decompression),
  `osaka/eip7951_p256verify_precompiles` (12, including three Wycheproof files and
  `modular_comparison.json`), `frontier/precompiles/ecrecover`, `ported_static/stPreCompiledContracts2`
  (`*ecrecover*`), and every block with signed transactions or EIP-7702 authorizations
  (secp256k1 recovery through O7). Both `blockchain_tests` and its `blockchain_tests_engine` copies carry guest records (GAPS-CROSSCUTTING X5).
- **EELS unit tests:** none for `crypto/` at e1a316a0 [V].
- **`core` `#guard` cases** (F16: a `#guard` or `decide` cannot evaluate a term that reaches a `sorry` leaf, so each guard runs only once the operations it reaches are implemented):
  - typical: generators on curve; `r • G = ∞` for BN254 G1/G2 and BLS12-381 G1/G2; `G + 2G = 3G`
    (ZisK KATs, `ZiskAccel.lean:458`, `:516`); secp256k1 recovery of a key signed with a fixed
    secret (a vector generated in the pinned Python environment); Wycheproof P-256 valid vectors;
  - edge: for every zero-`z` representative `(1,1,0)`, `(0,0,0)`, or `(x,y,0)`,
    `toAffine inv0 P = .infinity` and `toXY inv0 P = (0, 0)`;
    `add P (neg P)`, for nonzero `P.z`, `add P P = double P`; `mulNat P 0`, `mulNat P r`, `mulNat P (2^256 − 1)`;
    MSM with all-zero scalars and with repeated points; `decompress` of `0xc0‖0⁴⁷` (infinity),
    of `0xe0‖…` (infinity with `a_flag`, rejected), of `x = q` (rejected), of `0x80‖0⁴⁷`
    (rejected by the flag rule); recovery with high `s`, `v` flipped;
  - adversarial: on-curve points outside the subgroup (BLS12-381 G1 and G2, BN254 G2; points
    from `invalid_g2_subgroup.json` and EIP-2537 `fail-*` vectors); SSWU exceptional inputs
    (`u = 0`, isogeny kernel values); P-256 `R.x ≥ n` cases (`modular_comparison.json`).
- **Differential checks (bug-finding):** against `py_ecc` for every operation on random valid
  and invalid points; against cryptography-specs `Bls/G1.lean`/`G2.lean` (Jacobian) and
  `Bls/HashToCurve.lean` (G2 only); against `spec256k1`/libsecp256k1 and `cryptography`/OpenSSL
  through a Python harness; against ZisK `curveAdd`/`curveDbl` (`ZiskAccel.lean:413–432`).

## 5. Interface

Public unless marked internal. Namespaces `STFSpec.Curve.*`.

```lean
-- Supplied raw short-Weierstrass data.
structure Weierstrass (F : Type) where
  a : F
  b : F
inductive Affine (F : Type) where                       -- public model
  | infinity
  | point (x y : F)

structure Proj (F : Type) where                          -- homogeneous projective; D7
  x : F
  y : F
  z : F
namespace Proj
def infinity {F : Type} [OfNat F 0] [OfNat F 1] : Proj F   -- supplied, (1, 1, 0) as py_ecc
def isInfinity {F : Type} [OfNat F 0] [DecidableEq F] : Proj F → Bool -- supplied, R2
def isOnCurve {F : Type} [OfNat F 0] [DecidableEq F] [Add F] [Mul F]
    (W : Weierstrass F) : Proj F → Bool                  -- supplied, R3
def ofAffine {F : Type} [OfNat F 0] [OfNat F 1] : Affine F → Proj F -- supplied
def toAffine {F : Type} [OfNat F 0] [DecidableEq F] [Mul F]
    (inv0 : F → F) (point : Proj F) : Affine F
def toXY {F : Type} [OfNat F 0] [DecidableEq F] [Mul F]
    (inv0 : F → F) (point : Proj F) : F × F
-- Q124, supplied. See §7 for both complete result equations.
def neg {F : Type} [Neg F] : Proj F → Proj F               -- supplied
def double {F : Type} [OfNat F 2] [OfNat F 3] [OfNat F 4] [OfNat F 8]
    [Add F] [Sub F] [Mul F] (curve : Weierstrass F) (point : Proj F) : Proj F
-- Q122, supplied. See §7 for the complete result equation.
def add {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (left right : Proj F) : Proj F
-- Q123, supplied. See §7 for the complete result equation.
def mulNat {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (point : Proj F) (scalar : Nat) : Proj F
-- Q127, supplied. See §7 for the complete result equation.
def inSubgroup {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (order : Nat) (point : Proj F) : Bool
-- R6, supplied.
-- Planned public MSM. The supplied internal kernel below carries the executable algorithm.
def msmReference (W) : List (Proj F × Nat) → Proj F      -- legible reference: Σ mᵢ • Pᵢ, any Nat scalars
-- executable: EIP-2537 scalars are exactly 256 bits (32 bytes, unreduced); the bounded type makes
-- dropping high bits impossible. Window width c ≥ 1; ⌈256 / c⌉ windows, the last one partial.
def msm (W) (c : Nat) (hc : 1 ≤ c) : List (Proj F × BitVec 256) → Proj F   -- R7 (k ≥ 1 enforced by caller)
def msmWindow (k : Nat) : {c : Nat // 1 ≤ c}              -- the chosen window width for k pairs (tuned)
def eqv : Proj F → Proj F → Bool                         -- projective equality (internal)
end Proj

-- Supplied internal MSM kernel (§§6–7), namespace STFSpec.Curve.Internal.MsmKernel.
def evaluate {R : Type} [Add R] [Zero R] (bits : Nat) (_positive : 0 < bits)
    (ps : List (U256 × R)) : R
theorem evaluate_map {R G : Type} [Add R] [Zero R] [Add G] [Zero G] (f : R → G)
    (mapZero : f 0 = 0) (mapAdd : ∀ a b, f (a + b) = f a + f b)
    (bits : Nat) (positive : 0 < bits) (ps : List (U256 × R)) :
    f (evaluate bits positive ps) = evaluate bits positive (ps.map fun (w, p) => (w, f p))
theorem evaluate_observed_eq {G : Type} [Add G] [Zero G] {R : Type} [Add R] [Zero R] (f : R → G)
    (mapZero : f 0 = 0) (mapAdd : ∀ a b, f (a + b) = f a + f b)
    (assoc : ∀ a b c : G, (a + b) + c = a + (b + c)) (comm : ∀ a b : G, a + b = b + a)
    (zeroAdd : ∀ p : G, 0 + p = p) (multiply : Nat → G → G)
    (mulZero : ∀ p : G, multiply 0 p = 0) (mulSucc : ∀ n p, multiply (n + 1) p = p + multiply n p)
    (bits : Nat) (positive : 0 < bits) (ps : List (U256 × R)) :
    f (evaluate bits positive ps) = ps.foldr (fun (w, p) sum => multiply w.toNat (f p) + sum) 0

-- instances
def Bn254.g1Curve : Weierstrass Bn254.Fq                 -- a = 0, b = 3
def Bn254.g2Curve : Weierstrass Bn254.Fq2                -- b = 3/(9+i)
def Bls12381.g1Curve : Weierstrass Bls12381.Fq           -- b = 4
def Bls12381.g2Curve : Weierstrass Bls12381.Fq2          -- b = 4(1+i)
abbrev Bn254.G1Proj := Proj Bn254.Fq
abbrev Bn254.G2Proj := Proj Bn254.Fq2
abbrev Bls12381.G1Proj := Proj Bls12381.Fq               -- EELS crypto/kzg.py `FQ`
abbrev Bls12381.G2Proj := Proj Bls12381.Fq2              -- EELS crypto/kzg.py `FQ2`
def Bn254.g1Gen Bn254.g2Gen Bls12381.g1Gen Bls12381.g2Gen : …

-- BLS12-381 fixed data are supplied only in Curve.Internal.BlsMapConstants (§3).
-- The library root imports the fixed data for coverage, not as a consumer interface.
-- Planned BLS12-381 hash-to-curve pieces (EIP-2537)
-- The private G1 and G2 references in §3 do not supply these interfaces.
def Bls12381.sswuG1 : Bls12381.Fq → Proj Bls12381.Fq           -- on the 11-isogenous curve (internal)
def Bls12381.isoMapG1 : Proj Bls12381.Fq → Bls12381.G1Proj      -- internal
def Bls12381.mapToCurveG1 (u : Bls12381.Fq) : Bls12381.G1Proj
def Bls12381.clearCofactorG1 (P : Bls12381.G1Proj) : Bls12381.G1Proj   -- mulNat P hEffG1
def Bls12381.mapToCurveG2 (u : Bls12381.Fq2) : Bls12381.G2Proj
-- mapToCurveG1/G2 = isoMap(sswu(u)), WITHOUT cofactor clearing (py_ecc naming).
def Bls12381.mapFpToG1 (u : Bls12381.Fq) : Bls12381.G1Proj  -- clearCofactorG1 (mapToCurveG1 u)
def Bls12381.mapFp2ToG2 (u : Bls12381.Fq2) : Bls12381.G2Proj -- clearCofactorG2 (mapToCurveG2 u)
-- Supplied consumer bridges on the canonical reference carriers (R8).
def STFSpec.Curve.Internal.BlsG1MapReference.mapFpToG1CanonicalRef
    (input : PrimeFieldRef STFSpec.Field.Bls12381.q) :
    Proj (PrimeFieldRef STFSpec.Field.Bls12381.q)

def STFSpec.Curve.Internal.BlsG2MapReference.mapFp2ToG2CanonicalRef
    (input : Fp2 (PrimeFieldRef STFSpec.Field.Bls12381.q)) :
    Proj (Fp2 (PrimeFieldRef STFSpec.Field.Bls12381.q))

def Bls12381.clearCofactorG2 (P : Bls12381.G2Proj) : Bls12381.G2Proj
-- Supplied effective cofactor constants (R8), STFSpec/Curve/BlsEffectiveCofactors.lean.
def Bls12381.hEffG1 Bls12381.hEffG2 : Nat

-- BLS12-381 ZCash compressed codec (R9). The error carrier is supplied.
inductive CompressError | noCFlag | badInfinity | xNotCanonical | notOnCurve
def Bls12381.G1.decompress : ByteArray → Except CompressError Bls12381.G1Proj  -- 48 bytes
def Bls12381.G2.decompress : ByteArray → Except CompressError Bls12381.G2Proj  -- 96 bytes
def Bls12381.G1.keyValidate (b : ByteArray) : Bool                             -- R9

-- Supplied ECDSA result carrier.
inductive SignatureError | notOnCurve | malformed | recoveredInfinity | invalid

-- Supplied direct recovery.
def Secp256k1.recover (r s : U256) (v : Bool) (msgHash : Hash32)
    : Except SignatureError Bytes64                      -- X‖Y (R10)

-- Supplied direct verification.
def P256.isOnCurve (x y : U256) : Bool                   -- R3, literal formula
def P256.verify (r s x y : U256) (msgHash : Hash32) : Except SignatureError Unit  -- R11

-- Planned ECDSA parameters.
def Secp256k1.b : Secp256k1.Fq
def P256.a P256.b : P256.Fq
def P256.curve : Weierstrass P256.Fq
```

`SignatureError` is local because `ethereum/exceptions.py` (`InvalidSignatureError`) belongs to
`EthBlock`/`EthFork`; callers map it. Recovery returns EthBase.Bytes64. Compressed codecs accept ByteArray and validate their exact size; fixed output widths use the D2 types.

## 6. Data structures

| Type | Representation | Model | Abstraction | Invariant | Persistence | Complexity |
|---|---|---|---|---|---|---|
| `Proj F` | three field elements, homogeneous (`py_ecc`) | `Affine F` restricted to curve points; Mathlib `W.Point` | `toAffine` (`z = 0 ↦ infinity`, else `(x/z, y/z)`) | `z = 0 ∨ isOnCurve` | immutable value | `add` ≈ 12M + 2S (py_ecc formula) [I]; §7 counts the written Q122 operations; one supplied `inv0` per finite Q124 call and zero on infinity |
| `Affine F` | inductive | itself | identity | on curve | immutable | — |
| scalar mult. | recursion on bits of `n` | `n • P` | — | — | — | `O(log n)` group ops; subgroup check ≈ 255 doublings |
| MSM | **executable:** dispatch on `k`. Below a small threshold (to be measured; the EIP-2537 discount table starts at no discount for `k = 1`), sum independent double-and-add scalar multiplications. Otherwise **Pippenger's bucket method**: split each 256-bit scalar (EIP-2537 scalars are *not* reduced mod `r`) into windows of `c` bits, `c ≈ ⌊log₂ k⌋` (tuned by measurement), accumulate points into `2^c − 1` buckets per window, combine each window by a running sum, then combine windows by `c` doublings. *Reference:* the list fold `Σ mᵢ • Pᵢ` | `Σ mᵢ • Pᵢ` | executable = reference (refinement obligation [F]: for **every admissible window width `c ≥ 1`** and every list of 256-bit scalars, `msm c hc xs = msmReference (xs.map (·.toNat))`; this covers the final partial window of `256 − c·(⌈256/c⌉ − 1)` bits and the small-input path) | `k ≥ 1` | — | Pippenger `O(k · 256 / c + 2^c · 256 / c)` group ops; naive `O(k · 256)`. EIP-2537's gas schedule states MSMs "must be performed by Pippenger's algorithm to have a speedup that results in a discount over naive implementation" ([EIP-2537](https://eips.ethereum.org/EIPS/eip-2537#gas-schedule)) |
| compressed bytes | `ByteArray` (48/96) | curve point or error | `decompress` | size | immutable | one `sqrt` |

**Supplied internal MSM kernel.** `STFSpec/Curve/Internal/MsmKernel.lean`
supplies the bucket method of the MSM row as `MsmKernel.evaluate`. It is
generic over any carrier with `Add` and `Zero`. For a positive width `c`,
it reads each full `U256` scalar in `⌈256 / c⌉` windows. Each window
scatters the points into an `Array` of buckets and combines them by a
running sum. Then `c` doublings join the windows. The kernel has no
small-input path and no window choice. The standalone BLS12-381 MSM
entries select the width with a private helper and use the reference
fold for one pair (EthPrecompiles §2.3). The public `Proj.msm`,
`Proj.msmReference` and `Proj.msmWindow` of §5 remain planned.

The initial choice follows `py_ecc` so that differential debugging can compare intermediate
triples (D7 "projective internally"). cryptography-specs uses Jacobian coordinates
(`Bls/G1.lean:23–25`) [V], and Mathlib has both `Projective` and `Jacobian` point types with
`AddCommGroup` instances (`AlgebraicGeometry/EllipticCurve/Projective/Point.lean:572`,
`Jacobian/Point.lean:588`) [V: Mathlib at CompPoly's pin v4.34.0]. Switching coordinates is a
representation replacement: only `toAffine`-commuting equations are re-proved.

## 7. Contract and laws

**Effective cofactor constants (supplied).** Section 3 fixes the complete
natural values. Neither constant has an input, effect or failure path.
The constants neither implement the clearing operations nor establish a
subgroup result.

**Internal BLS map constants (R8, supplied).** The §3 tables hold
canonical naturals below EthField's `Bls12381.q`. The largest occupied
bit width is 381. The two separate natural exponents have widths 379
and 758. Private ordinary proofs check `4 · e₁ + 3 = q` and
`16 · e₂ + 9 = q²`. No selected-field or public caller law follows
from the data checks.

**Private G1 and G2 map references (R8, supplied).** The definitions consume
only canonical reference residues or pairs, the fixed R8 data and Q127
operations. `mapFpToG1CanonicalRef` and `mapFp2ToG2CanonicalRef` forward to
their respective private evaluators. Each returns the raw cleared triple
after exactly one effective cofactor multiplication. The §4 branch controls
check the complete triples and separate the effective cofactor step from
the isogeny. All-input Lean correspondence with source triples, tracked
group membership proofs and an all-input wire law remain open. The bounded
controls do not establish a production backend, a replacement law or C1–C4.

**Direct secp256k1 recovery (supplied).** R10 applies to the complete
typed signature and digest domain. The reference uses the existing
residue operations over `p` and `n`, the raw curve operations and the
fixed-width byte model. Private proofs check the source Euler equation,
the word bound of its input, the square and requested parity of the
selected ordinate, and the numeric encoding of both 32-byte coordinates.
The concrete field interpretation, group correctness and recovery
completeness are separate obligations below.

**Direct P-256 verification (supplied).** Q128 applies the literal R3
check before selecting the key residues. The verifier uses the reference
residue operations over p and n and the existing raw projective
operations. Private equations check key rejection even when the scalars
are invalid, and scalar rejection after an accepted key. The FIPS
correspondence remains the separate mathematical law below.

**Internal MSM kernel laws (supplied).** `MsmKernel.evaluate_map`
transports one evaluation along any map that preserves zero and addition.
The equation is exact on raw values and needs no law of the source carrier.
`MsmKernel.evaluate_observed_eq` observes the evaluation through a map `f`
that preserves zero and addition, in a model that is associative and
commutative with a left zero. If the model scalar action
satisfies `multiply 0 p = 0` and `multiply (n + 1) p = p + multiply n p`,
the observed result is the right fold of `multiply mᵢ (f Pᵢ)` over the
input list. The proof covers every positive width and every `U256` scalar.
EthCurveMathlib applies these laws to the BLS12-381 coordinate models, and
EthPrecompilesMathlib uses the result for the standalone MSM entries.

**Raw carrier laws (supplied).** Constructing a coefficient record or
projective triple stores each field independently. Reconstructing from
the projections returns the original record. The affine constructors
are disjoint, and the point constructor retains both coordinates.
These private clients apply to every well-typed payload. For raw
projective storage, equality of triples entails equality of each
coordinate. R2 owns the later projective interpretation of a zero third
coordinate.

**Raw point operation laws (supplied).** Private clients prove the complete
`(1, 1, 0)` result and both `Proj.ofAffine` branches. Negation of any raw
triple returns `(P.x, -P.y, P.z)` with no validity premise. The affine
group interpretation remains a separate requirement.

**Raw predicate laws (supplied).** `Proj.isInfinity_iff` equates its true
result with the supplied third coordinate being zero. `Proj.isOnCurve_eq`
gives one complete equation. It returns true at zero; otherwise it
decides `y * y * z = x * x * x + a * x * (z * z) + b * (z * z * z)`,
over the supplied operations. This is the raw homogeneous condition.
The affine-model equivalence remains a separate requirement.

**Raw doubling (Q122, supplied).** `Proj.double` accepts every supplied
curve and projective triple. It uses the supplied operator instances
and reads the coefficient `curve.a`. It evaluates the formula even at
zero `z`, so the raw result is the formula's complete triple. The
local `b` below is the product of point terms. The curve's coefficient
`curve.b` is independent of it and unused. This is the sole public
equation.

```lean
theorem Proj.double_eq {F : Type} [OfNat F 2] [OfNat F 3] [OfNat F 4] [OfNat F 8]
    [Add F] [Sub F] [Mul F] (curve : Weierstrass F) (point : Proj F) :
    Proj.double curve point =
      let w := 3 * point.x * point.x + curve.a * (point.z * point.z)
      let s := point.y * point.z
      let b := point.x * point.y * s
      let h := w * w - 8 * b
      let ss := s * s
      ⟨2 * h * s, w * (4 * b - h) - 8 * point.y * point.y * ss, 8 * s * ss⟩
```

With `curve.a = 0`, the local identities
`0 * (point.z * point.z) = 0` and
`(3 * point.x * point.x) + 0 = 3 * point.x * point.x` reduce the
equation to the complete pinned `py_ecc` triple. The comparison
includes raw zero-`z` and off-curve inputs over the BN254 and BLS12-381
base and quadratic extension fields. See py-ecc 8.0.0
`optimized_bn128/optimized_curve.py:79–91` and
`optimized_bls12_381/optimized_curve.py:87–99`.
The callable operation and its equation require only the instances
shown above. The source comparison uses the local zero identities.

The equation specifies 19 multiplication, three subtraction and one
addition applications, with the shown grouping. It reuses `ss`.
These counts describe the written operations. A fixed-curve
specialization and its cost on the actual providers remain open.

The separate P-256 comparison observes affine doubles from pinned
`cryptography` on valid scalar-derived points. It compares normalized
results from the Q122 polynomial, whose raw triples come from the
polynomial itself. Valid point preservation, the R4 group-law proof and P-256
verification remain open.

**Raw normalization (Q124, supplied).** Each operation accepts every
supplied triple and total inverse. Use the existing infinity predicate
to select the zero-`z` branch. At zero, return the infinity variant
for `toAffine` and the zero pair for `toXY`. On nonzero `z`, bind the supplied
inverse once and multiply each stored coordinate by that inverse.
The finite constructor is retained even if the resulting pair is zero.
The shared branch and coordinates are private.

```lean
theorem Proj.toAffine_eq {F : Type} [OfNat F 0] [DecidableEq F] [Mul F]
    (inv0 : F → F) (point : Proj F) :
    Proj.toAffine inv0 point =
      if point.z = 0 then .infinity else
        let iz := inv0 point.z
        .point (point.x * iz) (point.y * iz)

theorem Proj.toXY_eq {F : Type} [OfNat F 0] [DecidableEq F] [Mul F]
    (inv0 : F → F) (point : Proj F) :
    Proj.toXY inv0 point =
      match Proj.toAffine inv0 point with
      | .infinity => (0, 0)
      | .point x y => (x, y)
```

These are the two public raw normalization laws. On a reached finite
triple, the local source comparison needs each quotient to equal the
corresponding ordered product with the selected inverse. The source's
two divisions also give the zero pair on the intended base and
quadratic fields at zero `z` (§3). Those observations do not impose
identities on every raw inverse or multiplication instance.

A reference caller uses the existing equality and multiplication
instances and the named `PrimeFieldRef.inv0`. It binds the numeral
from the named `PrimeFieldRef.zero` locally. The following caller has
`[FieldModulus p]` and `point : Proj (PrimeFieldRef p)`.

```lean
letI : OfNat (PrimeFieldRef p) 0 := ⟨PrimeFieldRef.zero⟩
Proj.toXY PrimeFieldRef.inv0 point
```

Use the same local binding for `toAffine`. The finite computation
agrees with reference division on raw composite nonunits as well as
units. The actual field interpretation and compiled cost remain open.

**Raw addition (Q123, supplied).** Apply the ordered branches below
to every supplied triple. When the right triple has zero `z`, the result
is the original left triple, including when both inputs have zero `z`.
Otherwise a zero-`z` left triple returns the original right triple.
With both third coordinates nonzero, compare the cross-coordinate
products. Equality in both gives the Q122 result on the supplied
left triple, even when the right triple uses a different scale.
The equal-cross-`x`, unequal-cross-`y` branch returns canonical
infinity. The same rules apply to malformed raw finite triples.

```lean
theorem Proj.add_eq {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (left right : Proj F) :
    Proj.add curve left right =
      if right.z = 0 then left else
      if left.z = 0 then right else
        let u1 := right.y * left.z
        let u2 := left.y * right.z
        let v1 := right.x * left.z
        let v2 := left.x * right.z
        if v1 = v2 then
          if u1 = u2 then Proj.double curve left else Proj.infinity
        else
          let u := u1 - u2
          let v := v1 - v2
          let vSquared := v * v
          let t := vSquared * v2
          let vCubed := v * vSquared
          let w := left.z * right.z
          let a := u * u * w - vCubed - 2 * t
          ⟨v * a, u * (t - a) - vCubed * u2, vCubed * w⟩
```

The local `a` is the secant intermediate. The supplied `curve.a` is
read by doubling on the equality branch. This is the sole public raw
addition law. The pinned source tests a left-or-right zero condition
before its right-zero selection. The equation preserves the raw
result rule with the right test first in Lean. On the finite equality
branch, source correspondence uses Q122's local zero-coefficient
identities at the selected `a = 0` source fields. The other branches
retain the exact grouping and use the intended field operations.
See the pinned dependency locations in §3.

Finite P-256 comparisons use `cryptography` for affine expectations.
The formula supplies its own raw triples. EthCurveMathlib §§5 and 7
prove valid-point preservation and the R4 group equation over a supplied
Mathlib field. The concrete field handoffs and their curve premises remain open.

**Raw natural scalar multiplication (Q127, supplied).** Zero returns
canonical infinity. One returns the original triple, including a
noncanonical zero-`z` representative. At a larger scalar recurse on the
doubled point and half the scalar. The half is strictly smaller. Use
the recursive result directly at even scalars. At odd scalars it is
the left addend, with the original point on the right.

```lean
theorem Proj.mulNat_eq {F : Type} [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3]
    [OfNat F 4] [OfNat F 8] [DecidableEq F] [Add F] [Sub F] [Mul F]
    (curve : Weierstrass F) (point : Proj F) (scalar : Nat) :
    Proj.mulNat curve point scalar =
      if scalar = 0 then Proj.infinity else
      if scalar = 1 then point else
        let half := Proj.mulNat curve (Proj.double curve point) (scalar / 2)
        if scalar % 2 = 0 then half else Proj.add curve half point
```

This is the sole public raw scalar multiplication law. It uses the
supplied operation dictionaries with no point-validity or field-law
premise. The branch order and operand order follow py-ecc 8.0.0
`optimized_bn128/optimized_curve.py:125–135` and
`optimized_bls12_381/optimized_curve.py:133–143`. Agreement at the
pinned fields uses the local addition and doubling correspondence
above. EthCurveMathlib §7 proves the R5 valid-point group equation
over a supplied field. Concrete provider handoffs, resource adequacy
and measured cost remain open.

**Raw subgroup test (R6, supplied).** The definition applies
`Proj.isInfinity` to `Proj.mulNat curve point order`. At order zero
the scalar result is canonical infinity. At order one the Boolean result
is the infinity test on the supplied point. The precompile callers
establish curve membership. `Proj.inSubgroup_iff` proves the supplied-field
equivalence to annihilation by the multiplier (EthCurveMathlib §7).
Concrete subgroup claims also require the group premises below. Instead
of `Proj.inSubgroup`, the standalone G1 MSM decoder uses an endomorphism
comparison.
EthPrecompiles §7 records its proved agreement with `Proj.inSubgroup`
at the subgroup order on every on-curve BLS12-381 G1 point.

The commuting equations below assume the invariant and apply to
each curve instance. Both `toAffine` and `toXY` use the selected
field's inverse.
- [C] `isOnCurve P ↔ toAffine P ∈ W` (with `∞` always on the curve).
- [C] `toAffine (neg P) = −toAffine P`; `toAffine (double P) = 2 • toAffine P`;
  `toAffine (Proj.add W P Q) = toAffine P + toAffine Q`; invariant preserved by all three (cf.
  cryptography-specs `Proofs/Bls/G1Group.lean` `toPoint_add`, `valid_add` for Jacobian G1 [V]).
- [C] `toAffine (Proj.mulNat W P n) = n • toAffine P`; `toAffine (msm l) = Σ (m • toAffine P)`.
- [C] `inSubgroup r P ↔ r • toAffine P = 0` under the supplied-field
  premises in EthCurveMathlib §5. With `r` prime, the equivalence to
  membership in `⟨G⟩` uses a generator of order `r`, `#E = h·r`,
  and `r ∤ h` [I: needs group orders].
- [C] `toXY P = (0, 0)` iff `P` is infinity, for BN254 and BLS12-381 (because `(0, 0)` is not on
  those curves) — needed by the EVM decoders' "all-zero means infinity" rule.
- [C] `mapToCurveG1 u` is on `E` and `clearCofactorG1` maps `E(Fq)` into G1; same for G2.
- [C] `decompress (compress P) = .ok P'` with `toAffine P' = toAffine P` for valid `P`; projective representatives need not be equal. `decompress` is total (cryptography-specs has
  `uncompress_compress` for G1 [V]).
- [C] `recover r s v e = .ok Q → ECDSA.verify (decodePublicKey Q) e r s` and the parity of the recovered `R.y` is `v`. Completeness requires a recovery-compatible signature: nonzero in-range `r,s`, a nonzero signing nonce, and the ephemeral point's `x = r < n`, since a Bool recovery id cannot select the `x = r + n` branch. Honest signing alone is insufficient for this converse.
- [C] `P256.verify r s x y e = .ok () ↔ FIPS186.verify (x, y) e (r, s)` on inputs that pass the
  `p256verify` prechecks.
- [T] all functions total (bit recursion; fixed isogeny degrees).
- [R] ZisK bridge: for affine inputs with `x₁ ≠ x₂`, `toXY (add P Q) = curveAdd q x₁ y₁ x₂ y₂`;
  for `y ≠ 0`, `toXY (double P) = curveDbl q x y` (`ZiskAccel.lean:413`, `:420`), for secp256k1,
  BN254 and BLS12-381 G1.
- [S] (statements only, in `EthCurveMathlib`/`EthSecurity`): ECDSA existential unforgeability for
  secp256k1 and P-256 is an *assumption*; the spec proves nothing about it.

**Derived laws** used by `EthPairing` and `EthPrecompiles`: the group structure on the model,
`n • P = (n mod r) • P` on the order-`r` subgroup, and "decode, operate, encode" results are
representation-independent.

### Informal correctness argument

**Claim.** On valid inputs, point operations refine the affine group model, and external encodings, maps and ECDSA operations reproduce their specified observations and rejection cases.

**Premises.** EthField laws, nonsingularity, the exact curve/twist parameters and subgroup facts, and the recovery-compatible signature domain where recovery completeness is claimed.

**Argument.** For homogeneous coordinates the equation is Y²Z = X³ + aXZ² + bZ³. Split addition into infinity, inverse, doubling and ordinary cases; after normalisation each formula gives the corresponding affine result. Bit induction lifts addition correspondence to scalar multiplication. Equality and decompression compare affine points, not raw projective coordinates. Compressed decoding checks flags, canonical x, the square root and sign in reference order, with a separate infinity case. SSWU and the isogeny require their exact constants and sign choice; cofactor clearing then establishes subgroup membership. The mapToCurve functions intentionally stop before clearing; the EVM wrappers clear exactly once. ECDSA verification follows the standard scalar equation. Boolean recovery parity selects x = r and therefore does not prove completeness for signatures needing x = r + n.

**Open obligations.** Formula identities, subgroup orders, SSWU sign/exception cases and compiled dependency error behaviour remain obligations. An on-curve/subgroup result alone does not prove the byte-exact mapping required by EIP-2537.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Depends on:** `EthField`
- **Used by:** `EthPairing`; `EthPrecompiles` (transitively, for ECRECOVER, ECADD/ECMUL,
  EIP-2537 and P256VERIFY); `EthCurveMathlib`. **Also needed by** transaction sender recovery
  (`transactions.py` `recover_sender`) and EIP-7702 authority recovery
  (`vm/eoa_delegation.py:151`), through the applied D26 dependency: `EthVmRunner` imports `EthCurve` directly, and `EthBlock` reaches it transitively (D26, accepted 2026-09-28).
- **Seams.** Consumes `EthField` laws only (never limbs). Guarantees invariant preservation for inputs satisfying the stated validity premises, and that ECDSA functions are total on all `U256` inputs.

## 9. Open decisions

- **D7** (curve coordinates): homogeneous projective, following `py_ecc`, is the initial choice;
  Jacobian (cryptography-specs, EFD) is a representation replacement. Needs the pairing/MSM
  benchmarks named in D7.
- **D15**: cryptography-specs supplies Lean BLS12-381 G1/G2 and G2 hash-to-curve, but no G1 SSWU
  (11-isogeny), no BN254, no secp256k1/P-256; its toolchain is v4.29.1 [V].
- **D6** (provisional): fast fields for scalar multiplication. The width is settled (carry-preserving
  `Wide8`/`W12`, `EthField` §6; DECISIONS Q39). A Montgomery backend prototype measured `Wide8` at about 20–35×
  slower than native ecrecover, and located the remaining gap here, in curve-level algorithms:
  Shamir/Straus for `u₁G + u₂R`, wNAF with a precomputed `G` table, GLV for secp256k1
  (`EthField` §6).
- **D12**: all three deliverables — executable (this spec), correctness (`EthCurveMathlib`),
  security (ECDSA assumptions stated in `EthCurveMathlib`/`EthSecurity`).
- **D18** (accepted): EIP-2537's MSM gas discount assumes a Pippenger-class algorithm, so naive
  MSM (k independent scalar multiplications) is **not performance-appropriate** by default. It is
  allowed only with a recorded D18 justification, using the `k = 128` pair case as the reproducer.
  The preferred executable is Pippenger, with naive MSM as the legible reference and an equality
  proof.
- Reuse conditions for cryptography-specs (NEW-CRYPTO-8): DECISIONS Q45, with D15.
- secp256k1 recovery for `EthBlock` and the EIP-7702 authority check (NEW-CRYPTO-1): resolved by
  D26 (accepted), DECISIONS Q38.
- **Open: specification basis for third-party signature libraries** (NEW-CRYPTO-4, DECISIONS B13/Q41):
  scheduled, not settled. A compiled prototype of the interfaces kept `secp256k1Recover` as a leaf, so it did not
  decide the recovery/verification basis.

## 10. Gaps

- **BLS12-381 compressed points (R9).** The supplied compression diagnostics
  and the private G1 reference cover decoding and key validation on exact
  48-byte inputs over natural-reference residues. The public `ByteArray`
  decoder and key validator, concrete backend correspondence, general G2
  decoding and executable KZG integration remain open.

- **ECDSA operations.** Sections 3–5 supply the signature error carrier,
  direct secp256k1 recovery, and raw P-256 predicate and verification
  with bounded controls. Full mathematical correspondence, public concrete
  field aliases, measured cost and caller routing remain open.

- **Raw curve data and operations.** `Weierstrass`, `Affine`, `Proj`,
  projective construction, raw negation, raw doubling and both projective
  predicates are supplied in §§3–5 and 7. R6 supplies the raw subgroup test.
  EthCurveMathlib §§5 and 7 prove its supplied-field equivalence and own
  the commuting laws. Named curve parameters and instances, concrete
  subgroup admission and the remaining raw group operations are open.

- **Raw projective addition (Q123).** The §5 operation, sole §7
  equation and complete controls in §4 are supplied. EthCurveMathlib §7
  proves the generic R4 group equation. The concrete field handoff and
  measured performance remain open.

- **Raw natural scalar multiplication (Q127).** The §5 operation and
  its sole complete raw law in §7 are supplied with the complete
  controls in §4. EthCurveMathlib §7 proves the supplied-field equation.
  The concrete source field bridge, resource adequacy and measured cost
  remain open.

- **MSM (R7, D18).** §§5–7 supply the internal bounded kernel and its
  two laws. The standalone BLS12-381 entries in EthPrecompiles use it.
  The public `Proj.msm`, `Proj.msmReference` and `Proj.msmWindow` remain
  open, and so does the refinement obligation in §6.

- **Raw projective normalization (Q124).** The §5 operations, both §7
  laws and the controls in §4 are supplied. The actual provider
  bridges for concrete fields and measured cost remain open. EthCurveMathlib §7 records the point map.

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **API alignment** (§8): the dependency now reaches `EthCurve`; recovery uses `Bool` parity and `Bytes64`, with explicit conversions in the block and runner adapters.
- **P-256 verification (Q128).** R3 and R11 supply the raw predicate
  and verification. The standalone P256VERIFY entry supplies the ordered
  Amsterdam caller (EthPrecompiles §§3 and 7). Group correspondence,
  cross-build host coverage, table and runner wiring and measured costs
  remain open.
- **Raw projective doubling (Q122).** The §5 operation and sole ordinary
  §7 equation are supplied. Section 4 checks the complete pinned
  zero-coefficient triples. EthCurveMathlib §7 proves the group equation over a supplied field.
  Actual field integration, fixed-curve specialization and measured cost remain open.
  The polynomial admits the P-256 coefficient. The concrete P-256 group
  handoff and agreement of addition on valid points remain open.
- **Group orders unproved.** Cofactor-1 for BN254 G1 and secp256k1/P-256, `#E(Fq) = h₁·r` and
  the G2 twist orders for BLS12-381 are standard facts with no Lean proof and **no known proof
  strategy** in Mathlib (no point-counting or CM machinery). `r • G = ∞` for generators is
  checkable by computation (cryptography-specs `Proofs/Bls/G1Order.lean` does it for BLS12-381 G1
  [V]).
- **SSWU and isogeny execution and proofs.** The fixed data are supplied, and
  both private references execute their literal SSWU and isogeny (§3).
  The canonical G1 and G2 bridges supply the standalone EthPrecompiles entries.
  Field installation, public curve map interfaces, all-input correspondence
  of the homogeneous coefficients, sign and exception proofs, and an
  all-input byte-exact mapping law remain open.
- **Effective cofactor clearing (R8).** Both constants and the single
  multiplication in each private reference are supplied (§3). The standalone
  entries supply local wire and wrapper composition through the named bridges.
  Public curve operations, tracked subgroup proofs and whole-precompile cost
  gates remain open. EELS
  and py-ecc multiply by `h_eff`. Cryptography-specs uses the ψ
  endomorphism (`HashToCurve.lean:224–245`) [V]. The equivalence of that
  G2 algorithm with multiplication by `h_eff` on `E'(Fq2)` remains
  unproved here.
- **`Fp2` square-root choice** for `G2.decompress` is unspecified beyond `py_ecc`; only the trusted
  setup constant uses it.
- **Recursion-depth host limits (O12):** `py_ecc` `multiply` recurses once per scalar bit (636 for
  `H_EFF_G2`) inside an EVM call stack. The guest-process recursion limit is **100,000**, because
  `py_ecc/__init__.py:13` raises it (`ethereum/__init__.py:29–30` alone sets 12,288) [V; also observed by running the pinned EELS guest]. Whether any reachable call depth can turn this into `RecursionError` (which is not an
  `ExceptionalHalt` and would escape to the block-level handler) is unverified; see
  `STFSpec/informal/DISCREPANCIES.md` DISC-001.
- **EEST coverage is thin** for ECRECOVER edge cases (only `frontier/precompiles` and
  `stPreCompiledContracts2`), and `ported_static/stZeroKnowledge` (BN254) exists in the EEST sources
  but is **absent** from the zkevm fixture corpus [V: fixture index vs. `tests/ported_static/`].
- **ECDSA security statements** have no owner beyond "stated as assumptions"; VCV-io has no
  ECDSA/EC definitions [V: a case-insensitive grep of VCV-io at `f5119c6` finds no secp256k1, ECDSA or Weierstrass curves].
