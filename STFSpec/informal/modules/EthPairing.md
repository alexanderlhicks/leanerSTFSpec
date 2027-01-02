# `EthPairing`: BN254 and BLS12-381 pairings, pairing checks and KZG verification

*Status: informal specification, draft. The private BN254 reference predicate, KZG G1 wire constants, setup bytes and the private setup reference certificate are supplied, along with private fixed-width KZG input preparation and check composition. Date: 2027-01-01. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: interface findings F16 (DECISIONS §3) · gate: [REVIEW §3](../REVIEW.md) · decisions: D6, D7, D12, D15, D18, D21 · questions: B13/Q40/Q42, Q39, Q44, Q45, Q147.*

Tags: **[V]** verified against pinned source or by running the pinned dependency; **[I]**
inference, not yet checked. Line numbers without a path refer to `src/ethereum/crypto/kzg.py`;
`py_ecc` paths are relative to `site-packages/py_ecc/` (py-ecc 8.0.0).
EELS `file:line` citations are at `59c1473d` except where marked and those listed in
`STFSpec/informal/citation-remap-manual.txt`, which are still at `e1a316a0`
(`tests-zkevm@v21.0.0`); verified observations are at `e1a316a0` unless marked as at
`59c1473d` (GAPS-CROSSCUTTING X16).

## 1. Purpose

`EthPairing` defines the reduced Tate-style (optimal ate) pairings of BN254 and BLS12-381, the
multi-pairing **check** "the product of pairings equals one" used by ECPAIRING (EIP-197) and
BLS12_PAIRING_CHECK (EIP-2537), and single-point KZG proof verification (`verify_kzg_proof`,
EIP-4844) with its input validation. It is layer L0 (ARCHITECTURE §2), the top of the crypto
stack, used only by `EthPrecompiles`. Per the isolation rule (ARCHITECTURE §5.2) no opcode proof depends on it.
The public checks and KZG verification expose the pairing predicate in R3 (DECISIONS Q40).
A replacement must establish the same Boolean contract on the admitted inputs.

## 2. Requirements

**R1. BN254 pairing** (`optimized_bn128/optimized_pairing.py:228–243`) [V]:
`pairing(Q, P)` with `Q ∈ E'(Fq2)`, `P ∈ E(Fq)`, argument order (G2, G1). It raises `ValueError`
if either point is off its curve (callers have already checked, `alt_bn128.py:80`, `:134`), returns
`FQ12.one()` if either is infinity, and otherwise twists `Q` into `FQ12` before the optimal-ate
Miller loop. The loop count `29793968203157093288 = 6u + 2` uses signed digits and two Frobenius
correction lines `Q₁` and `−Q₂`. The final step is the plain power `f^((q¹² − 1)/r)`.

**R2. BLS12-381 pairing** (`optimized_bls12_381/optimized_pairing.py:183–246`) [V]: same
interface; Miller loop over `|x| = 0xd201000000010000` (binary, no `−1` digits, no Frobenius
lines, no conjugation for the negative sign of `x`); `f = f_num / f_den`; final exponentiation by
the easy part (`p⁶ − 1`, `p² + 1` via Frobenius tables) and then `^((q⁴ − q² + 1)/r)`. Because the
sign of `x` is ignored, `py_ecc`'s value may be the inverse of the textbook optimal ate pairing
[I]. Applying the R3 replacement argument requires the concrete relationship to be proved.

**R3. Observability and admissible pairings.** The EVM observes pairings **only** through:
- ECPAIRING: `∏ᵢ pairing(Qᵢ, Pᵢ) = 1` (each factor fully reduced, `alt_bn128.py:220–237`) [V];
- BLS12_PAIRING_CHECK: the same over BLS12-381 (`bls12_381_pairing.py:50–70`) [V];
- KZG: `final_exponentiate(ML(Q₁, P₁) · ML(Q₂, P₂)) = 1`, one final exponentiation of the product
  of Miller loops (`:115–124`) [V].

Every point reaching these checks is in the order-`r` subgroups G1 and G2 (subgroup checks in
`alt_bn128.py:227–230`, `bls12_381_pairing.py:57`, `:62`; `KeyValidate` for KZG, R6; fixed
generators; the setup constant, R7). EthPairingMathlib §7 proves that two
bilinear models agree on the product-to-one test when the reached points have
coordinates in the selected prime-order generator spans and each generator
pair has a nonidentity value.
An implementation may use another pairing convention once its product check is proved equal to
this model on the admitted inputs (DECISIONS Q40). The proof can establish the bilinearity and
generator nonidentity premises of EthPairingMathlib §7 for the reference and the replacement on
the same groups. Exact field values remain useful in local differential checks.

**R4. Infinity.** A pair with either point at infinity contributes `1` (R1, R2). The empty input
is handled by the caller (ECPAIRING accepts it and returns 1; EIP-2537 rejects it before
pairing).

**R5. `verify_kzg_proof(commitment, z, y, proof)`** (`:127–149`) must:
1. assert the four byte lengths `48, 32, 32, 48` (`:139–142`); always true from
   `point_evaluation`, which slices a 192-byte input (`point_evaluation.py:44–51`) [V];
2. validate the commitment (`bytes_to_kzg_commitment`, `:88–93`), then `z` and `y`
   (`bytes_to_bls_field`, `:96–104`), then the proof (`:107–112`). `EthField` owns the untyped
   decode `PrimeFieldRef.ofBytesBE?`, and EthPairing supplies the private 32-byte KZG adapter
   (§3, "Supplied private KZG input reference"). Argument evaluation order is commitment, z,
   y, proof, and **all failures are `AssertionError`s**, which the caller maps to one error
   (`point_evaluation.py:59–62`), so the order is unobservable;
3. compute (`verify_kzg_proof_impl`, `:152–176`)
   `X − z := [τ]G2 + [(r − z) mod r]G2`, `P − y := C + [(r − y) mod r]G1`, and return
   `FE(ML(−G2, P − y) · ML(X − z, π)) = 1`, i.e. `e(C − [y]G1, −G2) · e(π, [τ − z]G2) = 1`.

**R6. G1 validation for KZG** (`validate_kzg_g1`, `:77–85`) [V]: accept iff the 48 bytes equal
`G1_POINT_AT_INFINITY = 0xc0 ‖ 0⁴⁷` exactly, or `KeyValidate` succeeds (`EthCurve` R9:
decompresses, is not infinity, is in G1). Hence the only accepted infinity encoding is the
canonical one; `0xe0…` and non-zero-padded infinity encodings are rejected.

**R7. Trusted-setup constant (Q42).** EELS uses
`signature_to_G2(KZG_SETUP_G2_MONOMIAL_1)` (`:62`, `:164`) on each reached verification
and performs no subgroup check at that call [V]. `Kzg.setupG2Monomial1Bytes` retains the exact
96-byte literal. `Kzg.tauG2` stores its exact decoded projective point using the field provider's
canonical constructors. Match all six canonical coefficients, in real then imaginary order for
each coordinate, including `z = (1, 0)`.

The private ordinary certificate relates the pinned bytes to the complete normalized point.
It checks both canonical x limbs, the flags, the ordinate equation and sign, and exact
recompression. In the corresponding quadratic field, the fixed square and sign determine
the ordinate. Prove that the fixed point is finite and on the curve, and that multiplication
by r sends it to infinity in the selected carrier. Compare the complete result with the
pinned source decoder. The certificate belongs to the proof of this constant. Runtime
acquisition uses the certified coordinates and existing field constructors. The ceremony
relation is the separate `SetupConsistent` hypothesis (§7).

**R8. Totality.** Miller loops iterate over fixed digit lists; exponentiations recurse on bits;
nothing is `partial` (contrast cryptography-specs `partial def millerLoop`,
`Bls/Pairing.lean:130` [V]). `verifyKzgProof` returns `Except KzgError Bool`: `.error` exactly
where EELS raises, `.ok false` where the pairing check fails.

## 3. EELS source map

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| `crypto/kzg.py::KZGCommitment` | 30 | `Kzg.KZGCommitment` (validated: bytes + decoded point) | EELS type is unvalidated `Bytes48`; validation by R6 |
| `crypto/kzg.py::KZGProof` | 36 | `Kzg.KZGProof` | as above |
| `crypto/kzg.py::BYTES_PER_COMMITMENT` | 55 | `Kzg.bytesPerCommitment : Nat` | Supplied, 48 bytes |
| `crypto/kzg.py::BYTES_PER_PROOF` | 56 | `Kzg.bytesPerProof : Nat` | Supplied, 48 bytes |
| `crypto/kzg.py::G1_POINT_AT_INFINITY` | 58 | `Kzg.g1PointAtInfinity : ByteArray` | Supplied, `0xc0 ‖ 0⁴⁷` |
| `crypto/kzg.py::KZG_SETUP_G2_MONOMIAL_1` | 62, 164 | `Kzg.setupG2Monomial1Bytes`, private `tauReference` and `tauReference_certificate` | R7 supplies the bytes and reference certificate. Public `Kzg.tauG2 : Bls12381.G2Proj` remains planned. |
| `crypto/kzg.py::validate_kzg_g1` | 77–85 | Private `validateKzgG1With` for fixed-width input | R6 supplies admission with a caller-provided decoder and finite subgroup checks. The public validator waits for the selected Curve provider. |
| `crypto/kzg.py::bytes_to_kzg_commitment` | 88 | `Kzg.bytesToKzgCommitment` | |
| `crypto/kzg.py::bytes_to_kzg_proof` | 107 | `Kzg.bytesToKzgProof` | |
| `crypto/kzg.py::pairing_check` | 115 | `Bls12381.pairingCheckMiller : (G1Proj × G2Proj) → (G1Proj × G2Proj) → Bool` | one final exponentiation |
| `crypto/kzg.py::verify_kzg_proof` | 127 | `Kzg.verifyKzgProof : ByteArray → ByteArray → ByteArray → ByteArray → Except KzgError Bool` | R5 |
| `crypto/kzg.py::verify_kzg_proof_impl` | 152 | `Kzg.verifyKzgProofImpl : KZGCommitment → Bls12381.Fr → Bls12381.Fr → KZGProof → Bool` | |

[`KzgError.lean`](../../Pairing/KzgError.lean) supplies the five diagnostics
through the Pairing facade. The fields retain the length label and
the Curve codec diagnostic. Pinned EELS checks the four widths, then
validates the commitment, two scalars and proof in that order
(`crypto/kzg.py:77–112,127–149`).

The three G1 wire constants are closed definitions in
[`KzgG1Constants.lean`](../../Pairing/KzgG1Constants.lean). They take no inputs and have no
effects or failure paths. They do not perform R6 validation.

The supplied `Kzg.setupG2Monomial1Bytes : ByteArray` is a closed constant in
[`KzgSetup.lean`](../../Pairing/KzgSetup.lean). It gives all 96 pinned bytes in source order.
The operation takes no inputs, has no effects and cannot fail. The `KzgSetupBytesControls`
width and complete literal guards discharge the byte contract in R7. The same module stores
the six canonical coefficients in the executable private
`tauReference : Proj (Fp2 (PrimeFieldRef Bls12381.q))`. The reference certificate is in §7.

The KZG items owned elsewhere: the versioned-hash items (need SHA-256) are in `EthPrecompiles`;
the scalar-field items are in `EthField`; the point-type aliases are in `EthCurve`.
Of the `kzg.py` constants, EthPairing owns `BYTES_PER_COMMITMENT`, `BYTES_PER_PROOF`,
`G1_POINT_AT_INFINITY` and `KZG_SETUP_G2_MONOMIAL_1` in `STFSpec.Pairing.Kzg`, and
EthPrecompiles owns `VERSIONED_HASH_VERSION_KZG` (`:54`) in `STFSpec.Precompiles.Kzg`.

**External semantics** to specify:
- `py_ecc.optimized_bn128.optimized_pairing.pairing` (R1) — as a pairing satisfying R3;
- `py_ecc.optimized_bls12_381.pairing` and
  `py_ecc.optimized_bls12_381.optimized_pairing.{pairing, final_exponentiate}` (R2, R5);
- `py_ecc.optimized_bls12_381.FQ12` / `py_ecc.fields.optimized_bls12_381_FQ12` `one()` and
  equality (via `EthField`);
- `py_ecc.optimized_bls12_381.{add, multiply, neg}`, `optimized_curve.{G1, G2}` (via `EthCurve`);
- `py_ecc.bls.G2ProofOfPossession.KeyValidate`, `g2_primitives.{pubkey_to_G1, signature_to_G2}`
  (via `EthCurve` R9).

### Supplied private BN254 reference predicate

[`Pairing/Internal/Bn254Predicate.lean`](../../Pairing/Internal/Bn254Predicate.lean)
computes the product-to-one check on supplied projective pairs. The
Pairing facade imports the module. All definitions and laws stay private.
The evaluator uses the existing Curve point operations and the Field flat
product from Q147. Its inputs are already decoded points. The wire reader
and curve and subgroup admission belong to EthPrecompiles.

| Source | Lean declaration | Complete local behavior |
|---|---|---|
| py-ecc 8.0.0 `optimized_bn128/optimized_curve.py:163–172` and `optimized_pairing.py:151–155` | `twistG2`, `injectG1` | For each quadratic coordinate `(a, b)`, embed `a − 9b` and `b` six degrees apart. Shift the G2 x and y coordinates by two and three degrees, respectively. Inject each G1 coordinate at degree zero. |
| py-ecc 8.0.0 `optimized_bn128/optimized_pairing.py:119–148,184–224,228–239` | `lineFraction`, `finiteFraction`, `millerFraction` | Keep separate line numerators and denominators for secants, tangents and vertical lines. Start at the twisted G2 point and consume the remaining signed digits in descending order. Append the two lines at the q-power image and the negated second image. Either infinity contributes `(1, 1)`. |
| EELS `vm/precompiled_contracts/alt_bn128.py:220–237` at `59c1473d` and py-ecc 8.0.0 `optimized_bn128/optimized_pairing.py:228–243` | `accumulate`, `checkFraction`, `pairingCheck` | Fold the unreduced fractions in list order and compare the complete numerator and denominator vectors raised to `(q¹² − 1)/r`. Internally, a zero denominator gives `none` before the zero-numerator check, and `equalsOne` is true exactly when the result is `some true`. The empty fold starts at `(1, 1)`. The admitted-domain comparison with the source’s per-pair final power remains open. |

### Supplied private KZG input reference

`Pairing/Internal/KzgScalarReference.lean` implements the R5 scalar step on
exact 32-byte words and the ordered preparation of the four KZG inputs with a
supplied G1 decoder. The fixed-width composition passes the admitted tuple to
a supplied Boolean check. All its declarations stay private, so the Pairing
facade exposes no operation from it. `EthField` owns the untyped decode
`PrimeFieldRef.ofBytesBE?` on a `ByteArray` (`EthField` §3). This module
supplies the typed 32-byte adapter. It applies the same admission,
`PrimeFieldRef.ofNat?`, to the value of the word and maps `none` to
`fieldElementTooLarge`. On an exact 48-byte word, `validateKzgG1With`
accepts the canonical infinity directly. The finite path invokes the
supplied Curve decoder once.

| Source | Lean declaration | Complete local behavior |
|---|---|---|
| `crypto/kzg.py:96–104` | `bytesToBlsField` | Read the word as an unsigned big-endian value. Accept a value below r as the scalar with that value, and return `fieldElementTooLarge` otherwise. `bytesToBlsField_eq_ok_iff` states this condition. |
| `crypto/kzg.py:77–85` | Private `validateKzgG1With` | Accept the exact canonical infinity. Otherwise retain a reached Curve decoding diagnostic, reject decoded infinity or a failed subgroup check, or return the exact decoded point. The success law distinguishes the two admitted cases. |
| `crypto/kzg.py:139–149` | Private `prepareKzgInputs` | With the G1 decoder supplied and the four widths carried by their inputs, validate the commitment, z, y and the proof in that order. `prepareKzgInputs_eq` gives the first reached failure or the four decoded values. |
| `crypto/kzg.py:139–149` | Private `verifyKzgInputsWith` | The widths are 48, 32, 32 and 48 bytes in input order. Return the first preparation error, or apply the supplied Boolean check to the complete admitted tuple. |

## 4. Tests

- **EEST fixture areas:** `byzantium/eip197_ec_pairing` (11 files: `ecpairing/{valid,invalid,fail,gas}`,
  `ecpairing_fuzzed/{positive,negative,invalid_g1_point,invalid_g2_point,invalid_g2_subgroup}`),
  `prague/eip2537_bls_12_381_precompiles/bls12_pairing/*` (6 files including `valid_multi_inf`,
  `invalid_multi_inf`), `bls12_variable_length_input_contracts/*pairing*`,
  `cancun/eip4844_blobs/point_evaluation_precompile/{valid_inputs,invalid_inputs,external_vectors,call_opcode_types,tx_entry_point}.json`
  and `point_evaluation_precompile_gas/*`. `external_vectors` are the go-kzg-4844 vectors
  (`tests/cancun/eip4844_blobs/point_evaluation_vectors/go_kzg_4844_verify_kzg_proof.json`) [V].
- **EELS unit tests:** none for pairings or KZG at e1a316a0 [V].
- **`core` `#guard` cases** (F16: a `#guard` or `decide` cannot evaluate a term that reaches a `sorry` leaf, so each guard runs only once the pairing and curve operations it reaches are implemented):
  - private BN254 predicate (R1, R3, R4). The owner checks the empty list and a pair
    of infinities. Two authenticated Amsterdam EEST controls check the exact Boolean
    for the finite `one_pair` input in `ecpairing/fail.json` and the all-finite
    `two_pairs_negated_g1` product in `ecpairing/valid.json`.
  - typical: `pairingCheck [(G1, G2), (−G1, G2)] = true`; `pairingCheck [(G1, G2)] = false`
    (non-degeneracy sample); local model checks of `e(aP, bQ) = e(P, Q)^{ab}` for small `a, b`;
    the go-kzg vectors and the EIP-2537 `pairing_check_bls.json`/`fail-pairing_check_bls.json` vectors;
  - edge: empty list; pairs with infinity on either side; all pairs infinity; KZG with
    commitment `= proof = ∞`, `y = 0`, any `z` (the zero polynomial; must be `true`);
    `z = r − 1`, `y = 0`;
  - KZG diagnostic carrier (R5/R6): `KzgErrorControls` checks the five
    variants through the Pairing facade, preserving arbitrary length labels
    and each nested Curve diagnostic.
  - private scalar reference (R5): the owner module checks the complete value
    at 0, 1, `0x0102` read from explicit bytes, 2²⁴⁸, the 32-byte word
    `0x5400…ee`, r − 2 and r − 1. It checks `fieldElementTooLarge` at r,
    r + 1, 2²⁵⁵ and 2²⁵⁶ − 1. Five ordering guards with a control G1 decoder
    check a commitment failure before the scalar and proof failures, a z
    failure and a y failure each before a proof failure, a proof failure
    after both scalars succeed, and all four decoded values on success.
  - private fixed-width check composition (R5). Six owner guards check both
    Boolean results with a callback that distinguishes all four tuple positions,
    and check the first reached preparation error at each position.
  - G1 wire constants (R6): `KzgG1ConstantsControls` checks both prescribed widths and
    the complete 48-byte infinity encoding through the public facade;
  - private G1 admission (R6): the owner applies its supplied decoder to the ordered inputs.
    The controls check the exact canonical infinity, first compression or scalar failure,
    decoded noncanonical infinity and a reached subgroup rejection.
  - fixed setup bytes (R7): `KzgSetupBytesControls` checks the exact width and all pinned bytes
    through the public facade;
  - fixed setup reference point (R7): the owner guard executes `tauReference` and checks
    its six canonical coefficients, real part first, against the literal values. An
    out-of-tree control compares these values and all 96 recompressed bytes with the pinned
    setup decoder at `59c1473d`. The repository does not commit this control. The private
    certificate checks the recompression and the finite, curve and order conditions on the
    reference point. The selected-carrier comparison remains open;
  - adversarial: KZG commitment/proof that is on the curve but outside G1; non-canonical infinity
    encodings; `z = r`, `y = 2^256 − 1`; a Miller-loop input where a line denominator vanishes
    (`linefunc` vertical-line branch, `optimized_pairing.py:131–146`).
- **Differential checks (bug-finding):** predicate-level against `py_ecc` for random subgroup
  points and random multi-pairings (and exact `Fq12` values if the `py_ecc` algorithm is
  mirrored); against cryptography-specs `Bls/Pairing.lean` `pairingCheck` and `Kzg/Core.lean`
  `verifyKzgProof`; against c-kzg (`ckzg` 2.1.5 is in `uv.lock` but not imported by `src/` [V,
  reference.toml]) for `verify_kzg_proof`.

## 5. Interface

Public declarations in `STFSpec.Pairing.*`. The two-pair BLS12-381 check is a standalone
Boolean operation (DECISIONS Q40).

```lean
namespace Bn254
def pairingCheck : List (G1Proj × G2Proj) → Bool
end Bn254

namespace Bls12381
def pairingCheck : List (G1Proj × G2Proj) → Bool
def pairingCheckMiller (a b : G1Proj × G2Proj) : Bool
end Bls12381

namespace Kzg
def bytesPerCommitment bytesPerProof : Nat               -- 48
def g1PointAtInfinity : ByteArray                        -- 0xc0 ‖ 0^47
def setupG2Monomial1Bytes : ByteArray                    -- 96 bytes, from EELS hex
def tauG2 : Bls12381.G2Proj                              -- R7
-- Supplied R5/R6 error carrier.
inductive KzgError | badLength (what : String) | invalidG1 (e : CompressError) | notInSubgroup
                   | infinityNotCanonical | fieldElementTooLarge
structure KZGCommitment where                            -- validated
  bytes : ByteArray
  point : Bls12381.G1Proj
  -- invariant (proof field or separate predicate): validateKzgG1 bytes = .ok point
structure KZGProof where bytes : ByteArray; point : Bls12381.G1Proj
def validateKzgG1 : ByteArray → Except KzgError Bls12381.G1Proj
def bytesToKzgCommitment : ByteArray → Except KzgError KZGCommitment
def bytesToKzgProof : ByteArray → Except KzgError KZGProof
def verifyKzgProofImpl : KZGCommitment → Bls12381.Fr → Bls12381.Fr → KZGProof → Bool
def verifyKzgProof (commitment z y proof : ByteArray) : Except KzgError Bool
end Kzg
```

`CompressError` and the point types come from `EthCurve`; `Bls12381.Fr.ofBytesBE?` from
`EthField`. Storing the decoded point in `KZGCommitment` avoids EELS's second decompression
(`pubkey_to_G1` at `:168`, `:174`); the invariant makes this unobservable.

Miller loops, final exponentiation and full pairing values stay internal. This includes the
legible field-valued reference operations used for proofs and differential checks. The KZG
result, errors and separate validation order follow R5–R8.

## 6. Data structures

| Type | Representation | Model | Abstraction | Invariant | Persistence | Complexity |
|---|---|---|---|---|---|---|
| `Fq12` accumulators | tower (`EthField`) | `Fq12` field | `EthField` | canonical | immutable, local | Miller loop BN254 ≈ 64 iterations (+2 Frobenius lines), BLS12-381 63 iterations; each an `Fq12` squaring, a line evaluation and a multiplication |
| Miller state `(T, f_num, f_den)` | `G2Proj`, two `Fq12` (py_ecc keeps a separate denominator) | `f_{s,Q}(P)` up to `Fq*` factors killed by the final exponentiation | — | `T = s'·Q` for the processed prefix `s'` | local | inversion only once at the end |
| final exponentiation | **executable:** (1) **easy part** `f^((q⁶−1)(q²+1))`, computed as `conj(f) · f⁻¹` followed by a `q²`-Frobenius and a multiplication; (2) **hard part** `(q⁴ − q² + 1)/r`, computed by the curve family's decomposition in the curve parameter `u`: for BLS12-381, Hayashida, Hayasaka & Teruya, [ePrint 2020/875](https://eprint.iacr.org/2020/875); for BN254, Scott et al., [ePrint 2008/490](https://eprint.iacr.org/2008/490). Squarings inside the hard part use cyclotomic squaring (Granger & Scott, [ePrint 2009/565](https://eprint.iacr.org/2009/565)). *Reference:* the plain power `f^((q¹²−1)/r)` | `f^((q¹²−1)/r)` | exact-chain equality; a fixed-power chain requires the Q40 predicate replacement gate below | — | — | reference: BN254 plain exponent ≈ 2 794 bits [V: arithmetic]; executable: a few hundred `Fq12`/cyclotomic operations [I] |
| `KZGCommitment`, `KZGProof` | bytes + decoded point | point in G1 | `point` | `validateKzgG1 bytes = .ok point` | immutable | one decompression + subgroup check (≈ 255 doublings) each |
| `tauG2` | certified canonical coordinates | the exact decoded G2 point | field constructors | finite, on curve and killed by r (R7) | closed constant | coordinate construction and sharing |

Legibility and performance (D18, D21, `CONTRIBUTING.md` §4): the executable
`finalExponentiate` is the two-part algorithm in the table, and the plain power is kept beside it
as the legible reference. `@[csimp]` is banned.

**Domain and observation contracts.**
- **Zero.** `f = 0` lies outside the multiplicative group, and so outside the cyclotomic subgroup. The executable handles it explicitly *before* the easy part: `finalExponentiate 0 = 0`, matching the reference (`0^e = 0` for `e > 0`). The two-part algorithm (inversion, cyclotomic squaring) is applied only to `f ≠ 0`. Valid pairing inputs never produce a zero Miller-loop output [I], but the function must be total and correct on every `Fq12`.
- **Target subgroup.** For `f ≠ 0`, the reference result lies in `μ_r = {x | x^r = 1}`, since `(f^((q¹²−1)/r))^r = f^(q¹²−1) = 1`. The predicate argument below relies on that membership.
- **Exact reference values.** Local proofs and differential checks can compare complete field
  values of the internal reference and executable. Consumer laws use the public Boolean checks
  and the mathematical model in §7.

**Applicability conditions** (implementer to verify against the cited papers):
1. **Cyclotomic squaring** is valid only on elements of the cyclotomic subgroup, that is, *after* the easy part. It must never be applied to a raw Miller-loop output.
2. **Exact or a fixed power.** Some published hard-part chains compute a fixed power `c` of the exact result to avoid a division in the exponent decomposition; check which the chosen chain does. If it is a power, `c` must be a **single constant, independent of the input**, with `gcd(c, r) = 1`.
   - **Exact:** the refinement obligation [F] is executable = reference.
   - **Fixed power:** prove that the executable yields the same fixed power of the reference
     for every admitted target value. In the order-`r` subgroup, `x^c = 1 ↔ x = 1` when
     `gcd(c, r) = 1`. This gives the Boolean agreement required by Q40 once the concrete
     reference bridge and subgroup premises hold.
3. **Performance** is to be confirmed by measurement, including allocation and tower conversions, with no checksum inside the timed loop ([REVIEW §7](../REVIEW.md#7-acceptance-criteria-proof-gates-composition-cases-replacement-and-cost-checks) C1–C4), not by the algorithm's name alone.

The supplied private BN254 reference uses a twelve-coefficient `Vector Nat 12`
for each flat element. The loop operations return canonical residues. The
Frobenius images use the plain q-power, and the final check applies the plain
final power to both accumulators. It compares all coefficients without division.

## 7. Contract and laws

- [C] **Private BN254 reference (R1, R3, R4).** The local power bound proves
  `scalar < 2 ^ (scalar.log2 + 1)`. The fraction laws fix the zero-denominator
  result and the zero-numerator result at a nonzero denominator. The admitted-domain
  proof must establish nonzero reached denominators, the Miller correspondence
  and the final-power comparison with the source product.
- [C] **Private fixed-width KZG check composition (R5).**
  `verifyKzgInputsWith_eq` preserves every preparation error and returns the
  supplied Boolean check on the exact decoded commitment, z, y and proof, in
  that order, on successful preparation. The concrete decoder and Boolean
  verifier retain their existing open obligations.
- [C] **Fixed setup reference certificate (R7, Q42).** The private certificate checks both
  canonical x limbs, the nonzero second word, all three flags and exact recompression. It
  proves `z = (1, 0)`, the ordinate equation and the opposite ordinate's different sign.
  It also proves finiteness, the projective curve predicate and the arithmetic subgroup test
  at order `r`. The scalar proof uses the supplied `Proj.mulNat` equation on the reference
  operations. The ordinate uniqueness proof in the quadratic field model and transport to
  the selected carrier remain open.
- [C] On admitted inputs, `pairingCheck l` is true exactly when the product of the
  mathematical model pairings is one. The two-pair BLS12-381 check agrees with the list check
  on `[a, b]` using the multiplicative law of final exponentiation. The executable-to-model
  bridge must prove both concrete results.
- [C] **Bilinearity and non-degeneracy** of the mathematical pairing model `e` on `G1 × G2`
  (in `EthPairingMathlib`) establish `e(a • P, b • Q) = e(P, Q) ^ (a·b)`,
  `e(P₀, Q₀) ≠ 1` for generators, and `e(P, Q) ^ r = 1`.
- [C] **Predicate independence** (R3): for any other non-degenerate bilinear `e'`, the two
  `pairingCheck`s agree on subgroup inputs. This is the law that lets the implementation be
  replaced (ARCHITECTURE §4, replacement procedure) and lets consumers state pairing results without naming
  the Miller loop.
- [C] `verifyKzgProof c z y π = .ok b ↔` every input validates, and then
  `b ↔ e(C − [y]G1, G2) = e(π, [τ − z]G2)` (rearranged from R5 by bilinearity).
- [C] **KZG completeness**: if `C = [p(τ)]G1`, `y = p(z)` and `π = [(p(X) − y)/(X − z)](τ)·G1`,
  then `verifyKzgProof` returns `.ok true` (needs bilinearity and the setup assumption that the
  G1 powers used by the committer and `tauG2` share `τ`).
- [T] total, fixed iteration counts.
- [F] `finalExponentiate` ≡ `finalExponentiateReference` if the chosen hard-part chain is exact; otherwise agreement of the pairing-check predicate (applicability condition 2, §6). Tower ≡ flat `Fq12` (EthField R4).
- [S] (statements, `EthPairingMathlib`/`EthSecurity`): KZG evaluation binding under the
  `q`-SDH assumption with `q = 4096` (`FIELD_ELEMENTS_PER_BLOB`), for a setup whose `τ` is unknown
  to the adversary (the ceremony's 1-of-n honesty). Nothing is claimed for EIP-2537 or EIP-197
  beyond mathematical correctness.

**Derived laws** used by `EthPrecompiles`: "pairing check of a list is invariant under
permutation, under removing pairs with infinity, and under `(P, Q), (−P, Q) ↦ []`".

### Informal correctness argument

**Claim.** The pairing and KZG checks must reproduce the pinned Boolean results on admitted
inputs. A concrete algorithm needs the source bridge below. A change of pairing convention
needs the stated relationship on the source groups.

**Premises.** Valid curve/subgroup inputs, EthField and EthCurve laws, exact Miller-loop constants/twists, and, for convention independence, bilinearity and nondegeneracy on the same cyclic prime-order groups.

**Argument.** Maintain the Miller-loop invariant relating the processed scalar prefix, its current curve point and accumulated line-function numerator/denominator. Doubling, addition and the terminal Frobenius lines extend that prefix according to the pinned algorithm. Final exponentiation branches on the chosen hard-part chain. **Exact chain:** the executable equals the reference exponent in the target field (value refinement), and multiplication preservation follows from exponentiation. **Fixed-power chain** (`c` constant, `gcd(c, r) = 1`): the executable equals `reference^c`, so only the *predicate* refines: for `f ≠ 0` both results lie in `μ_r`, where `x ↦ x^c` is a bijection fixing `1`, so `executable f = 1 ↔ reference f = 1`. `f = 0` is handled separately, before either part. This proves algorithm correspondence separately from bilinearity. If both pairings are bilinear and nondegenerate, choose generators: their values are primitive r-th roots differing by a nonzero exponent c modulo r. Every product for one convention is the c-th power of the other, hence equals one exactly when the other does. KZG completeness follows from p(τ) − p(z) = (τ−z)q(τ) and the pairing equation, after decoding, subgroup and setup checks. That identity establishes completeness, not KZG binding security.

**Open obligations.** The Miller invariant and concrete bilinearity/group-order proofs have no completed Lean proof route. Tests cannot discharge the convention-independence premises. Alternative pairings must remain unavailable until predicate equivalence is proved.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Depends on:** `EthCurve`
- **Used by:** `EthPrecompiles` (ECPAIRING, BLS12_PAIRING_CHECK, POINT_EVALUATION);
  `EthPairingMathlib`; `EthSecurity` (KZG assumptions: the D12 (iii) statements live there, DECISIONS Q44).
- **Seams.** Consumes `EthCurve`'s point types, group laws and `EthCurve.Bls12381.G1.keyValidate`,
  and `EthField`'s `Fq12` and `Fr` decoding. Guarantees the predicate contract R3; callers must
  pass only subgroup points to `pairingCheck` (the precondition under which R3 holds) —
  `EthPrecompiles` discharges it by its subgroup checks.

## 9. Open decisions

- **D15** (BLS12-381/KZG reference): cryptography-specs has a Lean BLS12-381 pairing and KZG, but
  on Lean v4.29.1 with Mathlib required at package level, with `partial def millerLoop` and
  `partial def powNat` (`Bls/Pairing.lean:130`, `Bls/Fp2.lean:64`, `Bls/Fp12.lean:65`), `get!`
  and a `KzgM` monad that loads the whole trusted setup (`Kzg/Core.lean:153–168`) [V]; its proof
  library uses `native_decide` (banned here, CONTRIBUTING §4) in `Proofs/Bls/Compress.lean:319`
  [V]. Adoption requires vendoring and rewriting those parts.
- **D6**, **D7**: field and coordinate representations dominate pairing cost. The field width is
  settled (carry-preserving `W12` for BLS12-381 `q`, `Wide8` for BN254 `q`; DECISIONS Q39, `EthField` §6).
- **D12** (accepted): (ii) bilinearity/KZG completeness in `EthPairingMathlib`; (iii) the KZG binding statement in `EthSecurity` (DECISIONS Q44).
- **D18** (accepted), **D21** (accepted): plain-power final exponentiation is kept only as the legible
  reference; it is not performance-appropriate as the executable definition. The executable
  definition is the easy/hard-part algorithm. Exact chains require equality to the reference.
  A fixed-power replacement needs the concrete predicate proof in §6 (DECISIONS Q40).
- **Open: trusted-setup provenance** (NEW-CRYPTO-5, DECISIONS B13/Q42). Q42 fixes how R7
  materializes the pinned point. Whether to require a separate ceremony transcript check
  remains open.
- Reuse conditions for cryptography-specs (NEW-CRYPTO-8): DECISIONS Q45, with D15.

## 10. Gaps

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Pairing model bridge (Q40):** specify the admitted domains and exact law statements for
  the public checks. Prove that the internal evaluator agrees with the mathematical convention
  on those domains. Raw invalid inputs and concrete replacement proofs remain open.

- **Concrete pairing laws:** EthPairingMathlib §7 supplies the conditional
  convention comparison and honest-opening equation. Concrete Miller-loop
  bilinearity, generator-pair nondegeneracy and the model bridges remain open.
- **BN254 tower and source correspondence.** EthField supplies the BN254 moduli,
  the prime-field Nat reference and the callable flat product with its coefficient
  law (Q147). The private predicate supplies the twist, Miller loop, Frobenius
  by q-power and complete final-power comparison. The typed tower, admitted-domain
  proof and concrete replacement remain open.
- **`py_ecc` BLS12-381 sign convention** (R2) is inferred, not checked; it matters only for
  exact-value differential tests.
- **Speed is unmeasured.** The "seconds per pairing" guess for a pure-Lean `Nat` pairing
  is not a measurement and predates the Montgomery backend
  (`EthField` §6); no pairing has been timed on `Wide8`/`W12`. EIP-2537, EIP-197 and point-evaluation fixtures may dominate
  conformance runtime (the number of pairings in the corpus has not been counted).
- **KZG scalar validation (R5).** The private scalar reference preserves the
  unsigned big-endian value below `r` and returns `fieldElementTooLarge`
  otherwise on exact 32-byte inputs. The private `prepareKzgInputs` applies
  it to z and y in source order, after the supplied commitment decoder and
  before the proof decoder. The concrete G1 decoder (R6) and the concrete
  carrier remain open.
- **KZG G1 validation (R6).** The private fixed-width admission action, its
  success law and supplied-decoder controls are available (§§3–4). The public
  validator, selected Curve provider, decoded commitment and proof types, and
  concrete verifier wiring remain open.
- **Setup certificate and assumptions** (R7, Q42). The private reference certificate is
  supplied. The complete pinned-decoder comparison is out of tree. The repository does not
  commit it. Prove ordinate uniqueness in the corresponding quadratic field model. Materialize
  public `Kzg.tauG2` and transport the certificate and comparison to the selected carrier (D6).
  Connect its arithmetic subgroup test to the mathematical G2 group. KZG completeness also
  needs the independent `SetupConsistent` ceremony hypothesis relating the point to the G1
  setup. The policy for a separate ceremony transcript check remains open.
- **KZG binding proof**: the `q`-SDH reduction is not formalised anywhere we know of in Lean;
  VCV-io has no KZG or pairing-group definitions [V: grep of VCV-io at `f5119c6`]. The statement is
  `EthSecurity`'s (DECISIONS Q44).
- **Coverage:** EEST exercises ECPAIRING with 11 fixture files and no `ported_static/stZeroKnowledge*`
  (present in EEST sources, absent from the zkevm corpus) [V]; no fixture targets the Miller-loop
  vertical-line branch or the `P ≠ ∞, Q = ∞` mixed case explicitly [I: not searched inside files].
- **`linefunc` degenerate branches** (`optimized_pairing.py:137–146`) are reachable only for
  special `R, Q` relations during the loop [I]; whether they occur for subgroup inputs is unproved.
