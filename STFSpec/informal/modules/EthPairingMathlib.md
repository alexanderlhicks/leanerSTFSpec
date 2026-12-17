# `EthPairingMathlib`: pairing laws and KZG correctness

*Status: informal specification. Private conditional pairing and KZG laws are supplied. Date: 2026-12-16. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: gate: [REVIEW §3](../REVIEW.md) · decisions: D12, D15, D18, P4 · questions: B13/Q40, Q44, Q45.*

## 1. Purpose

`EthPairingMathlib` (Mathlib bridge package `STFSpecMathlib/`, root `STFSpecMathlib.Pairing`) proves the laws that make
`EthPairing`'s predicate contract meaningful: the final exponentiation is a homomorphism,
pairing checks are products of pairings, pairings are bilinear and non-degenerate on the order-`r`
subgroups, any two such pairings give the same check (so the implementation may change), and
KZG single-point verification is complete. The KZG binding statement of D12 deliverable (iii)
belongs to `EthSecurity` (DECISIONS Q44), stated over the models defined here.

## 2. Requirements

- State consumer laws over `EthPairing`'s public Boolean checks and `verifyKzgProof`, using
  `EthCurveMathlib`'s point model. State value laws on mathematical pairing and exponentiation
  models (DECISIONS Q40). The pairing owner must connect the actual internal executable to
  the model on the admitted inputs.
- **Bilinearity and generator nonidentity** enter as explicit hypotheses on the mathematical
  pairing model: additive bilinearity in each source group and a nonidentity value at the
  generator pair (§5). List the hypotheses and the required bridge for conditional theorems
  (CONTRIBUTING §4).
- No axioms; no `native_decide`.

## 3. EELS source map

None: this proof library claims no EELS items.

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| none | — | — | proof-only library |

**External semantics:** justifies `EthPairing`'s treatment of `py_ecc` `pairing` and
`final_exponentiate` (EthPairing R3).

[`STFSpecMathlib.Pairing`](../../../STFSpecMathlib/STFSpecMathlib/Pairing.lean)
supplies the conditional list-product law and the honest two-pair opening
equation in §7. The owners of the concrete checks and validation are listed
in EthPairing §§3 and 7.

## 4. Tests

Check the private laws in `STFSpecMathlib.Pairing` by building with `--wfail`,
replaying the declarations and running the declaration check. The opening
proof derives the quotient's prefix bound from the committed polynomial.
Computational facts about the internal pairing at the source generators and
the decoded setup point remain with the pairing owner.

## 5. Interface

The private pairing model uses `G₁ → G₂ → rootsOfUnity r F` and additive
bilinearity in each source group. Its field observation is the inclusion from
`rootsOfUnity r F` through `Fˣ` into `F`.

- `check_independent` equates the two observed list-product tests. It takes two
  bilinear maps, a prime `r`, generators `g₁` and `g₂`, and a nonidentity value
  at `(g₁, g₂)` for each map. Each pair in the list must have natural scalar
  coordinates with respect to the same generators.
- `honest_opening_product` gives an observed product of one for
  `(C − p(z) • g₁, −g₂)` and `(π, setupG₂ − z • g₂)`. The source groups carry
  `ZMod r` scalar actions with `r ≠ 0`. The theorem takes bilinearity, a single
  `τ` with `setupG₂ = τ • g₂`, and the prefix of G1 powers through
  `p.natDegree` with entry `i` equal to `τ ^ i • g₁`. Here `C` is the
  coefficient sum for `p` and `π` is the coefficient sum for the quotient of `p`
  by the monic `X − z`.

The planned `finalExp_mul` law describes mathematical exponentiation. `pairingCheck_iff`
relates each public list check to the product of model pairings on the admitted domain.
`pairingCheckMiller_eq` relates the public two-pair check to the list check on the same admitted
pairs. `pairing_pow_r`, `bn254_pairing_nondegBilinear` and `bls12381_pairing_nondegBilinear`
refer to the mathematical models. The concrete executable-to-model proof and exact public
statements of these laws remain open. The planned `verifyKzgProof_iff` relates
successful validation and the returned Boolean to the mathematical opening
equation. The planned `kzg_complete` applies that relation to encoded honest
openings and the concrete setup consistency hypothesis.

## 6. Data structures

None new. Models: `μ r ⊆ Fq12ˣ` (`rootsOfUnity`), the order-`r` subgroups of the Mathlib point
groups from `EthCurveMathlib`, `Polynomial Fr` for KZG. `SetupConsistent τ` is a predicate on the
setup (G1 powers and `tauG2` share `τ`).

## 7. Contract and laws

- [C] `finalExp_mul` and the mathematical two-pair product identity follow from the exponent
  laws. Applying them to `pairingCheck_iff` and `pairingCheckMiller_eq` requires the concrete
  executable-to-model bridge for the checks.
- [C] `check_independent` proves the conditional product-to-one equivalence
  in §5. Its use for replacement requires the concrete bridges in EthPairing
  R3 and §10.
- [C] Bilinearity and non-degeneracy of the concrete Miller-loop pairings: hypothesis first,
  then (long term) proof.
- [C] `honest_opening_product` supplies the model equation under the shared
  `τ` premises in §5. Applying it to `verifyKzgProof` requires setup consistency,
  validated point and scalar interpretations, and the executable agreement for
  the two-pair check.
- [F] executable final exponentiation ≡ the plain-power reference (or, for a fixed-power chain, agreement of the pairing-check predicate; `EthPairing` §6); tower `Fq12` ≡ flat (from `EthFieldMathlib`).
- [S] none here. KZG evaluation binding from `q`-SDH (`q = 4096`) with an unknown `τ` (ceremony
  1-of-n honesty) is stated in `EthSecurity` (DECISIONS Q44); its proof is optional and probably
  VCV-io-based.

### Informal correctness argument

**Claim.** The conditional laws give the same product-to-one result for two
pairing models and give a product of one for the same-`τ` honest opening.

**Premises.** For the product comparison, each reached pair has shared
scalar coordinates, `r` is prime, and both bilinear maps take nonidentity
values on the generator pair. For the opening, both source groups carry the
indicated residue scalar actions. The bilinear map and the G1 prefix and G2
setup satisfy the same-`τ` premises in §5.

**Argument.** Bilinearity gives the same sum of coordinate products as the
exponent for both model products. Each generator-pair value is a nonidentity
`r`-th root of unity and `r` is prime, so it has exact order `r`. Each
product therefore equals one precisely when `r` divides that exponent. The
inclusion of the roots of unity into the field preserves multiplication, one
and equality.

For KZG, write `q` for the quotient of `p` by the monic `X − z`. Its degree
bound lets both sums use the prefix for `p`. The sums evaluate at `τ`, and
the quotient identity gives `p(τ) − p(z) = (τ − z) q(τ)`. Bilinearity moves
the residue scalar between the two arguments. Negation of `g₂` supplies the
inverse pairing factor and the product equals one.

**Open obligations.** The executable bridge must supply admitted point and
scalar interpretations, generator spans, both generator-pair values, and
agreement of the concrete list and fused two-pair checks with the model
products. The raw subgroup law in EthCurveMathlib identifies points killed by
`r`. The generator-span bridge supplies their scalar coordinates. The field
bridge must identify the reduced results in `rootsOfUnity r F`. Concrete
Miller-loop bilinearity and setup consistency remain open.

See [COMPOSITION](../COMPOSITION.md) and [REVIEW](../REVIEW.md) for the handoff
and acceptance gates.

## 8. Composition

- **Depends on:** `EthPairing`, `EthCurveMathlib` (the direct proof imports in `STFSpec/informal/contracts.toml`).
- VCV-io is not imported here; it enters only the security package `STFSpecSecurity/` (P4).
- Imports `EthPairing` (core), `EthCurveMathlib` (which brings `EthFieldMathlib` transitively), Mathlib (the version pinned by P3).
- **Used by:** consumers proving precompile outputs (ECPAIRING, BLS12_PAIRING_CHECK,
  POINT_EVALUATION), `EthSecurity`.
- **Seams:** supplies the conditional argument for EthPairing R3. Applying it
  to the executable predicate requires the concrete bridge in §10.

## 9. Open decisions

- **D12** (accepted): (ii) here; (iii) statements and game proofs in `EthSecurity` (DECISIONS Q44).
- **D15**: cryptography-specs has KZG proofs (`Proofs/Kzg/*.lean`: evaluation, barycentric,
  domain) [V: file names] but no pairing bilinearity; reuse needs the toolchain and
  `native_decide` issues resolved (DECISIONS Q45).
- **D18**: none directly.
- Owner of the (iii) statements (NEW-CRYPTO-7): resolved, DECISIONS Q44 (`EthSecurity`).

## 10. Gaps

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Concrete pairing handoff:** connect the admitted points and scalars to the
  mathematical groups and the generator spans in §7. Prove agreement of the
  executable list and fused two-pair checks with their model products.

- **No pairing theory in Mathlib** (no Weil/Tate pairing, no divisors or Weil reciprocity on
  elliptic curves) [V: none found under `AlgebraicGeometry/EllipticCurve` at v4.34.0]. Proving
  bilinearity of an optimal-ate Miller loop has **no known strategy** short of building that
  theory; it may stay a hypothesis for a long time.
- **Non-degeneracy by computation** for the generator pair is a large kernel evaluation in
  `Fq12`. A computational result also needs the bridge to the mathematical model. Feasibility
  without `native_decide` is unknown.
- **`SetupConsistent`** cannot be checked from the EELS constant alone; it is a ceremony
  assumption, and EELS does not check `tauG2 ∈ G2` (EthPairing R7).
- **`q`-SDH/KZG binding** has no Lean formalisation we know of; VCV-io lacks pairing groups
  [V: grep of VCV-io at `f5119c6`].
- The (iii) statements are `EthSecurity`'s (DECISIONS Q44), which has not started; until it does, nothing states KZG binding.
