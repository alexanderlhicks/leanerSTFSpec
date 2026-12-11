# `EthCurveMathlib`: curve operations are the elliptic-curve group law; ECDSA correctness

*Status: informal specification, draft. The supplied-field point interpretation, negation, doubling, addition, natural scalar multiplication and raw subgroup test correspondence are proved. Date: 2026-12-10. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: gate: [REVIEW §3](../REVIEW.md) · decisions: D7, D12, D15, D26, P4 · questions: Q44, Q45, Q127.*

## 1. Purpose

`EthCurveMathlib` (Mathlib bridge package `STFSpecMathlib/`, root `STFSpecMathlib.Curve`) proves that `EthCurve`'s executable
operations implement the elliptic-curve group law of Mathlib's `WeierstrassCurve` for each
Ethereum curve, that scalar multiplication, MSM, subgroup checks, the BLS12-381 compressed codec
and the SSWU maps mean what their names say, and that ECDSA recovery (secp256k1) and verification
(P-256) are correct with respect to the ECDSA equations. It is D12 deliverable (ii) for curves. The
security statements of deliverable (iii) belong to `EthSecurity` (DECISIONS Q44); this library
supplies only the model-level predicates (`Ecdsa.verifies`) they are stated over.

## 2. Requirements

- Model: Mathlib `WeierstrassCurve.Affine.Point` with its `AddCommGroup` instance
  (`Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean:805`), and the `Projective`/`Jacobian`
  point types for coordinate bridges (`Projective/Point.lean:572`, `Jacobian/Point.lean:588`)
  [V: Mathlib v4.35.0 (P3), 2026-11-05].
- One commuting theorem per `EthCurve` operation (ARCHITECTURE §4), stated through
  `EthCurve.Proj.toAffine`, so a coordinate change (D7) re-proves only these.
- The precedent is cryptography-specs' Jacobian G1 development (`Proofs/Bls/G1Group.lean`:
  `toPoint_add`, `valid_add`, `toPoint_mulNat`; `Proofs/Bls/G1Order.lean`; `Proofs/Bls/Compress.lean`
  `uncompress_compress`) [V]; the same shape must cover BN254 G1/G2, BLS12-381 G2, secp256k1 and
  P-256.
- Security statements are **hypotheses or definitions**, never axioms (CONTRIBUTING §4).

## 3. EELS source map

None: this proof library claims no EELS items.

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| none | — | — | proof-only library |

**External semantics:** justifies `EthCurve`'s definitions of `py_ecc` curve functions,
`spec256k1` recovery and OpenSSL P-256 verification against the standards (SEC 1 v2, FIPS 186-5,
RFC 9380).

EthCurve §3 maps Q123 to the raw projective addition. `Proj.toPoint_add` in
`STFSpecMathlib/STFSpecMathlib/Curve/Model.lean` connects that operation to the Mathlib affine
sum through `WeierstrassCurve.Projective.Point.toAffine_add`. The pinned
Mathlib projective formulas supply the comparison scale and the addition
cases (`Projective/Formula.lean:505,565,635,753` and `Projective/Point.lean:185–268,452–492`).

EthCurve §3 maps the pinned py-ecc scalar recurrence to Q127.
`Proj.toPoint_mulNat` in `STFSpecMathlib/STFSpecMathlib/Curve/Model.lean`
uses the complete `Proj.mulNat_eq` and the supplied doubling and addition
proofs to interpret every natural scalar in the affine group.

EthCurve §3 maps the BN254 and BLS12-381 multiplication and infinity tests
to R6. `Proj.inSubgroup_iff` in `STFSpecMathlib/STFSpecMathlib/Curve/Model.lean`
interprets the raw Boolean test as annihilation by the supplied natural
multiplier in the affine group.

## 4. Tests

No executable tests. Kernel-checked facts that are also computations (generator on curve,
`r • G = 0` for each generator, `decompress (compress G) = G`) are proved by `decide`-free
evaluation (`norm_num`/`reduce_mod_char` style, as cryptography-specs `G1Order.lean` does) [V].
For the generic point interpretation, check the public negation law from a separate importing
module. Check a finite point whose `z` differs from one and a zero-`z` triple with noncanonical
coordinates. For doubling, use a separate importing module to check a finite point whose `z`
differs from one, a finite point whose double is infinity, and the all-zero raw infinity. Build with
`--wfail` and run declaration checking and kernel replay.

For Q123, a separate client imports `STFSpecMathlib.Curve` and checks the
complete dependent addition equation. Over the rational curve with coefficients
`(2, -3)`, the client checks the complete raw result and complete affine sum
for each pair below. It uses `p = (4, 6, 2)`.

| Inputs | Raw result | Affine sum |
|---|---|---|
| `(7, 11, 0)`, `p` | `p` | `(2, 3)` |
| `p`, `(13, 17, 0)` | `p` | `(2, 3)` |
| `(7, 11, 0)`, `(13, 17, 0)` | `(7, 11, 0)` | infinity |
| `p`, `(-6, -9, -3)` | `(19968, -23552, 13824)` | `(13/9, -46/27)` |
| `p`, `(8, -12, 4)` | `(1, 1, 0)` | infinity |
| `p`, `(5, 0, 5)` | `(-60000, 150000, -10000)` | `(6, -15)` |

For Q127, a separate client imports `STFSpecMathlib.Curve` and extracts
the result validity proof from the complete dependent equality. The rational
curve has coefficients `(0, 1)`. The client checks every coordinate of
the raw result and the affine image. The points are `p = (2, 3, 1)`,
`i = (7, -19, 0)` and `t = (-1, 0, 1)`.

| Point | Scalar | Raw result | Affine image |
|---|---|---|---|
| `p` | 0 | `(1, 1, 0)` | infinity |
| `p` | 1 | `p` | `(2, 3)` |
| `p` | 2 | `(0, 216, 216)` | `(0, 1)` |
| `p` | 3 | `(-17414258688, 0, 17414258688)` | `(-1, 0)` |
| `p` | 6 | `(1, 1, 0)` | infinity |
| `i` | 1 | `i` | infinity |
| `i` | 3 | `(0, -3176523, 0)` | infinity |
| `t` | 2 | `(0, -27, 0)` | infinity |

For R6, a separate `STFSpecMathlib.Curve` client checks the complete
equivalence. In the field of seven elements, use the curve with
coefficients `(1, 1)`, the point `p = (0, 3, 3)` of exact additive order
five, and the noncanonical infinity `i = (2, 4, 0)`. Check both the raw
Boolean and whether the group multiple equals zero.

| Point | Multiplier | Raw result | Group multiple equals zero |
|---|---|---|---|
| `p` | 0 | `true` | yes |
| `p` | 3 | `false` | no |
| `p` | 5 | `true` | yes |
| `i` | 1 | `true` | yes |

## 5. Interface

The implemented interface is in `STFSpec.Curve`. The point map takes a supplied
Mathlib field and its decidable equality.

```lean
def Curve.toMathlib {F : Type} [Zero F] (curve : Weierstrass F) : WeierstrassCurve F
def Proj.toPoint {F : Type} [Field F] [DecidableEq F] (point : Proj F)
    (curve : Weierstrass F) (discriminant : (Curve.toMathlib curve).Δ ≠ 0)
    (onCurve : Proj.isOnCurve curve point = true) : (Curve.toMathlib curve).toAffine.Point
```

`Proj.toPoint_neg` equates the image of `point.neg` to the negation of the image
of `point` under the same premises. The theorem supplies validity of `point.neg`.
`Proj.toPoint_double` takes the same arguments. It equates the image of
`Proj.double curve point` to the sum of the image of `point` with itself.
It supplies validity of the doubled point.
`Proj.toPoint_add` takes the curve, its nonzero discriminant, the left and
right points, and each point's `Proj.isOnCurve` proof. It supplies validity
of `Proj.add curve left right` and equates its image to the sum of the two
input images.
`Proj.toPoint_mulNat` takes the curve, its nonzero discriminant, the
point, its `Proj.isOnCurve` proof and a natural scalar. It supplies
validity of `Proj.mulNat curve point scalar` and equates its image to
`scalar • point.toPoint curve discriminant onCurve`.
`Proj.inSubgroup_iff` takes the same arguments. It equates
`Proj.inSubgroup curve scalar point = true` with
`scalar • point.toPoint curve discriminant onCurve = 0`.

The proof-only `Proj.Internal.affineCoordinates` observes an affine model
point's infinity tag and both coordinates. Its `affineCoordinates_toPoint`
equation gives exactly the executable normalization of an admitted
projective point. The G1 MSM proof uses this equation without changing
the raw subgroup contract.

The remaining signatures are schematic.

```lean
theorem toPoint_msm : toPoint (msm c hc l) = (l.map fun (P, m) => m.toNat • toPoint P).sum  -- every c ≥ 1
theorem generator_order : addOrderOf (toPoint gen) = r            -- per curve
theorem cofactor_one_bn254 : ∀ P : (Bn254 G1 curve).Point, r • P = 0   -- GAP: needs #E = r
theorem toXY_eq_zero_iff : toXY P = (0, 0) ↔ toPoint P = 0             -- BN254, BLS12-381
theorem decompress_compress, decompress_spec, keyValidate_iff           -- BLS12-381 R9
theorem mapFpToG1_mem : toPoint (mapFpToG1 u) ∈ Bls12381.G1Subgroup   -- includes exactly one clearing
theorem mapFp2ToG2_mem : toPoint (mapFp2ToG2 u) ∈ Bls12381.G2Subgroup
theorem recover_sound : Secp256k1.recover r s v e = .ok q → Ecdsa.verifies secp256k1 q e r s
theorem recover_complete (hc : RecoveryCompatible k e r s v) :
    Ecdsa.honestSig k e = (r, s, v) → recover r s v e = .ok (pub k)
theorem p256_verify_iff : P256.verify r s x y e = .ok () ↔ Ecdsa.verifies p256 (x, y) e r s
-- (iii) statements (EUF-CMA advantage, ECDSA security assumptions) are EthSecurity's (DECISIONS Q44)
```

## 6. Data structures

None new. Models: Mathlib Weierstrass points; `Ecdsa.verifies` as a predicate on the model
(defined here, following FIPS 186-5 §6.4.2, with `e = int(hash)` and no truncation for 256-bit
orders). Abstraction: `Proj.toPoint` under the public `Proj.isOnCurve` predicate (see §5).

## 7. Contract and laws

- [C] `Curve.toMathlib` supplies coefficients `(0, 0, 0, a, b)`. `Proj.toPoint` uses
  `Proj.toAffine` with the field inverse. It maps infinity to the group identity and
  uses the nonzero discriminant to certify each finite image.
- [C] `Proj.toPoint_neg` and `Proj.toPoint_double` are proved over the supplied field.
  For finite inputs, the raw Q122 result is the Mathlib doubling triple scaled by `z²`.
  Mathlib's scaling and addition laws give validity and the affine sum. For zero `z`,
  Q122 also returns zero `z`. The images on both sides are the group identity.
- [C] `Proj.toPoint_add` proves the Q123 addition equation over the supplied
  field under the premises in §5. A zero third coordinate maps to the group
  identity. Finite equality uses the doubling equation, and finite vertical
  opposition also maps to the identity. When `z₁ ≠ 0` and `z₂ ≠ 0` and the
  cross-products for `x` differ, the raw result is Mathlib's projective
  addition triple scaled by `-(z₁ * z₂)²`. This factor is nonzero and
  preserves the affine image. The proof also gives validity of the result
  in every case.
- [C] `Proj.toPoint_mulNat` proves the Q127 group equation for every
  natural scalar under the supplied-field premises in §5. Strong
  induction supplies validity and the affine image together. At zero,
  the image of canonical infinity is the group identity. At one, use
  the original triple. For larger scalars, interpret the recursive
  half on the doubled point and use its image directly at even scalars.
  At odd scalars, add the original point on the right. The private
  induction argument gives the output validity to the public theorem.
- [C] `Proj.inSubgroup_iff` proves the R6 equivalence under the same
  supplied-field premises. The scalar theorem gives validity of the
  product. Its affine image is zero exactly when its third coordinate
  is zero, which is the condition tested by the raw Boolean.
- [C] The commuting equation for `msm` remains open.
- [C] `generator_order` remains open for the concrete curves.
- [C] Codec: `decompress` total, inverse of compression on valid points, rejects exactly the
  cases of `EthCurve` R9; `x = 0` points rejected by flags are exactly order-3 points
  (hence the agreement claim in `EthCurve` R9).
- [C] SSWU/isogeny: image on the target curve; `h_eff` clearing lands in the order-`r`
  subgroup; agreement with the ψ-based G2 clearing if cryptography-specs' version is used.
- [C] ECDSA: soundness and completeness of recovery; P-256 verification equivalence; the
  `mod n` comparison of `R.x`.
- [R] ZisK: affine `curveAdd`/`curveDbl` equal the Mathlib group law under their preconditions
  (`x₁ ≠ x₂`, `y ≠ 0`).
- [S] none here. ECDSA EUF-CMA for secp256k1 (transaction authentication) and P-256
  (P256VERIFY) is stated in `EthSecurity` (DECISIONS Q44), over `Ecdsa.verifies`; the precompile
  spec does not depend on it.

**BLS MSM observer support.** The internal field and point bridges in
`STFSpecMathlib/STFSpecMathlib/Curve/Internal/MsmCoordinates.lean` use
prime and quadratic coordinate maps for BLS12-381.
`STFSpecMathlib/STFSpecMathlib/Curve/Internal/MsmPaid.lean` establishes the
full affine equality of the bounded kernel and the paid first-product fold.
EthPrecompilesMathlib uses that equation in the standalone byte-level proof.
The G1 subgroup proof of that library also uses the prime coordinate
map and the `affineCoordinates_toPoint` equation of §5. This library does
not supply a law for a public raw `Proj.msm` or a group-order proof.

### Informal correctness argument

**Claim.** Valid concrete points and public operations map to the intended mathematical elliptic-curve groups, supporting the qualified subgroup, mapping and ECDSA laws.

**Premises.** EthFieldMathlib bridges; nonsingularity; concrete formula correspondence; certified subgroup orders and relevant cofactor facts.

**Argument.** Normalise a valid projective point to the affine model, mapping z=0 to infinity. This identifies equivalent coordinates without demanding equality of representations. Case analysis of public add/double/neg equations proves preservation of this map; scalar-bit induction proves multiplication correspondence. Transfer the group laws through these equations rather than unfolding limbs or coordinates in callers. A prime claimed order and a nonzero generator with rG=0 establish that generator's order; they do not establish the entire curve's point count or every cofactor claim. Mapping proofs additionally show the exact SSWU/isogeny sign and then the once-cleared subgroup property. Signature completeness is restricted to the documented recovery-compatible domain.

**Open obligations.** Finish concrete formula bridges, point counting/subgroup certificates, compression and mapping correspondence, and ECDSA library acceptance/error alignment. Identifying the points annihilated by the supplied multiplier with a concrete prime-order subgroup requires the corresponding group facts.

See [COMPOSITION](../COMPOSITION.md) for how these premises are supplied and [REVIEW](../REVIEW.md) for implementation gates. This is a conditional informal argument, not a completed Lean proof.

## 8. Composition

- **Depends on:** `EthCurve`, `EthFieldMathlib`.
- VCV-io is not imported here; it enters only the security package `STFSpecSecurity/` (P4).
- Imports `EthCurve` (core), `EthFieldMathlib`, Mathlib (the version pinned by P3).
- **Used by:** `EthPairingMathlib` (subgroup facts), `EthSecurity` (states its signature assumptions over `Ecdsa.verifies`),
  `EthPrecompilesMathlib` (standalone BLS MSM equality).
- **Seams:** uses only `EthCurve`'s public operations and invariant.

## 9. Open decisions

- **D7**: the coordinate system determines which Mathlib bridge (`Projective` or `Jacobian`) is
  used.
- **D12** (accepted): (ii) proofs here; (iii) statements in `EthSecurity` (DECISIONS Q44).
- **D15**: reuse of cryptography-specs' G1 proofs (toolchain v4.29.1; `native_decide` in some
  files); conditions in DECISIONS Q45.
- Owner of the D12 (iii) statements (NEW-CRYPTO-7): resolved, DECISIONS Q44 (`EthSecurity`).

## 10. Gaps

- **Review gate:** discharge the open obligations in §7’s informal correctness argument and the module’s rows in [REVIEW](../REVIEW.md) before claiming the corresponding refinement. Expand grouped source claims into exact per-operation signatures, ordered failures and effect equations; coverage ownership alone does not supply these.

- **Field handoff:** the concrete BLS MSM observation uses the
  prime and quadratic bridges and nonsingularity checks. Extend the
  concrete field handoffs and nonsingularity proofs to the remaining uses.
- **Group operations:** prove the remaining commuting equations in §7 and apply the
  supplied-field negation, doubling, addition, scalar and subgroup laws to their
  concrete curve callers, including the P-256 group operation handoff.
- **Group orders:** `#E(Fq)` for BN254 G1, secp256k1, P-256, and the twist orders for G2 have
  **no known proof strategy** in Mathlib (no point counting, no CM theory). Every "cofactor 1" or
  "subgroup check redundant" law is therefore conditional. Computation-only facts
  (`r • G = 0`) are provable.
- **ECDSA over Mathlib** is not formalised anywhere we know of; `Ecdsa.verifies` must be written.
- **SSWU/isogeny correctness** requires checking the isogeny polynomials (RFC 9380 Appendix E);
  plausible by computation in `Polynomial (ZMod q)` but unestimated.
- **libsecp256k1/OpenSSL** are specified by standards; that their observed behaviour matches is
  evidence from tests only.
- **ECDSA security** proofs are out of scope (assumptions only); VCV-io has no EC/ECDSA
  definitions [V: a case-insensitive grep of VCV-io at `f5119c6` finds no secp256k1, ECDSA or Weierstrass curves].
