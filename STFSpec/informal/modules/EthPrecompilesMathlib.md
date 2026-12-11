# `EthPrecompilesMathlib`: standalone precompile agreement

*Status: informal specification, draft. Complete BLS MSM standalone equations are supplied. Date: 2026-12-10. Pin: `tests-zkevm@v21.0.6` @59c1473d. Architecture: `STFSpec/informal/ARCHITECTURE.md`.*
*Navigation: gate: [REVIEW §3](../REVIEW.md) · decisions: D12, D18, D21, D25 · questions: Q83, Q136.*

## 1. Purpose

`EthPrecompilesMathlib` checks the link from the curve model to actual
precompile actions. It uses the existing Mathlib package and does not add
an executable dependency. The root is `STFSpecMathlib.Precompiles.BlsMsm`.
It imports the internal module
`STFSpecMathlib.Precompiles.BlsMsm.Internal.G1Subgroup`, which proves the
G1 subgroup premise of the executable decoder (EthPrecompiles §7).

## 2. Requirements

Prove equality of the complete standalone actions with the source-shaped
references. Respect the constructor domain and original failure order of
EthPrecompiles §2.3. Discharge the concrete arithmetic premises without
exposing raw projective equality or bypassing the core restrictions in
CONTRIBUTING §4.

## 3. EELS source map

The executable owner is EthPrecompiles §3. This proof library claims no
EELS items.

| EELS item | Line | Spec declaration | Notes |
|---|---|---|---|
| none | — | — | Proof-only library. |

## 4. Tests

Build the Mathlib package with `--wfail` and run the declaration and kernel
replay checks in CONTRIBUTING §6.3. EthPrecompiles §4 owns wire and cost
controls. Those finite controls do not replace the ordinary equality proofs.

## 5. Interface

`bls12G1Msm_eq_reference` and `bls12G2Msm_eq_reference` identify each complete
`PrecompileFn m` with its corresponding source-shaped reference. The arguments
are the existing class context, configuration, selected discount-array bound
and shared divisor positivity proof. The result does not quantify an unproved
arithmetic or caller premise.

## 6. Data structures

No executable carriers are added. The proof uses the existing affine point
model and ordinary coordinate observations. `EthCurveMathlib` supplies the
interpretation of admitted projective points.

## 7. Contract and laws

The complete action equality retains the payment meter, every output byte
and the nominal failure at the first rejected pair. The fast and reference
points have the same complete affine observation. The proof transports this
observation through the shared encoder and the existing pure result lift.
No equality of raw projective triples or general raw-point group law is used.

### Informal correctness argument

**Claim.** For either curve, every constructed standalone entry agrees
with its reference on the complete returned action.

**Premises.** The Q136 constructor proofs and the actual paid decoder's
point and word observations. No additional premises are imposed on the
public input or gas meter.

**Argument.** Use the exact payment and decoder equations through the
first rejected pair. For G1, the paid decoder supplies curve membership
before the subgroup check. Transport the projective cross products to
complete affine observations using EthCurveMathlib §5. The beta
endomorphism has the expected eigenvalue on the certified generator.
A cardinality bound below the square of the prime subgroup order shows
the generator spans the points killed by that order. The endomorphism
identity proves the converse. This equates the two subgroup decisions
on every admitted G1 point and requires no new caller premise.

For a successful list, the bounded window theorem
and the scalar read preserve the full word. Interpret the curve
operations in the affine group. The first-product reference fold and
bucket accumulation have the same group sum. Translate back the full
affine coordinates and apply the shared byte encoding.

**Open obligations.** Table certification and end-to-end execution do
not follow from this local equality.

## 8. Composition

- **Depends on:** `EthCurveMathlib`, `EthPrecompiles`.
- The executable imports
  neither the proof target nor Mathlib. Q83 certification and the installed
  precompile table are not part of this proof.

## 9. Open decisions

Q136 fixes the two standalone constructor boundaries. The window strategy
is internal to the executable. No new decision is introduced here.

## 10. Gaps

- **Precompile composition:** the standalone equations do not certify Q83,
  install the entries in the fork table or close the runner and guest gates.
