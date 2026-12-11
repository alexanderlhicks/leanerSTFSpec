/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpecMathlib.Curve.Model
import STFSpecMathlib.Curve.Internal.MsmCoordinates
import STFSpecMathlib.Curve.Internal.MsmPaid
import STFSpecMathlib.Field

/-!
# STFSpecMathlib.Curve

The short-Weierstrass model and point interpretation, with laws for negation,
doubling, addition and natural scalar multiplication. The internal BLS12-381
coordinate maps prove the affine agreement of the MSM kernel with the paid fold.

Library `EthCurveMathlib`.
Spec guidance: `STFSpec/informal/modules/EthCurveMathlib.md`.
-/
