/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Pairing

/-! The public KZG G1 wire constants match the pinned EELS values. -/

namespace STFSpec.Conformance.Pairing

open STFSpec.Pairing.Kzg (bytesPerCommitment bytesPerProof g1PointAtInfinity)

#guard bytesPerCommitment == 48
#guard bytesPerProof == 48
#guard g1PointAtInfinity.size == 48
#guard g1PointAtInfinity.data == #[
  0xc0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

end STFSpec.Conformance.Pairing
