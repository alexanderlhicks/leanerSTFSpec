/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Conformance.Fixtures.Hex
import STFSpec.Pairing

/-! The public KZG setup bytes match the complete pinned EELS literal. -/

namespace STFSpec.Conformance.Pairing

open STFSpec.Pairing.Kzg (setupG2Monomial1Bytes)

private def setupHex : String :=
  "0xb5bfd7dd8cdeb128843bc287230af38926187075cbfbefa81009a2ce615ac53d29" ++
  "14e5870cb452d2afaaab24f3499f72185cbfee53492714734429b7b38608e23926" ++
  "c911cceceac9a36851477ba4c60b087041de621000edc98edada20c1def2"

#guard setupG2Monomial1Bytes.size == 96

#guard match Internal.decodeHex "KZG_SETUP_G2_MONOMIAL_1" setupHex with
  | .ok expected => setupG2Monomial1Bytes.data == expected.data
  | .error _ => false

end STFSpec.Conformance.Pairing
