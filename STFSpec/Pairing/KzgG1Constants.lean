/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

namespace STFSpec.Pairing.Kzg

/-- The KZG commitment width in bytes. EELS `src/ethereum/crypto/kzg.py:55`. -/
def bytesPerCommitment : Nat := 48

/-- The KZG proof width in bytes. EELS `src/ethereum/crypto/kzg.py:56`. -/
def bytesPerProof : Nat := 48

/-- The canonical compressed G1 infinity. EELS `src/ethereum/crypto/kzg.py:58`. -/
def g1PointAtInfinity : ByteArray :=
  ⟨#[0xc0] ++ Array.replicate 47 0⟩

end STFSpec.Pairing.Kzg
