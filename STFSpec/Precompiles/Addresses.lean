/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.FixedBytes

/-!
# Precompile address identifiers

Library `EthPrecompiles`. The identifiers follow the pinned EELS declarations.
Spec guidance: `STFSpec/informal/modules/EthPrecompiles.md` §§3 and 5.
-/

namespace STFSpec.Precompiles

open STFSpec.Base

/-- Address identifier for `ECRECOVER_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:38` at `59c1473d`. -/
def ecrecoverAddress : Address := Address.ofNat 0x01

/-- Address identifier for `SHA256_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:39` at `59c1473d`. -/
def sha256Address : Address := Address.ofNat 0x02

/-- Address identifier for `RIPEMD160_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:40` at `59c1473d`. -/
def ripemd160Address : Address := Address.ofNat 0x03

/-- Address identifier for `IDENTITY_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:41` at `59c1473d`. -/
def identityAddress : Address := Address.ofNat 0x04

/-- Address identifier for `MODEXP_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:42` at `59c1473d`. -/
def modexpAddress : Address := Address.ofNat 0x05

/-- Address identifier for `ALT_BN128_ADD_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:43` at `59c1473d`. -/
def altBn128AddAddress : Address := Address.ofNat 0x06

/-- Address identifier for `ALT_BN128_MUL_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:44` at `59c1473d`. -/
def altBn128MulAddress : Address := Address.ofNat 0x07

/-- Address identifier for `ALT_BN128_PAIRING_CHECK_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:45` at `59c1473d`. -/
def altBn128PairingCheckAddress : Address := Address.ofNat 0x08

/-- Address identifier for `BLAKE2F_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:46` at `59c1473d`. -/
def blake2fAddress : Address := Address.ofNat 0x09

/-- Address identifier for `POINT_EVALUATION_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:47` at `59c1473d`. -/
def pointEvaluationAddress : Address := Address.ofNat 0x0a

/-- Address identifier for `BLS12_G1_ADD_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:48` at `59c1473d`. -/
def bls12G1AddAddress : Address := Address.ofNat 0x0b

/-- Address identifier for `BLS12_G1_MSM_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:49` at `59c1473d`. -/
def bls12G1MsmAddress : Address := Address.ofNat 0x0c

/-- Address identifier for `BLS12_G2_ADD_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:50` at `59c1473d`. -/
def bls12G2AddAddress : Address := Address.ofNat 0x0d

/-- Address identifier for `BLS12_G2_MSM_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:51` at `59c1473d`. -/
def bls12G2MsmAddress : Address := Address.ofNat 0x0e

/-- Address identifier for `BLS12_PAIRING_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:52` at `59c1473d`. -/
def bls12PairingAddress : Address := Address.ofNat 0x0f

/-- Address identifier for `BLS12_MAP_FP_TO_G1_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:53` at `59c1473d`. -/
def bls12MapFpToG1Address : Address := Address.ofNat 0x10

/-- Address identifier for `BLS12_MAP_FP2_TO_G2_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:54` at `59c1473d`. -/
def bls12MapFp2ToG2Address : Address := Address.ofNat 0x11

/-- Address identifier for `P256VERIFY_ADDRESS`.
EELS `src/ethereum/forks/amsterdam/vm/precompiled_contracts/__init__.py:55` at `59c1473d`. -/
def p256verifyAddress : Address := Address.ofNat 0x100

end STFSpec.Precompiles
