/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Curve

/-!
# secp256k1 recovery controls

Check complete recovered byte strings and the ordered failure branches against
the pinned EELS wrapper and `spec256k1`.
Spec guidance: `STFSpec/informal/modules/EthCurve.md` §§3 and 4.
-/

namespace STFSpec.Conformance.Curve.Secp256k1RecoveryControls

open STFSpec.Base STFSpec.Curve

private def generatorX : Nat :=
  0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798

private def scalarOrder : Nat := STFSpec.Field.Secp256k1.n

private def recover (r s : Nat) (v : Bool) (message : Nat) : Except SignatureError Bytes64 :=
  Secp256k1.recover (U256.ofNat r) (U256.ofNat s) v (Hash32.ofBytes32 (FixedBytes.ofNat message))

private def generatorKey : Bytes64 := FixedBytes.ofNat
  0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

private def maximalDigest : Nat := 2 ^ 256 - 1

#guard (recover generatorX generatorX false 0).toOption == some generatorKey
#guard (recover generatorX (scalarOrder - generatorX) true 0).toOption == some generatorKey

#guard (recover generatorX 1 false maximalDigest).toOption == some (FixedBytes.ofNat
  0x7501fd438a689b3a5b4f4f9fd8d50fcfe1c03e83bbcd12c5dd00f16dedbba50204c6b4c892f8750db69521f8adbb6ed6fe325f7521664233334d43a6248a14fb)
#guard (recover generatorX 1 true maximalDigest).toOption == some (FixedBytes.ofNat
  0xad559508790b9382966e9b8de912aa6b80dcdbdd19d88a30ccaddb93aa9e89c0b69ddb20b80bdc569f406295b1a7e29324e15a73d1dc8ac6ca15f340eebb5dcd)
#guard (recover generatorX 1 false 0).toOption == some (FixedBytes.ofNat
  0x8ff83d8cf12121491609c4939dc11c4aa35503508fe432dc5a5c1905608b92180b9e151c6d43bdf8daeaa7658ddf1e474ac027189417b08c63e0bb40fc96d0f3)
#guard (recover generatorX 1 true 0).toOption == some (FixedBytes.ofNat
  0x8ff83d8cf12121491609c4939dc11c4aa35503508fe432dc5a5c1905608b9218f461eae392bc42072515589a7220e1b8b53fd8e76be84f739c1f44be03692b3c)

#guard match recover 5 1 false 0 with
  | .error .notOnCurve => true
  | _ => false
#guard match recover 5 0 false 0 with
  | .error .notOnCurve => true
  | _ => false
#guard match recover scalarOrder 1 false 0 with
  | .error .malformed => true
  | _ => false
#guard match recover generatorX scalarOrder false 0 with
  | .error .malformed => true
  | _ => false
#guard match recover generatorX 0 false 0 with
  | .error .malformed => true
  | _ => false
#guard match recover generatorX 1 false 1 with
  | .error .recoveredInfinity => true
  | _ => false

end STFSpec.Conformance.Curve.Secp256k1RecoveryControls
