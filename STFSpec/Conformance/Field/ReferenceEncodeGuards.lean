/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Field

/-!
# Exact-width reference field encoding controls

Check each complete encoding and decoded value under three square-root
metadata choices through the Field facade.
Spec guidance: `STFSpec/informal/modules/EthField.md` §§3–7.
-/

open STFSpec.Field PrimeFieldRef

private def checkEncoding (p width value : Nat) (expected : Array UInt8) : Bool :=
  if validModulus : 1 < p then
    ([none, some 0, some 12345] : List (Option Nat)).all fun metadata ↦
      letI : FieldModulus p := ⟨validModulus, metadata⟩
      match ofNat? (p := p) value with
      | none => false
      | some element =>
        if fits : element.toNat < 256 ^ width then
          let output := toBytesBE width element fits
          output.data == expected && (ofBytesBE? (p := p) output).map toNat == some value
        else false
  else false

#guard checkEncoding 2 0 0 #[]
#guard checkEncoding 2 3 0 #[0, 0, 0]
#guard checkEncoding 257 1 1 #[1]
#guard checkEncoding 257 1 255 #[255]
#guard checkEncoding 257 2 256 #[1, 0]
#guard checkEncoding 65537 4 0x0102 #[0, 0, 1, 2]

#guard checkEncoding Bn254.q 32 1 (Array.replicate 31 0 ++ #[1])
#guard checkEncoding Bn254.q 32 (Bn254.q - 1) #[
  0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6,
  0x81, 0x81, 0x58, 0x5d, 0x97, 0x81, 0x6a, 0x91, 0x68, 0x71, 0xca, 0x8d,
  0x3c, 0x20, 0x8c, 0x16, 0xd8, 0x7c, 0xfd, 0x46]

#guard checkEncoding Bls12381.q 64 (Bls12381.q - 1) (Array.replicate 16 0 ++ #[
  0x1a, 0x01, 0x11, 0xea, 0x39, 0x7f, 0xe6, 0x9a, 0x4b, 0x1b, 0xa7, 0xb6,
  0x43, 0x4b, 0xac, 0xd7, 0x64, 0x77, 0x4b, 0x84, 0xf3, 0x85, 0x12, 0xbf,
  0x67, 0x30, 0xd2, 0xa0, 0xf6, 0xb0, 0xf6, 0x24, 0x1e, 0xab, 0xff, 0xfe,
  0xb1, 0x53, 0xff, 0xff, 0xb9, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xaa, 0xaa])
