/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Conformance.Stateless.VersionedHashesInputs
import STFSpec.Hash.Sha256Digest
import STFSpec.Stateless

/-!
# Versioned-hash guard controls

Library `EthConformance`. These checks call the public guard with complete
transaction wires and requested hash arrays. The full SSZ cases also call
the public input decoder and compare both ordered fields before the guard.
Spec guidance: `STFSpec/informal/modules/EthStateless.md` §4 and §7.
-/

namespace STFSpec.Conformance.Stateless.VersionedHashes

open STFSpec.Base STFSpec.Stateless

example : NewPayloadRequest → Bool := isValidVersionedHashes

private def hashOfNat (n : Nat) : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat n)

private def request (wires : Array ByteArray) (hashes : Array VersionedHash) : NewPayloadRequest :=
  { executionPayload := {
      parentHash := hashOfNat 0
      feeRecipient := Address.ofNat 0
      stateRoot := hashOfNat 0
      receiptsRoot := hashOfNat 0
      logsBloom := FixedBytes.ofNat 0
      prevRandao := FixedBytes.ofNat 0
      blockNumber := U64.ofNat 0
      gasLimit := U64.ofNat 0
      gasUsed := U64.ofNat 0
      timestamp := U64.ofNat 0
      extraData := ByteArray.empty
      baseFeePerGas := U256.ofNat 0
      blockHash := hashOfNat 0
      transactions := wires
      withdrawals := #[]
      blobGasUsed := U64.ofNat 0
      excessBlobGas := U64.ofNat 0
      blockAccessList := ByteArray.empty
      slotNumber := U64.ofNat 0
    }
    versionedHashes := hashes
    parentBeaconBlockRoot := hashOfNat 0
    executionRequests := ⟨#[], #[], #[], #[], #[]⟩ }


-- eest/90b4b5b77524
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      248, 97, 128, 10, 132, 7, 39, 14, 0, 148, 176, 213, 74, 10, 63, 95,
      189, 247, 171, 73, 46, 225, 128, 53, 200, 107, 49, 214, 45, 5, 128, 128,
      37, 160, 167, 90, 94, 169, 116, 113, 221, 136, 104, 221, 240, 160, 32, 91,
      39, 230, 139, 116, 106, 219, 211, 159, 192, 76, 116, 88, 153, 77, 122, 59,
      67, 96, 160, 88, 242, 200, 37, 213, 221, 122, 56, 184, 78, 36, 57, 174,
      108, 22, 210, 3, 243, 78, 227, 145, 184, 197, 251, 6, 70, 47, 235, 36,
      10, 196, 173
    ]
  ]
  #[]) == true

-- eest/e92597adaf78
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      248, 97, 128, 10, 132, 7, 39, 14, 0, 148, 2, 219, 166, 227, 241, 28,
      236, 178, 198, 255, 12, 101, 160, 199, 98, 69, 209, 116, 200, 69, 128, 128,
      37, 160, 182, 25, 94, 157, 74, 140, 243, 225, 78, 195, 15, 124, 142, 185,
      35, 144, 241, 101, 76, 176, 181, 173, 91, 93, 105, 44, 176, 96, 225, 100,
      154, 93, 160, 107, 28, 171, 7, 246, 227, 120, 3, 11, 136, 220, 195, 166,
      181, 136, 149, 103, 207, 171, 175, 12, 221, 107, 12, 88, 241, 168, 103, 86,
      91, 181, 46
    ]
  ]
  #[]) == true

-- eest/1ff4f9262e4c
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      248, 96, 128, 10, 131, 7, 161, 32, 148, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 128, 128, 37,
      160, 152, 25, 123, 198, 71, 40, 101, 189, 169, 57, 225, 241, 183, 50, 184,
      224, 85, 40, 87, 88, 19, 10, 52, 111, 156, 155, 97, 91, 57, 44, 213,
      174, 160, 38, 53, 148, 233, 35, 151, 200, 109, 100, 89, 209, 98, 105, 244,
      161, 107, 21, 99, 116, 255, 24, 142, 84, 100, 157, 22, 35, 98, 195, 30,
      26, 242
    ]
  ]
  #[]) == true

-- eest/8fbd223828a0
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      249, 1, 34, 128, 10, 132, 3, 147, 135, 0, 148, 0, 0, 191, 244, 105,
      132, 227, 114, 86, 145, 250, 84, 10, 140, 117, 137, 48, 13, 130, 130, 136,
      13, 224, 182, 179, 167, 100, 0, 1, 184, 184, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 59, 154,
      202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 3, 38, 160, 24, 35, 50, 223, 174, 135, 19, 50, 243, 196, 59, 43,
      107, 17, 242, 133, 17, 95, 207, 91, 144, 108, 85, 225, 134, 237, 56, 173,
      109, 66, 8, 161, 160, 49, 7, 239, 218, 117, 204, 169, 89, 207, 233, 247,
      83, 54, 24, 103, 125, 4, 37, 207, 110, 229, 253, 96, 248, 120, 161, 94,
      107, 171, 138, 100, 45
    ],
    ByteArray.mk #[
      248, 145, 1, 10, 132, 3, 147, 135, 0, 148, 0, 0, 100, 214, 120, 80,
      90, 212, 143, 140, 203, 9, 59, 198, 86, 19, 128, 14, 130, 130, 1, 176,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
      38, 160, 174, 145, 216, 1, 195, 139, 99, 254, 125, 56, 101, 1, 162, 22,
      147, 96, 37, 127, 113, 130, 96, 226, 5, 67, 206, 212, 34, 124, 250, 142,
      157, 178, 160, 68, 102, 75, 220, 55, 81, 76, 112, 236, 151, 68, 67, 186,
      37, 105, 90, 126, 181, 47, 245, 6, 66, 209, 163, 138, 11, 103, 170, 103,
      108, 3, 131
    ]
  ]
  #[]) == true

-- empty-sequence
#guard isValidVersionedHashes (request
  #[]
  #[]) == true

-- empty-with-requested
#guard isValidVersionedHashes (request
  #[]
  #[
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001
  ]) == false

-- legacy-only
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      223, 128, 1, 130, 82, 8, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 128, 27, 1, 2
    ]
  ]
  #[]) == true

-- ordered-and-repeated
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 1, 128, 1, 2
    ],
    ByteArray.mk #[
      223, 128, 1, 130, 82, 8, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 128, 27, 1, 2
    ],
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 2, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 3, 128, 1, 2
    ]
  ]
  #[
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000002,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000003
  ]) == true

-- order-differs
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 1, 128, 1, 2
    ],
    ByteArray.mk #[
      223, 128, 1, 130, 82, 8, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 128, 27, 1, 2
    ],
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 2, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 3, 128, 1, 2
    ]
  ]
  #[
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000003,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000002
  ]) == false

-- duplicate-missing
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 1, 128, 1, 2
    ],
    ByteArray.mk #[
      223, 128, 1, 130, 82, 8, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 128, 27, 1, 2
    ],
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 2, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 3, 128, 1, 2
    ]
  ]
  #[
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000002,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000003
  ]) == false

-- extra-requested
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 1, 128, 1, 2
    ],
    ByteArray.mk #[
      223, 128, 1, 130, 82, 8, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 128, 27, 1, 2
    ],
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 2, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 3, 128, 1, 2
    ]
  ]
  #[
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000002,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000003,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000003
  ]) == false

-- empty-transaction
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      223, 128, 1, 130, 82, 8, 148, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 128, 27, 1, 2
    ],
    ByteArray.mk #[],
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 2, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 3, 128, 1, 2
    ]
  ]
  #[]) == false

-- unsupported-transaction-tag
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 1, 128, 1, 2
    ],
    ByteArray.mk #[5],
    ByteArray.mk #[]
  ]
  #[
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001,
    hashOfNat 0x0100000000000000000000000000000000000000000000000000000000000001
  ]) == false

-- missing-blob-payload
#guard isValidVersionedHashes (request
  #[
    ByteArray.mk #[3],
    ByteArray.mk #[
      3, 248, 103, 1, 128, 1, 2, 130, 97, 168, 148, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128,
      128, 192, 1, 248, 66, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 160, 1, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 1, 128, 1, 2
    ]
  ]
  #[]) == false

private def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def appendHex? (bytes : ByteArray) : List Char → Option ByteArray
  | [] => some bytes
  | a :: b :: rest => do
    let high ← hexDigit? a
    let low ← hexDigit? b
    appendHex? (bytes.push (UInt8.ofNat (16 * high + low))) rest
  | [_] => none

private def parseHex? (text : String) : Option ByteArray :=
  appendHex? ByteArray.empty text.toList

private def checkFullInput (control : FullInput) : Bool :=
  let wire? := control.wireHex.foldlM (fun bytes chunk => appendHex? bytes chunk.toList)
    ByteArray.empty
  match wire? with
  | none => false
  | some wire =>
    if wire.size != control.size ||
        STFSpec.Hash.sha256 wire != FixedBytes.ofNat control.digest then
      false
    else
      match deserializeStatelessInput wire with
      | .error _ => false
      | .ok input =>
        let request := input.newPayloadRequest
        some request.executionPayload.transactions == control.transactionsHex.mapM parseHex? &&
          some (request.versionedHashes.map (fun hash => hash.toBytes.toByteArray)) ==
            control.hashesHex.mapM parseHex? &&
          isValidVersionedHashes request == control.accepted

#guard checkFullInput blobhashMultiple
#guard checkFullInput invalidBlobHashVersion
#guard checkFullInput reverseDistinct
#guard checkFullInput extraRepeat

end STFSpec.Conformance.Stateless.VersionedHashes
