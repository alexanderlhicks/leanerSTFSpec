/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.Bytes
import STFSpec.Base.FixedBytes
import STFSpec.Base.U256
import STFSpec.Base.U64
import STFSpec.Base.ValueRecords
import STFSpec.Block.Access

/-!
# Raw transactions

Library `EthBlock`. Each decoded transaction retains its complete fields in source order.
The block entry carries either a legacy record or the complete supplied typed bytes.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–5 and 7.
-/

namespace STFSpec.Block

open STFSpec.Base

/-- Raw legacy transaction. EELS `src/ethereum/forks/amsterdam/transactions.py:89`. -/
structure LegacyTransaction where
  nonce : U256
  gasPrice : Nat
  gas : Nat
  to : Option Address
  value : U256
  data : Bytes
  v : U256
  r : U256
  s : U256

/-- Raw access-list transaction. EELS `src/ethereum/forks/amsterdam/transactions.py:172`. -/
structure AccessListTransaction where
  chainId : U64
  nonce : U256
  gasPrice : Nat
  gas : Nat
  to : Option Address
  value : U256
  data : Bytes
  accessList : Array Access
  yParity : U256
  r : U256
  s : U256

/-- Raw fee-market transaction. EELS `src/ethereum/forks/amsterdam/transactions.py:245`. -/
structure FeeMarketTransaction where
  chainId : U64
  nonce : U256
  maxPriorityFeePerGas : Nat
  maxFeePerGas : Nat
  gas : Nat
  to : Option Address
  value : U256
  data : Bytes
  accessList : Array Access
  yParity : U256
  r : U256
  s : U256

/-- Raw blob transaction. EELS `src/ethereum/forks/amsterdam/transactions.py:323`. -/
structure BlobTransaction where
  chainId : U64
  nonce : U256
  maxPriorityFeePerGas : Nat
  maxFeePerGas : Nat
  gas : Nat
  to : Address
  value : U256
  data : Bytes
  accessList : Array Access
  maxFeePerBlobGas : U256
  blobVersionedHashes : Array VersionedHash
  yParity : U256
  r : U256
  s : U256

/-- Raw set-code transaction. EELS `src/ethereum/forks/amsterdam/transactions.py:412`. -/
structure SetCodeTransaction where
  chainId : U64
  nonce : U64
  maxPriorityFeePerGas : Nat
  maxFeePerGas : Nat
  gas : Nat
  to : Address
  value : U256
  data : Bytes
  accessList : Array Access
  authorizations : Array Authorization
  yParity : U256
  r : U256
  s : U256

/-- The five decoded variants. EELS `src/ethereum/forks/amsterdam/transactions.py:493–499`. -/
inductive Transaction where
  | legacy (tx : LegacyTransaction)
  | accessList (tx : AccessListTransaction)
  | feeMarket (tx : FeeMarketTransaction)
  | blob (tx : BlobTransaction)
  | setCode (tx : SetCodeTransaction)

/-- Identify formats with an EIP-2930 access-list field, including an empty field.
EELS `src/ethereum/forks/amsterdam/transactions.py:505–510,1118–1130`. -/
def hasAccessList : Transaction → Bool :=
  fun tx =>
    match tx with
    | .legacy _ => false
    | .accessList _ | .feeMarket _ | .blob _ | .setCode _ => true

/-- One entry in the EELS block's transaction sequence.
EELS `src/ethereum/forks/amsterdam/blocks.py:308`. -/
inductive BlockTx where
  | legacy (tx : LegacyTransaction)
  | typed (bytes : ByteArray)

end STFSpec.Block
