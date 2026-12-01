/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.Block
import STFSpec.Block.HeaderRlp
import STFSpec.Hash.KeccakQuery

/-!
# Block chain history

Library `EthBlock`. Store the supplied chain and observe its recent hashes.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–7.
-/

namespace STFSpec.Block

open STFSpec.Base STFSpec.Codec STFSpec.Hash

/-- Supplied full-state driver data. EELS `src/ethereum/forks/amsterdam/fork.py:155–163`. -/
structure BlockChain (σ : Type) where
  blocks : Array Block
  state : σ
  chainId : U64

/-- Copy the last at most 255 stored parent hashes and append the latest header's hash.
An empty history returns an empty array without a query.
EELS `src/ethereum/forks/amsterdam/fork.py:188–225`. -/
def getLast256BlockHashes {m : Type → Type} [Monad m] [KeccakQuery m] {σ : Type}
    (chain : BlockChain σ) : m (Array Hash32) := do
  match chain.blocks.back? with
  | none => pure #[]
  | some newest =>
    let parents := (chain.blocks.extract (chain.blocks.size - 255)).map (·.header.parentHash)
    let digest ← KeccakQuery.keccak (Rlp.encodeOf newest.header)
    pure (parents.push digest)

end STFSpec.Block
