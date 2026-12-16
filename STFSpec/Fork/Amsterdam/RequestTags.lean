/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.BlockConfig

namespace STFSpec.Fork.Amsterdam

/-- The Amsterdam deposit request type byte.
EELS `src/ethereum/forks/amsterdam/requests.py:71`. -/
private def DEPOSIT_REQUEST_TYPE : UInt8 := 0x00

/-- The Amsterdam withdrawal request type byte.
EELS `src/ethereum/forks/amsterdam/requests.py:78`. -/
private def WITHDRAWAL_REQUEST_TYPE : UInt8 := 0x01

/-- The Amsterdam consolidation request type byte.
EELS `src/ethereum/forks/amsterdam/requests.py:86`. -/
private def CONSOLIDATION_REQUEST_TYPE : UInt8 := 0x02

/-- The Amsterdam builder deposit request type byte.
EELS `src/ethereum/forks/amsterdam/requests.py:93`. -/
private def BUILDER_DEPOSIT_REQUEST_TYPE : UInt8 := 0x03

/-- The Amsterdam builder exit request type byte.
EELS `src/ethereum/forks/amsterdam/requests.py:100`. -/
private def BUILDER_EXIT_REQUEST_TYPE : UInt8 := 0x04

/-- The selected Amsterdam request type bytes in source group order.
EELS `src/ethereum/forks/amsterdam/requests.py:71,78,86,93,100`. -/
def requestTags : Block.RequestTags where
  deposit := DEPOSIT_REQUEST_TYPE
  withdrawal := WITHDRAWAL_REQUEST_TYPE
  consolidation := CONSOLIDATION_REQUEST_TYPE
  builderDeposit := BUILDER_DEPOSIT_REQUEST_TYPE
  builderExit := BUILDER_EXIT_REQUEST_TYPE

end STFSpec.Fork.Amsterdam
