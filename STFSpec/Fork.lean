/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Fork.Amsterdam
import STFSpec.Fork.Amsterdam.WireLimits
import STFSpec.Fork.Amsterdam.SchemaIdentifiers
import STFSpec.Fork.Amsterdam.RequestTags

/-!
# STFSpec.Fork

Fork composition: Amsterdam parameter records, changed-behaviour fork modules, and the precompile table.

Library `EthFork`. Its allowed dependencies are listed in `scripts/boundaries.toml`
(see `STFSpec/informal/ARCHITECTURE.md` §3). Amsterdam system, block and transaction parameters,
VM pricing, limits, input schema identifiers and request tags are supplied.
Spec guidance: `STFSpec/informal/modules/EthFork.md`.
-/
