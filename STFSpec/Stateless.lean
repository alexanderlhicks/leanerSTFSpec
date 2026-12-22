/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Stateless.ExecutionRequests
import STFSpec.Stateless.ExecutionRequestsSsz
import STFSpec.Stateless.ExecutionRequestsWire
import STFSpec.Stateless.ExecutionWitness
import STFSpec.Stateless.ExecutionWitnessSsz
import STFSpec.Stateless.Guest
import STFSpec.Stateless.GuestOutcome
import STFSpec.Stateless.HeaderChain
import STFSpec.Stateless.Input
import STFSpec.Stateless.InputDecode
import STFSpec.Stateless.InputSsz
import STFSpec.Stateless.NewPayloadSsz
import STFSpec.Stateless.Output
import STFSpec.Stateless.Payload
import STFSpec.Stateless.PayloadError
import STFSpec.Stateless.PayloadHeader
import STFSpec.Stateless.PayloadSsz
import STFSpec.Stateless.ProtocolFork
import STFSpec.Stateless.RequestItemSsz
import STFSpec.Stateless.RequestItems
import STFSpec.Stateless.SchemaIdentifiers
import STFSpec.Stateless.VersionedHashes
import STFSpec.Stateless.WireLimits

/-!
# STFSpec.Stateless

The stateless guest: input/witness codecs, header-chain validation, `verifyStatelessNewPayload`, `runStatelessGuest`.

Library `EthStateless`. Its allowed dependencies are listed in `scripts/boundaries.toml`
(see `STFSpec/informal/ARCHITECTURE.md` §3). The raw execution witness and complete
historical `ProtocolFork` identifiers with their forward tags are supplied.
The five raw execution-request item carriers retain all independent Base fields.
Their actual fixed-container SSZ dictionaries and fifteen Q81 certificates are supplied.
The raw `ExecutionRequests` aggregate retains all five independent ordered arrays.
Its actual progressive SSZ dictionary and three Q81 certificates are supplied.
The raw `ExecutionPayload` and `NewPayloadRequest` retain all nineteen/four fields,
including complete Block withdrawals and the actual execution-request aggregate.
The raw `StatelessInput` retains the complete request, witness and Base `U64` chain ID.
The actual input, execution witness, execution payload and new-payload request SSZ dictionaries
and their three Q81 certificates each are supplied
separately from serialization/root support, decoding and guest composition.
Selected schema identifiers use Fork-owned values and a private bounded nominal transport.
The concrete output record, serializer and zero sentinel have complete layout, size
and injectivity laws under the spec guidance document §§3/7. The guest outcome
carriers project to that record.
The private R3–R5 byte entry roots the admitted request and prepares the witness
context for the selected parent.
The private R7 assembly builds the implied header and ordered block transactions.
`deserializeStatelessInput` implements the selected input decoder and has a private
canonicality theorem in both directions. The admitted decoder supplies the
request-root proof. Guest execution remains open.
Spec guidance: `STFSpec/informal/modules/EthStateless.md`.
-/
