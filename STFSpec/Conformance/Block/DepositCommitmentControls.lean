/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block.DepositData
import STFSpec.Block.RequestsHash
import STFSpec.Conformance.Fixtures.Hex
import STFSpec.Vm.Core.Logs

/-!
# Archived deposit request commitment

Library `EthConformance`. Start at the logs of the recorded receipt, extract
the selected deposit, and check its complete emitted group and header commitment.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §4.
-/

namespace STFSpec.Conformance.Block.DepositCommitmentControls

open STFSpec.Base STFSpec.Block STFSpec.Vm.Core

private def decodeHex (label bytes : String) : Option ByteArray :=
  (STFSpec.Conformance.Internal.decodeHex label bytes).toOption

-- extra_logs.json, 0x36eabe2c3b2d, block 0, receipt 0.
private def depositContract : Address := Address.ofNat 0x00000000219ab540356cbb839cbe05303d7705fa
private def archiveTopic : Hash32 :=
  Hash32.ofBytes32
    (FixedBytes.ofNat 0x649bbc62d0e31342afea4e5cd82d4049e7e1ee912fc0889aa790803be39038c5)

private def ignoredLog : Log :=
  ⟨depositContract, #[], Bytes.ofByteArray (ByteArray.mk (Array.replicate 32 0))⟩

private def selectedLog : Option Log := do
  let event ← decodeHex "recorded deposit event" (
    "0x00000000000000000000000000000000000000000000000000000000000000a0000000" ++
    "000000000000000000000000000000000000000000000000000000010000000000000000" ++
    "000000000000000000000000000000000000000000000001400000000000000000000000" ++
    "000000000000000000000000000000000000000180000000000000000000000000000000" ++
    "000000000000000000000000000000020000000000000000000000000000000000000000" ++
    "000000000000000000000000300000000000000000000000000000000000000000000000" ++
    "000000000000000000000000000000000000000000000000010000000000000000000000" ++
    "000000000000000000000000000000000000000000000000000000000000000000000000" ++
    "200000000000000000000000000000000000000000000000000000000000000002000000" ++
    "000000000000000000000000000000000000000000000000000000000800000c3d5d53aa" ++
    "010000000000000000000000000000000000000000000000000000000000000000000000" ++
    "000000000000000000000000000000000000000060000000000000000000000000000000" ++
    "000000000000000000000000000000000000000000000000000000000000000000000000" ++
    "000000000000000000000000000000000000000000000000000000000000000000000000" ++
    "000000000000000003000000000000000000000000000000000000000000000000000000" ++
    "000000000800000000000000000000000000000000000000000000000000000000000000" ++
    "00"
  )
  return ⟨depositContract, #[archiveTopic], Bytes.ofByteArray event⟩

private def archivedGroup : Option ByteArray :=
  decodeHex "recorded deposit group" (
    "0x0000000000000000000000000000000000000000000000000000000000000000000000" ++
    "000000000000000000000000000100000000000000000000000000000000000000000000" ++
    "0000000000000000000200000c3d5d53aa01000000000000000000000000000000000000" ++
    "000000000000000000000000000000000000000000000000000000000000000000000000" ++
    "000000000000000000000000000000000000000000000000000000000000000000000000" ++
    "0000000000030000000000000000"
  )

private def extractSelected (logs : Array Log) : Except DepositError ByteArray := do
  logs.foldlM (fun acc log ↦ do
    if log.address == depositContract && log.topics[0]? == some archiveTopic then
      let payload ← extractDepositData log.data.toByteArray
      pure (acc ++ payload)
    else pure acc) ByteArray.empty

private def matchesArchive (logs : Array Log) : Bool :=
  ((do
    let payload ← (extractSelected logs).toOption
    let expected ← archivedGroup
    let group := ByteArray.mk #[0] ++ payload
    let digest := Hash32.ofBytes32 (FixedBytes.ofNat
      0xd8663bdb7abda70fcd266a67eadc7dd4b70c3ed06d132dd4c68011d4f41b3ce9)
    pure (payload.size == 192 && group == expected && computeRequestsHash [group] == digest))
    : Option Bool).getD false

#guard (selectedLog.map fun selected ↦ matchesArchive #[ignoredLog, selected]).getD false

private def otherTopic : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat 0xa5)

#guard (selectedLog.map fun selected ↦
  let secondOnly := { ignoredLog with topics := #[otherTopic, archiveTopic] }
  let wrongEmitter := { ignoredLog with address := Address.ofNat 0, topics := #[archiveTopic] }
  matchesArchive #[secondOnly, selected] && matchesArchive #[wrongEmitter, selected]).getD false

#guard (selectedLog.map fun selected ↦
  let bad := { ignoredLog with topics := #[archiveTopic, otherTopic] }
  match extractSelected #[bad, selected] with
  | .error .length => true
  | _ => false).getD false

end STFSpec.Conformance.Block.DepositCommitmentControls
