/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.StateWitness

/-!
# Witness code lookup controls

Library `EthConformance`. Check W5 through the StateWitness facade.
Spec guidance: `STFSpec/informal/modules/EthStateWitness.md` §4.
-/

namespace STFSpec.Conformance.StateWitness.CodeDBGetCodeControls

open STFSpec.Base STFSpec.Hash STFSpec.State STFSpec.StateWitness

private def readCode : HashConsts → CodeDB → Hash32 → Except WitnessError ByteArray :=
  CodeDB.getCode

private def literal := HashConsts.literals
private def code : ByteArray := ⟨#[0, 0x80, 0xff, 0, 0x61, 0]⟩
private def shadow : ByteArray := ⟨#[0xde, 0xad, 0, 0xff]⟩
private def hit : Hash32 := Id.run (KeccakQuery.keccak (m := Id) code)
private def rawKey : Hash32 := Hash32.ofBytes32 (FixedBytes.ofNat
  0x8c004428bd91fa072b81026b80aa5550cd00fa12218e5500bd19245e56a7ae03)

private def keyBytes : List UInt8 := [0x8c, 0x00, 0x44, 0x28, 0xbd, 0x91, 0xfa, 0x07,
  0x2b, 0x81, 0x02, 0x6b, 0x80, 0xaa, 0x55, 0x50, 0xcd, 0x00, 0xfa, 0x12, 0x21, 0x8e, 0x55, 0x00,
  0xbd, 0x19, 0x24, 0x5e, 0x56, 0xa7, 0xae, 0x03]

private def noEntries : CodeDB := ⟨{}⟩
private def entries : CodeDB := ⟨(noEntries.map.insert literal.emptyCodeHash shadow).insert hit code⟩
private def withEmpty : CodeDB := ⟨entries.map.insert rawKey ByteArray.empty⟩
private def alternate : HashConsts := { literal with emptyCodeHash := hit }

private def successMatches (result : Except WitnessError ByteArray) (expected : ByteArray) : Bool :=
  match result with
  | .ok actual => actual == expected
  | .error _ => false

private def completeMiss (result : Except WitnessError ByteArray) : Bool :=
  match result with
  | .error (.missing (.code got)) => got == rawKey && got.toBytes.toList == keyBytes
  | _ => false

#guard rawKey.toBytes.toList == keyBytes && rawKey != literal.emptyCodeHash && rawKey != hit
#guard (withEmpty.map[rawKey]? == some ByteArray.empty) && (entries.map[rawKey]?).isNone
#guard (withEmpty.map[literal.emptyCodeHash]? == some shadow) &&
  (withEmpty.map[hit]? == some code) && !shadow.isEmpty && !code.isEmpty && literal.emptyCodeHash != hit
#guard successMatches (readCode literal noEntries literal.emptyCodeHash) ByteArray.empty
#guard successMatches (readCode literal withEmpty literal.emptyCodeHash) ByteArray.empty
#guard successMatches (readCode literal withEmpty hit) code
#guard successMatches (readCode literal withEmpty rawKey) ByteArray.empty
#guard completeMiss (readCode literal entries rawKey)
#guard successMatches (readCode alternate withEmpty hit) ByteArray.empty
#guard successMatches (readCode alternate withEmpty literal.emptyCodeHash) shadow

private abbrev Observe := _root_.StateM (List ByteArray)

@[instance_reducible] private def recordQuery : KeccakQuery Observe where
  keccak bytes := modifyGet fun prev ↦ (Id.run (KeccakQuery.keccak (m := Id) bytes), prev ++ [bytes])

private def history : List ByteArray := [⟨#[0, 0x91, 0xff, 0, 0x47]⟩, ByteArray.empty,
  ⟨#[0xff, 0x80, 0, 0xce]⟩]
private def primer : ByteArray := ⟨#[0, 0x3e, 0xb1, 0xff, 0, 0x0c]⟩

private def unchanged (consts : HashConsts) (db : CodeDB) (h : Hash32)
    (expected : Except WitnessError ByteArray → Bool) : Bool :=
  let action : Observe (Except WitnessError ByteArray × List ByteArray) := do
    let _ ← recordQuery.keccak primer
    let prior ← get
    let answer ← (pure (readCode consts db h) : Observe (Except WitnessError ByteArray))
    return (answer, prior)
  let ((answer, prior), after) := action.run history
  expected answer && prior == history ++ [primer] && after == prior

#guard unchanged literal withEmpty rawKey (fun result => successMatches result ByteArray.empty)
#guard unchanged literal entries rawKey completeMiss
#guard unchanged literal withEmpty literal.emptyCodeHash (fun result => successMatches result ByteArray.empty)
#guard unchanged literal withEmpty hit (fun result => successMatches result code)
#guard unchanged alternate withEmpty hit (fun result => successMatches result ByteArray.empty)
#guard unchanged alternate withEmpty literal.emptyCodeHash (fun result => successMatches result shadow)

end STFSpec.Conformance.StateWitness.CodeDBGetCodeControls
