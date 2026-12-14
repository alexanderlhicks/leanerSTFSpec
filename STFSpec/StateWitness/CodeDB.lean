/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.ValueRecords
import STFSpec.Commit.NodeDB
import STFSpec.State.WitnessError

/-!
# Witness code database

Library `EthStateWitness`. The database indexes raw witness bytecode by the oracle's
answers. Spec guidance: `STFSpec/informal/modules/EthStateWitness.md` W1, W5 and §§5–7.
-/

namespace STFSpec.StateWitness

open STFSpec.Base STFSpec.Hash STFSpec.State

/-- Witness bytecode indexed by hash. -/
structure CodeDB where
  /-- Consumers share this table read-only after construction. -/
  map : Std.HashMap Hash32 ByteArray

namespace CodeDB

/-- Every stored byte string hashes to its key under the supplied interpretation (F4). -/
def Authentic (H : ByteArray → Hash32) (db : CodeDB) : Prop :=
  ∀ h code, db.map[h]? = some code → H code = h

section

variable (consts : HashConsts)
local notation "EMPTY_CODE_HASH" => consts.emptyCodeHash

/-- Return empty bytes at the supplied reserved hash. Otherwise return the complete
stored bytes or the existing missing-code error with the requested hash.
Implements `src/ethereum/forks/amsterdam/witness_state.py:129–137` at the pin. -/
def getCode (db : CodeDB) (h : Hash32) : Except WitnessError ByteArray :=
  if h = EMPTY_CODE_HASH then .ok ByteArray.empty
  else
    match db.map[h]? with
    | some code => .ok code
    | none => .error (.missing (.code h))

/-- At the supplied reserved hash, the read returns empty bytes without consulting the table. -/
private theorem getCode_emptyCodeHash (db : CodeDB) :
    getCode consts db EMPTY_CODE_HASH = .ok ByteArray.empty :=
  ite_eq_left rfl

/-- At any other hash, the read returns the table entry or the missing-code error. -/
private theorem getCode_nonreserved (db : CodeDB) (h : Hash32) (other : h ≠ EMPTY_CODE_HASH) :
    getCode consts db h = match db.map[h]? with
      | some code => .ok code
      | none => .error (.missing (.code h)) :=
  ite_eq_right other

end

private def insertCode {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : CodeDB) (code : ByteArray) : m CodeDB := do
  let hash ← KeccakQuery.keccak code
  pure ⟨db.map.insert hash code⟩

/-- Query each complete byte string once in input order. The last equal answer wins.
Implements `src/ethereum/forks/amsterdam/witness_state.py:33–35` at the pin. -/
def build {m : Type → Type} [Monad m] [KeccakQuery m]
    (codes : Array ByteArray) : m CodeDB :=
  codes.foldlM insertCode ⟨{}⟩

private def buildReference {m : Type → Type} [Monad m] [KeccakQuery m]
    (codes : List ByteArray) (db : CodeDB) : m CodeDB :=
  codes.foldlM insertCode db

private theorem build_eq_reference {m : Type → Type} [Monad m] [KeccakQuery m]
    (codes : Array ByteArray) : build (m := m) codes = buildReference codes.toList ⟨{}⟩ := by
  simp only [build, buildReference, ← Array.foldlM_toList]

/-- A monad map that preserves `pure`, `bind` and the oracle query carries the reference
construction in the source monad to the same construction in the target monad. -/
private theorem reference_map
    {m n : Type → Type} [Monad m] [Monad n] [KeccakQuery m] [KeccakQuery n]
    (transport : (α : Type) → m α → n α)
    (pureEq : ∀ {α : Type} (value : α), transport α (pure value) = pure value)
    (bindEq : ∀ {α β : Type} (step : m α) (next : α → m β),
      transport β (step >>= next) = transport α step >>= fun value ↦ transport β (next value))
    (queryEq : ∀ input, transport Hash32 (KeccakQuery.keccak (m := m) input) =
      KeccakQuery.keccak (m := n) input)
    (codes : List ByteArray) (db : CodeDB) :
    transport CodeDB (buildReference (m := m) codes db) = buildReference (m := n) codes db := by
  induction codes generalizing db with
  | nil => exact pureEq db
  | cons code rest ih =>
    simp only [buildReference, List.foldlM_cons, insertCode] at ih ⊢
    simp only [bindEq, pureEq, queryEq, ih]

/-- A monad map that preserves `pure`, `bind` and the oracle query carries `build` in the source
monad to `build` in the target monad. -/
private theorem build_map
    {m n : Type → Type} [Monad m] [Monad n] [KeccakQuery m] [KeccakQuery n]
    (transport : (α : Type) → m α → n α)
    (pureEq : ∀ {α : Type} (value : α), transport α (pure value) = pure value)
    (bindEq : ∀ {α β : Type} (step : m α) (next : α → m β),
      transport β (step >>= next) = transport α step >>= fun value ↦ transport β (next value))
    (queryEq : ∀ input, transport Hash32 (KeccakQuery.keccak (m := m) input) =
      KeccakQuery.keccak (m := n) input)
    (codes : Array ByteArray) :
    transport CodeDB (build (m := m) codes) = build (m := n) codes := by
  rw [build_eq_reference, build_eq_reference]
  exact reference_map transport pureEq bindEq queryEq _ _

/-- Under any oracle instance on `Id`, inserting `codes` into `db` with the reference construction
gives the same table as the pure node-database model under that oracle, started from the table
of `db`. -/
private theorem reference_pure_map (query : KeccakQuery Id) (codes : List ByteArray)
    (db : CodeDB) :
    (@buildReference Id _ query codes db).map =
      (Commit.NodeDB.model query.keccak codes ⟨db.map⟩).map := by
  induction codes generalizing db with
  | nil => rfl
  | cons code codes ih =>
    change (@buildReference Id _ query codes ⟨db.map.insert (query.keccak code) code⟩).map =
      (Commit.NodeDB.model query.keccak codes ⟨db.map.insert (query.keccak code) code⟩).map
    exact ih ⟨db.map.insert (query.keccak code) code⟩

private theorem reference_id_map_eq_model (codes : List ByteArray) (db : CodeDB) :
    (buildReference (m := Id) codes db).map =
      (Commit.NodeDB.model keccak256 codes ⟨db.map⟩).map :=
  reference_pure_map (inferInstance : KeccakQuery Id) codes db

/-- Under any oracle instance on `Id`, every entry of the built table hashes to its key under
that oracle. -/
private theorem authentic_build_pure (query : KeccakQuery Id) (codes : Array ByteArray) :
    Authentic query.keccak (@build Id _ query codes) := by
  letI : KeccakQuery Id := query
  rw [build_eq_reference]
  intro hash code found
  rw [reference_pure_map] at found
  have empty : Commit.NodeDB.Authentic query.keccak ⟨{}⟩ := by
    intro key entry lookup
    simp only [Std.HashMap.getElem?_empty] at lookup
    contradiction
  exact Commit.NodeDB.authentic_model query.keccak codes.toList ⟨{}⟩ empty hash code found

private theorem authentic_build_id (codes : Array ByteArray) :
    Authentic keccak256 (build (m := Id) codes) :=
  authentic_build_pure (inferInstance : KeccakQuery Id) codes

private theorem lookup_build_id (codes : Array ByteArray) (key : Hash32) :
    (build (m := Id) codes).map[key]? = codes.toList.foldl
      (fun previous code ↦ if keccak256 code = key then some code else previous) none := by
  rw [build_eq_reference, reference_id_map_eq_model, Commit.NodeDB.lookup_model,
    Std.HashMap.getElem?_empty]

/-- If the reserved empty-code hash is the oracle answer for empty bytes and the table is
authentic under the oracle, then every successful read returns bytes whose oracle answer is the
requested hash. -/
private theorem getCode_success_authentic (query : KeccakQuery Id)
    (consts : HashConsts) (db : CodeDB)
    (sameEmpty : consts.emptyCodeHash = query.keccak ByteArray.empty)
    (authentic : Authentic query.keccak db) (h : Hash32) (code : ByteArray)
    (success : getCode consts db h = .ok code) :
    query.keccak code = h := by
  by_cases reserved : h = consts.emptyCodeHash
  · rw [reserved, getCode_emptyCodeHash] at success
    cases success
    exact sameEmpty.symm.trans reserved.symm
  · rw [getCode_nonreserved consts db h reserved] at success
    cases found : db.map[h]? with
    | none => rw [found] at success; contradiction
    | some entry =>
      rw [found] at success
      cases success
      exact authentic h _ found

/-- With the constants and the table both built under one oracle instance on `Id`, every
successful read returns bytes whose oracle answer is the requested hash. -/
private theorem getCode_after_pure_build
    (query : KeccakQuery Id) (codes : Array ByteArray) (h : Hash32) (code : ByteArray)
    (success : getCode (@HashConsts.query Id _ query) (@build Id _ query codes) h = .ok code) :
    query.keccak code = h :=
  getCode_success_authentic query _ _ rfl (authentic_build_pure query codes) h code success

end CodeDB
end STFSpec.StateWitness
