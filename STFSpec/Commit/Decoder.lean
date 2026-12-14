/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/
import STFSpec.Commit.IncrementalMPT
import STFSpec.Commit.NodeDB
import STFSpec.Commit.Compact
import Std.Data.TreeSet.Lemmas

/-!
# Complete eager witness decoding

Library `EthCommit`. Pinned EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:885–1065`.
Actual query answers and original raw encodings are retained. Database keys detect
current-path cycles; siblings remain independent occurrences. The current path is a
persistent ordered set: each level shares its parent's set and adds O(log d) nodes, so
a chain of depth d holds O(d log d) set nodes rather than O(d²) (EthCommit C17). The two termination
measures occur only in proofs, imposing no runtime bound or admission predicate.
Spec guidance: `STFSpec/informal/modules/EthCommit.md` C13–C17; Q55.
-/

namespace STFSpec.Commit
open STFSpec.Base STFSpec.Hash STFSpec.Codec

private theorem remaining_insert_lt (db : NodeDB) (path : Std.TreeSet Hash32 compare)
    (key : Hash32) (present : db.map.contains key = true)
    (fresh : path.contains key = false) :
    (db.map.keys.filter (fun k => !(path.insert key).contains k)).length <
      (db.map.keys.filter (fun k => !path.contains k)).length := by
  have hkeys : db.map.keys.contains key = true := by
    rw [Std.HashMap.contains_keys]
    exact present
  obtain ⟨k, hk, hbeq⟩ := List.contains_iff_exists_mem_beq.mp hkeys
  have hkk : key = k := by simpa using hbeq
  subst hkk
  have hkmem : key ∈ db.map.keys.filter (fun k => !path.contains k) :=
    List.mem_filter.mpr ⟨hk, by simp only [fresh, Bool.not_false]⟩
  have filter_eq :
      (db.map.keys.filter (fun k => !path.contains k)).filter (fun k => !(key == k)) =
        db.map.keys.filter (fun k => !(path.insert key).contains k) := by
    rw [List.filter_filter]
    congr 1
    funext k
    simp only [Std.TreeSet.contains_insert, Std.compare_beq_eq_beq, Bool.not_or]
  rw [← filter_eq]
  have hle := List.length_filter_le (fun k => !(key == k))
    (db.map.keys.filter (fun k => !path.contains k))
  have hne : ((db.map.keys.filter (fun k => !path.contains k)).filter
      (fun k => !(key == k))).length ≠
      (db.map.keys.filter (fun k => !path.contains k)).length := by
    intro heq
    have hkeep := List.length_filter_eq_length_iff.mp heq key hkmem
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true] at hkeep
  omega

private theorem inserted_key_on_path (onPath : Std.TreeSet Hash32 compare) (key : Hash32) :
    (onPath.insert key).contains key = true := by
  simp [Std.TreeSet.contains_insert, Std.ReflOrd.compare_self]

private theorem ancestor_stays_on_path (onPath : Std.TreeSet Hash32 compare)
    (key ancestor : Hash32) (present : onPath.contains ancestor = true) :
    (onPath.insert key).contains ancestor = true := by
  simp [Std.TreeSet.contains_insert, present]

/-- Continuation form preserves the exact plain-Monad bind tree. -/
private def acquire {m : Type → Type} [Monad m] [KeccakQuery m]
    (raw : ByteArray) (next : Option Hash32 → m (Except TrieError Ref)) :
    m (Except TrieError Ref) :=
  if raw.size < 32 then next none else do
    let answer ← KeccakQuery.keccak raw
    next (some answer)

private def resolveChildren {m : Type → Type} [Monad m]
    (items : List RlpItem)
    (resolve : (item : RlpItem) → item ∈ items → m (Except TrieError Ref)) :
    m (Except TrieError (List Ref)) :=
  match items with
  | [] => pure (.ok [])
  | item :: rest => do
    let head ← resolve item List.mem_cons_self
    match head with
    | .error error => pure (.error error)
    | .ok child =>
      let tail ← resolveChildren rest (fun x hx => resolve x (List.mem_cons_of_mem item hx))
      pure (tail.map (child :: ·))

private def resolveRef {m : Type → Type} [Monad m] (db : NodeDB)
    (item : RlpItem)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (inline : (xs : List RlpItem) → item = .list xs → m (Except TrieError Ref)) :
    m (Except TrieError Ref) :=
  match item with
  | .bytes bytes =>
    if bytes.size = 0 then pure (.ok none) else
      match Hash32.ofBytes? (Bytes.ofByteArray bytes) with
      | none => pure (.error (.malformed (.refLength bytes.size)))
      | some key =>
        match h : db.map[key]? with
        | none => pure (.ok (some (.hashed key)))
        | some raw => entry key raw h
  | .list xs => inline xs rfl

private theorem child_encodable (xs : List RlpItem) (hx : Rlp.Encodable (.list xs))
    (item : RlpItem) (hm : item ∈ xs) : Rlp.Encodable item :=
  (Rlp.encodable_list_iff xs).mp hx |>.1 item hm

private def interpret {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (item : RlpItem) (hx : Rlp.Encodable item) (enc : Enc) :
    m (Except TrieError Ref) :=
  match item with
  | .bytes bytes =>
    if bytes.size = 0 then pure (.ok none)
    else pure (.error (.malformed .nonEmptyString))
  | .list xs =>
    let resolve : (child : RlpItem) → child ∈ xs → m (Except TrieError Ref) :=
      fun child hm =>
      resolveRef db child entry fun ys heq =>
        acquire (Rlp.encode (.list ys)) fun childHash =>
          match hparse : Rlp.decode (Rlp.encode (.list ys)) with
          | .error _ => False.elim (by
              have hi := Rlp.decode_encode child (child_encodable xs hx child hm)
              rw [heq] at hi
              rw [hi] at hparse
              contradiction)
          | .ok parsed =>
            interpret db entry parsed
              (Rlp.decode_success_encodable (Rlp.encode (.list ys)) parsed hparse)
              ⟨Rlp.encode (.list ys), childHash⟩
    match hxs : xs with
    | [pathItem, valueItem] =>
      match pathItem with
      | .list _ => pure (.error (.malformed .compactPathList))
      | .bytes compact =>
        match compactToNibbles compact with
        | .error error => pure (.error error)
        | .ok (path, leaf) =>
          if leaf then
            match valueItem with
            | .list _ => pure (.error (.malformed .leafValueList))
            | .bytes value => pure (.ok (some (.leaf path value enc)))
          else if path.size = 0 then pure (.error (.malformed .pathEmpty)) else do
            let result ← resolve valueItem (by rw [hxs]; simp)
            match result with
            | .error error => pure (.error error)
            | .ok (some child@(.branch ..)) | .ok (some child@(.hashed ..)) =>
              pure (.ok (some (.ext path child enc)))
            | .ok _ => pure (.error (.malformed .extChild))
    | _ =>
      if hlen : xs.length = 17 then do
        let result ← resolveChildren (xs.take 16)
          (fun child hm => resolve child (List.mem_of_mem_take hm))
        match result with
        | .error error => pure (.error error)
        | .ok children =>
          let value : ByteArray := match xs[16]'(by omega) with
            | .bytes bytes => bytes
            | .list _ => ByteArray.empty
          let occupied : Nat := (children.filter Option.isSome).length +
            (if value.size = 0 then 0 else 1)
          if occupied < 2 then pure (.error (.malformed (.occupancy occupied)))
          else pure (.ok (some (.branch children.toArray value enc)))
      else pure (.error (.malformed (.badListLength xs.length)))
termination_by sizeOf item
decreasing_by
  have hi := Rlp.decode_encode child (child_encodable xs hx child hm)
  rw [heq] at hi
  have hmSize := List.sizeOf_lt_of_mem hm
  simp_all
  omega

private def decodeEntry {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : NodeDB) (onPath : Std.TreeSet Hash32 compare) (key : Hash32)
    (raw : ByteArray) (_hlookup : db.map[key]? = some raw) :
    m (Except TrieError Ref) :=
  if _hcycle : onPath.contains key then pure (.error (.malformed .cycle)) else
    acquire raw fun hash? =>
      match hparse : Rlp.decode raw with
      | .error _ => pure (.error (.malformed .rlp))
      | .ok item => interpret db
          (fun child bytes hchild => decodeEntry db (onPath.insert key) child bytes hchild)
          item (Rlp.decode_success_encodable raw item hparse) ⟨raw, hash?⟩
termination_by (db.map.keys.filter (fun k => !onPath.contains k)).length
decreasing_by
  apply remaining_insert_lt
  · simp [Std.HashMap.contains_eq_isSome_getElem?, _hlookup]
  · exact Bool.eq_false_iff.mpr _hcycle

private theorem acquire_short {m : Type → Type} [Monad m] [KeccakQuery m]
    (raw : ByteArray) (next : Option Hash32 → m (Except TrieError Ref))
    (short : raw.size < 32) : acquire raw next = next none := by
  simp only [acquire, ite_eq_left short]

private theorem acquire_long {m : Type → Type} [Monad m] [KeccakQuery m]
    (raw : ByteArray) (next : Option Hash32 → m (Except TrieError Ref))
    (long : 32 ≤ raw.size) : acquire raw next = (do
      let answer ← KeccakQuery.keccak raw
      next (some answer)) := by
  simp only [acquire, ite_eq_right (show ¬ raw.size < 32 by omega)]

private theorem resolveChildren_cons {m : Type → Type} [Monad m]
    (item : RlpItem) (rest : List RlpItem)
    (resolve : (x : RlpItem) → x ∈ item :: rest → m (Except TrieError Ref)) :
    resolveChildren (item :: rest) resolve = (do
      let head ← resolve item List.mem_cons_self
      match head with
      | .error error => pure (.error error)
      | .ok child =>
        let tail ← resolveChildren rest (fun x hx => resolve x (List.mem_cons_of_mem item hx))
        pure (tail.map (child :: ·))) := rfl

private theorem entry_cycle {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : NodeDB) (onPath : Std.TreeSet Hash32 compare) (key : Hash32)
    (raw : ByteArray) (lookup : db.map[key]? = some raw)
    (cycle : onPath.contains key = true) :
    decodeEntry (m := m) db onPath key raw lookup = pure (.error (.malformed .cycle)) := by
  rw [decodeEntry]
  simp only [cycle, dite_true]

private theorem resolve_empty {m : Type → Type} [Monad m] (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (inline : (xs : List RlpItem) → RlpItem.bytes ByteArray.empty = .list xs →
      m (Except TrieError Ref)) :
    resolveRef db (.bytes ByteArray.empty) entry inline = pure (.ok none) := rfl

private theorem entry_fresh {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : NodeDB) (onPath : Std.TreeSet Hash32 compare) (key : Hash32)
    (raw : ByteArray) (lookup : db.map[key]? = some raw)
    (fresh : onPath.contains key = false) :
    decodeEntry (m := m) db onPath key raw lookup =
      acquire raw (fun hash? =>
        match hparse : Rlp.decode raw with
        | .error _ => pure (.error (.malformed .rlp))
        | .ok item => interpret db
            (fun child bytes hchild => decodeEntry db (onPath.insert key) child bytes hchild)
            item (Rlp.decode_success_encodable raw item hparse) ⟨raw, hash?⟩) := by
  rw [decodeEntry]
  simp only [fresh, Bool.false_eq_true, dite_false]

private theorem interpreted_leaf {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (compact value : ByteArray) (path : Nibbles) (enc : Enc)
    (hx : Rlp.Encodable (.list [.bytes compact, .bytes value]))
    (hcompact : compactToNibbles compact = .ok (path, true)) :
    interpret db entry (.list [.bytes compact, .bytes value]) hx enc =
      pure (.ok (some (.leaf path value enc))) := by
  rw [interpret]
  simp only [hcompact, ite_true]

private theorem interpreted_string {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (bytes : ByteArray) (hx : Rlp.Encodable (.bytes bytes)) (enc : Enc) :
    interpret db entry (.bytes bytes) hx enc =
      (if bytes.size = 0 then pure (.ok none)
       else pure (.error (.malformed .nonEmptyString))) := by
  rw [interpret]

private theorem acquisition_underlying_failure {m : Type → Type} {ε : Type}
    [Monad m] [LawfulMonad m] [KeccakQuery (ExceptT ε m)]
    (raw : ByteArray) (next : Option Hash32 → ExceptT ε m (Except TrieError Ref))
    (long : 32 ≤ raw.size) (error : ε)
    (hquery : KeccakQuery.keccak (m := ExceptT ε m) raw =
      ExceptT.mk (pure (.error error))) :
    (acquire raw next).run = pure (.error error) := by
  rw [acquire_long raw next long, hquery]
  simp only [ExceptT.run_bind, ExceptT.run_mk, pure_bind]

private theorem children_first_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (item : RlpItem) (rest : List RlpItem)
    (resolve : (x : RlpItem) → x ∈ item :: rest → m (Except TrieError Ref))
    (error : TrieError) (hhead : resolve item List.mem_cons_self = pure (.error error)) :
    resolveChildren (item :: rest) resolve = pure (.error error) := by
  rw [resolveChildren_cons, hhead]
  simp only [pure_bind]

/-- Complete eager decoding, with the caller-supplied empty root bypassing lookup/query.
EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:885–984,1046–1054` at the pin. -/
def decodeRoot {m : Type → Type} [Monad m] [KeccakQuery m]
    (emptyRoot : Hash32) (db : NodeDB) (r : Hash32) : m (Except TrieError Ref) :=
  if r = emptyRoot then pure (.ok none) else
    match h : db.map[r]? with
    | none => pure (.error (.missingRoot r))
    | some raw => decodeEntry db ∅ r raw h

/-- The 64-nibble key length of a secured trie (`SECURED_TRIE_KEY_NIBBLES`).
EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:47` at the pin. -/
def securedTrieKeyNibbles : Nat := 64

private theorem ext_child_smaller (path : Nibbles) (child : Node) (enc : Enc) :
    sizeOf (some child : Ref) < sizeOf (some (.ext path child enc) : Ref) := by
  simp only [Option.some.sizeOf_spec, Node.ext.sizeOf_spec]
  omega

private theorem branch_child_smaller (children : Array Ref) (value : ByteArray)
    (enc : Enc) (child : Ref) (hchild : child ∈ children.toList) :
    sizeOf child < sizeOf (some (.branch children value enc) : Ref) := by
  have h := Array.sizeOf_lt_of_mem (show child ∈ children from by simpa using hchild)
  simp only [Option.some.sizeOf_spec, Node.branch.sizeOf_spec]
  omega

/-- Path lengths of every decoded occurrence against the nibbles that remain of the
secured key (Q90). Absence and hashed stubs pass; a leaf's path must use exactly the
remaining nibbles, an extension path must be strictly shorter than them, and a
branch needs at least one, each child receiving one fewer. Pure: no query or effect.
EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:987–1013` at the pin. -/
def securedPathsOk (root : Ref) (remaining : Nat) : Bool :=
  match root with
  | none => true
  | some (.hashed _) => true
  | some (.leaf path _ _) => path.size == remaining
  | some (.ext path child _) =>
    decide (path.size < remaining) && securedPathsOk (some child) (remaining - path.size)
  | some (.branch children _ _) =>
    decide (0 < remaining) &&
      children.toList.attach.all (fun child => securedPathsOk child.val (remaining - 1))
termination_by sizeOf root
decreasing_by
  · exact ext_child_smaller _ _ _
  · exact branch_child_smaller _ _ _ _ child.property

/-- Preserve the supplied secured flag and the complete decoded partial root. A secured
decode then checks every decoded path length (Q90) after the whole reachable trie has
decoded, so every node-decode diagnostic precedes `securedPathLength`; an unsecured
decode is unchanged. EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:1016–1065`
at the pin. -/
def decodeWitnessToMpt {m : Type → Type} [Monad m] [KeccakQuery m]
    (emptyRoot : Hash32) (db : NodeDB) (r : Hash32) (secured : Bool) :
    m (Except TrieError IncrementalMPT) := do
  let result ← decodeRoot emptyRoot db r
  pure (result.bind (fun root =>
    if secured && !securedPathsOk root securedTrieKeyNibbles then
      .error (.malformed .securedPathLength)
    else .ok (IncrementalMPT.mk secured root)))

/-- The supplied empty root returns `pure (.ok none)` with no lookup or local query.
This retains the literal plain-Monad expression, without assuming laws for `pure`. -/
theorem decodeRoot_empty {m : Type → Type} [Monad m] [KeccakQuery m]
    (emptyRoot : Hash32) (db : NodeDB) :
    decodeRoot (m := m) emptyRoot db emptyRoot = pure (.ok none) := by
  simp only [decodeRoot, ite_true]

/-- A missing nonempty root fails before querying, for an arbitrary Monad. -/
theorem decodeRoot_missing {m : Type → Type} [Monad m] [KeccakQuery m]
    (emptyRoot : Hash32) (db : NodeDB) (r : Hash32)
    (hne : r ≠ emptyRoot) (hmissing : db.map[r]? = none) :
    decodeRoot (m := m) emptyRoot db r = pure (.error (.missingRoot r)) := by
  simp only [decodeRoot, ite_eq_right hne]
  split
  · rfl
  · next raw h => rw [hmissing] at h; contradiction

/-- Exact wrapper bind tree; no LawfulMonad or oracle equation is assumed. -/
theorem decodeWitnessToMpt_eq {m : Type → Type} [Monad m] [KeccakQuery m]
    (emptyRoot : Hash32) (db : NodeDB) (r : Hash32) (secured : Bool) :
    decodeWitnessToMpt (m := m) emptyRoot db r secured = (do
      let result ← decodeRoot emptyRoot db r
      pure (result.bind (fun root =>
        if secured && !securedPathsOk root securedTrieKeyNibbles then
          .error (.malformed .securedPathLength)
        else .ok (IncrementalMPT.mk secured root)))) := rfl

/-- An unsecured decode is the complete decoded root, as before Q90. -/
theorem decodeWitnessToMpt_unsecured {m : Type → Type} [Monad m] [KeccakQuery m]
    (emptyRoot : Hash32) (db : NodeDB) (r : Hash32) :
    decodeWitnessToMpt (m := m) emptyRoot db r false = (do
      let result ← decodeRoot emptyRoot db r
      pure (result.map (fun root => IncrementalMPT.mk false root))) := by
  simp only [decodeWitnessToMpt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  congr

/-- A secured decode keeps every decode error, then rejects exactly the decoded roots
that fail the path-length check, with the one Q90 diagnostic. -/
theorem decodeWitnessToMpt_secured {m : Type → Type} [Monad m] [KeccakQuery m]
    (emptyRoot : Hash32) (db : NodeDB) (r : Hash32) :
    decodeWitnessToMpt (m := m) emptyRoot db r true = (do
      let result ← decodeRoot emptyRoot db r
      pure (match result with
        | .error e => .error e
        | .ok root =>
          if securedPathsOk root securedTrieKeyNibbles then .ok (IncrementalMPT.mk true root)
          else .error (.malformed .securedPathLength))) := by
  simp only [decodeWitnessToMpt, Bool.true_and]
  congr
  funext result
  cases result with
  | error e => rfl
  | ok root =>
    cases h : securedPathsOk root securedTrieKeyNibbles <;>
      simp only [Except.bind, h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte]

/-- The empty trie passes the secured check. -/
theorem securedPathsOk_none (remaining : Nat) : securedPathsOk none remaining = true := by
  simp only [securedPathsOk]

/-- Hashed stubs are skipped. -/
theorem securedPathsOk_hashed (h : Hash32) (remaining : Nat) :
    securedPathsOk (some (.hashed h)) remaining = true := by
  simp only [securedPathsOk]

/-- A leaf must use exactly the remaining nibbles. -/
theorem securedPathsOk_leaf (path : Nibbles) (value : ByteArray) (enc : Enc)
    (remaining : Nat) :
    securedPathsOk (some (.leaf path value enc)) remaining = (path.size == remaining) := by
  simp only [securedPathsOk]

/-- An extension must be strictly shorter than the remaining nibbles, and its child
is checked against what remains after it. -/
theorem securedPathsOk_ext (path : Nibbles) (child : Node) (enc : Enc) (remaining : Nat) :
    securedPathsOk (some (.ext path child enc)) remaining =
      (decide (path.size < remaining) &&
        securedPathsOk (some child) (remaining - path.size)) := by
  simp only [securedPathsOk]

/-- A branch needs a remaining nibble, and every child is checked against one fewer. -/
theorem securedPathsOk_branch (children : Array Ref) (value : ByteArray) (enc : Enc)
    (remaining : Nat) :
    securedPathsOk (some (.branch children value enc)) remaining =
      (decide (0 < remaining) &&
        children.toList.all (fun child => securedPathsOk child (remaining - 1))) := by
  have hall : ∀ l : List Ref,
      (l.attach.all fun child => securedPathsOk child.val (remaining - 1)) =
      l.all (fun child => securedPathsOk child (remaining - 1)) := by
    intro l
    rw [show (fun child : {x // x ∈ l} => securedPathsOk child.val (remaining - 1)) =
        (fun child => securedPathsOk child (remaining - 1)) ∘ Subtype.val from rfl,
      ← List.all_map, List.attach_map_subtype_val]
  rw [securedPathsOk, hall]

/-- A reference to a digest absent from the database returns that digest as a stub without
running either callback. EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:896–907`
at `59c1473d`. -/
private theorem resolveRef_missing_digest {m : Type → Type} [Monad m]
    (db : NodeDB) (digest : Hash32)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (inline : (xs : List RlpItem) → RlpItem.bytes digest.toBytes.toByteArray = .list xs →
      m (Except TrieError Ref))
    (missing : db.map[digest]? = none) :
    resolveRef db (.bytes digest.toBytes.toByteArray) entry inline =
      pure (.ok (some (.hashed digest))) := by
  have nonempty : digest.toBytes.toByteArray.size ≠ 0 := by
    rw [Bytes.size_toByteArray, Hash32.size_toBytes]
    decide
  delta resolveRef
  dsimp only
  simp only [ite_eq_right nonempty, Bytes.ofByteArray_toByteArray, Hash32.ofBytes?_toBytes]
  generalize selected : entry digest = enter
  clear selected
  revert enter
  rw [missing]
  intro _
  rfl

/-- An extension with a nonempty decoded path retains its parent encoding and missing child
digest. EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:937–962` at `59c1473d`. -/
private theorem interpret_extension_missing_digest {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (compact : ByteArray) (path : Nibbles) (digest : Hash32) (enc : Enc)
    (fits : Rlp.Encodable (.list [.bytes compact, .bytes digest.toBytes.toByteArray]))
    (decoded : compactToNibbles compact = .ok (path, false)) (positive : 0 < path.size)
    (missing : db.map[digest]? = none) :
    interpret db entry (.list [.bytes compact, .bytes digest.toBytes.toByteArray]) fits enc =
      pure (.ok (some (.ext path (.hashed digest) enc))) := by
  rw [interpret]
  simp only [decoded, Bool.false_eq_true, ite_false, ite_eq_right (Nat.ne_of_gt positive)]
  rw [resolveRef_missing_digest db digest entry _ missing, pure_bind]

/-- A reference to a digest that the database holds with preimage `raw` enters the entry
callback with that digest, `raw` and the lookup proof. -/
private theorem resolveRef_present_digest {m : Type → Type} [Monad m]
    (db : NodeDB) (digest : Hash32)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (inline : (xs : List RlpItem) → RlpItem.bytes digest.toBytes.toByteArray = .list xs →
      m (Except TrieError Ref))
    (raw : ByteArray) (present : db.map[digest]? = some raw) :
    resolveRef db (.bytes digest.toBytes.toByteArray) entry inline = entry digest raw present := by
  have nonempty : digest.toBytes.toByteArray.size ≠ 0 := by
    rw [Bytes.size_toByteArray, Hash32.size_toBytes]
    decide
  delta resolveRef
  dsimp only
  simp only [ite_eq_right nonempty, Bytes.ofByteArray_toByteArray, Hash32.ofBytes?_toBytes]
  split
  · next missing => rw [missing] at present; contradiction
  · next actual lookup =>
    have same := Option.some.inj (lookup.symm.trans present)
    subst actual
    rfl

/-- An extension with a nonempty decoded path whose child field names a digest present in the
database runs the entry callback on that digest. A branch or stub result becomes the child of an
extension with the parent encoding, an error result passes through, and any other result gives
the `extChild` malformation error. -/
private theorem interpret_extension_present_digest {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (compact : ByteArray) (path : Nibbles) (digest : Hash32) (enc : Enc)
    (fits : Rlp.Encodable (.list [.bytes compact, .bytes digest.toBytes.toByteArray]))
    (decoded : compactToNibbles compact = .ok (path, false)) (positive : 0 < path.size)
    (raw : ByteArray) (present : db.map[digest]? = some raw) :
    interpret db entry (.list [.bytes compact, .bytes digest.toBytes.toByteArray]) fits enc = (do
      match ← entry digest raw present with
      | .error error => pure (.error error)
      | .ok (some child@(.branch ..)) | .ok (some child@(.hashed ..)) =>
        pure (.ok (some (.ext path child enc)))
      | .ok _ => pure (.error (.malformed .extChild))) := by
  rw [interpret]
  simp only [decoded, Bool.false_eq_true, ite_false, ite_eq_right (Nat.ne_of_gt positive)]
  rw [resolveRef_present_digest db digest entry _ raw present]

/-- If the entry callback returns an error for the present child digest of an extension with a
nonempty decoded path, then the interpretation of that extension returns the same error. -/
private theorem interpret_extension_present_error {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (compact : ByteArray) (path : Nibbles) (digest : Hash32) (enc : Enc)
    (fits : Rlp.Encodable (.list [.bytes compact, .bytes digest.toBytes.toByteArray]))
    (decoded : compactToNibbles compact = .ok (path, false)) (positive : 0 < path.size)
    (raw : ByteArray) (present : db.map[digest]? = some raw) (error : TrieError)
    (reached : entry digest raw present = pure (.error error)) :
    interpret db entry (.list [.bytes compact, .bytes digest.toBytes.toByteArray]) fits enc =
      pure (.error error) := by
  rw [interpret_extension_present_digest db entry compact path digest enc fits decoded positive
    raw present, reached, pure_bind]

/-- An embedded list field enters the inline callback with its items. -/
private theorem resolveRef_inline_item {m : Type → Type} [Monad m] (db : NodeDB)
    (items : List RlpItem)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (inline : (xs : List RlpItem) → RlpItem.list items = .list xs → m (Except TrieError Ref)) :
    resolveRef db (.list items) entry inline = inline items rfl := rfl

/-- An extension with a nonempty decoded path and an embedded child list acquires the child wire
and interprets the child list with that wire and the optional digest that `acquire` supplies.
A branch or stub result becomes the child of an extension with the parent encoding, an error
result passes through, and any other result gives the `extChild` malformation error. -/
private theorem interpret_extension_inline_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (compact : ByteArray) (path : Nibbles) (childItems : List RlpItem) (enc : Enc)
    (fits : Rlp.Encodable (.list [.bytes compact, .list childItems]))
    (childFits : Rlp.Encodable (.list childItems))
    (decoded : compactToNibbles compact = .ok (path, false)) (positive : 0 < path.size) :
    interpret db entry (.list [.bytes compact, .list childItems]) fits enc = (do
      let result ← acquire (Rlp.encode (.list childItems)) fun childHash ↦
        interpret db entry (.list childItems) childFits ⟨Rlp.encode (.list childItems), childHash⟩
      match result with
      | .error error => pure (.error error)
      | .ok (some child@(.branch ..)) | .ok (some child@(.hashed ..)) =>
        pure (.ok (some (.ext path child enc)))
      | .ok _ => pure (.error (.malformed .extChild))) := by
  rw [interpret]
  simp only [decoded, Bool.false_eq_true, ite_false, ite_eq_right (Nat.ne_of_gt positive),
    resolveRef_inline_item]
  congr 1
  congr 1
  funext childHash
  have wireParsed := Rlp.decode_encode (.list childItems) childFits
  split
  · next error read => rw [wireParsed] at read; contradiction
  · next child read =>
    have same := Except.ok.inj (read.symm.trans wireParsed)
    subst child
    rfl

/-- If the item and child lists have the same length and each child resolution returns
`pure (.ok c)` for the child `c` at the same position, sequencing the resolutions returns
the whole list of children. -/
private theorem resolveChildren_pure_at_each_slot {m : Type → Type} [Monad m] [LawfulMonad m]
    (items : List RlpItem) (children : List Ref)
    (resolve : (item : RlpItem) → item ∈ items → m (Except TrieError Ref))
    (size : items.length = children.length)
    (exactSlot : ∀ (i : Nat) (bound : i < items.length),
      resolve items[i] (List.mem_of_getElem rfl) = pure (.ok (children[i]'(size ▸ bound)))) :
    resolveChildren items resolve = pure (.ok children) := by
  induction items generalizing children with
  | nil =>
    cases children with
    | nil => rfl
    | cons child tail => cases size
  | cons head tail ih =>
    cases children with
    | nil => cases size
    | cons child children =>
      have first : resolve head List.mem_cons_self = pure (.ok child) :=
        exactSlot 0 (by simp)
      rw [resolveChildren_cons, first, pure_bind]
      have tailSize : tail.length = children.length := Nat.succ.inj size
      let tailResolve := fun item (member : item ∈ tail) ↦
        resolve item (List.mem_cons_of_mem head member)
      have tailExact := ih children tailResolve tailSize (fun i bound ↦ exactSlot (i + 1) (by
        simp only [List.length_cons]
        omega))
      change (do
        let rest ← resolveChildren tail tailResolve
        pure (rest.map (child :: ·))) = _
      rw [tailExact, pure_bind]
      rfl

/-- An empty field resolves to an empty slot, and a digest absent from the database resolves to
its stub, without entering either callback. -/
private theorem resolveRef_absent_or_missing {m : Type → Type} [Monad m] (db : NodeDB)
    (entry : (hash : Hash32) → (raw : ByteArray) → db.map[hash]? = some raw →
      m (Except TrieError Ref))
    (ref : Option Hash32)
    (inline : (xs : List RlpItem) →
      RlpItem.bytes (ref.elim ByteArray.empty (·.toBytes.toByteArray)) = .list xs →
      m (Except TrieError Ref))
    (missing : ∀ hash, ref = some hash → db.map[hash]? = none) :
    resolveRef db (.bytes (ref.elim ByteArray.empty (·.toBytes.toByteArray))) entry inline =
      pure (.ok (ref.map Node.hashed)) := by
  cases ref with
  | none => exact resolve_empty db entry inline
  | some hash => exact resolveRef_missing_digest db hash entry inline (missing hash rfl)

set_option maxHeartbeats 1200000 in
/-- Given a byte-string terminal, sixteen reference fields that are each empty or name a
digest absent from the database, at least two occupied entries counting a nonempty
terminal, and complete RLP encodability, interpreting the list returns a branch that keeps
every empty slot and stub in numeric order, with the original terminal bytes and parent
encoding. EELS `src/ethereum/forks/amsterdam/incremental_mpt.py:964–984`
at `59c1473d`. -/
private theorem interpret_branch_with_unavailable_children {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (db : NodeDB)
    (entry : (hash : Hash32) → (raw : ByteArray) → db.map[hash]? = some raw →
      m (Except TrieError Ref))
    (references : Fin 16 → Option Hash32) (terminal : ByteArray) (enc : Enc)
    (missing : ∀ slot hash, references slot = some hash → db.map[hash]? = none)
    (fits : Rlp.Encodable (.list (List.ofFn
      (fun slot ↦ .bytes ((references slot).elim ByteArray.empty (·.toBytes.toByteArray))) ++
        [.bytes terminal])))
    (occupied : 2 ≤ ((List.ofFn (fun slot ↦ (references slot).map Node.hashed)).filter
      Option.isSome).length + (if terminal.size = 0 then 0 else 1)) :
    interpret db entry (.list (List.ofFn
      (fun slot ↦ .bytes ((references slot).elim ByteArray.empty (·.toBytes.toByteArray))) ++
        [.bytes terminal])) fits enc =
      pure (.ok (some (.branch (Array.ofFn (fun slot ↦ (references slot).map Node.hashed))
        terminal enc))) := by
  let wire := fun slot : Fin 16 ↦ RlpItem.bytes
    ((references slot).elim ByteArray.empty (·.toBytes.toByteArray))
  let items := List.ofFn wire ++ [.bytes terminal]
  let children := fun slot : Fin 16 ↦ (references slot).map Node.hashed
  have size : items.length = 17 := by simp [items]
  have different (first second : RlpItem) (_pair : Rlp.Encodable (.list [first, second])) :
      items = [first, second] → HEq fits _pair → False := by
    intro same _
    have lengths := congrArg List.length same
    rw [size] at lengths
    cases lengths
  change interpret db entry (.list items) fits enc = _
  rw [interpret.eq_4 db entry enc items fits different, dite_eq_left size]
  have taken : items.take 16 = List.ofFn wire := by
    change (List.ofFn wire ++ [RlpItem.bytes terminal]).take 16 = _
    simpa only [List.length_ofFn] using
      (List.take_append_length (l₁ := List.ofFn wire) (l₂ := [.bytes terminal]))
  have last : items[16]'(by rw [size]; decide) = .bytes terminal := by
    simp [items]
  rw [last]
  have childCount : (items.take 16).length = (List.ofFn children).length := by
    rw [taken, List.length_ofFn, List.length_ofFn]
  rw [resolveChildren_pure_at_each_slot (items.take 16) (List.ofFn children) _ childCount]
  · simp only [pure_bind]
    rw [ite_eq_right (Nat.not_lt.mpr occupied), List.toArray_ofFn] <;> rfl
  · intro index bound
    have inRange : index < 16 := by simpa only [taken, List.length_ofFn] using bound
    let slot : Fin 16 := ⟨index, inRange⟩
    have atSlot : (items.take 16)[index]? = some (wire slot) := by
      rw [taken, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using inRange),
        List.getElem_ofFn]
    rw [List.getElem?_eq_getElem bound] at atSlot
    have itemEq := Option.some.inj atSlot
    rw [List.getElem_ofFn]
    have one (item : RlpItem) (same : item = wire slot)
        (inline : (xs : List RlpItem) → item = .list xs → m (Except TrieError Ref)) :
        resolveRef db item entry inline = pure (.ok (children slot)) := by
      subst item
      exact resolveRef_absent_or_missing db entry (references slot) inline (missing slot)
    exact one _ itemEq _

set_option maxHeartbeats 1600000 in
/-- Sixteen separately resolved child fields, a byte terminal and the existing occupancy
check determine the complete branch and preserve its original encoding. -/
private theorem interpret_branch_with_resolved_slots {m : Type → Type}
    [Monad m] [LawfulMonad m] [KeccakQuery m] (db : NodeDB)
    (entry : (hash : Hash32) → (raw : ByteArray) → db.map[hash]? = some raw →
      m (Except TrieError Ref))
    (wire : Fin 16 → RlpItem) (terminal : ByteArray) (enc : Enc)
    (fits : Rlp.Encodable (.list (List.ofFn wire ++ [.bytes terminal])))
    (children : Fin 16 → Ref)
    (exactSlot : ∀ (slot : Fin 16) (slotFits : Rlp.Encodable (wire slot)),
      resolveRef db (wire slot) entry (fun fields same ↦
        acquire (Rlp.encode (.list fields)) fun answer ↦
          interpret db entry (.list fields) (same ▸ slotFits)
            ⟨Rlp.encode (.list fields), answer⟩) =
        pure (.ok (children slot)))
    (occupied : 2 ≤ ((List.ofFn children).filter Option.isSome).length +
      (if terminal.size = 0 then 0 else 1)) :
    interpret db entry (.list (List.ofFn wire ++ [.bytes terminal])) fits enc =
      pure (.ok (some (.branch (Array.ofFn children) terminal enc))) := by
  let items := List.ofFn wire ++ [.bytes terminal]
  have size : items.length = 17 := by simp [items]
  have different (first second : RlpItem) (pair : Rlp.Encodable (.list [first, second])) :
      items = [first, second] → HEq fits pair → False := by
    intro same _
    have lengths := congrArg List.length same
    rw [size] at lengths
    cases lengths
  change interpret db entry (.list items) fits enc = _
  rw [interpret.eq_4 db entry enc items fits different, dite_eq_left size]
  have taken : items.take 16 = List.ofFn wire := by
    change (List.ofFn wire ++ [RlpItem.bytes terminal]).take 16 = _
    simpa only [List.length_ofFn] using
      (List.take_append_length (l₁ := List.ofFn wire) (l₂ := [.bytes terminal]))
  have last : items[16]'(by rw [size]; decide) = .bytes terminal := by
    simp [items]
  rw [last]
  have childCount : (items.take 16).length = (List.ofFn children).length := by
    rw [taken, List.length_ofFn, List.length_ofFn]
  rw [resolveChildren_pure_at_each_slot (items.take 16) (List.ofFn children) _ childCount]
  · simp only [pure_bind]
    rw [ite_eq_right (Nat.not_lt.mpr occupied), List.toArray_ofFn] <;> rfl
  · intro index bound
    have inRange : index < 16 := by simpa only [taken, List.length_ofFn] using bound
    let slot : Fin 16 := ⟨index, inRange⟩
    have atSlot : (items.take 16)[index]? = some (wire slot) := by
      rw [taken, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using inRange),
        List.getElem_ofFn]
    rw [List.getElem?_eq_getElem bound] at atSlot
    have itemEq := Option.some.inj atSlot
    rw [List.getElem_ofFn]
    have resolved (item : RlpItem) (same : item = wire slot) (member : item ∈ items) :
        resolveRef db item entry (fun fields shape ↦
          acquire (Rlp.encode (.list fields)) fun answer ↦
            match parsed : Rlp.decode (Rlp.encode (.list fields)) with
            | .error _ => False.elim (by
                have valid := Rlp.decode_encode item (child_encodable items fits item member)
                rw [shape] at valid
                rw [valid] at parsed
                contradiction)
            | .ok actual => interpret db entry actual
                (Rlp.decode_success_encodable _ _ parsed) ⟨Rlp.encode (.list fields), answer⟩) =
          pure (.ok (children slot)) := by
      subst item
      have slotFits := child_encodable items fits (wire slot) member
      refine Eq.trans ?_ (exactSlot slot slotFits)
      congr 1
      funext fields shape
      congr 1
      funext answer
      have valid := Rlp.decode_encode (.list fields) (shape ▸ slotFits)
      split
      · next error parsed => rw [valid] at parsed; contradiction
      · next actual parsed =>
        have read := Except.ok.inj (parsed.symm.trans valid)
        subst actual
        rfl
    exact resolved _ itemEq
      (List.mem_of_mem_take (List.mem_of_getElem (i := index) (h := bound) rfl))

/-- Every extension that the reference reaches through decoded children has a nonempty path.
Absent references, stubs and leaves satisfy the predicate without a condition. -/
private inductive PositiveExtensions : Ref → Prop where
  | absent : PositiveExtensions none
  | hashed (key : Hash32) : PositiveExtensions (some (.hashed key))
  | leaf (path : Nibbles) (value : ByteArray) (enc : Enc) :
      PositiveExtensions (some (.leaf path value enc))
  | ext (path : Nibbles) (child : Node) (enc : Enc) (positive : 0 < path.size)
      (descendant : PositiveExtensions (some child)) :
      PositiveExtensions (some (.ext path child enc))
  | branch (children : Array Ref) (value : ByteArray) (enc : Enc)
      (descendants : ∀ child ∈ children.toList, PositiveExtensions child) :
      PositiveExtensions (some (.branch children value enc))

/-- On `Id`, binding an action to a continuation applies the continuation to the value of the
action. -/
private theorem id_bind_pure_action {α β : Type} (x : Id α) (next : α → Id β) :
    (x >>= next) = next x := rfl

/-- If every successful result of the continuation satisfies `PositiveExtensions`, then every
successful result of `acquire` on `Id` satisfies it. -/
private theorem acquire_id_positive (raw : ByteArray)
    (next : Option Hash32 → Id (Except TrieError Ref))
    (good : ∀ answer root, next answer = .ok root → PositiveExtensions root)
    (root : Ref) (success : acquire raw next = .ok root) : PositiveExtensions root := by
  unfold acquire at success
  split at success
  · exact good none root success
  · exact good (some (KeccakQuery.keccak (m := Id) raw)) root success

/-- If every successful result of the entry and inline callbacks satisfies `PositiveExtensions`,
then every successful result of `resolveRef` on `Id` satisfies it. -/
private theorem resolveRef_id_positive (db : NodeDB) (item : RlpItem)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      Id (Except TrieError Ref))
    (inline : (xs : List RlpItem) → item = .list xs → Id (Except TrieError Ref))
    (entryGood : ∀ key raw h root, entry key raw h = .ok root → PositiveExtensions root)
    (inlineGood : ∀ xs h root, inline xs h = .ok root → PositiveExtensions root)
    (root : Ref) (success : resolveRef db item entry inline = .ok root) :
    PositiveExtensions root := by
  cases item with
  | bytes bytes =>
    let select (key : Hash32) (candidate : Option ByteArray)
        (receive : (raw : ByteArray) → candidate = some raw → Id (Except TrieError Ref)) :
        Id (Except TrieError Ref) :=
      match (generalizing := false) h : candidate with
      | none => .ok (some (.hashed key))
      | some raw => receive raw h
    have shape : resolveRef db (.bytes bytes) entry inline =
        if bytes.size = 0 then .ok none else
          match Hash32.ofBytes? (Bytes.ofByteArray bytes) with
          | none => .error (.malformed (.refLength bytes.size))
          | some key => select key db.map[key]? (entry key) := rfl
    rw [shape] at success
    by_cases empty : bytes.size = 0
    · rw [ite_eq_left empty] at success
      cases success
      exact .absent
    · rw [ite_eq_right empty] at success
      cases parsed : Hash32.ofBytes? (Bytes.ofByteArray bytes) with
      | none => rw [parsed] at success; contradiction
      | some key =>
        rw [parsed] at success
        have select_eq (value : Option ByteArray) (equal : db.map[key]? = value) :
            select key db.map[key]? (entry key) =
              select key value (fun raw selected ↦ entry key raw (equal.trans selected)) := by
          subst value
          rfl
        cases found : db.map[key]? with
        | none =>
          have outcome := (select_eq none found).symm.trans success
          have exactStub : Except.ok (some (.hashed key) : Ref) = .ok root := outcome
          cases exactStub
          exact .hashed key
        | some raw =>
          exact entryGood key raw found root ((select_eq (some raw) found).symm.trans success)
  | list items => exact inlineGood items rfl root success

/-- If every successful child resolution satisfies `PositiveExtensions`, then every child in a
successful result of `resolveChildren` on `Id` satisfies it. -/
private theorem resolveChildren_id_positive (items : List RlpItem)
    (resolve : (item : RlpItem) → item ∈ items → Id (Except TrieError Ref))
    (good : ∀ item h root, resolve item h = .ok root → PositiveExtensions root)
    (children : List Ref) (success : resolveChildren items resolve = .ok children) :
    ∀ child ∈ children, PositiveExtensions child := by
  induction items generalizing children with
  | nil =>
    change Except.ok ([] : List Ref) = .ok children at success
    cases success
    intro child member
    exact False.elim (List.not_mem_nil member)
  | cons item rest ih =>
    rw [resolveChildren_cons] at success
    cases head : resolve item List.mem_cons_self with
    | error failure =>
      rw [head] at success
      contradiction
    | ok child =>
      rw [head] at success
      let next := fun x hx ↦ resolve x (List.mem_cons_of_mem item hx)
      change (resolveChildren rest next).map (child :: ·) = .ok children at success
      cases tail : resolveChildren rest next with
      | error failure => rw [tail] at success; contradiction
      | ok descendants =>
        rw [tail] at success
        change Except.ok (child :: descendants) = .ok children at success
        cases success
        intro reached member
        rcases List.mem_cons.mp member with same | below
        · subst reached
          exact good item _ child head
        · exact ih next (fun x hx result h ↦ good x _ result h) descendants tail reached below

/-- Let the encodable `item` be the list `items`, and let every successful interpretation of
`item` satisfy `PositiveExtensions`. Then a successful inline step on `Id`, which acquires the
list wire and interprets the decoded list, returns a reference that satisfies the predicate. -/
private theorem inline_resolves_positive (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      Id (Except TrieError Ref))
    (item : RlpItem) (valid : Rlp.Encodable item)
    (good : ∀ itemOk encoding result,
      interpret db entry item itemOk encoding = .ok result → PositiveExtensions result)
    (items : List RlpItem) (same : item = .list items) (root : Ref)
    (success : (acquire (m := Id) (Rlp.encode (.list items)) fun answer ↦
      match hparse : Rlp.decode (Rlp.encode (.list items)) with
      | .error _ => False.elim (by
        have exactRoundtrip := Rlp.decode_encode item valid
        rw [same] at exactRoundtrip
        rw [exactRoundtrip] at hparse
        contradiction)
      | .ok parsed => interpret db entry parsed
        (Rlp.decode_success_encodable (Rlp.encode (.list items)) parsed hparse)
        ⟨Rlp.encode (.list items), answer⟩) = .ok root) : PositiveExtensions root := by
  apply acquire_id_positive _ _ _ _ success
  intro answer decoded entryResult
  have roundtrip := Rlp.decode_encode item valid
  rw [same] at roundtrip
  split at entryResult
  · rename_i err wrong
    rw [roundtrip] at wrong
    cases wrong
  · rename_i parsed parsedOk
    rw [roundtrip] at parsedOk
    cases parsedOk
    subst item
    exact good _ _ decoded entryResult

/-- If every successful result of the entry callback satisfies `PositiveExtensions`, then every
successful result of `interpret` on `Id` satisfies it, because `interpret` rejects an extension
with an empty path. -/
private theorem interpret_id_positive (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      Id (Except TrieError Ref))
    (entryGood : ∀ key raw h root, entry key raw h = .ok root → PositiveExtensions root)
    (item : RlpItem) (valid : Rlp.Encodable item) (enc : Enc) (root : Ref)
    (success : interpret db entry item valid enc = .ok root) : PositiveExtensions root := by
  revert valid enc root
  refine (measure (fun node : RlpItem ↦ sizeOf node)).wf.induction
    (C := fun node ↦ ∀ nodeValid encoding result,
      interpret db entry node nodeValid encoding = .ok result → PositiveExtensions result) item ?_
  intro item ih valid enc root success
  cases item with
  | bytes bytes =>
    rw [interpret.eq_1] at success
    split at success
    · cases success
      exact .absent
    · contradiction
  | list children =>
    have memberGood (child : RlpItem) (member : child ∈ children) :
        ∀ childValid encoding result,
          interpret db entry child childValid encoding = .ok result →
            PositiveExtensions result := by
      refine ih child ?_
      change sizeOf child < sizeOf (RlpItem.list children)
      have smaller := List.sizeOf_lt_of_mem member
      simp only [RlpItem.list.sizeOf_spec]
      omega
    by_cases pair : ∃ first second, children = [first, second]
    · rcases pair with ⟨first, second, rfl⟩
      cases first with
      | list nested => rw [interpret.eq_2] at success; contradiction
      | bytes compact =>
        rw [interpret.eq_3] at success
        cases compactShape : compactToNibbles compact with
        | error error => simp [compactShape] at success
        | ok decoded =>
          rcases decoded with ⟨path, leaf⟩
          by_cases isLeaf : leaf = true
          · cases second with
            | list nested => simp [compactShape, isLeaf] at success
            | bytes value =>
              simp only [compactShape, isLeaf, ite_true] at success
              have same : Except.ok (some (.leaf path value enc) : Ref) = .ok root := success
              cases same
              exact .leaf path value enc
          · by_cases empty : path.size = 0
            · simp [compactShape, isLeaf, empty] at success
            · simp only [compactShape, isLeaf, ite_false, empty, id_bind_pure_action] at success
              have childValid :=
                child_encodable [RlpItem.bytes compact, second] valid second (by simp)
              let inline (items : List RlpItem) (same : second = .list items) :=
                acquire (m := Id) (Rlp.encode (.list items)) fun answer ↦
                  match hparse : Rlp.decode (Rlp.encode (.list items)) with
                  | .error _ => False.elim (by
                    have roundtrip := Rlp.decode_encode second childValid
                    rw [same] at roundtrip
                    rw [roundtrip] at hparse
                    contradiction)
                  | .ok parsed => interpret db entry parsed
                    (Rlp.decode_success_encodable (Rlp.encode (.list items)) parsed hparse)
                    ⟨Rlp.encode (.list items), answer⟩
              generalize childResult : resolveRef db second entry inline = reached at success
              have childGood (child : Ref) (exactChild : reached = .ok child) :
                  PositiveExtensions child := by
                refine resolveRef_id_positive db second entry inline entryGood ?_ child
                  (childResult.trans exactChild)
                intro items same found resolved
                exact inline_resolves_positive db entry second childValid
                  (memberGood second (by simp)) items same found resolved
              cases reached with
              | error failure => contradiction
              | ok child =>
                cases child with
                | none => contradiction
                | some node =>
                  cases node with
                  | leaf => contradiction
                  | ext => contradiction
                  | hashed key =>
                    cases success
                    exact .ext path (.hashed key) enc (Nat.pos_of_ne_zero empty) (childGood _ rfl)
                  | branch descendants value childEnc =>
                    cases success
                    exact .ext path (.branch descendants value childEnc) enc
                      (Nat.pos_of_ne_zero empty) (childGood _ rfl)
    · rw [interpret.eq_4 db entry enc children valid (by
        intro first second _ same _
        exact pair ⟨first, second, same⟩)] at success
      split at success
      · rename_i length
        generalize listResult : resolveChildren (m := Id) (children.take 16) _ = reached at success
        cases reached with
        | error failure => contradiction
        | ok refs =>
          simp only [id_bind_pure_action] at success
          have found : ∀ child ∈ refs, PositiveExtensions child := by
            apply resolveChildren_id_positive _ _ _ refs listResult
            intro child member result success
            apply resolveRef_id_positive db child entry _ entryGood _ result success
            intro items same found resolved
            have member' := List.mem_of_mem_take member
            exact inline_resolves_positive db entry child
              (child_encodable children valid child member') (memberGood child member') items same
              found resolved
          let value := match children[16]'(by omega) with
            | .bytes bytes => bytes
            | .list _ => ByteArray.empty
          let occupied := (refs.filter Option.isSome).length + (if value.size = 0 then 0 else 1)
          change (if occupied < 2 then Except.error (.malformed (.occupancy occupied))
            else Except.ok (some (.branch refs.toArray value enc))) =
            (Except.ok root : Except TrieError Ref) at success
          split at success
          · contradiction
          · cases success
            exact .branch _ _ _ (by simpa using found)
      · contradiction

/-- Every successful result of `decodeEntry` on `Id` satisfies `PositiveExtensions`. -/
private theorem decodeEntry_id_positive (db : NodeDB) (onPath : Std.TreeSet Hash32 compare)
    (key : Hash32) (raw : ByteArray) (present : db.map[key]? = some raw)
    (root : Ref) (success : decodeEntry (m := Id) db onPath key raw present = .ok root) :
    PositiveExtensions root := by
  rw [decodeEntry] at success
  split at success
  · contradiction
  · rename_i fresh
    refine acquire_id_positive raw _ ?_ root success
    intro digest result acquired
    split at acquired
    · contradiction
    · refine interpret_id_positive db _ ?_ _ _ _ result acquired
      intro child bytes stored ref decoded
      exact decodeEntry_id_positive db (onPath.insert key) child bytes stored ref decoded
termination_by (db.map.keys.filter (fun key ↦ !onPath.contains key)).length
decreasing_by
  apply remaining_insert_lt
  · simp [Std.HashMap.contains_eq_isSome_getElem?, present]
  · exact Bool.eq_false_iff.mpr (by assumption)

/-- Every successful result of `decodeRoot` on `Id` satisfies `PositiveExtensions`. -/
private theorem decodeRoot_id_positive (emptyRoot : Hash32) (db : NodeDB) (r : Hash32)
    (root : Ref) (success : decodeRoot (m := Id) emptyRoot db r = .ok root) :
    PositiveExtensions root := by
  unfold decodeRoot at success
  split at success
  · cases success
    exact .absent
  · split at success
    · contradiction
    · exact decodeEntry_id_positive db ∅ r _ _ root success

/-- The root of every trie that `decodeWitnessToMpt` returns on `Id` satisfies
`PositiveExtensions`. -/
private theorem decodeWitness_id_positive (emptyRoot : Hash32) (db : NodeDB) (r : Hash32)
    (secured : Bool) (trie : IncrementalMPT)
    (success : decodeWitnessToMpt (m := Id) emptyRoot db r secured = .ok trie) :
    PositiveExtensions trie.root := by
  unfold decodeWitnessToMpt at success
  simp only [id_bind_pure_action] at success
  cases decoded : decodeRoot (m := Id) emptyRoot db r with
  | error failure => rw [decoded] at success; contradiction
  | ok root =>
    rw [decoded] at success
    by_cases rejected : (secured && !securedPathsOk root securedTrieKeyNibbles) = true
    · simp [Except.bind, rejected] at success
    · simp only [Except.bind, rejected] at success
      cases success
      exact decodeRoot_id_positive emptyRoot db r root decoded

/-- An extension that satisfies `PositiveExtensions` has a nonempty path, and its child satisfies
the predicate. -/
private theorem positiveExtension_descend {path : Nibbles} {child : Node} {encoding : Enc}
    (shape : PositiveExtensions (some (.ext path child encoding))) :
    0 < path.size ∧ PositiveExtensions (some child) := by
  cases shape with
  | ext _ _ _ positive childShape => exact ⟨positive, childShape⟩

/-- Every child of a branch that satisfies `PositiveExtensions` satisfies the predicate. -/
private theorem positiveBranch_descend {children : Array Ref} {value : ByteArray} {encoding : Enc}
    (shape : PositiveExtensions (some (.branch children value encoding)))
    (index : Nat) (child : Ref) (selected : children[index]? = some child) :
    PositiveExtensions child := by
  cases shape with
  | branch _ _ _ childShape =>
    apply childShape
    have present : child ∈ children := Array.mem_of_getElem? selected
    simpa using present

section
variable {m n : Type → Type} [Monad m] [Monad n] [KeccakQuery m] [KeccakQuery n]

/-- A map of decoder actions preserves pure values, sequencing and each complete Keccak query. -/
private class DecoderTransportLaws (transport : (α : Type) → m α → n α) : Prop where
  pure_eq : ∀ {α : Type} (value : α), transport α (pure value) = pure value
  bind_eq : ∀ {α β : Type} (step : m α) (next : α → m β),
    transport β (step >>= next) = transport α step >>= fun value ↦ transport β (next value)
  query_eq : ∀ preimage, transport Hash32 (KeccakQuery.keccak (m := m) preimage) =
    KeccakQuery.keccak (m := n) preimage

/-- Mapping the source action yields the target action. -/
private def DecoderTransport (transport : (α : Type) → m α → n α) {α : Type}
    (source : m α) (target : n α) : Prop :=
  transport α source = target

variable (transport : (α : Type) → m α → n α)
  [laws : DecoderTransportLaws (m := m) (n := n) transport]

/-- A lawful transport maps `pure value` to `pure value`. -/
private theorem decoderTransport_pure {α : Type} (value : α) :
    DecoderTransport transport (pure value) (pure value) :=
  laws.pure_eq value

/-- A lawful transport maps a conditional between two pure values to the same conditional. -/
private theorem decoderTransport_pure_if {α : Type} (condition : Prop) [Decidable condition]
    (yes no : α) :
    DecoderTransport transport (if condition then pure yes else pure no)
      (if condition then pure yes else pure no) := by
  split <;> exact decoderTransport_pure transport _

/-- If a lawful transport maps `source` to `target` and each `more a` to `next a`, then it maps
`source >>= more` to `target >>= next`. -/
private theorem decoderTransport_bind {α β : Type}
    {source : m α} {target : n α} {more : α → m β} {next : α → n β}
    (first : DecoderTransport transport source target)
    (later : ∀ a, DecoderTransport transport (more a) (next a)) :
    DecoderTransport transport (source >>= more) (target >>= next) := by
  unfold DecoderTransport at first later ⊢
  rw [laws.bind_eq, first]
  congr 1
  funext value
  exact later value

/-- A lawful transport maps the Keccak query on `raw` in the source monad to the same query in
the target monad. -/
private theorem decoderTransport_query (raw : ByteArray) :
    DecoderTransport transport (KeccakQuery.keccak (m := m) raw)
      (KeccakQuery.keccak (m := n) raw) :=
  laws.query_eq raw

/-- If a lawful transport maps each source continuation result to the target result, then it maps
`acquire` in the source monad to `acquire` in the target monad. -/
private theorem acquire_query_transport (raw : ByteArray)
    (source : Option Hash32 → m (Except TrieError Ref))
    (target : Option Hash32 → n (Except TrieError Ref))
    (next : ∀ cache, DecoderTransport transport (source cache) (target cache)) :
    DecoderTransport transport (acquire (m := m) raw source)
      (acquire (m := n) raw target) := by
  by_cases short : raw.size < 32
  · simp only [acquire, ite_eq_left short]
    exact next none
  · simp only [acquire, ite_eq_right short]
    exact decoderTransport_bind transport (decoderTransport_query transport raw)
      (fun answer ↦ next (some answer))

/-- If a lawful transport maps the source entry and inline callbacks to the target callbacks, then
it maps `resolveRef` with the source callbacks to `resolveRef` with the target callbacks. -/
private theorem resolveRef_query_transport (db : NodeDB) (item : RlpItem)
    (source : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (target : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      n (Except TrieError Ref))
    (inlineSource : (xs : List RlpItem) → item = .list xs → m (Except TrieError Ref))
    (inlineTarget : (xs : List RlpItem) → item = .list xs → n (Except TrieError Ref))
    (entry : ∀ key raw h, DecoderTransport transport (source key raw h) (target key raw h))
    (embedded :
      ∀ xs same, DecoderTransport transport (inlineSource xs same) (inlineTarget xs same)) :
    DecoderTransport transport (resolveRef db item source inlineSource)
      (resolveRef db item target inlineTarget) := by
  cases item with
  | list items => exact embedded items rfl
  | bytes bytes =>
    delta resolveRef
    dsimp only
    by_cases empty : bytes.size = 0
    · rw [ite_eq_left empty, ite_eq_left empty]
      exact decoderTransport_pure transport _
    · rw [ite_eq_right empty, ite_eq_right empty]
      cases Hash32.ofBytes? (Bytes.ofByteArray bytes) with
      | none => exact decoderTransport_pure transport _
      | some key =>
        dsimp only
        have both := entry key
        generalize sourceEq : source key = sourceEntry at both ⊢
        generalize targetEq : target key = targetEntry at both ⊢
        clear sourceEq targetEq
        revert sourceEntry targetEntry
        cases db.map[key]? with
        | none =>
          intro _ _ _
          exact decoderTransport_pure transport _
        | some raw =>
          intro _ _ selected
          exact selected raw rfl

/-- If a lawful transport maps each source child resolution to the target resolution, then it
maps `resolveChildren` in the source monad to `resolveChildren` in the target monad. -/
private theorem resolveChildren_query_transport (items : List RlpItem)
    (source : (item : RlpItem) → item ∈ items → m (Except TrieError Ref))
    (target : (item : RlpItem) → item ∈ items → n (Except TrieError Ref))
    (slots : ∀ item member, DecoderTransport transport (source item member) (target item member)) :
    DecoderTransport transport (resolveChildren items source) (resolveChildren items target) := by
  induction items with
  | nil => exact decoderTransport_pure transport _
  | cons item rest ih =>
    simp only [resolveChildren_cons]
    apply decoderTransport_bind transport (slots item List.mem_cons_self)
    intro outcome
    cases outcome with
    | error err => exact decoderTransport_pure transport _
    | ok ref =>
      refine decoderTransport_bind transport
        (ih _ _ (fun child member ↦ slots child (List.mem_cons_of_mem item member))) ?_
      intro tail
      exact decoderTransport_pure transport _

/-- If a lawful transport maps the interpretation of the encodable list `items` in the source
monad to the target interpretation for every digest answer, then it maps the inline step that
acquires the list wire and interprets the decoded list. -/
private theorem interpret_inline_query_transport (db : NodeDB)
    (source : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (target : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      n (Except TrieError Ref))
    (items : List RlpItem) (valid : Rlp.Encodable (.list items))
    (child : ∀ (answer : Option Hash32),
      DecoderTransport transport
        (interpret (m := m) db source (.list items) valid
          ⟨Rlp.encode (.list items), answer⟩)
        (interpret (m := n) db target (.list items) valid ⟨Rlp.encode (.list items), answer⟩)) :
    DecoderTransport transport
      (acquire (m := m) (Rlp.encode (.list items)) fun answer ↦
        match hparse : Rlp.decode (Rlp.encode (.list items)) with
        | .error _ => False.elim (by
            have roundtrip := Rlp.decode_encode (.list items) valid
            rw [roundtrip] at hparse
            contradiction)
        | .ok parsed => interpret (m := m) db source parsed
            (Rlp.decode_success_encodable (Rlp.encode (.list items)) parsed hparse)
            ⟨Rlp.encode (.list items), answer⟩)
      (acquire (m := n) (Rlp.encode (.list items)) fun answer ↦
        match hparse : Rlp.decode (Rlp.encode (.list items)) with
        | .error _ => False.elim (by
            have roundtrip := Rlp.decode_encode (.list items) valid
            rw [roundtrip] at hparse
            contradiction)
        | .ok parsed => interpret (m := n) db target parsed
            (Rlp.decode_success_encodable (Rlp.encode (.list items)) parsed hparse)
            ⟨Rlp.encode (.list items), answer⟩) := by
  refine acquire_query_transport transport _ _ _ ?_
  intro answer
  have roundtrip := Rlp.decode_encode (.list items) valid
  split
  · next error failed =>
    rw [roundtrip] at failed
    contradiction
  · next parsed success =>
    rw [roundtrip] at success
    cases success
    exact child answer

/-- If a lawful transport maps each source entry callback to the target entry callback, then it
maps `interpret` in the source monad to `interpret` in the target monad. -/
private theorem interpret_query_transport (db : NodeDB)
    (source : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (target : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      n (Except TrieError Ref))
    (entry : ∀ key raw h, DecoderTransport transport (source key raw h) (target key raw h))
    (item : RlpItem) (valid : Rlp.Encodable item) (enc : Enc) :
    DecoderTransport transport (interpret (m := m) db source item valid enc)
      (interpret (m := n) db target item valid enc) := by
  revert valid enc
  refine (measure (fun node : RlpItem ↦ sizeOf node)).wf.induction
    (C := fun node ↦ ∀ nodeValid encoding,
      DecoderTransport transport
        (interpret (m := m) db source node nodeValid encoding)
        (interpret (m := n) db target node nodeValid encoding)) item ?_
  intro item ih valid enc
  cases item with
  | bytes bytes =>
    simp only [interpret.eq_1]
    split <;> exact decoderTransport_pure transport _
  | list children =>
    have memberProjection (child : RlpItem) (member : child ∈ children) :
        ∀ childValid encoding,
          DecoderTransport transport
            (interpret (m := m) db source child childValid encoding)
            (interpret (m := n) db target child childValid encoding) := by
      refine ih child ?_
      change sizeOf child < sizeOf (RlpItem.list children)
      have smaller := List.sizeOf_lt_of_mem member
      simp only [RlpItem.list.sizeOf_spec]
      omega
    by_cases pair : ∃ first second, children = [first, second]
    · rcases pair with ⟨first, second, rfl⟩
      cases first with
      | list nested =>
        simp only [interpret.eq_2]
        exact decoderTransport_pure transport _
      | bytes compact =>
        simp only [interpret.eq_3]
        cases compactShape : compactToNibbles compact with
        | error error => exact decoderTransport_pure transport _
        | ok decoded =>
          rcases decoded with ⟨path, leaf⟩
          by_cases isLeaf : leaf = true
          · cases second <;> simp only [isLeaf, ite_true] <;>
              exact decoderTransport_pure transport _
          · by_cases empty : path.size = 0
            · simp only [isLeaf, empty, ite_true]
              exact decoderTransport_pure transport _
            · simp only [isLeaf, empty, ite_false]
              refine decoderTransport_bind transport ?_ ?_
              · refine resolveRef_query_transport transport db second source target _ _ entry ?_
                intro items same
                subst second
                have member : RlpItem.list items ∈ [RlpItem.bytes compact, .list items] := by simp
                have itemValid := child_encodable _ valid _ member
                exact interpret_inline_query_transport transport db source target items itemValid
                  (fun _ ↦ memberProjection (.list items) member itemValid _)
              · intro result
                split <;> exact decoderTransport_pure transport _
    · simp only [interpret.eq_4 db _ enc children valid (by
        intro first second _ same _
        exact pair ⟨first, second, same⟩)]
      split
      · refine decoderTransport_bind transport ?_ ?_
        · refine resolveChildren_query_transport transport (children.take 16) _ _ ?_
          intro child member
          refine resolveRef_query_transport transport db child source target _ _ entry ?_
          intro items same
          subst child
          have itemValid := child_encodable _ valid _ (List.mem_of_mem_take member)
          exact interpret_inline_query_transport transport db source target items itemValid
            (fun _ ↦ memberProjection (.list items) (List.mem_of_mem_take member) itemValid _)
        · intro result
          split
          · exact decoderTransport_pure transport _
          · split <;> exact decoderTransport_pure_if transport _ _ _
      · exact decoderTransport_pure transport _

/-- A lawful transport maps `decodeEntry` in the source monad to `decodeEntry` in the target
monad on the same database, path set, key and preimage. -/
private theorem decodeEntry_query_transport (db : NodeDB) (onPath : Std.TreeSet Hash32 compare)
    (key : Hash32) (raw : ByteArray) (present : db.map[key]? = some raw) :
    DecoderTransport transport (decodeEntry (m := m) db onPath key raw present)
      (decodeEntry (m := n) db onPath key raw present) := by
  by_cases cycle : onPath.contains key = true
  · simp only [entry_cycle db onPath key raw present cycle]
    exact decoderTransport_pure transport _
  · have fresh := Bool.eq_false_iff.mpr cycle
    simp only [entry_fresh db onPath key raw present fresh]
    refine acquire_query_transport transport raw _ _ ?_
    intro cache
    split
    · exact decoderTransport_pure transport _
    · refine interpret_query_transport transport db _ _ ?_ _ _ _
      intro child bytes stored
      exact decodeEntry_query_transport db (onPath.insert key) child bytes stored
termination_by (db.map.keys.filter (fun key ↦ !onPath.contains key)).length
decreasing_by
  apply remaining_insert_lt
  · simp [Std.HashMap.contains_eq_isSome_getElem?, present]
  · exact Bool.eq_false_iff.mpr (by assumption)

/-- Transport the complete root decoder on the same database and root key. -/
private theorem decodeRoot_query_transport (emptyRoot : Hash32) (db : NodeDB) (root : Hash32) :
    DecoderTransport transport (decodeRoot (m := m) emptyRoot db root)
      (decodeRoot (m := n) emptyRoot db root) := by
  simp only [decodeRoot]
  split
  · exact decoderTransport_pure transport _
  · split
    · exact decoderTransport_pure transport _
    · exact decodeEntry_query_transport transport db _ root _ _

/-- Transport the complete witness decoder with the same secured flag. -/
private theorem decodeWitness_query_transport (emptyRoot : Hash32) (db : NodeDB)
    (root : Hash32) (secured : Bool) :
    DecoderTransport transport
      (decodeWitnessToMpt (m := m) emptyRoot db root secured)
      (decodeWitnessToMpt (m := n) emptyRoot db root secured) := by
  simp only [decodeWitnessToMpt_eq]
  exact decoderTransport_bind transport (decodeRoot_query_transport transport emptyRoot db root)
    (fun _ ↦ decoderTransport_pure transport _)

end

/-- The node is a leaf, an extension or a branch whose encoding is `expected`. A stub carries no
encoding. -/
private def carriesEncoding (node : Node) (expected : Enc) : Prop :=
  match node with
  | .hashed _ => False
  | .leaf _ _ enc | .ext _ _ enc | .branch _ _ enc => enc = expected

section
variable [query : KeccakQuery Id]

/-- Under any oracle instance on `Id`, every node that `interpret` returns carries the supplied
encoding `enc`. -/
private theorem interpret_id_keeps_encoding (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      Id (Except TrieError Ref))
    (item : RlpItem) (valid : Rlp.Encodable item) (enc : Enc) (node : Node)
    (success : interpret (m := Id) db entry item valid enc = .ok (some node)) :
    carriesEncoding node enc := by
  cases item with
  | bytes bytes =>
    rw [interpret.eq_1] at success
    split at success
    · change (Except.ok none : Except TrieError Ref) = .ok (some node) at success
      cases success
    · contradiction
  | list children =>
    by_cases pair : ∃ first second, children = [first, second]
    · rcases pair with ⟨first, second, rfl⟩
      cases first with
      | list nested => rw [interpret.eq_2] at success; contradiction
      | bytes compact =>
        rw [interpret.eq_3] at success
        cases compactShape : compactToNibbles compact with
        | error error => simp [compactShape] at success
        | ok decoded =>
          rcases decoded with ⟨path, leaf⟩
          by_cases isLeaf : leaf = true
          · cases second with
            | list nested => simp [compactShape, isLeaf] at success
            | bytes value =>
              simp only [compactShape, isLeaf, ite_true] at success
              have same : Except.ok (some (.leaf path value enc) : Ref) = .ok (some node) :=
                success
              cases same
              rfl
          · by_cases empty : path.size = 0
            · simp [compactShape, isLeaf, empty] at success
            · simp only [compactShape, isLeaf, ite_false, empty, id_bind_pure_action] at success
              have childValid :=
                child_encodable [RlpItem.bytes compact, second] valid second (by simp)
              let inline (items : List RlpItem) (same : second = .list items) :=
                acquire (m := Id) (Rlp.encode (.list items)) fun answer ↦
                  match hparse : Rlp.decode (Rlp.encode (.list items)) with
                  | .error _ => False.elim (by
                    have roundtrip := Rlp.decode_encode second childValid
                    rw [same] at roundtrip
                    rw [roundtrip] at hparse
                    contradiction)
                  | .ok parsed => interpret db entry parsed
                    (Rlp.decode_success_encodable (Rlp.encode (.list items)) parsed hparse)
                    ⟨Rlp.encode (.list items), answer⟩
              generalize resolveRef db second entry inline = reached at success
              cases reached with
              | error failure => contradiction
              | ok child =>
                cases child with
                | none => contradiction
                | some found =>
                  cases found with
                  | leaf => contradiction
                  | ext => contradiction
                  | hashed => cases success; rfl
                  | branch => cases success; rfl
    · rw [interpret.eq_4 db entry enc children valid (by
        intro first second _ same _
        exact pair ⟨first, second, same⟩)] at success
      split at success
      · rename_i length
        generalize resolveChildren (m := Id) (children.take 16) _ = reached at success
        cases reached with
        | error failure => contradiction
        | ok refs =>
          simp only [id_bind_pure_action] at success
          let value := match children[16]'(by omega) with
            | .bytes bytes => bytes
            | .list _ => ByteArray.empty
          let occupied := (refs.filter Option.isSome).length + (if value.size = 0 then 0 else 1)
          change (if occupied < 2 then Except.error (.malformed (.occupancy occupied))
            else Except.ok (some (.branch refs.toArray value enc))) =
            (Except.ok (some node) : Except TrieError Ref) at success
          split at success
          · contradiction
          · cases success; rfl
      · contradiction

/-- Under any oracle instance on `Id`, every node that `decodeEntry` returns for the preimage
`raw` carries the wire `raw` and, for a wire of at least 32 bytes, the oracle answer for `raw`. -/
private theorem decodeEntry_id_keeps_encoding (db : NodeDB) (onPath : Std.TreeSet Hash32 compare)
    (key : Hash32) (raw : ByteArray) (present : db.map[key]? = some raw) (node : Node)
    (success : decodeEntry (m := Id) db onPath key raw present = .ok (some node)) :
    carriesEncoding node ⟨raw, if raw.size < 32 then none else
      some (KeccakQuery.keccak (m := Id) raw)⟩ := by
  by_cases cycle : onPath.contains key = true
  · rw [entry_cycle db onPath key raw present cycle] at success
    contradiction
  · rw [entry_fresh db onPath key raw present (Bool.eq_false_iff.mpr cycle)] at success
    by_cases short : raw.size < 32
    · rw [acquire_short _ _ short] at success
      rw [ite_eq_left short]
      split at success
      · contradiction
      · exact interpret_id_keeps_encoding db _ _ _ _ node success
    · rw [acquire_long _ _ (Nat.le_of_not_gt short), id_bind_pure_action] at success
      rw [ite_eq_right short]
      split at success
      · contradiction
      · exact interpret_id_keeps_encoding db _ _ _ _ node success

/-- Under any oracle instance on `Id`, if `decodeRoot` returns a node for `key`, then the
database holds a preimage `raw` at `key`. The node carries the wire `raw` and, for a wire of at
least 32 bytes, the oracle answer for `raw`. -/
private theorem decodeRoot_id_keeps_encoding (emptyRoot : Hash32) (db : NodeDB)
    (key : Hash32) (node : Node)
    (success : decodeRoot (m := Id) emptyRoot db key = .ok (some node)) :
    ∃ raw, db.map[key]? = some raw ∧
      carriesEncoding node ⟨raw, if raw.size < 32 then none else
        some (KeccakQuery.keccak (m := Id) raw)⟩ := by
  unfold decodeRoot at success
  split at success
  · change (Except.ok none : Except TrieError Ref) = .ok (some node) at success
    cases success
  · split at success
    · contradiction
    · next raw present =>
      exact ⟨raw, present, decodeEntry_id_keeps_encoding db ∅ key raw present node success⟩

/-- If the database is authentic under the oracle instance on `Id` and `decodeRoot` returns a
node for `key`, then the database holds a preimage `raw` at `key`. The node carries the wire
`raw` and, for a wire of at least 32 bytes, the digest `key`. -/
private theorem authentic_decoded_root_cache (emptyRoot : Hash32) (db : NodeDB)
    (authentic : NodeDB.Authentic (KeccakQuery.keccak (m := Id)) db)
    (key : Hash32) (node : Node)
    (success : decodeRoot (m := Id) emptyRoot db key = .ok (some node)) :
    ∃ raw, db.map[key]? = some raw ∧
      carriesEncoding node ⟨raw, if raw.size < 32 then none else some key⟩ := by
  obtain ⟨raw, present, encoding⟩ := decodeRoot_id_keeps_encoding emptyRoot db key node success
  rw [authentic key raw present] at encoding
  exact ⟨raw, present, encoding⟩

end

section

variable [query : KeccakQuery Id]

/-- Under any oracle instance on `Id`, a successful witness decode returns the root that
`decodeRoot` returns. In secured mode, that root also passes `securedPathsOk` with
`securedTrieKeyNibbles` remaining nibbles. -/
private theorem decodeWitness_id_root (emptyRoot : Hash32) (db : NodeDB) (r : Hash32)
    (secured : Bool) (trie : IncrementalMPT)
    (success : decodeWitnessToMpt (m := Id) emptyRoot db r secured = .ok trie) :
    decodeRoot (m := Id) emptyRoot db r = .ok trie.root ∧
      (secured = true → securedPathsOk trie.root securedTrieKeyNibbles = true) := by
  rw [decodeWitnessToMpt_eq, id_bind_pure_action] at success
  cases decoded : decodeRoot (m := Id) emptyRoot db r with
  | error failure => rw [decoded] at success; contradiction
  | ok root =>
    rw [decoded] at success
    by_cases rejected : (secured && !securedPathsOk root securedTrieKeyNibbles) = true
    · simp [Except.bind, rejected] at success
    · simp only [Except.bind, rejected] at success
      cases success
      refine ⟨rfl, ?_⟩
      intro isSecured
      cases checked : securedPathsOk root securedTrieKeyNibbles with
      | false => simp [isSecured, checked] at rejected
      | true => rfl

/-- Under any oracle instance on `Id`, if a successful witness decode returns a trie whose root is
a node, then the database holds a preimage `raw` at the root key. The node carries the wire `raw`
and, for a wire of at least 32 bytes, the oracle answer for `raw`. -/
private theorem decodeWitness_id_keeps_encoding (emptyRoot : Hash32) (db : NodeDB)
    (key : Hash32) (secured : Bool) (trie : IncrementalMPT) (node : Node)
    (success : decodeWitnessToMpt (m := Id) emptyRoot db key secured = .ok trie)
    (materialized : trie.root = some node) :
    ∃ raw, db.map[key]? = some raw ∧
      carriesEncoding node ⟨raw, if raw.size < 32 then none else
        some (KeccakQuery.keccak (m := Id) raw)⟩ := by
  have reached := (decodeWitness_id_root emptyRoot db key secured trie success).1
  rw [materialized] at reached
  exact decodeRoot_id_keeps_encoding emptyRoot db key node reached

end

/-- `DepthAtMost root bound` holds when every path of nodes from `root` has at most `bound`
nodes. Each present node needs a positive bound, and its children satisfy a smaller bound. -/
private inductive DepthAtMost : Ref → Nat → Prop where
  | absent (bound : Nat) : DepthAtMost none bound
  | hashed (key : Hash32) {bound : Nat} (positive : 0 < bound) :
      DepthAtMost (some (.hashed key)) bound
  | leaf (path : Nibbles) (value : ByteArray) (enc : Enc)
      {bound : Nat} (positive : 0 < bound) :
      DepthAtMost (some (.leaf path value enc)) bound
  | extension (path : Nibbles) (child : Node) (enc : Enc)
      {childBound bound : Nat} (advance : childBound < bound)
      (fits : DepthAtMost (some child) childBound) :
      DepthAtMost (some (.ext path child enc)) bound
  | branch (children : Array Ref) (value : ByteArray) (enc : Enc)
      {childBound bound : Nat} (advance : childBound < bound)
      (fits : ∀ child ∈ children.toList, DepthAtMost child childBound) :
      DepthAtMost (some (.branch children value enc)) bound

/-- If every extension of `root` has a nonempty path and `root` passes `securedPathsOk` with
`remaining` nibbles, then every path of nodes from `root` has at most `remaining + 1` nodes. -/
private theorem secured_positive_depth (root : Ref) (remaining : Nat)
    (shape : PositiveExtensions root) (checked : securedPathsOk root remaining = true) :
    DepthAtMost root (remaining + 1) := by
  revert remaining shape checked
  refine (measure (fun root : Ref ↦ sizeOf root)).wf.induction (C := fun root ↦
    ∀ remaining, PositiveExtensions root → securedPathsOk root remaining = true →
      DepthAtMost root (remaining + 1)) root ?_
  intro root ih remaining shape checked
  cases root with
  | none => exact .absent _
  | some node =>
    cases node with
    | hashed key => exact .hashed key (by omega)
    | leaf path value enc => exact .leaf path value enc (by omega)
    | ext path child enc =>
      obtain ⟨positive, childShape⟩ := positiveExtension_descend shape
      rw [securedPathsOk_ext, Bool.and_eq_true] at checked
      have shorter : path.size < remaining := of_decide_eq_true checked.1
      have fits := ih (some child) (ext_child_smaller path child enc)
        (remaining - path.size) childShape checked.2
      exact .extension path child enc (by omega) fits
    | branch slots value enc =>
      rw [securedPathsOk_branch, Bool.and_eq_true] at checked
      have positive : 0 < remaining := of_decide_eq_true checked.1
      have every := List.all_eq_true.mp checked.2
      refine .branch slots value enc (childBound := remaining - 1 + 1) (by omega) ?_
      intro child member
      cases shape with
      | branch _ _ _ childShape =>
        exact ih child (branch_child_smaller slots value enc _ member) (remaining - 1)
          (childShape _ member) (every _ member)

/-- Every path of nodes from the root of a successful secured witness decode on `Id` has at most
`securedTrieKeyNibbles + 1` nodes. -/
private theorem secured_decode_depth (emptyRoot root : Hash32)
    (db : NodeDB) (trie : IncrementalMPT)
    (success : decodeWitnessToMpt (m := Id) emptyRoot db root true = .ok trie) :
    DepthAtMost trie.root (securedTrieKeyNibbles + 1) := by
  have shape := decodeWitness_id_positive emptyRoot db root true trie success
  have checked := (decodeWitness_id_root emptyRoot db root true trie success).2 rfl
  exact secured_positive_depth trie.root securedTrieKeyNibbles shape checked

end STFSpec.Commit
