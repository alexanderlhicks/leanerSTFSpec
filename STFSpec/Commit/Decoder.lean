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
  rw [interpret_extension_present_digest db entry compact path digest enc fits decoded positive raw present,
    reached, pure_bind]

private theorem resolveRef_inline_item {m : Type → Type} [Monad m] (db : NodeDB)
    (items : List RlpItem)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (inline : (xs : List RlpItem) → RlpItem.list items = .list xs → m (Except TrieError Ref)) :
    resolveRef db (.list items) entry inline = inline items rfl := rfl

private theorem interpret_extension_inline_action {m : Type → Type} [Monad m] [KeccakQuery m]
    (db : NodeDB)
    (entry : (key : Hash32) → (raw : ByteArray) → db.map[key]? = some raw →
      m (Except TrieError Ref))
    (compact : ByteArray) (path : Nibbles) (childItems : List RlpItem) (enc : Enc)
    (fits : Rlp.Encodable (.list [.bytes compact, .list childItems]))
    (childFits : Rlp.Encodable (.list childItems))
    (decoded : compactToNibbles compact = .ok (path, false)) (positive : 0 < path.size) :
    interpret db entry (.list [.bytes compact, .list childItems]) fits enc = (do
      let result ← acquire (Rlp.encode (.list childItems)) fun childHash =>
        interpret db entry (.list childItems) childFits ⟨Rlp.encode (.list childItems), childHash⟩
      match result with
      | .error error => pure (.error error)
      | .ok (some child@(.branch ..)) | .ok (some child@(.hashed ..)) =>
        pure (.ok (some (.ext path child enc)))
      | .ok _ => pure (.error (.malformed .extChild))) := by
  rw [interpret]
  simp only [decoded, Bool.false_eq_true, ite_false, ite_eq_right (Nat.ne_of_gt positive), resolveRef_inline_item]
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
          interpret db entry (.list fields) (same ▸ slotFits) ⟨Rlp.encode (.list fields), answer⟩) =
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

end STFSpec.Commit
