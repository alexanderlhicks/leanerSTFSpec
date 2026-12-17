/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Codec.SszCountRecoverable
import STFSpec.Base.IntegerBytes
import STFSpec.Codec.SszFixedSize

/-!
# Supported SSZ serialization and decoding

Library `EthCodec`. Actual-value byte support, a two-pass packed serializer and
the packed canonical decoder with its Q87 and Q88 laws.
Source: `src/ethereum/utils/ssz.py:124–126,132–141,174–253,258–291` and locked
eth-remerkleable 0.1.31 `basic.py`, `complex.py`, `byte_arrays.py`, `progressive.py`.
Spec guidance: `STFSpec/informal/modules/EthCodec.md` §§3–7 (Q80, Q87 and Q88).
-/

namespace STFSpec.Codec

private noncomputable def byteLengthModel : SszType → SszValue → Nat := fun t v ↦
    SszValue.rec (motive_1 := fun _ ↦ SszType → Nat)
      (motive_2 := fun _ ↦ List (SszType → Nat))
      (fun _ t ↦ match t with | .uint w => w | _ => 0)
      (fun _ t ↦ match t with | .bool => 1 | _ => 0)
      (fun b t ↦ match t with
        | .byteVector _ | .byteList _ | .progressiveByteList => b.size
        | _ => 0)
      (fun xs lengths t ↦ match t with
        | .list e _ | .progressiveList e =>
          match SszType.fixedSize? e with
          | some w => w * xs.length
          | none => 4 * xs.length + (lengths.map (fun k ↦ k e)).sum
        | _ => 0)
      (fun _ lengths t ↦ match t with
        | .container fs | .progressiveContainer _ fs =>
          ((fs.zip lengths).map (fun (f, k) ↦
            match SszType.fixedSize? f with | some w => w | none => 4 + k f)).sum
        | _ => 0)
      [] (fun _ _ child rest ↦ child :: rest) v t

private noncomputable def childLengths (xs : List SszValue) : List (SszType → Nat) :=
  SszValue.rec_1 (motive_1 := fun _ ↦ SszType → Nat)
      (motive_2 := fun _ ↦ List (SszType → Nat))
      (fun _ t ↦ match t with | .uint w => w | _ => 0)
      (fun _ t ↦ match t with | .bool => 1 | _ => 0)
      (fun b t ↦ match t with
        | .byteVector _ | .byteList _ | .progressiveByteList => b.size
        | _ => 0)
      (fun xs lengths t ↦ match t with
        | .list e _ | .progressiveList e =>
          match SszType.fixedSize? e with
          | some w => w * xs.length
          | none => 4 * xs.length + (lengths.map (fun k ↦ k e)).sum
        | _ => 0)
      (fun _ lengths t ↦ match t with
        | .container fs | .progressiveContainer _ fs =>
          ((fs.zip lengths).map (fun (f, k) ↦
            match SszType.fixedSize? f with | some w => w | none => 4 + k f)).sum
        | _ => 0)
      [] (fun _ _ child rest ↦ child :: rest) xs

private theorem child_byteLengthModels (xs : List SszValue) :
    childLengths xs = xs.map (fun x t ↦ byteLengthModel t x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (fun t ↦ byteLengthModel t x) :: childLengths xs = _
    rw [ih]
    rfl

private theorem byteLengthModel_recurrence (t : SszType) (v : SszValue) :
  byteLengthModel t v = match t, v with
    | .uint w, .uint _ => w
    | .bool, .bool _ => 1
    | .byteVector _, .bytes b => b.size
    | .byteList _, .bytes b => b.size
    | .progressiveByteList, .bytes b => b.size
    | .list e _, .list xs | .progressiveList e, .list xs =>
      match SszType.fixedSize? e with
      | some w => w * xs.length
      | none => 4 * xs.length + (xs.map (fun x ↦ byteLengthModel e x)).sum
    | .container fs, .container xs | .progressiveContainer _ fs, .container xs =>
      ((fs.zip xs).map (fun (f, x) ↦
        match SszType.fixedSize? f with | some w => w | none => 4 + byteLengthModel f x)).sum
    | _, _ => 0 := by
  cases v with
  | uint n => cases t <;> rfl
  | bool b => cases t <;> rfl
  | bytes b => cases t <;> rfl
  | list xs =>
    cases t with
    | list e limit =>
      change (match SszType.fixedSize? e with
        | some w => w * xs.length
        | none => 4 * xs.length + ((childLengths xs).map (fun (k : SszType → Nat) ↦ k e)).sum) = _
      rw [child_byteLengthModels]
      simp only [List.map_map]
      rfl
    | progressiveList e =>
      change (match SszType.fixedSize? e with
        | some w => w * xs.length
        | none => 4 * xs.length + ((childLengths xs).map (fun (k : SszType → Nat) ↦ k e)).sum) = _
      rw [child_byteLengthModels]
      simp only [List.map_map]
      rfl
    | _ => rfl
  | container xs =>
    cases t with
    | container fs =>
      change (((fs.zip (childLengths xs)).map (fun (f, k) ↦
        match SszType.fixedSize? f with | some w => w | none => 4 + k f)).sum) = _
      rw [child_byteLengthModels, List.zip_map_right, List.map_map]
      rfl
    | progressiveContainer mask fs =>
      change (((fs.zip (childLengths xs)).map (fun (f, k) ↦
        match SszType.fixedSize? f with | some w => w | none => 4 + k f)).sum) = _
      rw [child_byteLengthModels, List.zip_map_right, List.map_map]
      rfl
    | _ => rfl

private def headSize (ps : List (SszType × SszValue)) : Nat :=
  (ps.map (fun p ↦ p.1.fixedSize?.getD 4)).sum

private def starts (ps : List (SszType × SszValue)) (ls : List Nat) : List Nat :=
  ((ps.zip ls).foldl (fun (state : Nat × List Nat) p ↦
    match p.1.1.fixedSize? with
    | some _ => state
    | none => (state.1 + p.2, state.2 ++ [state.1])) (headSize ps, [])).2

private def fits (ps : List (SszType × SszValue)) : Prop :=
  ∀ o ∈ starts ps (ps.map (fun p ↦ byteLengthModel p.1 p.2)), o < 2 ^ 32

mutual
  private def serializable : SszType → SszValue → Prop
    | .uint w, .uint n =>
        (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 ∨ w = 16 ∨ w = 32) ∧ n < 2 ^ (8 * w)
    | .bool, .bool _ => True
    | .byteVector n, .bytes b => b.size = n
    | .byteList limit, .bytes b => b.size ≤ limit
    | .progressiveByteList, .bytes _ => True
    | .list e limit, .list xs =>
        xs.length ≤ limit ∧ serializableValues e xs ∧ fits (xs.map (fun x ↦ (e, x)))
    | .progressiveList e, .list xs =>
        serializableValues e xs ∧ fits (xs.map (fun x ↦ (e, x)))
    | .container fs, .container xs | .progressiveContainer _ fs, .container xs =>
        serializableFields fs xs ∧ fits (fs.zip xs)
    | _, _ => False
  private def serializableValues (e : SszType) : List SszValue → Prop
    | [] => True
    | x :: xs => serializable e x ∧ serializableValues e xs
  private def serializableFields : List SszType → List SszValue → Prop
    | [], [] => True
    | f :: fs, x :: xs => serializable f x ∧ serializableFields fs xs
    | _, _ => False
end

/-- Byte-local actual-value support. Only emitted offset starts must fit uint32;
unused schemas, raw progressive masks and backing count widths add no premise. -/
def Ssz.Serializable (t : SszType) (v : SszValue) : Prop := serializable t v

private theorem serializableValues_iff (e : SszType) (xs : List SszValue) :
    serializableValues e xs ↔ ∀ x ∈ xs, Ssz.Serializable e x := by
  induction xs with
  | nil => simp [serializableValues]
  | cons x xs ih => simp [serializableValues, ih, Ssz.Serializable]

private theorem serializableFields_iff (fs : List SszType) (xs : List SszValue) :
    serializableFields fs xs ↔ fs.length = xs.length ∧
      ∀ p ∈ fs.zip xs, Ssz.Serializable p.1 p.2 := by
  induction fs generalizing xs with
  | nil => cases xs <;> simp [serializableFields]
  | cons f fs ih =>
    cases xs with
    | nil => simp [serializableFields]
    | cons x xs =>
      simp only [serializableFields, ih, List.length_cons, Nat.succ.injEq,
        List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, Ssz.Serializable]
      exact and_left_comm

/-- Complete decoupled support equation with a self-contained mathematical byte
length. Every actual child is visited; empty actual composites need no unused WF. -/
theorem Ssz.serializable_iff (t : SszType) (v : SszValue) :
  Ssz.Serializable t v ↔
  let byteLength : SszType → SszValue → Nat := fun t v ↦
    SszValue.rec (motive_1 := fun _ ↦ SszType → Nat)
      (motive_2 := fun _ ↦ List (SszType → Nat))
      (fun _ t ↦ match t with | .uint w => w | _ => 0)
      (fun _ t ↦ match t with | .bool => 1 | _ => 0)
      (fun b t ↦ match t with
        | .byteVector _ | .byteList _ | .progressiveByteList => b.size
        | _ => 0)
      (fun xs lengths t ↦ match t with
        | .list e _ | .progressiveList e =>
          match SszType.fixedSize? e with
          | some w => w * xs.length
          | none => 4 * xs.length + (lengths.map (fun k ↦ k e)).sum
        | _ => 0)
      (fun _ lengths t ↦ match t with
        | .container fs | .progressiveContainer _ fs =>
          ((fs.zip lengths).map (fun (f, k) ↦
            match SszType.fixedSize? f with | some w => w | none => 4 + k f)).sum
        | _ => 0)
      [] (fun _ _ child rest ↦ child :: rest) v t
  let headSize := fun (ps : List (SszType × SszValue)) ↦
    (ps.map (fun q ↦ (SszType.fixedSize? q.1).getD 4)).sum
  let starts := fun (ps : List (SszType × SszValue)) (ls : List Nat) ↦
    ((ps.zip ls).foldl (fun (state : Nat × List Nat) q ↦
      match SszType.fixedSize? q.1.1 with
      | some _ => state
      | none => (state.1 + q.2, state.2 ++ [state.1])) (headSize ps, [])).2
  let fits := fun (ps : List (SszType × SszValue)) (ls : List Nat) ↦
    ∀ o ∈ starts ps ls, o < 2 ^ 32
  match t, v with
  | .uint w, .uint n => (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 ∨ w = 16 ∨ w = 32) ∧
    n < 2 ^ (8 * w)
  | .bool, .bool _ => True
  | .byteVector n, .bytes b => b.size = n
  | .byteList limit, .bytes b => b.size ≤ limit
  | .progressiveByteList, .bytes _ => True
  | .list e limit, .list xs =>
    let ps := xs.map (fun x ↦ (e, x))
    xs.length ≤ limit ∧ (∀ x ∈ xs, Ssz.Serializable e x) ∧
      fits ps (ps.map (fun q ↦ byteLength q.1 q.2))
  | .progressiveList e, .list xs =>
    let ps := xs.map (fun x ↦ (e, x))
    (∀ x ∈ xs, Ssz.Serializable e x) ∧ fits ps (ps.map (fun q ↦ byteLength q.1 q.2))
  | .container fs, .container xs =>
    let ps := fs.zip xs
    fs.length = xs.length ∧ (∀ q ∈ ps, Ssz.Serializable q.1 q.2) ∧
      fits ps (ps.map (fun q ↦ byteLength q.1 q.2))
  | .progressiveContainer _ fs, .container xs =>
    let ps := fs.zip xs
    fs.length = xs.length ∧ (∀ q ∈ ps, Ssz.Serializable q.1 q.2) ∧
      fits ps (ps.map (fun q ↦ byteLength q.1 q.2))
  | _, _ => False
 := by
  change serializable t v ↔ _
  cases t <;> cases v <;>
    simp only [serializable, serializableValues_iff, serializableFields_iff,
      fits, starts, headSize, and_assoc] <;> rfl

private def littleEndian (w n : Nat) : List UInt8 :=
  (List.range w).map (fun i ↦ UInt8.ofNat ((n / 256 ^ i) % 256))

private structure Writer where
  size : Nat
  write : ByteArray → ByteArray

private def emptyWriter : Writer := ⟨0, id⟩

private def bytesWriter (b : ByteArray) : Writer := ⟨b.size, fun acc ↦ acc ++ b⟩

private def appendWriter (a b : Writer) : Writer :=
  ⟨a.size + b.size, fun acc ↦ b.write (a.write acc)⟩

private def digitsWriter (w n : Nat) : Writer := bytesWriter (littleEndian w n).toByteArray

private def writerHeadSize (ps : List (SszType × Writer)) : Nat :=
  (ps.map (fun p ↦ p.1.fixedSize?.getD 4)).sum

private def planFields : List (SszType × Writer) → Nat → Writer × Writer
  | [], _ => (emptyWriter, emptyWriter)
  | (t, child) :: ps, cursor =>
      match t.fixedSize? with
      | some _ =>
          let rest := planFields ps cursor
          (appendWriter child rest.1, rest.2)
      | none =>
          let rest := planFields ps (cursor + child.size)
          (appendWriter (digitsWriter 4 cursor) rest.1, appendWriter child rest.2)

private def layoutWriter (ps : List (SszType × Writer)) : Writer :=
  let parts := planFields ps (writerHeadSize ps)
  appendWriter parts.1 parts.2

private def modelHeadSize (ps : List (SszType × List UInt8)) : Nat :=
  (ps.map (fun p ↦ p.1.fixedSize?.getD 4)).sum

private def modelFields : List (SszType × List UInt8) → Nat → List UInt8 × List UInt8
  | [], _ => ([], [])
  | (t, child) :: ps, cursor =>
      match t.fixedSize? with
      | some _ =>
          let rest := modelFields ps cursor
          (child ++ rest.1, rest.2)
      | none =>
          let rest := modelFields ps (cursor + child.length)
          (littleEndian 4 cursor ++ rest.1, child ++ rest.2)

private def layoutModel (ps : List (SszType × List UInt8)) : List UInt8 :=
  let parts := modelFields ps (modelHeadSize ps)
  parts.1 ++ parts.2

mutual
  private def reference : SszType → SszValue → List UInt8
    | .uint w, .uint n => littleEndian w n
    | .bool, .bool b => [if b then 1 else 0]
    | .byteVector _, .bytes b | .byteList _, .bytes b |
      .progressiveByteList, .bytes b => b.data.toList
    | .list e _, .list xs | .progressiveList e, .list xs =>
        layoutModel (referenceValues e xs)
    | .container fs, .container xs | .progressiveContainer _ fs, .container xs =>
        layoutModel (referenceFields fs xs)
    | _, _ => []
  private def referenceValues (e : SszType) : List SszValue → List (SszType × List UInt8)
    | [] => []
    | x :: xs => (e, reference e x) :: referenceValues e xs
  private def referenceFields : List SszType → List SszValue → List (SszType × List UInt8)
    | f :: fs, x :: xs => (f, reference f x) :: referenceFields fs xs
    | _, _ => []
end

mutual
  private def prepare : SszType → SszValue → Writer
    | .uint w, .uint n => digitsWriter w n
    | .bool, .bool b => bytesWriter ⟨#[if b then 1 else 0]⟩
    | .byteVector _, .bytes b | .byteList _, .bytes b |
      .progressiveByteList, .bytes b => bytesWriter b
    | .list e _, .list xs | .progressiveList e, .list xs => layoutWriter (prepareValues e xs)
    | .container fs, .container xs | .progressiveContainer _ fs, .container xs =>
        layoutWriter (prepareFields fs xs)
    | _, _ => emptyWriter
  private def prepareValues (e : SszType) : List SszValue → List (SszType × Writer)
    | [] => []
    | x :: xs => (e, prepare e x) :: prepareValues e xs
  private def prepareFields : List SszType → List SszValue → List (SszType × Writer)
    | f :: fs, x :: xs => (f, prepare f x) :: prepareFields fs xs
    | _, _ => []
end

private def Models (w : Writer) (bs : List UInt8) : Prop :=
  w.size = bs.length ∧ ∀ acc, (w.write acc).data.toList = acc.data.toList ++ bs

private theorem empty_models : Models emptyWriter [] := by
  exact ⟨rfl, fun acc ↦ by simp [emptyWriter]⟩

private theorem bytes_models (b : ByteArray) : Models (bytesWriter b) b.data.toList := by
  exact ⟨Array.length_toList.symm, fun acc ↦ ByteArray.toList_data_append⟩

private theorem append_models {a b : Writer} {as bs : List UInt8}
    (ha : Models a as) (hb : Models b bs) : Models (appendWriter a b) (as ++ bs) := by
  constructor
  · simp only [appendWriter, List.length_append, ha.1, hb.1]
  · intro acc
    simp only [appendWriter, hb.2, ha.2, List.append_assoc]

private theorem digits_models (w n : Nat) : Models (digitsWriter w n) (littleEndian w n) := by
  simpa only [digitsWriter, List.toList_data_toByteArray] using
    bytes_models (littleEndian w n).toByteArray

private inductive Aligned : List (SszType × Writer) → List (SszType × List UInt8) → Prop
  | nil : Aligned [] []
  | cons {p : SszType × Writer} {q : SszType × List UInt8}
      {ps : List (SszType × Writer)} {qs : List (SszType × List UInt8)} :
      p.1 = q.1 ∧ Models p.2 q.2 → Aligned ps qs →
      Aligned (p :: ps) (q :: qs)

private theorem planFields_models (ps : List (SszType × Writer))
    (qs : List (SszType × List UInt8))
    (h : Aligned ps qs) (cursor : Nat) :
    Models (planFields ps cursor).1 (modelFields qs cursor).1 ∧
      Models (planFields ps cursor).2 (modelFields qs cursor).2 := by
  induction h generalizing cursor with
  | nil => exact ⟨empty_models, empty_models⟩
  | cons h hs ih =>
    rcases h with ⟨ht, hc⟩
    rename_i p q ps qs
    rcases p with ⟨t, child⟩
    rcases q with ⟨u, bytes⟩
    dsimp only at ht hc
    subst u
    simp only [planFields, modelFields]
    split
    · exact ⟨append_models hc (ih cursor).1, (ih cursor).2⟩
    · rw [hc.1]
      exact ⟨append_models (digits_models 4 cursor) (ih _).1,
        append_models hc (ih _).2⟩

private theorem layout_models (ps : List (SszType × Writer))
    (qs : List (SszType × List UInt8))
    (h : Aligned ps qs) :
    Models (layoutWriter ps) (layoutModel qs) := by
  have hh : writerHeadSize ps = modelHeadSize qs := by
    induction h with
    | nil => rfl
    | cons h hs ih =>
      simp only [writerHeadSize, modelHeadSize, List.map_cons, List.sum_cons] at *
      rw [h.1, ih]
  simp only [layoutWriter, layoutModel, hh]
  have hm := planFields_models ps qs h (modelHeadSize qs)
  exact append_models hm.1 hm.2

mutual
  private theorem prepare_models (t : SszType) (v : SszValue) :
      Models (prepare t v) (reference t v) := by
    cases t <;> cases v <;>
      first
      | exact digits_models _ _
      | exact bytes_models _
      | exact layout_models _ _ (prepareValues_models _ _)
      | exact layout_models _ _ (prepareFields_models _ _)
      | exact empty_models
  private theorem prepareValues_models (e : SszType) (xs : List SszValue) :
      Aligned
        (prepareValues e xs) (referenceValues e xs) := by
    cases xs with
    | nil => exact .nil
    | cons x xs => exact .cons ⟨rfl, prepare_models e x⟩ (prepareValues_models e xs)
  private theorem prepareFields_models (fs : List SszType) (xs : List SszValue) :
      Aligned
        (prepareFields fs xs) (referenceFields fs xs) := by
    cases fs <;> cases xs <;> first
      | exact .nil
      | exact .cons ⟨rfl, prepare_models _ _⟩ (prepareFields_models _ _)
end

-- Cache structural classification once, including descriptors of unused schemas.
-- This computes metadata only; it neither checks nor assumes schema admission.
private inductive SchemaCache where
  | node (type : SszType) (width : Option Nat) (children : List SchemaCache)

private def SchemaCache.type : SchemaCache → SszType
  | .node t _ _ => t

private def SchemaCache.width : SchemaCache → Option Nat
  | .node _ w _ => w

private def cacheWidths (cs : List SchemaCache) : Option Nat :=
  cs.foldr (fun c acc ↦ match c.width, acc with
    | some n, some m => some (n + m)
    | _, _ => none) (some 0)

mutual
  private def cacheSchema : SszType → SchemaCache
    | .uint w => .node (.uint w) (some w) []
    | .bool => .node .bool (some 1) []
    | .byteVector n => .node (.byteVector n) (some n) []
    | .byteList n => .node (.byteList n) none []
    | .progressiveByteList => .node .progressiveByteList none []
    | .list e limit => .node (.list e limit) none [cacheSchema e]
    | .progressiveList e => .node (.progressiveList e) none [cacheSchema e]
    | .container fs =>
        let cs := cacheSchemas fs
        .node (.container fs) (cacheWidths cs) cs
    | .progressiveContainer mask fs =>
        let cs := cacheSchemas fs
        .node (.progressiveContainer mask fs) (cacheWidths cs) cs
  private def cacheSchemas : List SszType → List SchemaCache
    | [] => []
    | f :: fs => cacheSchema f :: cacheSchemas fs
end

private theorem cacheSchema_type (t : SszType) : (cacheSchema t).type = t := by
  cases t <;> rfl

mutual
  private theorem cacheSchema_width (t : SszType) :
      (cacheSchema t).width = t.fixedSize? := by
    rw [SszType.fixedSize?_eq]
    cases t <;> first | exact cacheSchemas_width _ | rfl
  private theorem cacheSchemas_width (fs : List SszType) :
      cacheWidths (cacheSchemas fs) = fs.foldr
        (fun f acc ↦ match f.fixedSize?, acc with
          | some n, some m => some (n + m)
          | _, _ => none) (some 0) := by
    cases fs with
    | nil => rfl
    | cons f fs =>
      change (match (cacheSchema f).width, cacheWidths (cacheSchemas fs) with
        | some n, some m => some (n + m)
        | _, _ => none) = _
      rw [cacheSchema_width, cacheSchemas_width]
      rfl
end

private def cachedHeadSize (ps : List (Option Nat × Writer)) : Nat :=
  (ps.map (fun p ↦ p.1.getD 4)).sum

private def cachedPlanFields : List (Option Nat × Writer) → Nat → Writer × Writer
  | [], _ => (emptyWriter, emptyWriter)
  | (width, child) :: ps, cursor =>
      match width with
      | some _ =>
          let rest := cachedPlanFields ps cursor
          (appendWriter child rest.1, rest.2)
      | none =>
          let rest := cachedPlanFields ps (cursor + child.size)
          (appendWriter (digitsWriter 4 cursor) rest.1, appendWriter child rest.2)

private def cachedLayout (ps : List (Option Nat × Writer)) : Writer :=
  let parts := cachedPlanFields ps (cachedHeadSize ps)
  appendWriter parts.1 parts.2

private theorem cachedPlanFields_eq (ps : List (SszType × Writer)) (cursor : Nat) :
    cachedPlanFields (ps.map (fun p ↦ (p.1.fixedSize?, p.2))) cursor =
      planFields ps cursor := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, cachedPlanFields, planFields]
    split <;> rw [ih]

private theorem cachedLayout_eq (ps : List (SszType × Writer)) :
    cachedLayout (ps.map (fun p ↦ (p.1.fixedSize?, p.2))) = layoutWriter ps := by
  simp only [cachedLayout, cachedHeadSize, List.map_map, layoutWriter,
    writerHeadSize, Function.comp_def, cachedPlanFields_eq]

mutual
  private def prepareCached : SchemaCache → SszValue → Writer
    | .node t _ children, v =>
        match t, v with
        | .uint w, .uint n => digitsWriter w n
        | .bool, .bool b => bytesWriter ⟨#[if b then 1 else 0]⟩
        | .byteVector _, .bytes b | .byteList _, .bytes b |
          .progressiveByteList, .bytes b => bytesWriter b
        | .list _ _, .list xs | .progressiveList _, .list xs =>
            match children with
            | [] => emptyWriter
            | c :: _ => cachedLayout (prepareCachedValues c xs)
        | .container _, .container xs | .progressiveContainer _ _, .container xs =>
            cachedLayout (prepareCachedFields children xs)
        | _, _ => emptyWriter
  private def prepareCachedValues (c : SchemaCache) :
      List SszValue → List (Option Nat × Writer)
    | [] => []
    | x :: xs => (c.width, prepareCached c x) :: prepareCachedValues c xs
  private def prepareCachedFields : List SchemaCache → List SszValue →
      List (Option Nat × Writer)
    | c :: cs, x :: xs => (c.width, prepareCached c x) :: prepareCachedFields cs xs
    | _, _ => []
end

mutual
  private theorem prepareCached_eq (t : SszType) (v : SszValue) :
      prepareCached (cacheSchema t) v = prepare t v := by
    cases t <;> cases v <;>
      simp only [cacheSchema, prepareCached, prepare]
    all_goals first
      | rfl
      | (rw [prepareCachedValues_eq, cachedLayout_eq])
      | (rw [prepareCachedFields_eq, cachedLayout_eq])
  private theorem prepareCachedValues_eq (e : SszType) (xs : List SszValue) :
      prepareCachedValues (cacheSchema e) xs =
        (prepareValues e xs).map (fun p ↦ (p.1.fixedSize?, p.2)) := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [prepareCachedValues, prepareValues, List.map_cons]
      rw [cacheSchema_width, prepareCached_eq, prepareCachedValues_eq]
  private theorem prepareCachedFields_eq (fs : List SszType) (xs : List SszValue) :
      prepareCachedFields (cacheSchemas fs) xs =
        (prepareFields fs xs).map (fun p ↦ (p.1.fixedSize?, p.2)) := by
    cases fs <;> cases xs <;> first
      | rfl
      | (simp only [cacheSchemas, prepareCachedFields, prepareFields, List.map_cons]
         rw [cacheSchema_width, prepareCached_eq, prepareCachedFields_eq])
end

/-- Serialize a byte-supported actual SSZ value using cached sizes and packed
writers. Source: EELS `src/ethereum/utils/ssz.py:124–126,258–291` and locked
eth-remerkleable 0.1.31 serialization. Raw masks do not affect emitted bytes. -/
def Ssz.encode (t : SszType) (v : SszValue) (h : Ssz.Serializable t v) : ByteArray :=
  let _ := h
  let plan := prepareCached (cacheSchema t) v
  plan.write (ByteArray.emptyWithCapacity plan.size)

private theorem encode_reference (t : SszType) (v : SszValue)
    (h : Ssz.Serializable t v) : (Ssz.encode t v h).data.toList = reference t v := by
  simp only [Ssz.encode, prepareCached_eq]
  exact (prepare_models t v).2 (ByteArray.emptyWithCapacity (prepare t v).size)

private theorem referenceValues_map (e : SszType) (xs : List SszValue) :
    referenceValues e xs = xs.map (fun x ↦ (e, reference e x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [referenceValues, List.map_cons, ih]

private theorem referenceFields_map (fs : List SszType) (xs : List SszValue) :
    referenceFields fs xs = (fs.zip xs).map (fun p ↦ (p.1, reference p.1 p.2)) := by
  induction fs generalizing xs with
  | nil => cases xs <;> rfl
  | cons f fs ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [referenceFields, List.zip_cons_cons, List.map_cons, ih]

private def layoutStep (s : Nat × List UInt8 × List UInt8)
    (p : SszType × List UInt8) : Nat × List UInt8 × List UInt8 :=
  match p.1.fixedSize? with
  | some _ => (s.1, s.2.1 ++ p.2, s.2.2)
  | none => (s.1 + p.2.length, s.2.1 ++ littleEndian 4 s.1, s.2.2 ++ p.2)

private theorem modelFields_fold (ps : List (SszType × List UInt8))
    (cursor : Nat) (head tail : List UInt8) :
    let s := ps.foldl layoutStep (cursor, head, tail)
    s.2.1 ++ s.2.2 =
      (head ++ (modelFields ps cursor).1) ++ (tail ++ (modelFields ps cursor).2) := by
  induction ps generalizing cursor head tail with
  | nil => simp [modelFields]
  | cons p ps ih =>
    rcases p with ⟨t, bytes⟩
    simp only [List.foldl_cons, layoutStep, modelFields]
    split <;> simp only [ih, List.append_assoc]

private def layoutBytes (ps : List (SszType × SszValue))
    (bs : List ByteArray) : List UInt8 :=
  let s := (ps.zip bs).foldl (fun (s : Nat × List UInt8 × List UInt8) p ↦
    match p.1.1.fixedSize? with
    | some _ => (s.1, s.2.1 ++ p.2.data.toList, s.2.2)
    | none => (s.1 + p.2.size, s.2.1 ++ littleEndian 4 s.1,
        s.2.2 ++ p.2.data.toList)) (headSize ps, [], [])
  s.2.1 ++ s.2.2

private theorem zip_headSize (ps : List (SszType × SszValue)) (bs : List ByteArray)
    (h : ps.length = bs.length) :
    modelHeadSize ((ps.zip bs).map (fun p ↦ (p.1.1, p.2.data.toList))) = headSize ps := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp_all [headSize, modelHeadSize]
  | cons p ps ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [modelHeadSize, headSize, List.zip_cons_cons, List.map_cons,
        List.sum_cons]
      congr 1
      exact ih bs (by simpa using h)

private theorem layoutModel_bytes (ps : List (SszType × SszValue)) (bs : List ByteArray)
    (h : ps.length = bs.length) :
    layoutModel ((ps.zip bs).map (fun p ↦ (p.1.1, p.2.data.toList))) =
      layoutBytes ps bs := by
  unfold layoutModel
  rw [zip_headSize ps bs h]
  have hm := modelFields_fold ((ps.zip bs).map (fun p ↦ (p.1.1, p.2.data.toList)))
    (headSize ps) [] []
  simp only [List.nil_append, List.foldl_map, layoutStep, Array.length_toList] at hm
  exact hm.symm

private theorem cert_reference (ps : List (SszType × SszValue))
    (hs : ∀ p ∈ ps, Ssz.Serializable p.1 p.2) (bs : List ByteArray)
    (hl : ps.length = bs.length)
    (hc : ∀ p ∈ ps.zip bs, ∀ hp : Ssz.Serializable p.1.1 p.1.2,
      Ssz.encode p.1.1 p.1.2 hp = p.2) :
    ps.map (fun p ↦ (p.1, reference p.1 p.2)) =
      (ps.zip bs).map (fun p ↦ (p.1.1, p.2.data.toList)) := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp_all
  | cons p ps ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.map_cons, List.zip_cons_cons]
      congr 1
      · have he := hc (p, b) (by simp) (hs p (by simp))
        have hr := encode_reference p.1 p.2 (hs p (by simp))
        rw [he] at hr
        exact congrArg (fun bytes ↦ (p.1, bytes)) hr.symm
      · apply ih (fun p hp ↦ hs p (by simp [hp])) bs (by simpa using hl)
        intro q hq hp
        exact hc q (by simp [hq]) hp

private theorem values_support (e : SszType) (xs : List SszValue)
    (hs : ∀ x ∈ xs, Ssz.Serializable e x) :
    ∀ p ∈ xs.map (fun x ↦ (e, x)), Ssz.Serializable p.1 p.2 := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
  exact hs x hx

private theorem encode_values (e : SszType) (xs : List SszValue)
    (hs : ∀ x ∈ xs, Ssz.Serializable e x) (bs : List ByteArray)
    (hc : (xs.map (fun x ↦ (e, x))).length = bs.length ∧
      ∀ p ∈ (xs.map (fun x ↦ (e, x))).zip bs,
        ∀ hp : Ssz.Serializable p.1.1 p.1.2, Ssz.encode p.1.1 p.1.2 hp = p.2) :
    layoutModel (referenceValues e xs) = layoutBytes (xs.map (fun x ↦ (e, x))) bs := by
  rw [referenceValues_map]
  have hm := cert_reference (xs.map (fun x ↦ (e, x)))
    (values_support e xs hs) bs hc.1 hc.2
  simp only [List.map_map, Function.comp_def] at hm
  rw [hm]
  exact layoutModel_bytes _ _ hc.1

private theorem encode_fields (fs : List SszType) (xs : List SszValue)
    (hs : ∀ p ∈ fs.zip xs, Ssz.Serializable p.1 p.2) (bs : List ByteArray)
    (hc : (fs.zip xs).length = bs.length ∧
      ∀ p ∈ (fs.zip xs).zip bs,
        ∀ hp : Ssz.Serializable p.1.1 p.1.2, Ssz.encode p.1.1 p.1.2 hp = p.2) :
    layoutModel (referenceFields fs xs) = layoutBytes (fs.zip xs) bs := by
  rw [referenceFields_map, cert_reference (fs.zip xs) hs bs hc.1 hc.2]
  exact layoutModel_bytes _ _ hc.1

private def fieldWidth (p : SszType × List UInt8) : Nat :=
  match p.1.fixedSize? with
  | some _ => p.2.length
  | none => 4 + p.2.length

private theorem modelFields_width (ps : List (SszType × List UInt8)) (cursor : Nat) :
    (modelFields ps cursor).1.length + (modelFields ps cursor).2.length =
      (ps.map fieldWidth).sum := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨t, bytes⟩
    simp only [modelFields, List.map_cons, List.sum_cons, fieldWidth]
    split <;> simp only [List.length_append, littleEndian, List.length_map,
      List.length_range] <;> have hr := ih (cursor + bytes.length) <;>
      have hs := ih cursor <;> omega

private theorem layoutModel_width (ps : List (SszType × List UInt8)) :
    (layoutModel ps).length = (ps.map fieldWidth).sum := by
  simp only [layoutModel, List.length_append, modelFields_width]

private def fixedWidths (fs : List SszType) : Option Nat :=
  fs.foldr (fun f acc ↦ match f.fixedSize?, acc with
    | some n, some m => some (n + m)
    | _, _ => none) (some 0)

mutual
  private theorem reference_fixed_width (t : SszType) (v : SszValue)
      (h : Ssz.Serializable t v) (w : Nat) (hf : t.fixedSize? = some w) :
      (reference t v).length = w := by
    rw [SszType.fixedSize?_eq] at hf
    cases t <;> cases v <;> dsimp only at hf
    all_goals first
      | exact False.elim (show False from h)
      | contradiction
      | skip
    case uint.uint n value =>
      cases hf
      simp [reference, littleEndian]
    case bool.bool b => cases hf; rfl
    case byteVector.bytes n b =>
      cases hf
      exact h
    case container.container fs xs =>
      rw [reference, layoutModel_width]
      exact referenceFields_fixed fs xs h.1 w hf
    case progressiveContainer.container mask fs xs =>
      rw [reference, layoutModel_width]
      exact referenceFields_fixed fs xs h.1 w hf
  private theorem referenceFields_fixed (fs : List SszType) (xs : List SszValue)
      (h : serializableFields fs xs) (w : Nat) (hf : fixedWidths fs = some w) :
      ((referenceFields fs xs).map fieldWidth).sum = w := by
    cases fs with
    | nil =>
      cases xs with
      | nil => cases hf; rfl
      | cons x xs => exact h.elim
    | cons f fs =>
      cases xs with
      | nil => exact h.elim
      | cons x xs =>
        change (match f.fixedSize?, fixedWidths fs with
          | some n, some m => some (n + m)
          | _, _ => none) = some w at hf
        cases he : f.fixedSize? with
        | none => simp [he] at hf
        | some n =>
          cases ht : fixedWidths fs with
          | none => simp [he, ht] at hf
          | some m =>
            have hw : n + m = w := by simpa [he, ht] using hf
            simp only [referenceFields, List.map_cons, List.sum_cons, fieldWidth, he]
            rw [reference_fixed_width f x h.1 n he,
              referenceFields_fixed fs xs h.2 m ht, hw]
end

mutual
  private theorem reference_size (t : SszType) (v : SszValue)
      (h : Ssz.Serializable t v) : (reference t v).length = byteLengthModel t v := by
    rw [byteLengthModel_recurrence]
    cases t <;> cases v <;> first
      | exact False.elim (show False from h)
      | rfl
      | exact Array.length_toList
      | (solve | simp only [reference, littleEndian, List.length_map, List.length_range])
      | (rw [reference, layoutModel_width]; exact referenceValues_size _ _ h.2.1)
      | (rw [reference, layoutModel_width]; exact referenceValues_size _ _ h.1)
      | (rw [reference, layoutModel_width]; exact referenceFields_size _ _ h.1)
  private theorem referenceValues_size (e : SszType) (xs : List SszValue)
      (h : serializableValues e xs) :
      ((referenceValues e xs).map fieldWidth).sum =
        match e.fixedSize? with
        | some w => w * xs.length
        | none => 4 * xs.length + (xs.map (fun x ↦ byteLengthModel e x)).sum := by
    cases xs with
    | nil => cases e.fixedSize? <;> simp [referenceValues]
    | cons x xs =>
      have hr := referenceValues_size e xs h.2
      simp only [referenceValues, List.map_cons, List.sum_cons, fieldWidth,
        List.length_cons]
      cases he : e.fixedSize? with
      | none =>
        simp only [he] at hr ⊢
        rw [reference_size e x h.1, hr]
        omega
      | some w =>
        simp only [he] at hr ⊢
        rw [reference_fixed_width e x h.1 w he, hr]
        simp only [Nat.mul_add, Nat.mul_one]
        omega
  private theorem referenceFields_size (fs : List SszType) (xs : List SszValue)
      (h : serializableFields fs xs) :
      ((referenceFields fs xs).map fieldWidth).sum =
        ((fs.zip xs).map (fun p ↦
          match p.1.fixedSize? with
          | some w => w
          | none => 4 + byteLengthModel p.1 p.2)).sum := by
    cases fs with
    | nil => cases xs <;> rfl
    | cons f fs =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [referenceFields, List.map_cons, List.sum_cons, fieldWidth,
          List.zip_cons_cons]
        rw [referenceFields_size fs xs h.2]
        cases he : f.fixedSize? with
        | none => rw [reference_size f x h.1]
        | some w => rw [reference_fixed_width f x h.1 w he]
end

private theorem encode_size (t : SszType) (v : SszValue)
    (h : Ssz.Serializable t v) : (Ssz.encode t v h).size = byteLengthModel t v := by
  change (Ssz.encode t v h).data.size = _
  rw [← Array.length_toList, encode_reference, reference_size t v h]

private theorem encode_proof_independent (t : SszType) (v : SszValue)
    (h h' : Ssz.Serializable t v) : Ssz.encode t v h = Ssz.encode t v h' := rfl

/-- Complete whole-byte constructor equation. Ordered child certificates exist
under support; the final cursor is never encoded merely because it is final. -/
theorem Ssz.encode_eq (t : SszType) (v : SszValue) (h : Ssz.Serializable t v) :
  let r := (Ssz.encode t v h).data.toList
  let littleEndian := fun (w n : Nat) ↦
    (List.range w).map (fun i ↦ UInt8.ofNat ((n / 256 ^ i) % 256))
  let headSize := fun (ps : List (SszType × SszValue)) ↦
    (ps.map (fun q ↦ (SszType.fixedSize? q.1).getD 4)).sum
  let layout := fun (ps : List (SszType × SszValue)) (bs : List ByteArray) ↦
    let state := (ps.zip bs).foldl
      (fun (state : Nat × List UInt8 × List UInt8) q ↦
        match SszType.fixedSize? q.1.1 with
        | some _ => (state.1, state.2.1 ++ q.2.data.toList, state.2.2)
        | none => (state.1 + q.2.size, state.2.1 ++ littleEndian 4 state.1,
          state.2.2 ++ q.2.data.toList)) (headSize ps, [], [])
    state.2.1 ++ state.2.2
  let cert := fun (ps : List (SszType × SszValue)) (bs : List ByteArray) ↦
    ps.length = bs.length ∧
      ∀ q ∈ ps.zip bs, ∀ hc : Ssz.Serializable q.1.1 q.1.2, Ssz.encode q.1.1 q.1.2 hc = q.2
  match t, v with
  | .uint w, .uint n => r = littleEndian w n
  | .bool, .bool b => r = [if b then 1 else 0]
  | .byteVector _, .bytes b => r = b.data.toList
  | .byteList _, .bytes b => r = b.data.toList
  | .progressiveByteList, .bytes b => r = b.data.toList
  | .list e _, .list xs =>
    let ps := xs.map (fun x ↦ (e, x))
    ∀ bs : List ByteArray, cert ps bs → r = layout ps bs
  | .progressiveList e, .list xs =>
    let ps := xs.map (fun x ↦ (e, x))
    ∀ bs : List ByteArray, cert ps bs → r = layout ps bs
  | .container fs, .container xs =>
    let ps := fs.zip xs
    ∀ bs : List ByteArray, cert ps bs → r = layout ps bs
  | .progressiveContainer _ fs, .container xs =>
    let ps := fs.zip xs
    ∀ bs : List ByteArray, cert ps bs → r = layout ps bs
  | _, _ => False
 := by
  change (let r := (Ssz.encode t v h).data.toList; _)
  rw [encode_reference]
  cases t <;> cases v <;> dsimp only [reference]
  all_goals first
    | rfl
    | exact False.elim (show False from h)
    | skip
  case list.list e limit xs =>
    intro bs hc
    exact encode_values e xs ((serializableValues_iff e xs).mp h.2.1) bs hc
  case progressiveList.list e xs =>
    intro bs hc
    exact encode_values e xs ((serializableValues_iff e xs).mp h.1) bs hc
  case container.container fs xs =>
    intro bs hc
    exact encode_fields fs xs ((serializableFields_iff fs xs).mp h.1).2 bs hc
  case progressiveContainer.container mask fs xs =>
    intro bs hc
    exact encode_fields fs xs ((serializableFields_iff fs xs).mp h.1).2 bs hc

private def Certificate
    (E : (t : SszType) → (v : SszValue) → Ssz.Serializable t v → ByteArray)
    (ps : List (SszType × SszValue)) (bs : List ByteArray) : Prop :=
  ps.length = bs.length ∧ ∀ p ∈ ps.zip bs,
    ∀ h : Ssz.Serializable p.1.1 p.1.2, E p.1.1 p.1.2 h = p.2

private theorem certificate_exists (ps : List (SszType × SszValue))
    (hs : ∀ p ∈ ps, Ssz.Serializable p.1 p.2) :
    ∃ bs, Certificate Ssz.encode ps bs := by
  induction ps with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨bs, hl, hc⟩ := ih (fun q hq ↦ hs q (by simp [hq]))
    refine ⟨Ssz.encode p.1 p.2 (hs p (by simp)) :: bs, ?_, ?_⟩
    · simp only [List.length_cons, hl]
    · intro q hq h
      simp only [List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · rfl
      · exact hc q hq h

private def ResultLaw
    (E : (t : SszType) → (v : SszValue) → Ssz.Serializable t v → ByteArray)
    (t : SszType) (v : SszValue) (h : Ssz.Serializable t v) : Prop :=
  let r := (E t v h).data.toList
  match t, v with
  | .uint w, .uint n => r = littleEndian w n
  | .bool, .bool b => r = [if b then 1 else 0]
  | .byteVector _, .bytes b | .byteList _, .bytes b |
    .progressiveByteList, .bytes b => r = b.data.toList
  | .list e _, .list xs | .progressiveList e, .list xs =>
      ∀ bs, Certificate E (xs.map (fun x ↦ (e, x))) bs →
        r = layoutBytes (xs.map (fun x ↦ (e, x))) bs
  | .container fs, .container xs | .progressiveContainer _ fs, .container xs =>
      ∀ bs, Certificate E (fs.zip xs) bs → r = layoutBytes (fs.zip xs) bs
  | _, _ => False

private theorem bytes_ext {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

private theorem certified_layout_unique
    (E : (t : SszType) → (v : SszValue) → Ssz.Serializable t v → ByteArray)
    (ps : List (SszType × SszValue)) (hs : ∀ p ∈ ps, Ssz.Serializable p.1 p.2)
    (a b : ByteArray)
    (ha : ∀ bs, Certificate E ps bs → a.data.toList = layoutBytes ps bs)
    (hb : ∀ bs, Certificate Ssz.encode ps bs → b.data.toList = layoutBytes ps bs)
    (children : ∀ p ∈ ps, ∀ h, E p.1 p.2 h = Ssz.encode p.1 p.2 h) : a = b := by
  obtain ⟨bs, hc⟩ := certificate_exists ps hs
  have he : Certificate E ps bs := by
    refine ⟨hc.1, ?_⟩
    intro q hq h
    rw [children q.1 (List.of_mem_zip hq).1 h]
    exact hc.2 q hq h
  exact bytes_ext ((ha bs he).trans (hb bs hc).symm)

mutual
  private theorem result_determined
      (E : (t : SszType) → (v : SszValue) → Ssz.Serializable t v → ByteArray)
      (law : ∀ t v h, ResultLaw E t v h)
      (t : SszType) (v : SszValue) (h : Ssz.Serializable t v) :
      E t v h = Ssz.encode t v h := by
    have he := law t v h
    have hr : ResultLaw Ssz.encode t v h := Ssz.encode_eq t v h
    cases t <;> cases v <;> first
      | exact False.elim (show False from h)
      | exact bytes_ext (he.trans hr.symm)
      | skip
    case list.list e limit xs =>
      exact certified_layout_unique E _
        (values_support e xs ((serializableValues_iff e xs).mp h.2.1)) _ _ he hr
        (determinedValues E law e xs)
    case progressiveList.list e xs =>
      exact certified_layout_unique E _
        (values_support e xs ((serializableValues_iff e xs).mp h.1)) _ _ he hr
        (determinedValues E law e xs)
    case container.container fs xs =>
      exact certified_layout_unique E _ ((serializableFields_iff fs xs).mp h.1).2
        _ _ he hr (determinedFields E law fs xs)
    case progressiveContainer.container mask fs xs =>
      exact certified_layout_unique E _ ((serializableFields_iff fs xs).mp h.1).2
        _ _ he hr (determinedFields E law fs xs)
  private theorem determinedValues
      (E : (t : SszType) → (v : SszValue) → Ssz.Serializable t v → ByteArray)
      (law : ∀ t v h, ResultLaw E t v h) (e : SszType) (xs : List SszValue) :
      ∀ p ∈ xs.map (fun x ↦ (e, x)), ∀ h,
        E p.1 p.2 h = Ssz.encode p.1 p.2 h := by
    cases xs with
    | nil => simp
    | cons x xs =>
      intro p hp h
      simp only [List.map_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact result_determined E law e x h
      · exact determinedValues E law e xs p hp h
  private theorem determinedFields
      (E : (t : SszType) → (v : SszValue) → Ssz.Serializable t v → ByteArray)
      (law : ∀ t v h, ResultLaw E t v h) (fs : List SszType) (xs : List SszValue) :
      ∀ p ∈ fs.zip xs, ∀ h, E p.1 p.2 h = Ssz.encode p.1 p.2 h := by
    cases fs with
    | nil => simp
    | cons f fs =>
      cases xs with
      | nil => simp
      | cons x xs =>
        intro p hp h
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact result_determined E law f x h
        · exact determinedFields E law fs xs p hp h
end

private theorem certifiedChildLengths (ps : List (SszType × SszValue)) (bs : List ByteArray)
    (supported : ∀ p ∈ ps, Ssz.Serializable p.1 p.2)
    (certified : Certificate Ssz.encode ps bs) :
    bs.map ByteArray.size = ps.map (fun p ↦ byteLengthModel p.1 p.2) := by
  induction ps generalizing bs with
  | nil => cases bs <;> simp [Certificate] at certified ⊢
  | cons pair pairs ih =>
    cases bs with
    | nil => simp [Certificate] at certified
    | cons bytes suffix =>
      obtain ⟨length, exactBytes⟩ := certified
      have firstSupported := supported pair List.mem_cons_self
      have firstBytes := exactBytes (pair, bytes) (by simp) firstSupported
      have firstSize : bytes.size = byteLengthModel pair.1 pair.2 :=
        (congrArg ByteArray.size firstBytes).symm.trans (encode_size pair.1 pair.2 firstSupported)
      have tailSupported : ∀ p ∈ pairs, Ssz.Serializable p.1 p.2 :=
        fun p mem ↦ supported p (List.mem_cons_of_mem _ mem)
      have tailCertified : Certificate Ssz.encode pairs suffix :=
        ⟨Nat.succ.inj length, fun p mem h ↦ exactBytes p (by simpa using Or.inr mem) h⟩
      simp only [List.map_cons, firstSize, ih suffix tailSupported tailCertified]

private theorem certifiedChildStarts (ps : List (SszType × SszValue)) (bs : List ByteArray)
    (supported : ∀ p ∈ ps, Ssz.Serializable p.1 p.2)
    (certified : Certificate Ssz.encode ps bs) :
    starts ps (bs.map ByteArray.size) = starts ps (ps.map (fun p ↦ byteLengthModel p.1 p.2)) := by
  rw [certifiedChildLengths ps bs supported certified]

private theorem encodeFixedWidth (t : SszType) (v : SszValue) (h : Ssz.Serializable t v)
    (width : Nat) (fixed : t.fixedSize? = some width) : (Ssz.encode t v h).size = width := by
  change (Ssz.encode t v h).data.size = width
  rw [← Array.length_toList, encode_reference]
  exact reference_fixed_width t v h width fixed

private theorem certifiedChildWidths (ps : List (SszType × SszValue)) (bs : List ByteArray)
    (supported : ∀ p ∈ ps, Ssz.Serializable p.1 p.2)
    (certified : Certificate Ssz.encode ps bs) :
    ∀ q ∈ ps.zip bs, ∀ width, q.1.1.fixedSize? = some width → q.2.size = width := by
  intro q member width fixed
  have h := supported q.1 (List.of_mem_zip member).1
  have bytes := certified.2 q member h
  exact (congrArg ByteArray.size bytes).symm.trans
    (encodeFixedWidth q.1.1 q.1.2 h width fixed)

namespace SszDecoder

open STFSpec.Base

private def digits (width value : Nat) : List UInt8 :=
  (List.range width).map (fun i ↦ UInt8.ofNat ((value / 256 ^ i) % 256))

private def readDigits : List UInt8 → Nat
  | [] => 0
  | b :: tail => b.toNat + 256 * readDigits tail

private theorem readDigits_eq_uint (b : Bytes) : readDigits b.toList = Uint.ofLeBytes b := by
  rw [Uint.ofLeBytes, Bytes.foldr_eq]
  induction b.toList with
  | nil => rfl
  | cons byte tail ih =>
    rw [readDigits, List.foldr_cons, ← ih, Nat.add_comm]

private theorem digits_succ (width value : Nat) :
    digits (width + 1) value = UInt8.ofNat (value % 256) :: digits width (value / 256) := by
  rw [digits, List.range_succ_eq_map, List.map_cons, List.map_map, digits]
  simp only [Nat.pow_zero, Nat.div_one]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.pow_succ, Nat.div_div_eq_div_mul,
    Nat.mul_comm 256]

private theorem readDigits_digits (width value : Nat) (fits : value < 256 ^ width) :
    readDigits (digits width value) = value := by
  induction width generalizing value with
  | zero =>
    have zero : value = 0 := by simpa using fits
    simpa [digits, readDigits] using zero.symm
  | succ width ih =>
    rw [digits_succ, readDigits, UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide : 0 < 256))]
    have highFits : value / 256 < 256 ^ width := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
      simpa only [Nat.pow_succ] using fits
    rw [ih _ highFits]
    exact Nat.mod_add_div _ _

private theorem digits_readDigits (data : List UInt8) :
    digits data.length (readDigits data) = data := by
  induction data with
  | nil => rfl
  | cons byte tail ih =>
    have byteFits : byte.toNat < 256 := UInt8.toNat_lt byte
    have low : (byte.toNat + 256 * readDigits tail) % 256 = byte.toNat := by omega
    have high : (byte.toNat + 256 * readDigits tail) / 256 = readDigits tail := by omega
    rw [List.length_cons, digits_succ, readDigits, low, high, UInt8.ofNat_toNat, ih]

private abbrev supportedWidth (width : Nat) :=
  width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 ∨ width = 16 ∨ width = 32

private def decodeLeaf (descriptor : SszType) (data : ByteArray) : Except SszError SszValue :=
  match descriptor with
  | .uint width =>
    if decide (supportedWidth width) && data.size == width then
      .ok (.uint (Uint.ofLeBytes (Bytes.ofByteArray data)))
    else .error .length
  | .bool =>
    match data.data.toList with
    | [b] =>
      if b = 0 then .ok (.bool false) else if b = 1 then .ok (.bool true) else .error .boolByte
    | _ => .error .length
  | .byteVector width => if data.size = width then .ok (.bytes data) else .error .length
  | .byteList limit => if data.size ≤ limit then .ok (.bytes data) else .error .limit
  | .progressiveByteList => .ok (.bytes data)
  | _ => .error .shape

private def isLeaf (descriptor : SszType) : Prop :=
  match descriptor with
  | .uint _ | .bool | .byteVector _ | .byteList _ | .progressiveByteList => True
  | _ => False

private theorem byteArray_of_dataList (a b : ByteArray) (same : a.data.toList = b.data.toList) :
    a = b := by
  cases a
  cases b
  exact congrArg ByteArray.mk (Array.toList_inj.mp same)

private theorem byteArray_listLength (data : ByteArray) :
    data.data.toList.length = data.size := rfl

private theorem uint_wire_model (width value : Nat)
    (h : Ssz.Serializable (.uint width) (.uint value)) :
    (Ssz.encode (.uint width) (.uint value) h).data.toList = digits width value :=
  Ssz.encode_eq _ _ h

private theorem uint_leaf_success (width : Nat) (data : ByteArray) (value : Nat) :
    decodeLeaf (.uint width) data = .ok (.uint value) ↔
      ∃ h : Ssz.Serializable (.uint width) (.uint value),
        Ssz.CountRecoverable (.uint width) (.uint value) ∧
          Ssz.encode (.uint width) (.uint value) h = data := by
  have observed : Uint.ofLeBytes (Bytes.ofByteArray data) = readDigits data.data.toList :=
    (readDigits_eq_uint (Bytes.ofByteArray data)).symm
  constructor
  · intro decoded
    have selection :
        supportedWidth width ∧ data.size = width ∧ value = readDigits data.data.toList := by
      by_cases supported : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8 ∨ width = 16 ∨ width = 32
      · by_cases size : data.size = width
        · simp only [decodeLeaf, supported, decide_true, size, beq_self_eq_true, Bool.and_self,
            ite_true, Except.ok.injEq, SszValue.uint.injEq, observed] at decoded
          exact ⟨supported, size, decoded.symm⟩
        · simp [decodeLeaf, supported, size] at decoded
      · simp [decodeLeaf, supported] at decoded
    obtain ⟨supported, size, rfl⟩ := selection
    have fits : Uint.ofLeBytes (Bytes.ofByteArray data) < 2 ^ (8 * width) := by
      simpa only [Bytes.size_ofByteArray, size] using Uint.ofLeBytes_lt (Bytes.ofByteArray data)
    have h := (Ssz.serializable_iff (.uint width) (.uint (readDigits data.data.toList))).mpr
      ⟨supported, by rwa [observed] at fits⟩
    refine ⟨h, (Ssz.countRecoverable_iff _ _).mpr trivial, byteArray_of_dataList _ _ ?_⟩
    rw [uint_wire_model, ← size, ← byteArray_listLength data, digits_readDigits]
  · rintro ⟨h, _, rfl⟩
    have facts : supportedWidth width ∧ value < 2 ^ (8 * width) := (Ssz.serializable_iff _ _).mp h
    have widthPlaced : (Ssz.encode (.uint width) (.uint value) h).size = width := by
      rw [← byteArray_listLength, uint_wire_model]
      simp [digits]
    have readValue :
        Uint.ofLeBytes (Bytes.ofByteArray (Ssz.encode (.uint width) (.uint value) h)) =
          value := by
      rw [← readDigits_eq_uint]
      change readDigits ((Ssz.encode (.uint width) (.uint value) h).data.toList) = _
      rw [uint_wire_model]
      apply readDigits_digits
      change value < (2 ^ 8) ^ width
      rw [← Nat.pow_mul]
      exact facts.2
    simp [supportedWidth] at facts
    simp [decodeLeaf, facts.1, widthPlaced, readValue]

private theorem bool_data_success (data : ByteArray) (value : Bool) :
    decodeLeaf .bool data = .ok (.bool value) ↔
      data.data.toList = [if value then 1 else 0] := by
  cases value <;> cases h : data.data.toList with
  | nil => simp [decodeLeaf, h]
  | cons byte tail =>
    cases tail with
    | nil =>
      by_cases zero : byte = 0
      · simp [decodeLeaf, h, zero]
      · by_cases one : byte = 1 <;> simp [decodeLeaf, h, zero, one]
    | cons next rest => simp [decodeLeaf, h]

private theorem bool_leaf_success (data : ByteArray) (value : Bool) :
    decodeLeaf .bool data = .ok (.bool value) ↔
      ∃ h : Ssz.Serializable .bool (.bool value),
        Ssz.CountRecoverable .bool (.bool value) ∧ Ssz.encode .bool (.bool value) h = data := by
  rw [bool_data_success]
  constructor
  · intro observed
    have h := (Ssz.serializable_iff .bool (.bool value)).mpr trivial
    exact ⟨h, (Ssz.countRecoverable_iff _ _).mpr trivial,
      byteArray_of_dataList _ _ ((Ssz.encode_eq .bool (.bool value) h).trans observed.symm)⟩
  · rintro ⟨h, _, rfl⟩
    exact Ssz.encode_eq .bool (.bool value) h

private theorem byte_vector_leaf_success (width : Nat) (data value : ByteArray) :
    decodeLeaf (.byteVector width) data = .ok (.bytes value) ↔
      ∃ h : Ssz.Serializable (.byteVector width) (.bytes value),
        Ssz.CountRecoverable (.byteVector width) (.bytes value) ∧
          Ssz.encode (.byteVector width) (.bytes value) h = data := by
  constructor
  · intro observed
    by_cases valid : data.size = width
    · simp [decodeLeaf, valid] at observed
      subst value
      have h := (Ssz.serializable_iff (.byteVector width) (.bytes data)).mpr valid
      exact ⟨h, (Ssz.countRecoverable_iff _ _).mpr trivial,
        byteArray_of_dataList _ _ (Ssz.encode_eq (.byteVector width) (.bytes data) h)⟩
    · simp [decodeLeaf, valid] at observed
  · rintro ⟨h, _, rfl⟩
    have valid := (Ssz.serializable_iff (.byteVector width) (.bytes value)).mp h
    have wire := byteArray_of_dataList _ _ (Ssz.encode_eq (.byteVector width) (.bytes value) h)
    simp [wire, decodeLeaf, valid]

private theorem byte_list_leaf_success (limit : Nat) (data value : ByteArray) :
    decodeLeaf (.byteList limit) data = .ok (.bytes value) ↔
      ∃ h : Ssz.Serializable (.byteList limit) (.bytes value),
        Ssz.CountRecoverable (.byteList limit) (.bytes value) ∧
          Ssz.encode (.byteList limit) (.bytes value) h = data := by
  constructor
  · intro observed
    by_cases valid : data.size ≤ limit
    · simp [decodeLeaf, valid] at observed
      subst value
      have h := (Ssz.serializable_iff (.byteList limit) (.bytes data)).mpr valid
      exact ⟨h, (Ssz.countRecoverable_iff _ _).mpr trivial,
        byteArray_of_dataList _ _ (Ssz.encode_eq (.byteList limit) (.bytes data) h)⟩
    · simp [decodeLeaf, valid] at observed
  · rintro ⟨h, _, rfl⟩
    have valid := (Ssz.serializable_iff (.byteList limit) (.bytes value)).mp h
    have wire := byteArray_of_dataList _ _ (Ssz.encode_eq (.byteList limit) (.bytes value) h)
    simp [wire, decodeLeaf, valid]

private theorem progressive_byte_list_leaf_success (data value : ByteArray) :
    decodeLeaf .progressiveByteList data = .ok (.bytes value) ↔
      ∃ h : Ssz.Serializable .progressiveByteList (.bytes value),
        Ssz.CountRecoverable .progressiveByteList (.bytes value) ∧
          Ssz.encode .progressiveByteList (.bytes value) h = data := by
  constructor
  · intro observed
    simp [decodeLeaf] at observed
    subst value
    have h := (Ssz.serializable_iff .progressiveByteList (.bytes data)).mpr trivial
    exact ⟨h, (Ssz.countRecoverable_iff _ _).mpr trivial,
      byteArray_of_dataList _ _ (Ssz.encode_eq .progressiveByteList (.bytes data) h)⟩
  · rintro ⟨h, _, rfl⟩
    simp [decodeLeaf,
      byteArray_of_dataList _ _ (Ssz.encode_eq .progressiveByteList (.bytes value) h)]

private def fixedChunks {α : Type} (width : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | count + 1, bytes => bytes.take width :: fixedChunks width count (bytes.drop width)

private theorem fixedChunks_length {α : Type} (width count : Nat) (bytes : List α) :
    (fixedChunks width count bytes).length = count := by
  induction count generalizing bytes with
  | zero => rfl
  | succ count ih => simp [fixedChunks, ih]

private theorem fixedChunks_exact {α : Type} (width count : Nat) (bytes : List α)
    (size : bytes.length = count * width) :
    (fixedChunks width count bytes).flatten = bytes ∧
      ∀ chunk ∈ fixedChunks width count bytes, chunk.length = width := by
  induction count generalizing bytes with
  | zero =>
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at size
    subst bytes
    exact ⟨rfl, by simp [fixedChunks]⟩
  | succ count ih =>
    rw [Nat.succ_mul] at size
    have sufficient : width ≤ bytes.length := by omega
    have rest : (bytes.drop width).length = count * width := by
      rw [List.length_drop, size]
      exact Nat.add_sub_cancel _ _
    obtain ⟨rebuilt, uniform⟩ := ih _ rest
    refine ⟨?_, ?_⟩
    · simp only [fixedChunks, List.flatten_cons, rebuilt, List.take_append_drop]
    · intro chunk member
      simp only [fixedChunks, List.mem_cons] at member
      rcases member with head | tail
      · subst chunk
        exact List.length_take_of_le sufficient
      · exact uniform chunk tail

private theorem fixedChunks_flatten {α : Type} (width : Nat) (chunks : List (List α))
    (uniform : ∀ chunk ∈ chunks, chunk.length = width) :
    fixedChunks width chunks.length chunks.flatten = chunks := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
    have head := uniform chunk List.mem_cons_self
    have tail : ∀ rest ∈ chunks, List.length rest = width := fun rest h ↦
      uniform rest (List.mem_cons_of_mem _ h)
    simp only [List.length_cons, List.flatten_cons, fixedChunks, List.take_left' head,
      List.drop_left' head, ih tail]

private theorem uniform_length_flatten {α : Type} (width : Nat) (chunks : List (List α))
    (uniform : ∀ chunk ∈ chunks, chunk.length = width) :
    chunks.flatten.length = chunks.length * width := by
  induction chunks with
  | nil => simp
  | cons chunk chunks ih =>
    have head := uniform chunk List.mem_cons_self
    have tail : ∀ rest ∈ chunks, List.length rest = width := fun rest h ↦
      uniform rest (List.mem_cons_of_mem _ h)
    simp only [List.flatten_cons, List.length_append, head, ih tail,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private def splitFixed {α : Type} (width : Nat) (bytes : List α) : Option (List (List α)) :=
  if width = 0 ∨ bytes.length % width ≠ 0 then none
  else some (fixedChunks width (bytes.length / width) bytes)

private theorem splitFixed_success {α : Type} (width : Nat) (bytes : List α)
    (chunks : List (List α)) :
    splitFixed width bytes = some chunks ↔
      0 < width ∧ chunks.flatten = bytes ∧ ∀ chunk ∈ chunks, chunk.length = width := by
  constructor
  · intro observed
    by_cases valid : width = 0 ∨ bytes.length % width ≠ 0
    · simp [splitFixed, valid] at observed
    · simp [splitFixed, valid] at observed
      subst chunks
      have positive : 0 < width := Nat.pos_of_ne_zero (fun zero ↦ valid (.inl zero))
      have divisible : bytes.length % width = 0 := Classical.byContradiction (fun remainder ↦
        valid (.inr remainder))
      have size := Nat.mod_add_div bytes.length width
      rw [divisible, Nat.zero_add, Nat.mul_comm] at size
      exact ⟨positive, fixedChunks_exact _ _ _ size.symm⟩
  · rintro ⟨positive, rfl, uniform⟩
    have size := uniform_length_flatten width chunks uniform
    have divides : width ∣ chunks.flatten.length := ⟨chunks.length, size.trans (Nat.mul_comm _ _)⟩
    have valid : ¬ (width = 0 ∨ chunks.flatten.length % width ≠ 0) := by
      intro rejected
      exact rejected.elim (Nat.ne_of_gt positive)
        (fun remainder ↦ remainder (Nat.mod_eq_zero_of_dvd divides))
    have count : chunks.flatten.length / width = chunks.length := by
      rw [size, Nat.mul_div_cancel _ positive]
    rw [splitFixed, ite_eq_right valid, count, fixedChunks_flatten width chunks uniform]

private def encodeOffsets (offsets : List Nat) : List UInt8 :=
  (offsets.map (digits 4)).flatten

private def decodeOffsets (count : Nat) (bytes : List UInt8) : List Nat :=
  (fixedChunks 4 count bytes).map readDigits

private theorem digits_length (width value : Nat) : (digits width value).length = width := by
  simp [digits]

private theorem readDigits_lt (data : List UInt8) : readDigits data < 256 ^ data.length := by
  induction data with
  | nil => decide
  | cons byte tail ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, readDigits]
    have low : byte.toNat < 256 := UInt8.toNat_lt _
    omega

private theorem offsetByteLength (offsets : List Nat) :
    (encodeOffsets offsets).length = offsets.length * 4 := by
  rw [encodeOffsets, ← (List.length_map (as := offsets) (digits 4))]
  apply uniform_length_flatten
  intro chunk member
  obtain ⟨offset, _, rfl⟩ := List.mem_map.mp member
  exact digits_length _ _

private theorem encode_decodeOffsets (count : Nat) (bytes : List UInt8)
    (size : bytes.length = count * 4) :
    encodeOffsets (decodeOffsets count bytes) = bytes ∧
      ∀ value ∈ decodeOffsets count bytes, value < 256 ^ 4 := by
  obtain ⟨rebuilt, uniform⟩ := fixedChunks_exact 4 count bytes size
  have chunks :
      ((fixedChunks 4 count bytes).map readDigits).map (digits 4) = fixedChunks 4 count bytes := by
    rw [List.map_map]
    calc
      _ = (fixedChunks 4 count bytes).map id := by
        apply List.map_congr_left
        intro chunk member
        change digits 4 (readDigits chunk) = chunk
        rw [← uniform chunk member, digits_readDigits]
      _ = _ := List.map_id _
  refine ⟨?_, ?_⟩
  · rw [encodeOffsets, decodeOffsets, chunks, rebuilt]
  · intro value member
    unfold decodeOffsets at member
    obtain ⟨chunk, present, rfl⟩ := List.mem_map.mp member
    rw [← uniform chunk present]
    exact readDigits_lt chunk

private theorem decode_encodeOffsets (offsets : List Nat)
    (fits : ∀ value ∈ offsets, value < 256 ^ 4) :
    decodeOffsets offsets.length (encodeOffsets offsets) = offsets := by
  have chunks : fixedChunks 4 offsets.length (encodeOffsets offsets) = offsets.map (digits 4) := by
    rw [encodeOffsets, ← (List.length_map (as := offsets) (digits 4))]
    apply fixedChunks_flatten
    intro chunk member
    obtain ⟨offset, _, rfl⟩ := List.mem_map.mp member
    exact digits_length _ _
  rw [decodeOffsets, chunks, List.map_map]
  calc
    _ = offsets.map id := by
      apply List.map_congr_left
      intro offset member
      exact readDigits_digits 4 offset (fits offset member)
    _ = _ := List.map_id _

private def startsFrom {α : Type} (base : Nat) : List (List α) → List Nat
  | [] => []
  | head :: tail => base :: startsFrom (base + head.length) tail

private def splitVariable {α : Type} (base : Nat) (bytes : List α) :
    List Nat → Option (List (List α))
  | [] => if bytes.isEmpty then some [] else none
  | start :: rest =>
    let next := rest.headD (base + bytes.length)
    if start = base ∧ base ≤ next ∧ next ≤ base + bytes.length then
      (splitVariable next (bytes.drop (next - base)) rest).map
        (fun chunks ↦ bytes.take (next - base) :: chunks)
    else none

private theorem headD_startsFrom {α : Type} (base default : Nat) (head : List α)
    (tail : List (List α)) : (startsFrom base (head :: tail)).headD default = base := rfl

private theorem splitVariable_flatten {α : Type} (base : Nat) (chunks : List (List α)) :
    splitVariable base chunks.flatten (startsFrom base chunks) = some chunks := by
  induction chunks generalizing base with
  | nil => rfl
  | cons head tail ih =>
    have next :
        (startsFrom (base + head.length) tail).headD (base + (head ++ tail.flatten).length) =
          base + head.length := by
      cases tail with
      | nil => simp [startsFrom]
      | cons second rest => exact headD_startsFrom _ _ _ _
    have allowed : base = base ∧ base ≤ base + head.length ∧
        base + head.length ≤ base + (head ++ tail.flatten).length := by
      refine ⟨rfl, by omega, ?_⟩
      rw [List.length_append]
      omega
    rw [startsFrom, List.flatten_cons, splitVariable, next, ite_eq_left allowed,
      Nat.add_sub_cancel_left, List.take_left, List.drop_left, ih]
    rfl

private theorem splitVariable_eq_some {α : Type} (base : Nat) (bytes : List α)
    (starts : List Nat) (chunks : List (List α)) :
    splitVariable base bytes starts = some chunks ↔
      starts = startsFrom base chunks ∧ chunks.flatten = bytes := by
  constructor
  · intro observed
    induction starts generalizing base bytes chunks with
    | nil =>
      cases bytes with
      | nil =>
        have same : chunks = [] := by simpa [splitVariable] using observed.symm
        subst chunks
        exact ⟨rfl, rfl⟩
      | cons first tail => simp [splitVariable] at observed
    | cons start rest ih =>
      let next := rest.headD (base + bytes.length)
      have step : splitVariable base bytes (start :: rest) =
          if start = base ∧ base ≤ next ∧ next ≤ base + bytes.length then
            (splitVariable next (bytes.drop (next - base)) rest).map
              (fun suffix ↦ bytes.take (next - base) :: suffix)
          else none := rfl
      rw [step] at observed
      by_cases admitted : start = base ∧ base ≤ next ∧ next ≤ base + bytes.length
      · rw [ite_eq_left admitted] at observed
        cases later : splitVariable next (bytes.drop (next - base)) rest with
        | none => simp [later] at observed
        | some suffix =>
          rw [later, Option.map_some, Option.some.injEq] at observed
          subst chunks
          obtain ⟨offsets, rebuild⟩ := ih _ _ _ later
          have prefixSize : (bytes.take (next - base)).length = next - base :=
            List.length_take_of_le (by have bound := admitted.2.2; omega)
          have nextFromPrefix : base + (bytes.take (next - base)).length = next := by
            rw [prefixSize]
            have bound := admitted.2.1
            omega
          refine ⟨?_, ?_⟩
          · rw [startsFrom, admitted.1, nextFromPrefix, offsets]
          · rw [List.flatten_cons, rebuild, List.take_append_drop]
      · simp [admitted] at observed
  · rintro ⟨rfl, rfl⟩
    exact splitVariable_flatten base chunks

private theorem decodeOffsets_length (count : Nat) (bytes : List UInt8) :
    (decodeOffsets count bytes).length = count := by
  rw [decodeOffsets, List.length_map, fixedChunks_length]

private theorem startsFrom_length {α : Type} (base : Nat) (chunks : List (List α)) :
    (startsFrom base chunks).length = chunks.length := by
  induction chunks generalizing base with
  | nil => rfl
  | cons head tail ih => simp [startsFrom, ih]

private def variableListWire (chunks : List (List UInt8)) : List UInt8 :=
  encodeOffsets (startsFrom (chunks.length * 4) chunks) ++ chunks.flatten

private def variableListOffsetsFit (chunks : List (List UInt8)) : Prop :=
  ∀ offset ∈ startsFrom (chunks.length * 4) chunks, offset < 256 ^ 4

private def splitVariableByCount (count : Nat) (wire : List UInt8) : Option (List (List UInt8)) :=
  let size := count * 4
  if size ≤ wire.length then
    splitVariable size (wire.drop size) (decodeOffsets count (wire.take size))
  else none

private theorem splitVariableByCount_eq_some (count : Nat) (wire : List UInt8)
    (chunks : List (List UInt8)) :
    splitVariableByCount count wire = some chunks ↔
      chunks.length = count ∧ variableListOffsetsFit chunks ∧ variableListWire chunks = wire := by
  constructor
  · intro observed
    by_cases allowed : count * 4 ≤ wire.length
    · simp only [splitVariableByCount, allowed, ite_true] at observed
      obtain ⟨offsets, rebuild⟩ := (splitVariable_eq_some _ _ _ _).mp observed
      have countExact : chunks.length = count := by
        have length := congrArg List.length offsets
        rw [decodeOffsets_length, startsFrom_length] at length
        exact length.symm
      have headerSize : (wire.take (count * 4)).length = count * 4 :=
        List.length_take_of_le allowed
      obtain ⟨prefixWire, fit⟩ := encode_decodeOffsets count _ headerSize
      rw [offsets] at prefixWire fit
      refine ⟨countExact, ?_, ?_⟩
      · simpa only [variableListOffsetsFit, countExact] using fit
      · rw [variableListWire, countExact, prefixWire, rebuild, List.take_append_drop]
    · simp [splitVariableByCount, allowed] at observed
  · rintro ⟨rfl, fits, rfl⟩
    let offsets := startsFrom (chunks.length * 4) chunks
    have length : (encodeOffsets offsets).length = chunks.length * 4 := by
      rw [offsetByteLength, startsFrom_length]
    have allowed : chunks.length * 4 ≤ (encodeOffsets offsets ++ chunks.flatten).length := by
      rw [List.length_append, length]
      omega
    change splitVariableByCount chunks.length (encodeOffsets offsets ++ chunks.flatten) = _
    rw [splitVariableByCount, ite_eq_left allowed, List.take_left' length, List.drop_left' length]
    have recovered : decodeOffsets chunks.length (encodeOffsets offsets) = offsets := by
      conv =>
        lhs
        arg 1
        rw [← startsFrom_length (chunks.length * 4) chunks]
      exact decode_encodeOffsets offsets fits
    rw [recovered]
    exact splitVariable_flatten _ _

private def splitVariableList (wire : List UInt8) : Option (List (List UInt8)) :=
  if wire.isEmpty then some []
  else
    let first := readDigits (wire.take 4)
    if 4 ≤ first ∧ first % 4 = 0 then splitVariableByCount (first / 4) wire
    else none

private theorem startsFrom_first {α : Type} (head : List α) (tail : List (List α)) (base : Nat) :
    base ∈ startsFrom base (head :: tail) := by
  exact List.mem_cons_self

private theorem variableListWire_first (head : List UInt8) (tail : List (List UInt8))
    (fits : variableListOffsetsFit (head :: tail)) :
    readDigits ((variableListWire (head :: tail)).take 4) = (head :: tail).length * 4 := by
  let base := (head :: tail).length * 4
  have firstFits : base < 256 ^ 4 := fits base (startsFrom_first head tail base)
  change readDigits ((digits 4 base ++
    (encodeOffsets (startsFrom (base + head.length) tail) ++
      (head :: tail).flatten)).take 4) = base
  rw [List.take_left' (digits_length 4 base), readDigits_digits 4 base firstFits]

private theorem splitVariableList_eq_some (wire : List UInt8) (chunks : List (List UInt8)) :
    splitVariableList wire = some chunks ↔
      variableListOffsetsFit chunks ∧ variableListWire chunks = wire := by
  constructor
  · intro observed
    cases wire with
    | nil =>
      have empty : chunks = [] := by simpa [splitVariableList] using observed.symm
      subst chunks
      exact ⟨by simp [variableListOffsetsFit, startsFrom], rfl⟩
    | cons byte tail =>
      let first := readDigits ((byte :: tail).take 4)
      change (if 4 ≤ first ∧ first % 4 = 0 then
        splitVariableByCount (first / 4) (byte :: tail) else none) = some chunks at observed
      by_cases admitted : 4 ≤ first ∧ first % 4 = 0
      · rw [ite_eq_left admitted] at observed
        exact ((splitVariableByCount_eq_some _ _ _).mp observed).2
      · simp [admitted] at observed
  · rintro ⟨fits, rfl⟩
    cases chunks with
    | nil => rfl
    | cons head tail =>
      let base := (head :: tail).length * 4
      have nonempty : (variableListWire (head :: tail)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro empty
        have size :
            (variableListWire (head :: tail)).length = base + (head :: tail).flatten.length := by
          rw [variableListWire, List.length_append, offsetByteLength, startsFrom_length]
        rw [empty, List.length_nil] at size
        simp only [base, List.length_cons, Nat.succ_mul] at size
        omega
      have first := variableListWire_first head tail fits
      have good : 4 ≤ base ∧ base % 4 = 0 := by
        refine ⟨?_, Nat.mul_mod_left _ _⟩
        simp only [base, List.length_cons, Nat.succ_mul]
        omega
      rw [splitVariableList, nonempty, first, ite_eq_left good]
      simp only [Bool.false_eq_true, ite_false, Nat.mul_div_cancel _ (by decide : 0 < 4)]
      exact (splitVariableByCount_eq_some _ _ _).mpr ⟨rfl, fits, rfl⟩

private abbrev LayoutState := Nat × List UInt8 × List UInt8

private def appendVariable (layout : LayoutState) (data : ByteArray) : LayoutState :=
  (layout.1 + data.size, layout.2.1 ++ digits 4 layout.1, layout.2.2 ++ data.data.toList)

private theorem variable_layout_fold (chunks : List ByteArray) (base : Nat)
    (header body : List UInt8) :
    let lists := chunks.map (fun data ↦ data.data.toList)
    let folded := chunks.foldl appendVariable (base, header, body)
    folded.2.1 = header ++ encodeOffsets (startsFrom base lists) ∧
      folded.2.2 = body ++ lists.flatten := by
  induction chunks generalizing base header body with
  | nil => simp [startsFrom, encodeOffsets]
  | cons first tail ih =>
    rw [List.foldl_cons]
    have rest := ih (base + first.size) (header ++ digits 4 base) (body ++ first.data.toList)
    have step : appendVariable (base, header, body) first =
        (base + first.size, header ++ digits 4 base, body ++ first.data.toList) := rfl
    rw [step]
    simp only [List.map_cons, startsFrom, encodeOffsets, List.flatten_cons,
      ← List.append_assoc] at *
    exact rest

private def codecLayoutStep (state : LayoutState) (part : (SszType × SszValue) × ByteArray) :
    LayoutState :=
  match SszType.fixedSize? part.1.1 with
  | some _ => (state.1, state.2.1 ++ part.2.data.toList, state.2.2)
  | none => (state.1 + part.2.size, state.2.1 ++ digits 4 state.1, state.2.2 ++ part.2.data.toList)

private theorem variable_layout_zip (elem : SszType) (elementVariable : elem.fixedSize? = none)
    (values : List SszValue) (bytes : List ByteArray) (count : values.length = bytes.length)
    (state : LayoutState) :
    (((values.map (fun value ↦ (elem, value))).zip bytes).foldl codecLayoutStep state) =
      bytes.foldl appendVariable state := by
  induction values generalizing bytes state with
  | nil =>
    have empty : bytes = [] := List.length_eq_zero_iff.mp count.symm
    subst bytes
    rfl
  | cons first tail ih =>
    cases bytes with
    | nil => simp at count
    | cons data suffix =>
      have tailCount : tail.length = suffix.length := Nat.succ.inj count
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, codecLayoutStep,
        elementVariable, appendVariable]
      exact ih suffix tailCount _

private theorem variable_head_length (elem : SszType) (elementVariable : elem.fixedSize? = none)
    (values : List SszValue) :
    (((values.map (fun value ↦ (elem, value))).map
      (fun part ↦ part.1.fixedSize?.getD 4)).sum) = values.length * 4 := by
  induction values with
  | nil => rfl
  | cons value tail ih =>
    simp only [List.map_cons, elementVariable, Option.getD_none, List.sum_cons, List.length_cons,
      Nat.succ_mul, ih, Nat.add_comm]

private theorem variable_list_encode_wire (elem : SszType)
    (elementVariable : elem.fixedSize? = none)
    (limit : Nat) (values : List SszValue) (encoded : List ByteArray)
    (serial : Ssz.Serializable (.list elem limit) (.list values))
    (count : values.length = encoded.length)
    (parts : ∀ part ∈ (values.map (fun value ↦ (elem, value))).zip encoded,
      ∀ certificate : Ssz.Serializable part.1.1 part.1.2,
        Ssz.encode part.1.1 part.1.2 certificate = part.2) :
    (Ssz.encode (.list elem limit) (.list values) serial).data.toList =
      variableListWire (encoded.map (fun data ↦ data.data.toList)) := by
  have observed := Ssz.encode_eq (.list elem limit) (.list values) serial
  have measured := observed encoded ⟨by simpa only [List.length_map] using count, parts⟩
  let base := (((values.map (fun v ↦ (elem, v))).map (fun q ↦ q.1.fixedSize?.getD 4)).sum)
  let fold := ((values.map (fun v ↦ (elem, v))).zip encoded).foldl codecLayoutStep (base, [], [])
  change (Ssz.encode (.list elem limit) (.list values) serial).data.toList =
    fold.2.1 ++ fold.2.2 at measured
  have folded := variable_layout_zip elem elementVariable values encoded count (base, [], [])
  change fold = encoded.foldl appendVariable (base, [], []) at folded
  obtain ⟨header, body⟩ := variable_layout_fold encoded base [] []
  have start : base = (encoded.map (fun data ↦ data.data.toList)).length * 4 := by
    change (((values.map (fun v ↦ (elem, v))).map (fun q ↦ q.1.fixedSize?.getD 4)).sum) = _
    rw [variable_head_length elem elementVariable values, count, List.length_map]
  rw [measured, folded, header, body, List.nil_append, List.nil_append, start]
  rfl

private inductive HeadField where
  | fixed : List UInt8 → HeadField
  | offset : Nat → HeadField

private def fieldWidth (size : Option Nat) : Nat := size.getD 4

private def encodeHeadField : HeadField → List UInt8
  | .fixed bytes => bytes
  | .offset position => digits 4 position

private def encodeHead (fields : List HeadField) : List UInt8 :=
  fields.flatMap encodeHeadField

private inductive HeadShape : List (Option Nat) → List HeadField → Prop where
  | nil : HeadShape [] []
  | fixed {width : Nat} {raw : List UInt8} {sizes : List (Option Nat)} {fields : List HeadField} :
      raw.length = width → HeadShape sizes fields →
        HeadShape (some width :: sizes) (.fixed raw :: fields)
  | offset {position : Nat} {sizes : List (Option Nat)} {fields : List HeadField} :
      position < 256 ^ 4 → HeadShape sizes fields →
        HeadShape (none :: sizes) (.offset position :: fields)

private def readHeadField (size : Option Nat) (bytes : List UInt8) : HeadField :=
  match size with
  | some _ => .fixed bytes
  | none => .offset (readDigits bytes)

private def readHead (sizes : List (Option Nat)) (wire : List UInt8) : Option (List HeadField) :=
  match sizes with
  | [] => if wire.isEmpty then some [] else none
  | size :: tail =>
    let width := fieldWidth size
    if width ≤ wire.length then
      (readHead tail (wire.drop width)).map (fun fields ↦
        readHeadField size (wire.take width) :: fields)
    else none

private theorem readHead_encode (sizes : List (Option Nat)) (fields : List HeadField)
    (shape : HeadShape sizes fields) :
    readHead sizes (encodeHead fields) = some fields := by
  induction shape with
  | nil => rfl
  | @fixed width raw sizes fields exactWidth tail ih =>
    have fits : width ≤ (raw ++ encodeHead fields).length := by
      rw [List.length_append, exactWidth]
      omega
    change readHead (some width :: sizes) (raw ++ encodeHead fields) = _
    rw [readHead]
    change (if width ≤ (raw ++ encodeHead fields).length then
      (readHead sizes ((raw ++ encodeHead fields).drop width)).map
        (fun suffix ↦ HeadField.fixed ((raw ++ encodeHead fields).take width) :: suffix)
      else none) = _
    rw [ite_eq_left fits, List.drop_left' exactWidth, List.take_left' exactWidth, ih]
    rfl
  | @offset position sizes fields within tail ih =>
    have fits : 4 ≤ (digits 4 position ++ encodeHead fields).length := by
      rw [List.length_append, digits_length]
      omega
    change readHead (none :: sizes) (digits 4 position ++ encodeHead fields) = _
    rw [readHead]
    change (if 4 ≤ (digits 4 position ++ encodeHead fields).length then
      (readHead sizes ((digits 4 position ++ encodeHead fields).drop 4)).map
        (fun rest ↦
          HeadField.offset (readDigits ((digits 4 position ++ encodeHead fields).take 4)) :: rest)
      else none) = _
    have width := digits_length 4 position
    rw [ite_eq_left fits, List.drop_left' width, List.take_left' width,
      readDigits_digits 4 position within, ih]
    rfl

private theorem readHead_eq_some (sizes : List (Option Nat)) (wire : List UInt8)
    (fields : List HeadField) :
    readHead sizes wire = some fields ↔ HeadShape sizes fields ∧ encodeHead fields = wire := by
  constructor
  · intro observed
    induction sizes generalizing wire fields with
    | nil =>
      cases wire with
      | nil =>
        have same : fields = [] := by simpa [readHead] using observed.symm
        subst fields
        exact ⟨.nil, rfl⟩
      | cons byte tail => simp [readHead] at observed
    | cons size tail ih =>
      have step : readHead (size :: tail) wire =
          if fieldWidth size ≤ wire.length then
            (readHead tail (wire.drop (fieldWidth size))).map (fun rows ↦
              readHeadField size (wire.take (fieldWidth size)) :: rows)
          else none := rfl
      rw [step] at observed
      by_cases admitted : fieldWidth size ≤ wire.length
      · rw [ite_eq_left admitted] at observed
        cases rest : readHead tail (wire.drop (fieldWidth size)) with
        | none => simp [rest] at observed
        | some suffix =>
          rw [rest, Option.map_some, Option.some.injEq] at observed
          subst fields
          obtain ⟨tailShape, rebuild⟩ := ih _ _ rest
          have sizeOfData := List.length_take_of_le admitted
          cases size with
          | none =>
            change (wire.take 4).length = 4 at sizeOfData
            have fits : readDigits (wire.take 4) < 256 ^ 4 := by
              simpa only [sizeOfData] using readDigits_lt (wire.take 4)
            refine ⟨.offset fits tailShape, ?_⟩
            change digits 4 (readDigits (wire.take 4)) ++ encodeHead suffix = wire
            have decoded : digits 4 (readDigits (wire.take 4)) = wire.take 4 := by
              simpa only [sizeOfData] using digits_readDigits (wire.take 4)
            rw [decoded, rebuild]
            exact List.take_append_drop 4 wire
          | some width =>
            refine ⟨.fixed sizeOfData tailShape, ?_⟩
            change wire.take width ++ encodeHead suffix = wire
            rw [rebuild]
            exact List.take_append_drop width wire
      · simp [admitted] at observed
  · rintro ⟨shape, rfl⟩
    exact readHead_encode sizes fields shape

private theorem headShape_encode_length (sizes : List (Option Nat)) (fields : List HeadField)
    (shape : HeadShape sizes fields) :
    (encodeHead fields).length = (sizes.map fieldWidth).sum := by
  induction shape with
  | nil => rfl
  | @fixed width raw sizes fields size tail ih =>
    change (raw ++ encodeHead fields).length = width + (sizes.map fieldWidth).sum
    rw [List.length_append, size, ih]
  | @offset position sizes fields fits tail ih =>
    change (digits 4 position ++ encodeHead fields).length = 4 + (sizes.map fieldWidth).sum
    rw [List.length_append, digits_length, ih]

private def observedOffsets (head : List HeadField) : List Nat :=
  head.filterMap fun row ↦
    match row with
    | .fixed _ => none
    | .offset position => some position

private def fillHead (head : List HeadField) (variableData : List (List UInt8)) :
    Option (List (List UInt8)) :=
  match head with
  | [] => if variableData.isEmpty then some [] else none
  | .fixed bytes :: rest => (fillHead rest variableData).map (fun values ↦ bytes :: values)
  | .offset _ :: rest =>
    match variableData with
    | [] => none
    | bytes :: more => (fillHead rest more).map (fun values ↦ bytes :: values)

private inductive FilledHead : List HeadField → List (List UInt8) → List (List UInt8) → Prop where
  | nil : FilledHead [] [] []
  | fixed {bytes : List UInt8} {head : List HeadField} {tails values : List (List UInt8)} :
      FilledHead head tails values → FilledHead (.fixed bytes :: head) tails (bytes :: values)
  | offset {position : Nat} {bytes : List UInt8} {head : List HeadField}
      {tails values : List (List UInt8)} :
      FilledHead head tails values →
        FilledHead (.offset position :: head) (bytes :: tails) (bytes :: values)

private theorem fillHead_eq_some (head : List HeadField)
    (variableData values : List (List UInt8)) :
    fillHead head variableData = some values ↔ FilledHead head variableData values := by
  constructor
  · intro observed
    induction head generalizing variableData values with
    | nil =>
      cases variableData with
      | nil =>
        have same : values = [] := by simpa [fillHead] using observed.symm
        subst values
        exact .nil
      | cons first tail => simp [fillHead] at observed
    | cons first rest ih =>
      cases first with
      | fixed bytes =>
        cases result : fillHead rest variableData with
        | none => simp [fillHead, result] at observed
        | some filled =>
          have same : values = bytes :: filled := by simpa [fillHead, result] using observed.symm
          subst values
          exact .fixed (ih _ _ result)
      | offset position =>
        cases variableData with
        | nil => simp [fillHead] at observed
        | cons bytes tail =>
          cases result : fillHead rest tail with
          | none => simp [fillHead, result] at observed
          | some filled =>
            have same : values = bytes :: filled := by simpa [fillHead, result] using observed.symm
            subst values
            exact .offset (ih _ _ result)
  · intro shape
    induction shape with
    | nil => rfl
    | fixed tail ih => simp [fillHead, ih]
    | offset tail ih => simp [fillHead, ih]

private def readMixed (sizes : List (Option Nat)) (wire : List UInt8) :
    Option (List (List UInt8)) :=
  let base := (sizes.map fieldWidth).sum
  (readHead sizes (wire.take base)).bind fun head ↦
    (splitVariable base (wire.drop base) (observedOffsets head)).bind fun tails ↦
      fillHead head tails

private theorem readMixed_eq_some (sizes : List (Option Nat)) (wire : List UInt8)
    (values : List (List UInt8)) :
    readMixed sizes wire = some values ↔
      ∃ head tails, HeadShape sizes head ∧ FilledHead head tails values ∧
        observedOffsets head = startsFrom (sizes.map fieldWidth).sum tails ∧
        encodeHead head ++ tails.flatten = wire := by
  let base := (sizes.map fieldWidth).sum
  constructor
  · intro parsed
    obtain ⟨head, headResult, remaining⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨tails, variableResult, filled⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨shape, headWire⟩ := (readHead_eq_some _ _ _).mp headResult
    obtain ⟨offsets, tailWire⟩ := (splitVariable_eq_some _ _ _ _).mp variableResult
    exact ⟨head, tails, shape, (fillHead_eq_some _ _ _).mp filled, offsets,
      by rw [headWire, tailWire, List.take_append_drop]⟩
  · rintro ⟨head, tails, shape, filled, offsets, rfl⟩
    have length : (encodeHead head).length = base := headShape_encode_length sizes head shape
    change ((readHead sizes ((encodeHead head ++ tails.flatten).take base)).bind fun observed ↦
      (splitVariable base ((encodeHead head ++ tails.flatten).drop base)
          (observedOffsets observed)).bind
        (fun remaining ↦ fillHead observed remaining)) = _
    rw [List.take_left' length, List.drop_left' length]
    refine Option.bind_eq_some_iff.mpr ⟨head, readHead_encode sizes head shape, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨tails, ?_, (fillHead_eq_some _ _ _).mpr filled⟩
    rw [offsets]
    exact splitVariable_flatten _ _

private def bytesFromList (data : List UInt8) : ByteArray :=
  ByteArray.mk data.toArray

private def requireSlices (error : SszError) :
    Option (List (List UInt8)) → Except SszError (List (List UInt8))
  | none => .error error
  | some chunks => .ok chunks

private def listSlices (element : SszType) (wire : ByteArray) :
    Except SszError (List (List UInt8)) :=
  match element.fixedSize? with
  | some width => requireSlices .length (splitFixed width wire.data.toList)
  | none => requireSlices .offset (splitVariableList wire.data.toList)

private def containerSlices (fields : List SszType) (wire : ByteArray) :
    Except SszError (List (List UInt8)) :=
  requireSlices .offset (readMixed (fields.map SszType.fixedSize?) wire.data.toList)

private def decodeStructural (descriptor : SszType) (wire : ByteArray) :
    Except SszError SszValue :=
  match descriptor with
  | .uint _ | .bool | .byteVector _ | .byteList _ | .progressiveByteList =>
    decodeLeaf descriptor wire
  | .list element limit => do
    let chunks ← listSlices element wire
    if chunks.length > limit then
      throw .limit
    else
      return .list (← chunks.mapM fun raw ↦ decodeStructural element (bytesFromList raw))
  | .progressiveList element => do
    let chunks ← listSlices element wire
    return .list (← chunks.mapM fun raw ↦ decodeStructural element (bytesFromList raw))
  | .container fields | .progressiveContainer _ fields => do
    let chunks ← containerSlices fields wire
    let pairs := fields.attach.zip chunks
    return .container (← pairs.mapM fun pair ↦ decodeStructural pair.1.val (bytesFromList pair.2))
termination_by sizeOf descriptor
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have smaller := List.sizeOf_lt_of_mem pair.1.property
      omega

private theorem mapM_except_cons {α β error : Type} (decode : α → Except error β)
    (first : α) (tail : List α) :
    (first :: tail).mapM decode =
      match decode first with
      | .error problem => .error problem
      | .ok value =>
        match tail.mapM decode with
        | .error problem => .error problem
        | .ok values => .ok (value :: values) := by
  rw [List.mapM_cons]
  cases decode first <;> cases tail.mapM decode <;> rfl

private theorem decodeChildren_eq_ok {α β error : Type} (decode : α → Except error β)
    (raw : List α) (values : List β) :
    raw.mapM decode = .ok values ↔
      raw.length = values.length ∧ ∀ pair ∈ raw.zip values, decode pair.1 = .ok pair.2 := by
  induction raw generalizing values with
  | nil => cases values <;> simp [pure, Except.pure]
  | cons first tail ih =>
    rw [mapM_except_cons]
    cases firstResult : decode first with
    | error problem =>
      cases values with
      | nil => simp
      | cons value more => simp [firstResult, List.mem_cons]
    | ok field =>
      cases later : tail.mapM decode with
      | error problem =>
        cases values with
        | nil => simp
        | cons value more =>
          constructor
          · intro failed
            cases failed
          · rintro ⟨length, members⟩
            have conflict := (ih more).mpr ⟨Nat.succ.inj length, fun pair mem ↦
              members pair (List.mem_cons_of_mem _ mem)⟩
            rw [later] at conflict
            cases conflict
      | ok decoded =>
        cases values with
        | nil => simp
        | cons value more =>
          have shape : decoded = more ↔ tail.length = more.length ∧
              ∀ pair ∈ tail.zip more, decode pair.1 = .ok pair.2 := by
            simpa only [later, Except.ok.injEq] using ih more
          simp only [Except.ok.injEq, List.cons.injEq, List.length_cons, Nat.succ.injEq,
            List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, firstResult]
          rw [shape]
          exact ⟨fun ⟨one, count, rest⟩ ↦ ⟨count, one, rest⟩,
            fun ⟨count, one, rest⟩ ↦ ⟨one, count, rest⟩⟩

private def CanonicalListSlices (element : SszType) (wire : ByteArray)
    (sections : List (List UInt8)) : Prop :=
  match element.fixedSize? with
  | some width => 0 < width ∧ sections.flatten = wire.data.toList ∧
      ∀ slice ∈ sections, slice.length = width
  | none => variableListOffsetsFit sections ∧ variableListWire sections = wire.data.toList

private theorem listSlices_eq_ok (element : SszType) (wire : ByteArray)
    (sections : List (List UInt8)) :
    listSlices element wire = .ok sections ↔ CanonicalListSlices element wire sections := by
  cases shape : element.fixedSize? with
  | none =>
    rw [CanonicalListSlices, shape, ← splitVariableList_eq_some]
    simp only [listSlices, shape]
    cases splitVariableList wire.data.toList <;> simp [requireSlices]
  | some width =>
    rw [CanonicalListSlices, shape]
    change listSlices element wire = .ok sections ↔
      0 < width ∧ sections.flatten = wire.data.toList ∧
        ∀ slice ∈ sections, slice.length = width
    rw [← splitFixed_success width wire.data.toList sections]
    simp only [listSlices, shape]
    cases splitFixed width wire.data.toList <;> simp [requireSlices]

private theorem decodeStructural_list_success (element : SszType) (limit : Nat) (wire : ByteArray)
    (values : List SszValue) :
    decodeStructural (.list element limit) wire = .ok (.list values) ↔
      values.length ≤ limit ∧ ∃ sections,
        CanonicalListSlices element wire sections ∧ sections.length = values.length ∧
          ∀ pair ∈ sections.zip values,
            decodeStructural element (bytesFromList pair.1) = .ok pair.2 := by
  rw [decodeStructural]
  cases sliced : listSlices element wire with
  | error problem =>
    constructor
    · simp [bind, Except.bind]
    · rintro ⟨_, sections, support, _, _⟩
      have impossible := (listSlices_eq_ok element wire sections).mpr support
      simp [sliced] at impossible
  | ok sections =>
    have support := (listSlices_eq_ok element wire sections).mp sliced
    have unique (actual : List (List UInt8)) (seen : CanonicalListSlices element wire actual) :
        actual = sections := by
      have same := (listSlices_eq_ok element wire actual).mpr seen
      exact Except.ok.inj (same.symm.trans sliced)
    simp only [bind, Except.bind]
    by_cases tooMany : limit < sections.length
    · rw [ite_eq_left tooMany]
      constructor
      · intro failed
        cases failed
      · rintro ⟨size, actual, observed, count, _⟩
        have hSame := unique actual observed
        subst actual
        omega
    · rw [ite_eq_right tooMany]
      cases children : sections.mapM (fun raw ↦ decodeStructural element (bytesFromList raw)) with
      | error problem =>
        constructor
        · intro failed
          cases failed
        · rintro ⟨_, actual, observed, count, accepted⟩
          have hSame := unique actual observed
          subst actual
          have impossible :=
            (decodeChildren_eq_ok (fun raw ↦ decodeStructural element (bytesFromList raw))
              sections values).mpr ⟨count, accepted⟩
          simp [children] at impossible
      | ok decoded =>
        change Except.ok (ε := SszError) (SszValue.list decoded) = .ok (.list values) ↔ _
        constructor
        · intro observed
          have same := SszValue.list.inj (Except.ok.inj observed)
          subst decoded
          obtain ⟨count, valid⟩ := (decodeChildren_eq_ok _ _ _).mp children
          exact ⟨by omega, sections, support, count, valid⟩
        · rintro ⟨_, actual, observed, count, accepted⟩
          have hSame := unique actual observed
          subst actual
          have same :=
            (decodeChildren_eq_ok (fun raw ↦ decodeStructural element (bytesFromList raw))
              sections values).mpr ⟨count, accepted⟩
          rw [children] at same
          rw [Except.ok.inj same]

private theorem decodeStructural_progressiveList_success (element : SszType) (wire : ByteArray)
    (values : List SszValue) :
    decodeStructural (.progressiveList element) wire = .ok (.list values) ↔
      ∃ sections, CanonicalListSlices element wire sections ∧ sections.length = values.length ∧
        ∀ pair ∈ sections.zip values,
          decodeStructural element (bytesFromList pair.1) = .ok pair.2 := by
  rw [decodeStructural]
  cases sliced : listSlices element wire with
  | error problem =>
    constructor
    · simp [bind, Except.bind]
    · rintro ⟨sections, support, _, _⟩
      have impossible := (listSlices_eq_ok element wire sections).mpr support
      simp [sliced] at impossible
  | ok sections =>
    have support := (listSlices_eq_ok element wire sections).mp sliced
    have unique (actual : List (List UInt8)) (seen : CanonicalListSlices element wire actual) :
        actual = sections := by
      have same := (listSlices_eq_ok element wire actual).mpr seen
      exact Except.ok.inj (same.symm.trans sliced)
    simp only [bind, Except.bind]
    cases children : sections.mapM (fun raw ↦ decodeStructural element (bytesFromList raw)) with
    | error problem =>
      constructor
      · intro failed
        cases failed
      · rintro ⟨actual, observed, count, accepted⟩
        have hSame := unique actual observed
        subst actual
        have impossible :=
          (decodeChildren_eq_ok (fun raw ↦ decodeStructural element (bytesFromList raw))
            sections values).mpr ⟨count, accepted⟩
        rw [children] at impossible
        cases impossible
    | ok decoded =>
      change Except.ok (ε := SszError) (SszValue.list decoded) = .ok (.list values) ↔ _
      constructor
      · intro observed
        have same := SszValue.list.inj (Except.ok.inj observed)
        subst decoded
        obtain ⟨count, valid⟩ := (decodeChildren_eq_ok _ _ _).mp children
        exact ⟨sections, support, count, valid⟩
      · rintro ⟨actual, observed, count, accepted⟩
        have hSame := unique actual observed
        subst actual
        have same := (decodeChildren_eq_ok (fun raw ↦ decodeStructural element (bytesFromList raw))
          sections values).mpr ⟨count, accepted⟩
        rw [children] at same
        rw [Except.ok.inj same]

private theorem containerSlices_eq_ok (fields : List SszType) (wire : ByteArray)
    (sections : List (List UInt8)) :
    containerSlices fields wire = .ok sections ↔
      readMixed (fields.map SszType.fixedSize?) wire.data.toList =
        some sections := by
  unfold containerSlices
  cases readMixed (fields.map SszType.fixedSize?) wire.data.toList <;> simp [requireSlices]

private def decodeContainerFields (fields : List SszType) (chunks : List (List UInt8)) :
    Except SszError (List SszValue) :=
  (fields.attach.zip chunks).mapM fun pair ↦ decodeStructural pair.1.val (bytesFromList pair.2)

private theorem decodeStructural_container_action (descriptor : SszType) (fields : List SszType)
    (wire : ByteArray)
    (kind : descriptor = .container fields ∨
      ∃ mask, descriptor = .progressiveContainer mask fields) :
    decodeStructural descriptor wire = (do
      let chunks ← containerSlices fields wire
      return .container (← decodeContainerFields fields chunks)) := by
  rcases kind with h | ⟨mask, h⟩ <;> subst descriptor <;> rw [decodeStructural] <;> rfl

private theorem decodeStructural_container_success (descriptor : SszType) (fields : List SszType)
    (wire : ByteArray) (values : List SszValue)
    (kind : descriptor = .container fields ∨
      ∃ mask, descriptor = .progressiveContainer mask fields) :
    decodeStructural descriptor wire = .ok (.container values) ↔
      ∃ sections, readMixed (fields.map SszType.fixedSize?) wire.data.toList = some sections ∧
        (fields.attach.zip sections).length = values.length ∧
          ∀ pair ∈ (fields.attach.zip sections).zip values,
            decodeStructural pair.1.1.val (bytesFromList pair.1.2) = .ok pair.2 := by
  rw [decodeStructural_container_action descriptor fields wire kind]
  cases sliced : containerSlices fields wire with
  | error problem =>
    constructor
    · simp [bind, Except.bind]
    · rintro ⟨sections, support, _, _⟩
      have impossible := (containerSlices_eq_ok fields wire sections).mpr support
      simp [sliced] at impossible
  | ok sections =>
    have support := (containerSlices_eq_ok fields wire sections).mp sliced
    have unique (actual : List (List UInt8))
        (seen : readMixed (fields.map SszType.fixedSize?) wire.data.toList = some actual) :
        actual = sections := by
      exact Option.some.inj (seen.symm.trans support)
    simp only [bind, Except.bind]
    let read : { x // x ∈ fields } × List UInt8 → Except SszError SszValue :=
      fun pair ↦ decodeStructural pair.1.val (bytesFromList pair.2)
    have relation (result : List SszValue) :
        decodeContainerFields fields sections = .ok result ↔
          (fields.attach.zip sections).length = result.length ∧
          ∀ pair ∈ (fields.attach.zip sections).zip result, read pair.1 = .ok pair.2 :=
      decodeChildren_eq_ok read _ _
    cases children : decodeContainerFields fields sections with
    | error problem =>
      constructor
      · intro failed
        cases failed
      · rintro ⟨actual, observed, count, accepted⟩
        have hSame := unique actual observed
        subst actual
        have impossible := (relation values).mpr ⟨count, accepted⟩
        rw [children] at impossible
        cases impossible
    | ok decoded =>
      change Except.ok (ε := SszError) (SszValue.container decoded) = .ok (.container values) ↔ _
      constructor
      · intro observed
        have same := SszValue.container.inj (Except.ok.inj observed)
        subst decoded
        obtain ⟨count, valid⟩ := (relation values).mp children
        exact ⟨sections, support, count, valid⟩
      · rintro ⟨actual, observed, count, accepted⟩
        have hSame := unique actual observed
        subst actual
        have same := (relation values).mpr ⟨count, accepted⟩
        rw [children] at same
        rw [Except.ok.inj same]

private def leafKind : SszType → SszValue → Prop
  | .uint _, .uint _ | .bool, .bool _ | .byteVector _, .bytes _ |
    .byteList _, .bytes _ | .progressiveByteList, .bytes _ => True
  | _, _ => False

private theorem decodeLeaf_hasKind (descriptor : SszType) (wire : ByteArray) (value : SszValue)
    (observed : decodeLeaf descriptor wire = .ok value) : leafKind descriptor value := by
  cases descriptor <;> cases value <;> try exact True.intro
  all_goals simp only [decodeLeaf] at observed
  all_goals repeat (first | contradiction | cases observed | split at observed)

private theorem serializableLeaf_hasKind (descriptor : SszType) (value : SszValue)
    (leaf : isLeaf descriptor) (certified : Ssz.Serializable descriptor value) :
    leafKind descriptor value := by
  cases descriptor <;> cases value <;> try exact True.intro
  all_goals first | exact False.elim leaf | exact (Ssz.serializable_iff _ _).mp certified

private theorem decodeLeaf_eq_ok_iff (descriptor : SszType) (wire : ByteArray) (value : SszValue)
    (leaf : isLeaf descriptor) :
    decodeLeaf descriptor wire = .ok value ↔
      ∃ h : Ssz.Serializable descriptor value,
        Ssz.CountRecoverable descriptor value ∧ Ssz.encode descriptor value h = wire := by
  constructor
  · intro observed
    have matching := decodeLeaf_hasKind descriptor wire value observed
    cases descriptor <;> cases value <;> first
      | exact False.elim matching
      | exact (uint_leaf_success _ _ _).mp observed
      | exact (bool_leaf_success _ _).mp observed
      | exact (byte_vector_leaf_success _ _ _).mp observed
      | exact (byte_list_leaf_success _ _ _).mp observed
      | exact (progressive_byte_list_leaf_success _ _).mp observed
  · rintro ⟨certified, count, bytes⟩
    have matching := serializableLeaf_hasKind descriptor value leaf certified
    cases descriptor <;> cases value <;> first
      | exact False.elim matching
      | exact (uint_leaf_success _ _ _).mpr ⟨certified, count, bytes⟩
      | exact (bool_leaf_success _ _).mpr ⟨certified, count, bytes⟩
      | exact (byte_vector_leaf_success _ _ _).mpr ⟨certified, count, bytes⟩
      | exact (byte_list_leaf_success _ _ _).mpr ⟨certified, count, bytes⟩
      | exact (progressive_byte_list_leaf_success _ _).mpr ⟨certified, count, bytes⟩

private theorem variable_progressive_list_encode_wire (elem : SszType)
    (elementVariable : elem.fixedSize? = none)
    (values : List SszValue) (encoded : List ByteArray)
    (serial : Ssz.Serializable (.progressiveList elem) (.list values))
    (count : values.length = encoded.length)
    (parts : ∀ part ∈ (values.map (fun value ↦ (elem, value))).zip encoded,
      ∀ certificate : Ssz.Serializable part.1.1 part.1.2,
        Ssz.encode part.1.1 part.1.2 certificate = part.2) :
    (Ssz.encode (.progressiveList elem) (.list values) serial).data.toList =
      variableListWire (encoded.map (fun data ↦ data.data.toList)) := by
  have observed := Ssz.encode_eq (.progressiveList elem) (.list values) serial
  have measured := observed encoded ⟨by simpa only [List.length_map] using count, parts⟩
  let base := (((values.map (fun v ↦ (elem, v))).map (fun q ↦ q.1.fixedSize?.getD 4)).sum)
  let fold := ((values.map (fun v ↦ (elem, v))).zip encoded).foldl codecLayoutStep (base, [], [])
  change (Ssz.encode (.progressiveList elem) (.list values) serial).data.toList =
    fold.2.1 ++ fold.2.2 at measured
  have folded := variable_layout_zip elem elementVariable values encoded count (base, [], [])
  change fold = encoded.foldl appendVariable (base, [], []) at folded
  obtain ⟨header, body⟩ := variable_layout_fold encoded base [] []
  have start : base = (encoded.map (fun data ↦ data.data.toList)).length * 4 := by
    change (((values.map (fun v ↦ (elem, v))).map (fun q ↦ q.1.fixedSize?.getD 4)).sum) = _
    rw [variable_head_length elem elementVariable values, count, List.length_map]
  rw [measured, folded, header, body, List.nil_append, List.nil_append, start]
  rfl

private def appendFixed (layout : LayoutState) (data : ByteArray) : LayoutState :=
  (layout.1, layout.2.1 ++ data.data.toList, layout.2.2)

private theorem fixed_fold (bytes : List ByteArray) (base : Nat) (head body : List UInt8) :
    bytes.foldl appendFixed (base, head, body) =
      (base, head ++ (bytes.map (fun data ↦ data.data.toList)).flatten, body) := by
  induction bytes generalizing head with
  | nil => simp
  | cons first tail ih =>
    rw [List.foldl_cons]
    change tail.foldl appendFixed (base, head ++ first.data.toList, body) = _
    rw [ih]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]

private theorem fixed_layout_zip (elem : SszType) (width : Nat)
    (fixed : elem.fixedSize? = some width)
    (values : List SszValue) (bytes : List ByteArray) (count : values.length = bytes.length)
    (state : LayoutState) :
    (((values.map (fun value ↦ (elem, value))).zip bytes).foldl codecLayoutStep state) =
      bytes.foldl appendFixed state := by
  induction values generalizing bytes state with
  | nil =>
    have empty : bytes = [] := List.length_eq_zero_iff.mp count.symm
    subst bytes
    rfl
  | cons first tail ih =>
    cases bytes with
    | nil => simp at count
    | cons data suffix =>
      have tailCount : tail.length = suffix.length := Nat.succ.inj count
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, codecLayoutStep, fixed,
        appendFixed]
      exact ih suffix tailCount _

private theorem fixed_list_encode_wire (descriptor : SszType) (elem : SszType) (width : Nat)
    (kind : (∃ limit, descriptor = .list elem limit) ∨ descriptor = .progressiveList elem)
    (fixed : elem.fixedSize? = some width) (values : List SszValue) (encoded : List ByteArray)
    (serial : Ssz.Serializable descriptor (.list values)) (count : values.length = encoded.length)
    (parts : ∀ part ∈ (values.map (fun value ↦ (elem, value))).zip encoded,
      ∀ certificate : Ssz.Serializable part.1.1 part.1.2,
        Ssz.encode part.1.1 part.1.2 certificate = part.2) :
    (Ssz.encode descriptor (.list values) serial).data.toList =
      (encoded.map (fun data ↦ data.data.toList)).flatten := by
  let pairs := values.map (fun value ↦ (elem, value))
  let base := (pairs.map (fun q ↦ q.1.fixedSize?.getD 4)).sum
  let fold := (pairs.zip encoded).foldl codecLayoutStep (base, [], [])
  have exactWire :
      (Ssz.encode descriptor (.list values) serial).data.toList = fold.2.1 ++ fold.2.2 := by
    have length : pairs.length = encoded.length := by
      simpa only [pairs, List.length_map] using count
    rcases kind with ⟨limit, schema⟩ | schema
    · subst descriptor
      exact Ssz.encode_eq (.list elem limit) (.list values) serial encoded ⟨length, parts⟩
    · subst descriptor
      exact Ssz.encode_eq (.progressiveList elem) (.list values) serial encoded ⟨length, parts⟩
  have observed : fold = encoded.foldl appendFixed (base, [], []) :=
    fixed_layout_zip elem width fixed values encoded count (base, [], [])
  rw [exactWire, observed, fixed_fold]
  simp

private abbrev WirePart := (SszType × SszValue) × ByteArray

private def mixedPlan (base : Nat) : List WirePart → List HeadField × List (List UInt8)
  | [] => ([], [])
  | part :: rest =>
    match part.1.1.fixedSize? with
    | some _ =>
      let plan := mixedPlan base rest
      (.fixed part.2.data.toList :: plan.1, plan.2)
    | none =>
      let plan := mixedPlan (base + part.2.size) rest
      (.offset base :: plan.1, part.2.data.toList :: plan.2)

private theorem mixedPlan_fold (base : Nat) (parts : List WirePart) (head body : List UInt8) :
    let plan := mixedPlan base parts
    let folded := parts.foldl codecLayoutStep (base, head, body)
    folded.2.1 = head ++ encodeHead plan.1 ∧ folded.2.2 = body ++ plan.2.flatten := by
  induction parts generalizing base head body with
  | nil => simp [mixedPlan, encodeHead]
  | cons first tail ih =>
    cases check : first.1.1.fixedSize? with
    | some width =>
      simp only [List.foldl_cons, codecLayoutStep, check, mixedPlan, encodeHead, List.flatMap_cons,
        encodeHeadField, ← List.append_assoc]
      exact ih base (head ++ first.2.data.toList) body
    | none =>
      simp only [List.foldl_cons, codecLayoutStep, check, mixedPlan, encodeHead, List.flatMap_cons,
        encodeHeadField, List.flatten_cons, ← List.append_assoc]
      exact ih (base + first.2.size) (head ++ digits 4 base) (body ++ first.2.data.toList)

private theorem mixedPlan_valid (base : Nat) (parts : List WirePart)
    (fixedSizes : ∀ part ∈ parts, ∀ width, part.1.1.fixedSize? = some width → part.2.size = width)
    (offsetsFit : ∀ offset ∈ observedOffsets (mixedPlan base parts).1, offset < 256 ^ 4) :
    let plan := mixedPlan base parts
    HeadShape (parts.map (fun q ↦ q.1.1.fixedSize?)) plan.1 ∧
      FilledHead plan.1 plan.2 (parts.map (fun q ↦ q.2.data.toList)) ∧
      observedOffsets plan.1 = startsFrom base plan.2 := by
  induction parts generalizing base with
  | nil => exact ⟨.nil, .nil, rfl⟩
  | cons first tail ih =>
    have laterFixed :
        ∀ part ∈ tail, ∀ width, part.1.1.fixedSize? = some width → part.2.size = width :=
      fun part member ↦ fixedSizes part (List.mem_cons_of_mem _ member)
    cases check : first.1.1.fixedSize? with
    | some width =>
      have laterFits : ∀ offset ∈ observedOffsets (mixedPlan base tail).1, offset < 256 ^ 4 := by
        simpa [mixedPlan, check, observedOffsets] using offsetsFit
      obtain ⟨headShape, fill, starts⟩ := ih base laterFixed laterFits
      have firstWidth : first.2.data.toList.length = width :=
        fixedSizes first List.mem_cons_self width check
      simp only [List.map_cons, mixedPlan, check]
      exact ⟨.fixed firstWidth headShape, .fixed fill, starts⟩
    | none =>
      have emitted : observedOffsets (mixedPlan base (first :: tail)).1 =
          base :: observedOffsets (mixedPlan (base + first.2.size) tail).1 := by
        simp [mixedPlan, check, observedOffsets]
      rw [emitted] at offsetsFit
      have firstFits := offsetsFit base List.mem_cons_self
      have laterFits : ∀ offset ∈ observedOffsets (mixedPlan (base + first.2.size) tail).1,
          offset < 256 ^ 4 := fun offset member ↦ offsetsFit offset (List.mem_cons_of_mem _ member)
      obtain ⟨headShape, fill, starts⟩ := ih (base + first.2.size) laterFixed laterFits
      simp only [List.map_cons, mixedPlan, check]
      refine ⟨.offset firstFits headShape, .offset fill, ?_⟩
      change base :: observedOffsets (mixedPlan (base + first.2.size) tail).1 =
        base :: startsFrom (base + first.2.data.toList.length)
          (mixedPlan (base + first.2.size) tail).2
      exact congrArg (List.cons base) starts

private theorem zip_map_first {α β γ : Type} (f : α → γ) (left : List α) (right : List β)
    (size : left.length = right.length) :
    (List.zip left right).map (fun pair ↦ f pair.1) = left.map f := by
  induction left generalizing right with
  | nil => rfl
  | cons head tail ih =>
    cases right with
    | nil => simp at size
    | cons first rest =>
      simp only [List.zip_cons_cons, List.map_cons, ih _ (Nat.succ.inj size)]

private theorem zip_map_second {α β γ : Type} (f : β → γ) (left : List α) (right : List β)
    (size : left.length = right.length) :
    (List.zip left right).map (fun pair ↦ f pair.2) = right.map f := by
  induction right generalizing left with
  | nil => simp
  | cons first rest ih =>
    cases left with
    | nil => simp at size
    | cons head tail =>
      simp only [List.zip_cons_cons, List.map_cons, ih _ (Nat.succ.inj size)]

private theorem container_encode_slices (descriptor : SszType) (fields : List SszType)
    (values : List SszValue) (encoded : List ByteArray)
    (kind : descriptor = .container fields ∨
      ∃ mask, descriptor = .progressiveContainer mask fields)
    (serial : Ssz.Serializable descriptor (.container values))
    (fieldCount : fields.length = values.length) (encodedCount : values.length = encoded.length)
    (parts : ∀ part ∈ (fields.zip values).zip encoded,
      ∀ certificate : Ssz.Serializable part.1.1 part.1.2,
        Ssz.encode part.1.1 part.1.2 certificate = part.2)
    (fixedSizes : ∀ part ∈ (fields.zip values).zip encoded,
      ∀ width, part.1.1.fixedSize? = some width → part.2.size = width)
    (offsetsFit : ∀ offset ∈ observedOffsets
      (mixedPlan ((fields.map (fun ty ↦ fieldWidth ty.fixedSize?)).sum)
        ((fields.zip values).zip encoded)).1,
      offset < 256 ^ 4) :
    readMixed (fields.map SszType.fixedSize?)
        (Ssz.encode descriptor (.container values) serial).data.toList =
      some (encoded.map (fun data ↦ data.data.toList)) := by
  let pairs := fields.zip values
  have count : pairs.length = encoded.length := by
    change (fields.zip values).length = encoded.length
    rw [List.length_zip, fieldCount, Nat.min_self, encodedCount]
  let base := (fields.map (fun ty ↦ fieldWidth ty.fixedSize?)).sum
  let measured : LayoutState := (pairs.zip encoded).foldl codecLayoutStep (base, [], [])
  have baseEq : (pairs.map (fun q ↦ q.1.fixedSize?.getD 4)).sum = base := by
    exact congrArg List.sum
      (zip_map_first (fun ty : SszType ↦ fieldWidth ty.fixedSize?) fields values fieldCount)
  have wire : (Ssz.encode descriptor (.container values) serial).data.toList =
      measured.2.1 ++ measured.2.2 := by
    rcases kind with h | ⟨mask, h⟩
    · subst descriptor
      have exactOwner :=
        Ssz.encode_eq (.container fields) (.container values) serial encoded ⟨count, parts⟩
      change (Ssz.encode (.container fields) (.container values) serial).data.toList =
        (((pairs.zip encoded).foldl codecLayoutStep
          ((pairs.map (fun q ↦ q.1.fixedSize?.getD 4)).sum, [], [])).2.1) ++
          (((pairs.zip encoded).foldl codecLayoutStep
            ((pairs.map (fun q ↦ q.1.fixedSize?.getD 4)).sum, [], [])).2.2) at exactOwner
      rwa [baseEq] at exactOwner
    · subst descriptor
      have exactOwner :=
        Ssz.encode_eq (.progressiveContainer mask fields) (.container values) serial
          encoded ⟨count, parts⟩
      change (Ssz.encode (.progressiveContainer mask fields) (.container values)
          serial).data.toList =
        (((pairs.zip encoded).foldl codecLayoutStep
          ((pairs.map (fun q ↦ q.1.fixedSize?.getD 4)).sum, [], [])).2.1) ++
          (((pairs.zip encoded).foldl codecLayoutStep
            ((pairs.map (fun q ↦ q.1.fixedSize?.getD 4)).sum, [], [])).2.2) at exactOwner
      rwa [baseEq] at exactOwner
  let plan := mixedPlan base (pairs.zip encoded)
  obtain ⟨head, body⟩ := mixedPlan_fold base (pairs.zip encoded) [] []
  obtain ⟨shape, filled, offsets⟩ := mixedPlan_valid base (pairs.zip encoded) fixedSizes offsetsFit
  have schema :
      ((pairs.zip encoded).map (fun q ↦ q.1.1.fixedSize?)) = fields.map SszType.fixedSize? := by
    rw [zip_map_first (fun q : SszType × SszValue ↦ q.1.fixedSize?) pairs encoded count]
    exact zip_map_first SszType.fixedSize? fields values fieldCount
  have valuesWire : ((pairs.zip encoded).map (fun q ↦ q.2.data.toList)) =
      encoded.map (fun data ↦ data.data.toList) :=
    zip_map_second (fun data : ByteArray ↦ data.data.toList) pairs encoded count
  rw [schema] at shape
  rw [valuesWire] at filled
  apply (readMixed_eq_some _ _ _).mpr
  refine ⟨plan.1, plan.2, shape, filled, ?_, ?_⟩
  · have size : (List.map fieldWidth (List.map SszType.fixedSize? fields)).sum = base := by
      simp [base, List.map_map, Function.comp_def]
    rwa [size]
  · symm
    rw [wire]
    change measured.2.1 = [] ++ encodeHead plan.1 at head
    change measured.2.2 = [] ++ plan.2.flatten at body
    rw [head, body, List.nil_append, List.nil_append]

private theorem mixedPlan_starts_fold (base : Nat) (parts : List WirePart) (previous : List Nat) :
    (parts.foldl (fun (state : Nat × List Nat) part ↦
      match part.1.1.fixedSize? with
      | some _ => state
      | none => (state.1 + part.2.size, state.2 ++ [state.1])) (base, previous)).2 =
      previous ++ observedOffsets (mixedPlan base parts).1 := by
  induction parts generalizing base previous with
  | nil => simp [mixedPlan, observedOffsets]
  | cons first tail ih =>
    cases check : first.1.1.fixedSize? with
    | some width =>
      simp only [List.foldl_cons, check, mixedPlan, observedOffsets, List.filterMap_cons_none]
      exact ih base previous
    | none =>
      simp only [List.foldl_cons, check, mixedPlan]
      rw [ih (base + first.2.size) (previous ++ [base])]
      simp [List.append_assoc, observedOffsets]

private theorem rawStarts_mixedPlan (pairs : List (SszType × SszValue)) (bodies : List ByteArray) :
    starts pairs (bodies.map ByteArray.size) =
      observedOffsets (mixedPlan (headSize pairs) (pairs.zip bodies)).1 := by
  rw [starts, List.zip_map_right, List.foldl_map]
  have observed := mixedPlan_starts_fold (headSize pairs) (pairs.zip bodies) []
  simp only [Prod.map, id_eq]
  simpa only [List.nil_append] using observed

private theorem fitted_mixedPlan (pairs : List (SszType × SszValue)) (bodies : List ByteArray)
    (supported : ∀ p ∈ pairs, Ssz.Serializable p.1 p.2)
    (certified : Certificate Ssz.encode pairs bodies) :
    fits pairs ↔
      ∀ off ∈ observedOffsets (mixedPlan (headSize pairs) (pairs.zip bodies)).1,
        off < 256 ^ 4 := by
  rw [fits, ← certifiedChildStarts _ _ supported certified, rawStarts_mixedPlan]

private def wireOwns (descriptor : SszType) (value : SszValue) (bytes : ByteArray) : Prop :=
  ∃ h : Ssz.Serializable descriptor value,
    Ssz.CountRecoverable descriptor value ∧ Ssz.encode descriptor value h = bytes

private theorem homogeneous_child_certificate (elem : SszType) (slices : List (List UInt8))
    (values : List SszValue) (count : slices.length = values.length)
    (witnesses : ∀ q ∈ slices.zip values, wireOwns elem q.2 (bytesFromList q.1)) :
    (∀ value ∈ values, Ssz.Serializable elem value) ∧
      (∀ value ∈ values, Ssz.CountRecoverable elem value) ∧
      Certificate Ssz.encode (values.map (fun v ↦ (elem, v))) (slices.map bytesFromList) := by
  induction values generalizing slices with
  | nil =>
    have empty : slices = [] := List.length_eq_zero_iff.mp count
    subst slices
    simp [Certificate]
  | cons first tail ih =>
    cases slices with
    | nil => simp at count
    | cons raw suffix =>
      obtain ⟨headSupported, headCount, headWire⟩ :=
        witnesses (raw, first) List.mem_cons_self
      have later : ∀ q ∈ suffix.zip tail, wireOwns elem q.2 (bytesFromList q.1) :=
        fun q atTail ↦ witnesses q (List.mem_cons_of_mem _ atTail)
      obtain ⟨supported, recovered, length, encoded⟩ := ih suffix (Nat.succ.inj count) later
      refine ⟨?_, ?_, ?_⟩
      · intro value member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact headSupported
        · exact supported value inTail
      · intro value member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact headCount
        · exact recovered value inTail
      · simp only [Certificate, List.map_cons, List.length_cons, Nat.succ.injEq,
          List.zip_cons_cons]
        refine ⟨length, ?_⟩
        intro q member proof
        rcases List.mem_cons.mp member with rfl | inTail
        · exact headWire
        · exact encoded q inTail proof

private theorem homogeneous_fixed_plan_offsets (elem : SszType) (width : Nat)
    (fixed : elem.fixedSize? = some width) (base : Nat) (values : List SszValue)
    (bodies : List ByteArray) :
    observedOffsets (mixedPlan base ((values.map (fun v ↦ (elem, v))).zip bodies)).1 = [] := by
  induction values generalizing bodies with
  | nil => rfl
  | cons first tail ih =>
    cases bodies with
    | nil => rfl
    | cons bytes suffix =>
      have step :
          (mixedPlan base (((first :: tail).map (fun v ↦ (elem, v))).zip (bytes :: suffix))).1 =
            .fixed bytes.data.toList ::
              (mixedPlan base ((tail.map (fun v ↦ (elem, v))).zip suffix)).1 := by
        simp only [List.map_cons, List.zip_cons_cons, mixedPlan, fixed]
      rw [step]
      exact ih suffix

private theorem homogeneous_variable_plan (elem : SszType)
    (variableElement : elem.fixedSize? = none)
    (base : Nat) (values : List SszValue) (bodies : List ByteArray)
    (count : values.length = bodies.length) :
    let plan := mixedPlan base ((values.map (fun v ↦ (elem, v))).zip bodies)
    plan.2 = bodies.map (fun data ↦ data.data.toList) ∧
      observedOffsets plan.1 = startsFrom base (bodies.map (fun data ↦ data.data.toList)) := by
  induction values generalizing bodies base with
  | nil =>
    have empty : bodies = [] := List.length_eq_zero_iff.mp count.symm
    subst bodies
    exact ⟨rfl, rfl⟩
  | cons first tail ih =>
    cases bodies with
    | nil => simp at count
    | cons data suffix =>
      obtain ⟨chunks, offsets⟩ := ih (base + data.size) suffix (Nat.succ.inj count)
      simp only [List.map_cons, List.zip_cons_cons, mixedPlan, variableElement]
      refine ⟨congrArg (List.cons data.data.toList) chunks, ?_⟩
      change base :: observedOffsets
          (mixedPlan (base + data.size) ((tail.map (fun v ↦ (elem, v))).zip suffix)).1 =
        base :: startsFrom (base + data.data.toList.length)
          (suffix.map (fun data ↦ data.data.toList))
      exact congrArg (List.cons base) offsets

private theorem homogeneous_list_wire_sound (descriptor elem : SszType)
    (wire : ByteArray) (sections : List (List UInt8)) (values : List SszValue)
    (kind : (∃ limit, descriptor = .list elem limit ∧ values.length ≤ limit) ∨
      descriptor = .progressiveList elem)
    (frame : CanonicalListSlices elem wire sections) (count : sections.length = values.length)
    (children : ∀ q ∈ sections.zip values, wireOwns elem q.2 (bytesFromList q.1)) :
    wireOwns descriptor (.list values) wire := by
  let pairs := values.map (fun v ↦ (elem, v))
  let bodies := sections.map bytesFromList
  have bodyLists : (bodies.map (fun data ↦ data.data.toList)) = sections := by
    simp [bodies, bytesFromList, List.map_map, Function.comp_def]
  obtain ⟨supported, recovered, certificate⟩ :=
    homogeneous_child_certificate elem sections values count children
  have supportPairs : ∀ p ∈ pairs, Ssz.Serializable p.1 p.2 := by
    intro p member
    obtain ⟨value, actual, rfl⟩ := List.mem_map.mp member
    exact supported value actual
  have bodyCount : values.length = bodies.length := by simpa [bodies] using count.symm
  have listFits : fits pairs := by
    apply (fitted_mixedPlan pairs bodies supportPairs certificate).mpr
    cases kindWidth : elem.fixedSize? with
    | some width =>
      rw [homogeneous_fixed_plan_offsets elem width kindWidth (headSize pairs) values bodies]
      simp
    | none =>
      have logicalFit : variableListOffsetsFit sections := by
        exact (show variableListOffsetsFit sections ∧
            variableListWire sections = wire.data.toList from by
          simpa only [CanonicalListSlices, kindWidth] using frame).1
      have step :=
        (homogeneous_variable_plan elem kindWidth (headSize pairs) values bodies bodyCount).2
      have base : headSize pairs = sections.length * 4 := by
        change (((values.map (fun v ↦ (elem, v))).map (fun q ↦ q.1.fixedSize?.getD 4)).sum) = _
        rw [variable_head_length elem kindWidth values, count]
      rw [step, base, bodyLists]
      exact logicalFit
  have checked : Ssz.Serializable descriptor (.list values) := by
    rcases kind with ⟨limit, schema, within⟩ | schema
    · subst descriptor
      exact ⟨within, (serializableValues_iff _ _).mpr supported, listFits⟩
    · subst descriptor
      exact ⟨(serializableValues_iff _ _).mpr supported, listFits⟩
  have widthPositive : elem.fixedSize? ≠ some 0 := by
    intro impossible
    have no : 0 < (0 : Nat) := (show 0 < (0 : Nat) ∧ sections.flatten = wire.data.toList ∧
        ∀ raw ∈ sections, raw.length = 0 from by
          simpa only [CanonicalListSlices, impossible] using frame).1
    omega
  have recoverable : Ssz.CountRecoverable descriptor (.list values) := by
    rcases kind with ⟨limit, schema, within⟩ | schema
    · subst descriptor
      exact (Ssz.countRecoverable_iff _ _).mpr ⟨widthPositive, recovered⟩
    · subst descriptor
      exact (Ssz.countRecoverable_iff _ _).mpr ⟨widthPositive, recovered⟩
  have bytesExact : Ssz.encode descriptor (.list values) checked = wire := by
    apply bytes_ext
    cases kindWidth : elem.fixedSize? with
    | some width =>
      have listKind :
          (∃ limit, descriptor = .list elem limit) ∨ descriptor = .progressiveList elem := by
        rcases kind with ⟨limit, schema, within⟩ | schema
        · exact .inl ⟨limit, schema⟩
        · exact .inr schema
      rw [fixed_list_encode_wire descriptor elem width listKind kindWidth values bodies checked
          bodyCount certificate.2,
        bodyLists]
      exact (show 0 < width ∧ sections.flatten = wire.data.toList ∧
        ∀ raw ∈ sections, raw.length = width from by
          simpa only [CanonicalListSlices, kindWidth] using frame).2.1
    | none =>
      have wireExact : variableListWire sections = wire.data.toList := (show
        variableListOffsetsFit sections ∧ variableListWire sections = wire.data.toList from by
          simpa only [CanonicalListSlices, kindWidth] using frame).2
      rcases kind with ⟨limit, schema, within⟩ | schema
      · subst descriptor
        rw [variable_list_encode_wire elem kindWidth limit values bodies checked bodyCount
            certificate.2,
          bodyLists, wireExact]
      · subst descriptor
        rw [variable_progressive_list_encode_wire elem kindWidth values bodies checked bodyCount
            certificate.2,
          bodyLists, wireExact]
  exact ⟨checked, recoverable, bytesExact⟩

private theorem homogeneous_child_wires (elem : SszType) (values : List SszValue)
    (bodies : List ByteArray) (supported : ∀ value ∈ values, Ssz.Serializable elem value)
    (recovered : ∀ value ∈ values, Ssz.CountRecoverable elem value)
    (certified : Certificate Ssz.encode (values.map (fun v ↦ (elem, v))) bodies) :
    ∀ q ∈ (bodies.map (fun b ↦ b.data.toList)).zip values,
      wireOwns elem q.2 (bytesFromList q.1) := by
  induction values generalizing bodies with
  | nil => simp
  | cons first tail ih =>
    cases bodies with
    | nil => simp [Certificate] at certified
    | cons body suffix =>
      intro q reached
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at reached
      rcases reached with rfl | inTail
      · have scope := supported first List.mem_cons_self
        have count := recovered first List.mem_cons_self
        have wire := certified.2 ((elem, first), body) List.mem_cons_self scope
        have exactArray : body = bytesFromList body.data.toList :=
          bytes_ext (by simp [bytesFromList])
        exact ⟨scope, count, wire.trans exactArray⟩
      · have same := certified.1
        simp only [List.map_cons, List.length_map, List.length_cons] at same
        have length := Nat.succ.inj same
        have tailCertificate : Certificate Ssz.encode (tail.map (fun v ↦ (elem, v))) suffix :=
          ⟨by simpa only [List.length_map] using length,
            fun p mem h ↦ certified.2 p (List.mem_cons_of_mem _ mem) h⟩
        exact ih suffix (fun v mem ↦ supported v (List.mem_cons_of_mem _ mem))
          (fun v mem ↦ recovered v (List.mem_cons_of_mem _ mem)) tailCertificate q inTail

private theorem homogeneous_list_wire_complete (descriptor elem : SszType)
    (wire : ByteArray) (values : List SszValue)
    (kind : (∃ limit, descriptor = .list elem limit) ∨ descriptor = .progressiveList elem)
    (owned : wireOwns descriptor (.list values) wire) :
    ∃ sections, CanonicalListSlices elem wire sections ∧ sections.length = values.length ∧
      ∀ q ∈ sections.zip values, wireOwns elem q.2 (bytesFromList q.1) := by
  obtain ⟨checked, countRecovered, wireEquals⟩ := owned
  let pairs := values.map (fun v ↦ (elem, v))
  have supportedAndFits : (∀ value ∈ values, Ssz.Serializable elem value) ∧ fits pairs := by
    rcases kind with ⟨limit, schema⟩ | schema
    · subst descriptor
      exact ⟨(serializableValues_iff _ _).mp checked.2.1, checked.2.2⟩
    · subst descriptor
      exact ⟨(serializableValues_iff _ _).mp checked.1, checked.2⟩
  have countSupport : elem.fixedSize? ≠ some 0 ∧
      ∀ value ∈ values, Ssz.CountRecoverable elem value := by
    rcases kind with ⟨limit, schema⟩ | schema
    · subst descriptor
      exact (Ssz.countRecoverable_iff (.list elem limit) (.list values)).mp countRecovered
    · subst descriptor
      exact (Ssz.countRecoverable_iff (.progressiveList elem) (.list values)).mp countRecovered
  have supportedPairs : ∀ pair ∈ pairs, Ssz.Serializable pair.1 pair.2 := by
    intro pair reached
    obtain ⟨value, member, rfl⟩ := List.mem_map.mp reached
    exact supportedAndFits.1 value member
  obtain ⟨bodies, certified⟩ := certificate_exists pairs supportedPairs
  let sections := bodies.map (fun data ↦ data.data.toList)
  have length : values.length = bodies.length := by
    simpa only [pairs, List.length_map] using certified.1
  have sectionsLength : sections.length = values.length := by simpa [sections] using length.symm
  have equalBytes := congrArg (fun data : ByteArray ↦ data.data.toList) wireEquals
  refine ⟨sections, ?_, sectionsLength,
    homogeneous_child_wires elem values bodies supportedAndFits.1 countSupport.2 certified⟩
  cases fixed : elem.fixedSize? with
  | some width =>
    have positive : 0 < width := by
      by_cases zero : width = 0
      · subst width
        exact False.elim (countSupport.1 fixed)
      · exact Nat.pos_of_ne_zero zero
    have same := fixed_list_encode_wire descriptor elem width kind fixed values bodies checked
      length certified.2
    have uniform : ∀ sectionBytes ∈ sections, sectionBytes.length = width := by
      intro sectionBytes member
      obtain ⟨body, present, rfl⟩ := List.mem_map.mp member
      have recoveredMap : ((pairs.zip bodies).map Prod.snd) = bodies := by
        simpa only [id_eq, List.map_id] using zip_map_second id pairs bodies certified.1
      have inMapped : body ∈ (pairs.zip bodies).map Prod.snd := by rwa [recoveredMap]
      obtain ⟨pair, atIndex, rfl⟩ := List.mem_map.mp inMapped
      exact certifiedChildWidths pairs bodies supportedPairs certified pair atIndex width
        (by
          obtain ⟨entry, found, same⟩ := List.mem_map.mp (List.of_mem_zip atIndex).1
          rw [← same]
          exact fixed)
    rw [CanonicalListSlices, fixed]
    exact ⟨positive, same.symm.trans equalBytes, uniform⟩
  | none =>
    have fitsOffsets :=
      (fitted_mixedPlan pairs bodies supportedPairs certified).mp supportedAndFits.2
    have offsets := (homogeneous_variable_plan elem fixed (headSize pairs) values bodies length).2
    have base : headSize pairs = sections.length * 4 := by
      change (((values.map (fun v ↦ (elem, v))).map (fun q ↦ q.1.fixedSize?.getD 4)).sum) = _
      rw [variable_head_length elem fixed values, sectionsLength]
    rw [offsets, base] at fitsOffsets
    have wireEq : (Ssz.encode descriptor (.list values) checked).data.toList =
        variableListWire sections := by
      rcases kind with ⟨limit, schema⟩ | schema
      · subst descriptor
        exact variable_list_encode_wire elem fixed limit values bodies checked length certified.2
      · subst descriptor
        exact variable_progressive_list_encode_wire elem fixed values bodies checked length
          certified.2
    rw [CanonicalListSlices, fixed]
    exact ⟨fitsOffsets, wireEq.symm.trans equalBytes⟩

private theorem decodeStructural_list_exact (elem : SszType) (limit : Nat) (wire : ByteArray)
    (values : List SszValue)
    (children : ∀ value ∈ values, ∀ bytes,
      decodeStructural elem bytes = .ok value ↔ wireOwns elem value bytes) :
    decodeStructural (.list elem limit) wire = .ok (.list values) ↔
      wireOwns (.list elem limit) (.list values) wire := by
  rw [decodeStructural_list_success]
  constructor
  · rintro ⟨bound, sections, layout, count, decoded⟩
    refine homogeneous_list_wire_sound (.list elem limit) elem wire sections values
      (.inl ⟨limit, rfl, bound⟩) layout count ?_
    intro pair found
    exact (children pair.2 (List.of_mem_zip found).2 _).mp (decoded pair found)
  · intro owned
    have serial : Ssz.Serializable (.list elem limit) (.list values) := owned.choose
    have bound : values.length ≤ limit := serial.1
    obtain ⟨sections, layout, count, witness⟩ :=
      homogeneous_list_wire_complete (.list elem limit) elem wire values (.inl ⟨limit, rfl⟩) owned
    refine ⟨bound, sections, layout, count, ?_⟩
    intro pair found
    exact (children pair.2 (List.of_mem_zip found).2 _).mpr (witness pair found)

private theorem decodeStructural_progressiveList_exact (elem : SszType) (wire : ByteArray)
    (values : List SszValue)
    (children : ∀ value ∈ values, ∀ bytes,
      decodeStructural elem bytes = .ok value ↔ wireOwns elem value bytes) :
    decodeStructural (.progressiveList elem) wire = .ok (.list values) ↔
      wireOwns (.progressiveList elem) (.list values) wire := by
  rw [decodeStructural_progressiveList_success]
  constructor
  · rintro ⟨sections, layout, count, decoded⟩
    refine homogeneous_list_wire_sound (.progressiveList elem) elem wire sections values
      (.inr rfl) layout count ?_
    intro pair found
    exact (children pair.2 (List.of_mem_zip found).2 _).mp (decoded pair found)
  · intro owned
    obtain ⟨sections, layout, count, witness⟩ :=
      homogeneous_list_wire_complete (.progressiveList elem) elem wire values (.inr rfl) owned
    refine ⟨sections, layout, count, ?_⟩
    intro pair found
    exact (children pair.2 (List.of_mem_zip found).2 _).mpr (witness pair found)

private def canonicalMixedPlan (base : Nat) :
    List (Option Nat) → List (List UInt8) → List HeadField × List (List UInt8)
  | [], _ | _, [] => ([], [])
  | some _ :: sizes, raw :: chunks =>
    let plan := canonicalMixedPlan base sizes chunks
    (.fixed raw :: plan.1, plan.2)
  | none :: sizes, raw :: chunks =>
    let plan := canonicalMixedPlan (base + raw.length) sizes chunks
    (.offset base :: plan.1, raw :: plan.2)

private theorem canonicalMixedPlan_of_filled (base : Nat) (sizes : List (Option Nat))
    (head : List HeadField) (tails chunks : List (List UInt8))
    (shape : HeadShape sizes head) (filled : FilledHead head tails chunks)
    (offsets : observedOffsets head = startsFrom base tails) :
    canonicalMixedPlan base sizes chunks = (head, tails) := by
  induction shape generalizing base tails chunks with
  | nil =>
    cases filled
    exact rfl
  | @fixed width raw sizes head exactWidth shape ih =>
    cases filled with
    | fixed tail =>
      change observedOffsets head = startsFrom base tails at offsets
      rw [canonicalMixedPlan, ih base tails _ tail offsets]
  | @offset position sizes head fits shape ih =>
    cases filled with
    | @offset _ raw _ tail values filled =>
      change position :: observedOffsets head =
        base :: startsFrom (base + raw.length) tail at offsets
      obtain ⟨same, rest⟩ := List.cons.inj offsets
      subst position
      rw [canonicalMixedPlan, ih (base + raw.length) tail _ filled rest]

private theorem readMixed_wire_unique (sizes : List (Option Nat)) (left right : List UInt8)
    (chunks : List (List UInt8)) (one : readMixed sizes left = some chunks)
    (two : readMixed sizes right = some chunks) : left = right := by
  obtain ⟨firstHead, firstTail, firstShape, firstFilled, firstOffsets, firstWire⟩ :=
    (readMixed_eq_some sizes left chunks).mp one
  obtain ⟨secondHead, secondTail, secondShape, secondFilled, secondOffsets, secondWire⟩ :=
    (readMixed_eq_some sizes right chunks).mp two
  have first := canonicalMixedPlan_of_filled _ _ _ _ _ firstShape firstFilled firstOffsets
  have second := canonicalMixedPlan_of_filled _ _ _ _ _ secondShape secondFilled secondOffsets
  have same := first.symm.trans second
  have heads := congrArg Prod.fst same
  have tails := congrArg Prod.snd same
  change firstHead = secondHead at heads
  change firstTail = secondTail at tails
  rw [← firstWire, ← secondWire, heads, tails]

private theorem filledHead_widths (sizes : List (Option Nat)) (head : List HeadField)
    (tails chunks : List (List UInt8)) (shape : HeadShape sizes head)
    (filled : FilledHead head tails chunks) :
    sizes.length = chunks.length ∧
      ∀ p ∈ sizes.zip chunks, ∀ width, p.1 = some width → p.2.length = width := by
  induction shape generalizing tails chunks with
  | nil =>
    cases filled
    exact ⟨rfl, by simp⟩
  | @fixed width raw sizes head headWidth shape ih =>
    cases filled with
    | fixed later =>
      obtain ⟨counts, fits⟩ := ih _ _ later
      refine ⟨congrArg Nat.succ counts, ?_⟩
      intro entry present selected kind
      rcases List.mem_cons.mp present with rfl | inTail
      · exact headWidth.trans (Option.some.inj kind)
      · exact fits entry inTail selected kind
  | @offset position sizes head bounded shape ih =>
    cases filled with
    | offset later =>
      obtain ⟨counts, fits⟩ := ih _ _ later
      refine ⟨congrArg Nat.succ counts, ?_⟩
      intro entry present selected kind
      rcases List.mem_cons.mp present with rfl | inTail
      · cases kind
      · exact fits entry inTail selected kind

private theorem shapedHead_offsets_bounded (sizes : List (Option Nat)) (head : List HeadField)
    (shape : HeadShape sizes head) :
    ∀ offset ∈ observedOffsets head, offset < 256 ^ 4 := by
  induction shape with
  | nil => simp [observedOffsets]
  | fixed _ shape ih => exact ih
  | offset bounded shape ih =>
    intro offset member
    rcases List.mem_cons.mp member with rfl | inTail
    · exact bounded
    · exact ih offset inTail

private theorem certifiedChildWires (fields : List SszType) (values : List SszValue)
    (bodies : List ByteArray) (count : (fields.zip values).length = bodies.length)
    (observed : ∀ q ∈ (fields.zip values).zip bodies, wireOwns q.1.1 q.1.2 q.2) :
    (∀ p ∈ fields.zip values, Ssz.Serializable p.1 p.2) ∧
      (∀ p ∈ fields.zip values, Ssz.CountRecoverable p.1 p.2) ∧
      Certificate Ssz.encode (fields.zip values) bodies := by
  have projection : (((fields.zip values).zip bodies).map Prod.fst) = fields.zip values := by
    simpa only [id_eq, List.map_id] using zip_map_first id (fields.zip values) bodies count
  have reached (p : SszType × SszValue) (found : p ∈ fields.zip values) :
      ∃ bytes, wireOwns p.1 p.2 bytes := by
    have inMap : p ∈ (((fields.zip values).zip bodies).map Prod.fst) := by rwa [projection]
    obtain ⟨pair, member, rfl⟩ := List.mem_map.mp inMap
    exact ⟨pair.2, observed pair member⟩
  refine ⟨fun p mem ↦ (reached p mem).choose_spec.choose,
    fun p mem ↦ (reached p mem).choose_spec.choose_spec.1, count, ?_⟩
  intro p found proof
  obtain ⟨certificate, _, bytes⟩ := observed p found
  exact bytes

private theorem mixedPlan_is_canonical (parts : List WirePart) (base : Nat) :
    canonicalMixedPlan base (parts.map (fun p ↦ p.1.1.fixedSize?))
      (parts.map (fun p ↦ p.2.data.toList)) = mixedPlan base parts := by
  induction parts generalizing base with
  | nil => rfl
  | cons first tail ih =>
    cases kind : first.1.1.fixedSize? <;>
      simp only [List.map_cons, kind, mixedPlan, canonicalMixedPlan, byteArray_listLength, ih]

private theorem container_wire_sound (descriptor : SszType) (fields : List SszType)
    (values : List SszValue) (bodies : List ByteArray) (wire : ByteArray)
    (kind : descriptor = .container fields ∨
      ∃ mask, descriptor = .progressiveContainer mask fields)
    (count : fields.length = values.length) (bodyCount : values.length = bodies.length)
    (layout : readMixed (fields.map SszType.fixedSize?) wire.data.toList =
      some (bodies.map (fun data ↦ data.data.toList)))
    (owned : ∀ q ∈ (fields.zip values).zip bodies, wireOwns q.1.1 q.1.2 q.2) :
    wireOwns descriptor (.container values) wire := by
  let pairs := fields.zip values
  have number : pairs.length = bodies.length := by
    change (fields.zip values).length = bodies.length
    rw [List.length_zip, count, Nat.min_self, bodyCount]
  obtain ⟨supported, recovered, certificate⟩ :=
    certifiedChildWires fields values bodies number owned
  obtain ⟨head, tails, shape, filled, offsets, _⟩ := (readMixed_eq_some _ _ _).mp layout
  let base := (fields.map (fun ty ↦ fieldWidth ty.fixedSize?)).sum
  have schema :
      ((pairs.zip bodies).map (fun q ↦ q.1.1.fixedSize?)) = fields.map SszType.fixedSize? := by
    rw [zip_map_first (fun q : SszType × SszValue ↦ q.1.fixedSize?) pairs bodies number]
    exact zip_map_first SszType.fixedSize? fields values count
  have valuesWire : ((pairs.zip bodies).map (fun q ↦ q.2.data.toList)) =
      bodies.map (fun data ↦ data.data.toList) :=
    zip_map_second (fun data : ByteArray ↦ data.data.toList) pairs bodies number
  have baseLogical : headSize pairs = base :=
    congrArg List.sum
      (zip_map_first (fun ty : SszType ↦ fieldWidth ty.fixedSize?) fields values count)
  have sameBase : ((fields.map SszType.fixedSize?).map fieldWidth).sum = base := by
    simp [base, List.map_map, Function.comp_def]
  rw [sameBase] at offsets
  have classified : mixedPlan base (pairs.zip bodies) = (head, tails) := by
    rw [← mixedPlan_is_canonical, schema, valuesWire]
    exact canonicalMixedPlan_of_filled base _ _ _ _ shape filled offsets
  have startsFit :
      ∀ offset ∈ observedOffsets (mixedPlan base (pairs.zip bodies)).1, offset < 256 ^ 4 := by
    rw [classified]
    exact shapedHead_offsets_bounded _ _ shape
  have valid : fits pairs := by
    apply (fitted_mixedPlan pairs bodies supported certificate).mpr
    rwa [baseLogical]
  have checked : Ssz.Serializable descriptor (.container values) := by
    rcases kind with h | ⟨mask, h⟩
    · subst descriptor
      exact ⟨(serializableFields_iff _ _).mpr ⟨count, supported⟩, valid⟩
    · subst descriptor
      exact ⟨(serializableFields_iff _ _).mpr ⟨count, supported⟩, valid⟩
  have recoveredAll : Ssz.CountRecoverable descriptor (.container values) := by
    rcases kind with h | ⟨mask, h⟩
    · subst descriptor
      exact (Ssz.countRecoverable_iff _ _).mpr ⟨count, recovered⟩
    · subst descriptor
      exact (Ssz.countRecoverable_iff _ _).mpr ⟨count, recovered⟩
  have encodedLayout :=
    container_encode_slices descriptor fields values bodies kind checked count bodyCount
      certificate.2 (certifiedChildWidths pairs bodies supported certificate) startsFit
  exact ⟨checked, recoveredAll, bytes_ext (readMixed_wire_unique _ _ _ _ encodedLayout layout)⟩

private theorem container_wire_complete (descriptor : SszType) (fields : List SszType)
    (values : List SszValue) (wire : ByteArray)
    (kind : descriptor = .container fields ∨
      ∃ mask, descriptor = .progressiveContainer mask fields)
    (owned : wireOwns descriptor (.container values) wire) :
    fields.length = values.length ∧
      ∃ bodies : List ByteArray, values.length = bodies.length ∧
        readMixed (fields.map SszType.fixedSize?) wire.data.toList =
          some (bodies.map (fun data ↦ data.data.toList)) ∧
        ∀ q ∈ (fields.zip values).zip bodies, wireOwns q.1.1 q.1.2 q.2 := by
  obtain ⟨checked, recoverable, exactWire⟩ := owned
  let pairs := fields.zip values
  have supportedAndFits : (fields.length = values.length ∧
      ∀ p ∈ pairs, Ssz.Serializable p.1 p.2) ∧ fits pairs := by
    rcases kind with schema | ⟨mask, schema⟩
    · subst descriptor
      exact ⟨(serializableFields_iff _ _).mp checked.1, checked.2⟩
    · subst descriptor
      exact ⟨(serializableFields_iff _ _).mp checked.1, checked.2⟩
  obtain ⟨length, supported⟩ := supportedAndFits.1
  have recovered : ∀ p ∈ pairs, Ssz.CountRecoverable p.1 p.2 := by
    rcases kind with schema | ⟨mask, schema⟩
    · subst descriptor
      exact ((Ssz.countRecoverable_iff (.container fields) (.container values)).mp recoverable).2
    · subst descriptor
      exact ((Ssz.countRecoverable_iff (.progressiveContainer mask fields) (.container values)).mp
        recoverable).2
  obtain ⟨bodies, certified⟩ := certificate_exists pairs supported
  have bodyCount : values.length = bodies.length := by
    have number := certified.1
    change (fields.zip values).length = bodies.length at number
    rwa [List.length_zip, length, Nat.min_self] at number
  let base := (fields.map (fun ty ↦ fieldWidth ty.fixedSize?)).sum
  have baseLogical : headSize pairs = base :=
    congrArg List.sum
      (zip_map_first (fun ty : SszType ↦ fieldWidth ty.fixedSize?) fields values length)
  have startsFit := (fitted_mixedPlan pairs bodies supported certified).mp supportedAndFits.2
  rw [baseLogical] at startsFit
  have actual :=
    container_encode_slices descriptor fields values bodies kind checked length bodyCount
      certified.2 (certifiedChildWidths pairs bodies supported certified) startsFit
  rw [exactWire] at actual
  refine ⟨length, bodies, bodyCount, actual, ?_⟩
  intro q found
  have visible := (List.of_mem_zip found).1
  have support := supported q.1 visible
  exact ⟨support, recovered q.1 visible, certified.2 q found support⟩

private theorem zip_rotate_map {α β γ δ ε : Type} (f : α → δ) (g : β → ε)
    (first : List α) (second : List β) (third : List γ) :
    (((first.zip second).zip third).map (fun q ↦ ((f q.1.1, q.2), g q.1.2))) =
      ((first.map f).zip third).zip (second.map g) := by
  induction first generalizing second third with
  | nil => rfl
  | cons first tail ih =>
    cases second <;> cases third <;> simp [ih]

private theorem container_child_positions (fields : List SszType) (sections : List (List UInt8))
    (values : List SszValue) :
    ((((fields.attach.zip sections).zip values).map
      (fun q ↦ ((q.1.1.val, q.2), bytesFromList q.1.2)))) =
      (fields.zip values).zip (sections.map bytesFromList) := by
  simpa only [List.attach_map_subtype_val] using
    zip_rotate_map Subtype.val bytesFromList fields.attach sections values

private theorem mixed_read_field_count (fields : List SszType) (wire : ByteArray)
    (sections : List (List UInt8))
    (layout : readMixed (fields.map SszType.fixedSize?) wire.data.toList = some sections) :
    fields.length = sections.length := by
  obtain ⟨head, tails, shape, filled, _, _⟩ := (readMixed_eq_some _ _ _).mp layout
  have count := (filledHead_widths _ _ _ _ shape filled).1
  rwa [List.length_map] at count

private theorem decodeStructural_container_exact (descriptor : SszType) (fields : List SszType)
    (values : List SszValue) (wire : ByteArray)
    (kind : descriptor = .container fields ∨
      ∃ mask, descriptor = .progressiveContainer mask fields)
    (children : ∀ t ∈ fields, ∀ value bytes,
      decodeStructural t bytes = .ok value ↔ wireOwns t value bytes) :
    decodeStructural descriptor wire = .ok (.container values) ↔
      wireOwns descriptor (.container values) wire := by
  rw [decodeStructural_container_success descriptor fields wire values kind]
  constructor
  · rintro ⟨sections, layout, graphCount, found⟩
    have readCount := mixed_read_field_count fields wire sections layout
    have valueCount := graphCount
    rw [List.length_zip, List.length_attach, readCount, Nat.min_self] at valueCount
    let bodies := sections.map bytesFromList
    have bodyCount : values.length = bodies.length := by simpa [bodies] using valueCount.symm
    have byteLayout : readMixed (fields.map SszType.fixedSize?) wire.data.toList =
        some (bodies.map (fun data ↦ data.data.toList)) := by
      simpa [bodies, bytesFromList, List.map_map, Function.comp_def] using layout
    refine container_wire_sound descriptor fields values bodies wire kind
      (readCount.trans valueCount) bodyCount byteLayout ?_
    intro p member
    have positioned := container_child_positions fields sections values
    change p ∈ (fields.zip values).zip (sections.map bytesFromList) at member
    rw [← positioned] at member
    obtain ⟨pair, present, rfl⟩ := List.mem_map.mp member
    exact (children pair.1.1.val pair.1.1.property _ _).mp (found pair present)
  · intro owned
    obtain ⟨fieldCount, bodies, bodyCount, parsed, data⟩ := container_wire_complete
      descriptor fields values wire kind owned
    let sections := bodies.map (fun body ↦ body.data.toList)
    have sectionCount : sections.length = values.length := by simpa [sections] using bodyCount.symm
    have graphCount : (fields.attach.zip sections).length = values.length := by
      rw [List.length_zip, List.length_attach, fieldCount, sectionCount, Nat.min_self]
    have packedAgain : sections.map bytesFromList = bodies := by
      change (bodies.map (fun b ↦ b.data.toList)).map bytesFromList = bodies
      rw [List.map_map]
      calc
        _ = bodies.map id := by
          apply List.map_congr_left
          intro body _
          exact bytes_ext (by simp [bytesFromList])
        _ = _ := List.map_id _
    refine ⟨sections, parsed, graphCount, ?_⟩
    intro q found
    have position := List.mem_map_of_mem
      (f := fun p : ({x // x ∈ fields} × List UInt8) × SszValue ↦
        ((p.1.1.val, p.2), bytesFromList p.1.2)) found
    rw [container_child_positions fields sections values, packedAgain] at position
    exact (children q.1.1.val q.1.1.property _ _).mpr (data _ position)

private def kindMatches : SszType → SszValue → Prop
  | .uint _, .uint _ | .bool, .bool _ | .byteVector _, .bytes _ |
    .byteList _, .bytes _ | .progressiveByteList, .bytes _ |
    .list _ _, .list _ | .progressiveList _, .list _ |
    .container _, .container _ | .progressiveContainer _ _, .container _ => True
  | _, _ => False

private theorem serializedKind (descriptor : SszType) (value : SszValue) (bytes : ByteArray)
    (owns : wireOwns descriptor value bytes) : kindMatches descriptor value := by
  obtain ⟨supported, _, _⟩ := owns
  cases descriptor <;> cases value <;> first
    | exact trivial
    | exact False.elim supported

private theorem stagedSuccess {α β error : Type} (prior : Except error α)
    (next : α → Except error β)
    (value : β) (reached : prior.bind next = .ok value) :
    ∃ prefixValue, next prefixValue = .ok value := by
  cases prior with
  | error problem => cases reached
  | ok observed => exact ⟨observed, reached⟩

private theorem listResultKind (prior : Except SszError (List SszValue)) (value : SszValue)
    (reached : (do return .list (← prior)) = (.ok value : Except SszError SszValue)) :
    ∃ members, value = .list members := by
  cases prior with
  | error problem => cases reached
  | ok members =>
    change Except.ok (ε := SszError) (SszValue.list members) = .ok value at reached
    exact ⟨members, (Except.ok.inj reached).symm⟩

private theorem containerResultKind (prior : Except SszError (List SszValue)) (value : SszValue)
    (reached : (do return .container (← prior)) = (.ok value : Except SszError SszValue)) :
    ∃ members, value = .container members := by
  cases prior with
  | error problem => cases reached
  | ok members =>
    change Except.ok (ε := SszError) (SszValue.container members) = .ok value at reached
    exact ⟨members, (Except.ok.inj reached).symm⟩

private theorem decodedKind (descriptor : SszType) (wire : ByteArray) (value : SszValue)
    (observed : decodeStructural descriptor wire = .ok value) : kindMatches descriptor value := by
  cases descriptor <;> rw [decodeStructural] at observed
  case uint width =>
    have same := decodeLeaf_hasKind (.uint width) wire value observed
    cases value <;> exact same
  case bool =>
    have same := decodeLeaf_hasKind .bool wire value observed
    cases value <;> exact same
  case byteVector width =>
    have same := decodeLeaf_hasKind (.byteVector width) wire value observed
    cases value <;> exact same
  case byteList limit =>
    have same := decodeLeaf_hasKind (.byteList limit) wire value observed
    cases value <;> exact same
  case progressiveByteList =>
    have same := decodeLeaf_hasKind .progressiveByteList wire value observed
    cases value <;> exact same
  case list element limit =>
    obtain ⟨raw, later⟩ := stagedSuccess _ _ value observed
    split at later
    · cases later
    · obtain ⟨members, rfl⟩ := listResultKind _ _ later
      exact trivial
  case progressiveList element =>
    obtain ⟨raw, later⟩ := stagedSuccess _ _ value observed
    obtain ⟨members, rfl⟩ := listResultKind _ _ later
    exact trivial
  case container fields =>
    obtain ⟨raw, later⟩ := stagedSuccess _ _ value observed
    obtain ⟨members, rfl⟩ := containerResultKind _ _ later
    exact trivial
  case progressiveContainer mask fields =>
    obtain ⟨raw, later⟩ := stagedSuccess _ _ value observed
    obtain ⟨members, rfl⟩ := containerResultKind _ _ later
    exact trivial

private theorem decodeStructural_eq_ok_iff (descriptor : SszType) (wire : ByteArray)
    (value : SszValue) :
    decodeStructural descriptor wire = .ok value ↔ wireOwns descriptor value wire := by
  by_cases compatible : kindMatches descriptor value
  · cases descriptor <;> cases value <;> try exact False.elim compatible
    case uint.uint width value =>
      rw [decodeStructural]
      exact decodeLeaf_eq_ok_iff (.uint width) wire (.uint value) trivial
    case bool.bool value =>
      rw [decodeStructural]
      exact decodeLeaf_eq_ok_iff .bool wire (.bool value) trivial
    case byteVector.bytes width value =>
      rw [decodeStructural]
      exact decodeLeaf_eq_ok_iff (.byteVector width) wire (.bytes value) trivial
    case byteList.bytes limit value =>
      rw [decodeStructural]
      exact decodeLeaf_eq_ok_iff (.byteList limit) wire (.bytes value) trivial
    case progressiveByteList.bytes value =>
      rw [decodeStructural]
      exact decodeLeaf_eq_ok_iff .progressiveByteList wire (.bytes value) trivial
    case list.list element limit values =>
      exact decodeStructural_list_exact element limit wire values
        (fun value _ encoded ↦ decodeStructural_eq_ok_iff element encoded value)
    case progressiveList.list element values =>
      exact decodeStructural_progressiveList_exact element wire values
        (fun value _ encoded ↦ decodeStructural_eq_ok_iff element encoded value)
    case container.container fields values =>
      exact decodeStructural_container_exact (.container fields) fields values wire (.inl rfl)
        (fun field member value encoded ↦ decodeStructural_eq_ok_iff field encoded value)
    case progressiveContainer.container mask fields values =>
      exact decodeStructural_container_exact (.progressiveContainer mask fields) fields values wire
        (.inr ⟨mask, rfl⟩)
        (fun field member value encoded ↦ decodeStructural_eq_ok_iff field encoded value)
  · exact ⟨fun observed ↦ False.elim (compatible (decodedKind descriptor wire value observed)),
      fun owned ↦ False.elim (compatible (serializedKind descriptor value wire owned))⟩
termination_by sizeOf descriptor
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have shrink := List.sizeOf_lt_of_mem member
      omega

private def packedFixedChunks (wire : ByteArray) (width : Nat) : Nat → Nat → List ByteArray
  | 0, _ => []
  | count + 1, start =>
    wire.extract start (start + width) :: packedFixedChunks wire width count (start + width)

private theorem extract_toList (wire : ByteArray) (start stop : Nat) :
    (wire.extract start stop).data.toList = (wire.data.toList.drop start).take (stop - start) := by
  rw [ByteArray.data_extract, Array.toList_extract]

private theorem packedFixedChunks_model (wire : ByteArray) (width count start : Nat) :
    (packedFixedChunks wire width count start).map (fun slice ↦ slice.data.toList) =
      fixedChunks width count (wire.data.toList.drop start) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    simp only [packedFixedChunks, List.map_cons, extract_toList, Nat.add_sub_cancel_left,
      fixedChunks, List.drop_drop, ih]

private def packedSplitFixed (width : Nat) (wire : ByteArray) : Option (List ByteArray) :=
  if width = 0 ∨ wire.size % width ≠ 0 then none
  else some (packedFixedChunks wire width (wire.size / width) 0)

private theorem packedSplitFixed_model (width : Nat) (wire : ByteArray) :
    (packedSplitFixed width wire).map (List.map (fun data ↦ data.data.toList)) =
      splitFixed width wire.data.toList := by
  rw [packedSplitFixed, splitFixed, byteArray_listLength]
  split
  · rfl
  · simp only [Option.map_some, packedFixedChunks_model, List.drop_zero]

private def packedReadOffset (wire : ByteArray) (start : Nat) : Nat :=
  Uint.ofLeBytes (Bytes.ofByteArray (wire.extract start (start + 4)))

private theorem packedReadOffset_model (wire : ByteArray) (start : Nat) :
    packedReadOffset wire start = readDigits ((wire.data.toList.drop start).take 4) := by
  rw [packedReadOffset, ← readDigits_eq_uint]
  change readDigits ((wire.extract start (start + 4)).data.toList) = _
  rw [extract_toList, Nat.add_sub_cancel_left]

private def packedSplitVariable (wire : ByteArray) (base : Nat) :
    List Nat → Option (List ByteArray)
  | [] => if base = wire.size then some [] else none
  | start :: rest =>
    let next := rest.headD wire.size
    if start = base ∧ base ≤ next ∧ next ≤ wire.size then
      (packedSplitVariable wire next rest).map (fun tail ↦ wire.extract base next :: tail)
    else none

private theorem packedSplitVariable_model (wire : ByteArray) (base : Nat) (starts : List Nat)
    (within : base ≤ wire.size) :
    (packedSplitVariable wire base starts).map (List.map (fun data ↦ data.data.toList)) =
      splitVariable base (wire.data.toList.drop base) starts := by
  induction starts generalizing base with
  | nil =>
    by_cases atEnd : base = wire.size
    · have empty : wire.data.toList.drop base = [] := by
        apply List.length_eq_zero_iff.mp
        rw [List.length_drop, byteArray_listLength, atEnd, Nat.sub_self]
      simp [packedSplitVariable, splitVariable, atEnd]
    · have nonempty : (wire.data.toList.drop base).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro noTail
        have size := congrArg List.length noTail
        rw [List.length_drop, byteArray_listLength] at size
        have atLimit : base = wire.size := by
          change wire.size - base = 0 at size
          omega
        exact atEnd atLimit
      simp [packedSplitVariable, splitVariable, atEnd, nonempty]
  | cons start rest ih =>
    have endOfWire : base + (wire.data.toList.drop base).length = wire.size := by
      rw [List.length_drop, byteArray_listLength]
      omega
    rw [packedSplitVariable, splitVariable, endOfWire]
    let next := rest.headD wire.size
    by_cases valid : start = base ∧ base ≤ next ∧ next ≤ wire.size
    · change Option.map (List.map (fun data ↦ data.data.toList))
        (if start = base ∧ base ≤ next ∧ next ≤ wire.size then
          (packedSplitVariable wire next rest).map (fun tail ↦ wire.extract base next :: tail)
         else none) = _
      rw [ite_eq_left valid, ite_eq_left valid]
      have suffix :
          (wire.data.toList.drop base).drop (next - base) = wire.data.toList.drop next := by
        rw [List.drop_drop, Nat.add_sub_of_le valid.2.1]
      rw [suffix, ← ih next valid.2.2]
      cases remaining : packedSplitVariable wire next rest with
      | none => rfl
      | some chunks =>
        simp only [Option.map_some, List.map_cons, extract_toList]
        rfl
    · change Option.map (List.map (fun data ↦ data.data.toList))
        (if start = base ∧ base ≤ next ∧ next ≤ wire.size then
          (packedSplitVariable wire next rest).map (fun tail ↦ wire.extract base next :: tail)
         else none) = _
      rw [ite_eq_right valid, ite_eq_right valid]
      rfl

private def packedDecodeOffsets (count : Nat) (wire : ByteArray) : List Nat :=
  (packedFixedChunks wire 4 count 0).map fun part ↦ Uint.ofLeBytes (Bytes.ofByteArray part)

private theorem packedDecodeOffsets_model (count : Nat) (wire : ByteArray) :
    packedDecodeOffsets count wire = decodeOffsets count wire.data.toList := by
  rw [packedDecodeOffsets, decodeOffsets, ← List.drop_zero (l := wire.data.toList),
    ← packedFixedChunks_model wire 4 count 0, List.map_map]
  apply List.map_congr_left
  intro bytes _
  exact (readDigits_eq_uint (Bytes.ofByteArray bytes)).symm

private def packedSplitVariableByCount (count : Nat) (wire : ByteArray) :
    Option (List ByteArray) :=
  let base := count * 4
  if base ≤ wire.size then
    packedSplitVariable wire base (packedDecodeOffsets count (wire.extract 0 base))
  else none

private theorem packedSplitVariableByCount_model (count : Nat) (wire : ByteArray) :
    (packedSplitVariableByCount count wire).map (List.map (fun data ↦ data.data.toList)) =
      splitVariableByCount count wire.data.toList := by
  rw [packedSplitVariableByCount, splitVariableByCount, byteArray_listLength]
  by_cases admitted : count * 4 ≤ wire.size
  · rw [ite_eq_left admitted, ite_eq_left admitted, packedDecodeOffsets_model,
      extract_toList, List.drop_zero, Nat.sub_zero]
    exact packedSplitVariable_model wire _ _ admitted
  · rw [ite_eq_right admitted, ite_eq_right admitted]
    rfl

private def packedSplitVariableList (wire : ByteArray) : Option (List ByteArray) :=
  if wire.size = 0 then some []
  else
    let first := packedReadOffset wire 0
    if 4 ≤ first ∧ first % 4 = 0 then packedSplitVariableByCount (first / 4) wire
    else none

private theorem packedSplitVariableList_model (wire : ByteArray) :
    (packedSplitVariableList wire).map (List.map (fun data ↦ data.data.toList)) =
      splitVariableList wire.data.toList := by
  have observed : packedReadOffset wire 0 = readDigits (wire.data.toList.take 4) := by
    simpa only [List.drop_zero] using packedReadOffset_model wire 0
  rw [packedSplitVariableList, splitVariableList]
  by_cases empty : wire.size = 0
  · have onlyEmpty : wire.data.toList = [] :=
      List.length_eq_zero_iff.mp (by rwa [byteArray_listLength])
    rw [ite_eq_left empty, onlyEmpty]
    rfl
  · have nonempty : wire.data.toList.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro nothing
      have zero := congrArg List.length nothing
      rw [byteArray_listLength] at zero
      exact empty zero
    rw [ite_eq_right empty, nonempty, observed]
    simp only [Bool.false_eq_true, ite_false]
    split
    · exact packedSplitVariableByCount_model _ _
    · rfl

private inductive PackedHeadField where
  | fixed : ByteArray → PackedHeadField
  | offset : Nat → PackedHeadField

private def PackedHeadField.erase : PackedHeadField → HeadField
  | .fixed bytes => .fixed bytes.data.toList
  | .offset position => .offset position

private def readPackedHeadField (size : Option Nat) (bytes : ByteArray) : PackedHeadField :=
  match size with
  | some _ => .fixed bytes
  | none => .offset (Uint.ofLeBytes (Bytes.ofByteArray bytes))

private theorem erase_readPackedHeadField (size : Option Nat) (bytes : ByteArray) :
    (readPackedHeadField size bytes).erase = readHeadField size bytes.data.toList := by
  cases size with
  | some _ => rfl
  | none =>
    change HeadField.offset (Uint.ofLeBytes (Bytes.ofByteArray bytes)) =
      HeadField.offset (readDigits bytes.data.toList)
    rw [← readDigits_eq_uint, Bytes.toList_ofByteArray]

private def readPackedHeadFrom (wire : ByteArray) (stop : Nat) (stopBound : stop ≤ wire.size) :
    List (Option Nat) → (cursor : Nat) → cursor ≤ stop → Option (List PackedHeadField)
  | [], cursor, _ => if cursor = stop then some [] else none
  | size :: sizes, cursor, _ =>
    let next := cursor + fieldWidth size
    if fits : next ≤ stop then
      (readPackedHeadFrom wire stop stopBound sizes next fits).map (fun fields ↦
        readPackedHeadField size (wire.extract cursor next) :: fields)
    else none

private def readPackedHead (sizes : List (Option Nat)) (wire : ByteArray) (start stop : Nat) :
    Option (List PackedHeadField) :=
  if valid : start ≤ stop ∧ stop ≤ wire.size then
    readPackedHeadFrom wire stop valid.2 sizes start valid.1
  else none

private def packedHeadWindow (wire : ByteArray) (start stop : Nat) : List UInt8 :=
  (wire.data.toList.take stop).drop start

private theorem packedHeadWindow_length (wire : ByteArray) (start stop : Nat)
    (within : stop ≤ wire.size) : (packedHeadWindow wire start stop).length = stop - start := by
  rw [packedHeadWindow, List.length_drop, List.length_take_of_le]
  exact (byteArray_listLength wire).symm ▸ within

private theorem packedHeadWindow_drop (wire : ByteArray) (start stop width : Nat) :
    (packedHeadWindow wire start stop).drop width =
      packedHeadWindow wire (start + width) stop := by
  rw [packedHeadWindow, List.drop_drop]
  rfl

private theorem packedHeadWindow_take (wire : ByteArray) (start stop width : Nat)
    (within : start + width ≤ stop) :
    (wire.extract start (start + width)).data.toList =
      (packedHeadWindow wire start stop).take width := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_drop_take',
    packedHeadWindow, List.take_drop, List.take_take, Nat.min_eq_left within]

private theorem readPackedHeadFrom_erasure (sizes : List (Option Nat)) (wire : ByteArray)
    (start stop : Nat) (startBound : start ≤ stop) (stopBound : stop ≤ wire.size) :
    (readPackedHeadFrom wire stop stopBound sizes start startBound).map
        (List.map PackedHeadField.erase) =
      readHead sizes (packedHeadWindow wire start stop) := by
  induction sizes generalizing start with
  | nil =>
    have length := packedHeadWindow_length wire start stop stopBound
    by_cases atEnd : start = stop
    · simp [readPackedHeadFrom, readHead, packedHeadWindow, atEnd]
    · have nonempty : (packedHeadWindow wire start stop).isEmpty = false := by
        apply List.isEmpty_eq_false_iff.mpr
        intro empty
        rw [empty, List.length_nil] at length
        exact atEnd (by omega)
      simp [readPackedHeadFrom, readHead, atEnd, nonempty]
  | cons size rest ih =>
    have length := packedHeadWindow_length wire start stop stopBound
    by_cases valid : start + fieldWidth size ≤ stop
    · have widthFits : fieldWidth size ≤ (packedHeadWindow wire start stop).length := by omega
      rw [readPackedHeadFrom, dite_eq_left valid, readHead, ite_eq_left widthFits,
        packedHeadWindow_drop]
      rw [← ih (start + fieldWidth size) valid]
      simp only [Option.map_map]
      congr 1
      funext fields
      simp only [List.map_cons, Function.comp_apply, erase_readPackedHeadField,
        packedHeadWindow_take _ _ _ _ valid]
    · have short : ¬ fieldWidth size ≤ (packedHeadWindow wire start stop).length := by omega
      rw [readPackedHeadFrom, dite_eq_right valid, readHead, ite_eq_right short]
      rfl

private theorem readPackedHead_erasure (sizes : List (Option Nat)) (wire : ByteArray)
    (start stop : Nat) :
    (readPackedHead sizes wire start stop).map (List.map PackedHeadField.erase) =
      if start ≤ stop ∧ stop ≤ wire.size then readHead sizes (packedHeadWindow wire start stop)
      else none := by
  by_cases valid : start ≤ stop ∧ stop ≤ wire.size
  · rw [readPackedHead, dite_eq_left valid, ite_eq_left valid]
    exact readPackedHeadFrom_erasure sizes wire start stop valid.1 valid.2
  · rw [readPackedHead, dite_eq_right valid, ite_eq_right valid]
    rfl

private theorem readPackedHead_prefix_erasure (sizes : List (Option Nat)) (wire : ByteArray) :
    let width := (sizes.map fieldWidth).sum
    (readPackedHead sizes wire 0 width).map (List.map PackedHeadField.erase) =
      readHead sizes (wire.data.toList.take width) := by
  let width := (sizes.map fieldWidth).sum
  change (readPackedHead sizes wire 0 width).map (List.map PackedHeadField.erase) = _
  rw [readPackedHead_erasure]
  by_cases fits : width ≤ wire.size
  · rw [ite_eq_left ⟨Nat.zero_le _, fits⟩, packedHeadWindow, List.drop_zero]
  · rw [ite_eq_right (fun bound ↦ fits bound.2)]
    cases parsed : readHead sizes (wire.data.toList.take width) with
    | none => rfl
    | some fields =>
      obtain ⟨shape, representation⟩ := (readHead_eq_some _ _ _).mp parsed
      have size := headShape_encode_length sizes fields shape
      rw [representation, List.length_take, byteArray_listLength] at size
      exact False.elim (fits (by omega))

private def packedHeadOffsets (head : List PackedHeadField) : List Nat :=
  head.filterMap fun field ↦
    match field with
    | .fixed _ => none
    | .offset position => some position

private theorem packedHeadOffsets_erasure (head : List PackedHeadField) :
    packedHeadOffsets head = observedOffsets (head.map PackedHeadField.erase) := by
  induction head with
  | nil => rfl
  | cons field head ih =>
    cases field with
    | fixed bytes => exact ih
    | offset position => exact congrArg (List.cons position) ih

private def fillPackedHead (head : List PackedHeadField) (variableData : List ByteArray) :
    Option (List ByteArray) :=
  match head with
  | [] => if variableData.isEmpty then some [] else none
  | .fixed bytes :: rest => (fillPackedHead rest variableData).map (fun values ↦ bytes :: values)
  | .offset _ :: rest =>
    match variableData with
    | [] => none
    | bytes :: more => (fillPackedHead rest more).map (fun values ↦ bytes :: values)

private theorem fillPackedHead_erasure (head : List PackedHeadField)
    (variableData : List ByteArray) :
    (fillPackedHead head variableData).map (List.map (fun data ↦ data.data.toList)) =
      fillHead (head.map PackedHeadField.erase)
        (variableData.map (fun data ↦ data.data.toList)) := by
  induction head generalizing variableData with
  | nil => cases variableData <;> rfl
  | cons field rest ih =>
    cases field with
    | fixed bytes =>
      simp only [fillPackedHead, List.map_cons, PackedHeadField.erase, fillHead]
      rw [← ih variableData]
      cases fillPackedHead rest variableData <;> rfl
    | offset position =>
      cases variableData with
      | nil => rfl
      | cons bytes more =>
        simp only [fillPackedHead, List.map_cons, PackedHeadField.erase, fillHead]
        rw [← ih more]
        cases fillPackedHead rest more <;> rfl

private def readPackedMixed (sizes : List (Option Nat)) (wire : ByteArray) :
    Option (List ByteArray) :=
  let base := (sizes.map fieldWidth).sum
  (readPackedHead sizes wire 0 base).bind fun head ↦
    (packedSplitVariable wire base (packedHeadOffsets head)).bind (fillPackedHead head)

private theorem readPackedHead_stop_bound (sizes : List (Option Nat)) (wire : ByteArray)
    (start stop : Nat) (head : List PackedHeadField)
    (parsed : readPackedHead sizes wire start stop = some head) : stop ≤ wire.size := by
  unfold readPackedHead at parsed
  split at parsed
  · rename_i valid
    exact valid.2
  · contradiction

private theorem readPackedMixed_erasure (sizes : List (Option Nat)) (wire : ByteArray) :
    (readPackedMixed sizes wire).map (List.map (fun data ↦ data.data.toList)) =
      readMixed sizes wire.data.toList := by
  let base := (sizes.map fieldWidth).sum
  change ((readPackedHead sizes wire 0 base).bind (fun head ↦
      (packedSplitVariable wire base (packedHeadOffsets head)).bind (fillPackedHead head))).map
        (List.map (fun data ↦ data.data.toList)) =
    (readHead sizes (wire.data.toList.take base)).bind (fun head ↦
      (splitVariable base (wire.data.toList.drop base) (observedOffsets head)).bind
        (fillHead head))
  have headErasure : (readPackedHead sizes wire 0 base).map (List.map PackedHeadField.erase) =
      readHead sizes (wire.data.toList.take base) := readPackedHead_prefix_erasure sizes wire
  rw [← headErasure]
  cases parsedHead : readPackedHead sizes wire 0 base with
  | none => rfl
  | some head =>
    simp only [Option.map_some, Option.bind_some]
    have within := readPackedHead_stop_bound sizes wire 0 base head parsedHead
    have tailErasure := packedSplitVariable_model wire base (packedHeadOffsets head) within
    rw [← packedHeadOffsets_erasure head, ← tailErasure]
    cases packedSplitVariable wire base (packedHeadOffsets head) with
    | none => rfl
    | some tails =>
      simpa only [Option.map_some, Option.bind_some] using fillPackedHead_erasure head tails

private def requirePackedSlices (error : SszError) :
    Option (List ByteArray) → Except SszError (List ByteArray)
  | none => .error error
  | some chunks => .ok chunks

private theorem requirePackedSlices_erasure (error : SszError) (result : Option (List ByteArray)) :
    (requirePackedSlices error result).map (List.map (fun data ↦ data.data.toList)) =
      requireSlices error (result.map (List.map (fun data ↦ data.data.toList))) := by
  cases result <;> rfl

private def listSlicesPacked (element : SszType) (wire : ByteArray) :
    Except SszError (List ByteArray) :=
  match element.fixedSize? with
  | some width => requirePackedSlices .length (packedSplitFixed width wire)
  | none => requirePackedSlices .offset (packedSplitVariableList wire)

private theorem listSlicesPacked_erasure (element : SszType) (wire : ByteArray) :
    (listSlicesPacked element wire).map (List.map (fun data ↦ data.data.toList)) =
      listSlices element wire := by
  rw [listSlicesPacked, listSlices]
  cases element.fixedSize? with
  | some width => rw [requirePackedSlices_erasure, packedSplitFixed_model]
  | none => rw [requirePackedSlices_erasure, packedSplitVariableList_model]

private def containerSlicesPacked (fields : List SszType) (wire : ByteArray) :
    Except SszError (List ByteArray) :=
  requirePackedSlices .offset (readPackedMixed (fields.map SszType.fixedSize?) wire)

private theorem containerSlicesPacked_erasure (fields : List SszType) (wire : ByteArray) :
    (containerSlicesPacked fields wire).map (List.map (fun data ↦ data.data.toList)) =
      containerSlices fields wire := by
  rw [containerSlicesPacked, containerSlices, requirePackedSlices_erasure, readPackedMixed_erasure]

private theorem bytesFromList_roundtrip (wire : ByteArray) :
    bytesFromList wire.data.toList = wire := by
  apply byteArray_of_dataList
  exact List.toList_toArray

private def decodePackedBool (wire : ByteArray) : Except SszError SszValue :=
  if oneByte : wire.size = 1 then
    let b := wire[0]'(by omega)
    if b = 0 then .ok (.bool false)
    else if b = 1 then .ok (.bool true)
    else .error .boolByte
  else .error .length

private theorem decodePackedBool_model (wire : ByteArray) :
    decodePackedBool wire = decodeLeaf .bool wire := by
  have compare (bytes : List UInt8) :
      decodePackedBool (bytesFromList bytes) = decodeLeaf .bool (bytesFromList bytes) := by
    cases bytes with
    | nil => rfl
    | cons first rest =>
      cases rest with
      | nil => rfl
      | cons second rest =>
        have long : (bytesFromList (first :: second :: rest)).size ≠ 1 := by
          change (first :: second :: rest).toArray.size ≠ 1
          rw [List.size_toArray]
          simp
        rw [decodePackedBool, dite_eq_right long]
        rfl
  simpa only [bytesFromList_roundtrip] using compare wire.data.toList

private def decodeStructuralPacked (descriptor : SszType) (wire : ByteArray) :
    Except SszError SszValue :=
  match descriptor with
  | .bool => decodePackedBool wire
  | .uint _ | .byteVector _ | .byteList _ | .progressiveByteList => decodeLeaf descriptor wire
  | .list element limit => do
    let chunks ← listSlicesPacked element wire
    if chunks.length > limit then
      throw .limit
    else
      return .list (← chunks.mapM fun raw ↦ decodeStructuralPacked element raw)
  | .progressiveList element => do
    let chunks ← listSlicesPacked element wire
    return .list (← chunks.mapM fun raw ↦ decodeStructuralPacked element raw)
  | .container fields | .progressiveContainer _ fields => do
    let chunks ← containerSlicesPacked fields wire
    let pairs := fields.attach.zip chunks
    return .container (← pairs.mapM fun pair ↦ decodeStructuralPacked pair.1.val pair.2)
termination_by sizeOf descriptor
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have smaller := List.sizeOf_lt_of_mem pair.1.property
      omega

private theorem packedMapM_model (chunks : List ByteArray)
    (packed reference : ByteArray → Except SszError SszValue)
    (agree : ∀ bytes, packed bytes = reference bytes) :
    chunks.mapM packed = (chunks.map (fun data ↦ data.data.toList)).mapM
      (fun raw ↦ reference (bytesFromList raw)) := by
  rw [List.mapM_map]
  congr 1
  funext bytes
  simp only [Function.comp_apply, bytesFromList_roundtrip, agree]

private theorem packedZipMapM_model (fields : List SszType) (chunks : List ByteArray)
    (packed reference : SszType → ByteArray → Except SszError SszValue)
    (agree : ∀ field ∈ fields, ∀ bytes, packed field bytes = reference field bytes) :
    (fields.attach.zip chunks).mapM (fun pair ↦ packed pair.1.val pair.2) =
      (fields.attach.zip (chunks.map (fun data ↦ data.data.toList))).mapM
        (fun pair ↦ reference pair.1.val (bytesFromList pair.2)) := by
  rw [List.zip_map_right, List.mapM_map]
  congr 1
  funext pair
  change packed pair.1.val pair.2 = reference pair.1.val (bytesFromList pair.2.data.toList)
  rw [bytesFromList_roundtrip, agree pair.1.val pair.1.property]

private theorem packedContainerStep_model (fields : List SszType) (wire : ByteArray)
    (packed reference : SszType → ByteArray → Except SszError SszValue)
    (agree : ∀ field ∈ fields, ∀ bytes, packed field bytes = reference field bytes) :
    (containerSlicesPacked fields wire).bind (fun chunks ↦
      ((fields.attach.zip chunks).mapM (fun pair ↦ packed pair.1.val pair.2)).map
        SszValue.container) =
    (containerSlices fields wire).bind (fun chunks ↦
      ((fields.attach.zip chunks).mapM
        (fun pair ↦ reference pair.1.val (bytesFromList pair.2))).map
        SszValue.container) := by
  rw [← containerSlicesPacked_erasure]
  cases containerSlicesPacked fields wire with
  | error error => rfl
  | ok chunks =>
    change ((fields.attach.zip chunks).mapM (fun pair ↦ packed pair.1.val pair.2)).map
        SszValue.container =
      ((fields.attach.zip (chunks.map (fun data ↦ data.data.toList))).mapM
        (fun pair ↦ reference pair.1.val (bytesFromList pair.2))).map SszValue.container
    rw [packedZipMapM_model fields chunks packed reference agree]

private theorem decodeStructuralPacked_model (descriptor : SszType) (wire : ByteArray) :
    decodeStructuralPacked descriptor wire = decodeStructural descriptor wire := by
  cases descriptor <;> rw [decodeStructuralPacked, decodeStructural]
  case bool => exact decodePackedBool_model wire
  case list element limit =>
    rw [← listSlicesPacked_erasure]
    cases listSlicesPacked element wire with
    | error error => rfl
    | ok chunks =>
      change (if chunks.length > limit then throw .limit
          else do return SszValue.list (← chunks.mapM (decodeStructuralPacked element))) =
        (if (chunks.map (fun data ↦ data.data.toList)).length > limit then throw .limit
         else do return SszValue.list (← (chunks.map (fun data ↦ data.data.toList)).mapM
           fun raw ↦ decodeStructural element (bytesFromList raw)))
      rw [List.length_map,
        packedMapM_model chunks _ _ (fun bytes ↦ decodeStructuralPacked_model element bytes)]
  case progressiveList element =>
    rw [← listSlicesPacked_erasure]
    cases listSlicesPacked element wire with
    | error error => rfl
    | ok chunks =>
      change (do return SszValue.list (← chunks.mapM (decodeStructuralPacked element))) =
        (do return SszValue.list (← (chunks.map (fun data ↦ data.data.toList)).mapM
          fun raw ↦ decodeStructural element (bytesFromList raw)))
      rw [packedMapM_model chunks _ _ (fun bytes ↦ decodeStructuralPacked_model element bytes)]
  case container fields =>
    exact packedContainerStep_model fields wire _ _
      (fun field _ bytes ↦ decodeStructuralPacked_model field bytes)
  case progressiveContainer _ fields =>
    exact packedContainerStep_model fields wire _ _
      (fun field _ bytes ↦ decodeStructuralPacked_model field bytes)
termination_by sizeOf descriptor
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have smaller := List.sizeOf_lt_of_mem ‹_ ∈ _›
      omega

end SszDecoder

/-- Decode a complete canonical SSZ value under the supplied raw descriptor.
The success domain is Q88. Rejection tags and guard order are unspecified.
Source: `src/ethereum/utils/ssz.py:132–141`, which decodes the typed view and
compares its re-encoding with every input byte. -/
def Ssz.decode (t : SszType) (b : ByteArray) : Except SszError SszValue :=
  SszDecoder.decodeStructuralPacked t b

/-- Success is exactly the canonical encoder image supported by local count recovery. -/
theorem Ssz.decode_eq_ok_iff (t : SszType) (b : ByteArray) (v : SszValue) :
    Ssz.decode t b = .ok v ↔
      ∃ h : Ssz.Serializable t v, Ssz.CountRecoverable t v ∧ Ssz.encode t v h = b := by
  rw [Ssz.decode, SszDecoder.decodeStructuralPacked_model]
  exact SszDecoder.decodeStructural_eq_ok_iff t b v

/-- Decoding inverts encoding when every reached list has recoverable length. -/
theorem Ssz.decode_encode (t : SszType) (v : SszValue)
    (h : Ssz.Serializable t v) (hr : Ssz.CountRecoverable t v) :
    Ssz.decode t (Ssz.encode t v h) = .ok v :=
  (Ssz.decode_eq_ok_iff t _ v).mpr ⟨h, hr, rfl⟩

end STFSpec.Codec
