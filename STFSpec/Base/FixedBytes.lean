/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Base.Bytes

/-!
# Fixed-width byte values

Library `EthBase`: exact-length byte construction, big-endian numeric observers,
and lawful lexicographic ordering at every width, including zero.
A packed shift encoder and Horner decoder equal legible positional models.
Hash32, Address and Bytes32 share the nonprotocol table-support digit and step
definitions (Q51, Q84).

Spec guidance: `STFSpec/informal/modules/EthBase.md`.
Reference: locked `ethereum-types` 0.4.1, `ethereum_types/bytes.py:29`.
-/

namespace STFSpec.Base

/-! ### Private positional models and executable byte loops -/

private def decodeReference : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat * 256 ^ bs.length + decodeReference bs

private def encodeReference : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => UInt8.ofNat (v / 256 ^ n) :: encodeReference n (v % 256 ^ n)

private theorem length_encodeReference (n v : Nat) : (encodeReference n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [encodeReference, List.length_cons, ih]

private theorem decodeReference_lt (bs : List UInt8) : decodeReference bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [decodeReference, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have hp : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    have := Nat.mul_le_mul_right (256 ^ bs.length) (show b.toNat + 1 ≤ 256 by omega)
    simp only [Nat.add_mul, Nat.one_mul] at this
    omega

private theorem decodeReference_encodeReference (n v : Nat) (h : v < 256 ^ n) :
    decodeReference (encodeReference n v) = v := by
  induction n generalizing v with
  | zero =>
    have hv : v = 0 := by simpa using h
    simp [encodeReference, decodeReference, hv]
  | succ n ih =>
    simp only [encodeReference, decodeReference, length_encodeReference]
    have hp : 0 < 256 ^ n := Nat.pow_pos (by decide)
    have hd : v / 256 ^ n < 256 := by
      apply (Nat.div_lt_iff_lt_mul hp).2
      simpa only [Nat.pow_succ, Nat.mul_comm] using h
    rw [UInt8.toNat_ofNat_of_lt' hd, ih _ (Nat.mod_lt _ hp)]
    simpa only [Nat.mul_comm] using Nat.div_add_mod v (256 ^ n)

private theorem encodeReference_decodeReference (bs : List UInt8) :
    encodeReference bs.length (decodeReference bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, decodeReference, encodeReference]
    have hp : 0 < 256 ^ bs.length := Nat.pow_pos (by decide)
    have ht := decodeReference_lt bs
    have hd : (b.toNat * 256 ^ bs.length + decodeReference bs) / 256 ^ bs.length = b.toNat := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht]
      omega
    have hm : (b.toNat * 256 ^ bs.length + decodeReference bs) % 256 ^ bs.length =
        decodeReference bs := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt ht]
    rw [hd, hm, ih, UInt8.ofNat_toNat]

private theorem compare_mul_add_of_lt (a b r s p : Nat) (hr : r < p) (hs : s < p) :
    compare (a * p + r) (b * p + s) = (compare a b).then (compare r s) := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have hm := Nat.mul_le_mul_right p (show a + 1 ≤ b by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hm
    have h : a * p + r < b * p + s := by omega
    rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr hab]
    rfl
  · subst b
    simp only [Std.compare_self, Ordering.eq_then]
    change compareOfLessAndEq (a * p + r) (a * p + s) = compareOfLessAndEq r s
    simp only [compareOfLessAndEq, Nat.add_lt_add_iff_left, Nat.add_left_cancel_iff]
  · have hm := Nat.mul_le_mul_right p (show b + 1 ≤ a by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hm
    have h : b * p + s < a * p + r := by omega
    rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr hab]
    rfl

private theorem compare_decodeReference (xs ys : List UInt8) (h : xs.length = ys.length) :
    compare (decodeReference xs) (decodeReference ys) = compare xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [decodeReference]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have hl : xs.length = ys.length := by simpa using h
      simp only [decodeReference, ← hl]
      rw [compare_mul_add_of_lt _ _ _ _ _ (decodeReference_lt xs)
        (by simpa [hl] using decodeReference_lt ys)]
      rw [ih _ hl]
      change _ = List.compareLex compare (a :: xs) (b :: ys)
      rw [List.compareLex_cons_cons]
      have hc : compare a b = compare a.toNat b.toNat := by
        change compareOfLessAndEq a b = compareOfLessAndEq a.toNat b.toNat
        simp only [compareOfLessAndEq, UInt8.lt_iff_toNat_lt, UInt8.toNat_inj]
      rw [hc]
      rfl

-- The Horner decoder traverses each input byte once.
private def decodeFast (b : Bytes) : Nat :=
  b.foldl (fun acc byte ↦ 256 * acc + byte.toNat) 0

private theorem foldl_decodeReference (bs : List UInt8) (acc : Nat) :
    bs.foldl (fun acc b ↦ 256 * acc + b.toNat) acc =
      acc * 256 ^ bs.length + decodeReference bs := by
  induction bs generalizing acc with
  | nil => simp [decodeReference]
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, List.length_cons, decodeReference, Nat.pow_succ]
    simp only [Nat.add_mul]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]

private theorem decodeFast_eq_decodeReference (b : Bytes) :
    decodeFast b = decodeReference (Bytes.toList b) := by
  rw [decodeFast, Bytes.foldl_eq, foldl_decodeReference]
  simp

private theorem digit_mod_pow (v n k : Nat) (h : k < n) :
    UInt8.ofNat (v % 256 ^ n / 256 ^ k) = UInt8.ofNat (v / 256 ^ k) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  change (_ % 256) = (_ % 256)
  rw [show 256 ^ n = 256 ^ k * 256 ^ (n - k) from by
    rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  simpa only [Nat.pow_one] using Nat.pow_dvd_pow 256 (show 1 ≤ n - k by omega)

private theorem getElem_encodeReference (n v i : Nat) (hi : i < n) :
    (encodeReference n v)[i]'(by rw [length_encodeReference]; exact hi) =
      UInt8.ofNat (v / 256 ^ (n - 1 - i)) := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [encodeReference]
    | succ i =>
      simp only [encodeReference, List.getElem_cons_succ]
      rw [ih _ i (by omega)]
      rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
      exact digit_mod_pow v n (n - 1 - i) (by omega)

-- Generate bytes directly in packed storage, selecting each big-endian digit by shift.
private def encodeFast (n v : Nat) : Bytes :=
  Bytes.generate n (fun i ↦ UInt8.ofNat (v >>> (8 * (n - 1 - i))))

private theorem toList_encodeFast (n v : Nat) :
    Bytes.toList (encodeFast n v) = encodeReference n v := by
  rw [encodeFast, Bytes.toList_generate]
  apply List.ext_getElem
  · simp [length_encodeReference]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range]
    rw [getElem_encodeReference n v i (by simpa only [length_encodeReference] using hj),
      Nat.shiftRight_eq_div_pow]
    congr 2
    rw [Nat.pow_mul]

/-! ### Fixed-width values and their public laws -/

private theorem pow_256_eq_two_pow (n : Nat) : 256 ^ n = 2 ^ (8 * n) := by
  rw [Nat.pow_mul]

/-- Exact-width bytes; `ethereum_types/bytes.py:16,29`. Width zero is allowed. -/
structure FixedBytes (n : Nat) where
  private ofBitVecRaw ::
  private val : BitVec (8 * n)

namespace FixedBytes

variable {n : Nat}

/-- The big-endian numeric value of the exact-width byte sequence. -/
def toNat (x : FixedBytes n) : Nat := x.val.toNat

/-- Construct from the numeric model, reducing modulo the exact byte width.
This Lean model adapter is distinct from the checked Python byte constructor. -/
def ofNat (v : Nat) : FixedBytes n := ofBitVecRaw (BitVec.ofNat (8 * n) v)

/-- Numeric construction retains exactly the low `8 * n` bits, including width zero. -/
theorem toNat_ofNat (v : Nat) : (ofNat v : FixedBytes n).toNat = v % 2 ^ (8 * n) := rfl

/-- An in-range numeric model is retained without reduction. -/
theorem toNat_ofNat_of_lt (v : Nat) (h : v < 2 ^ (8 * n)) :
    (ofNat v : FixedBytes n).toNat = v := Nat.mod_eq_of_lt h

/-- Exact-width big-endian bytes; preserves leading zero bytes. -/
def toBytes (x : FixedBytes n) : Bytes := encodeFast n x.toNat

/-- Exact-length checked constructor; `ethereum_types/bytes.py:29–37`.
Rejects a wrong length before decoding any byte value, including leading zero bytes. -/
def ofBytes? (b : Bytes) : Option (FixedBytes n) :=
  if b.size = n then some (ofBitVecRaw (BitVec.ofNat (8 * n) (decodeFast b)))
  else none

/-- Every numeric observation fits the entire fixed width. -/
theorem toNat_lt (x : FixedBytes n) : x.toNat < 2 ^ (8 * n) := x.val.isLt

/-- Equal numeric observations determine equal fixed-width values. -/
theorem toNat_inj {x y : FixedBytes n} : x.toNat = y.toNat ↔ x = y := by
  constructor
  · intro h
    have hv : x.val = y.val := BitVec.eq_of_toNat_eq h
    cases x
    cases y
    cases hv
    rfl
  · exact congrArg toNat

/-- Numeric construction reconstructs every fixed-byte value from its model. -/
theorem ofNat_toNat (x : FixedBytes n) : ofNat x.toNat = x := by
  apply toNat_inj.mp
  exact Nat.mod_eq_of_lt (toNat_lt x)

/-- Decidable equality observes the big-endian numeric value. -/
instance : DecidableEq (FixedBytes n) := fun x y ↦
  decidable_of_iff (x.toNat = y.toNat) toNat_inj

/-- Numeric big-endian ordering, equal to lexical byte ordering by `compare_toBytes`. -/
instance : Ord (FixedBytes n) where
  compare := compareOn toNat

/-- Numeric comparison is reflexive. -/
instance : Std.ReflOrd (FixedBytes n) :=
  inferInstanceAs (Std.ReflCmp (compareOn toNat))

/-- Numeric comparison has the correct orientation. -/
instance : Std.OrientedOrd (FixedBytes n) :=
  inferInstanceAs (Std.OrientedCmp (compareOn toNat))

/-- Numeric comparison is transitive. -/
instance : Std.TransOrd (FixedBytes n) :=
  inferInstanceAs (Std.TransCmp (compareOn toNat))

/-- Comparison equality coincides with value equality. -/
instance : Std.LawfulEqOrd (FixedBytes n) where
  eq_of_compare h := toNat_inj.mp (Nat.compare_eq_eq.mp h)

/-- Exact output length, including the empty output at width zero. -/
theorem size_toBytes (x : FixedBytes n) : x.toBytes.size = n := by
  rw [← Bytes.length_toList, toBytes, toList_encodeFast, length_encodeReference]

private theorem decode_toBytes (x : FixedBytes n) :
    decodeFast x.toBytes = x.toNat := by
  rw [toBytes, decodeFast_eq_decodeReference, toList_encodeFast,
    decodeReference_encodeReference _ _ (by simpa only [pow_256_eq_two_pow] using toNat_lt x)]

/-- Numeric observation is the big-endian radix-256 fold of the output bytes. -/
theorem toNat_eq_fold (x : FixedBytes n) :
    x.toNat = (Bytes.toList x.toBytes).foldl (fun acc b ↦ 256 * acc + b.toNat) 0 :=
  (decode_toBytes x).symm.trans (by rw [decodeFast, Bytes.foldl_eq])

/-- Reconstructing from the exact byte observer returns the value. -/
theorem ofBytes?_toBytes (x : FixedBytes n) : ofBytes? x.toBytes = some x := by
  simp only [ofBytes?, size_toBytes, ite_true, decode_toBytes]
  congr 1
  apply toNat_inj.mp
  exact Nat.mod_eq_of_lt (toNat_lt x)

private theorem bytes_of_size (b : Bytes) (h : b.size = n) :
    (ofBitVecRaw (BitVec.ofNat (8 * n) (decodeFast b)) :
      FixedBytes n).toBytes = b := by
  have hl : (Bytes.toList b).length = n := by rw [Bytes.length_toList, h]
  have hr : decodeFast b < 2 ^ (8 * n) := by
    rw [decodeFast_eq_decodeReference, ← pow_256_eq_two_pow, ← hl]
    exact decodeReference_lt _
  have hr' : decodeReference (Bytes.toList b) < 2 ^ (8 * n) := by
    simpa only [decodeFast_eq_decodeReference] using hr
  apply Bytes.ext
  simp only [toBytes, toList_encodeFast,
    toNat, BitVec.toNat_ofNat, decodeFast_eq_decodeReference, Nat.mod_eq_of_lt hr']
  rw [← hl, encodeReference_decodeReference]

/-- Constructor success is precisely exact length and equality of byte contents. -/
theorem ofBytes?_eq_some_iff {b : Bytes} {x : FixedBytes n} :
    ofBytes? b = some x ↔ b.size = n ∧ x.toBytes = b := by
  constructor
  · intro h
    unfold ofBytes? at h
    split at h
    next hs =>
      cases Option.some.inj h
      exact ⟨hs, bytes_of_size b hs⟩
    next => contradiction
  · rintro ⟨_, h⟩
    rw [← h, ofBytes?_toBytes]

/-- A wrong byte length is the only constructor rejection. -/
theorem ofBytes?_eq_none_iff {b : Bytes} :
    (ofBytes? b : Option (FixedBytes n)) = none ↔ b.size ≠ n := by
  simp only [ofBytes?]
  split <;> simp_all

/-- Byte observers are injective. -/
theorem toBytes_inj {x y : FixedBytes n} : x.toBytes = y.toBytes ↔ x = y := by
  constructor
  · intro h
    have := congrArg (ofBytes? (n := n)) h
    exact Option.some.inj (by simpa only [ofBytes?_toBytes] using this)
  · exact congrArg toBytes

private def ofLeNatReference (v : Nat) : FixedBytes n :=
  (ofBytes? (Bytes.generate n (fun i ↦ UInt8.ofNat (v >>> (8 * i))))).get (by
    apply Option.isSome_iff_ne_none.mpr
    intro h
    exact ofBytes?_eq_none_iff.mp h (Bytes.size_generate _ _))

private theorem toBytes_ofLeNatReference (v : Nat) :
    (ofLeNatReference v : FixedBytes n).toBytes =
      Bytes.generate n (fun i ↦ UInt8.ofNat (v >>> (8 * i))) := by
  apply (ofBytes?_eq_some_iff.mp ?_).2
  exact (Option.some_get _).symm

-- Build the numeric observer of low-to-high digits without an intermediate byte buffer.
private def reverseDigitsAux (v : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | remaining + 1, i, acc => reverseDigitsAux v remaining (i + 1)
      (256 * acc + (UInt8.ofNat (v >>> (8 * i))).toNat)

private theorem reverseDigitsAux_eq (v remaining i acc : Nat) :
    reverseDigitsAux v remaining i acc =
      ((List.range' i remaining).map (fun j ↦ UInt8.ofNat (v >>> (8 * j)))).foldl
        (fun acc byte ↦ 256 * acc + byte.toNat) acc := by
  induction remaining generalizing i acc with
  | zero => simp [reverseDigitsAux]
  | succ remaining ih =>
    simp only [reverseDigitsAux, ih, List.range'_succ, List.map_cons, List.foldl_cons]

/-- Exact-width little-endian construction from the numeric model.
Only the low `8 * n` bits are observed; no intermediate byte sequence is allocated. -/
def ofLeNat (v : Nat) : FixedBytes n := ofNat (reverseDigitsAux v n 0 0)

private theorem ofLeNat_eq_reference (v : Nat) :
    (ofLeNat v : FixedBytes n) = ofLeNatReference v := by
  apply toNat_inj.mp
  have he : reverseDigitsAux v n 0 0 =
      decodeFast (Bytes.generate n (fun i ↦ UInt8.ofNat (v >>> (8 * i)))) := by
    rw [reverseDigitsAux_eq, ← List.range_eq_range', decodeFast,
      Bytes.foldl_eq, Bytes.toList_generate]
  have hr : decodeFast (Bytes.generate n (fun i ↦ UInt8.ofNat (v >>> (8 * i)))) <
      2 ^ (8 * n) := by
    rw [decodeFast_eq_decodeReference, ← pow_256_eq_two_pow]
    have h := decodeReference_lt
      (Bytes.toList (Bytes.generate n (fun i ↦ UInt8.ofNat (v >>> (8 * i)))))
    simpa only [Bytes.length_toList, Bytes.size_generate] using h
  rw [ofLeNat, toNat_ofNat, he, Nat.mod_eq_of_lt hr,
    toNat_eq_fold, toBytes_ofLeNatReference]
  exact Bytes.foldl_eq _ _ _

/-- Little-endian numeric construction exposes exactly the low-to-high byte digits. -/
theorem toBytes_ofLeNat (v : Nat) :
    (ofLeNat v : FixedBytes n).toBytes =
      Bytes.generate n (fun i ↦ UInt8.ofNat (v >>> (8 * i))) := by
  rw [ofLeNat_eq_reference, toBytes_ofLeNatReference]

/-- Numeric construction's byte observer selects the exact big-endian digits. -/
theorem toBytes_ofNat (v : Nat) :
    (ofNat v : FixedBytes n).toBytes =
      Bytes.generate n (fun i ↦ UInt8.ofNat (v >>> (8 * (n - 1 - i)))) := by
  apply Bytes.ext
  rw [toBytes, toList_encodeFast, Bytes.toList_generate]
  apply List.ext_getElem
  · simp [length_encodeReference]
  · intro i hi hj
    have hi' : i < n := by simpa only [length_encodeReference] using hi
    rw [getElem_encodeReference n _ i hi']
    simp only [List.getElem_map, List.getElem_range, toNat_ofNat]
    rw [← pow_256_eq_two_pow]
    rw [digit_mod_pow v n (n - 1 - i) (by omega), Nat.shiftRight_eq_div_pow]
    congr 2
    rw [Nat.pow_mul]

/-- Exact-width little-endian bytes reverse the big-endian numeric construction. -/
theorem toBytes_ofLeNat_eq_reverse (v : Nat) :
    (ofLeNat v : FixedBytes n).toBytes =
      Bytes.ofList (ofNat v : FixedBytes n).toBytes.toList.reverse := by
  rw [toBytes_ofLeNat, toBytes_ofNat]
  apply Bytes.ext
  rw [Bytes.toList_ofList, Bytes.toList_generate, Bytes.toList_generate]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < n := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse]
    congr 2
    simp only [List.length_map, List.length_range]
    omega

/-- The executable order observes big-endian numeric values. -/
theorem compare_toNat (x y : FixedBytes n) :
    compare x y = compare x.toNat y.toNat := rfl

/-- Equal-width numeric order is exactly EELS lexical byte order. -/
theorem compare_toBytes (x y : FixedBytes n) :
    compare x y = compare (Bytes.toList x.toBytes) (Bytes.toList y.toBytes) := by
  rw [compare_toNat, ← decode_toBytes x, ← decode_toBytes y,
    decodeFast_eq_decodeReference, decodeFast_eq_decodeReference]
  exact compare_decodeReference _ _ (by rw [Bytes.length_toList, Bytes.length_toList, size_toBytes,
    size_toBytes])

end FixedBytes

/-- Eight bytes; `ethereum_types/bytes.py:85` (`Bytes8`). -/
abbrev Bytes8 := FixedBytes 8
/-- Thirty-two bytes; `ethereum_types/bytes.py:109` (`Bytes32`). -/
abbrev Bytes32 := FixedBytes 32
/-- Forty-eight bytes; `ethereum_types/bytes.py:121` (`Bytes48`). -/
abbrev Bytes48 := FixedBytes 48
/-- Sixty-four bytes; `ethereum_types/bytes.py:130` (`Bytes64`). -/
abbrev Bytes64 := FixedBytes 64
/-- Ninety-six bytes; `ethereum_types/bytes.py:142` (`Bytes96`). -/
abbrev Bytes96 := FixedBytes 96
/-- 256-byte bloom; EELS `src/ethereum/forks/amsterdam/fork_types.py:34`. -/
abbrev Bloom := FixedBytes 256
/-- Sixty-four-byte hash content; EELS `src/ethereum/crypto/hash.py:20` (`Hash64`). -/
abbrev Hash64 := FixedBytes 64

/-! ### Private observation-key table-support loop -/

private def observationHashByte (width value i : Nat) : UInt8 :=
  UInt8.ofNat (value >>> (8 * (width - 1 - i)))

private def observationHashStep (acc : UInt64) (byte : UInt8) : UInt64 :=
  (acc ^^^ byte.toUInt64) * 1099511628211

@[specialize] private def observationHashFold (step : Nat → UInt64 → UInt64) :
    Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | remaining + 1, i, acc => observationHashFold step remaining (i + 1) (step i acc)

private theorem observationHashFold_eq (step : Nat → UInt64 → UInt64)
    (remaining i : Nat) (acc : UInt64) :
    observationHashFold step remaining i acc =
      (List.range' i remaining).foldl (fun acc j ↦ step j acc) acc := by
  induction remaining generalizing i acc with
  | zero => simp [observationHashFold]
  | succ remaining ih =>
    simp only [observationHashFold, ih, List.range'_succ, List.foldl_cons]

namespace Bytes32

/-- Nonprotocol table-support model over all 32 big-endian digits, including leading zeros.
The UInt64 xor/multiply recurrence wraps modulo `2^64` (Q84); no hash query is issued. -/
def tableHashReference (x : Bytes32) : UInt64 :=
  ((List.range 32).map (observationHashByte 32 x.toNat)).foldl
    observationHashStep 14695981039346656037

/-- Stream the digits through the specialized fold with an unboxed accumulator in
the pinned native build. Nat shifts can allocate. -/
def tableHash (x : Bytes32) : UInt64 :=
  observationHashFold (fun i acc ↦ observationHashStep acc (observationHashByte 32 x.toNat i))
    32 0 14695981039346656037

/-- Executable table support equals the complete 32-digit reference on every value. -/
theorem tableHash_eq_reference (x : Bytes32) : tableHash x = tableHashReference x := by
  simpa only [tableHash, tableHashReference, List.foldl_map, List.range_eq_range'] using
    observationHashFold_eq
      (fun i acc ↦ observationHashStep acc (observationHashByte 32 x.toNat i))
      32 0 14695981039346656037

/-- Canonical nonprotocol table support (Q84). Existing actual equality supplies the
lawful hash classes; support collisions are allowed and no protocol query is performed. -/
instance instHashable : Hashable Bytes32 where
  hash := tableHash

/-- The canonical Hashable instance exposes the same complete nonprotocol model. -/
theorem hash_eq_reference (x : Bytes32) : hash x = tableHashReference x :=
  tableHash_eq_reference x

end Bytes32

/-- A 20-byte value kept distinct from `FixedBytes 20`; EELS `src/ethereum/state.py:27`.
Byte contents give EELS equality across the distinct Lean types. -/
structure Address where
  private ofBitVecRaw ::
  private val : BitVec 160

namespace Address

private def toFixed (x : Address) : FixedBytes 20 := FixedBytes.ofBitVecRaw x.val

private def ofFixed (x : FixedBytes 20) : Address := ofBitVecRaw x.val

private theorem ofFixed_toFixed (x : Address) : ofFixed x.toFixed = x := rfl

/-- Stable big-endian numeric observer. -/
def toNat (x : Address) : Nat := x.toFixed.toNat

/-- Exact 20-byte observer, including leading zeros. -/
def toBytes (x : Address) : Bytes := x.toFixed.toBytes

/-- Construct an address from the numeric model, retaining exactly its low 160 bits.
This is a Lean model adapter, not an additional Python byte constructor. -/
def ofNat (v : Nat) : Address := ofFixed (FixedBytes.ofNat v)

/-- Numeric address construction retains exactly the low 160 bits. -/
theorem toNat_ofNat (v : Nat) : (ofNat v).toNat = v % 2 ^ 160 := rfl

/-- An in-range address model is retained without reduction. -/
theorem toNat_ofNat_of_lt (v : Nat) (h : v < 2 ^ 160) :
    (ofNat v).toNat = v := Nat.mod_eq_of_lt h

/-- Exact-length checked constructor; EELS `src/ethereum/state.py:27` and
locked `ethereum_types/bytes.py:29`. Wrong length fails before value decoding. -/
def ofBytes? (b : Bytes) : Option Address := (FixedBytes.ofBytes? b).map ofFixed

/-- The numeric value is below `2^160`. -/
theorem toNat_lt (x : Address) : x.toNat < 2 ^ 160 := FixedBytes.toNat_lt x.toFixed

/-- Numeric observations determine domain values. -/
theorem toNat_inj {x y : Address} : x.toNat = y.toNat ↔ x = y := by
  constructor
  · intro h
    have hf := FixedBytes.toNat_inj.mp h
    exact congrArg ofFixed hf
  · exact congrArg toNat

/-- Numeric construction reconstructs an address from its complete public model. -/
theorem ofNat_toNat (x : Address) : ofNat x.toNat = x := by
  apply toNat_inj.mp
  exact Nat.mod_eq_of_lt (toNat_lt x)

/-- Domain equality is decidable through its stable numeric model. -/
instance : DecidableEq Address := fun x y ↦
  decidable_of_iff (x.toNat = y.toNat) toNat_inj

/-- Big-endian numeric ordering, proved lexical on bytes below. -/
instance : Ord Address where
  compare := compareOn toNat

/-- Numeric comparison is reflexive. -/
instance : Std.ReflOrd Address := inferInstanceAs (Std.ReflCmp (compareOn toNat))

/-- Numeric comparison has the correct orientation. -/
instance : Std.OrientedOrd Address := inferInstanceAs (Std.OrientedCmp (compareOn toNat))

/-- Numeric comparison is transitive. -/
instance : Std.TransOrd Address := inferInstanceAs (Std.TransCmp (compareOn toNat))

/-- Comparison equality is actual domain equality. -/
instance : Std.LawfulEqOrd Address where
  eq_of_compare h := toNat_inj.mp (Nat.compare_eq_eq.mp h)

/-- Output length is exactly 20 bytes. -/
theorem size_toBytes (x : Address) : x.toBytes.size = 20 := FixedBytes.size_toBytes x.toFixed

/-- Numeric observation is the big-endian radix-256 fold of its bytes. -/
theorem toNat_eq_fold (x : Address) :
    x.toNat = (Bytes.toList x.toBytes).foldl (fun acc b ↦ 256 * acc + b.toNat) 0 :=
  FixedBytes.toNat_eq_fold x.toFixed

/-- Reconstructing from its byte observer returns the original domain value. -/
theorem ofBytes?_toBytes (x : Address) : ofBytes? x.toBytes = some x := by
  rw [ofBytes?, toBytes, FixedBytes.ofBytes?_toBytes]
  rfl

/-- Success is exactly the required length and identical byte contents. -/
theorem ofBytes?_eq_some_iff {b : Bytes} {x : Address} :
    ofBytes? b = some x ↔ b.size = 20 ∧ x.toBytes = b := by
  rw [ofBytes?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hx⟩
    subst x
    exact FixedBytes.ofBytes?_eq_some_iff.mp hv
  · intro h
    exact ⟨x.toFixed, FixedBytes.ofBytes?_eq_some_iff.mpr h, ofFixed_toFixed x⟩

/-- Length mismatch is the only constructor rejection. -/
theorem ofBytes?_eq_none_iff {b : Bytes} : ofBytes? b = none ↔ b.size ≠ 20 := by
  rw [ofBytes?, Option.map_eq_none_iff, FixedBytes.ofBytes?_eq_none_iff]

/-- Byte contents determine domain values. -/
theorem toBytes_inj {x y : Address} : x.toBytes = y.toBytes ↔ x = y := by
  constructor
  · intro h
    have := congrArg ofBytes? h
    exact Option.some.inj (by simpa only [ofBytes?_toBytes] using this)
  · exact congrArg toBytes

/-- Comparison observes the stable numeric model. -/
theorem compare_toNat (x y : Address) : compare x y = compare x.toNat y.toNat := rfl

/-- Domain ordering is exactly EELS lexical byte ordering. -/
theorem compare_toBytes (x y : Address) :
    compare x y = compare (Bytes.toList x.toBytes) (Bytes.toList y.toBytes) :=
  FixedBytes.compare_toBytes x.toFixed y.toFixed

end Address

namespace Address

/-- Nonprotocol table-support model over all 20 big-endian digits, including leading zeros.
The UInt64 xor/multiply recurrence wraps modulo `2^64` (Q84); no hash query is issued. -/
def tableHashReference (x : Address) : UInt64 :=
  ((List.range 20).map (observationHashByte 20 x.toNat)).foldl
    observationHashStep 14695981039346656037

/-- Stream the digits through the specialized fold with an unboxed accumulator in
the pinned native build. Nat shifts can allocate. -/
def tableHash (x : Address) : UInt64 :=
  observationHashFold (fun i acc ↦ observationHashStep acc (observationHashByte 20 x.toNat i))
    20 0 14695981039346656037

/-- Executable table support equals the complete 20-digit reference on every value. -/
theorem tableHash_eq_reference (x : Address) : tableHash x = tableHashReference x := by
  simpa only [tableHash, tableHashReference, List.foldl_map, List.range_eq_range'] using
    observationHashFold_eq
      (fun i acc ↦ observationHashStep acc (observationHashByte 20 x.toNat i))
      20 0 14695981039346656037

/-- Canonical nonprotocol table support (Q84). Existing actual equality supplies the
lawful hash classes; support collisions are allowed and no protocol query is performed. -/
instance instHashable : Hashable Address where
  hash := tableHash

/-- The canonical Hashable instance exposes the same complete nonprotocol model. -/
theorem hash_eq_reference (x : Address) : hash x = tableHashReference x :=
  tableHash_eq_reference x

end Address

/-- A 32-byte value kept distinct from `FixedBytes 32`; EELS `src/ethereum/crypto/hash.py:19`.
Byte contents give EELS equality across the distinct Lean types. -/
structure Hash32 where
  private ofBitVecRaw ::
  private val : BitVec 256

namespace Hash32

private def toFixed (x : Hash32) : FixedBytes 32 := FixedBytes.ofBitVecRaw x.val

private def ofFixed (x : FixedBytes 32) : Hash32 := ofBitVecRaw x.val

private theorem ofFixed_toFixed (x : Hash32) : ofFixed x.toFixed = x := rfl

/-- Stable big-endian numeric observer. -/
def toNat (x : Hash32) : Nat := x.toFixed.toNat

/-- Exact 32-byte observer, including leading zeros. -/
def toBytes (x : Hash32) : Bytes := x.toFixed.toBytes

/-- Exact-length checked constructor; EELS `src/ethereum/crypto/hash.py:19` and
locked `ethereum_types/bytes.py:29`. Wrong length fails before value decoding. -/
def ofBytes? (b : Bytes) : Option Hash32 := (FixedBytes.ofBytes? b).map ofFixed

/-- The numeric value is below `2^256`. -/
theorem toNat_lt (x : Hash32) : x.toNat < 2 ^ 256 := FixedBytes.toNat_lt x.toFixed

/-- Numeric observations determine domain values. -/
theorem toNat_inj {x y : Hash32} : x.toNat = y.toNat ↔ x = y := by
  constructor
  · intro h
    have hf := FixedBytes.toNat_inj.mp h
    exact congrArg ofFixed hf
  · exact congrArg toNat

/-- Domain equality is decidable through its stable numeric model. -/
instance : DecidableEq Hash32 := fun x y ↦
  decidable_of_iff (x.toNat = y.toNat) toNat_inj

/-- Big-endian numeric ordering, proved lexical on bytes below. -/
instance : Ord Hash32 where
  compare := compareOn toNat

/-- Numeric comparison is reflexive. -/
instance : Std.ReflOrd Hash32 := inferInstanceAs (Std.ReflCmp (compareOn toNat))

/-- Numeric comparison has the correct orientation. -/
instance : Std.OrientedOrd Hash32 := inferInstanceAs (Std.OrientedCmp (compareOn toNat))

/-- Numeric comparison is transitive. -/
instance : Std.TransOrd Hash32 := inferInstanceAs (Std.TransCmp (compareOn toNat))

/-- Comparison equality is actual domain equality. -/
instance : Std.LawfulEqOrd Hash32 where
  eq_of_compare h := toNat_inj.mp (Nat.compare_eq_eq.mp h)

/-- Output length is exactly 32 bytes. -/
theorem size_toBytes (x : Hash32) : x.toBytes.size = 32 := FixedBytes.size_toBytes x.toFixed

/-- Numeric observation is the big-endian radix-256 fold of its bytes. -/
theorem toNat_eq_fold (x : Hash32) :
    x.toNat = (Bytes.toList x.toBytes).foldl (fun acc b ↦ 256 * acc + b.toNat) 0 :=
  FixedBytes.toNat_eq_fold x.toFixed

/-- Reconstructing from its byte observer returns the original domain value. -/
theorem ofBytes?_toBytes (x : Hash32) : ofBytes? x.toBytes = some x := by
  rw [ofBytes?, toBytes, FixedBytes.ofBytes?_toBytes]
  rfl

/-- Success is exactly the required length and identical byte contents. -/
theorem ofBytes?_eq_some_iff {b : Bytes} {x : Hash32} :
    ofBytes? b = some x ↔ b.size = 32 ∧ x.toBytes = b := by
  rw [ofBytes?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hx⟩
    subst x
    exact FixedBytes.ofBytes?_eq_some_iff.mp hv
  · intro h
    exact ⟨x.toFixed, FixedBytes.ofBytes?_eq_some_iff.mpr h, ofFixed_toFixed x⟩

/-- Length mismatch is the only constructor rejection. -/
theorem ofBytes?_eq_none_iff {b : Bytes} : ofBytes? b = none ↔ b.size ≠ 32 := by
  rw [ofBytes?, Option.map_eq_none_iff, FixedBytes.ofBytes?_eq_none_iff]

/-- Byte contents determine domain values. -/
theorem toBytes_inj {x y : Hash32} : x.toBytes = y.toBytes ↔ x = y := by
  constructor
  · intro h
    have := congrArg ofBytes? h
    exact Option.some.inj (by simpa only [ofBytes?_toBytes] using this)
  · exact congrArg toBytes

/-- Comparison observes the stable numeric model. -/
theorem compare_toNat (x y : Hash32) : compare x y = compare x.toNat y.toNat := rfl

/-- Domain ordering is exactly EELS lexical byte ordering. -/
theorem compare_toBytes (x y : Hash32) :
    compare x y = compare (Bytes.toList x.toBytes) (Bytes.toList y.toBytes) :=
  FixedBytes.compare_toBytes x.toFixed y.toFixed

/-- Forget only the hash domain distinction, retaining the same 32 bytes. -/
def toBytes32 (x : Hash32) : Bytes32 := x.toFixed

/-- Introduce only the hash domain distinction, retaining the same 32 bytes. -/
def ofBytes32 (x : Bytes32) : Hash32 := ofFixed x

/-- Removing the domain distinction after adding it returns the original bytes. -/
theorem toBytes32_ofBytes32 (x : Bytes32) : (ofBytes32 x).toBytes32 = x := rfl

/-- Adding the domain distinction after removing it returns the original hash. -/
theorem ofBytes32_toBytes32 (x : Hash32) : ofBytes32 x.toBytes32 = x := rfl

/-- Forgetting the domain distinction preserves byte contents. -/
theorem toBytes_toBytes32 (x : Hash32) : x.toBytes32.toBytes = x.toBytes := rfl

/-- Adding the domain distinction preserves byte contents. -/
theorem toBytes_ofBytes32 (x : Bytes32) : (ofBytes32 x).toBytes = x.toBytes := rfl

/-- Forgetting the domain distinction preserves the numeric model. -/
theorem toNat_toBytes32 (x : Hash32) : x.toBytes32.toNat = x.toNat := rfl

/-- Adding the domain distinction preserves the numeric model. -/
theorem toNat_ofBytes32 (x : Bytes32) : (ofBytes32 x).toNat = x.toNat := rfl

/-! ### Nonprotocol hash-table support (DECISIONS Q51) -/

/-- Nonprotocol support hash: fold all 32 big-endian digits of the complete numeric
observer, including leading zeros. UInt64 xor/multiply arithmetic wraps modulo `2^64`.
This model promises neither injectivity nor cryptographic security or distribution. -/
def tableHashReference (x : Hash32) : UInt64 :=
  ((List.range 32).map (observationHashByte 32 x.toNat)).foldl observationHashStep
    14695981039346656037

/-- Byte `index` of `word`, counting from the most significant byte. -/
private def tableWordByte (word : UInt64) (index : Nat) : UInt8 :=
  (word >>> UInt64.ofNat (8 * (7 - index))).toUInt8

/-- A byte of a truncated word is the corresponding byte of the full Nat observer. -/
private theorem tableWordByte_eq (value offset index : Nat) (inside : index < 8) :
    tableWordByte (UInt64.ofNat (value >>> offset)) index =
      UInt8.ofNat (value >>> (offset + 8 * (7 - index))) := by
  let digitOffset := 8 * (7 - index)
  have withinWord : digitOffset ≤ 56 := by
    dsimp [digitOffset]
    omega
  apply UInt8.toNat.inj
  change ((UInt64.ofNat (value >>> offset) >>> UInt64.ofNat digitOffset).toUInt8).toNat =
    (UInt8.ofNat (value >>> (offset + digitOffset))).toNat
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : digitOffset < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : digitOffset < 64), Nat.shiftRight_add]
  simp only [Nat.shiftRight_eq_div_pow]
  have split : (2 : Nat) ^ 64 = 2 ^ digitOffset * 2 ^ (64 - digitOffset) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : digitOffset ≤ 64)]
  rw [split, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 8 ≤ 64 - digitOffset))]

/-- Fold the eight bytes of one word into the accumulator in big-endian order. -/
@[inline] private def tableWordFold (word : UInt64) (acc : UInt64) : UInt64 :=
  observationHashFold (fun i a ↦ observationHashStep a (tableWordByte word i)) 8 0 acc

/-- Fold word `group` of the observer, counting from the most significant word. -/
@[inline] private def tableWord (value group : Nat) (acc : UInt64) : UInt64 :=
  tableWordFold (UInt64.ofNat (value >>> (64 * (3 - group)))) acc

/-- Fold four 64-bit words from most significant to least significant, processing each word's
eight bytes in big-endian order. -/
def tableHash (x : Hash32) : UInt64 :=
  let digits := x.toNat
  let first := tableWord digits 0 14695981039346656037
  let second := tableWord digits 1 first
  let third := tableWord digits 2 second
  tableWord digits 3 third

/-- Word `group` folds the eight reference digit positions starting at `8 * group`. -/
private theorem tableWord_eq (value group : Nat) (valid : group < 4) (acc : UInt64) :
    tableWord value group acc =
      ((List.range' (8 * group) 8).map (observationHashByte 32 value)).foldl
        observationHashStep acc := by
  rw [tableWord, tableWordFold, observationHashFold_eq, ← List.foldl_map,
    ← List.range_eq_range', List.range'_eq_map_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro index member
  have inside := List.mem_range.mp member
  rw [tableWordByte_eq _ _ _ inside]
  change UInt8.ofNat (value >>> (64 * (3 - group) + 8 * (7 - index))) =
    UInt8.ofNat (value >>> (8 * (32 - 1 - (8 * group + index))))
  have position : 64 * (3 - group) + 8 * (7 - index) = 8 * (32 - 1 - (8 * group + index)) := by
    omega
  rw [position]

/-- The executable table support equals its complete 32-digit reference on every value. -/
theorem tableHash_eq_reference (x : Hash32) : tableHash x = tableHashReference x := by
  have ordered : List.range' 0 32 =
      List.range' 0 8 ++ List.range' 8 8 ++ List.range' 16 8 ++ List.range' 24 8 := by decide
  rw [tableHashReference, List.range_eq_range', ordered]
  simp only [tableHash, tableWord_eq x.toNat 3 (by decide), tableWord_eq x.toNat 2 (by decide),
    tableWord_eq x.toNat 1 (by decide), tableWord_eq x.toNat 0 (by decide), List.map_append,
    List.foldl_append]

/-- Hash-table support only. Actual equality supplies the generic lawful hash instances;
this instance performs no protocol hash query and allows support-hash collisions. -/
instance : Hashable Hash32 where
  hash := tableHash

/-- Hashable exposes the same nonprotocol model as the executable support function. -/
theorem hash_eq_reference (x : Hash32) : hash x = tableHashReference x :=
  tableHash_eq_reference x

end Hash32

/-- State root hash domain; EELS `src/ethereum/state.py:28`. -/
abbrev Root := Hash32
/-- Versioned hash domain; EELS `src/ethereum/forks/amsterdam/fork_types.py:32`. -/
abbrev VersionedHash := Hash32

/-- Lexicographic order on slot keys: address first, then slot (F19). -/
instance : Ord (Address × Bytes32) := lexOrd

/-- Slot-key comparison is lexical in its component orders. -/
theorem compare_address_slot_eq_then (x y : Address × Bytes32) :
    compare x y = (compare x.1 y.1).then (compare x.2 y.2) := rfl

/-- Slot-key comparison observes lexical address and slot byte contents. -/
theorem compare_address_slot_toBytes (x y : Address × Bytes32) :
    compare x y =
      (compare (Bytes.toList x.1.toBytes) (Bytes.toList y.1.toBytes)).then
        (compare (Bytes.toList x.2.toBytes) (Bytes.toList y.2.toBytes)) := by
  rw [compare_address_slot_eq_then, Address.compare_toBytes, FixedBytes.compare_toBytes]

end STFSpec.Base
