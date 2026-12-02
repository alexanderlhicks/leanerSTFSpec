/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import Mathlib.NumberTheory.LucasPrimality
import STFSpec.Field.Moduli

/-!
# Primality of the eight field moduli

The certificate table checks Lucas witnesses and complete factorizations of
each candidate minus one. Its ordinary Lean proof establishes the eight
`Nat.Prime` facts about the public core moduli.

Library `EthFieldMathlib`.
Spec guidance: `STFSpec/informal/modules/EthFieldMathlib.md` §§2 and 5.
-/

namespace STFSpec.Field

-- Reduce each intermediate power modulo p, with one recursive call per bit.
private def residue (p a e : Nat) : Nat → Nat
  | 0 => 1 % p
  | fuel + 1 =>
    let half := residue p a (e / 2) fuel
    let square := (half * half) % p
    if e % 2 = 0 then square else (square * (a % p)) % p

private theorem residue_eq (p a e fuel : Nat) (bounded : e < 2 ^ fuel) :
    residue p a e fuel = a ^ e % p := by
  induction fuel generalizing e with
  | zero =>
    have empty : e = 0 := by simpa using bounded
    simp [empty, residue]
  | succ fuel ih =>
    have halfBound : e / 2 < 2 ^ fuel := by
      rw [Nat.pow_succ] at bounded
      omega
    rw [residue, ih (e / 2) halfBound]
    have square : (a ^ (e / 2) % p * (a ^ (e / 2) % p)) % p = a ^ (e / 2 + e / 2) % p := by
      rw [← Nat.mul_mod, ← Nat.pow_add]
    rw [square]
    split
    next bit =>
      have exponent : e / 2 + e / 2 = e := by omega
      rw [exponent]
    next bit =>
      have exponent : (e / 2 + e / 2).succ = e := by omega
      rw [← Nat.mul_mod, ← Nat.pow_succ, exponent]

private theorem cast_residue (p a e fuel : Nat) (bounded : e < 2 ^ fuel) :
    (residue p a e fuel : ZMod p) = (a : ZMod p) ^ e := by
  rw [residue_eq p a e fuel bounded, ZMod.natCast_mod, Nat.cast_pow]

private theorem mem_of_prime_dvd_product {q : Nat} (prime : Nat.Prime q) (factors : List Nat)
    (primeFactors : ∀ f ∈ factors, Nat.Prime f) (divides : q ∣ factors.prod) :
    q ∈ factors := by
  induction factors with
  | nil => exact False.elim (prime.not_dvd_one divides)
  | cons first rest ih =>
    rw [List.prod_cons, prime.dvd_mul] at divides
    rcases divides with head | tail
    · have eq := (Nat.prime_dvd_prime_iff_eq prime (primeFactors first (by simp))).mp head
      exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons.mpr (.inr (ih (fun f mem => primeFactors f (List.mem_cons_of_mem _ mem)) tail))

private theorem certify (p a fuel : Nat) (bounded : p - 1 < 2 ^ fuel) (factors : List Nat)
    (product : factors.prod = p - 1) (primeFactors : ∀ f ∈ factors, Nat.Prime f)
    (power : residue p a (p - 1) fuel = 1)
    (checks : factors.all (fun q => decide (residue p a ((p - 1) / q) fuel % p ≠ 1 % p)) = true) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_residue p a (p - 1) fuel bounded, power, Nat.cast_one]
  · intro q prime divides equality
    have mem := mem_of_prime_dvd_product prime factors primeFactors (product ▸ divides)
    have check := List.all_eq_true.mp checks q mem
    have smaller : (p - 1) / q < 2 ^ fuel := (Nat.div_le_self _ _).trans_lt bounded
    have residueEq : (residue p a ((p - 1) / q) fuel : ZMod p) = ((1 : Nat) : ZMod p) := by
      rw [cast_residue _ _ _ _ smaller, Nat.cast_one]
      exact equality
    exact of_decide_eq_true check ((ZMod.natCast_eq_natCast_iff' _ _ _).mp residueEq)

-- Each row gives the candidate, its Lucas witness, the exponent bit bound and
-- the prime factors of candidate minus one, including multiplicity.
private structure Candidate where
  value : Nat
  witness : Nat
  bits : Nat
  factors : List Nat

private def available (known : List Nat) (p : Nat) : Bool :=
  if p < 101 then decide (Nat.Prime p) else known.contains p

private theorem available_prime (known : List Nat) (p : Nat)
    (knownPrimes : ∀ q ∈ known, Nat.Prime q) (checked : available known p = true) :
    Nat.Prime p := by
  unfold available at checked
  split at checked
  · exact of_decide_eq_true checked
  · exact knownPrimes p (List.contains_iff_mem.mp checked)

private def Candidate.valid (node : Candidate) (known : List Nat) : Bool :=
  decide (node.factors.prod = node.value - 1) &&
  (decide (node.value - 1 < 2 ^ node.bits) &&
  (node.factors.all (available known) &&
  (decide (residue node.value node.witness (node.value - 1) node.bits = 1) &&
    node.factors.all (fun q => decide (residue node.value node.witness ((node.value - 1) / q) node.bits %
      node.value ≠ 1 % node.value)))))

private theorem Candidate.prime (node : Candidate) (known : List Nat)
    (knownPrimes : ∀ q ∈ known, Nat.Prime q) (checked : node.valid known = true) :
    Nat.Prime node.value := by
  simp only [Candidate.valid, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨prod, bound, candidates, power, witnesses⟩ := checked
  exact certify node.value node.witness node.bits bound node.factors prod
    (fun q mem => available_prime known q knownPrimes (List.all_eq_true.mp candidates q mem)) power witnesses

-- Larger factors must be certified by an earlier row.
private def checkTable (known : List Nat) : List Candidate → Bool
  | [] => true
  | node :: rest => node.valid known && checkTable (node.value :: known) rest

private theorem table_prime (nodes : List Candidate) (known : List Nat)
    (knownPrimes : ∀ q ∈ known, Nat.Prime q) (checked : checkTable known nodes = true)
    (p : Nat) (mem : p ∈ nodes.map Candidate.value) : Nat.Prime p := by
  induction nodes generalizing known with
  | nil => simp at mem
  | cons node rest ih =>
    simp only [checkTable, Bool.and_eq_true] at checked
    obtain ⟨checkedNode, checkedRest⟩ := checked
    have head := node.prime known knownPrimes checkedNode
    rw [List.map_cons, List.mem_cons] at mem
    rcases mem with rfl | tail
    · exact head
    · apply ih (node.value :: known) _ checkedRest tail
      intro q present
      rcases List.mem_cons.mp present with rfl | previous
      · exact head
      · exact knownPrimes q previous

private def certificates : List Candidate := [
  ⟨101, 2, 7, [2, 2, 5, 5]⟩,
  ⟨103, 5, 7, [2, 3, 17]⟩,
  ⟨107, 2, 7, [2, 53]⟩,
  ⟨109, 6, 7, [2, 2, 3, 3, 3]⟩,
  ⟨113, 3, 7, [2, 2, 2, 2, 7]⟩,
  ⟨127, 3, 7, [2, 3, 3, 7]⟩,
  ⟨131, 2, 8, [2, 5, 13]⟩,
  ⟨137, 3, 8, [2, 2, 2, 17]⟩,
  ⟨149, 2, 8, [2, 2, 37]⟩,
  ⟨151, 6, 8, [2, 3, 5, 5]⟩,
  ⟨157, 5, 8, [2, 2, 3, 13]⟩,
  ⟨173, 2, 8, [2, 2, 43]⟩,
  ⟨179, 2, 8, [2, 89]⟩,
  ⟨181, 2, 8, [2, 2, 3, 3, 5]⟩,
  ⟨191, 19, 8, [2, 5, 19]⟩,
  ⟨197, 2, 8, [2, 2, 7, 7]⟩,
  ⟨199, 3, 8, [2, 3, 3, 11]⟩,
  ⟨223, 3, 8, [2, 3, 37]⟩,
  ⟨229, 6, 8, [2, 2, 3, 19]⟩,
  ⟨233, 3, 8, [2, 2, 2, 29]⟩,
  ⟨239, 7, 8, [2, 7, 17]⟩,
  ⟨241, 7, 8, [2, 2, 2, 2, 3, 5]⟩,
  ⟨257, 3, 9, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨263, 5, 9, [2, 131]⟩,
  ⟨271, 6, 9, [2, 3, 3, 3, 5]⟩,
  ⟨281, 3, 9, [2, 2, 2, 5, 7]⟩,
  ⟨293, 2, 9, [2, 2, 73]⟩,
  ⟨311, 17, 9, [2, 5, 31]⟩,
  ⟨313, 10, 9, [2, 2, 2, 3, 13]⟩,
  ⟨337, 10, 9, [2, 2, 2, 2, 3, 7]⟩,
  ⟨359, 7, 9, [2, 179]⟩,
  ⟨373, 2, 9, [2, 2, 3, 31]⟩,
  ⟨379, 2, 9, [2, 3, 3, 3, 7]⟩,
  ⟨409, 21, 9, [2, 2, 2, 3, 17]⟩,
  ⟨419, 2, 9, [2, 11, 19]⟩,
  ⟨443, 2, 9, [2, 13, 17]⟩,
  ⟨449, 3, 9, [2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨461, 2, 9, [2, 2, 5, 23]⟩,
  ⟨467, 2, 9, [2, 233]⟩,
  ⟨491, 2, 9, [2, 5, 7, 7]⟩,
  ⟨523, 2, 10, [2, 3, 3, 29]⟩,
  ⟨631, 3, 10, [2, 3, 3, 5, 7]⟩,
  ⟨641, 3, 10, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨661, 2, 10, [2, 2, 3, 5, 11]⟩,
  ⟨727, 5, 10, [2, 3, 11, 11]⟩,
  ⟨757, 2, 10, [2, 2, 3, 3, 3, 7]⟩,
  ⟨797, 2, 10, [2, 2, 199]⟩,
  ⟨823, 3, 10, [2, 3, 137]⟩,
  ⟨853, 2, 10, [2, 2, 3, 71]⟩,
  ⟨887, 5, 10, [2, 443]⟩,
  ⟨911, 17, 10, [2, 5, 7, 13]⟩,
  ⟨919, 7, 10, [2, 3, 3, 3, 17]⟩,
  ⟨941, 2, 10, [2, 2, 5, 47]⟩,
  ⟨947, 2, 10, [2, 11, 43]⟩,
  ⟨971, 6, 10, [2, 5, 97]⟩,
  ⟨983, 5, 10, [2, 491]⟩,
  ⟨1087, 3, 11, [2, 3, 181]⟩,
  ⟨1151, 17, 11, [2, 5, 5, 23]⟩,
  ⟨1201, 11, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨1231, 3, 11, [2, 3, 5, 41]⟩,
  ⟨1297, 10, 11, [2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨1327, 3, 11, [2, 3, 13, 17]⟩,
  ⟨1373, 2, 11, [2, 2, 7, 7, 7]⟩,
  ⟨1409, 3, 11, [2, 2, 2, 2, 2, 2, 2, 11]⟩,
  ⟨1453, 2, 11, [2, 2, 3, 11, 11]⟩,
  ⟨1511, 11, 11, [2, 5, 151]⟩,
  ⟨1531, 2, 11, [2, 3, 3, 5, 17]⟩,
  ⟨1607, 5, 11, [2, 11, 73]⟩,
  ⟨1627, 3, 11, [2, 3, 271]⟩,
  ⟨1637, 2, 11, [2, 2, 409]⟩,
  ⟨1871, 14, 11, [2, 5, 11, 17]⟩,
  ⟨2011, 3, 11, [2, 3, 5, 67]⟩,
  ⟨2221, 2, 12, [2, 2, 3, 5, 37]⟩,
  ⟨2411, 6, 12, [2, 5, 241]⟩,
  ⟨2621, 2, 12, [2, 2, 5, 131]⟩,
  ⟨2657, 3, 12, [2, 2, 2, 2, 2, 83]⟩,
  ⟨2731, 3, 12, [2, 3, 5, 7, 13]⟩,
  ⟨2741, 2, 12, [2, 2, 5, 137]⟩,
  ⟨2861, 2, 12, [2, 2, 5, 11, 13]⟩,
  ⟨3023, 5, 12, [2, 1511]⟩,
  ⟨3373, 5, 12, [2, 2, 3, 281]⟩,
  ⟨3407, 5, 12, [2, 13, 131]⟩,
  ⟨3557, 2, 12, [2, 2, 7, 127]⟩,
  ⟨3677, 2, 12, [2, 2, 919]⟩,
  ⟨3691, 2, 12, [2, 3, 3, 5, 41]⟩,
  ⟨3769, 7, 12, [2, 2, 2, 3, 157]⟩,
  ⟨4051, 10, 12, [2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨4349, 2, 13, [2, 2, 1087]⟩,
  ⟨4423, 3, 13, [2, 3, 11, 67]⟩,
  ⟨4999, 3, 13, [2, 3, 7, 7, 17]⟩,
  ⟨5323, 5, 13, [2, 3, 887]⟩,
  ⟨5501, 2, 13, [2, 2, 5, 5, 5, 11]⟩,
  ⟨7577, 3, 13, [2, 2, 2, 947]⟩,
  ⟨7723, 3, 13, [2, 3, 3, 3, 11, 13]⟩,
  ⟨8101, 6, 13, [2, 2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨9349, 2, 14, [2, 2, 3, 19, 41]⟩,
  ⟨9547, 2, 14, [2, 3, 37, 43]⟩,
  ⟨10177, 7, 14, [2, 2, 2, 2, 2, 2, 3, 53]⟩,
  ⟨11003, 2, 14, [2, 5501]⟩,
  ⟨13327, 3, 14, [2, 3, 2221]⟩,
  ⟨13441, 11, 14, [2, 2, 2, 2, 2, 2, 2, 3, 5, 7]⟩,
  ⟨16447, 3, 15, [2, 3, 2741]⟩,
  ⟨16699, 3, 15, [2, 3, 11, 11, 23]⟩,
  ⟨16879, 3, 15, [2, 3, 29, 97]⟩,
  ⟨17449, 14, 15, [2, 2, 2, 3, 727]⟩,
  ⟨18169, 11, 15, [2, 2, 2, 3, 757]⟩,
  ⟨18329, 3, 15, [2, 2, 2, 29, 79]⟩,
  ⟨20113, 10, 15, [2, 2, 2, 2, 3, 419]⟩,
  ⟨20921, 3, 15, [2, 2, 2, 5, 523]⟩,
  ⟨20963, 2, 15, [2, 47, 223]⟩,
  ⟨24809, 6, 15, [2, 2, 2, 7, 443]⟩,
  ⟨28181, 2, 15, [2, 2, 5, 1409]⟩,
  ⟨38189, 2, 16, [2, 2, 9547]⟩,
  ⟨41201, 3, 16, [2, 2, 2, 2, 5, 5, 103]⟩,
  ⟨41927, 5, 16, [2, 20963]⟩,
  ⟨43591, 11, 16, [2, 3, 5, 1453]⟩,
  ⟨47737, 5, 16, [2, 2, 2, 3, 3, 3, 13, 17]⟩,
  ⟨65537, 3, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨78283, 3, 17, [2, 3, 3, 4349]⟩,
  ⟨85831, 3, 17, [2, 3, 5, 2861]⟩,
  ⟨93001, 14, 17, [2, 2, 2, 3, 5, 5, 5, 31]⟩,
  ⟨96557, 2, 17, [2, 2, 101, 239]⟩,
  ⟨104471, 11, 17, [2, 5, 31, 337]⟩,
  ⟨110573, 3, 17, [2, 2, 7, 11, 359]⟩,
  ⟨120233, 3, 17, [2, 2, 2, 7, 19, 113]⟩,
  ⟨125527, 5, 17, [2, 3, 20921]⟩,
  ⟨126241, 7, 17, [2, 2, 2, 2, 2, 3, 5, 263]⟩,
  ⟨155317, 5, 18, [2, 2, 3, 7, 43, 43]⟩,
  ⟨237073, 15, 18, [2, 2, 2, 2, 3, 11, 449]⟩,
  ⟨305873, 3, 19, [2, 2, 2, 2, 7, 2731]⟩,
  ⟨327599, 19, 19, [2, 19, 37, 233]⟩,
  ⟨421987, 2, 19, [2, 3, 53, 1327]⟩,
  ⟨490463, 14, 19, [2, 7, 53, 661]⟩,
  ⟨582767, 5, 20, [2, 67, 4349]⟩,
  ⟨609743, 5, 20, [2, 7, 97, 449]⟩,
  ⟨704251, 2, 20, [2, 3, 3, 5, 5, 5, 313]⟩,
  ⟨755057, 3, 20, [2, 2, 2, 2, 41, 1151]⟩,
  ⟨859267, 2, 20, [2, 3, 3, 47737]⟩,
  ⟨906349, 2, 20, [2, 2, 3, 47, 1607]⟩,
  ⟨1206781, 10, 21, [2, 2, 3, 5, 20113]⟩,
  ⟨1593227, 2, 21, [2, 19, 41927]⟩,
  ⟨1627771, 3, 21, [2, 3, 5, 29, 1871]⟩,
  ⟨1686913, 10, 21, [2, 2, 2, 2, 2, 2, 2, 3, 23, 191]⟩,
  ⟨1853641, 17, 21, [2, 2, 2, 3, 3, 5, 19, 271]⟩,
  ⟨2508409, 11, 22, [2, 2, 2, 3, 3, 3, 3, 7, 7, 79]⟩,
  ⟨2529403, 2, 22, [2, 3, 23, 18329]⟩,
  ⟨2653753, 5, 22, [2, 2, 2, 3, 110573]⟩,
  ⟨3969899, 2, 22, [2, 19, 104471]⟩,
  ⟨4562087, 5, 23, [2, 17, 109, 1231]⟩,
  ⟨4681609, 23, 23, [2, 2, 2, 3, 97, 2011]⟩,
  ⟨6700417, 5, 23, [2, 2, 2, 2, 2, 2, 2, 3, 17449]⟩,
  ⟨7240687, 3, 23, [2, 3, 1206781]⟩,
  ⟨9350987, 2, 24, [2, 17, 229, 1201]⟩,
  ⟨13331831, 13, 24, [2, 5, 971, 1373]⟩,
  ⟨44706919, 6, 26, [2, 3, 797, 9349]⟩,
  ⟨51376543, 3, 26, [2, 3, 7, 151, 8101]⟩,
  ⟨52437899, 2, 26, [2, 43, 609743]⟩,
  ⟨63690073, 7, 26, [2, 2, 2, 3, 2653753]⟩,
  ⟨107590001, 3, 27, [2, 2, 2, 2, 5, 5, 5, 5, 7, 29, 53]⟩,
  ⟨173171039, 13, 28, [2, 73, 89, 13327]⟩,
  ⟨187019741, 2, 28, [2, 2, 5, 9350987]⟩,
  ⟨191039911, 3, 28, [2, 3, 5, 41, 155317]⟩,
  ⟨204061199, 11, 28, [2, 11, 23, 107, 3769]⟩,
  ⟨254760293, 2, 28, [2, 2, 63690073]⟩,
  ⟨311245691, 2, 29, [2, 5, 7, 17, 29, 29, 311]⟩,
  ⟨405928799, 22, 29, [2, 11, 3691, 4999]⟩,
  ⟨475709467, 2, 29, [2, 3, 47, 1686913]⟩,
  ⟨545358713, 5, 30, [2, 2, 2, 41, 59, 28181]⟩,
  ⟨622491383, 5, 30, [2, 311245691]⟩,
  ⟨639533339, 2, 30, [2, 229, 853, 1637]⟩,
  ⟨927093389, 3, 30, [2, 2, 13, 409, 43591]⟩,
  ⟨1263766531, 10, 31, [2, 3, 5, 13, 911, 3557]⟩,
  ⟨11465965001, 3, 34, [2, 2, 2, 5, 5, 5, 5, 7, 327599]⟩,
  ⟨12048837557, 2, 34, [2, 2, 7, 7, 661, 93001]⟩,
  ⟨13090036741, 10, 34, [2, 2, 3, 5, 11, 47, 421987]⟩,
  ⟨34282281433, 17, 35, [2, 2, 2, 3, 7, 204061199]⟩,
  ⟨35385462869, 2, 36, [2, 2, 7, 1263766531]⟩,
  ⟨43670061551, 7, 36, [2, 5, 5, 17, 51376543]⟩,
  ⟨66417393611, 6, 36, [2, 5, 53, 173, 197, 3677]⟩,
  ⟨297159362677, 2, 39, [2, 2, 3, 3, 11, 461, 1627771]⟩,
  ⟨1002328039319, 19, 40, [2, 126241, 3969899]⟩,
  ⟨5156902474397, 2, 43, [2, 2, 107, 12048837557]⟩,
  ⟨9272813673901, 2, 44, [2, 2, 3, 5, 5, 7, 7577, 582767]⟩,
  ⟨11290956913871, 13, 44, [2, 5, 17, 66417393611]⟩,
  ⟨64881703735777, 5, 46, [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 927093389]⟩,
  ⟨1670836401704629, 2, 51, [2, 2, 3, 3, 3, 3, 5156902474397]⟩,
  ⟨1928745244171409, 3, 51, [2, 2, 2, 2, 13, 9272813673901]⟩,
  ⟨2480874801745591, 6, 52, [2, 3, 3, 5, 19, 41, 35385462869]⟩,
  ⟨46076956964474543, 5, 56, [2, 23, 18169, 78283, 704251]⟩,
  ⟨65865678001877903, 5, 56, [2, 83, 379, 1637, 639533339]⟩,
  ⟨107361793816595537, 3, 57, [2, 2, 2, 2, 16699, 85831, 4681609]⟩,
  ⟨173378833005251801, 6, 58, [2, 2, 2, 5, 5, 2621, 24809, 13331831]⟩,
  ⟨208150935158385979, 2, 58, [2, 3, 11, 43, 127, 3023, 191039911]⟩,
  ⟨7259797099061183477, 2, 63, [2, 2, 941, 1928745244171409]⟩,
  ⟨174723607534414371449, 3, 68, [2, 2, 2, 17, 59, 4051, 120233, 44706919]⟩,
  ⟨2584487767265781317813, 2, 72, [2, 2, 89, 7259797099061183477]⟩,
  ⟨3819663927398918131021, 6, 72, [2, 2, 3, 3, 5, 19, 113, 755057, 13090036741]⟩,
  ⟨22149492674086928081353, 5, 75, [2, 2, 2, 3, 5323, 173378833005251801]⟩,
  ⟨92691255082156974996979, 3, 77, [2, 3, 31, 467, 16447, 64881703735777]⟩,
  ⟨132896956044521568488119, 6, 77, [2, 3, 22149492674086928081353]⟩,
  ⟨2624747550333869278416773953, 7, 92, [2, 2, 2, 2, 2, 2, 3, 3, 1297, 16879, 208150935158385979]⟩,
  ⟨13818364434197438864469338081, 3, 94, [2, 2, 2, 2, 2, 5, 823, 1593227, 65865678001877903]⟩,
  ⟨29047611873442575647497758179, 2, 95, [2, 293, 305873, 545358713, 297159362677]⟩,
  ⟨341948486974166000522343609283189, 2, 109, [2, 2, 3, 3, 3, 109, 29047611873442575647497758179]⟩,
  ⟨1125266252156850182658904441386709967, 5, 120, [2, 3373, 43670061551, 3819663927398918131021]⟩,
  ⟨255515944373312847190720520512484175977, 3, 128,
    [2, 2, 2, 7, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001]⟩,
  ⟨13427688667394608761327070753331941386769, 17, 134,
    [2, 2, 2, 2, 3, 7, 11, 1853641, 4562087, 173171039, 2480874801745591]⟩,
  ⟨774023187263532362759620327192479577272145303, 3, 150,
    [2, 3, 3, 2411, 34282281433, 11290956913871, 46076956964474543]⟩,
  ⟨835945042244614951780389953367877943453916927241, 11, 160,
    [2, 2, 2, 3, 3, 3, 5, 774023187263532362759620327192479577272145303]⟩,
  ⟨15778400344354997994418419698270088123916926905054652752758194827714659, 2, 234,
    [2, 3, 53, 475709467, 92691255082156974996979, 1125266252156850182658904441386709967]⟩,
  ⟨205115282021455665897114700593932402728804164701536103180137503955397371, 10, 237,
    [2, 3, 5, 29, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977]⟩,
  ⟨21888242871839275222246405745257275088548364400416034343698204186575808495617, 5, 254,
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 13,
      29, 983, 11003, 237073, 405928799, 1670836401704629, 13818364434197438864469338081]⟩,
  ⟨21888242871839275222246405745257275088696311157297823662689037894645226208583, 3, 254,
    [2, 3, 3, 13, 29, 67, 229, 311, 983, 11003, 405928799, 11465965001,
      13427688667394608761327070753331941386769]⟩,
  ⟨52435875175126190479447740508185965837690552500527637822603658699938581184513, 7, 255,
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
      3, 11, 19, 10177, 125527, 859267, 906349, 906349, 2508409, 2529403, 52437899, 254760293,
      254760293]⟩,
  ⟨115792089210356248762697446949407573529996955224135760342422259061068512044369, 7, 256,
    [2, 2, 2, 2, 3, 71, 131, 373, 3407, 17449, 38189, 187019741, 622491383, 1002328039319,
      2624747550333869278416773953]⟩,
  ⟨115792089210356248762697446949407573530086143415290314195533631308867097853951, 6, 256,
    [2, 3, 5, 5, 17, 257, 641, 1531, 65537, 490463, 6700417,
      835945042244614951780389953367877943453916927241]⟩,
  ⟨115792089237316195423570985008687907852837564279074904382605163141518161494337, 7, 256,
    [2, 2, 2, 2, 2, 2, 3, 149, 631, 107361793816595537, 174723607534414371449,
      341948486974166000522343609283189]⟩,
  ⟨115792089237316195423570985008687907853269984665640564039457584007908834671663, 3, 256,
    [2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371]⟩,
  ⟨4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787, 2, 381,
    [2, 3, 3, 11, 23, 47, 10177, 859267, 52437899, 2584487767265781317813,
      15778400344354997994418419698270088123916926905054652752758194827714659]⟩
]

-- Keep the kernel normalization budget for the complete table local.
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 512 in
private theorem certificates_checked : checkTable [] certificates = true := by decide

/-- The BN254 base modulus is prime. -/
theorem Bn254.q_prime : Nat.Prime Bn254.q :=
  table_prime certificates [] (by simp) certificates_checked Bn254.q (by decide)

/-- The BN254 scalar modulus is prime. -/
theorem Bn254.r_prime : Nat.Prime Bn254.r :=
  table_prime certificates [] (by simp) certificates_checked Bn254.r (by decide)

/-- The BLS12-381 base modulus is prime. -/
theorem Bls12381.q_prime : Nat.Prime Bls12381.q :=
  table_prime certificates [] (by simp) certificates_checked Bls12381.q (by decide)

/-- The BLS12-381 scalar modulus is prime. -/
theorem Bls12381.r_prime : Nat.Prime Bls12381.r :=
  table_prime certificates [] (by simp) certificates_checked Bls12381.r (by decide)

/-- The secp256k1 base modulus is prime. -/
theorem Secp256k1.p_prime : Nat.Prime Secp256k1.p :=
  table_prime certificates [] (by simp) certificates_checked Secp256k1.p (by decide)

/-- The secp256k1 scalar modulus is prime. -/
theorem Secp256k1.n_prime : Nat.Prime Secp256k1.n :=
  table_prime certificates [] (by simp) certificates_checked Secp256k1.n (by decide)

/-- The P-256 base modulus is prime. -/
theorem P256.p_prime : Nat.Prime P256.p :=
  table_prime certificates [] (by simp) certificates_checked P256.p (by decide)

/-- The P-256 scalar modulus is prime. -/
theorem P256.n_prime : Nat.Prime P256.n :=
  table_prime certificates [] (by simp) certificates_checked P256.n (by decide)

end STFSpec.Field
