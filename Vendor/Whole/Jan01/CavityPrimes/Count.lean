import Vendor.Whole.Jan01.EichlerTrace.Defs

/-!
# `Tr B(64) = 144` at exactly two prime levels, 167 and 431

The second reading of new-physics `fresh_start` (`dag/plans/2027-01-01_fresh_start_second_reading.md`, item 2): the notes
(insights.md:16–26, 37:61) and the thesis (ch. 5 l.2113, "the unique prime") say that `N_{B₆} = Tr T₆₄ = 144` holds at 167 alone,
and the tree proves it at four levels (`RH.ThesisCh5.VacuumPrime.cavity_lock`: 144, 117, 159, 141 at 167, 163, 173, 181). Over
every prime it is false: 431 has it too.

* **`cavity_primes`**: for every prime `p ≥ 5`, Eichler's sum `Σ_{s² ≤ 256} H_p(256 − s²)` (`RH.EichlerTrace.eichlerSumP p 64`)
  is `144` exactly at `p = 167` and `p = 431`. It is `Tr B(64)` for the definite quaternion algebra ramified at `p` by the
  tree's `eichler_trace_formula` (`CavityPrimes.Join`).
* The proof: every `H_p(N) ≥ 0` and the two scalar traces `s = ±16` give `(p − 1)/12` (`eichlerSumP_ge`), so `p ≤ 1729`. Below
  that: the reduced forms of the 31 discriminants `−(256 − s²)`, `|s| ≤ 15`, do not depend on `p`; the kernel lists them once,
  234 forms with their weights `1/u` and orders `−e` (`forms_mid`), so `Tr B(64) = (p − 1)/12 + Σ w (1 − {O_e/p})/2` for every
  `p` (`eichlerSumP_64`); then it evaluates that at the 267 primes (`check`), with Euler's criterion in `ℕ`
  (`eulerSym_eq_eulerNat`).

**What it teaches.** `Tr B(64)` is `(p − 1)/12` plus class numbers of the 29 orders of discriminant `−e`, `e ∣ 256 − s²`,
each counted when `p` does not split in it. The first term grows with `p`, the second is at most 232; they meet at 144 only twice.
-/

set_option autoImplicit false

namespace RH.CavityPrimes

open RH.EichlerTrace

attribute [local instance 10000] Int.instDecidableEq instDecidableEqRat

/-! ## Euler's criterion in `ℕ` -/

/-- Euler's criterion with the power taken in `ℕ`, which the kernel computes fast. -/
def eulerNat (p : ℕ) (d : ℤ) : ℤ :=
  if d % (p : ℤ) = 0 then 0 else if ((d % (p : ℤ)).toNat) ^ ((p - 1) / 2) % p = 1 then 1 else -1

theorem eulerSym_eq_eulerNat {p : ℕ} (hp : 1 < p) (d : ℤ) : eulerSym p d = eulerNat p d := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (by omega : 0 < p)
  have hnn : 0 ≤ d % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
  have hrd : (((d % (p : ℤ)).toNat : ℕ) : ℤ) = d % p := Int.toNat_of_nonneg hnn
  have hrlt : (d % (p : ℤ)).toNat < p := by have := Int.emod_lt_of_pos d hp0; omega
  have hcast : (d : ZMod p) = (((d % (p : ℤ)).toNat : ℕ) : ZMod p) := by
    rw [← Int.cast_natCast, hrd, ZMod.intCast_mod]
  have h0 : (((d % (p : ℤ)).toNat : ℕ) : ZMod p) = 0 ↔ d % (p : ℤ) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      have := Nat.eq_zero_of_dvd_of_lt h hrlt
      omega
    · intro h
      have : (d % (p : ℤ)).toNat = 0 := by omega
      rw [this]; exact dvd_zero p
  have h1 : ((((d % (p : ℤ)).toNat : ℕ) : ZMod p) ^ ((p - 1) / 2) = 1) ↔
      ((d % (p : ℤ)).toNat) ^ ((p - 1) / 2) % p = 1 := by
    rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hp]
  unfold eulerSym eulerNat
  rw [hcast]
  by_cases ha : d % (p : ℤ) = 0
  · rw [if_pos (h0.2 ha), if_pos ha]
  · rw [if_neg (fun h => ha (h0.1 h)), if_neg ha]
    by_cases hb : ((d % (p : ℤ)).toNat) ^ ((p - 1) / 2) % p = 1
    · rw [if_pos (h1.2 hb), if_pos hb]
    · rw [if_neg (fun h => hb (h1.1 h)), if_neg hb]

/-- Gross's symbol with `eulerNat`. -/
def eichlerNat (p e : ℕ) : ℤ := if p ^ 2 ∣ e then 1 else eulerNat p (-(e : ℤ))

/-! ## Every term is nonnegative, and the scalar traces grow with `p` -/

theorem invUnitAt_nonneg (N a : ℕ) (b : ℤ) : 0 ≤ invUnitAt N a b := by
  unfold invUnitAt; split_ifs <;> norm_num

theorem eichlerSym_le_one (p e : ℕ) : eichlerSym p e ≤ 1 := by
  unfold eichlerSym eulerSym; split_ifs <;> norm_num

theorem hurwitzP_nonneg {p : ℕ} (hp : 1 ≤ p) (N : ℕ) : 0 ≤ hurwitzP p N := by
  unfold hurwitzP
  split_ifs with hN
  · have : (1 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · refine mul_nonneg (invUnitAt_nonneg _ _ _) (div_nonneg ?_ (by norm_num))
      have := eichlerSym_le_one p (N / contentAt N a ((j : ℤ) - a + 1) ^ 2)
      have : ((eichlerSym p (N / contentAt N a ((j : ℤ) - a + 1) ^ 2) : ℤ) : ℚ) ≤ 1 := by exact_mod_cast this
      linarith
    · exact le_rfl

theorem traceRange_64 : RH.CMCorners.traceRange 64 = [-16] ++ ((List.range 31).map fun i : ℕ => (i : ℤ) - 15) ++ [16] := by
  decide

/-- **The two scalar traces**: `Tr B(64) ≥ (p − 1)/12`. -/
theorem eichlerSumP_ge {p : ℕ} (hp : 1 ≤ p) : ((p : ℚ) - 1) / 12 ≤ eichlerSumP p 64 := by
  unfold eichlerSumP
  rw [traceRange_64, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have h0 : hurwitzP p 0 = ((p : ℚ) - 1) / 24 := by simp [hurwitzP]
  have key : ∀ x : ℚ, 0 ≤ x → ((p : ℚ) - 1) / 12 ≤ ((p : ℚ) - 1) / 24 + x + ((p : ℚ) - 1) / 24 := fun x hx => by linarith
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e16 : (4 * ((64 : ℕ) : ℤ) - (-16) ^ 2).toNat = 0 := by norm_num
  have e16' : (4 * ((64 : ℕ) : ℤ) - 16 ^ 2).toNat = 0 := by norm_num
  rw [e16, e16', h0]
  exact key _ (List.sum_nonneg fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    exact hurwitzP_nonneg hp _)

/-! ## The primes below 1730 -/

/-- The 267 primes `5 ≤ p < 1730`. -/
def primesList : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723]

theorem not_mem_has_factor : ∀ p < 1730, 5 ≤ p → p ∉ primesList → ∃ d < 42, 2 ≤ d ∧ d < p ∧ p % d = 0 := by
  decide +kernel

theorem mem_primesList {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h : p < 1730) : p ∈ primesList := by
  by_contra hn
  obtain ⟨d, -, h2, hdp, hd⟩ := not_mem_has_factor p h h5 hn
  have := (Nat.prime_def.1 hp).2 d (Nat.dvd_of_mod_eq_zero hd)
  omega

/-! ## The reduced forms, listed once -/

/-- The reduced forms `(a, b)` of discriminant `−N`, as pairs (weight `1/u`, the order `−N/g²`), in the order of `hurwitzP`. -/
def formsList (N : ℕ) : List (ℚ × ℕ) :=
  (List.range (Nat.sqrt N)).flatMap fun a' => (List.range (2 * (1 + a'))).filterMap fun j : ℕ =>
    if IsRedAt N (1 + a') ((j : ℤ) - (1 + a' : ℕ) + 1) then
      some (invUnitAt N (1 + a') ((j : ℤ) - (1 + a' : ℕ) + 1),
        N / contentAt N (1 + a') ((j : ℤ) - (1 + a' : ℕ) + 1) ^ 2)
    else none

theorem finset_sum_range_eq_list {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.range n, g i = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem sum_ite_eq_filterMap {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P] (w : α → ℚ) (e : α → ℕ) (G : ℕ → ℚ) :
    ((L.map fun j => if P j then w j * G (e j) else 0).sum) =
      ((L.filterMap fun j => if P j then some (w j, e j) else none).map fun we => we.1 * G we.2).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases hx : P x
    · simp [hx, ih]
    · simp [hx, ih]

theorem sum_flatMap_map {α : Type*} (L : List α) (g : α → List (ℚ × ℕ)) (F : ℚ × ℕ → ℚ) :
    ((L.flatMap g).map F).sum = (L.map fun x => ((g x).map F).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **`H_p(N)` is a sum over the listed forms**, for every `p` and every `N ≠ 0`. -/
theorem hurwitzP_eq_forms (p : ℕ) {N : ℕ} (hN : N ≠ 0) :
    hurwitzP p N = ((formsList N).map fun we => we.1 * ((1 - (eichlerSym p we.2 : ℚ)) / 2)).sum := by
  unfold hurwitzP formsList
  rw [if_neg hN, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, finset_sum_range_eq_list,
    sum_flatMap_map]
  congr 1
  refine List.map_congr_left fun a' _ => ?_
  rw [finset_sum_range_eq_list]
  exact sum_ite_eq_filterMap (List.range (2 * (1 + a'))) (fun j : ℕ => IsRedAt N (1 + a') ((j : ℤ) - (1 + a' : ℕ) + 1))
    (fun j : ℕ => invUnitAt N (1 + a') ((j : ℤ) - (1 + a' : ℕ) + 1))
    (fun j : ℕ => N / contentAt N (1 + a') ((j : ℤ) - (1 + a' : ℕ) + 1) ^ 2) (fun e => (1 - (eichlerSym p e : ℚ)) / 2)

/-- The 31 traces `|s| ≤ 15`. -/
def midTraces : List ℤ := (List.range 31).map fun i : ℕ => (i : ℤ) - 15

/-- Their forms, all 234. -/
def formsMid : List (ℚ × ℕ) := midTraces.flatMap fun s => formsList (4 * ((64 : ℕ) : ℤ) - s ^ 2).toNat

def L64 : List (ℚ × ℕ) := [(1, 31), (1, 31), (1, 31), (1, 60), (1, 15), (1, 60), (1, 15), (1, 87), (1, 87), (1, 87), (1, 87), (1, 87), (1, 87), (1, 112), (1, 28), (1, 112), (1, 7), (1, 135), (1, 135), (1, 135), (1, 15), (1, 135), (1, 135), (1, 135), (1, 15), (1, 156), (1, 39), (1, 156), (1, 39), (1, 39), (1, 156), (1, 156), (1, 39), (1, 175), (1, 175), (1, 175), (1, 175), (1, 175), (1, 7), (1, 175), (1, 192), (1, 48), (1, 192), (1, 12), (1, 192), (1, 48), (1, 192), (1/3, 3), (1, 207), (1, 207), (1, 207), (1, 23), (1, 207), (1, 207), (1, 23), (1, 23), (1, 207), (1, 220), (1, 55), (1, 55), (1, 55), (1, 220), (1, 220), (1, 220), (1, 55), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 240), (1, 60), (1, 240), (1, 240), (1, 15), (1, 240), (1, 60), (1, 15), (1, 247), (1, 247), (1, 247), (1, 247), (1, 247), (1, 247), (1, 252), (1, 63), (1, 28), (1, 63), (1, 63), (1, 7), (1, 252), (1, 252), (1, 63), (1, 252), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 256), (1, 64), (1, 16), (1, 256), (1, 256), (1, 256), (1/2, 4), (1, 64), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 255), (1, 252), (1, 63), (1, 28), (1, 63), (1, 63), (1, 7), (1, 252), (1, 252), (1, 63), (1, 252), (1, 247), (1, 247), (1, 247), (1, 247), (1, 247), (1, 247), (1, 240), (1, 60), (1, 240), (1, 240), (1, 15), (1, 240), (1, 60), (1, 15), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 231), (1, 220), (1, 55), (1, 55), (1, 55), (1, 220), (1, 220), (1, 220), (1, 55), (1, 207), (1, 207), (1, 207), (1, 23), (1, 207), (1, 207), (1, 23), (1, 23), (1, 207), (1, 192), (1, 48), (1, 192), (1, 12), (1, 192), (1, 48), (1, 192), (1/3, 3), (1, 175), (1, 175), (1, 175), (1, 175), (1, 175), (1, 7), (1, 175), (1, 156), (1, 39), (1, 156), (1, 39), (1, 39), (1, 156), (1, 156), (1, 39), (1, 135), (1, 135), (1, 135), (1, 15), (1, 135), (1, 135), (1, 135), (1, 15), (1, 112), (1, 28), (1, 112), (1, 7), (1, 87), (1, 87), (1, 87), (1, 87), (1, 87), (1, 87), (1, 60), (1, 15), (1, 60), (1, 15), (1, 31), (1, 31), (1, 31)]

set_option maxRecDepth 100000 in
/-- **The kernel lists the 234 forms once.** -/
theorem forms_mid : formsMid = L64 := by decide +kernel

theorem mid_ne_zero : ∀ s ∈ midTraces, (4 * ((64 : ℕ) : ℤ) - s ^ 2).toNat ≠ 0 := by decide +kernel

/-- **`Tr B(64)` for every `p`**: `(p − 1)/12` plus the 234 forms, each counted when `p` is not split in its order. -/
theorem eichlerSumP_64 (p : ℕ) :
    eichlerSumP p 64 = ((p : ℚ) - 1) / 12 + (L64.map fun we => we.1 * ((1 - (eichlerSym p we.2 : ℚ)) / 2)).sum := by
  unfold eichlerSumP
  rw [traceRange_64, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have h0 : hurwitzP p 0 = ((p : ℚ) - 1) / 24 := by simp [hurwitzP]
  have key : ∀ x : ℚ, x = (L64.map fun we => we.1 * ((1 - (eichlerSym p we.2 : ℚ)) / 2)).sum →
      ((p : ℚ) - 1) / 24 + x + ((p : ℚ) - 1) / 24 =
        ((p : ℚ) - 1) / 12 + (L64.map fun we => we.1 * ((1 - (eichlerSym p we.2 : ℚ)) / 2)).sum := by
    intro x hx; rw [hx]; ring
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e16 : (4 * ((64 : ℕ) : ℤ) - (-16) ^ 2).toNat = 0 := by norm_num
  have e16' : (4 * ((64 : ℕ) : ℤ) - 16 ^ 2).toNat = 0 := by norm_num
  rw [e16, e16', h0]
  refine key _ ?_
  rw [← forms_mid, formsMid, sum_flatMap_map]
  congr 1
  exact List.map_congr_left fun s hs => hurwitzP_eq_forms p (mid_ne_zero s hs)

set_option maxRecDepth 100000 in
/-- **The kernel's count at the 267 primes below 1730**, on the listed forms. -/
theorem check : ∀ p ∈ primesList,
    (((p : ℚ) - 1) / 12 + (L64.map fun we => we.1 * ((1 - (eichlerNat p we.2 : ℚ)) / 2)).sum = 144 ↔ p = 167 ∨ p = 431) := by
  decide +kernel

/-- **`Tr B(64) = 144` at exactly two primes.** For every prime `p ≥ 5`, `Σ_{s² ≤ 256} H_p(256 − s²) = 144` iff `p` is 167 or 431. -/
theorem cavity_primes {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : eichlerSumP p 64 = 144 ↔ p = 167 ∨ p = 431 := by
  rcases lt_or_ge p 1730 with h | h
  · have hsym : ∀ e, eichlerSym p e = eichlerNat p e := fun e => by
      unfold eichlerSym eichlerNat; rw [eulerSym_eq_eulerNat (by omega)]
    rw [eichlerSumP_64]
    simp only [hsym]
    exact check p (mem_primesList hp h5 h)
  · have hge := eichlerSumP_ge (p := p) (by omega)
    have : (1730 : ℚ) ≤ p := by exact_mod_cast h
    constructor
    · intro he; rw [he] at hge; linarith
    · rintro (rfl | rfl) <;> omega

end RH.CavityPrimes
