import Vendor.Whole.Dec29.CollatzWindow.Crossing

/-!
# The null rotation at every prime of the gap is a sum of phases `2^i 3^{−m_i}`

Tom, 2026-12-29: "Primes of the gap. Read the null rotation mod each prime of 2^K − 3^m as a phase sum".

**What was there.** At the prime 5 (`Interference.lean`, §304): `5 ∣ S` is a sum of fourth roots of unity over the odd letters, classed by
`(j + m_j) mod 4` (`five_interference`), because `2` has order 4 mod 5 and `3⁻¹ ≡ 2`. `pattern_cycle_iff`; `gap_not_three`; the null rotation
`nullTurn ε K = S − (3^m − 2^m)` and `patGap_ge` (§328); Mathlib's `Nat.dvd_iff_prime_pow_dvd_dvd`.

**1. The phase sum.** `phase N ε i = 2^i 3^{−m_i}` in `ZMod N`, `m_i` the odd letters before place `i`, and `phaseSum N ε K`, its sum over
the odd letters of the first `K`. **`patGap_phase`**: for `N` prime to 3, `3 S = 3^m · phaseSum` in `ZMod N`. **`dvd_iff_phaseSum`**:
`N ∣ S` exactly when the phase sum vanishes in `ZMod N`.

**2. Every prime of the gap at once.** **`cycle_iff_phases`**: a pattern with `3^m < 2^K` and `m ≥ 1` closes on a whole number exactly
when its phase sum vanishes mod `p^k` for every prime power `p^k` dividing `2^K − 3^m`. The test at each prime is local; a cycle is all of
them together.

**3. The phases are roots of unity.** **`phaseSum_classes`**: when `2^d = 1` and `3⁻¹ = 2^b` in `ZMod N`, each phase is `2^r` for
`r = (i + b·m_i) mod d`, and the phase sum is `Σ_{r < d} n_r 2^r` with `n_r` the odd letters in class `r`: a sum of `d`-th roots of unity
weighted by how many letters fall on each. **`five_phases`**: at `N = 5`, `d = 4`, `b = 1`, the tree's 5-adic test.

**4. The null rotation.** `sortedPhase N m = Σ_{i<m} (2/3)^i`, the phase sum of the sorted word; **`sortedPhase_mul`**:
`3^m · sortedPhase + 3·2^m = 3·3^m`. **`nullTurn_phase`**: `3 W = 3^m (phaseSum − sortedPhase)`: the null rotation read mod `N` is the
phase sum beyond the sorted word's.

**At stdout.** The identity of §1 for every word of length up to 12 at `N = 5, 7, 11, 13, 25, 37, 1201`. For random charged patterns the
share that passes at a prime power `p^e ∥ D` is close to `1/p^e`: at `(K, m) = (24, 14)`, `D = 23 · 61 · 83 · 103`, the shares are `0.0412,
0.0155, 0.0122, 0.0095` against `1/23, 1/61, 1/83, 1/103`; at `(21, 12)`, `0.0003` at `4759`. Each prime of the gap filters about `1/p^e` of
the patterns; a cycle must pass all of them, about `1/D`.

**What it teaches.** The null rotation of a loop, read at a prime `p` of its gap, is an interference sum: each odd letter contributes the
phase `2^i 3^{−m_i}`, a root of unity in `ZMod p` (of order dividing the order of `2` and `3` there), and the loop survives at `p` when the
phases cancel. At 5 the phases are the four quarter turns; at a large prime they are many, and about one pattern in `p` cancels. A cycle
is a pattern whose phases cancel at every prime of `2^K − 3^m` at once; since `D` grows like `3^m` times the heat while the patterns grow
like `2^{0.95 K}`, the filters outrun the patterns except near the convergents of `log₂ 3`, which is where the window and the check
already sit.

**Triviality check.** `patGap_phase` is an induction on the word; `dvd_iff_phaseSum` divides by the unit `3^m`; `cycle_iff_phases` is
`pattern_cycle_iff` with factorization; `phaseSum_classes` regroups a sum by fibres; `nullTurn_phase` is `patGap_phase` minus the sorted
word. No range moves. **Not here:** that the phases of a charged pattern cannot cancel at every prime of its gap (the charged twist above
2965 odd steps); the `1/p` shares are measured, not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset RH.Collatz

/-! ## 1. The phase sum -/

/-- **The phase of the odd letter at place `i`**: `2^i 3^{−m_i}` in `ZMod N`. -/
def phase (N : ℕ) (ε : ℕ → Bool) (i : ℕ) : ZMod N := (2 : ZMod N) ^ i * ((3 : ZMod N)⁻¹) ^ patOdd ε i

/-- **The phase sum** over the odd letters of the first `K`. -/
def phaseSum (N : ℕ) (ε : ℕ → Bool) (K : ℕ) : ZMod N := ∑ i ∈ (range K).filter (fun i => ε i = true), phase N ε i

theorem phaseSum_succ (N : ℕ) (ε : ℕ → Bool) (K : ℕ) :
    phaseSum N ε (K + 1) = phaseSum N ε K + if ε K = true then phase N ε K else 0 := by
  unfold phaseSum
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [sum_insert (by simp), add_comm]
  · rw [add_zero]

theorem three_mul_inv {N : ℕ} (h3 : Nat.Coprime 3 N) : (3 : ZMod N) * (3 : ZMod N)⁻¹ = 1 := by
  have := ZMod.coe_mul_inv_eq_one 3 h3
  exact_mod_cast this

/-- **The corner is the phase sum**: `3 S = 3^m · phaseSum` in `ZMod N`, for `N` prime to 3. -/
theorem patGap_phase (N : ℕ) (h3 : Nat.Coprime 3 N) (ε : ℕ → Bool) : ∀ K,
    3 * (patGap ε K : ZMod N) = 3 ^ patOdd ε K * phaseSum N ε K
  | 0 => by simp [patGap, patOdd, phaseSum]
  | K + 1 => by
    have ih := patGap_phase N h3 ε K
    have key : (3 : ZMod N) ^ patOdd ε K * ((3 : ZMod N)⁻¹) ^ patOdd ε K = 1 := by
      rw [← mul_pow, three_mul_inv h3, one_pow]
    rw [patOdd_succ, phaseSum_succ]
    by_cases h : ε K = true
    · simp only [h, if_true, patGap, phase]
      push_cast
      linear_combination 3 * ih - 3 * 2 ^ K * key
    · simp only [h, Bool.false_eq_true, if_false, patGap, add_zero]
      exact ih

/-- **`N ∣ S` exactly when the phase sum vanishes in `ZMod N`.** -/
theorem dvd_iff_phaseSum {N : ℕ} (h3 : Nat.Coprime 3 N) (ε : ℕ → Bool) (K : ℕ) :
    N ∣ patGap ε K ↔ phaseSum N ε K = 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h := patGap_phase N h3 ε K
  have hu : IsUnit (3 : ZMod N) := IsUnit.of_mul_eq_one _ (three_mul_inv h3)
  constructor
  · intro hS
    rw [hS, mul_zero] at h
    exact (hu.pow _).mul_right_eq_zero.1 h.symm
  · intro hΦ
    rw [hΦ, mul_zero] at h
    exact hu.mul_right_eq_zero.1 h

/-! ## 2. Every prime of the gap at once -/

/-- **A cycle is a pattern whose phases cancel at every prime power of its gap.** -/
theorem cycle_iff_phases (ε : ℕ → Bool) {K : ℕ} (hm : 0 < patOdd ε K) (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      ∀ p k : ℕ, p.Prime → p ^ k ∣ 2 ^ K - 3 ^ patOdd ε K → phaseSum (p ^ k) ε K = 0 := by
  have hcast : ((2 ^ K - 3 ^ patOdd ε K : ℕ) : ℤ) = (2 : ℤ) ^ K - 3 ^ patOdd ε K := by
    push_cast [Nat.cast_sub hlt.le]; ring
  have hcop : Nat.Coprime 3 (2 ^ K - 3 ^ patOdd ε K) := by
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun h => gap_not_three K hm ?_
    rw [← hcast]; exact_mod_cast h
  rw [pattern_cycle_iff ε hlt, ← hcast, Int.natCast_dvd_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]
  refine forall_congr' fun p => forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun hd => ?_
  exact dvd_iff_phaseSum (Nat.Coprime.coprime_dvd_right hd hcop) ε K

/-! ## 3. The phases are roots of unity -/

/-- **The phase sum as a sum of `d`-th roots of unity**: when `2^d = 1` and `3⁻¹ = 2^b` in `ZMod N`, it is `Σ_{r < d} n_r 2^r`, `n_r` the
odd letters with `(i + b·m_i) mod d = r`. -/
theorem phaseSum_classes (N : ℕ) (ε : ℕ → Bool) (K : ℕ) {d b : ℕ} (hd : 0 < d) (h2d : (2 : ZMod N) ^ d = 1)
    (hb : (3 : ZMod N)⁻¹ = 2 ^ b) :
    phaseSum N ε K = ∑ r ∈ range d,
      (((range K).filter (fun i => ε i = true ∧ (i + b * patOdd ε i) % d = r)).card : ZMod N) * 2 ^ r := by
  have hph : ∀ i, phase N ε i = (2 : ZMod N) ^ ((i + b * patOdd ε i) % d) := by
    intro i
    unfold phase
    rw [hb, ← pow_mul, ← pow_add]
    conv_lhs => rw [← Nat.mod_add_div (i + b * patOdd ε i) d]
    rw [pow_add, pow_mul, h2d, one_pow, mul_one]
  unfold phaseSum
  rw [← sum_fiberwise_of_maps_to (s := (range K).filter (fun i => ε i = true)) (t := range d)
    (g := fun i => (i + b * patOdd ε i) % d) (fun i _ => mem_range.2 (Nat.mod_lt _ hd))]
  refine sum_congr rfl fun r _ => ?_
  rw [filter_filter]
  rw [sum_congr rfl (fun i hi => by rw [hph i, (mem_filter.1 hi).2.2]), sum_const, nsmul_eq_mul]

/-- **At 5 the phases are the four quarter turns**: `2^4 = 1` and `3⁻¹ = 2` in `ZMod 5`. -/
theorem five_phases (ε : ℕ → Bool) (K : ℕ) :
    phaseSum 5 ε K = ∑ r ∈ range 4,
      (((range K).filter (fun i => ε i = true ∧ (i + 1 * patOdd ε i) % 4 = r)).card : ZMod 5) * 2 ^ r :=
  phaseSum_classes 5 ε K (by norm_num) (by rfl) (by rw [pow_one]; exact ZMod.inv_eq_of_mul_eq_one 5 3 2 rfl)

/-! ## 4. The null rotation -/

/-- The phase sum of the sorted word: `Σ_{i<m} (2/3)^i`. -/
def sortedPhase (N m : ℕ) : ZMod N := ∑ i ∈ range m, (2 : ZMod N) ^ i * ((3 : ZMod N)⁻¹) ^ i

theorem sortedPhase_mul {N : ℕ} (h3 : Nat.Coprime 3 N) : ∀ m,
    (3 : ZMod N) ^ m * sortedPhase N m + 3 * 2 ^ m = 3 * 3 ^ m
  | 0 => by simp [sortedPhase]
  | m + 1 => by
    have ih := sortedPhase_mul h3 m
    have key : (3 : ZMod N) ^ m * ((3 : ZMod N)⁻¹) ^ m = 1 := by rw [← mul_pow, three_mul_inv h3, one_pow]
    unfold sortedPhase at ih ⊢
    rw [sum_range_succ]
    linear_combination 3 * ih + 3 * 2 ^ m * key

/-- **The null rotation read mod `N`**: `3 W = 3^m (phaseSum − sortedPhase)`. -/
theorem nullTurn_phase {N : ℕ} (h3 : Nat.Coprime 3 N) (ε : ℕ → Bool) (K : ℕ) :
    3 * (nullTurn ε K : ZMod N) = 3 ^ patOdd ε K * (phaseSum N ε K - sortedPhase N (patOdd ε K)) := by
  have hge := patGap_ge ε K
  have hBA : 2 ^ patOdd ε K ≤ 3 ^ patOdd ε K := Nat.pow_le_pow_left (by norm_num) _
  have hW : (nullTurn ε K : ZMod N) = (patGap ε K : ZMod N) - 3 ^ patOdd ε K + 2 ^ patOdd ε K := by
    unfold nullTurn
    push_cast [Nat.cast_sub hge, Nat.cast_sub hBA]
    ring
  rw [hW]
  linear_combination patGap_phase N h3 ε K + sortedPhase_mul h3 (patOdd ε K)

end RH.CollatzWindow
