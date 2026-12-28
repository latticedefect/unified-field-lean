import Vendor.Whole.Dec27.Collatz.CycleResidue

/-!
# The primes of the gap: at each prime of `2^K − 3^m` the reciprocal heights of the staircase add up to zero

Tom, 2026-12-27: "Primes of the gap", "Write S ≡ 0 mod p for each prime p of 2^K − 3^m in Lean, then chase it".

**The sum the `+1`s leave, as heights** (§1). In any field where `3 ≠ 0`, `3 S = 3^m Σ_{odd j < K} 2^j / 3^{c(j)}`
(**`patGap_heights`**), `c(j)` the odd steps before step `j`. The term `2^j/3^{c(j)}` is one over the height `3^{c(j)}/2^j` of the
naive staircase at step `j` (`RH.Collatz.runs_staircase`).

**On a cycle** (§2). Over `ℚ`: `3 n (2^K/3^m − 1) = Σ_{odd j} 2^j/3^{c(j)}` (**`cycle_heights`**), the reciprocal heights add up to
`3n (e^Λ − 1)`. At every prime `p` of the gap `2^K − 3^m`: `p ≠ 2, 3`, `2^K ≡ 3^m`, `S ≡ 0`, and
`Σ_{odd j} 2^j / 3^{c(j)} ≡ 0 mod p` (**`cycle_heights_mod`**): the same sum vanishes. A pattern carries a whole-number cycle exactly
when `S ≡ 0` modulo every prime power of the gap (**`pattern_cycle_iff_primes`**).

**The chase** (§3). **`gersonides`** (Levi ben Gershon, 1343): `2^K = 3^m + 1` only for `(K, m) = (1, 0), (2, 1)`, by `3^m ≡ 1, 3`
and `2^K ≡ 0 mod 8`. So a cycle has gap `1` exactly when `K = 2`, `m = 1`, and then its start is `1` or `2`: it is `1 → 2 → 1`
(**`cycle_gap_one`**). **`nontrivial_cycle_prime`**: every other cycle has a prime `p ≥ 5` of its gap at which
`Σ_{odd j} 2^j / 3^{c(j)} ≡ 0`. The trivial cycle is the one cycle whose gap has no primes.

**Triviality check.** `patGap_heights` is the recursion of `patGap` solved; `cycle_heights_mod` is `cycle_dvd` reduced mod `p`;
`gersonides` is classical. What is added is the reading: the cycle condition at a prime of the gap is the vanishing of the sum of one
over the staircase heights, the same sum that over `ℚ` is `3n(e^Λ − 1)`. **Not here:** a prime `p` at which the sum cannot vanish.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-! ## 1. The sum the `+1`s leave, as heights -/

/-- **`3 S = 3^m Σ_{odd j < K} 2^j / 3^{c(j)}`** in any field where `3 ≠ 0`. -/
theorem patGap_heights {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (ε : ℕ → Bool) (K : ℕ) :
    3 * (patGap ε K : F) = 3 ^ patOdd ε K * ∑ j ∈ (range K).filter (fun j => ε j = true), 2 ^ j / 3 ^ patOdd ε j := by
  induction K with
  | zero => simp [patGap]
  | succ K ih =>
    have h3k : (3 : F) ^ patOdd ε K ≠ 0 := pow_ne_zero _ h3
    rw [range_add_one, filter_insert, patOdd_succ, patGap]
    by_cases h : ε K = true
    · rw [if_pos h, if_pos h, if_pos h, sum_insert (by simp)]
      push_cast
      rw [pow_succ]
      calc 3 * (3 * (patGap ε K : F) + 2 ^ K) = 3 * (3 * (patGap ε K : F)) + 3 * 2 ^ K := by ring
        _ = 3 * (3 ^ patOdd ε K * ∑ j ∈ (range K).filter (fun j => ε j = true), 2 ^ j / 3 ^ patOdd ε j) + 3 * 2 ^ K := by
            rw [ih]
        _ = 3 ^ patOdd ε K * 3 * (2 ^ K / 3 ^ patOdd ε K +
              ∑ j ∈ (range K).filter (fun j => ε j = true), 2 ^ j / 3 ^ patOdd ε j) := by
            field_simp
            ring
    · simp only [h, Bool.false_eq_true, if_false, add_zero]
      exact ih

/-! ## 2. On a cycle -/

/-- **The reciprocal heights of a cycle add up to `3n (2^K/3^m − 1)`.** -/
theorem cycle_heights {n K : ℕ} (hK : orbit n K = n) :
    3 * (n : ℚ) * (2 ^ K / 3 ^ (oddSteps n K).card - 1) =
      ∑ j ∈ (range K).filter (fun j => natPat n j = true), 2 ^ j / 3 ^ patOdd (natPat n) j := by
  have hc := (cycle_iff n K).1 hK
  have hh := patGap_heights (F := ℚ) (by norm_num) (natPat n) K
  rw [patGap_natPat, patOdd_natPat] at hh
  have hc' : (n : ℚ) * (2 ^ K - 3 ^ (oddSteps n K).card) = gapSum n K := by exact_mod_cast hc
  have h3 : (3 : ℚ) ^ (oddSteps n K).card ≠ 0 := by positivity
  rw [← hc'] at hh
  field_simp
  linear_combination hh

/-- **At every prime of the gap the reciprocal heights add up to zero**: for a prime `p ∣ 2^K − 3^m` of a cycle of a positive
`n`, `p ≠ 2, 3`, `2^K ≡ 3^m`, `S ≡ 0`, and `Σ_{odd j} 2^j / 3^{c(j)} ≡ 0 mod p`. -/
theorem cycle_heights_mod {n K p : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) (hp : p.Prime)
    (hpD : (p : ℤ) ∣ 2 ^ K - 3 ^ (oddSteps n K).card) :
    p ≠ 2 ∧ p ≠ 3 ∧ (2 : ZMod p) ^ K = 3 ^ (oddSteps n K).card ∧ ((gapSum n K : ℕ) : ZMod p) = 0 ∧
      ∑ j ∈ (range K).filter (fun j => natPat n j = true), (2 : ZMod p) ^ j * ((3 : ZMod p) ^ patOdd (natPat n) j)⁻¹ = 0 := by
  haveI := Fact.mk hp
  have hm : 0 < (oddSteps n K).card := (three_pow_lt_two_pow hn hK0 hK).1.card_pos
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact gap_not_two hK0 _ (by exact_mod_cast hpD)
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact gap_not_three K hm (by exact_mod_cast hpD)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this
    exact hp3 this
  have hD : ((2 ^ K - 3 ^ (oddSteps n K).card : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpD
  push_cast at hD
  have hS : ((gapSum n K : ℕ) : ZMod p) = 0 := by
    obtain ⟨q, hq⟩ := cycle_dvd hK
    have : (((gapSum n K : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [hq]; push_cast; rw [hD, zero_mul]
    exact_mod_cast this
  refine ⟨hp2, hp3, sub_eq_zero.1 hD, hS, ?_⟩
  have hh := patGap_heights h3 (natPat n) K
  rw [patGap_natPat, hS, mul_zero, patOdd_natPat] at hh
  simp only [div_eq_mul_inv] at hh
  exact (mul_eq_zero.1 hh.symm).resolve_left (pow_ne_zero _ h3)

/-- **A pattern carries a whole-number cycle exactly when `S ≡ 0` modulo every prime power of the gap.** -/
theorem pattern_cycle_iff_primes (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      ∀ q e : ℕ, q.Prime → q ^ e ∣ 2 ^ K - 3 ^ patOdd ε K → q ^ e ∣ patGap ε K := by
  rw [pattern_cycle_iff ε hlt]
  have hcast : ((2 ^ K - 3 ^ patOdd ε K : ℕ) : ℤ) = (2 : ℤ) ^ K - 3 ^ patOdd ε K := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  rw [← hcast, Int.natCast_dvd_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]

/-! ## 3. The chase -/

/-- **Levi ben Gershon (1343)**: `2^K = 3^m + 1` only for `(K, m) = (1, 0)` and `(2, 1)`. -/
theorem gersonides {K m : ℕ} (h : 2 ^ K = 3 ^ m + 1) : (K = 1 ∧ m = 0) ∨ (K = 2 ∧ m = 1) := by
  have h8 : (3 ^ m + 1) % 8 = 2 ∨ (3 ^ m + 1) % 8 = 4 := by
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
    · left
      rw [pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    · right
      rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      norm_num
  have hK : K < 3 := by
    by_contra hc
    push_neg at hc
    have : 2 ^ K % 8 = 0 := by
      rw [show K = 3 + (K - 3) by omega, pow_add]
      norm_num [Nat.mul_mod_right]
    rw [h] at this
    omega
  interval_cases K
  · norm_num at h
  · left
    refine ⟨rfl, ?_⟩
    have h1 : 3 ^ m = 1 := by omega
    rcases m with _ | m
    · rfl
    · rw [pow_succ] at h1; omega
  · right
    refine ⟨rfl, ?_⟩
    have h1 : 3 ^ m = 3 ^ 1 := by omega
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1

/-- **A cycle has gap `1` exactly when it is `1 → 2 → 1`**: then `K = 2`, `m = 1`, and its start is `1` or `2`. -/
theorem cycle_gap_one {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (h1 : 2 ^ K - 3 ^ (oddSteps n K).card = 1) : K = 2 ∧ (oddSteps n K).card = 1 ∧ (n = 1 ∨ n = 2) := by
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  have hm := (three_pow_lt_two_pow hn hK0 hK).1.card_pos
  have hg := gersonides (K := K) (m := (oddSteps n K).card) (by omega)
  rcases hg with ⟨-, hm0⟩ | ⟨hK2, hm1⟩
  · omega
  · refine ⟨hK2, hm1, ?_⟩
    have hw := cycle_window hK
    rw [h1, mul_one, hm1, hK2] at hw
    norm_num at hw
    omega

/-- **Every cycle other than `1 → 2 → 1` has a prime `p ≥ 5` of its gap at which the reciprocal heights add up to zero.** -/
theorem nontrivial_cycle_prime {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (hnt : ¬(K = 2 ∧ (oddSteps n K).card = 1)) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ 2 ^ K - 3 ^ (oddSteps n K).card ∧
      ∑ j ∈ (range K).filter (fun j => natPat n j = true), (2 : ZMod p) ^ j * ((3 : ZMod p) ^ patOdd (natPat n) j)⁻¹ = 0 := by
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  set D := 2 ^ K - 3 ^ (oddSteps n K).card with hDdef
  have hD1 : D ≠ 1 := fun h => hnt ⟨(cycle_gap_one hn hK0 hK h).1, (cycle_gap_one hn hK0 hK h).2.1⟩
  obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd hD1
  have hcast : ((D : ℕ) : ℤ) = (2 : ℤ) ^ K - 3 ^ (oddSteps n K).card := by
    rw [hDdef, Nat.cast_sub hlt.le]; push_cast; ring
  have hpDZ : (p : ℤ) ∣ 2 ^ K - 3 ^ (oddSteps n K).card := by
    rw [← hcast]; exact Int.natCast_dvd_natCast.2 hpD
  obtain ⟨hp2, hp3, -, -, hsum⟩ := cycle_heights_mod hn hK0 hK hp hpDZ
  refine ⟨p, hp, ?_, hpDZ, hsum⟩
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  omega

end RH.Collatz
