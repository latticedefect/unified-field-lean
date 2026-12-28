import Vendor.Whole.Dec27.Collatz.CycleGapPrimes

/-!
# The prime 5 of the gap

Tom, 2026-12-27: "Only p = 5", "Do the prime 5 fully first (K ≡ 3m mod 4); leave the rest".

**When 5 divides the gap** (§1). Mod 5, `2` has order 4 and `3 = 2³`, so `5 ∣ 2^K − 3^m` exactly when `K ≡ 3m mod 4`
(**`five_dvd_gap_iff`**). Mod 25, `2` has order 20 and `3 = 2⁷`, so `25 ∣ 2^K − 3^m` exactly when `K ≡ 7m mod 20`
(**`twentyfive_dvd_gap_iff`**).

**What `S ≡ 0` says there** (§2). In any ring where `3` has an inverse `u`, `3S = 3^m Σ_{odd j} 2^j u^{c(j)}` (`patGap_heights_inv`).
Mod 5, `u = 2` and `2 · 2 = −1`, so with `d(j) = j − c(j)` the even steps before the odd step `j`:

  `5 ∣ S ⟺ Σ_{odd j} (−1)^{c(j)} 2^{d(j)} ≡ 0 mod 5` (**`five_dvd_patGap_iff`**):

the odd steps, in order, alternate in sign, each weighted by two to the number of halvings before it. Counted by classes:
`5 ∣ S ⟺ N₀ + 2N₁ + 4N₂ + 3N₃ ≡ 0 mod 5`, `N_r` the odd steps `j` with `j + c(j) ≡ r mod 4` (**`five_count`**). Mod 25, `u = 17`
and `2 · 17 = 9`: `25 ∣ S ⟺ Σ_{odd j} 9^{c(j)} 2^{d(j)} ≡ 0 mod 25` (**`twentyfive_dvd_patGap_iff`**).

**On a cycle** (§3). If `K ≡ 3m mod 4`, the alternating sum vanishes mod 5 (**`cycle_five`**); if `K ≡ 7m mod 20`, the sum with `9^{c(j)}`
vanishes mod 25 (**`cycle_twentyfive`**). A pattern with one odd step and `K ≡ 3 mod 4` fails at 5 (`five_one_odd`): its sum is one
power of 2. The pattern `odd, even, even` (`K = 3`, `m = 1`, gap 5, the loop `1/5 → 4/5 → 2/5`) is ruled out at 5 (`fifth_at_five`).

**Triviality check.** §1 is the discrete logarithm of 3 to the base 2 mod 5 and mod 25; §2 is `patGap_heights` reduced mod 5 and
mod 25. What is added is the form of the condition: at 5 it is an alternating sum over the odd steps, weighted by `2^{d}`.
**Not here:** the other primes of the gap; higher powers of 5.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-! ## 0. The height identity with an inverse of 3 -/

theorem patOdd_le (ε : ℕ → Bool) (j : ℕ) : patOdd ε j ≤ j := by
  unfold patOdd
  exact (card_filter_le _ _).trans (card_range j).le

/-- **`3S = 3^m Σ_{odd j} 2^j u^{c(j)}`** in any commutative ring where `3u = 1`. -/
theorem patGap_heights_inv {R : Type*} [CommRing R] {u : R} (hu : 3 * u = 1) (ε : ℕ → Bool) (K : ℕ) :
    3 * (patGap ε K : R) = 3 ^ patOdd ε K * ∑ j ∈ (range K).filter (fun j => ε j = true), 2 ^ j * u ^ patOdd ε j := by
  induction K with
  | zero => simp [patGap]
  | succ K ih =>
    rw [range_add_one, filter_insert, patOdd_succ, patGap]
    by_cases h : ε K = true
    · rw [if_pos h, if_pos h, if_pos h, sum_insert (by simp)]
      push_cast
      rw [show (3 : R) ^ (patOdd ε K + 1) * (2 ^ K * u ^ patOdd ε K +
            ∑ j ∈ (range K).filter (fun j => ε j = true), 2 ^ j * u ^ patOdd ε j) =
          3 * 2 ^ K * (3 * u) ^ patOdd ε K +
            3 * (3 ^ patOdd ε K * ∑ j ∈ (range K).filter (fun j => ε j = true), 2 ^ j * u ^ patOdd ε j) by ring,
        hu, one_pow, ← ih]
      ring
    · simp only [h, Bool.false_eq_true, if_false, add_zero]
      exact ih

/-! ## 1. When 5 divides the gap -/

theorem two_pow_mod_five (K : ℕ) : (2 : ZMod 5) ^ K = 2 ^ (K % 4) := by
  conv_lhs => rw [← Nat.mod_add_div K 4, pow_add, pow_mul]
  rw [show (2 : ZMod 5) ^ 4 = 1 from rfl, one_pow, mul_one]

theorem five_pow_inj_nat : ∀ a < 4, ∀ b < 4, (2 ^ a % 5 = 2 ^ b % 5 ↔ a = b) := by decide

theorem five_pow_inj {a b : ℕ} (ha : a < 4) (hb : b < 4) : (2 : ZMod 5) ^ a = 2 ^ b ↔ a = b := by
  have h := ZMod.natCast_eq_natCast_iff' (2 ^ a) (2 ^ b) 5
  push_cast at h
  rw [h]
  exact five_pow_inj_nat a ha b hb

theorem three_ne_zero_five : (3 : ZMod 5) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod 5) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  omega

/-- **`5 ∣ 2^K − 3^m` exactly when `K ≡ 3m mod 4`.** -/
theorem five_dvd_gap_iff (K m : ℕ) : (5 : ℤ) ∣ 2 ^ K - 3 ^ m ↔ K % 4 = 3 * m % 4 := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ K - 3 ^ m) 5
  push_cast at h
  rw [← h, sub_eq_zero, show (3 : ZMod 5) = 2 ^ 3 from rfl, ← pow_mul, two_pow_mod_five K, two_pow_mod_five (3 * m)]
  exact five_pow_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))

theorem two_pow_mod_twentyfive (K : ℕ) : (2 : ZMod 25) ^ K = 2 ^ (K % 20) := by
  conv_lhs => rw [← Nat.mod_add_div K 20, pow_add, pow_mul]
  rw [show (2 : ZMod 25) ^ 20 = 1 from rfl, one_pow, mul_one]

theorem twentyfive_pow_inj_nat : ∀ a < 20, ∀ b < 20, (2 ^ a % 25 = 2 ^ b % 25 ↔ a = b) := by decide

theorem twentyfive_pow_inj {a b : ℕ} (ha : a < 20) (hb : b < 20) : (2 : ZMod 25) ^ a = 2 ^ b ↔ a = b := by
  have h := ZMod.natCast_eq_natCast_iff' (2 ^ a) (2 ^ b) 25
  push_cast at h
  rw [h]
  exact twentyfive_pow_inj_nat a ha b hb

/-- **`25 ∣ 2^K − 3^m` exactly when `K ≡ 7m mod 20`.** -/
theorem twentyfive_dvd_gap_iff (K m : ℕ) : (25 : ℤ) ∣ 2 ^ K - 3 ^ m ↔ K % 20 = 7 * m % 20 := by
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ K - 3 ^ m) 25
  push_cast at h
  rw [← h, sub_eq_zero, show (3 : ZMod 25) = 2 ^ 7 from rfl, ← pow_mul, two_pow_mod_twentyfive K,
    two_pow_mod_twentyfive (7 * m)]
  exact twentyfive_pow_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))

/-! ## 2. What `S ≡ 0` says there -/

/-- `2^j u^c = (2u)^c 2^{j − c}` for `c ≤ j`. -/
theorem two_pow_mul_pow {R : Type*} [CommRing R] (u : R) {j c : ℕ} (hc : c ≤ j) :
    (2 : R) ^ j * u ^ c = (2 * u) ^ c * 2 ^ (j - c) := by
  conv_lhs => rw [← Nat.sub_add_cancel hc, pow_add]
  ring

/-- **At 5 the condition is an alternating sum**: `5 ∣ S ⟺ Σ_{odd j} (−1)^{c(j)} 2^{j − c(j)} ≡ 0 mod 5`. -/
theorem five_dvd_patGap_iff (ε : ℕ → Bool) (K : ℕ) :
    5 ∣ patGap ε K ↔
      ∑ j ∈ (range K).filter (fun j => ε j = true), (-1 : ZMod 5) ^ patOdd ε j * 2 ^ (j - patOdd ε j) = 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hh := patGap_heights_inv (R := ZMod 5) (u := 2) rfl ε K
  have hterm : ∀ j ∈ (range K).filter (fun j => ε j = true),
      (2 : ZMod 5) ^ j * 2 ^ patOdd ε j = (-1) ^ patOdd ε j * 2 ^ (j - patOdd ε j) := by
    intro j _
    rw [two_pow_mul_pow (2 : ZMod 5) (patOdd_le ε j), show (2 : ZMod 5) * 2 = -1 from rfl]
  rw [sum_congr rfl hterm] at hh
  rw [← ZMod.natCast_eq_zero_iff]
  have h3 : (3 : ZMod 5) ≠ 0 := three_ne_zero_five
  constructor
  · intro hS
    rw [hS, mul_zero] at hh
    exact (mul_eq_zero.1 hh.symm).resolve_left (pow_ne_zero _ h3)
  · intro hT
    rw [hT, mul_zero] at hh
    exact (mul_eq_zero.1 hh).resolve_left h3

/-- **Counted by classes**: `5 ∣ S ⟺ N₀ + 2N₁ + 4N₂ + 3N₃ ≡ 0 mod 5`, `N_r` the odd steps `j` with `j + c(j) ≡ r mod 4`. -/
theorem five_count (ε : ℕ → Bool) (K : ℕ) :
    5 ∣ patGap ε K ↔
      5 ∣ ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 0)).card +
        2 * ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 1)).card +
        4 * ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 2)).card +
        3 * ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 3)).card := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hh := patGap_heights_inv (R := ZMod 5) (u := 2) rfl ε K
  set s := (range K).filter (fun j => ε j = true)
  have hterm : ∀ j ∈ s, (2 : ZMod 5) ^ j * 2 ^ patOdd ε j = 2 ^ ((j + patOdd ε j) % 4) := by
    intro j _
    rw [← pow_add, two_pow_mod_five]
  rw [sum_congr rfl hterm] at hh
  have hfib : ∑ j ∈ s, (2 : ZMod 5) ^ ((j + patOdd ε j) % 4) =
      ∑ r ∈ range 4, ∑ j ∈ s.filter (fun j => (j + patOdd ε j) % 4 = r), (2 : ZMod 5) ^ ((j + patOdd ε j) % 4) :=
    (sum_fiberwise_of_maps_to (fun j _ => mem_range.2 (Nat.mod_lt _ (by norm_num))) _).symm
  have hconst : ∀ r ∈ range 4, ∑ j ∈ s.filter (fun j => (j + patOdd ε j) % 4 = r), (2 : ZMod 5) ^ ((j + patOdd ε j) % 4) =
      (s.filter (fun j => (j + patOdd ε j) % 4 = r)).card * 2 ^ r := by
    intro r _
    rw [sum_congr rfl (fun j hj => by rw [(mem_filter.1 hj).2]), sum_const, nsmul_eq_mul]
  rw [hfib, sum_congr rfl hconst] at hh
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hh
  have hs : ∀ r, s.filter (fun j => (j + patOdd ε j) % 4 = r) =
      (range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = r) := by
    intro r; rw [filter_filter]
  simp only [hs] at hh
  set N0 := ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 0)).card
  set N1 := ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 1)).card
  set N2 := ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 2)).card
  set N3 := ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 3)).card
  have hcount : ((N0 + 2 * N1 + 4 * N2 + 3 * N3 : ℕ) : ZMod 5) =
      (N0 : ZMod 5) * 2 ^ 0 + N1 * 2 ^ 1 + N2 * 2 ^ 2 + N3 * 2 ^ 3 := by
    push_cast
    rw [show (2 : ZMod 5) ^ 3 = 3 from rfl]
    ring
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, hcount]
  have h3 : (3 : ZMod 5) ≠ 0 := three_ne_zero_five
  constructor
  · intro hS
    rw [hS, mul_zero] at hh
    exact (mul_eq_zero.1 hh.symm).resolve_left (pow_ne_zero _ h3)
  · intro hT
    rw [hT, mul_zero] at hh
    exact (mul_eq_zero.1 hh).resolve_left h3

/-- **At 25**: `25 ∣ S ⟺ Σ_{odd j} 9^{c(j)} 2^{j − c(j)} ≡ 0 mod 25`. -/
theorem twentyfive_dvd_patGap_iff (ε : ℕ → Bool) (K : ℕ) :
    25 ∣ patGap ε K ↔
      ∑ j ∈ (range K).filter (fun j => ε j = true), (9 : ZMod 25) ^ patOdd ε j * 2 ^ (j - patOdd ε j) = 0 := by
  have hh := patGap_heights_inv (R := ZMod 25) (u := 17) rfl ε K
  have hterm : ∀ j ∈ (range K).filter (fun j => ε j = true),
      (2 : ZMod 25) ^ j * 17 ^ patOdd ε j = 9 ^ patOdd ε j * 2 ^ (j - patOdd ε j) := by
    intro j _
    rw [two_pow_mul_pow (17 : ZMod 25) (patOdd_le ε j), show (2 : ZMod 25) * 17 = 9 from rfl]
  rw [sum_congr rfl hterm] at hh
  rw [← ZMod.natCast_eq_zero_iff]
  set T := ∑ j ∈ (range K).filter (fun j => ε j = true), (9 : ZMod 25) ^ patOdd ε j * 2 ^ (j - patOdd ε j)
  have hinv : (17 : ZMod 25) * 3 = 1 := rfl
  constructor
  · intro hS
    rw [hS, mul_zero] at hh
    have : (17 : ZMod 25) ^ patOdd ε K * (3 ^ patOdd ε K * T) = 0 := by rw [← hh, mul_zero]
    rwa [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul] at this
  · intro hT
    rw [hT, mul_zero] at hh
    have : (17 : ZMod 25) * (3 * (patGap ε K : ZMod 25)) = 0 := by rw [hh, mul_zero]
    rwa [← mul_assoc, hinv, one_mul] at this

/-! ## 3. On a cycle -/

/-- **At 5, on a cycle**: if `K ≡ 3m mod 4`, the alternating sum `Σ_{odd j} (−1)^{c(j)} 2^{j − c(j)}` vanishes mod 5. -/
theorem cycle_five {n K : ℕ} (hK : orbit n K = n) (h5 : K % 4 = 3 * (oddSteps n K).card % 4) :
    ∑ j ∈ (range K).filter (fun j => natPat n j = true),
      (-1 : ZMod 5) ^ patOdd (natPat n) j * 2 ^ (j - patOdd (natPat n) j) = 0 := by
  have hD := (five_dvd_gap_iff K _).2 h5
  have hS : (5 : ℤ) ∣ gapSum n K := dvd_trans hD (cycle_dvd hK)
  have hS' : 5 ∣ patGap (natPat n) K := by
    rw [patGap_natPat]; exact_mod_cast hS
  exact (five_dvd_patGap_iff _ _).1 hS'

/-- **At 25, on a cycle**: if `K ≡ 7m mod 20`, the sum `Σ_{odd j} 9^{c(j)} 2^{j − c(j)}` vanishes mod 25. -/
theorem cycle_twentyfive {n K : ℕ} (hK : orbit n K = n) (h25 : K % 20 = 7 * (oddSteps n K).card % 20) :
    ∑ j ∈ (range K).filter (fun j => natPat n j = true),
      (9 : ZMod 25) ^ patOdd (natPat n) j * 2 ^ (j - patOdd (natPat n) j) = 0 := by
  have hD := (twentyfive_dvd_gap_iff K _).2 h25
  have hS : (25 : ℤ) ∣ gapSum n K := dvd_trans hD (cycle_dvd hK)
  have hS' : 25 ∣ patGap (natPat n) K := by
    rw [patGap_natPat]; exact_mod_cast hS
  exact (twentyfive_dvd_patGap_iff _ _).1 hS'

/-- **One odd step fails at 5**: a pattern with one odd step has `5 ∤ S`, its sum being one power of 2. -/
theorem five_one_odd (ε : ℕ → Bool) (K : ℕ) (h1 : patOdd ε K = 1) : ¬5 ∣ patGap ε K := by
  have hh := patGap_heights (F := ℚ) (by norm_num) ε K
  obtain ⟨j, hj⟩ : ∃ j, (range K).filter (fun j => ε j = true) = {j} := by
    unfold patOdd at h1
    exact card_eq_one.1 h1
  have hjK : j ∈ (range K).filter (fun j => ε j = true) := by rw [hj]; exact mem_singleton_self j
  have hc : patOdd ε j = 0 := by
    unfold patOdd
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi hεi
    have : i ∈ (range K).filter (fun j => ε j = true) := by
      simp only [mem_filter, mem_range] at hi hjK ⊢
      exact ⟨by omega, hεi⟩
    rw [hj, mem_singleton] at this
    simp only [mem_range] at hi
    omega
  rw [hj, sum_singleton, hc, pow_zero, div_one, h1, pow_one] at hh
  have hS : patGap ε K = 2 ^ j := by
    have : (patGap ε K : ℚ) = 2 ^ j := by linarith
    exact_mod_cast this
  rw [hS]
  intro h
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h)
  omega

/-- **`odd, even, even` is ruled out at 5**: `K = 3`, `m = 1`, `3 ≡ 3 mod 4`, and `5 ∤ S = 1`. -/
theorem fifth_at_five : 3 % 4 = 3 * patOdd fifthPat 3 % 4 ∧ ¬5 ∣ patGap fifthPat 3 := by
  have h1 : patOdd fifthPat 3 = 1 := by decide
  exact ⟨by rw [h1], five_one_odd fifthPat 3 h1⟩

end RH.Collatz
