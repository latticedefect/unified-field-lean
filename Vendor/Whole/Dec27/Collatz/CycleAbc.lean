import Vendor.Whole.Dec27.Collatz.CycleGap
import Vendor.Whole.Dec14.AbcEffective.AbcEffective
import Vendor.Whole.Dec14.AbcRow.AbcRow

/-!
# Modularity on a Collatz cycle: effective abc bounds the least element

The tree's route from modularity to abc: the Frey curve of `A + B = C`, Szpiro on its discriminant, and OpenAI's
effective abc with the explicit multiplier `cutoff δ` (`RH.AbcEffective.explicit_abc`, with the Frey side in
`RH.AbcEffective.frey_szpiro_legs_explicit`). Applied to the one triple a Collatz cycle carries,

  `3^m + (2^K − 3^m) = 2^K`,

whose radical is `6 · rad(2^K − 3^m) ≤ 6 (2^K − 3^m)` (`radical_three_pow_mul_two_pow_le`), it gives
`2^K ≤ cutoff δ · (6 (2^K − 3^m))^{1+δ}` (`two_pow_le_cutoff_gap`): the gap of a cycle is at least `2^{K(1 − δ')}`.
With the gap of a cycle (`RH.Collatz.cycle_gap`, `(3n₀ + 1)(2^K − 3^m) ≤ m 2^K`):

* `cycle_least_le_abc`: every element-bound `n₀` of a cycle with `K` steps and `m` odd steps has
  `(3n₀ + 1)^{1+δ} ≤ cutoff δ · (6m)^{1+δ} · (2^K)^δ`, i.e. `3n₀ + 1 ≤ 6m · cutoff(δ)^{1/(1+δ)} · 2^{Kδ/(1+δ)}`.
* `cycle_least_le_trivial`: what the cycle gives with no abc, `3n₀ + 1 ≤ m 2^K` (the gap is at least 1).
* `cycle_least_sq_abc`: at `δ = 1`, `(3n₀ + 1)² ≤ cutoff 1 · (6m)² · 2^K`.

So abc moves the exponent of `2^K` in the bound on the least element of a cycle from `1` to `δ/(1 + δ)`, for every
`δ > 0`. It does not exclude a cycle: nothing here bounds the least element of a cycle from below in terms of `K`.
-/

set_option autoImplicit false

namespace RH.Collatz

open Finset OAI.NumberTheory.ABC

/-- `rad(3^m · d · 2^K) ≤ 6d` for `m, K ≥ 1` and `d ≥ 1`. -/
theorem radical_three_pow_mul_two_pow_le {m K d : ℕ} (hm : m ≠ 0) (hK : K ≠ 0) (hd : 0 < d) :
    radical (3 ^ m * d * 2 ^ K) ≤ 6 * d := by
  have h := RH.AbcRow.radical_pow_mul_pow_mul_pow (x := 3) (y := d) (z := 2) (a := m) (b := 1) (c := K)
    (by norm_num) hd.ne' (by norm_num) hm one_ne_zero hK
  rw [pow_one] at h
  rw [h]
  calc radical (3 * d * 2) ≤ 3 * d * 2 := RH.AbcRow.radical_le (by positivity)
    _ = 6 * d := by ring

/-- **Effective abc on the gap of `2^K` over `3^m`.** For `m, K ≥ 1` and `3^m < 2^K`:
`2^K ≤ cutoff δ · (6 (2^K − 3^m))^{1+δ}`, from `RH.AbcEffective.explicit_abc` on `3^m + (2^K − 3^m) = 2^K`. -/
theorem two_pow_le_cutoff_gap (δ : ℝ) (hδ : 0 < δ) {m K : ℕ} (hm : 0 < m) (hK : 0 < K)
    (hlt : 3 ^ m < 2 ^ K) :
    ((2 ^ K : ℕ) : ℝ) ≤
      (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) * ((6 * (2 ^ K - 3 ^ m) : ℕ) : ℝ) ^ (1 + δ) := by
  have hd : 0 < 2 ^ K - 3 ^ m := Nat.sub_pos_of_lt hlt
  have hsum : 3 ^ m + (2 ^ K - 3 ^ m) = 2 ^ K := Nat.add_sub_cancel' hlt.le
  have hcop : Nat.Coprime (3 ^ m) (2 ^ K - 3 ^ m) :=
    (Nat.coprime_sub_self_right hlt.le).2 (Nat.Coprime.pow m K (by norm_num))
  have habc := RH.AbcEffective.explicit_abc δ hδ (pow_pos (by norm_num) m) hd hcop hsum
  have hrad := radical_three_pow_mul_two_pow_le hm.ne' hK.ne' hd
  refine habc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) (by linarith)

/-- **No abc: the least element of a cycle is below `m 2^K`.** If `n₀` is at most every element of a closed orbit of a
positive `n` with `K ≥ 1` steps, `m` of them odd, then `3n₀ + 1 ≤ m 2^K`. -/
theorem cycle_least_le_trivial {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i) :
    3 * n₀ + 1 ≤ (oddSteps n K).card * 2 ^ K := by
  obtain ⟨-, hlt⟩ := three_pow_lt_two_pow hn hK0 hK
  have hgap := cycle_gap hn hK h₀
  have hd : 1 ≤ 2 ^ K - 3 ^ (oddSteps n K).card := Nat.sub_pos_of_lt hlt
  calc 3 * n₀ + 1 = (3 * n₀ + 1) * 1 := (mul_one _).symm
    _ ≤ (3 * n₀ + 1) * (2 ^ K - 3 ^ (oddSteps n K).card) := Nat.mul_le_mul_left _ hd
    _ ≤ _ := hgap

/-- **Modularity on a Collatz cycle.** If `n₀` is at most every element of a closed orbit of a positive `n` with
`K ≥ 1` steps, `m` of them odd, then for every `δ > 0`:
`(3n₀ + 1)^{1+δ} ≤ cutoff δ · (6m)^{1+δ} · (2^K)^δ`. -/
theorem cycle_least_le_abc (δ : ℝ) (hδ : 0 < δ) {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K)
    (hK : orbit n K = n) (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i) :
    ((3 * n₀ + 1 : ℕ) : ℝ) ^ (1 + δ) ≤
      (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) * ((6 * (oddSteps n K).card : ℕ) : ℝ) ^ (1 + δ) *
        ((2 ^ K : ℕ) : ℝ) ^ δ := by
  obtain ⟨hne, hlt⟩ := three_pow_lt_two_pow hn hK0 hK
  have hm0 : 0 < (oddSteps n K).card := hne.card_pos
  have hgap := cycle_gap hn hK h₀
  generalize (oddSteps n K).card = m at hm0 hlt hgap ⊢
  have habc := two_pow_le_cutoff_gap δ hδ hm0 hK0 hlt
  have hnat : (3 * n₀ + 1) * (6 * (2 ^ K - 3 ^ m)) ≤ 6 * m * 2 ^ K := by
    generalize 2 ^ K - 3 ^ m = d at hgap ⊢
    calc (3 * n₀ + 1) * (6 * d) = 6 * ((3 * n₀ + 1) * d) := by ring
      _ ≤ 6 * (m * 2 ^ K) := Nat.mul_le_mul_left 6 hgap
      _ = 6 * m * 2 ^ K := by ring
  have h1 : ((3 * n₀ + 1 : ℕ) : ℝ) * ((6 * (2 ^ K - 3 ^ m) : ℕ) : ℝ) ≤
      ((6 * m : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast hnat
  have hP : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast pow_pos two_pos K
  have ha : (0 : ℝ) ≤ ((3 * n₀ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ ((6 * (2 ^ K - 3 ^ m) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ ((6 * m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) := Nat.cast_nonneg _
  generalize ((3 * n₀ + 1 : ℕ) : ℝ) = a at h1 ha ⊢
  generalize ((6 * (2 ^ K - 3 ^ m) : ℕ) : ℝ) = D at h1 hD habc ⊢
  generalize ((6 * m : ℕ) : ℝ) = M at h1 hM ⊢
  generalize ((2 ^ K : ℕ) : ℝ) = P at h1 hP habc ⊢
  generalize (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) = c at hc habc ⊢
  have h1' : (a * D) ^ (1 + δ) ≤ (M * P) ^ (1 + δ) :=
    Real.rpow_le_rpow (mul_nonneg ha hD) h1 (by linarith)
  rw [Real.mul_rpow ha hD, Real.mul_rpow hM hP.le] at h1'
  have hPpow : P ^ (1 + δ) = P * P ^ δ := by
    rw [Real.rpow_add hP, Real.rpow_one]
  have h2 : a ^ (1 + δ) * P ≤ c * M ^ (1 + δ) * P ^ δ * P := by
    calc a ^ (1 + δ) * P ≤ a ^ (1 + δ) * (c * D ^ (1 + δ)) :=
          mul_le_mul_of_nonneg_left habc (Real.rpow_nonneg ha _)
      _ = c * (a ^ (1 + δ) * D ^ (1 + δ)) := by ring
      _ ≤ c * (M ^ (1 + δ) * P ^ (1 + δ)) := mul_le_mul_of_nonneg_left h1' hc
      _ = c * M ^ (1 + δ) * P ^ δ * P := by rw [hPpow]; ring
  exact le_of_mul_le_mul_right h2 hP

/-- **At `δ = 1`:** `(3n₀ + 1)² ≤ cutoff 1 · (6m)² · 2^K` for every element-bound `n₀` of a cycle. -/
theorem cycle_least_sq_abc {n K n₀ : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (h₀ : ∀ i ∈ range K, n₀ ≤ orbit n i) :
    ((3 * n₀ + 1 : ℕ) : ℝ) ^ 2 ≤
      (OAI.NumberTheory.ABC.Effective.cutoff 1 : ℝ) * ((6 * (oddSteps n K).card : ℕ) : ℝ) ^ 2 *
        ((2 ^ K : ℕ) : ℝ) := by
  have h := cycle_least_le_abc 1 one_pos hn hK0 hK h₀
  have e : (1 : ℝ) + 1 = 2 := by norm_num
  rw [e, Real.rpow_two, Real.rpow_two, Real.rpow_one] at h
  exact h

end RH.Collatz
