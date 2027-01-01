import Mathlib

/-!
# Why a multiplicity is a whole number, and why `φ` is not one

Mined from OpenAI's release of 31 December 2026 (tensor curve I and II): a multiplicity is known there only as a trace, and it is whole because `n` copies have an antisymmetric part whose rank, `m(m − 1)⋯(m − n + 1)/n!`, cannot be negative.

* **`whole_iff`**: a real `m` is a natural number exactly when `m(m − 1)⋯(m − n + 1) ≥ 0` for every `n`.
* **`phi_three`**: three copies of `φ` have antisymmetric rank `−φ⁻²/6`.
* **`spin_half_not_whole`**: the spin-½ of `SU(2)` at level `k ≥ 2` has quantum dimension `2cos(π/(k + 2))`, strictly between `1` and `2`, and three copies have a negative antisymmetric rank. `k = 3` is `φ` (`RH.ThesisCh4`, item 140).

So no exchange of copies by permutations has `φ`, or any of these, as its multiplicity: the exchange has to be a braid, in which going round twice is not nothing. That last sentence is the known reading (Doplicher, Haag and Roberts; Jones) and is not proved here. What is proved is the sign.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WholeCounts

open Real Finset

/-- `n!` times the rank of the antisymmetric part of `n` copies of something of dimension `m`. -/
def anti (m : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (m - i)

/-- **A multiplicity whose antisymmetric parts are not negative is a whole number**, and conversely. -/
theorem whole_iff (m : ℝ) : (∀ n, 0 ≤ anti m n) ↔ ∃ k : ℕ, m = k := by
  constructor
  · intro h
    have h0 : 0 ≤ m := by simpa [anti] using h 1
    by_contra hc
    push Not at hc
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one m
    have h3 := h (⌊m⌋₊ + 2)
    rw [anti, prod_range_succ] at h3
    have h4 : 0 < ∏ i ∈ range (⌊m⌋₊ + 1), (m - i) := prod_pos fun i hi => by
      have h5 : (i : ℝ) ≤ ⌊m⌋₊ := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
      exact sub_pos.2 (lt_of_le_of_ne (h5.trans h1) (hc i).symm)
    have h6 := nonneg_of_mul_nonneg_right h3 h4
    push_cast at h6
    linarith
  · rintro ⟨k, rfl⟩ n
    by_cases hn : n ≤ k
    · exact prod_nonneg fun i hi => sub_nonneg.2 (by exact_mod_cast (mem_range.1 hi).le.trans hn)
    · rw [anti, prod_eq_zero (mem_range.2 (not_le.1 hn)) (sub_self _)]

/-- Between one and two, three copies go negative. -/
theorem three_neg {m : ℝ} (h1 : 1 < m) (h2 : m < 2) : anti m 3 < 0 := by
  have e : anti m 3 = m * (m - 1) * (m - 2) := by simp [anti, prod_range_succ]
  rw [e]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)

/-- **Three copies of `φ`**: `φ(φ − 1)(φ − 2) = −φ⁻²`. -/
theorem phi_three : anti goldenRatio 3 = -(goldenRatio⁻¹) ^ 2 := by
  have e : anti goldenRatio 3 = goldenRatio * (goldenRatio - 1) * (goldenRatio - 2) := by simp [anti, prod_range_succ]
  have h := goldenRatio_sq
  have hi : goldenRatio⁻¹ = goldenRatio - 1 := inv_eq_of_mul_eq_one_right (by linear_combination h)
  rw [e, hi]
  linear_combination (goldenRatio - 1) * h

/-- **The spin-½ of `SU(2)` at level `k ≥ 2` is not a multiplicity.** -/
theorem spin_half_not_whole {k : ℕ} (hk : 2 ≤ k) : 1 < 2 * cos (π / (k + 2)) ∧ 2 * cos (π / (k + 2)) < 2 ∧ anti (2 * cos (π / (k + 2))) 3 < 0 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < π / (k + 2) := by positivity
  have h1 : π / (k + 2) < π / 3 := div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  have h2 : 1 / 2 < cos (π / (k + 2)) := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith [pi_pos]) h1
  have h3 : cos (π / (k + 2)) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) h0
  exact ⟨by linarith, by linarith, three_neg (by linarith) (by linarith)⟩

end RH.WholeCounts

#print axioms RH.WholeCounts.whole_iff
#print axioms RH.WholeCounts.phi_three
#print axioms RH.WholeCounts.spin_half_not_whole
