import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R35.Cut
def overlapLoss : Prop := ∀ {n : ℕ} (t : Fin n → ℝ),
    (1 - ∏ i, Real.tanh (t i)) ^ 2 ≤ 2 * (1 - ∏ i, Real.tanh (t i)) ∧
    1 - ∏ i, Real.tanh (t i) ≤ ∑ i, (1 - Real.tanh (t i)) ∧
    ∑ i, (1 - Real.tanh (t i)) ≤ ∑ i, Real.exp (-t i)
theorem overlap_loss : overlapLoss := by
  intro n t
  have bound (s : Finset (Fin n)) : |∏ i ∈ s, Real.tanh (t i)| ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, abs_mul]
      exact (mul_le_mul (Real.abs_tanh_lt_one _).le ih (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  have sum (s : Finset (Fin n)) :
      1 - ∏ i ∈ s, Real.tanh (t i) ≤ ∑ i ∈ s, (1 - Real.tanh (t i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have h := mul_nonneg (sub_nonneg.mpr (Real.tanh_lt_one (t i)).le)
        (sub_nonneg.mpr (abs_le.mp (bound s)).2)
      linarith only [h, ih]
  have he (x : ℝ) : 1 - Real.tanh x ≤ Real.exp (-x) := by
    have h := Real.one_le_cosh x
    rw [Real.cosh_eq] at h
    rw [Real.tanh_eq, sub_le_comm, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-x)).le]
  refine ⟨?_, sum _, Finset.sum_le_sum (fun i _ => he (t i))⟩
  have ha := abs_le.mp (bound Finset.univ)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (neg_le_iff_add_nonneg.mp ha.1)]
end R35.Cut
