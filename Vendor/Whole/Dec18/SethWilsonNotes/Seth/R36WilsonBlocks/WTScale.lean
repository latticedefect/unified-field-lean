import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCFlow

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace R35.Block

noncomputable def micro (a : ℝ) (r : ℕ) : ℝ := a / (2 : ℝ)^r

theorem micro_pos {a : ℝ} (ha : 0 < a) (r : ℕ) : 0 < micro a r := by
  unfold micro
  positivity

theorem micro_sq (a : ℝ) (r : ℕ) : (micro a r)^2 = a^2 / 4^r := by
  rw [micro, div_pow, ← pow_mul, Nat.mul_comm r 2, pow_mul]
  norm_num

/-- Two steps at half the increment give at least one full step. -/
theorem micro_gain {a : ℝ} (ha : 0 < a) (r m : ℕ) :
    (1+a)^m ≤ (1+micro a r)^((2 : ℕ)^r*m) := by
  have hg : 1+a ≤ (1+micro a r)^((2 : ℕ)^r) := by
    induction r with
    | zero => simp [micro]
    | succ r ih =>
      have he : micro a r = 2 * micro a (r+1) := by
        unfold micro
        rw [pow_succ]
        field_simp
      have hs : 1+micro a r ≤ (1+micro a (r+1))^2 := by
        rw [he]
        linarith only [sq_nonneg (micro a (r+1))]
      rw [pow_succ' (2 : ℕ) r, pow_mul]
      exact ih.trans (pow_le_pow_left₀ (add_nonneg zero_le_one (micro_pos ha r).le) hs _)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hg m

theorem exp_rate {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.sqrt 2 / (1+a)^m = Real.sqrt 2 * Real.exp (-(Real.log (1+a) * m)) := by
  rw [Real.exp_neg, mul_comm (Real.log (1+a)), Real.exp_nat_mul,
    Real.exp_log (by positivity : 0 < 1+a), div_eq_mul_inv]

end R35.Block
