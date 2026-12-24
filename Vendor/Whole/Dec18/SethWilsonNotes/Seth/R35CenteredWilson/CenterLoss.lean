import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace R35.Spokes

def finiteLoss : Prop := ∀ (x : ℝ) (_hx : 0 ≤ x) (n : ℕ),
    1 - Real.tanh x ^ n ≤ 2 * n / (Real.exp (2*x) + 1) ∧
    2 * n / (Real.exp (2*x) + 1) ≤ n / (1 + x)

/-- Even long products of saturated factors can stay close to one. -/
theorem tanh_loss : finiteLoss := by
  intro x hx n
  have hp := Real.exp_pos (-x)
  have he := Real.add_one_le_exp (2*x)
  have h₁ : 0 ≤ Real.tanh x := by
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)
  have h₂ : Real.tanh x = (Real.exp (2*x)-1)/(Real.exp (2*x)+1) := by
    rw [Real.tanh_eq, div_eq_div_iff (by positivity) (by positivity), two_mul, Real.exp_add,
      Real.exp_neg]
    field_simp
  constructor
  · have hb := one_add_mul_le_pow (a := Real.tanh x - 1) (by linarith) n
    rw [add_sub_cancel] at hb
    rw [show 2 * (n : ℝ) / (Real.exp (2*x) + 1) = n * (1 - Real.tanh x) by
      rw [h₂]
      field_simp
      ring]
    linarith
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

end R35.Spokes
