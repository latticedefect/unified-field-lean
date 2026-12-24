import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R35.Next
def incrementBound : Prop := ∀ (d x m : ℝ), 0 ≤ d → x - m ≤ 2 →
    d * (x - m) ^ 2 * Real.exp (d * x) ≤
      (1 + 2 * d) * (x - m) * (Real.exp (d * x) - Real.exp (d * m))
theorem exponential_increment : incrementBound := by
  intro d x m hd hx
  have tangent (a b : ℝ) :
      (d * (a - b) + 1) * Real.exp (d * b) ≤ Real.exp (d * a) := by
    have h := Real.add_one_le_exp (d * (a - b))
    rw [mul_sub, Real.exp_sub] at h
    rwa [mul_sub, ← le_div_iff₀ (Real.exp_pos _)]
  rcases le_total m x with h|h
  · have hp : 0 ≤ Real.exp (d * x) - Real.exp (d * m) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hd))
    have hs : d * (x - m) * Real.exp (d * x) ≤
        (1 + 2 * d) * (Real.exp (d * x) - Real.exp (d * m)) := by
      linear_combination tangent x m +
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hd) hp
    linear_combination mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)
  · have hp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hd)
    have hs : (1 + 2 * d) * (Real.exp (d * x) - Real.exp (d * m)) ≤
        d * (x - m) * Real.exp (d * x) := by
      linear_combination tangent m x +
        mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * d by positivity)
    linear_combination mul_le_mul_of_nonpos_left hs (sub_nonpos.mpr h)
end R35.Next
