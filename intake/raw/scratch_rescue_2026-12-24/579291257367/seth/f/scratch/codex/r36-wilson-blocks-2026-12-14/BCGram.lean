import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace R35.Block

theorem gram3 (a b z c : ℝ) (hs : c^2 < 1/2) :
    (1 - c^2/(1-c^2))*z^2 ≤ (a^2 + b^2 + 2*(-c*a*b)) + z^2 + 2*(0 + -c*b*z) := by
  have hd : 0 < 1 - c^2 := by linarith
  apply le_of_mul_le_mul_left _ hd
  rw [mul_comm (1-c^2) ((1-_) * _), mul_right_comm, sub_mul,
    div_mul_cancel₀ _ hd.ne']
  linarith only [mul_nonneg hd.le (sq_nonneg (a - c*b)), sq_nonneg ((1-c^2)*b - c*z)]

end R35.Block
