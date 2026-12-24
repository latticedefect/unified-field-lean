import Mathlib

set_option autoImplicit false

namespace R35.Ward

def orthogonalFit : Prop := ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) (_hz : inner ℝ y z = 0),
    inner ℝ x y ^ 2 + (2 * inner ℝ x z - inner ℝ z z) * inner ℝ y y ≤
      inner ℝ x x * inner ℝ y y

/-- Test x against any z orthogonal to y, including z = 0. -/
theorem orthogonal_witness : orthogonalFit := by
  intro H _ _ x y z hz
  have h := real_inner_mul_inner_self_le (x - z) y
  simp only [inner_sub_left, inner_sub_right, real_inner_comm y z,
    real_inner_comm x z, hz, sub_zero] at h
  linarith only [h]

end R35.Ward
