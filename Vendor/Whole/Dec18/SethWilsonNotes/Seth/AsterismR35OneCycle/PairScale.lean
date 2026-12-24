import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OneCycle

set_option autoImplicit false

namespace R35

private theorem scale_cubic (d a b : ℝ) (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (d * a) ^ ((1 : ℝ) / 3) * (d * b) ^ ((2 : ℝ) / 3) =
      d * (a ^ ((1 : ℝ) / 3) * b ^ ((2 : ℝ) / 3)) := by
  rw [Real.mul_rpow hd ha, Real.mul_rpow hd hb, mul_mul_mul_comm,
    ← Real.rpow_add_of_nonneg hd (by norm_num) (by norm_num)]
  norm_num

/-- Scaling the joint squared energies, including the clamped remainder,
scales the off-corner one-cycle estimate by the square root. -/
theorem lp1c_scale (s M u v g : ℝ) {p : ℝ} (hp : p = 3 ∨ p = 4)
    (hM : 0 ≤ M) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    lp1c p s 0 (M * u) (M * v) (M * g) = Real.sqrt M * lp1c p s 0 u v g := by
  have h4 : (2 * (M * u)^2) ^ ((1 : ℝ) / 4) =
      Real.sqrt M * (2 * u^2) ^ ((1 : ℝ) / 4) := by
    rw [show 2 * (M * u)^2 = M^2 * (2 * u^2) by ring,
      Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast_mul hM,
      Real.sqrt_eq_rpow]
    norm_num
  have hmax (a b : ℝ) :
      max 0 (M * g - a * (M * u) - b * (M * v)) =
        M * max 0 (g - a * u - b * v) := by
    rw [mul_max_of_nonneg _ _ hM, mul_zero]
    congr 1
    ring
  have hs (a : ℝ) (ha : 0 ≤ a) : Real.sqrt (M * a) = Real.sqrt M * Real.sqrt a := by
    rw [mul_comm M, Real.sqrt_mul ha, mul_comm]
  have hc := scale_cubic (Real.sqrt M) (Real.sqrt u) ((2 * u^2) ^ ((1 : ℝ) / 4))
    (by positivity) (by positivity) (by positivity)
  simp only [lp1c, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add, sub_zero,
    h4, hmax, hs u hu, hs v hv]
  rw [Real.sqrt_mul hM]
  rcases hp with rfl | rfl
  · simp only [if_neg (by norm_num : (3 : ℝ) ≠ 4), hc]
    ring
  · simp only [if_true]
    ring

end R35
