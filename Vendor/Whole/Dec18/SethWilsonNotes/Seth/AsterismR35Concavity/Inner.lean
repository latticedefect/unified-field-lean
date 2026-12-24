import Mathlib

set_option autoImplicit false

namespace R35

noncomputable def profile (m b t : ℝ) : ℝ :=
  m ^ 2 + (t / 2 + Real.sqrt (t ^ 2 / 4 + b ^ 2 * t))

/-- Two-term Cauchy–Schwarz, including vanishing factors and weights. -/
private theorem weighted_sqrt_mul_le {a c x y u v : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * Real.sqrt (x * u) + c * Real.sqrt (y * v) ≤
      Real.sqrt ((a * x + c * y) * (a * u + c * v)) := by
  rw [Real.sqrt_mul hx, Real.sqrt_mul hy]
  apply Real.le_sqrt_of_sq_le
  have aux (s t w z : ℝ) :
      (a * (s * w) + c * (t * z)) ^ 2 ≤
        (a * s ^ 2 + c * t ^ 2) * (a * w ^ 2 + c * z ^ 2) := by
    calc
      _ ≤ (a * (s * w) + c * (t * z)) ^ 2 + a * c * (s * z - t * w) ^ 2 :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  simpa only [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hu, Real.sq_sqrt hv] using
    aux (Real.sqrt x) (Real.sqrt y) (Real.sqrt u) (Real.sqrt v)

/-- On the ray the radical is the geometric mean of two nonnegative affine factors. -/
theorem concaveOn_profile (m b : ℝ) : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (profile m b) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a c ha hc hac
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have h := weighted_sqrt_mul_le ha hc hx hy
    (show 0 ≤ x / 4 + b ^ 2 by positivity)
    (show 0 ≤ y / 4 + b ^ 2 by positivity)
  have affine : a * (x / 4 + b ^ 2) + c * (y / 4 + b ^ 2) =
      (a * x + c * y) / 4 + b ^ 2 := by
    linarith only [congrArg (fun z : ℝ => z * b ^ 2) hac]
  have factor (z : ℝ) : z * (z / 4 + b ^ 2) = z ^ 2 / 4 + b ^ 2 * z := by ring
  rw [affine, factor, factor, factor] at h
  simp only [smul_eq_mul, profile]
  linarith only [h, congrArg (fun z : ℝ => z * m ^ 2) hac]

theorem monotoneOn_profile (m b : ℝ) : MonotoneOn (profile m b) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold profile
  gcongr

theorem profile_pos (m b t : ℝ) (ht : 0 < t) : 0 < profile m b t := by
  unfold profile
  positivity

theorem profile_nonneg (m b t : ℝ) (ht : 0 ≤ t) : 0 ≤ profile m b t := by
  unfold profile
  positivity

theorem continuousOn_profile (m b : ℝ) : ContinuousOn (profile m b) (Set.Ici (0 : ℝ)) := by
  unfold profile
  fun_prop

theorem differentiableOn_profile (m b : ℝ) :
    DifferentiableOn ℝ (profile m b) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  change 0 < t at ht
  apply DifferentiableAt.differentiableWithinAt
  unfold profile
  fun_prop (disch := positivity)

end R35
