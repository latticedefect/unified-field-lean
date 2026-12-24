import Mathlib

set_option autoImplicit false

namespace R35

/-- The quotient differs from the secant slope based at zero by the
    nonnegative, decreasing function `t ↦ F 0 / t`. -/
theorem antitoneOn_ratio (F : ℝ → ℝ) (hc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) F)
    (hz : 0 ≤ F 0) : AntitoneOn (fun t => F t / t) (Set.Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  change 0 < s at hs
  change 0 < t at ht
  have h := hc.antitoneOn_slope_gt (Set.self_mem_Ici (a := 0)) ⟨hs.le, hs⟩ ⟨ht.le, ht⟩ hst
  simp only [slope_def_field, sub_zero, sub_div] at h
  change F t / t ≤ F s / s
  linarith only [h, div_le_div_of_nonneg_left hz hs hst]

/-- The powers in the change of variable cancel in the first derivative. -/
theorem hasDerivAt_powerLift (F : ℝ → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hp : ∀ t : ℝ, 0 < t → 0 < F t)
    (hd : DifferentiableOn ℝ F (Set.Ioi (0 : ℝ))) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => F (y ^ (1 / r)) ^ r)
      ((F (x ^ (1 / r)) / x ^ (1 / r)) ^ (r - 1) * deriv F (x ^ (1 / r))) x := by
  have hr0 := zero_lt_one.trans_le hr
  have ht := Real.rpow_pos_of_pos hx (1 / r)
  have hdF := (hd.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
  have hdroot := Real.hasDerivAt_rpow_const (x := x) (p := 1 / r) (Or.inl hx.ne')
  have hchain := (hdF.comp x hdroot).rpow_const (Or.inr hr)
  have hpow : x ^ (1 / r - 1) = ((x ^ (1 / r)) ^ (r - 1))⁻¹ := by
    rw [← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
    congr 1
    field_simp
    ring
  convert! hchain using 1
  rw [Real.div_rpow (hp _ ht).le ht.le, hpow]
  simp only [Function.comp_apply, div_eq_mul_inv, one_mul]
  field_simp

/-- Taking the r-th power after the inverse power substitution preserves
    concavity for increasing, positive concave functions on the ray. -/
theorem concaveOn_powerLift (F : ℝ → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) F)
    (hn : MonotoneOn F (Set.Ici (0 : ℝ))) (hp : ∀ t : ℝ, 0 < t → 0 < F t)
    (ht : ContinuousOn F (Set.Ici (0 : ℝ)))
    (hd : DifferentiableOn ℝ F (Set.Ioi (0 : ℝ))) (hz : 0 ≤ F 0) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => F (x ^ (1 / r)) ^ r) := by
  have hr0 := zero_lt_one.trans_le hr
  have hq := (one_div_pos.mpr hr0).le
  have hroot : ContinuousOn (fun x : ℝ => x ^ (1 / r)) (Set.Ici 0) :=
    continuousOn_id.rpow_const (fun _ _ => Or.inr hq)
  have hcont := ht.comp hroot (fun _ hx => Real.rpow_nonneg hx _)
  have hdF : AntitoneOn (deriv F) (Set.Ioi (0 : ℝ)) :=
    (hc.subset Set.Ioi_subset_Ici_self (convex_Ioi _)).antitoneOn_deriv
      (fun _ hx => hd.differentiableAt (isOpen_Ioi.mem_nhds hx))
  have hnonneg (t : ℝ) (ht' : 0 < t) : 0 ≤ deriv F t := by
    rw [← derivWithin_of_isOpen isOpen_Ioi ht']
    exact (hn.mono Set.Ioi_subset_Ici_self).derivWithin_nonneg
  have hder := hasDerivAt_powerLift F r hr hp hd
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    (hcont.rpow_const (fun _ _ => Or.inr hr0.le)) ?_ ?_
  · rw [interior_Ici]
    exact fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    have sx := Real.rpow_pos_of_pos hx (1 / r)
    have sy := Real.rpow_pos_of_pos hy (1 / r)
    have hst := Real.rpow_le_rpow (Set.mem_Ioi.mp hx).le hxy hq
    rw [(hder x hx).deriv, (hder y hy).deriv]
    exact mul_le_mul
      (Real.rpow_le_rpow (div_nonneg (hp _ sy).le sy.le)
        (antitoneOn_ratio F hc hz sx sy hst) (sub_nonneg.mpr hr))
      (hdF sx sy hst) (hnonneg _ sy)
      (Real.rpow_nonneg (div_nonneg (hp _ sx).le sx.le) _)

end R35
