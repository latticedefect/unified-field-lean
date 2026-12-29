import Vendor.Whole.Dec29.ZeroFree.EllipseStep
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Small on a real segment, small above it

* **`off_axis`**: a function bounded by `M` on a disc of radius `2r` and by `ε` on the real segment of length `2r` round its centre is at most `√(ε M)` above the centre up to the height `r/2`. Three lines on ellipses with their foci at the ends of the segment, as in ym_gap's `ellipse_step`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GapToStrip

/-- **Off the axis**: small on a real segment and bounded on a disc round its middle. -/
theorem off_axis {G : ℂ → ℂ} {c r ε M : ℝ} (hr : 0 < r) (hG : DifferentiableOn ℂ G (Metric.ball (c : ℂ) (2 * r))) (hM : ∀ z ∈ Metric.ball (c : ℂ) (2 * r), ‖G z‖ ≤ M) (hε : 0 ≤ ε) (hεM : ε ≤ M) (hM0 : 0 < M)
    (h : ∀ t : ℝ, c - r ≤ t → t ≤ c + r → ‖G t‖ ≤ ε) {y : ℝ} (hy : |y| ≤ r / 2) : ‖G (c + y * Complex.I)‖ ≤ ε ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
  set f : ℂ → ℂ := fun s => G ((c : ℂ) + r * Complex.cosh s) with hf
  have hmem : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → (c : ℂ) + r * Complex.cosh s ∈ Metric.ball (c : ℂ) (2 * r) := fun s h0 h1 => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
    refine mul_lt_mul_of_pos_right ?_ hr
    have h2 : ‖Complex.cosh s‖ ≤ Real.cosh s.re := by
      unfold Complex.cosh
      rw [norm_div, Real.cosh_eq]
      have := norm_add_le (Complex.exp s) (Complex.exp (-s))
      rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at this
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      exact div_le_div_of_nonneg_right this two_pos.le
    have h3 : Real.cosh s.re ≤ Real.cosh 1 := by rw [Real.cosh_le_cosh, abs_of_nonneg h0, abs_one]; exact h1
    exact (h2.trans h3).trans_lt YangMills.VitaliDoor.cosh_one_lt_two
  have hdiff : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalClosedStrip 0 1) := fun s hs => by
    have h1 := hG.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem s hs.1 hs.2))
    exact (h1.comp s ((differentiableAt_const _).add ((differentiableAt_const _).mul Complex.differentiable_cosh.differentiableAt))).differentiableWithinAt
  have hd : DiffContOnCl ℂ f (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    have hcl : closure (Complex.HadamardThreeLines.verticalStrip 0 1) = Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
      show closure (Complex.re ⁻¹' Set.Ioo 0 1) = Complex.re ⁻¹' Set.Icc 0 1
      rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
    rw [← hcl] at hdiff
    exact hdiff.diffContOnCl
  have hB : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM _ (hmem s hs.1 hs.2)⟩
  have hza : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖f z‖ ≤ ε := fun z hz => by
    have hz0 : z.re = 0 := hz
    have hcos : (c : ℂ) + r * Complex.cosh z = ((c + r * Real.cos z.im : ℝ) : ℂ) := by
      have hzI : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hz0]
      conv_lhs => rw [hzI, Complex.cosh_mul_I, ← Complex.ofReal_cos]
      push_cast; ring
    show ‖G ((c : ℂ) + r * Complex.cosh z)‖ ≤ ε
    rw [hcos]
    exact h _ (by nlinarith [Real.neg_one_le_cos z.im]) (by nlinarith [Real.cos_le_one z.im])
  have hzb : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖f z‖ ≤ M := fun z hz => by
    have hz1 : z.re = 1 := hz
    exact hM _ (hmem z (by rw [hz1]; norm_num) hz1.le)
  -- the point above `c`
  set w := Real.arsinh (|y| / r) with hw
  have w0 : 0 ≤ w := Real.arsinh_nonneg_iff.2 (by positivity)
  have w1 : w ≤ 1 / 2 := by
    have h1 : |y| / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; linarith
    have h2 : w ≤ Real.sinh w := Real.self_le_sinh_iff.2 w0
    rw [hw, Real.sinh_arsinh, ← hw] at h2
    linarith
  set τ : ℝ := if 0 ≤ y then Real.pi / 2 else -(Real.pi / 2) with hτ
  have hp : f (w + τ * Complex.I) = G (c + y * Complex.I) := by
    show G _ = G _
    congr 2
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sinh, hw, Real.sinh_arsinh]
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    rw [hτ]
    split_ifs with h0
    · rw [Real.cos_pi_div_two, Real.sin_pi_div_two, abs_of_nonneg h0]; push_cast; field_simp; ring
    · rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, abs_of_neg (not_le.1 h0)]; push_cast; field_simp; ring
  have hxz : (w + τ * Complex.I : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    show 0 ≤ (w + τ * Complex.I : ℂ).re ∧ (w + τ * Complex.I : ℂ).re ≤ 1
    simp; exact ⟨w0, by linarith⟩
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' f hxz hd hB hza hzb
  rw [hp] at key
  have hre : (w + τ * Complex.I : ℂ).re = w := by simp
  rw [hre] at key
  exact key.trans (YangMills.VitaliDoor.interp_le_half hε hεM hM0 w0 w1)

end RH.GapToStrip

end

#print axioms RH.GapToStrip.off_axis
