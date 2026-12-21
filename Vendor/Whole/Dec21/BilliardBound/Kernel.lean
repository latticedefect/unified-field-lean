import Vendor.Whole.Dec21.BilliardBound.ReflectionGroup

/-!
# Point-pair kernels on the half plane

`uu z w = |z − w|²/(Im z · Im w)`, which is `2(cosh d(z, w) − 1)`, so every function of it is invariant under isometries.

* `Cut b`: `b` is continuous and `b(u) = 0` for `u ≥ 1/100`.
* `kernel_mass`: `∫ |b(uu z w)| dμ(w)` is bounded by one constant for all `z`.
* `kernel_support`: for `z` near `z₀`, `b(uu z w) = 0` off a fixed compact set of `w`.
* `hb`, `b1`, `b2`: a smooth cut-off that is positive at `0`, and the profiles of its gradient and of its Laplacian.

On the proof path: the kernels of the smoothing operator in `RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane

open scoped ENNReal ContDiff MatrixGroups

/-! ## 1. The point-pair invariant -/

/-- `|z − w|²/(Im z · Im w)`. -/
noncomputable def uu (z w : ℂ) : ℝ := Complex.normSq (z - w) / (z.im * w.im)

theorem uu_symm (z w : ℂ) : uu z w = uu w z := by
  unfold uu
  rw [← Complex.normSq_neg, neg_sub, mul_comm]

theorem uu_self (z : ℂ) : uu z z = 0 := by simp [uu]

theorem uu_nonneg (z w : ℍ) : 0 ≤ uu z w :=
  div_nonneg (Complex.normSq_nonneg _) (mul_pos z.im_pos w.im_pos).le

theorem uu_cosh (z w : ℍ) : uu z w = 2 * (Real.cosh (dist z w) - 1) := by
  have h1 := z.im_pos
  have h2 := w.im_pos
  rw [cosh_dist, uu, Complex.dist_eq, Complex.sq_norm]
  simp only [coe_im]
  field_simp
  ring

theorem uu_smul (g : W) (z w : ℍ) : uu (g • z : ℍ) (g • w : ℍ) = uu z w := by
  rw [uu_cosh, uu_cosh, dist_smul]

theorem dist_le_of_uu {z w : ℍ} (h : uu z w < 1) : dist z w ≤ 1 := by
  by_contra hc
  push Not at hc
  have h1 : dist z w / 2 ≤ Real.sinh (dist z w / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h2 : Real.cosh (dist z w) = 1 + 2 * Real.sinh (dist z w / 2) ^ 2 := by
    have e := Real.cosh_two_mul (dist z w / 2)
    rw [Real.cosh_sq, mul_div_cancel₀ _ (two_ne_zero)] at e
    linarith
  rw [uu_cosh, h2] at h
  nlinarith

theorem continuous_uu : Continuous fun p : ℍ × ℍ => uu p.1 p.2 := by
  have : (fun p : ℍ × ℍ => uu p.1 p.2) = fun p => 2 * (Real.cosh (dist p.1 p.2) - 1) := funext fun p => uu_cosh _ _
  rw [this]
  fun_prop

/-! ## 2. The area of a ball -/

theorem volume_ball (z : ℍ) : volume (Metric.closedBall z 1) = volume (Metric.closedBall UpperHalfPlane.I 1) := by
  obtain ⟨s, hs⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
  have e : Metric.closedBall UpperHalfPlane.I 1 = (fun w : ℍ => (s : GL (Fin 2) ℝ) • w) ⁻¹' Metric.closedBall z 1 := by
    ext w
    simp only [Metric.mem_closedBall, mem_preimage]
    have : dist (s • w) z = dist w UpperHalfPlane.I := by rw [← hs, dist_smul]
    rw [← this]
    rfl
  rw [e, measure_preimage_smul_of_nullMeasurableSet Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]

theorem volume_ball_lt_top : volume (Metric.closedBall UpperHalfPlane.I 1 : Set ℍ) < ⊤ :=
  (isCompact_closedBall _ _).measure_lt_top

/-! ## 3. Cut-off profiles -/

/-- `b` is continuous and vanishes from `1/100` on. -/
def Cut (b : ℝ → ℝ) : Prop := Continuous b ∧ ∀ u, 1 / 100 ≤ u → b u = 0

theorem Cut.bounded {b : ℝ → ℝ} (h : Cut b) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, 0 ≤ u → |b u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 100)).exists_bound_of_continuousOn h.1.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u hu => ?_⟩
  rcases le_or_gt (1 / 100) u with h1 | h1
  · rw [h.2 u h1, abs_zero]; exact le_max_right _ _
  · exact (hM u ⟨hu, h1.le⟩).trans (le_max_left _ _)

theorem Cut.zero_of_dist {b : ℝ → ℝ} (h : Cut b) {z w : ℍ} (hd : 1 < dist z w) : b (uu z w) = 0 := by
  refine h.2 _ ?_
  by_contra hc
  push Not at hc
  exact absurd (dist_le_of_uu (hc.trans (by norm_num))) (not_le.2 hd)

/-- **One constant bounds the mass of the kernel at every point.** -/
theorem kernel_mass {b : ℝ → ℝ} (h : Cut b) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : ℍ, ∫⁻ w : ℍ, ENNReal.ofReal |b (uu z w)| ≤ C := by
  obtain ⟨M, -, hM⟩ := h.bounded
  refine ⟨ENNReal.ofReal M * volume (Metric.closedBall UpperHalfPlane.I 1 : Set ℍ),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ball_lt_top.ne, fun z => ?_⟩
  rw [← volume_ball z, ← setLIntegral_const, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ Metric.closedBall z 1
  · rw [indicator_of_mem hw]
    exact ENNReal.ofReal_le_ofReal (hM _ (uu_nonneg z w))
  · rw [Metric.mem_closedBall, not_le, dist_comm] at hw
    rw [h.zero_of_dist hw]
    simp

/-- For `z` within `1` of `z₀` the kernel vanishes off the ball of radius `2`. -/
theorem kernel_support {b : ℝ → ℝ} (h : Cut b) {z₀ z w : ℍ} (hz : dist z z₀ < 1) (hw : w ∉ Metric.closedBall z₀ 2) :
    b (uu z w) = 0 := by
  refine h.zero_of_dist ?_
  rw [Metric.mem_closedBall, not_le] at hw
  have := dist_triangle w z z₀
  rw [dist_comm w z] at this
  linarith

/-! ## 4. The profile, its gradient and its Laplacian -/

/-- A smooth cut-off, positive on `u < 1/100`. -/
noncomputable def hb (u : ℝ) : ℝ := expNegInvGlue (1 / 100 - u)

theorem hb_contDiff : ContDiff ℝ ∞ hb := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem hb_nonneg (u : ℝ) : 0 ≤ hb u := expNegInvGlue.nonneg _

theorem hb_pos {u : ℝ} (h : u < 1 / 100) : 0 < hb u := expNegInvGlue.pos_of_pos (by linarith)

theorem hb_cut : Cut hb := ⟨hb_contDiff.continuous, fun u hu => expNegInvGlue.zero_of_nonpos (by linarith)⟩

/-- The derivative of a smooth function that vanishes from `1/100` on does too. -/
theorem cut_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : Cut f) : ContDiff ℝ ∞ (deriv f) ∧ Cut (deriv f) := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  refine ⟨hd, hd.continuous, ?_⟩
  have h1 : ∀ u ∈ Ioi (1 / 100 : ℝ), deriv f u = 0 := by
    intro u hu
    have : f =ᶠ[nhds u] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hu] with t ht using h.2 t (le_of_lt ht)
    rw [this.deriv_eq, deriv_const]
  have h2 : closure (Ioi (1 / 100 : ℝ)) ⊆ {u | deriv f u = 0} :=
    closure_minimal h1 (isClosed_eq hd.continuous continuous_const)
  rw [closure_Ioi] at h2
  exact fun u hu => h2 hu

/-- The profile of the gradient, `|h′(u)| √(u² + 4u)`. -/
noncomputable def b1 (u : ℝ) : ℝ := |deriv hb u| * √(u ^ 2 + 4 * u)

/-- The profile of the Laplacian, `−((u² + 4u) h″(u) + (2u + 4) h′(u))`. -/
noncomputable def b2 (u : ℝ) : ℝ := -((u ^ 2 + 4 * u) * deriv (deriv hb) u + (2 * u + 4) * deriv hb u)

theorem b1_cut : Cut b1 := by
  obtain ⟨h1, h2⟩ := cut_deriv hb_contDiff hb_cut
  refine ⟨?_, fun u hu => by rw [b1, h2.2 u hu]; simp⟩
  unfold b1
  have := h2.1
  fun_prop

theorem b2_cut : Cut b2 := by
  obtain ⟨h1, h2⟩ := cut_deriv hb_contDiff hb_cut
  obtain ⟨h3, h4⟩ := cut_deriv h1 h2
  refine ⟨?_, fun u hu => by rw [b2, h2.2 u hu, h4.2 u hu]; simp⟩
  unfold b2
  have := h2.1
  have := h4.1
  fun_prop

end RH.BilliardBound
