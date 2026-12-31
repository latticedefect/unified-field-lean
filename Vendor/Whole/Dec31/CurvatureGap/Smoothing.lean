import Vendor.Whole.Dec31.CurvatureGap.ExpMem
import Vendor.Whole.Dec31.CurvatureGap.Path
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# A function with a slope on the group is close to smooth functions on matrices with the same slope

* `exists_smooth_lipschitz`: on a finite-dimensional real normed space, a Lipschitz function with constant `a` is within `ε` of a `C^∞`
  function with the same constant. It is the convolution with a normalised bump of radius `ε/(a + 1)`; the constant is kept because the
  translate goes inside the integral and the bump is nonnegative with integral one. The bump, its smoothing and the distance estimate are
  Mathlib's (`ContDiffBump.normed`, `HasCompactSupport.contDiff_convolution_left`, `ContDiffBump.dist_normed_convolution_le`); Mathlib's own
  `UniformContinuous.exists_contDiff_dist_le` does not keep the constant.
* `exists_bound_fderiv`: a `C^∞` function has a bounded and Lipschitz derivative on each ball (compactness and the mean value inequality).
* `exists_approx_of_slope`: the two together for a function given only at points `e i` of the space, extended first with the same constant
  (`LipschitzOnWith.extend_real`, McShane). The conclusion speaks of real numbers only, directional derivatives along lines and norms, and
  not of continuous linear maps, so it applies to matrices with the Hilbert–Schmidt norm, whose topology is not reducibly the one
  `Matrix` carries.
* `exists_smooth_near`: the case of `SU(N)` in `Mat N`, in the form `Smooth F F' M` of `Basic.lean`.

`exp_mem` is in `ExpMem.lean` and `exists_path` in `Path.lean`; both are imported here.

Not here: a bound on `M`. It depends on `ε` and `N` and grows as `ε → 0`; only `a` is uniform.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

section General

open MeasureTheory Set Metric
open scoped ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A Lipschitz function is close to smooth functions with the same constant.** -/
theorem exists_smooth_lipschitz {g : E → ℝ} {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hg : ∀ x y, |g x - g y| ≤ a * ‖x - y‖) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ (∀ x y, |F x - F y| ≤ a * ‖x - y‖) ∧ ∀ x, |F x - g x| ≤ ε := by
  borelize E
  set μ : Measure E := Measure.addHaar
  have hgc : Continuous g := by
    have : LipschitzWith ⟨a, ha⟩ g := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, dist_eq_norm]; exact hg x y
    exact this.continuous
  have hδ : 0 < ε / (a + 1) := by positivity
  set φ : ContDiffBump (0 : E) := ⟨ε / (a + 1) / 2, ε / (a + 1), half_pos hδ, half_lt_self hδ⟩
  have hφ : HasCompactSupport (φ.normed μ) := φ.hasCompactSupport_normed
  have hint : ∀ x, Integrable (fun t => φ.normed μ t * g (x - t)) μ := fun x =>
    hφ.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed.locallyIntegrable hgc x
  set F : E → ℝ := convolution (φ.normed μ) g (ContinuousLinearMap.lsmul ℝ ℝ) μ with hF
  have hFx : ∀ x, F x = ∫ t, φ.normed μ t * g (x - t) ∂μ := fun x => rfl
  refine ⟨F, hφ.contDiff_convolution_left _ φ.contDiff_normed hgc.locallyIntegrable, fun x y => ?_, fun x => ?_⟩
  · rw [hFx, hFx, ← integral_sub (hint x) (hint y), ← Real.norm_eq_abs]
    calc ‖∫ t, (φ.normed μ t * g (x - t) - φ.normed μ t * g (y - t)) ∂μ‖
        ≤ ∫ t, φ.normed μ t * (a * ‖x - y‖) ∂μ := by
          refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (Filter.Eventually.of_forall fun t => ?_)
          rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
          have := hg (x - t) (y - t)
          rwa [sub_sub_sub_cancel_right] at this
      _ = a * ‖x - y‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hgc.aestronglyMeasurable fun y hy => ?_
    rw [Real.dist_eq]
    refine (hg y x).trans ?_
    have h1 : ‖y - x‖ < ε / (a + 1) := by rw [← dist_eq_norm]; exact hy
    calc a * ‖y - x‖ ≤ (a + 1) * (ε / (a + 1)) := mul_le_mul (by linarith) h1.le (norm_nonneg _) (by linarith)
      _ = ε := mul_div_cancel₀ _ (by positivity)

/-- **The derivative of a smooth function is bounded and Lipschitz on a ball.** -/
theorem exists_bound_fderiv {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (r : ℝ) :
    ∃ M : ℝ, (∀ x ∈ ball (0 : E) r, ‖fderiv ℝ F x‖ ≤ M) ∧
      ∀ x ∈ ball (0 : E) r, ∀ y ∈ ball (0 : E) r, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ M * ‖x - y‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := (contDiff_infty.1 hF 2).fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn h1.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn (h1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C D, fun x hx => (hC x (ball_subset_closedBall hx)).trans (le_max_left _ _), fun x hx y hy => ?_⟩
  exact (convex_ball (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (fun z _ => (h1.differentiable one_ne_zero) z)
    (fun z hz => (hD z (ball_subset_closedBall hz)).trans (le_max_right _ _)) hy hx

/-- **A function with slope `a` at given points, approximated by smooth functions with slope `a`**, with everything stated in real numbers. -/
theorem exists_approx_of_slope {ι : Type*} (e : ι → E) {f : ι → ℝ} {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hf : ∀ i j, |f i - f j| ≤ a * ‖e i - e j‖) (r : ℝ) :
    ∃ (F : E → ℝ) (F' : E → E → ℝ) (M : ℝ),
      (∀ x H K, F' x (H + K) = F' x H + F' x K) ∧ (∀ x (c : ℝ) H, F' x (c • H) = c * F' x H) ∧
      (∀ x H, HasDerivAt (fun t : ℝ => F (x + t • H)) (F' x H) 0) ∧
      (∀ x, ‖x‖ < r → ∀ H, |F' x H| ≤ M * ‖H‖) ∧
      (∀ x, ‖x‖ < r → ∀ y, ‖y‖ < r → ∀ H, |F' x H - F' y H| ≤ M * ‖x - y‖ * ‖H‖) ∧
      (∀ x y, |F x - F y| ≤ a * ‖x - y‖) ∧ ∀ i, |F (e i) - f i| ≤ ε := by
  have hfac : f.FactorsThrough e := fun i j hij => by
    have := hf i j
    rw [hij, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  set f₀ : E → ℝ := Function.extend e f 0
  have hf₀ : ∀ i, f₀ (e i) = f i := fun i => hfac.extend_apply 0 i
  have hL : LipschitzOnWith ⟨a, ha⟩ f₀ (range e) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [Real.dist_eq, dist_eq_norm, hf₀, hf₀]
    exact hf i j
  obtain ⟨g, hg, hgf⟩ := hL.extend_real
  obtain ⟨F, hFs, hFl, hFg⟩ := exists_smooth_lipschitz ha hε fun x y => by
    have := hg.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm] at this
  obtain ⟨M, hM1, hM2⟩ := exists_bound_fderiv hFs r
  refine ⟨F, fun x H => fderiv ℝ F x H, M, fun x H K => map_add _ _ _, fun x c H => by simp, fun x H => ?_, fun x hx H => ?_,
    fun x hx y hy H => ?_, hFl, fun i => ?_⟩
  · have h1 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • H) := by
      rw [zero_smul, add_zero]
      exact (hFs.differentiable (by simp) x).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => x + t • H) H 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add x
    exact h1.comp_hasDerivAt (0 : ℝ) h2
  · rw [← Real.norm_eq_abs]
    exact (fderiv ℝ F x).le_of_opNorm_le (hM1 x (by simpa using hx)) H
  · rw [← Real.norm_eq_abs, ← sub_apply]
    exact (fderiv ℝ F x - fderiv ℝ F y).le_of_opNorm_le (hM2 x (by simpa using hx) y (by simpa using hy)) H
  · rw [← hf₀ i, hgf (mem_range_self i)]
    exact hFg (e i)

end General

open StatementsV3 Matrix
open scoped Matrix.Norms.Frobenius

/-- A function on the group with slope `a` is the limit of smooth functions on matrices with the same slope. -/
theorem exists_smooth_near {N : ℕ} {f : SUN N → ℝ} {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hf : ∀ u v, |f u - f v| ≤ a * gd u v) :
    ∃ (F : Mat N → ℝ) (F' : Mat N → Mat N → ℝ) (M : ℝ), Smooth F F' M ∧ (∀ U V : Mat N, |F U - F V| ≤ a * ‖U - V‖) ∧
      ∀ u : SUN N, |F u - f u| ≤ ε := by
  obtain ⟨F, F', M, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_approx_of_slope (fun u : SUN N => (u : Mat N)) ha hε hf (Real.sqrt N + 1)
  exact ⟨F, F', M, ⟨fun U _ => h1 U, fun U _ => h2 U, fun U _ => h3 U, fun U hU => h4 U (mem_dom.1 hU),
    fun U hU V hV => h5 U (mem_dom.1 hU) V (mem_dom.1 hV)⟩, h6, h7⟩

#print axioms exists_smooth_near
#print axioms exp_mem
#print axioms exists_path

end RH.CurvatureGap

end
