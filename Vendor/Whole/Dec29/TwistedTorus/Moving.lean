import Vendor.Whole.Dec29.TwistedTorus.Laplace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A zero that moves with a parameter

`F (x, p)` has a strict derivative at `(x₀, p₀)` whose part along `x` is a bijection `L`, and `F (x₀, p₀) = 0`.

* **`moving_zero`**: for `p` near `p₀` there is a zero `ξ` of `F (·, p)` near `x₀`, and round it `F (x, p)` is `L (x − ξ)` up to a small multiple of `|x − ξ|`, on one ball for all these `p`.
* `fixed_zero`: the same with no parameter, for an injective derivative; `zero_unique`: then `x₀` is the only zero near it.

Why it is here: this is the local hypothesis of `laplace`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTorus

open Filter Topology Metric Set
open scoped NNReal

variable {E P W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem strict_bound {F : E → W} {L : E →L[ℝ] W} {x₀ : E} (hF : HasStrictFDerivAt F L x₀) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ ball x₀ r₀, ∀ y ∈ ball x₀ r₀, ‖F x - F y - L (x - y)‖ ≤ η * ‖x - y‖ := by
  obtain ⟨s, hs, hA⟩ := hF.approximates_deriv_on_nhds (c := ⟨η, hη.le⟩) (Or.inr hη)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  exact ⟨r, hr, fun x hx y hy => hA x (hrs hx) y (hrs hy)⟩

/-- **One zero, no parameter.** -/
theorem fixed_zero {F : E → W} {L : E →L[ℝ] W} {x₀ : E} (hF : HasStrictFDerivAt F L x₀) (h0 : F x₀ = 0) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ ball x₀ r₀, ‖F x - L (x - x₀)‖ ≤ η * ‖x - x₀‖ := by
  obtain ⟨r, hr, h⟩ := strict_bound hF hη
  refine ⟨r, hr, fun x hx => ?_⟩
  have := h x hx x₀ (mem_ball_self hr)
  rwa [h0, sub_zero] at this

/-- With a derivative bounded below, the zero is alone near itself. -/
theorem zero_unique {F : E → W} {L : E →L[ℝ] W} {x₀ : E} (hF : HasStrictFDerivAt F L x₀) (h0 : F x₀ = 0) {c : ℝ} (hc : 0 < c) (hL : ∀ h, c * ‖h‖ ≤ ‖L h‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x, ‖x - x₀‖ ≤ r₀ → F x = 0 → x = x₀ := by
  obtain ⟨r, hr, h⟩ := fixed_zero hF h0 (half_pos hc)
  refine ⟨r / 2, half_pos hr, fun x hx hFx => ?_⟩
  have h1 := h x (mem_ball_iff_norm.2 (by linarith))
  rw [hFx, zero_sub, norm_neg] at h1
  have h2 := hL (x - x₀)
  have h3 : ‖x - x₀‖ ≤ 0 := by nlinarith [norm_nonneg (x - x₀)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

/-- **A zero that moves with the parameter.** -/
theorem moving_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] {F : E × P → W} {L' : E × P →L[ℝ] W} {L : E →L[ℝ] W} {x₀ : E} {p₀ : P} (hF : HasStrictFDerivAt F L' (x₀, p₀))
    (hL : ∀ h, L' (h, 0) = L h) (h0 : F (x₀, p₀) = 0) (hb : Function.Bijective L) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → ∀ᶠ p in 𝓝 p₀, ∃ ξ, ‖ξ - x₀‖ ≤ r / 2 ∧ F (ξ, p) = 0 ∧ ∀ x ∈ ball x₀ r, ‖F (x, p) - L (x - ξ)‖ ≤ η * ‖x - ξ‖ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_nonlinearRightInverse_of_surjective L (LinearMap.range_eq_top.2 hb.2)
  have hK : (0 : ℝ) < (R.nnnorm : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hR)
  set η₁ := min η ((R.nnnorm : ℝ)⁻¹ / 2) with hη₁
  have hη₁0 : 0 < η₁ := lt_min hη (half_pos hK)
  obtain ⟨r', hr', hB⟩ := strict_bound hF hη₁0
  have hB' : ∀ p ∈ ball p₀ r', ∀ x ∈ ball x₀ r', ∀ y ∈ ball x₀ r', ‖F (x, p) - F (y, p) - L (x - y)‖ ≤ η₁ * ‖x - y‖ := fun p hp x hx y hy => by
    have h := hB (x, p) (by rw [← ball_prod_same]; exact ⟨hx, hp⟩) (y, p) (by rw [← ball_prod_same]; exact ⟨hy, hp⟩)
    rw [Prod.mk_sub_mk, sub_self, hL] at h
    simpa [Prod.norm_def] using h
  refine ⟨r', hr', fun r hr hrr => ?_⟩
  have hc : ContinuousAt (fun p => F (x₀, p)) p₀ := ContinuousAt.comp (f := fun p => (x₀, p)) hF.continuousAt (by fun_prop)
  have hpos : 0 < ((R.nnnorm : ℝ)⁻¹ - η₁) * (r / 2) := by
    have : η₁ ≤ (R.nnnorm : ℝ)⁻¹ / 2 := min_le_right _ _
    exact mul_pos (by linarith) (half_pos hr)
  have hev : ∀ᶠ p in 𝓝 p₀, ‖F (x₀, p)‖ < ((R.nnnorm : ℝ)⁻¹ - η₁) * (r / 2) := by
    have h := hc.norm
    rw [ContinuousAt, h0, norm_zero] at h
    exact h.eventually (gt_mem_nhds hpos)
  filter_upwards [hev, ball_mem_nhds p₀ hr'] with p hp1 hp2
  have hsub : closedBall x₀ (r / 2) ⊆ ball x₀ r' := closedBall_subset_ball (by linarith)
  have hA : ApproximatesLinearOn (fun x => F (x, p)) L (closedBall x₀ (r / 2)) ⟨η₁, hη₁0.le⟩ := fun x hx y hy => hB' p hp2 x (hsub hx) y (hsub hy)
  have hs := hA.surjOn_closedBall_of_nonlinearRightInverse R (half_pos hr).le subset_rfl
  obtain ⟨ξ, hξ, hF0⟩ := hs (show (0 : W) ∈ closedBall (F (x₀, p)) (((R.nnnorm : ℝ)⁻¹ - η₁) * (r / 2)) by
    rw [mem_closedBall, dist_zero_left]; exact hp1.le)
  refine ⟨ξ, mem_closedBall_iff_norm.1 hξ, hF0, fun x hx => ?_⟩
  have h := hB' p hp2 x (ball_subset_ball hrr hx) ξ (hsub hξ)
  simp only at hF0
  rw [hF0, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.moving_zero
