import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The energy of small ripples is forced to fall as that of light

Tom, 2026-12-31: "the geometry might force it". It does, for the energy round the whole circle, and for ripples of every length, those of the lattice spacing included.

The equation `p'' = −e^(−2t) K p` is that of free ripples on the Gowdy circle, in the time `t = τ`: `K = −∂_θ²` on the circle, cut to finitely many waves, or the coupling of neighbours on any number of points; the factor `e^(−2t)` is the geometry, the metric of the `(τ, θ)` plane.
The energy is `|p'|² + e^(−2t) ⟨p, K p⟩`. Two streams of light round the circle have an energy that falls as `e^(−t)` (`RH.RipplesLight.gowdy_light_iff`).

* `energy_deriv`: the energy falls at the rate `2 e^(−2t) ⟨p, K p⟩`, twice its potential part.
* **`forced`**: `e^t E(t) − e^s E(s) = e^t ⟨p, p'⟩(t) − e^s ⟨p, p'⟩(s) − ∫ e^u ⟨p, p'⟩ du`. **`forced_le`**: so if `|p| ≤ δ` and `|p'| ≤ v` on `[s, t]`, then `e^t E(t)` is `e^s E(s)` up to `3 e^t δ v`. Ripples of finite energy and vanishing height have the energy of light.

`K` is any bounded symmetric operator and is not in the bound: the number of points and the length of the ripples do not enter. Why: kinetic and potential energy are equal in the mean, and the frequencies all fall as `e^(−t)`.

**Not here.** The energy at each place: ripples of the lattice spacing are slower than light, and how their energy moves round the circle is another matter. The quantum states. The bend of the table, which for two fields adds terms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ExactRipple

open Set MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : H →L[ℝ] H} {p p₁ : ℝ → H}

/-- The energy of a ripple. -/
def rE (K : H →L[ℝ] H) (p p₁ : ℝ → H) (t : ℝ) : ℝ := ‖p₁ t‖ ^ 2 + Real.exp (-2 * t) * ⟪p t, K (p t)⟫_ℝ

/-- **The energy falls at twice its potential part.** -/
theorem energy_deriv (hK : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ) {t : ℝ} (h : HasDerivAt p (p₁ t) t) (h₁ : HasDerivAt p₁ (-(Real.exp (-2 * t) • K (p t))) t) :
    HasDerivAt (rE K p p₁) (-2 * (Real.exp (-2 * t) * ⟪p t, K (p t)⟫_ℝ)) t := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (Real.exp (-2 * t) * -2) t := by simpa using ((hasDerivAt_id t).const_mul (-2)).exp
  have hk : HasDerivAt (fun t => K (p t)) (K (p₁ t)) t := K.hasFDerivAt.comp_hasDerivAt t h
  refine (h₁.norm_sq.fun_add (he.fun_mul (h.inner ℝ hk))).congr_deriv ?_
  rw [inner_neg_right, inner_smul_right, ← hK (p t) (p₁ t), real_inner_comm (p₁ t) (K (p t)), real_inner_comm (K (p t)) (p₁ t)]
  ring

/-- **The energy of a ripple is that of light, up to its height.** -/
theorem forced (hK : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ) (h : ∀ t, HasDerivAt p (p₁ t) t) (h₁ : ∀ t, HasDerivAt p₁ (-(Real.exp (-2 * t) • K (p t))) t) (s t : ℝ) :
    Real.exp t * rE K p p₁ t - Real.exp s * rE K p p₁ s = Real.exp t * ⟪p t, p₁ t⟫_ℝ - Real.exp s * ⟪p s, p₁ s⟫_ℝ - ∫ u in s..t, Real.exp u * ⟪p u, p₁ u⟫_ℝ := by
  have cp : Continuous p := continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  have cp₁ : Continuous p₁ := continuous_iff_continuousAt.2 fun t => (h₁ t).continuousAt
  have hd : ∀ u, HasDerivAt (fun u => Real.exp u * rE K p p₁ u - Real.exp u * ⟪p u, p₁ u⟫_ℝ) (-(Real.exp u * ⟪p u, p₁ u⟫_ℝ)) u := fun u => by
    refine (((Real.hasDerivAt_exp u).fun_mul (energy_deriv hK (h u) (h₁ u))).fun_sub ((Real.hasDerivAt_exp u).fun_mul ((h u).inner ℝ (h₁ u)))).congr_deriv ?_
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, rE]; ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (Continuous.intervalIntegrable (by fun_prop) s t)
  rw [intervalIntegral.integral_neg] at hi
  linarith

/-- **Small ripples have the energy of light**, whatever their length: the bound does not contain `K`. -/
theorem forced_le (hK : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ) (h : ∀ t, HasDerivAt p (p₁ t) t) (h₁ : ∀ t, HasDerivAt p₁ (-(Real.exp (-2 * t) • K (p t))) t) {s t δ v : ℝ} (hst : s ≤ t)
    (hδ : ∀ u ∈ Icc s t, ‖p u‖ ≤ δ) (hv : ∀ u ∈ Icc s t, ‖p₁ u‖ ≤ v) : |Real.exp t * rE K p p₁ t - Real.exp s * rE K p p₁ s| ≤ 3 * (Real.exp t * (δ * v)) := by
  have cp : Continuous p := continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  have cp₁ : Continuous p₁ := continuous_iff_continuousAt.2 fun t => (h₁ t).continuousAt
  have hs := left_mem_Icc.2 hst
  have ht := right_mem_Icc.2 hst
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ s hs)
  have hb : ∀ u ∈ Icc s t, |⟪p u, p₁ u⟫_ℝ| ≤ δ * v := fun u hu => (abs_real_inner_le_norm _ _).trans (mul_le_mul (hδ u hu) (hv u hu) (norm_nonneg _) hδ0)
  have hδv : 0 ≤ δ * v := (abs_nonneg _).trans (hb s hs)
  have he : ∀ u ∈ Icc s t, |Real.exp u * ⟪p u, p₁ u⟫_ℝ| ≤ Real.exp u * (δ * v) := fun u hu => by
    rw [abs_mul, abs_of_pos (Real.exp_pos u)]; exact mul_le_mul_of_nonneg_left (hb u hu) (Real.exp_pos u).le
  have hI : |∫ u in s..t, Real.exp u * ⟪p u, p₁ u⟫_ℝ| ≤ (Real.exp t - Real.exp s) * (δ * v) := by
    have := intervalIntegral.norm_integral_le_of_norm_le hst (f := fun u => Real.exp u * ⟪p u, p₁ u⟫_ℝ) (g := fun u => Real.exp u * (δ * v)) (μ := volume) (ae_of_all _ fun u hu => he u (Ioc_subset_Icc_self hu)) (Continuous.intervalIntegrable (by fun_prop) s t)
    rwa [intervalIntegral.integral_mul_const, integral_exp, Real.norm_eq_abs] at this
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hst) hδv
  have a := abs_le.1 (he t ht)
  have b := abs_le.1 (he s hs)
  have c := abs_le.1 hI
  have h4 := mul_nonneg (Real.exp_pos s).le hδv
  rw [forced hK h h₁, abs_le]
  constructor <;> nlinarith [a.1, a.2, b.1, b.2, c.1, c.2]

end RH.ExactRipple

#print axioms RH.ExactRipple.forced
#print axioms RH.ExactRipple.forced_le
