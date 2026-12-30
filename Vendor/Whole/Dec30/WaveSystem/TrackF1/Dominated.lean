import Vendor.Whole.Dec30.WaveSystem.TrackF1.MulOp

/-!
# Layer L3, Track F1, module 3: continuity and derivatives in `L²(μ)` by dominated convergence

**Tree hits used by name.**
* `RH.WaveSystem.TrackE1.norm_sq_Lp` (`TrackE1/HalfLine.lean`): `‖g‖² = ∫ ‖g‖²` in `L²(μ)`.
* `Vendor/Whole/Dec24/GravityLaw/Evolution/Diagonal.lean`: `continuous_flow`, `hasDerivAt_flow` (strong continuity and the
  derivative of a diagonal unitary group, by density of the basis): read; on `L²(ℝ₊)` the spectral variable is continuous,
  so the argument here is dominated convergence instead of a basis.
* Mathlib: `tendsto_integral_filter_of_dominated_convergence`, `hasDerivAt_iff_tendsto_slope_zero`,
  `tendsto_iff_norm_sub_tendsto_zero`, `MemLp.integrable_sq`.

**Here** (for any measure `μ` on `ℝ`).
* `norm_sub_sq_eq`: `‖G − H‖² = ∫ ‖g − h‖²` for representatives `g`, `h`.
* **`continuousAt_of_ae`**: a family `G s` of classes with representatives `g s`, pointwise continuous at `τ` for a.e. `t` and
  dominated by one `b ∈ L²`, is continuous at `τ` in `L²`.
* **`hasDerivAt_of_ae`**: if moreover `|g s t − g τ t| ≤ |s − τ| b(t)`, `|d| ≤ b`, and `∂_s g(τ, t) = d(t)` for a.e. `t`, then
  `s ↦ G s` is differentiable at `τ` in `L²` with derivative the class of `d`.

**What is not here.** The application to the wave groups (modules 4, 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF1

open Complex MeasureTheory Set Filter
open scoped Topology

variable {μ : Measure ℝ}

theorem norm_sub_sq_eq {G H : Lp ℂ 2 μ} {g h : ℝ → ℂ} (hG : G =ᵐ[μ] g) (hH : H =ᵐ[μ] h) :
    ‖G - H‖ ^ 2 = ∫ t, ‖g t - h t‖ ^ 2 ∂μ := by
  rw [TrackE1.norm_sq_Lp]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub G H, hG, hH] with t h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

theorem tendsto_zero_of_sq {ι : Type*} {l : Filter ι} {f : ι → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => f n ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (hf n)

theorem integrable_two_mul_sq {b : ℝ → ℝ} (hb : MemLp b 2 μ) : Integrable (fun t => (2 * b t) ^ 2) μ := by
  have e : (fun t => (2 * b t) ^ 2) = fun t => 4 * b t ^ 2 := by
    funext t
    ring
  rw [e]
  exact hb.integrable_sq.const_mul 4

theorem norm_sq_le_two_mul_sq {z : ℂ} {c : ℝ} (h : ‖z‖ ≤ 2 * c) : ‖‖z‖ ^ 2‖ ≤ (2 * c) ^ 2 := by
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **Strong continuity by dominated convergence.** -/
theorem continuousAt_of_ae {G : ℝ → Lp ℂ 2 μ} {g : ℝ → ℝ → ℂ} {τ : ℝ} (hG : ∀ s, G s =ᵐ[μ] g s)
    {b : ℝ → ℝ} (hb : MemLp b 2 μ) (hgb : ∀ s, ∀ᵐ t ∂μ, ‖g s t‖ ≤ b t)
    (hcont : ∀ᵐ t ∂μ, ContinuousAt (fun s => g s t) τ) : ContinuousAt G τ := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_sq (fun s => norm_nonneg _) ?_
  have e : ∀ s, ‖G s - G τ‖ ^ 2 = ∫ t, ‖g s t - g τ t‖ ^ 2 ∂μ := fun s => norm_sub_sq_eq (hG s) (hG τ)
  simp_rw [e]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 τ)
    (F := fun s t => ‖g s t - g τ t‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun t => (2 * b t) ^ 2)
    (Eventually.of_forall fun s =>
      (((Lp.aestronglyMeasurable (G s)).congr (hG s)).sub
        ((Lp.aestronglyMeasurable (G τ)).congr (hG τ))).norm.pow 2)
    (Eventually.of_forall fun s => by
      filter_upwards [hgb s, hgb τ] with t h1 h2
      exact norm_sq_le_two_mul_sq ((norm_sub_le _ _).trans (by linarith)))
    (integrable_two_mul_sq hb)
    (by
      filter_upwards [hcont] with t ht
      have h1 : Tendsto (fun s => g s t - g τ t) (𝓝 τ) (𝓝 (g τ t - g τ t)) := ht.tendsto.sub tendsto_const_nhds
      rw [sub_self] at h1
      simpa using (h1.norm).pow 2)
  rwa [integral_zero] at hlim

/-- **Differentiability in `L²` by dominated convergence.** -/
theorem hasDerivAt_of_ae {G : ℝ → Lp ℂ 2 μ} {g : ℝ → ℝ → ℂ} {D : Lp ℂ 2 μ} {d : ℝ → ℂ} {τ : ℝ}
    (hG : ∀ s, G s =ᵐ[μ] g s) (hD : D =ᵐ[μ] d) {b : ℝ → ℝ} (hb : MemLp b 2 μ)
    (hlip : ∀ s, ∀ᵐ t ∂μ, ‖g s t - g τ t‖ ≤ |s - τ| * b t) (hdb : ∀ᵐ t ∂μ, ‖d t‖ ≤ b t)
    (hder : ∀ᵐ t ∂μ, HasDerivAt (fun s => g s t) (d t) τ) : HasDerivAt G D τ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_sq (fun h => norm_nonneg _) ?_
  have e : ∀ h : ℝ, ‖h⁻¹ • (G (τ + h) - G τ) - D‖ ^ 2 =
      ∫ t, ‖h⁻¹ • (g (τ + h) t - g τ t) - d t‖ ^ 2 ∂μ := by
    intro h
    rw [TrackE1.norm_sq_Lp]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (G (τ + h) - G τ)) D, Lp.coeFn_smul h⁻¹ (G (τ + h) - G τ),
      Lp.coeFn_sub (G (τ + h)) (G τ), hG (τ + h), hG τ, hD] with t h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6]
  simp_rw [e]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[≠] (0 : ℝ))
    (F := fun h t => ‖h⁻¹ • (g (τ + h) t - g τ t) - d t‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun t => (2 * b t) ^ 2)
    (Eventually.of_forall fun h =>
      (((((Lp.aestronglyMeasurable (G (τ + h))).congr (hG (τ + h))).sub
        ((Lp.aestronglyMeasurable (G τ)).congr (hG τ))).const_smul h⁻¹).sub
          ((Lp.aestronglyMeasurable D).congr hD)).norm.pow 2)
    (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := hh
      filter_upwards [hlip (τ + h), hdb] with t h1 h2
      rw [show τ + h - τ = h by ring] at h1
      have h3 : ‖h⁻¹ • (g (τ + h) t - g τ t)‖ ≤ b t := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        have hpos : 0 < |h| := abs_pos.2 hh'
        calc |h|⁻¹ * ‖g (τ + h) t - g τ t‖ ≤ |h|⁻¹ * (|h| * b t) := by gcongr
          _ = b t := by field_simp
      exact norm_sq_le_two_mul_sq ((norm_sub_le _ _).trans (by linarith)))
    (integrable_two_mul_sq hb)
    (by
      filter_upwards [hder] with t ht
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 ht).sub (tendsto_const_nhds (x := d t))
      rw [sub_self] at h1
      simpa using (h1.norm).pow 2)
  rwa [integral_zero] at hlim

end RH.WaveSystem.TrackF1
