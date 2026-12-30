import Mathlib

/-!
# A weight that holds a compact group to a subgroup

`G` a compact group, `ι : K → G` a homomorphism from a compact group, `w ≤ 0` continuous on `G`, zero exactly on the image of `ι` and blind to `ι K` on the left.

* **`tendsto_held`**: the means with the weight `e^{κ w}` tend, as `κ → ∞`, to the mean over `K`. First average over `K`, which changes nothing; the averaged function is constant where `w = 0`; the weight gathers there.
-/

set_option autoImplicit false

namespace RH.ColourMorph

open MeasureTheory Filter Topology

section

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]

theorem intc {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem tendsto_held {ι : K →* G} (hι : Continuous ι) {w f : G → ℝ} (hw : Continuous w) (hf : Continuous f) (h0 : ∀ g, w g ≤ 0)
    (hz : ∀ g, w g = 0 → ∃ k, ι k = g) (h1 : ∀ k, w (ι k) = 0) (hinv : ∀ k g, w (ι k * g) = w g) :
    Tendsto (fun κ : ℝ => (∫ g, f g * Real.exp (κ * w g) ∂μ) / ∫ g, Real.exp (κ * w g) ∂μ) atTop (𝓝 (∫ k, f (ι k) ∂ν)) := by
  set c := ∫ k, f (ι k) ∂ν with hc
  set F : G → ℝ := fun g => ∫ k, f (ι k * g) ∂ν with hF
  have cF : Continuous F := by
    have h := continuous_parametric_integral_of_continuous (μ := ν) (f := fun (g : G) (k : K) => f (ι k * g)) (by fun_prop) (isCompact_univ (X := K))
    simpa only [Measure.restrict_univ] using h
  have ce : ∀ κ : ℝ, Continuous fun g => Real.exp (κ * w g) := fun κ => by fun_prop
  -- averaging over `K` changes nothing
  have avg : ∀ κ : ℝ, ∫ g, f g * Real.exp (κ * w g) ∂μ = ∫ g, F g * Real.exp (κ * w g) ∂μ := fun κ => by
    have e1 : ∀ k : K, ∫ g, f g * Real.exp (κ * w g) ∂μ = ∫ g, f (ι k * g) * Real.exp (κ * w g) ∂μ := fun k => by
      rw [← integral_mul_left_eq_self (μ := μ) (fun g => f g * Real.exp (κ * w g)) (ι k)]
      simp only [hinv]
    have e2 : ∫ g, f g * Real.exp (κ * w g) ∂μ = ∫ k, ∫ g, f (ι k * g) * Real.exp (κ * w g) ∂μ ∂ν := by
      rw [← integral_congr_ae (Eventually.of_forall e1), integral_const]; simp
    have hI : Integrable (Function.uncurry fun (k : K) (g : G) => f (ι k * g) * Real.exp (κ * w g)) (ν.prod μ) := intc _ (by unfold Function.uncurry; fun_prop)
    rw [e2, integral_integral_swap hI]
    exact integral_congr_ae (Eventually.of_forall fun g => integral_mul_const _ _)
  -- constant on the image
  have hcon : ∀ g, w g = 0 → F g = c := fun g hg => by
    obtain ⟨h, rfl⟩ := hz g hg
    simp only [hF, ← map_mul]
    exact integral_mul_right_eq_self (μ := ν) (fun k => f (ι k)) h
  obtain ⟨M, hM⟩ : ∃ M, ∀ g, |F g - c| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (cF.sub (continuous_const (y := c))).continuousOn
    exact ⟨M, fun g => hM g (Set.mem_univ g)⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have pN : ∀ κ : ℝ, 0 < ∫ g, Real.exp (κ * w g) ∂μ := fun κ => integral_exp_pos (intc μ (ce κ))
  have key : ∀ κ : ℝ, (∫ g, f g * Real.exp (κ * w g) ∂μ) / (∫ g, Real.exp (κ * w g) ∂μ) - c = (∫ g, (F g - c) * Real.exp (κ * w g) ∂μ) / ∫ g, Real.exp (κ * w g) ∂μ := fun κ => by
    have e : ∫ g, (F g - c) * Real.exp (κ * w g) ∂μ = ∫ g, F g * Real.exp (κ * w g) ∂μ - c * ∫ g, Real.exp (κ * w g) ∂μ := by
      rw [← integral_const_mul, ← integral_sub (intc μ (by fun_prop)) (intc μ (by fun_prop))]
      exact integral_congr_ae (Eventually.of_forall fun g => by ring)
    rw [avg, e, sub_div, mul_div_assoc, div_self (pN κ).ne', mul_one]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [key, Real.norm_eq_abs]
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- away from the image the weight is small
  set A := {g | ε / 4 ≤ |F g - c|} with hA
  have cA : IsCompact A := (isClosed_le continuous_const (cF.sub continuous_const).abs).isCompact
  obtain ⟨δ, hδ, hAδ⟩ : ∃ δ > 0, ∀ g ∈ A, w g ≤ -δ := by
    rcases A.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun g hg => by rw [he] at hg; exact absurd hg (Set.notMem_empty g)⟩
    · obtain ⟨g₀, hg₀, hmax⟩ := cA.exists_isMaxOn hne hw.continuousOn
      refine ⟨-w g₀, neg_pos.2 (lt_of_le_of_ne (h0 g₀) fun h => ?_), fun g hg => by rw [neg_neg]; exact hmax hg⟩
      have : ε / 4 ≤ |F g₀ - c| := hg₀
      rw [hcon g₀ h, sub_self, abs_zero] at this
      linarith
  set U := {g | -(δ / 2) < w g} with hU
  have oU : IsOpen U := isOpen_lt continuous_const hw
  have hU0 : 0 < μ.real U := by
    have : U.Nonempty := ⟨ι 1, by show -(δ / 2) < w (ι 1); rw [h1]; linarith⟩
    exact ENNReal.toReal_pos (oU.measure_pos μ this).ne' (measure_ne_top μ U)
  have lowN : ∀ κ : ℝ, 0 ≤ κ → Real.exp (-(κ * (δ / 2))) * μ.real U ≤ ∫ g, Real.exp (κ * w g) ∂μ := fun κ hκ => by
    calc _ = ∫ g in U, Real.exp (-(κ * (δ / 2))) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ g in U, Real.exp (κ * w g) ∂μ := setIntegral_mono_on (integrable_const _).integrableOn (intc μ (ce κ)).integrableOn oU.measurableSet fun g hg => by
            have : -(δ / 2) < w g := hg
            exact Real.exp_le_exp.2 (by nlinarith)
      _ ≤ _ := setIntegral_le_integral (intc μ (ce κ)) (Eventually.of_forall fun g => (Real.exp_pos _).le)
  have hlim : Tendsto (fun κ : ℝ => M * Real.exp (-(κ * (δ / 2))) / μ.real U) atTop (𝓝 0) := by
    have h2 : Tendsto (fun κ : ℝ => Real.exp (-(κ * (δ / 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (by linarith))
    simpa using (h2.const_mul M).div_const (μ.real U)
  obtain ⟨κ₁, hκ₁⟩ := (((hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and (eventually_ge_atTop 0))).exists_forall_of_atTop
  refine ⟨κ₁, fun κ hκ => ?_⟩
  obtain ⟨h3, h4⟩ := hκ₁ κ hκ
  have hN := pN κ
  have hnum : |∫ g, (F g - c) * Real.exp (κ * w g) ∂μ| ≤ ε / 4 * ∫ g, Real.exp (κ * w g) ∂μ + M * Real.exp (-(κ * δ)) := by
    calc _ ≤ ∫ g, |(F g - c) * Real.exp (κ * w g)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ g, (ε / 4 * Real.exp (κ * w g) + M * Real.exp (-(κ * δ))) ∂μ := by
          refine integral_mono (intc μ (by fun_prop)) (intc μ (by fun_prop)) fun g => ?_
          simp only
          rw [abs_mul, Real.abs_exp]
          by_cases hg : g ∈ A
          · have h5 : Real.exp (κ * w g) ≤ Real.exp (-(κ * δ)) := Real.exp_le_exp.2 (by nlinarith [hAδ g hg])
            have h6 := mul_le_mul (hM g) h5 (Real.exp_pos _).le hM0
            have : 0 ≤ ε / 4 * Real.exp (κ * w g) := by positivity
            linarith
          · have h5 : |F g - c| ≤ ε / 4 := (not_le.1 hg).le
            have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (κ * w g)).le
            have : 0 ≤ M * Real.exp (-(κ * δ)) := by positivity
            linarith
      _ = _ := by rw [integral_add (intc μ (by fun_prop)) (integrable_const _), integral_const_mul, integral_const]; simp
  have hquo : M * Real.exp (-(κ * δ)) ≤ ε / 4 * ∫ g, Real.exp (κ * w g) ∂μ := by
    have h5 := mul_le_mul_of_nonneg_left (lowN κ h4) (by linarith : (0 : ℝ) ≤ ε / 4)
    rw [div_lt_iff₀ hU0] at h3
    have h6 := mul_le_mul_of_nonneg_right h3.le (Real.exp_pos (-(κ * (δ / 2)))).le
    have e : Real.exp (-(κ * δ)) = Real.exp (-(κ * (δ / 2))) * Real.exp (-(κ * (δ / 2))) := by rw [← Real.exp_add]; congr 1; ring
    rw [e]; linarith
  rw [Real.dist_eq, sub_zero, abs_abs, abs_div, abs_of_pos hN, div_lt_iff₀ hN]
  have := mul_pos hε hN
  linarith

end

end RH.ColourMorph

#print axioms RH.ColourMorph.tendsto_held
