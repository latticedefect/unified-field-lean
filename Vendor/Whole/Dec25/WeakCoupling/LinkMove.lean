import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integration by parts along a flow that keeps the measure

`T s` is a one-parameter group of moves of a compact space that keeps a probability measure `lam`: here, turning one link of a lattice.

* `flow_stein`: the mean of the derivative of a function along the flow is zero, also against any bounded factor `χ` that the flow does not change.
* **`gibbs_stein`**: in the Gibbs state `lam.tilted E`, `∫ χ (F' + F · E') = 0`, with `F'`, `E'` the derivatives along the flow.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ScaleSplit

open MeasureTheory Filter

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {lam : Measure Ω} [IsProbabilityMeasure lam] {T : ℝ → Ω → Ω}

/-- **The mean of a derivative along a measure-preserving flow is zero.** -/
theorem flow_stein (hTc : Continuous fun p : ℝ × Ω => T p.1 p.2) (hT0 : ∀ U, T 0 U = U) (hTadd : ∀ s t U, T (s + t) U = T s (T t U))
    (hTp : ∀ s, MeasurePreserving (T s) lam lam) {F F' : Ω → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ U, HasDerivAt (fun s => F (T s U)) (F' U) 0) {χ : Ω → ℝ} (hχm : Measurable χ) {c : ℝ} (hχb : ∀ U, |χ U| ≤ c)
    (hχ : ∀ s U, χ (T s U) = χ U) : ∫ U, χ U * F' U ∂lam = 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF'.continuousOn
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hcs : ∀ s, Continuous (T s) := fun s => hTc.comp (Continuous.prodMk_right s)
  have hcU : ∀ U, Continuous fun s => T s U := fun U => hTc.comp (Continuous.prodMk_left U)
  have hds : ∀ U s, HasDerivAt (fun s => F (T s U)) (F' (T s U)) s := fun U s => by
    have h0 : HasDerivAt (fun h => F (T h (T s U))) (F' (T s U)) (s - s) := by rw [sub_self]; exact hd (T s U)
    have h := h0.comp_sub_const s s
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun h' => ?_)
    show F (T h' U) = F (T (h' - s) (T s U))
    rw [← hTadd, sub_add_cancel]
  have hFTC : ∀ U, ∫ s in (0 : ℝ)..1, F' (T s U) = F (T 1 U) - F U := fun U => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hds U s) ((hF'.comp (hcU U)).intervalIntegrable _ _), hT0]
  have c0 : 0 ≤ c := (abs_nonneg _).trans (hχb ((nonempty_of_isProbabilityMeasure lam).some))
  have hbd : ∀ (G : Ω → ℝ) (D : ℝ), Measurable G → (∀ U, ‖G U‖ ≤ D) → Integrable (fun U => χ U * G U) lam := fun G D hG hD =>
    Integrable.of_bound (hχm.mul hG).aestronglyMeasurable (c * D) (Eventually.of_forall fun U => by
      rw [norm_mul]; exact mul_le_mul (hχb U) (hD U) (norm_nonneg _) c0)
  have hmove : ∀ (G : Ω → ℝ) (s : ℝ), Measurable G → ∫ U, χ U * G (T s U) ∂lam = ∫ U, χ U * G U ∂lam := fun G s hG => by
    have hm : AEStronglyMeasurable (fun U => χ U * G U) (Measure.map (T s) lam) := (hχm.mul hG).aestronglyMeasurable
    conv_rhs => rw [← (hTp s).map_eq]
    rw [integral_map (hTp s).measurable.aemeasurable hm]
    simp only [hχ]
  have h1 : ∫ U, χ U * (∫ s in (0 : ℝ)..1, F' (T s U)) ∂lam = 0 := by
    simp only [hFTC, mul_sub]
    have iF := hbd F C₀ hF.measurable fun U => hC₀ U (Set.mem_univ U)
    have iF1 := hbd (fun U => F (T 1 U)) C₀ (hF.comp (hcs 1)).measurable fun U => hC₀ _ (Set.mem_univ _)
    rw [integral_sub iF1 iF, hmove F 1 hF.measurable, sub_self]
  have hint : Integrable (Function.uncurry fun (U : Ω) (s : ℝ) => χ U * F' (T s U)) (lam.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    have hm : Measurable fun p : Ω × ℝ => T p.2 p.1 := (hTc.comp (continuous_snd.prodMk continuous_fst)).measurable
    refine Integrable.of_bound ((hχm.comp measurable_fst).mul (hF'.measurable.comp hm)).aestronglyMeasurable (c * C) (Eventually.of_forall fun p => ?_)
    show ‖χ p.1 * F' (T p.2 p.1)‖ ≤ c * C
    rw [norm_mul]; exact mul_le_mul (hχb _) (hC _ (Set.mem_univ _)) (norm_nonneg _) c0
  have h2 : ∫ U, χ U * (∫ s in (0 : ℝ)..1, F' (T s U)) ∂lam = ∫ U, χ U * F' U ∂lam := by
    calc _ = ∫ U, (∫ s in Set.Ioc (0 : ℝ) 1, χ U * F' (T s U)) ∂lam := by
          congr 1; ext U; rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
      _ = ∫ s in Set.Ioc (0 : ℝ) 1, (∫ U, χ U * F' (T s U) ∂lam) := integral_integral_swap hint
      _ = ∫ _s in Set.Ioc (0 : ℝ) 1, (∫ U, χ U * F' U ∂lam) := by simp only [hmove F' _ hF'.measurable]
      _ = _ := by simp
  rw [← h2, h1]

/-- **Integration by parts in a Gibbs state.** -/
theorem gibbs_stein (hTc : Continuous fun p : ℝ × Ω => T p.1 p.2) (hT0 : ∀ U, T 0 U = U) (hTadd : ∀ s t U, T (s + t) U = T s (T t U))
    (hTp : ∀ s, MeasurePreserving (T s) lam lam) {E E' F F' : Ω → ℝ} (hE : Continuous E) (hE' : Continuous E') (hF : Continuous F) (hF' : Continuous F')
    (hdE : ∀ U, HasDerivAt (fun s => E (T s U)) (E' U) 0) (hdF : ∀ U, HasDerivAt (fun s => F (T s U)) (F' U) 0) {χ : Ω → ℝ} (hχm : Measurable χ)
    {c : ℝ} (hχb : ∀ U, |χ U| ≤ c) (hχ : ∀ s U, χ (T s U) = χ U) : ∫ U, χ U * (F' U + F U * E' U) ∂(lam.tilted E) = 0 := by
  have h := flow_stein hTc hT0 hTadd hTp (F := fun U => F U * Real.exp (E U)) (F' := fun U => (F' U + F U * E' U) * Real.exp (E U))
    (hF.mul (Real.continuous_exp.comp hE)) ((hF'.add (hF.mul hE')).mul (Real.continuous_exp.comp hE)) (fun U => by
      have h := (hdF U).mul (hdE U).exp
      refine h.congr_deriv ?_
      simp only [hT0]; ring) hχm hχb hχ
  rw [integral_tilted]
  calc _ = ∫ U, (∫ x, Real.exp (E x) ∂lam)⁻¹ * (χ U * ((F' U + F U * E' U) * Real.exp (E U))) ∂lam := by
        congr 1; ext U; rw [smul_eq_mul]; ring
    _ = 0 := by rw [integral_const_mul, h, mul_zero]

end RH.ScaleSplit

end
