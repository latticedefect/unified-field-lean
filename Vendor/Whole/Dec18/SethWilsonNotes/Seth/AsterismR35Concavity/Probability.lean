import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Concavity.Jensen

set_option autoImplicit false

open MeasureTheory

namespace R35

/-- Control the growth of an increasing concave function by its value at one.
Only a first moment of the nonnegative input is needed on a finite measure space. -/
theorem integrable_comp_concaveOn {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (H : ℝ → ℝ)
    (hc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) H) (hm : MonotoneOn H (Set.Ici (0 : ℝ)))
    (hn : ∀ x : ℝ, 0 ≤ H x) (ht : Continuous H) (X : Ω → ℝ)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hi : Integrable X μ) : Integrable (H ∘ X) μ := by
  have hbound (x : ℝ) (hx' : 0 ≤ x) : H x ≤ H 1 * (1 + x) := by
    rw [mul_add, mul_one]
    rcases le_total x 1 with h | h
    · exact (hm hx' (Set.mem_Ici.mpr zero_le_one) h).trans
        (le_add_of_nonneg_right (mul_nonneg (hn _) hx'))
    · have hp := zero_lt_one.trans_le h
      have he := antitoneOn_ratio H hc (hn 0) (Set.mem_Ioi.mpr zero_lt_one) hp h
      change H x / x ≤ H 1 / 1 at he
      rw [div_one] at he
      exact ((div_le_iff₀ hp).mp he).trans (le_add_of_nonneg_left (hn _))
  refine (((integrable_const (1 : ℝ)).add hi).const_mul (H 1)).mono'
    (ht.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
  filter_upwards [hx] with ω hω
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hn _)]
  exact hbound _ hω

/-- The probability-space bound includes finiteness of the output moment.
The nonnegative input is recovered almost everywhere from its p-th power. -/
theorem block_integral_lp_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Ω → ℝ) (b c d p : ℝ)
    (ha : ∀ᵐ ω ∂μ, 0 ≤ a ω) (hi : Integrable (fun ω => a ω ^ p) μ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 2 ≤ p) :
    Integrable (fun ω => block (a ω) b c d ^ p) μ ∧
      (∫ ω, block (a ω) b c d ^ p ∂μ) ^ (1 / p) ≤
        Real.sqrt (profile (block 0 b c d) (min b c)
          (((∫ ω, a ω ^ p ∂μ) ^ (1 / p)) ^ 2)) := by
  have hp0 : 0 < p := by linarith
  have hq := (one_div_pos.mpr hp0).le
  let H := fun x : ℝ => Real.sqrt
    (profile (block 0 b c d) (min b c) ((x ^ (1 / p)) ^ 2)) ^ p
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) H := concaveOn_sqrtProfile _ _ _ hp
  have hcont : Continuous H := by
    unfold H profile
    fun_prop (disch := positivity)
  have hmon : MonotoneOn H (Set.Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    apply Real.rpow_le_rpow (Real.sqrt_nonneg _) _ hp0.le
    apply Real.sqrt_le_sqrt
    exact monotoneOn_profile _ _ (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (sq_nonneg _))
      (pow_le_pow_left₀ (Real.rpow_nonneg hx _) (Real.rpow_le_rpow hx hxy hq) _)
  have hX : ∀ᵐ ω ∂μ, 0 ≤ a ω ^ p := ha.mono fun _ h => Real.rpow_nonneg h _
  have hH := integrable_comp_concaveOn H hconc hmon
    (fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) hcont _ hX hi
  have hdom : ∀ᵐ ω ∂μ, block (a ω) b c d ^ p ≤ H (a ω ^ p) := by
    filter_upwards [ha] with ω hω
    unfold H
    rw [one_div, Real.rpow_rpow_inv hω hp0.ne']
    exact Real.rpow_le_rpow (block_nonneg _ _ _ _) (block_le _ _ _ _ hω hb hc hd) hp0.le
  have hmeas : AEStronglyMeasurable a μ := by
    have hr : Continuous (fun x : ℝ => x ^ (1 / p)) :=
      continuous_id.rpow_const (fun _ => Or.inr hq)
    refine (hr.comp_aestronglyMeasurable hi.aestronglyMeasurable).congr ?_
    filter_upwards [ha] with ω hω
    rw [one_div, Real.rpow_rpow_inv hω hp0.ne']
  have hblock : Integrable (fun ω => block (a ω) b c d ^ p) μ := by
    have hbc : Continuous (fun x : ℝ => block x b c d ^ p) := by
      unfold block
      fun_prop (disch := positivity)
    refine hH.mono' (hbc.comp_aestronglyMeasurable hmeas) ?_
    filter_upwards [hdom] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (block_nonneg _ _ _ _) _)]
    exact hω
  refine ⟨hblock, ?_⟩
  have hj := hconc.le_map_integral hcont.continuousOn isClosed_Ici hX hi hH
  have hbnd := (integral_mono_ae hblock hH hdom).trans hj
  have hnn : 0 ≤ ∫ ω, block (a ω) b c d ^ p ∂μ :=
    integral_nonneg (fun _ => Real.rpow_nonneg (block_nonneg _ _ _ _) _)
  have hr := Real.rpow_le_rpow hnn hbnd hq
  unfold H at hr
  rw [one_div, Real.rpow_rpow_inv (Real.sqrt_nonneg _) hp0.ne'] at hr
  simpa only [one_div] using hr

end R35
