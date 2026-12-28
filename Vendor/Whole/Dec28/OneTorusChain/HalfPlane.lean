import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Decay in imaginary time puts the energy above the gap

Tom, 2026-12-28: "not the openAI", "my stuff from the Ymgap or anything".

`μ` a finite measure, `x ≥ 0` the energy, `F(p) = ∫ e^{i x p} dμ` on the real line, `F` continuous on the closed upper half-plane, holomorphic
inside, with `‖F z‖ ≤ C e^{−Δ Im z}`. Then `μ` gives no mass to `{x < Δ}` (**`measure_lt_eq_zero`**). ym_gap's `EnergyGap` took this step from
OpenAI's support lemma (`YM.Paley.supports`). Here it is proved from Mathlib, for an energy that is known to be nonnegative, which is all that the
energy gap uses (`W0.positiveEnergy`).

The proof: the Laplace transform `G(z) = ∫ e^{−z x} dμ` is holomorphic for `Re z > 0` and bounded by `μ(univ)` on `Re z ≥ 0`. `F(iz) − G(z)` is bounded there and zero on the
imaginary axis, so it is zero (Phragmén–Lindelöf in a half-plane). So `∫ e^{−t x} dμ ≤ C e^{−Δ t}` for every `t > 0`, and `μ {x ≤ Δ − δ} ≤ C e^{−δ t}` for every `t`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneTorusChain

open MeasureTheory Set Filter Topology Complex ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {x : X → ℝ}

/-- The Laplace transform of the energy. -/
def lap (x : X → ℝ) (z : ℂ) : ℂ := ∫ y, Complex.exp (-(z * x y)) ∂μ

omit [IsFiniteMeasure μ] in
theorem lap_norm_le (h0 : ∀ᵐ y ∂μ, 0 ≤ x y) {z : ℂ} (hz : 0 ≤ z.re) : ∀ᵐ y ∂μ, ‖Complex.exp (-(z * x y))‖ ≤ 1 := by
  filter_upwards [h0] with y hy
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [neg_re, re_mul_ofReal]
  exact neg_nonpos.2 (mul_nonneg hz hy)

theorem lap_continuousOn (hx : Measurable x) (h0 : ∀ᵐ y ∂μ, 0 ≤ x y) : ContinuousOn (lap μ x) {z : ℂ | 0 ≤ z.re} :=
  continuousOn_of_dominated (bound := fun _ => 1) (fun z _ => by fun_prop) (fun z hz => lap_norm_le μ h0 hz) (integrable_const _)
    (Eventually.of_forall fun y => by fun_prop)

omit [IsFiniteMeasure μ] in
theorem lap_eq_mgf (z : ℂ) : lap μ x z = complexMGF (fun y => -x y) μ z := by
  unfold lap complexMGF
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp

theorem lap_differentiableOn (hx : Measurable x) (h0 : ∀ᵐ y ∂μ, 0 ≤ x y) : DifferentiableOn ℂ (lap μ x) {z : ℂ | 0 < z.re} := by
  have hI : Ici (0 : ℝ) ⊆ integrableExpSet (fun y => -x y) μ := fun t ht => by
    show Integrable (fun y => Real.exp (t * -x y)) μ
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [h0] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.2 hy)
  have e : lap μ x = complexMGF (fun y => -x y) μ := funext (lap_eq_mgf μ)
  rw [e]
  intro z hz
  exact (hasDerivAt_complexMGF (interior_mono hI (by rw [interior_Ici]; exact hz))).differentiableAt.differentiableWithinAt

variable {μ}

/-- **Decay at the rate `Δ` in imaginary time leaves no energy below `Δ`.** -/
theorem measure_lt_eq_zero (hx : Measurable x) (h0 : ∀ᵐ y ∂μ, 0 ≤ x y) {F : ℂ → ℂ} {C Δ : ℝ} (hc : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) (hb : ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ C * Real.exp (-Δ * z.im))
    (H : ∀ p : ℝ, F p = ∫ y, Complex.exp (↑(x y * p) * I) ∂μ) : μ {y | x y < Δ} = 0 := by
  have hneg : μ {y | x y < 0} = 0 := by
    have := ae_iff.1 h0; simpa only [not_le] using this
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · exact measure_mono_null (fun y hy => lt_of_lt_of_le hy hΔ) hneg
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb 0 (by simp)); simpa using h
  -- `F(iz)` is the Laplace transform
  have im_I : ∀ z : ℂ, (I * z).im = z.re := fun z => by simp
  have key : ∀ z : ℂ, 0 ≤ z.re → F (I * z) = lap μ x z := by
    have hG : DiffContOnCl ℂ (fun z => F (I * z) - lap μ x z) {z : ℂ | 0 < z.re} := by
      refine ⟨(hd.comp (by fun_prop) fun z hz => by show 0 < (I * z).im; rw [im_I]; exact hz).sub (lap_differentiableOn μ hx h0), ?_⟩
      rw [closure_setOfPred_lt_re]
      exact (hc.comp (by fun_prop) fun z hz => by show 0 ≤ (I * z).im; rw [im_I]; exact hz).sub (lap_continuousOn μ hx h0)
    have hbd : ∀ z : ℂ, 0 ≤ z.re → ‖F (I * z) - lap μ x z‖ ≤ C + μ.real univ := fun z hz => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (hb _ (by rw [im_I]; exact hz)).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_))
        rw [im_I]; nlinarith
      · have h := norm_integral_le_of_norm_le_const (lap_norm_le μ h0 hz)
        simpa [lap] using h
    intro z hz
    have h := PhragmenLindelof.right_half_plane_of_bounded_on_real (C := 0) hG ⟨1, by norm_num, 0, ?_⟩ ?_ ?_ hz
    · exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
    · refine Asymptotics.IsBigO.of_bound (C + μ.real univ) ?_
      filter_upwards [mem_inf_of_right (mem_principal_self {z : ℂ | 0 < z.re})] with w hw
      simpa using hbd w (le_of_lt hw)
    · exact ⟨C + μ.real univ, (eventually_map.2 ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hbd t (by simpa using ht)))⟩
    · intro t
      have e1 : I * ((t : ℂ) * I) = ((-t : ℝ) : ℂ) := by push_cast; rw [mul_left_comm, I_mul_I]; ring
      rw [e1, H (-t)]
      have e2 : (∫ y, Complex.exp (↑(x y * -t) * I) ∂μ) = lap μ x ((t : ℂ) * I) :=
        integral_congr_ae (Eventually.of_forall fun y => by show Complex.exp _ = Complex.exp _; congr 1; push_cast; ring)
      rw [e2, sub_self, norm_zero]
  -- so the energies fall
  have hreal : ∀ t : ℝ, 0 ≤ t → ∫ y, Real.exp (-(t * x y)) ∂μ ≤ C * Real.exp (-Δ * t) := fun t ht => by
    have h1 := hb (I * (t : ℂ)) (by rw [im_I]; simpa using ht)
    rw [key _ (by simpa using ht), im_I] at h1
    have e : lap μ x (t : ℂ) = ((∫ y, Real.exp (-(t * x y)) ∂μ : ℝ) : ℂ) := by
      unfold lap; rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp)
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
    simpa using (le_abs_self _).trans h1
  have hδ : ∀ δ : ℝ, 0 < δ → μ {y | x y ≤ Δ - δ} = 0 := fun δ hδ => by
    have hB : MeasurableSet {y | x y ≤ Δ - δ} := measurableSet_le hx measurable_const
    have hk : ∀ t : ℝ, 0 ≤ t → μ.real {y | x y ≤ Δ - δ} ≤ C * Real.exp (-δ * t) := fun t ht => by
      have hi : Integrable (fun y => Real.exp (-(t * x y))) μ := by
        refine Integrable.of_bound (by fun_prop) 1 ?_
        filter_upwards [h0] with y hy
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact neg_nonpos.2 (mul_nonneg ht hy)
      have h1 : μ.real {y | x y ≤ Δ - δ} * Real.exp (-(t * (Δ - δ))) ≤ ∫ y, Real.exp (-(t * x y)) ∂μ := by
        have e : μ.real {y | x y ≤ Δ - δ} * Real.exp (-(t * (Δ - δ))) = ∫ y, ({y | x y ≤ Δ - δ}).indicator (fun _ => Real.exp (-(t * (Δ - δ)))) y ∂μ := by
          rw [integral_indicator_const _ hB, smul_eq_mul]
        rw [e]
        refine integral_mono ((integrable_const _).indicator hB) hi fun y => ?_
        by_cases hy : y ∈ {y | x y ≤ Δ - δ}
        · rw [indicator_of_mem hy]
          exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hy ht))
        · rw [indicator_of_notMem hy]; exact (Real.exp_pos _).le
      have h2 : C * Real.exp (-Δ * t) = C * Real.exp (-δ * t) * Real.exp (-(t * (Δ - δ))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      exact le_of_mul_le_mul_right (h1.trans ((hreal t ht).trans h2.le)) (Real.exp_pos _)
    have hlim : Tendsto (fun t : ℝ => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
    have h3 : μ.real {y | x y ≤ Δ - δ} ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht => hk t ht)
    exact (measureReal_eq_zero_iff).1 (le_antisymm h3 measureReal_nonneg)
  have hsub : {y | x y < Δ} ⊆ ⋃ k : ℕ, {y | x y ≤ Δ - 1 / ((k : ℝ) + 1)} := fun y hy => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (show x y < Δ from hy))
    exact mem_iUnion.2 ⟨k, by show x y ≤ _; linarith⟩
  exact measure_mono_null hsub (measure_iUnion_null fun k => hδ _ (by positivity))

end RH.OneTorusChain

end

#print axioms RH.OneTorusChain.measure_lt_eq_zero
