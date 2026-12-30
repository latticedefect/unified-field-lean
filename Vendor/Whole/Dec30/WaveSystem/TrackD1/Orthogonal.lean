import Vendor.Whole.Dec30.WaveSystem.TrackD1.Inner

/-!
# Layer 2c, Track D1: the orthogonal complement of the pseudo-Eisenstein series is the cuspidal part

Step 2 of "2c: the Eisenstein transform" (`dag/plans/2026-12-30_wave_system.md`): **`orthogonal_pseis`**, `f ∈ L²(tile)` is
orthogonal to every pseudo-Eisenstein series exactly when its even extension has zero constant term,
`∫₀^{½} extE f (x + iy) dx = 0` for almost every `y > 0`. So `L²_even = closure(span Ψ) ⊕ L²_cusp`.

**Tree hits used by name.**
* `integral_tile_pseis_extE`, `lintegral_strip_le`, `integrableOn_coord`, `halfStripR_eq`, `cpt_im` (`TrackD1/Unfold.lean`);
  `pseisH`, `pseisH_ae` (`TrackD1/Pseis.lean`); `integral_Ioi_comp_exp`, `integrableOn_Ioi_comp_exp`
  (`TrackD1/Inner.lean`).
* `RH.WaveSystem.TrackC2.extE`, `measurable_extE`, `coe_ae_EE`, `EE` (`TrackC2/EvenExt.lean`); `RH.BilliardBound.inner_eq`.
* Mathlib: `ae_eq_zero_of_integral_contDiff_smul_eq_zero` (the fundamental lemma of the calculus of variations),
  `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` (the exponential maps null sets to null sets),
  `Integrable.integral_prod_right`.

**Here.**
* `ctHalf f y = ∫₀^{½} extE f (x + iy) dx`, the constant term of the even extension (on half a period).
* `inner_pseisH_eq`: `⟪Ψ_P, f⟫ = ∫_{y>0} y⁻² ctHalf f (y) conj h(y) dy`; `inner_pseisH_exp`, the same in `u = log y`.
* `ofRealProfile`: a real test function as a profile; `locallyIntegrable_ct`.
* **`orthogonal_pseis`**: `f ∈ (span Ψ)ᗮ ↔ ctHalf f = 0` almost everywhere on `y > 0`.

**What is not here.** The identification of `ctHalf` with the constant term on a full period (`= ½ ∫₀¹`, true for the even
extension by its symmetry); the compactness of the smoothing operator on the cuspidal part (Track C2, step 4).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (W tile H halfStrip measurableSet_halfStrip halfStripR measurableSet_halfStripR measurableSet_tile
  inner_eq)
open RH.WaveSystem (Profile hhat)
open RH.WaveSystem.TrackC2 (extE)
open scoped ENNReal Topology ComplexConjugate ContDiff

/-! ## 1. The constant term of the even extension -/

/-- **The constant term of the even extension on half a period**: `∫₀^{½} extE f (x + iy) dx`. -/
def ctHalf (f : H) (y : ℝ) : ℂ := ∫ x in Ioo (0 : ℝ) (1 / 2), extE f (cpt x y)

theorem measurable_extE_f (f : H) : Measurable (extE f) :=
  RH.WaveSystem.TrackC2.measurable_extE (Lp.stronglyMeasurable f).measurable

/-- **`⟪Ψ_P, f⟫ = ∫_{y>0} y⁻² ctHalf f (y) conj h(y) dy`.** -/
theorem inner_pseisH_eq (f : H) (P : Profile) :
    inner ℂ (pseisH P) f = ∫ y in Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℝ) • (ctHalf f y * conj (P.h y)) := by
  rw [inner_eq _ _ (pseisH_ae P) (RH.WaveSystem.TrackC2.coe_ae_EE f)]
  have h := congrArg conj (integral_tile_pseis_extE f P)
  rw [← integral_conj, ← integral_conj] at h
  have e1 : ∀ z : ℍ, conj (conj (extE f z) * pseis P z) = RH.WaveSystem.TrackC2.EE f z * conj (pseis P z) := by
    intro z; rw [map_mul, Complex.conj_conj]; rfl
  have e2 : ∀ y : ℝ, conj (((y ^ 2)⁻¹ : ℝ) • ((∫ x in Ioo (0 : ℝ) (1 / 2), conj (extE f (cpt x y))) * P.h y)) =
      ((y ^ 2)⁻¹ : ℝ) • (ctHalf f y * conj (P.h y)) := by
    intro y
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, map_mul, integral_conj]
    simp only [Complex.conj_conj, ctHalf]
  simp only [e1, e2] at h
  exact h

/-- In the variable `u = log y`: `⟪Ψ_P, f⟫ = ∫ conj k(u) e^{−u} ctHalf f (e^u) du`. -/
theorem inner_pseisH_exp (f : H) (P : Profile) :
    inner ℂ (pseisH P) f = ∫ u : ℝ, conj (P.k u) * ((Real.exp (-u) : ℂ) * ctHalf f (Real.exp u)) := by
  rw [inner_pseisH_eq, integral_Ioi_comp_exp]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hk : P.h (Real.exp u) = P.k u := by rw [Profile.h, Real.log_exp]
  have hr : Real.exp u * (Real.exp u ^ 2)⁻¹ = Real.exp (-u) := by
    rw [Real.exp_neg, sq]; field_simp
  dsimp only
  rw [hk, smul_smul, hr, Complex.real_smul]
  ring

/-! ## 2. Local integrability -/

theorem measurable_ctHalf_aux (f : H) : Measurable fun p : ℝ × ℝ => extE f (cpt p.1 p.2) :=
  (measurable_extE_f f).comp measurable_cpt

/-- **`u ↦ e^{−u} ctHalf f (e^u)` is locally integrable.** -/
theorem locallyIntegrable_ct (f : H) :
    LocallyIntegrable fun u : ℝ => (Real.exp (-u) : ℂ) * ctHalf f (Real.exp u) := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  set χ : ℝ → ℂ := (Icc (Real.exp (-R)) (Real.exp R)).indicator fun _ => 1 with hχ
  have hχm : Measurable χ := measurable_const.indicator measurableSet_Icc
  -- the cut-off function on the half plane
  set F : ℍ → ℂ := fun w => extE f w * χ w.im with hF
  have hFm : Measurable F := (measurable_extE_f f).mul (hχm.comp UpperHalfPlane.continuous_im.measurable)
  have hFint : ∫⁻ w in halfStrip, ‖F w‖ₑ ≠ ⊤ := by
    have h := lintegral_strip_le f (H' := fun y => ‖χ y‖ₑ) hχm.enorm (Real.exp_pos (-R))
      (fun y _ hy => by
        rw [hχ, indicator_of_notMem (fun hm => absurd hm.1 (not_le.2 hy)), enorm_zero])
      (Y := Real.exp R) (fun y hy => by
        rw [hχ, indicator_of_notMem (fun hm => absurd hm.2 (not_le.2 hy)), enorm_zero])
      (M := 1) (fun y => by
        rw [hχ]
        by_cases hy : y ∈ Icc (Real.exp (-R)) (Real.exp R)
        · rw [indicator_of_mem hy, enorm_one]
        · rw [indicator_of_notMem hy, enorm_zero]; exact zero_le_one) ENNReal.one_ne_top
    simp_rw [hF, enorm_mul]
    exact h
  have hΦ := integrableOn_coord hFm hFint
  rw [IntegrableOn, halfStripR_eq, Measure.volume_eq_prod, ← Measure.prod_restrict] at hΦ
  have hY := hΦ.integral_prod_right
  -- the integral in `x` is `y⁻² χ(y) ctHalf f y`
  have hY' : IntegrableOn (fun y : ℝ => ((y ^ 2)⁻¹ : ℝ) • (χ y * ctHalf f y)) (Ioi 0) := by
    refine hY.congr ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)
    have hy0 : 0 < y := hy
    simp only [hF]
    rw [integral_smul, ctHalf, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    rw [cpt_im hy0, mul_comm]
  rw [integrableOn_Ioi_comp_exp] at hY'
  have hk' : k ⊆ Icc (-R) R := fun u hu => by
    have hu' := hR hu
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hu'
    exact hu'
  refine ((hY'.integrableOn (s := Icc (-R) R)).congr_fun (fun u hu => ?_) measurableSet_Icc).mono_set hk'
  have hmem : Real.exp u ∈ Icc (Real.exp (-R)) (Real.exp R) :=
    ⟨Real.exp_le_exp.2 hu.1, Real.exp_le_exp.2 hu.2⟩
  have hr : Real.exp u * (Real.exp u ^ 2)⁻¹ = Real.exp (-u) := by
    rw [Real.exp_neg, sq]; field_simp
  simp only [hχ, indicator_of_mem hmem, one_mul, smul_smul]
  rw [hr, Complex.real_smul]

/-! ## 3. The orthogonal complement -/

/-- A real smooth compactly supported function as a profile. -/
def ofRealProfile (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : Profile where
  k := fun u => (g u : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp hg
  compact := hc.comp_left Complex.ofReal_zero

theorem orthogonal_iff_forall (f : H) :
    f ∈ (Submodule.span ℂ (Set.range pseisH))ᗮ ↔ ∀ P : Profile, inner ℂ (pseisH P) f = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h P
    exact h _ (Submodule.subset_span ⟨P, rfl⟩)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨P, rfl⟩ := hx; exact h P
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- **The orthogonal complement of the pseudo-Eisenstein series**: `f ∈ L²(tile)` is orthogonal to every `Ψ_P` exactly
when the constant term of its even extension vanishes for almost every height. -/
theorem orthogonal_pseis (f : H) :
    f ∈ (Submodule.span ℂ (Set.range pseisH))ᗮ ↔
      ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi 0)), ctHalf f y = 0 := by
  rw [orthogonal_iff_forall]
  constructor
  · intro h
    -- the fundamental lemma in `u = log y`
    have hG : ∀ᵐ u : ℝ, (Real.exp (-u) : ℂ) * ctHalf f (Real.exp u) = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (locallyIntegrable_ct f) fun g hg hc => ?_
      have h1 := h (ofRealProfile g hg hc)
      rw [inner_pseisH_exp] at h1
      rw [← h1]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [ofRealProfile, Complex.conj_ofReal, Complex.real_smul]
    have hN : (volume : Measure ℝ) {u | ctHalf f (Real.exp u) ≠ 0} = 0 := by
      rw [← ae_iff.1 hG]
      congr 1
      ext u
      simp only [mem_ofPred_eq, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, (Real.exp_pos _).ne', false_or]
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
    have e : {y : ℝ | ¬ctHalf f y = 0} ∩ Ioi 0 = Real.exp '' {u | ctHalf f (Real.exp u) ≠ 0} := by
      ext y
      constructor
      · rintro ⟨hy, hy0⟩
        exact ⟨Real.log y, by rwa [mem_ofPred_eq, Real.exp_log hy0], Real.exp_log hy0⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, Real.exp_pos u⟩
    rw [e]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      Real.differentiable_exp.differentiableOn hN
  · intro h P
    rw [inner_pseisH_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with y hy
    simp [hy]

end RH.WaveSystem.TrackD1
