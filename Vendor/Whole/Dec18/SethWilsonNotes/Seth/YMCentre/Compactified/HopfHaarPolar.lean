import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.HopfHaarGauss
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.HopfHaar
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Gaussian Push-Forward in Hopf Coordinates (`HopfHaarPolar.lean`)

`[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]`

Exact computation, at the level of lower Lebesgue integrals (Tonelli; no integrability side
conditions), of the Gaussian push-forward `map gaussSU gaussMeasure` in the Hopf coordinates of
`HopfHaar.lean`:

* `lintegral_gaussSU`: for measurable `g : SUN 2 → ℝ≥0∞`,
  `∫⁻ z, e^{-|z|²} g (gaussSU z) =
    ½ ∫⁻_{(-π,π)² × (0,π/2)} cos φ sin φ · g (hopf a φ (b + a - π/2))`.
  Route: complex polar coordinates on both factors (`Complex.lintegral_comp_pi_polarCoord_symm`),
  real polar coordinates on the radial quadrant (`lintegral_comp_polarCoord_symm`), and
  `∫₀^∞ ρ³ e^{-ρ²} dρ = Γ(2)/2 = ½` (`integral_rpow_mul_exp_neg_rpow`).

Scope: lower-integral identity only; the measure identity and the Haar identification are in
`HopfHaarUniqueness`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

open StatementsV3 MeasureTheory Set
open scoped ENNReal Real

/-- Unit vector `(cos φ e^{ia}, sin φ e^{ib}) ∈ ℂ²`. -/
def hopfVec (a b φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos φ : ℂ) * (Real.cos a + Real.sin a * Complex.I),
    (Real.sin φ : ℂ) * (Real.cos b + Real.sin b * Complex.I)]

lemma gNorm_hopfVec (a b φ : ℝ) : gNorm (hopfVec a b φ) = 1 := by
  simp only [gNorm, hopfVec, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_add_mul_I]
  linear_combination (Real.cos φ * Real.cos φ) * Real.cos_sq_add_sin_sq a +
    (Real.sin φ * Real.sin φ) * Real.cos_sq_add_sin_sq b + Real.cos_sq_add_sin_sq φ

lemma gaussSU_hopfVec (a b φ : ℝ) : gaussSU (hopfVec a b φ) = hopf a φ (b + a - π / 2) := by
  apply sun2_ext_col
  · rw [gaussSU_apply_zero_zero, unitVec_of_gNorm_eq_one (gNorm_hopfVec a b φ)]
    change _ = hopfMat a φ (b + a - π / 2) 0 0
    rw [hopfMat_zero_zero, exp_ofReal_mul_I_eq]; simp [hopfVec]
  · rw [gaussSU_apply_one_zero, unitVec_of_gNorm_eq_one (gNorm_hopfVec a b φ)]
    change _ = hopfMat a φ (b + a - π / 2) 1 0
    rw [hopfMat_one_zero, show -a + π / 2 + (b + a - π / 2) = b by ring, exp_ofReal_mul_I_eq]
    simp [hopfVec]

lemma unitVec_smul_of_unit {ρ : ℝ} (hρ : 0 < ρ) {w : Fin 2 → ℂ} (hw : gNorm w = 1) :
    unitVec ((ρ : ℂ) • w) = w := by
  have hne : (ρ : ℂ) • w ≠ 0 := by
    intro h; have h' := gNorm_smul ρ w
    rw [h, hw] at h'; simp [gNorm] at h'; nlinarith
  rw [unitVec_of_ne hne, gNorm_smul, hw, mul_one, Real.sqrt_sq hρ.le, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hρ.ne', Complex.ofReal_one, one_smul]

lemma gaussSU_smul_of_unit {ρ : ℝ} (hρ : 0 < ρ) {w : Fin 2 → ℂ} (hw : gNorm w = 1) :
    gaussSU ((ρ : ℂ) • w) = gaussSU w := by
  apply Subtype.ext
  change suMat (unitVec _) = suMat (unitVec _)
  rw [unitVec_smul_of_unit hρ hw, unitVec_of_gNorm_eq_one hw]

/-- Hopf box `(-π, π)² × (0, π/2)` with coordinates `((a, b), φ)`. -/
def hopfBox : Set ((ℝ × ℝ) × ℝ) := (Ioo (-π) π ×ˢ Ioo (-π) π) ×ˢ Ioo 0 (π / 2)

/-- `((a, b), φ) ↦ hopf a φ (b + a - π / 2) = gaussSU (cos φ e^{ia}, sin φ e^{ib})`. -/
def hopfParam (x : (ℝ × ℝ) × ℝ) : SUN 2 := hopf x.1.1 x.2 (x.1.2 + x.1.1 - π / 2)

/-- Density `cos φ sin φ` on the Hopf box. -/
def hopfDens (x : (ℝ × ℝ) × ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.cos x.2 * Real.sin x.2)

lemma hopfParam_eq (x : (ℝ × ℝ) × ℝ) : hopfParam x = gaussSU (hopfVec x.1.1 x.1.2 x.2) :=
  (gaussSU_hopfVec _ _ _).symm

lemma measurable_hopfParam : Measurable hopfParam := by
  rw [show hopfParam = fun x => gaussSU (hopfVec x.1.1 x.1.2 x.2) from funext hopfParam_eq]
  refine measurable_gaussSU.comp (Continuous.measurable ?_)
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [hopfVec] <;> fun_prop

lemma measurable_hopfDens : Measurable hopfDens :=
  ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun x : (ℝ × ℝ) × ℝ =>
    Real.cos x.2 * Real.sin x.2).measurable

/-- `(r₀ e^{iθ₀}, r₁ e^{iθ₁})` for `y = ((r₀, r₁), (θ₀, θ₁))`. -/
def polVec (y : (ℝ × ℝ) × (ℝ × ℝ)) : Fin 2 → ℂ :=
  ![(y.1.1 : ℂ) * (Real.cos y.2.1 + Real.sin y.2.1 * Complex.I),
    (y.1.2 : ℂ) * (Real.cos y.2.2 + Real.sin y.2.2 * Complex.I)]

/-- Integrand after the two complex polar changes of variables. -/
def gaussPolar (g : SUN 2 → ℝ≥0∞) (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal y.1.1 * ENNReal.ofReal y.1.2 * (gaussDens (polVec y) * g (gaussSU (polVec y)))

lemma measurable_gaussPolar {g : SUN 2 → ℝ≥0∞} (hg : Measurable g) : Measurable (gaussPolar g) := by
  have hv : Measurable polVec := by
    refine Continuous.measurable (continuous_pi fun i => ?_)
    fin_cases i <;> simp [polVec] <;> fun_prop
  exact ((ENNReal.measurable_ofReal.comp measurable_fst.fst).mul
    (ENNReal.measurable_ofReal.comp measurable_fst.snd)).mul
    ((measurable_gaussDens.comp hv).mul (hg.comp (measurable_gaussSU.comp hv)))

/-- `(Fin 2 → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ)`, `p ↦ ((r₀, r₁), (θ₀, θ₁))`. -/
def polarSplit : (Fin 2 → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 2)).trans
    (MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow MeasurableEquiv.finTwoArrow)

lemma polarSplit_apply (p : Fin 2 → ℝ × ℝ) :
    polarSplit p = (((p 0).1, (p 1).1), ((p 0).2, (p 1).2)) := rfl

lemma measurePreserving_polarSplit : MeasurePreserving polarSplit volume volume :=
  ((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 2))

lemma quadrant_iff {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) :
    (0 < Real.cos φ ∧ 0 < Real.sin φ) ↔ φ ∈ Ioo 0 (π / 2) := by
  refine ⟨fun ⟨hc, hs⟩ => ⟨?_, ?_⟩, fun ⟨h0, h1⟩ => ⟨?_, ?_⟩⟩
  · by_contra h
    exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h) hφ.1.le).not_gt hs
  · by_contra h
    exact (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp h)
      (by linarith [hφ.2, Real.pi_pos])).not_gt hc
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  · exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

lemma lintegral_radial :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) = ENNReal.ofReal (1 / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 3) (by norm_num) (by norm_num)
  have hi := integrableOn_rpow_mul_exp_neg_rpow (s := 3) (p := 2) (by norm_num) (by norm_num)
  simp only [Real.rpow_ofNat] at h hi
  norm_num [Real.Gamma_two] at h
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ : ℝ => ρ ^ 3 * Real.exp (-ρ ^ 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ =>
      mul_nonneg (pow_nonneg (le_of_lt hρ) 3) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, h]

/-- Pointwise integrand identity on the open quadrant in polar coordinates. -/
lemma gaussPolar_polar (g : SUN 2 → ℝ≥0∞) (θ : ℝ × ℝ) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hφ : φ ∈ Ioo 0 (π / 2)) :
    ENNReal.ofReal ρ * gaussPolar g ((ρ * Real.cos φ, ρ * Real.sin φ), θ) =
      ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) * (hopfDens (θ, φ) * g (hopfParam (θ, φ))) := by
  obtain ⟨hc, hs⟩ :=
    (quadrant_iff ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩).mpr hφ
  have hv : polVec ((ρ * Real.cos φ, ρ * Real.sin φ), θ) = (ρ : ℂ) • hopfVec θ.1 θ.2 φ := by
    funext i; fin_cases i <;> simp [polVec, hopfVec] <;> ring
  have hN : gNorm ((ρ : ℂ) • hopfVec θ.1 θ.2 φ) = ρ ^ 2 := by
    rw [gNorm_smul, gNorm_hopfVec, mul_one]
  have hL : ENNReal.ofReal ρ * (ENNReal.ofReal (ρ * Real.cos φ) * ENNReal.ofReal (ρ * Real.sin φ) *
      ENNReal.ofReal (Real.exp (-ρ ^ 2))) =
      ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) * ENNReal.ofReal (Real.cos φ * Real.sin φ) := by
    rw [← ENNReal.ofReal_mul (mul_pos hρ hc).le,
      ← ENNReal.ofReal_mul (mul_pos (mul_pos hρ hc) (mul_pos hρ hs)).le,
      ← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_mul (mul_pos (pow_pos hρ 3) (Real.exp_pos _)).le]
    congr 1; ring
  simp only [gaussPolar, gaussDens, hv, hN, gaussSU_smul_of_unit hρ (gNorm_hopfVec _ _ _),
    hopfDens, hopfParam_eq]
  calc _ = (ENNReal.ofReal ρ * (ENNReal.ofReal (ρ * Real.cos φ) * ENNReal.ofReal (ρ * Real.sin φ) *
        ENNReal.ofReal (Real.exp (-ρ ^ 2)))) * g (gaussSU (hopfVec θ.1 θ.2 φ)) := by ring
    _ = _ := by rw [hL]; ring

/-- Radial quadrant integral for fixed angles `θ = (a, b)`. -/
lemma lintegral_quadrant (g : SUN 2 → ℝ≥0∞) (hg : Measurable g) (θ : ℝ × ℝ) :
    ∫⁻ r in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), gaussPolar g (r, θ) =
      ENNReal.ofReal (1 / 2) * ∫⁻ φ in Ioo 0 (π / 2), hopfDens (θ, φ) * g (hopfParam (θ, φ)) := by
  have hQ : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo 0 (π / 2)) := measurableSet_Ioi.prod measurableSet_Ioo
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo 0 (π / 2) ⊆ polarCoord.target :=
    prod_mono subset_rfl (Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hps : Measurable fun p : ℝ × ℝ => polarCoord.symm p := by
    have e : (fun p : ℝ × ℝ => polarCoord.symm p) =
        fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := funext fun p => polarCoord_symm_apply p
    rw [e]; exact Continuous.measurable (by fun_prop)
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * gaussPolar g (polarCoord.symm p, θ) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((measurable_gaussPolar hg).comp (hps.prodMk measurable_const))
  rw [← lintegral_indicator hQ, ← lintegral_comp_polarCoord_symm]
  have h1 : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun r => gaussPolar g (r, θ)) (polarCoord.symm p) =
      ∫⁻ p in polarCoord.target, (Ioi (0 : ℝ) ×ˢ Ioo 0 (π / 2)).indicator
        (fun p => ENNReal.ofReal p.1 * gaussPolar g (polarCoord.symm p, θ)) p := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hp' : 0 < p.1 ∧ p.2 ∈ Ioo (-π) π := hp
    by_cases hφ : p.2 ∈ Ioo 0 (π / 2)
    · obtain ⟨hc, hs⟩ := (quadrant_iff hp'.2).mpr hφ
      have hmem : polarCoord.symm p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
        simp only [polarCoord_symm_apply, mem_prod, mem_Ioi]
        exact ⟨mul_pos hp'.1 hc, mul_pos hp'.1 hs⟩
      rw [indicator_of_mem hmem, indicator_of_mem (show p ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 (π / 2) from
        ⟨hp'.1, hφ⟩), smul_eq_mul]
    · have hnot : polarCoord.symm p ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
        intro hmem
        simp only [polarCoord_symm_apply, mem_prod, mem_Ioi] at hmem
        exact hφ ((quadrant_iff hp'.2).mp ⟨pos_of_mul_pos_right hmem.1 hp'.1.le,
          pos_of_mul_pos_right hmem.2 hp'.1.le⟩)
      rw [indicator_of_notMem hnot, indicator_of_notMem (fun h => hφ h.2), smul_zero]
  rw [h1, lintegral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  simp only [polarCoord_symm_apply]
  rw [setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ =>
      setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => gaussPolar_polar g θ hρ hφ]
  have hB : Measurable fun φ : ℝ => hopfDens (θ, φ) * g (hopfParam (θ, φ)) :=
    (measurable_hopfDens.comp measurable_prodMk_left).mul
      (hg.comp (measurable_hopfParam.comp measurable_prodMk_left))
  have hA : Measurable fun ρ : ℝ => ENNReal.ofReal (ρ ^ 3 * Real.exp (-ρ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  simp_rw [lintegral_const_mul _ hB]
  rw [lintegral_mul_const _ hA, lintegral_radial]

/-- **Gaussian integral in Hopf coordinates.** -/
theorem lintegral_gaussSU (g : SUN 2 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, gaussDens z * g (gaussSU z) =
      ENNReal.ofReal (1 / 2) * ∫⁻ x in hopfBox, hopfDens x * g (hopfParam x) := by
  rw [← Complex.lintegral_comp_pi_polarCoord_symm]
  have hA : ∀ p : Fin 2 → ℝ × ℝ, (∏ i, ENNReal.ofReal (p i).1) *
      (gaussDens (fun i => Complex.polarCoord.symm (p i)) *
        g (gaussSU (fun i => Complex.polarCoord.symm (p i)))) = gaussPolar g (polarSplit p) := by
    intro p
    have hv : (fun i => Complex.polarCoord.symm (p i)) = polVec (polarSplit p) := by
      funext i; fin_cases i <;> simp [polVec, polarSplit_apply, Complex.polarCoord_symm_apply]
    rw [hv, Fin.prod_univ_two]; rfl
  have hset : (univ.pi fun _ : Fin 2 => Complex.polarCoord.target) =
      polarSplit ⁻¹' ((Ioi 0 ×ˢ Ioi 0) ×ˢ (Ioo (-π) π ×ˢ Ioo (-π) π)) := by
    ext p
    simp only [mem_univ_pi, Fin.forall_fin_two, Complex.polarCoord_target, mem_preimage,
      polarSplit_apply, mem_prod, mem_Ioi]
    tauto
  simp only [hA]
  rw [hset, measurePreserving_polarSplit.setLIntegral_comp_preimage_emb
      polarSplit.measurableEmbedding, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ (measurable_gaussPolar hg).aemeasurable]
  simp only [lintegral_quadrant g hg]
  have hm : Measurable fun x : (ℝ × ℝ) × ℝ => hopfDens x * g (hopfParam x) :=
    measurable_hopfDens.mul (hg.comp measurable_hopfParam)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hopfBox,
    show (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict,
    lintegral_prod _ hm.aemeasurable]

end YMCentre.Compactified
