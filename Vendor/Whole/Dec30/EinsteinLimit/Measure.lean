import Vendor.Whole.Dec30.EinsteinLimit.Defs
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Bumps
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The area of the tables against Lebesgue measure, and Gaussian integrals

The states of `N` points are functions on `N` copies of the table with the hyperbolic area. Near a configuration inside the table that area is comparable with Lebesgue measure in the coordinates.

* `lintegral_le_volume`, `volume_le_lintegral`: the two comparisons, for functions that vanish where some height is small, or off the table and high up.
* `gauss_scale`: `∫ e^{−κ‖ξ‖²} = κ^{−N} ∫ e^{−‖ξ‖²}`, the last integral finite, on `ℂ^N` with the maximum norm.
* **`norm_sq_le`**, **`le_norm_sq`**: a state below a Gaussian of width `κ^{−1/2}` has `‖·‖² ≤ C D κ^{−N}`; a state of size at least `d` on a ball of radius `s` has `‖·‖² ≥ c d s^{2N}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology ENNReal

variable {N : ℕ}

/-! ## 1. Products of comparable measures -/

theorem lintegral_pi_mono {μ μ' : Measure ℂ} [SigmaFinite μ] [SigmaFinite μ'] (h : μ ≤ μ') {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ζ, G ζ ∂(Measure.pi fun _ => μ) ≤ ∫⁻ ζ, G ζ ∂(Measure.pi fun _ => μ') := by
  classical
  have key : ∀ s : Finset (Fin N), ∀ x, lmarginal (fun _ => μ) s G x ≤ lmarginal (fun _ => μ') s G x := fun s => by
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | insert i s hi ih =>
      intro x
      rw [lmarginal_insert _ hG hi, lmarginal_insert _ hG hi]
      exact (lintegral_mono fun y => ih _).trans (lintegral_mono' h le_rfl)
  have := key Finset.univ (fun _ => 0)
  rwa [← lintegral_eq_lmarginal_univ, ← lintegral_eq_lmarginal_univ] at this

theorem pi_smul_const (μ : Measure ℂ) [SigmaFinite μ] {C : ℝ≥0∞} (hC : C ≠ ⊤) [SigmaFinite (C • μ)] :
    Measure.pi (fun _ : Fin N => C • μ) = C ^ N • Measure.pi fun _ : Fin N => μ := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## 2. The area of the table in the coordinate -/

/-- The area of the table as a measure on `ℂ`. -/
def nuT : Measure ℂ := muT.map UpperHalfPlane.coe

instance : IsFiniteMeasure nuT := by unfold nuT; infer_instance

theorem nuT_apply {A : Set ℂ} (hA : MeasurableSet A) : nuT A = ∫⁻ w in UpperHalfPlane.coe '' tile ∩ A, ENNReal.ofReal (w.im ^ 2)⁻¹ := by
  have h0 : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le := (continuous_im.subtype_mk _).measurable
  have hm : Measurable fun z : ℍ => (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : NNReal) : ℝ≥0∞) := ((measurable_const.div h0).pow_const 2).coe_nnreal_ennreal
  have hT : MeasurableSet (tile ∩ UpperHalfPlane.coe ⁻¹' A) := measurableSet_tile.inter (measurable_coe hA)
  have mp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe) (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
  have h2 := mp.restrict_image_emb measurableEmbedding_coe (tile ∩ UpperHalfPlane.coe ⁻¹' A)
  rw [Measure.restrict_restrict_of_subset (image_subset_range _ _), image_inter_preimage] at h2
  rw [nuT, Measure.map_apply measurable_coe hA, Measure.restrict_apply (measurable_coe hA), inter_comm, volume_def, withDensity_apply _ hT,
    ← h2.lintegral_comp_emb measurableEmbedding_coe]
  refine lintegral_congr fun w => ?_
  rw [ENNReal.ofReal, coe_im]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (by positivity)]
  simp

theorem measurableSet_tileC : MeasurableSet (UpperHalfPlane.coe '' tile) := measurableEmbedding_coe.measurableSet_image' measurableSet_tile

theorem nuT_le {m : ℝ} (hm : 0 < m) : nuT.restrict {w : ℂ | m ≤ w.im} ≤ ENNReal.ofReal (m ^ 2)⁻¹ • (volume : Measure ℂ) := by
  have hS : MeasurableSet {w : ℂ | m ≤ w.im} := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.restrict_apply hA, nuT_apply (hA.inter hS), Measure.smul_apply, smul_eq_mul]
  calc _ ≤ ∫⁻ w in UpperHalfPlane.coe '' tile ∩ (A ∩ {w : ℂ | m ≤ w.im}), ENNReal.ofReal (m ^ 2)⁻¹ := by
        refine setLIntegral_mono' (measurableSet_tileC.inter (hA.inter hS)) fun w hw => ENNReal.ofReal_le_ofReal ?_
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le hw.2.2 2)
    _ = ENNReal.ofReal (m ^ 2)⁻¹ * volume (UpperHalfPlane.coe '' tile ∩ (A ∩ {w : ℂ | m ≤ w.im})) := by rw [setLIntegral_const]
    _ ≤ _ := by gcongr; exact fun w hw => hw.2.1

theorem le_nuT {M : ℝ} (hM : 0 < M) : (volume : Measure ℂ).restrict (UpperHalfPlane.coe '' tile ∩ {w : ℂ | w.im ≤ M}) ≤ ENNReal.ofReal (M ^ 2) • nuT := by
  have hS : MeasurableSet {w : ℂ | w.im ≤ M} := (isClosed_le Complex.continuous_im continuous_const).measurableSet
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul, nuT_apply hA]
  have hc : ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (M ^ 2)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hB : MeasurableSet (UpperHalfPlane.coe '' tile ∩ (A ∩ {w : ℂ | w.im ≤ M})) := measurableSet_tileC.inter (hA.inter hS)
  calc _ = volume (UpperHalfPlane.coe '' tile ∩ (A ∩ {w : ℂ | w.im ≤ M})) := by congr 1; ext w; simp only [mem_inter_iff]; tauto
    _ = ENNReal.ofReal (M ^ 2) * ∫⁻ w in UpperHalfPlane.coe '' tile ∩ (A ∩ {w : ℂ | w.im ≤ M}), ENNReal.ofReal (M ^ 2)⁻¹ := by
      rw [setLIntegral_const, ← mul_assoc, hc, one_mul]
    _ ≤ ENNReal.ofReal (M ^ 2) * ∫⁻ w in UpperHalfPlane.coe '' tile ∩ (A ∩ {w : ℂ | w.im ≤ M}), ENNReal.ofReal (w.im ^ 2)⁻¹ := by
      refine mul_le_mul_right (setLIntegral_mono' hB fun w hw => ENNReal.ofReal_le_ofReal ?_) _
      obtain ⟨z, -, rfl⟩ := hw.1
      have hz : 0 < (z : ℂ).im := z.im_pos
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hz.le hw.2.2 2)
    _ ≤ _ := by gcongr; exact inter_subset_left

/-! ## 3. The configurations -/

theorem map_cz : (muN N).map cz = Measure.pi fun _ : Fin N => nuT := by
  have := Measure.pi_map_pi (μ := fun _ : Fin N => muT) (f := fun _ => UpperHalfPlane.coe) fun _ => measurable_coe.aemeasurable
  exact this

theorem lintegral_cz {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G) : ∫⁻ z, G (cz z) ∂muN N = ∫⁻ ζ, G ζ ∂(Measure.pi fun _ : Fin N => nuT) := by
  rw [← map_cz, lintegral_map hG continuous_cz.measurable]

/-- **Upper comparison.** -/
theorem lintegral_le_volume {m : ℝ} (hm : 0 < m) {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G) (h0 : ∀ ζ, (∃ i, (ζ i).im < m) → G ζ = 0) :
    ∫⁻ z, G (cz z) ∂muN N ≤ ENNReal.ofReal (m ^ 2)⁻¹ ^ N * ∫⁻ ζ, G ζ := by
  have : SigmaFinite (ENNReal.ofReal (m ^ 2)⁻¹ • (volume : Measure ℂ)) := (inferInstance : SigmaFinite (Real.toNNReal (m ^ 2)⁻¹ • (volume : Measure ℂ)))
  have hS : MeasurableSet {w : ℂ | m ≤ w.im} := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  rw [lintegral_cz hG]
  calc _ = ∫⁻ ζ in univ.pi fun _ => {w : ℂ | m ≤ w.im}, G ζ ∂(Measure.pi fun _ : Fin N => nuT) := by
        refine (setLIntegral_eq_of_support_subset fun ζ hζ => ?_).symm
        intro i _
        by_contra hc
        exact hζ (h0 ζ ⟨i, not_le.1 hc⟩)
    _ = ∫⁻ ζ, G ζ ∂(Measure.pi fun _ : Fin N => nuT.restrict {w : ℂ | m ≤ w.im}) := by rw [Measure.restrict_pi_pi]
    _ ≤ ∫⁻ ζ, G ζ ∂(Measure.pi fun _ : Fin N => ENNReal.ofReal (m ^ 2)⁻¹ • (volume : Measure ℂ)) := lintegral_pi_mono (nuT_le hm) hG
    _ = _ := by rw [pi_smul_const _ ENNReal.ofReal_ne_top, lintegral_smul_measure, smul_eq_mul]; rfl

/-- **Lower comparison.** -/
theorem volume_le_lintegral {M : ℝ} (hM : 0 < M) {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G) (h0 : ∀ ζ, G ζ ≠ 0 → ζ ∈ tc N ∧ ∀ i, (ζ i).im ≤ M) :
    ∫⁻ ζ, G ζ ≤ ENNReal.ofReal (M ^ 2) ^ N * ∫⁻ z, G (cz z) ∂muN N := by
  have hf : IsFiniteMeasure (ENNReal.ofReal (M ^ 2) • nuT) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have : SigmaFinite (ENNReal.ofReal (M ^ 2) • nuT) := inferInstance
  rw [lintegral_cz hG]
  calc _ = ∫⁻ ζ in univ.pi fun _ => UpperHalfPlane.coe '' tile ∩ {w : ℂ | w.im ≤ M}, G ζ := by
        refine (setLIntegral_eq_of_support_subset fun ζ hζ => ?_).symm
        intro i _
        obtain ⟨a, b⟩ := h0 ζ hζ
        exact ⟨⟨⟨ζ i, (a i).2.2.2⟩, ⟨(a i).1, (a i).2.1, (a i).2.2.1⟩, rfl⟩, b i⟩
    _ = ∫⁻ ζ, G ζ ∂(Measure.pi fun _ : Fin N => (volume : Measure ℂ).restrict (UpperHalfPlane.coe '' tile ∩ {w : ℂ | w.im ≤ M})) := by
        rw [← Measure.restrict_pi_pi]; rfl
    _ ≤ ∫⁻ ζ, G ζ ∂(Measure.pi fun _ : Fin N => ENNReal.ofReal (M ^ 2) • nuT) := lintegral_pi_mono (le_nuT hM) hG
    _ = _ := by rw [pi_smul_const _ ENNReal.ofReal_ne_top, lintegral_smul_measure, smul_eq_mul]

/-! ## 4. Gaussian integrals -/

theorem finrank_conf : Module.finrank ℝ (Fin N → ℂ) = 2 * N := by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]

/-- The integral of the Gaussian of the maximum norm. -/
def gaussI (N : ℕ) : ℝ≥0∞ := ∫⁻ ξ : Fin N → ℂ, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2))

theorem gaussI_lt_top : gaussI N < ⊤ := by
  set r : ℝ := 2 * N + 1 with hr
  have h1 := finite_integral_one_add_norm (E := Fin N → ℂ) (μ := volume) (r := r) (by rw [finrank_conf, hr]; push_cast; linarith)
  have h2 : ∀ ξ : Fin N → ℂ, Real.exp (-‖ξ‖ ^ 2) ≤ Real.exp (r ^ 2 / 4) * (1 + ‖ξ‖) ^ (-r) := fun ξ => by
    have h3 : (1 + ‖ξ‖) ^ r ≤ Real.exp (‖ξ‖ * r) := by
      rw [Real.exp_mul]
      exact Real.rpow_le_rpow (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) (by positivity)
    have h4 : 0 < (1 + ‖ξ‖) ^ r := by positivity
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ h4]
    calc _ ≤ Real.exp (-‖ξ‖ ^ 2) * Real.exp (‖ξ‖ * r) := by gcongr
      _ = Real.exp (-‖ξ‖ ^ 2 + ‖ξ‖ * r) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (‖ξ‖ - r / 2)])
  refine (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (h2 ξ)).trans_lt ?_
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul _ (by fun_prop)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1

theorem gauss_scale {κ : ℝ} (hκ : 0 < κ) (q : Fin N → ℂ) :
    ∫⁻ ζ : Fin N → ℂ, ENNReal.ofReal (Real.exp (-κ * ‖ζ - q‖ ^ 2)) = ENNReal.ofReal (κ⁻¹ ^ N) * gaussI N := by
  rw [lintegral_sub_right_eq_self (fun ζ : Fin N → ℂ => ENNReal.ofReal (Real.exp (-κ * ‖ζ‖ ^ 2))) q]
  have hs : √κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  have h1 := Measure.map_addHaar_smul (volume : Measure (Fin N → ℂ)) hs
  have h2 : ∫⁻ ζ : Fin N → ℂ, ENNReal.ofReal (Real.exp (-‖√κ • ζ‖ ^ 2)) = ∫⁻ ξ : Fin N → ℂ, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂(volume.map (√κ • ·)) :=
    (lintegral_map (f := fun ξ : Fin N → ℂ => ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2))) (by fun_prop) (measurable_const_smul _)).symm
  have h3 : ∀ ζ : Fin N → ℂ, Real.exp (-κ * ‖ζ‖ ^ 2) = Real.exp (-‖√κ • ζ‖ ^ 2) := fun ζ => by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hκ.le, neg_mul]
  simp only [h3]
  rw [h2, h1, lintegral_smul_measure, smul_eq_mul, finrank_conf, pow_mul, Real.sq_sqrt hκ.le, abs_of_pos (by positivity), inv_pow]
  rfl

/-! ## 5. The norm of a state -/

/-- **A state below a Gaussian.** -/
theorem norm_sq_le {m : ℝ} (hm : 0 < m) {κ D : ℝ} (hκ : 0 < κ) (hD : 0 ≤ D) (q : Fin N → ℂ) {F : (Fin N → ℂ) → ℂ} (hF : Measurable F)
    (h0 : ∀ ζ, (∃ i, (ζ i).im < m) → F ζ = 0) (hb : ∀ ζ, ‖F ζ‖ ^ 2 ≤ D * Real.exp (-κ * ‖ζ - q‖ ^ 2)) (hL : MemLp (fun z => F (cz z)) 2 (muN N)) :
    ‖(hL.toLp _ : HN N)‖ ^ 2 ≤ ((m ^ 2)⁻¹ ^ N * (gaussI N).toReal) * D * κ⁻¹ ^ N := by
  have h1 : ‖(hL.toLp _ : HN N)‖ₑ ^ 2 = ∫⁻ z, ‖F (cz z)‖ₑ ^ 2 ∂muN N := by
    rw [enorm_sq_Lp]
    refine lintegral_congr_ae ?_
    filter_upwards [hL.coeFn_toLp] with z hz
    rw [hz]
  have h2 : ∫⁻ z, ‖F (cz z)‖ₑ ^ 2 ∂muN N ≤ ENNReal.ofReal (m ^ 2)⁻¹ ^ N * ∫⁻ ζ, ‖F ζ‖ₑ ^ 2 :=
    lintegral_le_volume hm (G := fun ζ => ‖F ζ‖ₑ ^ 2) (hF.enorm.pow_const 2) fun ζ hζ => by simp [h0 ζ hζ]
  have h3 : ∫⁻ ζ, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal D * (ENNReal.ofReal (κ⁻¹ ^ N) * gaussI N) := by
    rw [← gauss_scale hκ q, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun ζ => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hD]
    exact ENNReal.ofReal_le_ofReal (hb ζ)
  have h4 : ENNReal.ofReal (‖(hL.toLp _ : HN N)‖ ^ 2) ≤ ENNReal.ofReal (((m ^ 2)⁻¹ ^ N * (gaussI N).toReal) * D * κ⁻¹ ^ N) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, h1]
    refine (h2.trans (mul_le_mul_right h3 _)).trans (le_of_eq ?_)
    have hg : gaussI N = ENNReal.ofReal (gaussI N).toReal := (ENNReal.ofReal_toReal gaussI_lt_top.ne).symm
    rw [hg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hD,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

/-- **A state that is below a Gaussian almost everywhere.** On the table the heights are at least `1/2`. -/
theorem state_norm_sq_le {κ D : ℝ} (hκ : 0 < κ) (hD : 0 ≤ D) (q : Fin N → ℂ) (f : HN N) (hb : ∀ᵐ z ∂muN N, ‖f z‖ ^ 2 ≤ D * Real.exp (-κ * ‖cz z - q‖ ^ 2)) :
    ‖f‖ ^ 2 ≤ ((((1 / 2 : ℝ) ^ 2)⁻¹) ^ N * (gaussI N).toReal) * D * κ⁻¹ ^ N := by
  set S : Set (Fin N → ℂ) := {ζ | ∀ i, 1 / 2 ≤ (ζ i).im} with hS
  have hSm : MeasurableSet S := by
    have : S = ⋂ i, {ζ : Fin N → ℂ | 1 / 2 ≤ (ζ i).im} := by ext ζ; simp [hS]
    rw [this]
    exact MeasurableSet.iInter fun i => (isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply i))).measurableSet
  set F : (Fin N → ℂ) → ℂ := S.indicator fun ζ => ((√(D * Real.exp (-κ * ‖ζ - q‖ ^ 2)) : ℝ) : ℂ) with hF
  have hFm : Measurable F := Measurable.indicator (by fun_prop) hSm
  have hFb : ∀ ζ, ‖F ζ‖ ^ 2 ≤ D * Real.exp (-κ * ‖ζ - q‖ ^ 2) := fun ζ => by
    by_cases hζ : ζ ∈ S
    · rw [hF, indicator_of_mem hζ, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    · rw [hF, indicator_of_notMem hζ, norm_zero, zero_pow two_ne_zero]; positivity
  have hFb' : ∀ ζ, ‖F ζ‖ ≤ √D := fun ζ => by
    refine Real.le_sqrt_of_sq_le ((hFb ζ).trans (mul_le_of_le_one_right hD ?_))
    exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hκ.le (sq_nonneg ‖ζ - q‖)])
  have hL : MemLp (fun z => F (cz z)) 2 (muN N) := MemLp.of_bound (hFm.comp continuous_cz.measurable).aestronglyMeasurable (√D) (ae_of_all _ fun z => hFb' _)
  have h1 := norm_sq_le (m := 1 / 2) (by norm_num) hκ hD q hFm (fun ζ ⟨i, hi⟩ => by
    rw [hF, indicator_of_notMem]; exact fun h => absurd (h i) (not_le.2 hi)) hFb hL
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le ?_) 2) h1
  filter_upwards [hb, hL.coeFn_toLp, ae_mem_tile N] with z h2 h3 h4
  have h5 : cz z ∈ S := fun i => by
    obtain ⟨a, b, c⟩ := h4 i
    have hi := (z i).im_pos
    rw [Complex.normSq_apply] at c
    have c' : 1 < (z i).re * (z i).re + (z i).im * (z i).im := c
    show 1 / 2 ≤ (z i).im
    nlinarith
  rw [h3, hF, indicator_of_mem h5, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.le_sqrt_of_sq_le h2

/-- **A state that is not small on a ball.** -/
theorem le_norm_sq {M : ℝ} (hM : 0 < M) {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (q : Fin N → ℂ) {F : (Fin N → ℂ) → ℂ}
    (h0 : Metric.closedBall q s ⊆ tc N) (hh : ∀ ζ ∈ Metric.closedBall q s, ∀ i, (ζ i).im ≤ M) (hb : ∀ ζ ∈ Metric.closedBall q s, d ≤ ‖F ζ‖ ^ 2)
    (hL : MemLp (fun z => F (cz z)) 2 (muN N)) :
    ((M ^ 2)⁻¹ ^ N * (volume (Metric.ball (0 : Fin N → ℂ) 1)).toReal) * d * (s ^ 2) ^ N ≤ ‖(hL.toLp _ : HN N)‖ ^ 2 := by
  have h1 : ‖(hL.toLp _ : HN N)‖ₑ ^ 2 = ∫⁻ z, ‖F (cz z)‖ₑ ^ 2 ∂muN N := by
    rw [enorm_sq_Lp]
    refine lintegral_congr_ae ?_
    filter_upwards [hL.coeFn_toLp] with z hz
    rw [hz]
  have hB : MeasurableSet (Metric.closedBall q s) := Metric.isClosed_closedBall.measurableSet
  have h2 := volume_le_lintegral hM (G := (Metric.closedBall q s).indicator fun _ => ENNReal.ofReal d) (measurable_const.indicator hB) fun ζ hζ => by
    have : ζ ∈ Metric.closedBall q s := by by_contra hc; exact hζ (indicator_of_notMem hc _)
    exact ⟨h0 this, hh ζ this⟩
  have h3 : ∫⁻ z, (Metric.closedBall q s).indicator (fun _ => ENNReal.ofReal d) (cz z) ∂muN N ≤ ∫⁻ z, ‖F (cz z)‖ₑ ^ 2 ∂muN N := lintegral_mono fun z => by
    by_cases hz : cz z ∈ Metric.closedBall q s
    · rw [indicator_of_mem hz, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hb _ hz)
    · rw [indicator_of_notMem hz]; exact bot_le
  rw [lintegral_indicator_const hB, Measure.addHaar_closedBall _ _ hs.le, finrank_conf] at h2
  have hv : volume (Metric.ball (0 : Fin N → ℂ) 1) = ENNReal.ofReal (volume (Metric.ball (0 : Fin N → ℂ) 1)).toReal := (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have h4 : ENNReal.ofReal (d * (s ^ (2 * N) * (volume (Metric.ball (0 : Fin N → ℂ) 1)).toReal)) ≤ ENNReal.ofReal ((M ^ 2) ^ N * ‖(hL.toLp _ : HN N)‖ ^ 2) := by
    rw [ENNReal.ofReal_mul hd, ENNReal.ofReal_mul (by positivity), ← hv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, h1,
      ENNReal.ofReal_pow (show (0 : ℝ) ≤ M ^ 2 by positivity) N]
    exact h2.trans (mul_le_mul_right h3 _)
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  have hM2 : 0 < (M ^ 2) ^ N := by positivity
  calc _ = ((M ^ 2) ^ N)⁻¹ * (d * (s ^ (2 * N) * (volume (Metric.ball (0 : Fin N → ℂ) 1)).toReal)) := by rw [inv_pow, pow_mul]; ring
    _ ≤ ((M ^ 2) ^ N)⁻¹ * ((M ^ 2) ^ N * ‖(hL.toLp _ : HN N)‖ ^ 2) := by gcongr
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hM2.ne', one_mul]

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.norm_sq_le
#print axioms RH.GravityLaw.EinsteinLimit.le_norm_sq
#print axioms RH.GravityLaw.EinsteinLimit.state_norm_sq_le
