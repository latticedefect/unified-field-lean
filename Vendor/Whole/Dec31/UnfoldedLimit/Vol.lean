import Vendor.Whole.Dec30.EinsteinLimit.Relative
import Vendor.Whole.Dec24.GravityLaw.UnfoldedLattice

/-!
# The packet and its error, measured over all configurations of points of the half-plane

First file of Root II on the lattice whose points are relabelled together (`dag/plans/2026-12-31_root_ii_unfolded_lean_todo.md`). `Dec30/EinsteinLimit/Relative.lean` compares the error of a packet with the packet in the area of the tables. Here the same is done with the area of the
whole half-plane at every point, `volN`, for packets whose points have heights at least `h > 0`, anywhere.

* `nuV`: the area of the half-plane as a measure on `ℂ`. `le_centre`, `centre_le`: against Lebesgue measure on a ball. `ratio_le`: the two factors differ by at most `e` when `8 N r ≤ h`: the ratio of the area weights does not see the scale.
* `size F = ∫ |F|²`. **`packet_ge`**, **`err_rel`**: the statements of `Relative.lean` with `size` in the place of the norm in the states of the tables.

Used by name: `nuT_apply`'s method, `lintegral_pi_mono'`, `pi_smul_family`, `im_ball`, `isForm2_qF`, `ball_ge`, `moment_le`, `normSq_expPhs`, `lintegral_shift` (`Dec30/EinsteinLimit`); `volN` (`UnfoldedLattice.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.UnfoldedLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice
open RH.GravityLaw.EinsteinLimit hiding packet_ge err_rel ratio_le

open scoped Topology ContDiff InnerProductSpace ENNReal ComplexConjugate

variable {N : ℕ} {ħ : ℝ} {χ : (Fin N → ℂ) → ℝ} {r B c : ℝ}

/-! ## 1. The area of the half-plane in the coordinate -/

/-- The area of the half-plane as a measure on `ℂ`. -/
def nuV : Measure ℂ := (volume : Measure ℍ).map UpperHalfPlane.coe

instance : SigmaFinite nuV := measurableEmbedding_coe.sigmaFinite_map

theorem measurableSet_rangeC : MeasurableSet (range UpperHalfPlane.coe) := measurableEmbedding_coe.measurableSet_range

theorem nuV_apply {A : Set ℂ} (hA : MeasurableSet A) : nuV A = ∫⁻ w in range UpperHalfPlane.coe ∩ A, ENNReal.ofReal (w.im ^ 2)⁻¹ := by
  have hT : MeasurableSet (UpperHalfPlane.coe ⁻¹' A) := measurable_coe hA
  have mp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe) (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
  have h2 := mp.restrict_image_emb measurableEmbedding_coe (UpperHalfPlane.coe ⁻¹' A)
  rw [Measure.restrict_restrict_of_subset (image_subset_range _ _), image_preimage_eq_range_inter] at h2
  rw [nuV, Measure.map_apply measurable_coe hA, volume_def, withDensity_apply _ hT, ← h2.lintegral_comp_emb measurableEmbedding_coe]
  refine lintegral_congr fun w => ?_
  rw [ENNReal.ofReal, coe_im]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (by positivity)]
  simp

theorem nuV_le {m : ℝ} (hm : 0 < m) : nuV.restrict {w : ℂ | m ≤ w.im} ≤ ENNReal.ofReal (m ^ 2)⁻¹ • (volume : Measure ℂ) := by
  have hS : MeasurableSet {w : ℂ | m ≤ w.im} := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.restrict_apply hA, nuV_apply (hA.inter hS), Measure.smul_apply, smul_eq_mul]
  calc _ ≤ ∫⁻ w in range UpperHalfPlane.coe ∩ (A ∩ {w : ℂ | m ≤ w.im}), ENNReal.ofReal (m ^ 2)⁻¹ := by
        refine setLIntegral_mono' (measurableSet_rangeC.inter (hA.inter hS)) fun w hw => ENNReal.ofReal_le_ofReal ?_
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le hw.2.2 2)
    _ = ENNReal.ofReal (m ^ 2)⁻¹ * volume (range UpperHalfPlane.coe ∩ (A ∩ {w : ℂ | m ≤ w.im})) := by rw [setLIntegral_const]
    _ ≤ _ := by gcongr; exact fun w hw => hw.2.1

theorem le_nuV {M : ℝ} (hM : 0 < M) : (volume : Measure ℂ).restrict (range UpperHalfPlane.coe ∩ {w : ℂ | w.im ≤ M}) ≤ ENNReal.ofReal (M ^ 2) • nuV := by
  have hS : MeasurableSet {w : ℂ | w.im ≤ M} := (isClosed_le Complex.continuous_im continuous_const).measurableSet
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul, nuV_apply hA]
  have hc : ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (M ^ 2)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hB : MeasurableSet (range UpperHalfPlane.coe ∩ (A ∩ {w : ℂ | w.im ≤ M})) := measurableSet_rangeC.inter (hA.inter hS)
  calc _ = volume (range UpperHalfPlane.coe ∩ (A ∩ {w : ℂ | w.im ≤ M})) := by congr 1; ext w; simp only [mem_inter_iff]; tauto
    _ = ENNReal.ofReal (M ^ 2) * ∫⁻ w in range UpperHalfPlane.coe ∩ (A ∩ {w : ℂ | w.im ≤ M}), ENNReal.ofReal (M ^ 2)⁻¹ := by
      rw [setLIntegral_const, ← mul_assoc, hc, one_mul]
    _ ≤ ENNReal.ofReal (M ^ 2) * ∫⁻ w in range UpperHalfPlane.coe ∩ (A ∩ {w : ℂ | w.im ≤ M}), ENNReal.ofReal (w.im ^ 2)⁻¹ := by
      refine mul_le_mul_right (setLIntegral_mono' hB fun w hw => ENNReal.ofReal_le_ofReal ?_) _
      obtain ⟨z, rfl⟩ := hw.1
      have hz : 0 < (z : ℂ).im := z.im_pos
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hz.le hw.2.2 2)
    _ ≤ _ := by gcongr; exact inter_subset_left

theorem map_czV : (volN N).map cz = Measure.pi fun _ : Fin N => nuV := by
  have : SigmaFinite ((volume : Measure ℍ).map UpperHalfPlane.coe) := (inferInstance : SigmaFinite nuV)
  exact Measure.pi_map_pi (μ := fun _ : Fin N => (volume : Measure ℍ)) (f := fun _ => UpperHalfPlane.coe) fun _ => measurable_coe.aemeasurable

theorem lintegral_czV {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G) : ∫⁻ z, G (cz z) ∂volN N = ∫⁻ ζ, G ζ ∂(Measure.pi fun _ : Fin N => nuV) := by
  rw [← map_czV, lintegral_map hG continuous_cz.measurable]

/-- **From above.** -/
theorem le_centre {q : Fin N → ℂ} {r : ℝ} (hr : ∀ i, r < (q i).im) {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G) (h0 : ∀ ζ, ζ ∉ Metric.closedBall q r → G ζ = 0) :
    ∫⁻ z, G (cz z) ∂volN N ≤ ENNReal.ofReal (∏ i, (((q i).im - r) ^ 2)⁻¹) * ∫⁻ ζ, G ζ := by
  have : ∀ i, SigmaFinite (ENNReal.ofReal (((q i).im - r) ^ 2)⁻¹ • (volume : Measure ℂ)) := fun i => (inferInstance : SigmaFinite (Real.toNNReal (((q i).im - r) ^ 2)⁻¹ • (volume : Measure ℂ)))
  rw [lintegral_czV hG]
  calc _ = ∫⁻ ζ in univ.pi fun i => {w : ℂ | (q i).im - r ≤ w.im}, G ζ ∂(Measure.pi fun _ : Fin N => nuV) := by
        refine (setLIntegral_eq_of_support_subset fun ζ hζ => ?_).symm
        intro i _
        by_contra hc
        exact hζ (h0 ζ fun h => hc (im_ball h i).1)
    _ = ∫⁻ ζ, G ζ ∂(Measure.pi fun i : Fin N => nuV.restrict {w : ℂ | (q i).im - r ≤ w.im}) := by rw [Measure.restrict_pi_pi]
    _ ≤ ∫⁻ ζ, G ζ ∂(Measure.pi fun i : Fin N => ENNReal.ofReal (((q i).im - r) ^ 2)⁻¹ • (volume : Measure ℂ)) := lintegral_pi_mono' (fun i => nuV_le (sub_pos.2 (hr i))) hG
    _ = _ := by
        rw [pi_smul_family, lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]; rfl

/-- **From below.** -/
theorem centre_le {q : Fin N → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, r < (q i).im) {G : (Fin N → ℂ) → ℝ≥0∞} (hG : Measurable G)
    (h0 : ∀ ζ, ζ ∉ Metric.closedBall q r → G ζ = 0) : ∫⁻ ζ, G ζ ≤ ENNReal.ofReal (∏ i, ((q i).im + r) ^ 2) * ∫⁻ z, G (cz z) ∂volN N := by
  have hq : ∀ i, 0 < (q i).im := fun i => hr0.trans_lt (hr i)
  have : ∀ i, SigmaFinite (ENNReal.ofReal (((q i).im + r) ^ 2) • nuV) := fun i => (inferInstance : SigmaFinite (Real.toNNReal (((q i).im + r) ^ 2) • nuV))
  rw [lintegral_czV hG]
  calc _ = ∫⁻ ζ in univ.pi fun i => range UpperHalfPlane.coe ∩ {w : ℂ | w.im ≤ (q i).im + r}, G ζ := by
        refine (setLIntegral_eq_of_support_subset fun ζ hζ => ?_).symm
        intro i _
        have hb : ζ ∈ Metric.closedBall q r := by by_contra hc; exact hζ (h0 ζ hc)
        exact ⟨⟨⟨ζ i, by linarith [(im_ball hb i).1, hr i]⟩, rfl⟩, (im_ball hb i).2⟩
    _ = ∫⁻ ζ, G ζ ∂(Measure.pi fun i : Fin N => (volume : Measure ℂ).restrict (range UpperHalfPlane.coe ∩ {w : ℂ | w.im ≤ (q i).im + r})) := by
        rw [← Measure.restrict_pi_pi]; rfl
    _ ≤ ∫⁻ ζ, G ζ ∂(Measure.pi fun i : Fin N => ENNReal.ofReal (((q i).im + r) ^ 2) • nuV) := lintegral_pi_mono' (fun i => le_nuV (by linarith [hq i])) hG
    _ = _ := by
        rw [pi_smul_family, lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]

/-- **The two factors differ by at most `e`** when `8 N r` is at most the least height. -/
theorem ratio_le {h : ℝ} (hh : 0 < h) {q : Fin N → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hrN : 8 * N * r ≤ h) (hr1 : r ≤ h / 2) (hq : ∀ i, h ≤ (q i).im) :
    (∏ i, (((q i).im - r) ^ 2)⁻¹) * ∏ i, ((q i).im + r) ^ 2 ≤ Real.exp 1 := by
  rw [← Finset.prod_mul_distrib]
  have h1 : ∀ i, (((q i).im - r) ^ 2)⁻¹ * ((q i).im + r) ^ 2 ≤ Real.exp (8 * r / h) := fun i => by
    have hy := hq i
    have h2 : 0 < (q i).im - r := by linarith
    have h3 : ((q i).im + r) / ((q i).im - r) ≤ Real.exp (4 * r / h) := by
      rw [div_le_iff₀ h2]
      have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4 * r / h)) h2.le
      have h5 : 2 * r ≤ 4 * r / h * ((q i).im - r) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hh]
        nlinarith [mul_nonneg hr0 (show 0 ≤ (q i).im - r - h / 2 by linarith)]
      linarith
    calc _ = (((q i).im + r) / ((q i).im - r)) ^ 2 := by rw [div_pow, inv_mul_eq_div]
      _ ≤ Real.exp (4 * r / h) ^ 2 := pow_le_pow_left₀ (div_nonneg (by linarith) h2.le) h3 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc _ ≤ ∏ _i : Fin N, Real.exp (8 * r / h) := Finset.prod_le_prod (fun i _ => by positivity) fun i _ => h1 i
    _ = Real.exp (N * (8 * r / h)) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.2 (by rw [← mul_div_assoc, div_le_one hh]; linarith)

/-! ## 2. The packet and its error -/

/-- The size of a function of the configurations: the integral of its square over all of them. -/
def size (F : (Fin N → ℍ) → ℂ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂volN N

/-- The packet from below: half of its Gaussian. -/
theorem packet_ge {h : ℝ} (hh : 0 < h) (hχ : Cut r B χ) (hr : 0 < r) (hN : 1 ≤ N) (hħ : 0 < ħ) {u : Data N} (hS : u.1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j) (hin : ∀ i, h ≤ (u.2.2.2.2 i).im) (hrN : 8 * N * r ≤ h)
    (hħr : 8 * Real.exp 1 * ((N : ℝ) + 1) * ħ ≤ c * r ^ 2) :
    ENNReal.ofReal (Real.exp (-2 * u.2.1.im)) * gI (qF u.2.2.2.1) (1 / ħ) ≤ 2 * (ENNReal.ofReal (∏ i, ((u.2.2.2.2 i).im + r) ^ 2) * size fun z => pkF ħ χ u (cz z)) := by
  set q := u.2.2.2.2 with hq
  have hQ := isForm2_qF hc hpos
  have hκ : 0 < 1 / ħ := by positivity
  have h1 := ball_ge hQ hN hκ (ρ := r / 2) (by positivity) (by
    rw [div_le_div_iff₀ (by positivity) hħ]; nlinarith)
  set G : (Fin N → ℂ) → ℝ≥0∞ := (Metric.closedBall q (r / 2)).indicator fun ζ => ENNReal.ofReal (Real.exp (-2 * u.2.1.im) * Real.exp (-(1 / ħ) * qF u.2.2.2.1 (ζ - q))) with hG
  have hB : MeasurableSet (Metric.closedBall q (r / 2)) := Metric.isClosed_closedBall.measurableSet
  have hcQ := hQ.cont
  have hGm : Measurable G := Measurable.indicator (by fun_prop) hB
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hrh : r ≤ h / 8 := by nlinarith
  have h2 := centre_le (q := q) (r := r) hr.le (fun i => by have := hin i; linarith) hGm fun ζ hζ => by
    rw [hG, indicator_of_notMem]; exact fun h => hζ (Metric.closedBall_subset_closedBall (by linarith) h)
  have h3 : ∫⁻ z, G (cz z) ∂volN N ≤ size fun z => pkF ħ χ u (cz z) := by
    refine lintegral_mono fun z => ?_
    by_cases hb : cz z ∈ Metric.closedBall q (r / 2)
    · rw [hG, indicator_of_mem hb]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      beta_reduce
      rw [Metric.mem_closedBall, dist_eq_norm] at hb
      rw [pkF, pk, norm_mul, hχ.one _ hb, Complex.ofReal_one, norm_one, one_mul, normSq_expPhs hS]
    · rw [hG, indicator_of_notMem hb]; exact bot_le
  have h4 : ∫⁻ ζ, G ζ = ENNReal.ofReal (Real.exp (-2 * u.2.1.im)) * ∫⁻ ξ in Metric.closedBall (0 : Fin N → ℂ) (r / 2), ENNReal.ofReal (Real.exp (-(1 / ħ) * qF u.2.2.2.1 ξ)) := by
    have e : G = fun ζ => (Metric.closedBall (0 : Fin N → ℂ) (r / 2)).indicator (fun ξ => ENNReal.ofReal (Real.exp (-2 * u.2.1.im) * Real.exp (-(1 / ħ) * qF u.2.2.2.1 ξ))) (ζ - q) := funext fun ζ => by
      have hiff : ζ ∈ Metric.closedBall q (r / 2) ↔ ζ - q ∈ Metric.closedBall (0 : Fin N → ℂ) (r / 2) := by rw [Metric.mem_closedBall, dist_eq_norm, mem_closedBall_zero_iff]
      by_cases h : ζ ∈ Metric.closedBall q (r / 2)
      · rw [hG, indicator_of_mem h, indicator_of_mem (hiff.1 h)]
      · rw [hG, indicator_of_notMem h, indicator_of_notMem fun h' => h (hiff.2 h')]
    rw [e, lintegral_shift, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    simp only [ENNReal.ofReal_mul (Real.exp_pos (-2 * u.2.1.im)).le]
    exact lintegral_const_mul _ (by fun_prop)
  calc _ ≤ ENNReal.ofReal (Real.exp (-2 * u.2.1.im)) * (2 * ∫⁻ ξ in Metric.closedBall (0 : Fin N → ℂ) (r / 2), ENNReal.ofReal (Real.exp (-(1 / ħ) * qF u.2.2.2.1 ξ))) := mul_le_mul_right h1 _
    _ = 2 * ∫⁻ ζ, G ζ := by rw [h4]; ring
    _ ≤ _ := mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _

/-- **The error is small compared with the packet**, with powers of the number of points only. -/
theorem err_rel {h : ℝ} (hh : 0 < h) (hχ : Cut r B χ) (hr : 0 < r) (hN : 1 ≤ N) (hħ : 0 < ħ) {u : Data N} (hS : u.1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j) (hin : ∀ i, h ≤ (u.2.2.2.2 i).im) (hrN : 8 * N * r ≤ h)
    (hħr : 8 * Real.exp 1 * ((N : ℝ) + 1) * ħ ≤ c * r ^ 2) {K : ℝ} (hK : 0 ≤ K) (R : (Fin N → ℍ) → ℂ)
    (hR : ∀ z, ‖R z‖ ≤ if ‖cz z - u.2.2.2.2‖ ≤ r then K / ħ * (‖cz z - u.2.2.2.2‖ ^ 3 + ħ * ‖cz z - u.2.2.2.2‖) *
      ‖Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 (cz z - u.2.2.2.2))‖ else 0) :
    size R ≤ ENNReal.ofReal (4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (6 * ((N : ℝ) + 1) ^ 3 / c ^ 3 + ((N : ℝ) + 1) / c)) * size fun z => pkF ħ χ u (cz z) := by
  set q := u.2.2.2.2 with hq
  set M := u.2.2.2.1 with hM
  have hQ := isForm2_qF hc hpos
  have hcQ := hQ.cont
  have hκ : 0 < 1 / ħ := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr8 : r ≤ h / 2 := by nlinarith
  set E0 := Real.exp (-2 * u.2.1.im) with hE0
  have hE00 : 0 < E0 := Real.exp_pos _
  -- the majorant
  set G : (Fin N → ℂ) → ℝ≥0∞ := (Metric.closedBall q r).indicator fun ζ => ENNReal.ofReal ((K / ħ * (‖ζ - q‖ ^ 3 + ħ * ‖ζ - q‖)) ^ 2 * (E0 * Real.exp (-(1 / ħ) * qF M (ζ - q)))) with hG
  have hB : MeasurableSet (Metric.closedBall q r) := Metric.isClosed_closedBall.measurableSet
  have hGm : Measurable G := Measurable.indicator (by fun_prop) hB
  have h1 : size R ≤ ∫⁻ z, G (cz z) ∂volN N := by
    refine lintegral_mono fun z => ?_
    have hz := hR z
    by_cases hb : ‖cz z - q‖ ≤ r
    · rw [if_pos hb] at hz
      have hm : cz z ∈ Metric.closedBall q r := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hb
      rw [hG, indicator_of_mem hm]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (le_of_eq ?_))
      rw [mul_pow, normSq_expPhs hS]
    · rw [if_neg hb] at hz
      have : R z = 0 := norm_le_zero_iff.1 hz
      rw [this]; simp
  have h2 := le_centre (q := q) (r := r) (fun i => by have := hin i; change r < (u.2.2.2.2 i).im; linarith) hGm fun ζ hζ => by rw [hG, indicator_of_notMem hζ]
  have hc3 : ∀ ξ, ‖ξ‖ ^ 2 ≤ qF M ξ / c := fun ξ => by rw [le_div_iff₀ hc, mul_comm]; exact hQ.ge ξ
  set Fm : (Fin N → ℂ) → ℝ≥0∞ := fun ξ => ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 / c ^ 3 * (qF M ξ ^ 3 * Real.exp (-(1 / ħ) * qF M ξ))) +
            ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 * ħ ^ 2 / c * (qF M ξ ^ 1 * Real.exp (-(1 / ħ) * qF M ξ))) with hFm
  have h3 : ∫⁻ ζ, G ζ ≤ ENNReal.ofReal (2 * Real.exp 1 * K ^ 2 * ħ * (6 * ((N : ℝ) + 1) ^ 3 / c ^ 3 + ((N : ℝ) + 1) / c) * E0) * gI (qF M) (1 / ħ) := by
    calc _ ≤ ∫⁻ ζ, Fm (ζ - q) := by
          refine lintegral_mono fun ζ => (indicator_le_self' (fun _ _ => bot_le) ζ).trans ?_
          have hQ0 := hQ.nonneg (ζ - q)
          simp only [hFm]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          set x := ‖ζ - q‖ with hx
          have hx0 : 0 ≤ x := norm_nonneg _
          set Q := qF M (ζ - q) with hQdef
          have a1 : x ^ 2 ≤ Q / c := hc3 _
          have a2 : (x ^ 2) ^ 3 ≤ (Q / c) ^ 3 := pow_le_pow_left₀ (by positivity) a1 3
          have a3 : (x ^ 3 + ħ * x) ^ 2 ≤ 2 * ((Q / c) ^ 3 + ħ ^ 2 * (Q / c)) := by
            have : (x ^ 3 + ħ * x) ^ 2 ≤ 2 * ((x ^ 2) ^ 3 + ħ ^ 2 * x ^ 2) := by nlinarith [sq_nonneg (x ^ 3 - ħ * x)]
            refine this.trans ?_
            have := mul_le_mul_of_nonneg_left a1 (sq_nonneg ħ)
            linarith
          calc _ = (K / ħ) ^ 2 * (E0 * Real.exp (-(1 / ħ) * Q)) * (x ^ 3 + ħ * x) ^ 2 := by ring
            _ ≤ (K / ħ) ^ 2 * (E0 * Real.exp (-(1 / ħ) * Q)) * (2 * ((Q / c) ^ 3 + ħ ^ 2 * (Q / c))) := mul_le_mul_of_nonneg_left a3 (by positivity)
            _ = _ := by rw [pow_one, div_pow]; ring
      _ = ∫⁻ ξ, Fm ξ := lintegral_shift Fm q
      _ = ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 / c ^ 3) * (∫⁻ ξ, ENNReal.ofReal (qF M ξ ^ 3 * Real.exp (-(1 / ħ) * qF M ξ))) +
            ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 * ħ ^ 2 / c) * ∫⁻ ξ, ENNReal.ofReal (qF M ξ ^ 1 * Real.exp (-(1 / ħ) * qF M ξ)) := by
          simp only [hFm]
          rw [lintegral_add_left (by fun_prop)]
          congr 1
          · simp only [ENNReal.ofReal_mul (show 0 ≤ 2 * (K / ħ) ^ 2 * E0 / c ^ 3 by positivity)]
            exact lintegral_const_mul _ (by fun_prop)
          · simp only [ENNReal.ofReal_mul (show 0 ≤ 2 * (K / ħ) ^ 2 * E0 * ħ ^ 2 / c by positivity)]
            exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 / c ^ 3) * (ENNReal.ofReal (Real.exp 1 * (3 : ℕ).factorial * (((N : ℝ) + 1) / (1 / ħ)) ^ 3) * gI (qF M) (1 / ħ)) +
            ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 * ħ ^ 2 / c) * (ENNReal.ofReal (Real.exp 1 * (1 : ℕ).factorial * (((N : ℝ) + 1) / (1 / ħ)) ^ 1) * gI (qF M) (1 / ħ)) :=
          add_le_add (mul_le_mul_right (moment_le hQ hN hκ 3) _) (mul_le_mul_right (moment_le hQ hN hκ 1) _)
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          rw [show (3 : ℕ).factorial = 6 by rfl, Nat.factorial_one, pow_one]
          push_cast
          field_simp
  have h4 := packet_ge hh hχ hr hN hħ hS hc hpos hin hrN hħr
  rw [← hq, ← hM, ← hE0] at h4
  -- together
  set P1 := ∏ i, (((q i).im - r) ^ 2)⁻¹ with hP1
  set P2 := ∏ i, ((q i).im + r) ^ 2 with hP2
  have hP10 : 0 ≤ P1 := Finset.prod_nonneg fun i _ => by positivity
  have hP20 : 0 ≤ P2 := Finset.prod_nonneg fun i _ => by positivity
  have h5 : P1 * P2 ≤ Real.exp 1 := ratio_le hh hr.le hrN hr8 hin
  set A := 2 * Real.exp 1 * K ^ 2 * ħ * (6 * ((N : ℝ) + 1) ^ 3 / c ^ 3 + ((N : ℝ) + 1) / c) with hA
  have hA0 : 0 ≤ A := by positivity
  calc _ ≤ ENNReal.ofReal P1 * (ENNReal.ofReal (A * E0) * gI (qF M) (1 / ħ)) := h1.trans (h2.trans (mul_le_mul_right h3 _))
    _ = ENNReal.ofReal P1 * ENNReal.ofReal A * (ENNReal.ofReal E0 * gI (qF M) (1 / ħ)) := by rw [ENNReal.ofReal_mul hA0]; ring
    _ ≤ ENNReal.ofReal P1 * ENNReal.ofReal A * (2 * (ENNReal.ofReal P2 * size fun z => pkF ħ χ u (cz z))) := mul_le_mul_right h4 _
    _ = ENNReal.ofReal ((P1 * P2) * (2 * A)) * size fun z => pkF ħ χ u (cz z) := by
        have key : ENNReal.ofReal ((P1 * P2) * (2 * A)) = ENNReal.ofReal P1 * ENNReal.ofReal P2 * (2 * ENNReal.ofReal A) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hP10 hP20), ENNReal.ofReal_mul hP10, ENNReal.ofReal_mul two_pos.le, show ENNReal.ofReal 2 = 2 by simp]
        rw [key]; ring
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        calc _ ≤ Real.exp 1 * (2 * A) := mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = _ := by rw [hA]; ring

end RH.GravityLaw.UnfoldedLimit

#print axioms RH.GravityLaw.UnfoldedLimit.packet_ge
#print axioms RH.GravityLaw.UnfoldedLimit.err_rel
