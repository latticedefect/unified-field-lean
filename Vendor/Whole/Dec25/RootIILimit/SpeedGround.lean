import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Bumps
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.GroundOne

/-!
# The lowest energy of `N` coupled points grows at most like the root of the coupling

* **`lamN_le_sqrt`**: `λ_0(ε) ≤ K N √(1 + ε)`, one `K` for every number of points `N`, every coupling `ε ≥ 0` and every wave system. The tree had `λ_0(ε) ≤ (1 + ε/π²) λ_0(0)`
  (`lamN_bounds`), linear in `ε`. The power `½` is the zero-point energy of a harmonic coupling, and it is what makes the bound useful where the coupling is large.
* `exists_one`: for every small `w` a function of one point supported within `2w` of `¼ + 2i`, with gradient at most `K/w` times it in the mean of the squares.
* The trial state is the product of these functions, the same at every point, with `w` of the size `ε^{−1/4}`: neighbouring points are within `4w` of each other.

Used by name: `rayleigh` (`ManyPoints/GroundOne.lean`), `isCore_of_compact`, `tc` (`Bumps.lean`), `prodVec`, `norm_prodVec`, `prodVec_ae_of` (`Product.lean`), `energyN`,
`re_inner_formM` (`Coupled.lean`), `lintegral_tile` (`BilliardBound/Gradient.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace ENNReal ComplexConjugate

/-! ## 1. A small box of the table -/

/-- The box of half side `r` around `¼ + 2i`. -/
def bx (r : ℝ) : Set (ℝ × ℝ) := Ioo (1 / 4 - r) (1 / 4 + r) ×ˢ Ioo (2 - r) (2 + r)

theorem mem_bx {r : ℝ} {p : ℝ × ℝ} : p ∈ bx r ↔ (1 / 4 - r < p.1 ∧ p.1 < 1 / 4 + r) ∧ 2 - r < p.2 ∧ p.2 < 2 + r := Iff.rfl

theorem measurableSet_bx (r : ℝ) : MeasurableSet (bx r) := measurableSet_Ioo.prod measurableSet_Ioo

theorem volume_bx {r : ℝ} (hr : 0 ≤ r) : volume (bx r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [bx, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem bx_subset {r : ℝ} (hr : r ≤ 1 / 8) : bx r ⊆ table := fun p hp => by
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  nlinarith [sq_nonneg p.1]

/-- The points of the box in the upper half plane. -/
def bh (r : ℝ) : Set ℍ := {z | (z.re, z.im) ∈ bx r}

theorem measurableSet_bh (r : ℝ) : MeasurableSet (bh r) := (continuous_re.prodMk continuous_im).measurable (measurableSet_bx r)

theorem muT_bh (r : ℝ) : muT (bh r) = ∫⁻ p in table, ENNReal.ofReal (p.2 ^ 2)⁻¹ * (bx r).indicator 1 p := by
  have h1 : muT (bh r) = ∫⁻ z : ℍ in tile, (fun ζ : ℂ => (bx r).indicator (1 : ℝ × ℝ → ℝ≥0∞) (ζ.re, ζ.im)) z := by
    rw [← lintegral_indicator_one (measurableSet_bh r)]
    exact lintegral_congr fun z => rfl
  rw [h1, lintegral_tile (G := fun ζ : ℂ => (bx r).indicator (1 : ℝ × ℝ → ℝ≥0∞) (ζ.re, ζ.im))]
  · refine lintegral_congr fun p => ?_
    simp
  · exact (measurable_one.indicator (measurableSet_bx r)).comp (continuous_re.prodMk continuous_im).measurable

theorem muT_le {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 1 / 8) : muT (bh r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  rw [muT_bh, ← volume_bx h0, ← lintegral_indicator_one (measurableSet_bx r)]
  refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun p => ?_)
  by_cases hp : p ∈ bx r
  · rw [indicator_of_mem hp, Pi.one_apply, mul_one, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ?_)
    have := hp.2.1
    nlinarith
  · rw [indicator_of_notMem hp, mul_zero]

theorem le_muT {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 1 / 8) : ENNReal.ofReal (4 / 9 * r ^ 2) ≤ muT (bh r) := by
  have h1 : ENNReal.ofReal (4 / 9 * r ^ 2) = ∫⁻ p in table, ENNReal.ofReal (1 / 9) * (bx r).indicator 1 p := by
    rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_bx r)), lintegral_indicator_one (measurableSet_bx r),
      Measure.restrict_apply (measurableSet_bx r), inter_eq_self_of_subset_left (bx_subset hr), volume_bx h0, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [h1, muT_bh]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ bx r
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [one_div]
    have a := hp.2.1
    have b := hp.2.2
    refine inv_anti₀ (by nlinarith) (by nlinarith)
  · rw [indicator_of_notMem hp, mul_zero, mul_zero]

/-! ## 2. One point -/

/-- The centre `¼ + 2i`. -/
def ctr : ℂ := ⟨1 / 4, 2⟩

theorem near_ctr {ζ : ℂ} {r : ℝ} (h : ‖ζ - ctr‖ ≤ r) : |ζ.re - 1 / 4| ≤ r ∧ |ζ.im - 2| ≤ r :=
  ⟨(Complex.abs_re_le_norm (ζ - ctr)).trans h, (Complex.abs_im_le_norm (ζ - ctr)).trans h⟩

/-- **A function of one point at the scale `w`.** -/
theorem exists_one : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℝ, 0 < w → w ≤ 1 / 24 → ∃ (φ : ℂ → ℂ) (f fx fy : H), ContDiff ℝ 2 φ ∧ (∀ ζ, φ ζ ≠ 0 → ‖ζ - ctr‖ ≤ 2 * w) ∧
    (f : ℍ → ℂ) =ᵐ[muT] (fun z => φ z) ∧ (fx : ℍ → ℂ) =ᵐ[muT] (fun z => (z.im : ℂ) * px φ (z.re, z.im)) ∧
    (fy : ℍ → ℂ) =ᵐ[muT] (fun z => (z.im : ℂ) * py φ (z.re, z.im)) ∧ 0 < ‖f‖ ∧ ‖fx‖ ^ 2 ≤ K / w ^ 2 * ‖f‖ ^ 2 ∧ ‖fy‖ ^ 2 ≤ K / w ^ 2 * ‖f‖ ^ 2 := by
  let β : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have cβ : ContDiff ℝ 2 β := β.contDiff
  obtain ⟨C, hC⟩ := (β.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (cβ.continuous_fderiv (by norm_num))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨2916 * C ^ 2, by positivity, fun w hw hw2 => ?_⟩
  set φ : ℂ → ℂ := fun ζ => ((β (w⁻¹ • (ζ - ctr)) : ℝ) : ℂ) with hφ
  have cφ : ContDiff ℝ 2 φ := Complex.ofRealCLM.contDiff.comp (cβ.comp ((contDiff_id.sub contDiff_const).const_smul w⁻¹))
  have c1 : ContDiffOn ℝ 1 φ upper := (cφ.of_le (by norm_num)).contDiffOn
  have hs : ∀ ζ, φ ζ ≠ 0 → ‖ζ - ctr‖ ≤ 2 * w := fun ζ h => by
    have h1 : w⁻¹ • (ζ - ctr) ∈ Function.support β := fun h0 => h (by simp only [hφ, h0, Complex.ofReal_zero])
    rw [β.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hw.le, inv_mul_lt_iff₀ hw] at h1
    have h1 : ‖ζ - ctr‖ < w * 2 := h1
    linarith
  have hd : ∀ ζ v, ‖v‖ = 1 → ‖fderiv ℝ φ ζ v‖ ≤ C / w := fun ζ v hv => by
    have h1 : HasFDerivAt (fun ζ : ℂ => w⁻¹ • (ζ - ctr)) (w⁻¹ • ContinuousLinearMap.id ℝ ℂ) ζ := ((hasFDerivAt_id ζ).sub_const ctr).const_smul w⁻¹
    have h2 : HasFDerivAt β (fderiv ℝ β (w⁻¹ • (ζ - ctr))) (w⁻¹ • (ζ - ctr)) := (cβ.differentiable (by norm_num) _).hasFDerivAt
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp ζ (h2.comp ζ h1)
    have h4 : fderiv ℝ φ ζ = _ := h3.fderiv
    rw [h4]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.norm_real]
    refine ((fderiv ℝ β _).le_opNorm _).trans ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hw.le, hv, mul_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  have hz : ∀ ζ v, ¬ ‖ζ - ctr‖ ≤ 2 * w → fderiv ℝ φ ζ v = 0 := fun ζ v h => by
    have h1 : tsupport φ ⊆ {ζ | ‖ζ - ctr‖ ≤ 2 * w} :=
      closure_minimal (fun ζ h => hs ζ h) (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    have h2 : fderiv ℝ φ ζ = 0 := by
      by_contra hc
      exact h (h1 (support_fderiv_subset ℝ hc))
    rw [h2]; rfl
  -- membership in the box
  have hbox : ∀ z : ℍ, ‖(z : ℂ) - ctr‖ ≤ 2 * w → z ∈ bh (3 * w) := fun z h => by
    obtain ⟨a, b⟩ := near_ctr h
    rw [abs_le] at a b
    have a1 : (z : ℂ).re = z.re := rfl
    have b1 : (z : ℂ).im = z.im := rfl
    rw [a1] at a
    rw [b1] at b
    exact ⟨⟨by show 1 / 4 - 3 * w < z.re; linarith, by show z.re < 1 / 4 + 3 * w; linarith⟩, by show 2 - 3 * w < z.im; linarith,
      by show z.im < 2 + 3 * w; linarith⟩
  -- the gradient
  have grad : ∀ (D : ℂ → ℂ) (v : ℂ), ‖v‖ = 1 → (∀ z : ℍ, D z = (z.im : ℂ) * fderiv ℝ φ z v) → ∃ g : H, (g : ℍ → ℂ) =ᵐ[muT] (fun z => D z) ∧
      ‖g‖ ^ 2 ≤ 324 * C ^ 2 := fun D v hv hD => by
    have hc : Continuous fun z : ℍ => D z := by
      rw [show (fun z : ℍ => D z) = fun z : ℍ => (z.im : ℂ) * fderiv ℝ φ z v from funext hD]
      exact (Complex.continuous_ofReal.comp continuous_im).mul
        (((cφ.continuous_fderiv (by norm_num)).comp continuous_coe).clm_apply continuous_const)
    have hb : ∀ z : ℍ, ‖D z‖ₑ ^ 2 ≤ (bh (3 * w)).indicator (fun _ => ENNReal.ofReal ((3 * (C / w)) ^ 2)) z := fun z => by
      by_cases h : ‖(z : ℂ) - ctr‖ ≤ 2 * w
      · have h1 := hbox z h
        rw [indicator_of_mem h1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        rw [hD, norm_mul, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le]
        have h2 : z.im < 2 + 3 * w := h1.2.2
        exact mul_le_mul (by linarith) (hd _ v hv) (norm_nonneg _) (by norm_num)
      · rw [hD, hz _ v h]; simp
    have hle : ∫⁻ z, ‖D z‖ₑ ^ 2 ∂muT ≤ ENNReal.ofReal (324 * C ^ 2) := by
      refine (lintegral_mono hb).trans ?_
      rw [lintegral_indicator_const (measurableSet_bh _)]
      refine (mul_le_mul_right (muT_le (by positivity) (by linarith)) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp
      ring
    have hm : MemLp (fun z : ℍ => D z) 2 muT := by
      refine ⟨hc.aestronglyMeasurable, lt_top_iff_ne_top.2 fun htop => ?_⟩
      have e := eLpNorm_sq (fun z : ℍ => D z) muT
      rw [htop, ENNReal.top_pow two_ne_zero] at e
      rw [← e] at hle
      exact absurd (top_le_iff.1 hle) ENNReal.ofReal_ne_top
    refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
    have h1 : ‖hm.toLp _‖ₑ ^ 2 ≤ ENNReal.ofReal (324 * C ^ 2) := by rw [Lp.enorm_toLp, eLpNorm_sq]; exact hle
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  -- the function
  have hm : MemLp (fun z : ℍ => φ z) 2 muT := by
    refine MemLp.of_bound (cφ.continuous.comp continuous_coe).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    show ‖((β (w⁻¹ • ((z : ℂ) - ctr)) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg β.nonneg]
    exact β.le_one
  have hlow : w ^ 2 / 9 ≤ ‖hm.toLp _‖ ^ 2 := by
    have h1 : ENNReal.ofReal (w ^ 2 / 9) ≤ ‖hm.toLp _‖ₑ ^ 2 := by
      rw [Lp.enorm_toLp, eLpNorm_sq]
      calc ENNReal.ofReal (w ^ 2 / 9) = ENNReal.ofReal (4 / 9 * (w / 2) ^ 2) := by congr 1; ring
        _ ≤ muT (bh (w / 2)) := le_muT (by positivity) (by linarith)
        _ = ∫⁻ z, (bh (w / 2)).indicator 1 z ∂muT := (lintegral_indicator_one (measurableSet_bh _)).symm
        _ ≤ _ := lintegral_mono fun z => by
          by_cases h : z ∈ bh (w / 2)
          · obtain ⟨⟨a, b⟩, c, d⟩ := h
            have a : 1 / 4 - w / 2 < z.re := a
            have b : z.re < 1 / 4 + w / 2 := b
            have c : 2 - w / 2 < z.im := c
            have d : z.im < 2 + w / 2 := d
            have h1 : ‖(z : ℂ) - ctr‖ ≤ w := by
              refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
              have k1 : |((z : ℂ) - ctr).re| ≤ w / 2 := by
                show |z.re - 1 / 4| ≤ w / 2
                rw [abs_le]; constructor <;> linarith
              have k2 : |((z : ℂ) - ctr).im| ≤ w / 2 := by
                show |z.im - 2| ≤ w / 2
                rw [abs_le]; constructor <;> linarith
              linarith
            have h2 : φ z = 1 := by
              have h3 : β (w⁻¹ • ((z : ℂ) - ctr)) = 1 := β.one_of_mem_closedBall (by
                rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hw.le]
                show _ ≤ (1 : ℝ)
                rw [inv_mul_le_iff₀ hw, mul_one]; exact h1)
              show ((β (w⁻¹ • ((z : ℂ) - ctr)) : ℝ) : ℂ) = 1
              rw [h3, Complex.ofReal_one]
            rw [h2]
            refine (indicator_le_self' (fun _ _ => zero_le) z).trans ?_
            simp
          · rw [indicator_of_notMem h]; exact zero_le
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hpos : 0 < ‖hm.toLp _‖ := by
    rcases (norm_nonneg (hm.toLp _)).eq_or_lt with h | h
    · rw [← h] at hlow
      have : 0 < w ^ 2 / 9 := by positivity
      norm_num at hlow
      linarith
    · exact h
  have hfin : ∀ a : ℝ, a ≤ 324 * C ^ 2 → a ≤ 2916 * C ^ 2 / w ^ 2 * ‖hm.toLp _‖ ^ 2 := fun a ha => by
    refine ha.trans ?_
    calc 324 * C ^ 2 = 2916 * C ^ 2 / w ^ 2 * (w ^ 2 / 9) := by field_simp; ring
      _ ≤ _ := by gcongr
  obtain ⟨fx, x1, x2⟩ := grad (fun ζ => (ζ.im : ℂ) * px φ (ζ.re, ζ.im)) 1 (by simp) fun z => by
    show ((z : ℂ).im : ℂ) * px φ ((z : ℂ).re, (z : ℂ).im) = _
    rw [px_eq c1 z.im_pos, Complex.re_add_im]; rfl
  obtain ⟨fy, y1, y2⟩ := grad (fun ζ => (ζ.im : ℂ) * py φ (ζ.re, ζ.im)) Complex.I (by simp) fun z => by
    show ((z : ℂ).im : ℂ) * py φ ((z : ℂ).re, (z : ℂ).im) = _
    rw [py_eq c1 z.im_pos, Complex.re_add_im]; rfl
  exact ⟨φ, hm.toLp _, fx, fy, cφ, hs, hm.coeFn_toLp, x1, y1, hpos, hfin _ x2, hfin _ y2⟩

/-! ## 3. The product -/

theorem integral_norm_sq {N : ℕ} (u : HN N) : ∫ z, ‖u z‖ ^ 2 ∂muN N = ‖u‖ ^ 2 := by
  have h1 : ⟪u, u⟫_ℂ = ((∫ z, ‖u z‖ ^ 2 ∂muN N : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [← h2, h1, Complex.ofReal_re]

/-- **A trial state at the scale `w`**: its energy at every coupling. -/
theorem exists_trial : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℝ, 0 < w → w ≤ 1 / 24 → ∀ N : ℕ, ∃ u : QN N, 0 < ‖embN N u‖ ∧
    ∀ ε : ℝ, 0 ≤ ε → energyN N ε u ≤ N * (2 * (K / w ^ 2) + ε * (16 * w ^ 2)) * ‖embN N u‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_one
  refine ⟨K, hK0, fun w hw hw2 N => ?_⟩
  obtain ⟨φ, f, fx, fy, cφ, hs, ef, ex, ey, hf, hx, hy⟩ := hK w hw hw2
  set F : (Fin N → ℂ) → ℂ := fun ζ => ∏ i, φ (ζ i) with hF
  have cF : ContDiff ℝ 2 F := contDiff_prod fun i _ => cφ.comp (contDiff_apply ℝ ℂ i)
  have hsup : tsupport F ⊆ Set.pi univ fun _ : Fin N => Metric.closedBall ctr (2 * w) := by
    refine closure_minimal (fun ζ h i _ => ?_) (isClosed_set_pi fun _ _ => Metric.isClosed_closedBall)
    rw [mem_closedBall_iff_norm]
    exact hs _ (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i))
  have hcK : IsCompact (Set.pi univ fun _ : Fin N => Metric.closedBall ctr (2 * w)) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcomp : HasCompactSupport F := hcK.of_isClosed_subset (isClosed_tsupport F) hsup
  have htc : tsupport F ⊆ tc N := fun ζ h i => by
    have h1 := hsup h i (mem_univ i)
    rw [mem_closedBall_iff_norm] at h1
    obtain ⟨a, b⟩ := near_ctr h1
    rw [abs_le] at a b
    refine ⟨by linarith, by linarith, ?_, by linarith⟩
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg (ζ i).re]
  set G : Core N := ⟨F, isCore_of_compact cF hcomp htc⟩ with hG
  have e0 : cv none G = prodVec fun _ : Fin N => f := Lp.ext ((cv_ae none G).trans (prodVec_ae_of _ fun _ => ef).symm)
  have hsl : ∀ (z : Fin N → ℍ) i, sl F (cz z) i = fun ζ => (∏ k ∈ Finset.univ.erase i, φ (z k)) * φ ζ := fun z i => by
    funext ζ
    rw [sl, hF]
    beta_reduce
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]; rfl
  -- one component of the gradient
  have hcomp1 : ∀ (i : Fin N) (b : Bool) (g : H) (d : ℍ → ℂ), (g : ℍ → ℂ) =ᵐ[muT] d →
      (∀ z, comp F (some (i, b)) z = (∏ k ∈ Finset.univ.erase i, φ (z k)) * d (z i)) → ‖g‖ ^ 2 ≤ K / w ^ 2 * ‖f‖ ^ 2 →
      ‖cv (some (i, b)) G‖ ^ 2 ≤ K / w ^ 2 * ‖cv none G‖ ^ 2 := fun i b g d hg hd hn => by
    have e1 : cv (some (i, b)) G = prodVec (Function.update (fun _ : Fin N => f) i g) := by
      refine Lp.ext ((cv_ae _ G).trans ?_)
      have h1 := prodVec_ae_of (Function.update (fun _ : Fin N => f) i g) (F := Function.update (fun (_ : Fin N) (z : ℍ) => φ z) i d) fun k => by
        by_cases hk : k = i
        · subst hk; rw [Function.update_self, Function.update_self]; exact hg
        · rw [Function.update_of_ne hk, Function.update_of_ne hk]; exact ef
      refine EventuallyEq.trans (ae_of_all _ fun z => ?_) h1.symm
      show comp F (some (i, b)) z = _
      rw [hd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have n1 : ‖cv (some (i, b)) G‖ = ‖g‖ * ∏ _k ∈ Finset.univ.erase i, ‖f‖ := by
      rw [e1, norm_prodVec, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have n0 : ‖cv none G‖ = ‖f‖ * ∏ _k ∈ Finset.univ.erase i, ‖f‖ := by
      rw [e0, norm_prodVec, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [n1, n0, mul_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have he : embN N (toQ G) = cv none G := rfl
  refine ⟨toQ G, ?_, fun ε hε => ?_⟩
  · rw [he, e0, norm_prodVec]
    exact Finset.prod_pos fun _ _ => hf
  · have h1 : ∑ i, (‖(toQ G : GS N) (some (i, true))‖ ^ 2 + ‖(toQ G : GS N) (some (i, false))‖ ^ 2) ≤ N * (2 * (K / w ^ 2)) * ‖embN N (toQ G)‖ ^ 2 := by
      have h2 : ∀ i ∈ (Finset.univ : Finset (Fin N)), ‖(toQ G : GS N) (some (i, true))‖ ^ 2 + ‖(toQ G : GS N) (some (i, false))‖ ^ 2 ≤
          2 * (K / w ^ 2) * ‖embN N (toQ G)‖ ^ 2 := fun i _ => by
        rw [toQ_apply, toQ_apply, he]
        have a := hcomp1 i true fx _ ex (fun z => by
          show Dx i F z = _
          rw [Dx, hsl]; simp only [px, deriv_const_mul_field]; ring) hx
        have b := hcomp1 i false fy _ ey (fun z => by
          show Dy i F z = _
          rw [Dy, hsl]; simp only [py, deriv_const_mul_field]; ring) hy
        linarith
      refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h3 : ∫ z, coupling z * ‖embN N (toQ G) z‖ ^ 2 ∂muN N ≤ N * (16 * w ^ 2) * ‖embN N (toQ G)‖ ^ 2 := by
      rw [← integral_norm_sq, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (coupling_nonneg N z) (by positivity))
        (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)).const_mul _) ?_
      filter_upwards [cv_ae none G] with z hz
      by_cases h0 : F (cz z) = 0
      · have : embN N (toQ G) z = 0 := by rw [he, hz]; exact h0
        rw [this]; simp
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h4 : ∀ i, ‖((z i : ℍ) : ℂ) - ctr‖ ≤ 2 * w := fun i => hs _ (Finset.prod_ne_zero_iff.1 h0 i (Finset.mem_univ i))
        have h5 : ∀ i, 1 ≤ (z i).im := fun i => by
          have := (abs_le.1 (near_ctr (h4 i)).2).1
          have e : ((z i : ℍ) : ℂ).im = (z i).im := rfl
          rw [e] at this
          linarith
        have h6 : ∀ i ∈ (Finset.univ : Finset (Fin N)), gap i z ^ 2 ≤ 16 * w ^ 2 := fun i _ => by
          have k1 : gap i z ≤ 4 * w := by
            refine (dist_le_dist_coe_div_sqrt _ _).trans ?_
            have k2 : dist ((z i : ℍ) : ℂ) (z (finRotate N i)) ≤ 4 * w := by
              rw [dist_eq_norm]
              have := norm_sub_le (((z i : ℍ) : ℂ) - ctr) ((z (finRotate N i) : ℂ) - ctr)
              rw [sub_sub_sub_cancel_right] at this
              linarith [h4 i, h4 (finRotate N i)]
            have k3 : 1 ≤ √((z i).im * (z (finRotate N i)).im) := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le (h5 _) (h5 _))
            exact (div_le_self dist_nonneg k3).trans k2
          have := pow_le_pow_left₀ (gap_nonneg i z) k1 2
          linarith
        refine (Finset.sum_le_sum h6).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [energyN]
    have h7 := mul_le_mul_of_nonneg_left h3 hε
    linarith

/-- **The lowest energy of `N` points at the coupling `ε` is at most a multiple of `N √(1 + ε)`.** -/
theorem lamN_le_sqrt : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] {ε : ℝ}, 0 ≤ ε → lamN T N 0 ε ≤ K * N * √(1 + ε) := by
  obtain ⟨K, hK0, hK⟩ := exists_trial
  refine ⟨1152 * K + 16, by positivity, fun {κ} T N _ ε hε => ?_⟩
  set s := √(1 + ε) with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith)
  have hs2 : s ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := by linarith
  set w := 1 / 24 / √s with hw
  have hr : 1 ≤ √s := Real.one_le_sqrt.2 hs1
  have hw0 : 0 < w := by positivity
  have hw2 : w ^ 2 = 1 / (576 * s) := by rw [hw, div_pow, Real.sq_sqrt hs0.le]; field_simp; norm_num
  obtain ⟨u, hu, h1⟩ := hK w hw0 (div_le_self (by norm_num) hr) N
  have h2 := rayleigh T N hε u
  have h3 := re_inner_formM N ε u
  have h4 := h1 ε hε
  have h5 : lamN T N 0 ε * ‖embN N u‖ ^ 2 ≤ N * (2 * (K / w ^ 2) + ε * (16 * w ^ 2)) * ‖embN N u‖ ^ 2 := by linarith
  refine (le_of_mul_le_mul_right h5 (by positivity)).trans ?_
  have h6 : 2 * (K / w ^ 2) = 1152 * K * s := by rw [hw2]; field_simp; ring
  have h7 : ε * (16 * w ^ 2) ≤ 16 * s := by
    rw [hw2, mul_one_div, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  rw [h6]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (N : ℝ) * (1152 * K * s + ε * (16 * w ^ 2)) ≤ N * (1152 * K * s + 16 * s) := by gcongr
    _ = _ := by ring

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.exists_trial
#print axioms RH.GravityLaw.RootIILimit.lamN_le_sqrt
