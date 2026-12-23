import Vendor.Whole.Dec22.HartnollAdelic.Whittaker

/-!
# The Rankin–Selberg–Shimura integral of Hartnoll–Yang's wave

The integral of `|ψ|²` against the Eisenstein series over the table, unfolded. The tile is a fundamental domain for `W`
(`RH.BilliardBound.isFundamentalDomain_tile`); the half strip `0 < x < ½` is one for the stabiliser of the cusp. So the
Eisenstein series `E(z, σ) = ∑_{W_∞ \ W} (Im gz)^σ` is written here as `eisW σ z = ∑_{g ∈ W} 1_{strip}(gz) (Im gz)^σ`, and
for every `W`-invariant `G ≥ 0`

  `∫_tile G E(·, σ) dμ = ∫_strip G(z) y^σ dμ = ∫_{y > 0} y^{σ−2} ∫_0^{½} G(x + iy) dx dy` (`lintegral_tile_eisW`,
  `lintegral_halfStrip`).

Everything is in `ℝ≥0∞`, so the identity holds for every real `σ` with no condition of integrability.

On the proof path: with `G = |ψ|²` and the Fourier expansion of the wave (`RH.BilliardBound.wave_fourier`), the right side
becomes `½ ∑_n ∫_0^∞ |a_n(y)|² y^{σ−2} dy`, the Rankin–Selberg series of the wave, the analytic input of
`L(s, ψ × ψ) = ζ(s) L(s, Sym² ψ)/ζ(2s)` (`RH.BilliardBound.wave_sym2`).
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane

open scoped ENNReal MatrixGroups

/-! ## 1. The Eisenstein series as a sum over `W` -/

/-- The half strip `0 < x < ½`, a fundamental domain for the stabiliser of the cusp in `W`. -/
def halfStrip : Set ℍ := {z | 0 < z.re ∧ z.re < 1 / 2}

theorem isOpen_halfStrip : IsOpen halfStrip :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem measurableSet_halfStrip : MeasurableSet halfStrip := isOpen_halfStrip.measurableSet

/-- **The Eisenstein series in unfolded form**: `∑_{g ∈ W} 1_{strip}(gz) (Im gz)^σ`. -/
noncomputable def eisW (σ : ℝ) (z : ℍ) : ℝ≥0∞ :=
  ∑' g : W, halfStrip.indicator (fun w : ℍ => ENNReal.ofReal (w.im ^ σ)) (g • z)

theorem measurable_im_rpow (σ : ℝ) : Measurable fun w : ℍ => ENNReal.ofReal (w.im ^ σ) :=
  ENNReal.measurable_ofReal.comp ((continuous_im.measurable).pow_const σ)

/-- **Unfolding**: for `G ≥ 0` measurable and invariant under `W`,
`∫_tile G(z) E(z, σ) dμ = ∫_strip G(z) (Im z)^σ dμ`. -/
theorem lintegral_tile_eisW {G : ℍ → ℝ≥0∞} (hGm : Measurable G) (hG : ∀ (g : W) (z : ℍ), G (g • z) = G z) (σ : ℝ) :
    ∫⁻ z in tile, G z * eisW σ z = ∫⁻ w in halfStrip, G w * ENNReal.ofReal (w.im ^ σ) := by
  have hF : Measurable fun w : ℍ => halfStrip.indicator (fun w : ℍ => G w * ENNReal.ofReal (w.im ^ σ)) w :=
    (hGm.mul (measurable_im_rpow σ)).indicator measurableSet_halfStrip
  rw [← lintegral_indicator measurableSet_halfStrip, isFundamentalDomain_tile.lintegral_eq_tsum'' _,
    ← lintegral_tsum (f := fun (g : W) (x : ℍ) =>
      halfStrip.indicator (fun w : ℍ => G w * ENNReal.ofReal (w.im ^ σ)) (g • x))
      fun g => (hF.comp (measurable_const_smul g)).aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [eisW, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun g => ?_
  by_cases h : g • u ∈ halfStrip
  · simp only [indicator_of_mem h, hG]
  · simp only [indicator_of_notMem h, mul_zero]

/-! ## 2. The half strip in coordinates -/

/-- The half strip in the plane. -/
def halfStripR : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2}

theorem measurableSet_halfStripR : MeasurableSet halfStripR := by
  refine (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_const measurable_snd))

theorem image_halfStrip : UpperHalfPlane.coe '' halfStrip = Complex.measurableEquivRealProd ⁻¹' halfStripR := by
  ext z
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2, w.im_pos⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨z, h3⟩, ⟨h1, h2⟩, rfl⟩

/-- **An integral over the half strip in coordinates**, `dμ = dx dy / y²`. -/
theorem lintegral_halfStrip_coord {G : ℂ → ℝ≥0∞} (hG : Measurable fun z : ℍ => G z) :
    ∫⁻ z : ℍ in halfStrip, G z =
      ∫⁻ p in halfStripR, ENNReal.ofReal (p.2 ^ 2)⁻¹ * G (p.1 + p.2 * Complex.I) := by
  have h0 : Measurable fun z : ℍ => NNReal.mk z.im z.im_pos.le := (continuous_im.subtype_mk _).measurable
  have hm : Measurable fun z : ℍ => (((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : NNReal) : ℝ≥0∞) :=
    ((measurable_const.div h0).pow_const 2).coe_nnreal_ennreal
  have mp : MeasurePreserving UpperHalfPlane.coe ((volume.comap UpperHalfPlane.coe).restrict halfStrip)
      (volume.restrict (UpperHalfPlane.coe '' halfStrip)) := by
    have h : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (range UpperHalfPlane.coe)) := ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
    have h2 := h.restrict_image_emb measurableEmbedding_coe halfStrip
    rwa [Measure.restrict_restrict_of_subset (image_subset_range _ _)] at h2
  have e1 : ∫⁻ z : ℍ in halfStrip, G z =
      ∫⁻ z in UpperHalfPlane.coe '' halfStrip, ENNReal.ofReal (z.im ^ 2)⁻¹ * G z := by
    rw [← mp.lintegral_comp_emb measurableEmbedding_coe, volume_def, restrict_withDensity measurableSet_halfStrip,
      lintegral_withDensity_eq_lintegral_mul _ hm hG]
    refine lintegral_congr fun w => ?_
    simp only [Pi.mul_apply]
    congr 1
    rw [ENNReal.ofReal, coe_im]
    congr 1
    ext
    rw [Real.coe_toNNReal _ (by positivity)]
    simp
  have e2 := (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹ * G (p.1 + p.2 * Complex.I)) halfStripR)
  rw [e1, image_halfStrip, ← e2]
  refine lintegral_congr fun z => ?_
  simp only [Complex.measurableEquivRealProd_apply, Complex.re_add_im]

/-- **Fubini on the half strip**: `∫_{strip} F = ∫_{y > 0} ∫_0^{½} F(x, y) dx dy`. -/
theorem lintegral_halfStripR {F : ℝ × ℝ → ℝ≥0∞} (hF : AEMeasurable F (volume.restrict halfStripR)) :
    ∫⁻ p in halfStripR, F p = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) (1 / 2), F (x, y) := by
  rw [← lintegral_indicator measurableSet_halfStripR, Measure.volume_eq_prod,
    lintegral_prod_symm _ (by
      rw [← Measure.volume_eq_prod]
      exact (aemeasurable_indicator_iff measurableSet_halfStripR).2 hF),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y => ?_
  by_cases hy : 0 < y
  · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem hx, indicator_of_mem (show (x, y) ∈ halfStripR from ⟨hx.1, hx.2, hy⟩)]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx ⟨h.1, h.2.1⟩]
  · rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
    have : ∀ x : ℝ, halfStripR.indicator F (x, y) = 0 := fun x =>
      indicator_of_notMem (fun h => hy h.2.2) _
    simp only [this, lintegral_zero]

/-- **The unfolded integral in coordinates**: for `G ≥ 0` continuous on the upper half plane and invariant under `W`,
`∫_tile G E(·, σ) dμ = ∫_{y > 0} ∫_0^{½} y^{−2} G(x + iy) y^σ dx dy`. -/
theorem lintegral_tile_eisW_coord {G : ℂ → ℝ≥0∞} (hGc : ContinuousOn G upper)
    (hG : ∀ (g : W) (z : ℍ), G ((g • z : ℍ) : ℂ) = G z) (σ : ℝ) :
    ∫⁻ z in tile, G z * eisW σ z =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (y ^ 2)⁻¹ * (G (x + y * Complex.I) * ENNReal.ofReal (y ^ σ)) := by
  have hG' : Measurable fun z : ℍ => G z :=
    (hGc.comp_continuous continuous_coe fun z => z.im_pos).measurable
  rw [lintegral_tile_eisW hG' hG σ]
  have hH : Measurable fun z : ℍ => G z * ENNReal.ofReal ((z : ℂ).im ^ σ) :=
    hG'.mul (ENNReal.measurable_ofReal.comp ((Complex.continuous_im.measurable.comp measurable_coe).pow_const σ))
  have e := lintegral_halfStrip_coord (G := fun z : ℂ => G z * ENNReal.ofReal (z.im ^ σ)) hH
  simp only [coe_im] at e
  rw [e, lintegral_halfStripR]
  · refine lintegral_congr fun y => lintegral_congr fun x => ?_
    simp
  · have hline : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
    have hmid : AEMeasurable (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (volume.restrict halfStripR) :=
      (hGc.comp hline.continuousOn fun p hp => by simp [upper, hp.2.2]).aemeasurable measurableSet_halfStripR
    refine (Measurable.aemeasurable ?_).mul (hmid.mul (Measurable.aemeasurable ?_))
    · exact ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const 2).inv)
    · have : Measurable fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im :=
        Complex.continuous_im.measurable.comp hline.measurable
      exact ENNReal.measurable_ofReal.comp (this.pow_const σ)

/-! ## 3. Parseval on a horizontal line -/

/-- **Parseval on half a period**: for `f` continuous of period one with `|f(−x)| = |f(x)|`,
`2 ∫_0^{½} |f|² = ∑_n |fc f n|²`. -/
theorem two_mul_lintegral_half {f : ℝ → ℂ} (hc : Continuous f) (hper : Function.Periodic f 1)
    (hev : ∀ x, ‖f (-x)‖ = ‖f x‖) :
    2 * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖f x‖ₑ ^ 2 = ∑' n : ℤ, ‖fc f n‖ₑ ^ 2 := by
  set h : ℝ → ℝ := fun x => ‖f x‖ ^ 2 with hh
  have hhc : Continuous h := (continuous_norm.comp hc).pow 2
  have hh0 : ∀ x, 0 ≤ h x := fun x => by positivity
  -- the two halves agree
  have hrefl : ∀ x, h (1 - x) = h x := fun x => by
    simp only [hh]
    rw [show (1 : ℝ) - x = -x + 1 by ring, hper (-x), hev]
  have hsplit : ∫ x in (0 : ℝ)..1, h x = 2 * ∫ x in (0 : ℝ)..(1 / 2), h x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hhc.intervalIntegrable _ _)
      (hhc.intervalIntegrable _ _)]
    have : ∫ x in (1 / 2 : ℝ)..1, h x = ∫ x in (0 : ℝ)..(1 / 2), h x := by
      have e := intervalIntegral.integral_comp_sub_left (fun x => h x) (a := (0 : ℝ)) (b := 1 / 2) (d := 1)
      simp only [hrefl, sub_zero] at e
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at e
      exact e.symm
    rw [this]; ring
  -- Parseval on `[0, 1]`
  have hmem : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + 1)).exists_bound_of_continuousOn hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable M ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => hM x (Ioc_subset_Icc_self hx))
  have hP := hasSum_sq_fourierCoeffOn (lt_add_of_pos_right (0 : ℝ) one_pos) hmem
  simp only [← fc_eq_on] at hP
  simp only [zero_add, sub_zero, inv_one, one_smul] at hP
  -- to `ℝ≥0∞`
  have hint : IntegrableOn h (Ioo (0 : ℝ) (1 / 2)) :=
    (hhc.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have e1 : ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in (0 : ℝ)..(1 / 2), h x) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hh0)]
    refine lintegral_congr fun x => ?_
    simp only [hh, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have e2 : ∑' n : ℤ, ‖fc f n‖ₑ ^ 2 = ENNReal.ofReal (∑' n : ℤ, ‖fc f n‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hP.summable]
    refine tsum_congr fun n => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [e1, e2, hP.tsum_eq, hsplit, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-! ## 4. The integral of the wave -/

/-- The wave's size is invariant under `W`. -/
theorem norm_wave_W {ψ : ℂ → ℂ} (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) (g : W) (z : ℍ) : ‖ψ (g • z : ℍ)‖ = ‖ψ z‖ := by
  obtain ⟨s, h | h⟩ := W_cases g
  · rw [h.2, hinv]
  · rw [h.2, coe_J_smul, hodd, norm_neg, hinv]

/-- On a horizontal line an odd function `ψ(−z̄) = −ψ(z)` is odd in `x`. -/
theorem slice_odd {ψ : ℂ → ℂ} (hodd : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) {y : ℝ} (hy0 : 0 < y) (x : ℝ) :
    slice ψ y (-x) = -slice ψ y x := by
  have hz : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy0]
  have h : ψ (-(starRingEnd ℂ) ((x : ℂ) + (y : ℂ) * Complex.I)) = -ψ ((x : ℂ) + (y : ℂ) * Complex.I) :=
    hodd ⟨_, hz⟩
  simp only [slice]
  rw [← h]; congr 1; apply Complex.ext <;> simp

/-- **Shimura's integral, unfolded**, for a smooth `SL₂(ℤ)`-invariant `ψ` with `ψ(−z̄) = −ψ(z)`: for every real `σ`,
`2 ∫_tile |ψ|² E(·, σ) dμ = ∫_0^∞ y^{σ − 2} ∑_n |a_n(y)|² dy`, with `a_n(y) = fc (slice ψ y) n`. -/
theorem shimura_unfold {ψ : ℂ → ℂ} (hcd : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) (σ : ℝ) :
    2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 2)) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 := by
  have hcont : ContinuousOn ψ upper := (contDiffOn_infty.2 hcd).continuousOn
  have hGc : ContinuousOn (fun z => ‖ψ z‖ₑ ^ 2) upper :=
    (ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn hcont)
  have hG : ∀ (g : W) (z : ℍ), ‖ψ ((g • z : ℍ) : ℂ)‖ₑ ^ 2 = ‖ψ z‖ₑ ^ 2 := fun g z => by
    rw [← ofReal_norm, ← ofReal_norm, norm_wave_W hinv hodd g z]
  rw [lintegral_tile_eisW_coord hGc hG σ, ← lintegral_const_mul' 2 _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := hy
  have hslice : Continuous (slice ψ y) := (contDiff_slice hcd hy0).continuous
  have hev : ∀ x, ‖slice ψ y (-x)‖ = ‖slice ψ y x‖ := fun x => by rw [slice_odd hodd hy0, norm_neg]
  have hpar := two_mul_lintegral_half hslice (slice_periodic hinv hy0) hev
  have hc : ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (y ^ σ) = ENNReal.ofReal (y ^ (σ - 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hy0, Real.rpow_two]
    congr 1
    field_simp
  calc 2 * ∫⁻ x in Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (y ^ 2)⁻¹ * (‖ψ (x + y * Complex.I)‖ₑ ^ 2 * ENNReal.ofReal (y ^ σ))
      = 2 * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (y ^ (σ - 2)) * ‖slice ψ y x‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [← hc, slice]
        ring
    _ = ENNReal.ofReal (y ^ (σ - 2)) * (2 * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖slice ψ y x‖ₑ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ = ENNReal.ofReal (y ^ (σ - 2)) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 := by rw [hpar]

/-- **The Rankin–Selberg–Shimura integral of Hartnoll–Yang's wave, unfolded**: for every real `σ`,
`2 ∫_tile |ψ|² E(·, σ) dμ = ∫_0^∞ y^{σ − 2} ∑_n |a_n(y)|² dy`, with `a_n(y) = fc (slice ψ y) n` the Fourier coefficients of
the wave on the line at height `y` (`RH.BilliardBound.wave_fourier`). -/
theorem wave_shimura : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ z : ℍ, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧ s.re = 1 / 2 ∧
    (∀ p : ℕ, p.Prime → ∀ z : ℍ, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    ∀ σ : ℝ, 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (σ - 2)) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 := by
  obtain ⟨ψ, s, lam, hcd, -, -, -, hinv, hodd, hlap, hre, -, hp, -, -⟩ := exists_hecke_wave
  exact ⟨ψ, s, lam, hlap, hre, hp, shimura_unfold hcd hinv hodd⟩

end RH.BilliardBound
