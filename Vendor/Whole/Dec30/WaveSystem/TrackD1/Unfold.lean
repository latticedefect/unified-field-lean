import Vendor.Whole.Dec30.WaveSystem.TrackD1.Pseis

/-!
# Layer 2c, Track D1: unfolding the pseudo-Eisenstein series (complex form)

Step 1 of "2c: the Eisenstein transform" (`dag/plans/2026-12-30_wave_system.md`): for every measurable `W`-invariant `F` with
`F · h(Im)` integrable on the half strip,
`∫_tile conj(F) Ψ_P = ∫_{strip} conj(F) h(Im) = ∫_{y>0} y⁻² (∫₀^{½} conj F(x + iy) dx) h(y) dy`.

**Tree hits used by name.**
* `RH.BilliardBound.isFundamentalDomain_tile` (`Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean`).
* `RH.GravityLaw.LimitsAreAreaProof.lintegral_tile_incEis` (`Vendor/Whole/Dec25/LimitsAreArea/EisensteinPart.lean`): the
  ENNReal unfolding, which gives the integrability needed to swap `Σ_W` and `∫_tile` (`integral_tsum`).
* `RH.BilliardBound.integral_halfPlane` (`Vendor/Whole/Dec21/BilliardBound/Parts.lean`), `lintegral_halfStrip_coord`,
  `halfStripR`, `measurableSet_halfStripR` (`Vendor/Whole/Dec22/HartnollAdelic/ShimuraIntegral.lean`): coordinates.
* `pseis`, `tsum_enorm_term`, `measurable_term`, `measurable_h`, `incEis_le_tile` (`TrackD1/Pseis.lean`).
* `RH.WaveSystem.TrackC2.extE`, `ext_even`, `measurable_extE`, `EE_tile` (`TrackC2/EvenExt.lean`).

**Here.**
* `measurable_ofComplex`; `cpt x y = x + iy ∈ ℍ` (via `ofComplex`), `measurable_cpt`.
* `integral_halfStrip_coord` (Bochner, every `F`), `integral_halfStripR` (Fubini on the half strip).
* **`integral_tile_pseis`**: `∫_tile conj(F) Ψ_P = ∫_{strip} conj(F) h(Im)`.
* **`integral_tile_pseis_coord`**: the same with the right side as `∫_{y>0} y⁻² (∫₀^{½} conj F(x+iy) dx) h(y) dy`.
* `lintegral_strip_le`: for `f ∈ L²(tile)` and a bounded profile with a window, `∫⁻_{strip} |extE f| H(Im) < ∞`; so the
  unfolding applies to the even extension of every element of `H` (`integral_tile_pseis_extE`).

**What is not here.** The evaluation of the inner integral for `F = 1`, `F = E(·, s)` (`Inner.lean`) and for `F = Ψ_g`
(`InnerLine.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (W tile H halfStrip measurableSet_halfStrip halfStripR measurableSet_halfStripR
  isFundamentalDomain_tile measurableSet_tile)
open RH.GravityLaw.LimitsAreAreaProof (incEis lintegral_tile_incEis)
open RH.WaveSystem (Profile hhat)
open scoped ENNReal Topology ComplexConjugate

/-! ## 1. Coordinates -/

theorem measurable_ofComplex : Measurable (ofComplex : ℂ → ℍ) := by
  have e : (ofComplex : ℂ → ℍ) = fun w =>
      if hw : w ∈ {w : ℂ | 0 < w.im} then (⟨w, hw⟩ : ℍ) else Classical.choice inferInstance := by
    funext w; exact ofComplex_apply_eq_ite w
  rw [e]
  have hc : Continuous fun x : {w : ℂ | 0 < w.im} => (⟨x.1, x.2⟩ : ℍ) :=
    UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2 continuous_subtype_val
  exact Measurable.dite hc.measurable measurable_const (measurableSet_lt measurable_const Complex.measurable_im)

/-- The point `x + iy` of `ℍ` (Lean's junk value for `y ≤ 0`). -/
def cpt (x y : ℝ) : ℍ := ofComplex ((x : ℂ) + (y : ℂ) * I)

theorem cpt_of_pos {y : ℝ} (hy : 0 < y) (x : ℝ) : cpt x y = ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ :=
  ofComplex_apply_of_im_pos _

theorem coe_cpt {y : ℝ} (hy : 0 < y) (x : ℝ) : (cpt x y : ℂ) = (x : ℂ) + (y : ℂ) * I := by
  rw [cpt_of_pos hy]

theorem cpt_re {y : ℝ} (hy : 0 < y) (x : ℝ) : (cpt x y).re = x := by
  rw [cpt_of_pos hy]; simp [UpperHalfPlane.re]

theorem cpt_im {y : ℝ} (hy : 0 < y) (x : ℝ) : (cpt x y).im = y := by
  rw [cpt_of_pos hy]; simp [UpperHalfPlane.im]

theorem measurable_cpt : Measurable fun p : ℝ × ℝ => cpt p.1 p.2 :=
  measurable_ofComplex.comp (by fun_prop)

theorem halfStripR_eq : halfStripR = Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi 0 := by
  ext p; simp [halfStripR, and_assoc]

/-- **An integral over the half strip in coordinates**, `dμ = y⁻² dx dy`, for every `F` (Bochner). -/
theorem integral_halfStrip_coord (F : ℍ → ℂ) :
    ∫ w in halfStrip, F w = ∫ p in halfStripR, ((p.2 ^ 2)⁻¹ : ℝ) • F (cpt p.1 p.2) := by
  rw [← integral_indicator measurableSet_halfStrip]
  have h := RH.BilliardBound.integral_halfPlane (fun c => halfStrip.indicator F (ofComplex c))
  simp only [ofComplex_apply] at h
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have hsub : {p : ℝ × ℝ | 0 < p.2} ∩ halfStripR = halfStripR :=
    inter_eq_right.2 fun p hp => hp.2.2
  rw [h, ← hsub, ← setIntegral_indicator measurableSet_halfStripR]
  refine setIntegral_congr_fun hS fun p hp => ?_
  have hp2 : 0 < p.2 := hp
  by_cases hm : p ∈ halfStripR
  · have hc : cpt p.1 p.2 ∈ halfStrip := by
      show 0 < (cpt p.1 p.2).re ∧ (cpt p.1 p.2).re < 1 / 2
      rw [cpt_re hp2]; exact ⟨hm.1, hm.2.1⟩
    rw [indicator_of_mem hm]
    simp only [cpt] at hc ⊢
    rw [indicator_of_mem hc]
  · have hc : cpt p.1 p.2 ∉ halfStrip := by
      intro hc
      have : 0 < (cpt p.1 p.2).re ∧ (cpt p.1 p.2).re < 1 / 2 := hc
      rw [cpt_re hp2] at this
      exact hm ⟨this.1, this.2, hp2⟩
    rw [indicator_of_notMem hm]
    simp only [cpt] at hc ⊢
    rw [indicator_of_notMem hc, smul_zero]

/-- **Fubini on the half strip.** -/
theorem integral_halfStripR {Φ : ℝ × ℝ → ℂ} (hΦ : IntegrableOn Φ halfStripR) :
    ∫ p in halfStripR, Φ p = ∫ y in Ioi (0 : ℝ), ∫ x in Ioo (0 : ℝ) (1 / 2), Φ (x, y) := by
  rw [IntegrableOn, halfStripR_eq, Measure.volume_eq_prod, ← Measure.prod_restrict] at hΦ
  rw [halfStripR_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_symm Φ hΦ

theorem lintegral_halfStrip_coord' (G : ℍ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ w in halfStrip, G w = ∫⁻ p in halfStripR, ENNReal.ofReal (p.2 ^ 2)⁻¹ * G (cpt p.1 p.2) := by
  have h := RH.BilliardBound.lintegral_halfStrip_coord (G := fun c => G (ofComplex c)) (by simpa using hG)
  simpa [cpt] using h

/-- Integrability on the half strip passes to coordinates. -/
theorem integrableOn_coord {F : ℍ → ℂ} (hF : Measurable F) (hint : ∫⁻ w in halfStrip, ‖F w‖ₑ ≠ ⊤) :
    IntegrableOn (fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ) • F (cpt p.1 p.2)) halfStripR := by
  refine ⟨((measurable_snd.pow_const 2).inv.smul (hF.comp measurable_cpt)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have e := lintegral_halfStrip_coord' (fun w => ‖F w‖ₑ) hF.enorm
  calc ∫⁻ p in halfStripR, ‖((p.2 ^ 2)⁻¹ : ℝ) • F (cpt p.1 p.2)‖ₑ
      = ∫⁻ p in halfStripR, ENNReal.ofReal (p.2 ^ 2)⁻¹ * ‖F (cpt p.1 p.2)‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_halfStripR fun p hp => ?_
        have hp2 : 0 < p.2 := hp.2.2
        rw [enorm_smul, Real.enorm_eq_ofReal (by positivity)]
    _ = ∫⁻ w in halfStrip, ‖F w‖ₑ := e.symm
    _ < ⊤ := hint.lt_top

/-! ## 2. The complex unfolding -/

/-- The unfolded mass of `‖F‖ · incEis ‖h‖` on the tile. -/
theorem lintegral_tile_enorm_pseis {F : ℍ → ℂ} (hFm : Measurable F) (hF : ∀ (g : W) (z : ℍ), F (g • z) = F z)
    (P : Profile) :
    ∫⁻ z in tile, ‖F z‖ₑ * incEis (fun y => ‖P.h y‖ₑ) z = ∫⁻ w in halfStrip, ‖F w‖ₑ * ‖P.h w.im‖ₑ :=
  lintegral_tile_incEis hFm.enorm (fun g z => by rw [hF]) (measurable_h P).enorm

/-- **Unfolding the pseudo-Eisenstein series**: `∫_tile conj(F) Ψ_P = ∫_{strip} conj(F) h(Im)` for every measurable
`W`-invariant `F` with `∫⁻_{strip} |F| |h(Im)| < ∞`. -/
theorem integral_tile_pseis {F : ℍ → ℂ} (hFm : Measurable F) (hF : ∀ (g : W) (z : ℍ), F (g • z) = F z)
    (P : Profile) (hint : ∫⁻ w in halfStrip, ‖F w‖ₑ * ‖P.h w.im‖ₑ ≠ ⊤) :
    ∫ z in tile, conj (F z) * pseis P z = ∫ w in halfStrip, conj (F w) * P.h w.im := by
  set f : ℍ → ℂ := halfStrip.indicator (fun w => conj (F w) * P.h w.im) with hf
  have hcF : Measurable fun z : ℍ => conj (F z) := Complex.continuous_conj.measurable.comp hFm
  have hfm : Measurable f :=
    (hcF.mul ((measurable_h P).comp UpperHalfPlane.continuous_im.measurable)).indicator measurableSet_halfStrip
  have hfi : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, hf]
    simp_rw [enorm_indicator_eq_indicator_enorm]
    rw [lintegral_indicator measurableSet_halfStrip]
    simp_rw [enorm_mul, RCLike.enorm_conj]
    exact hint.lt_top
  have key : ∀ (g : W) (x : ℍ),
      f (g • x) = conj (F x) * halfStrip.indicator (fun w : ℍ => P.h w.im) (g • x) := by
    intro g x
    by_cases h : g • x ∈ halfStrip
    · simp only [hf, indicator_of_mem h, hF]
    · simp only [hf, indicator_of_notMem h, mul_zero]
  have hmeas : ∀ g : W, AEStronglyMeasurable
      (fun x : ℍ => conj (F x) * halfStrip.indicator (fun w : ℍ => P.h w.im) (g • x))
      ((volume : Measure ℍ).restrict tile) := fun g => (hcF.mul (measurable_term P g)).aestronglyMeasurable
  have hfin : ∑' g : W, ∫⁻ x in tile, ‖conj (F x) * halfStrip.indicator (fun w : ℍ => P.h w.im) (g • x)‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun g => (hmeas g).aemeasurable.enorm]
    simp_rw [enorm_mul, RCLike.enorm_conj, ENNReal.tsum_mul_left, tsum_enorm_term]
    rw [lintegral_tile_enorm_pseis hFm hF P]
    exact hint
  calc ∫ z in tile, conj (F z) * pseis P z
      = ∫ x in tile, ∑' g : W, conj (F x) * halfStrip.indicator (fun w : ℍ => P.h w.im) (g • x) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [pseis]
        rw [tsum_mul_left]
    _ = ∑' g : W, ∫ x in tile, conj (F x) * halfStrip.indicator (fun w : ℍ => P.h w.im) (g • x) :=
        integral_tsum hmeas hfin
    _ = ∑' g : W, ∫ x in tile, f (g • x) := by simp_rw [key]
    _ = ∫ w, f w := (isFundamentalDomain_tile.integral_eq_tsum'' f hfi).symm
    _ = ∫ w in halfStrip, conj (F w) * P.h w.im := integral_indicator measurableSet_halfStrip

/-- **Unfolding in coordinates**: `∫_tile conj(F) Ψ_P = ∫_{y>0} y⁻² (∫₀^{½} conj F(x + iy) dx) h(y) dy`. -/
theorem integral_tile_pseis_coord {F : ℍ → ℂ} (hFm : Measurable F) (hF : ∀ (g : W) (z : ℍ), F (g • z) = F z)
    (P : Profile) (hint : ∫⁻ w in halfStrip, ‖F w‖ₑ * ‖P.h w.im‖ₑ ≠ ⊤) :
    ∫ z in tile, conj (F z) * pseis P z =
      ∫ y in Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℝ) • ((∫ x in Ioo (0 : ℝ) (1 / 2), conj (F (cpt x y))) * P.h y) := by
  have hcF : Measurable fun z : ℍ => conj (F z) * P.h z.im :=
    (Complex.continuous_conj.measurable.comp hFm).mul ((measurable_h P).comp UpperHalfPlane.continuous_im.measurable)
  have hint' : ∫⁻ w in halfStrip, ‖conj (F w) * P.h w.im‖ₑ ≠ ⊤ := by
    simp_rw [enorm_mul, RCLike.enorm_conj]; exact hint
  rw [integral_tile_pseis hFm hF P hint, integral_halfStrip_coord, integral_halfStripR (integrableOn_coord hcF hint')]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := hy
  simp only
  rw [integral_smul, ← integral_mul_const]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  rw [cpt_im hy0]

/-! ## 3. The even extension of an element of `H` -/

/-- **`|extE f| · H(Im)` is integrable on the half strip** for `f ∈ L²(tile)` and every bounded profile with a window. -/
theorem lintegral_strip_le (f : H) {H' : ℝ → ℝ≥0∞} (hH : Measurable H') {a Y : ℝ} (ha : 0 < a)
    (hlow : ∀ y, 0 < y → y < a → H' y = 0) (hhigh : ∀ y, Y < y → H' y = 0) {M : ℝ≥0∞} (hM : ∀ y, H' y ≤ M)
    (hMt : M ≠ ⊤) :
    ∫⁻ w in halfStrip, ‖RH.WaveSystem.TrackC2.extE f w‖ₑ * H' w.im ≠ ⊤ := by
  have hm : Measurable (RH.WaveSystem.TrackC2.extE f) :=
    RH.WaveSystem.TrackC2.measurable_extE (Lp.stronglyMeasurable f).measurable
  rw [← lintegral_tile_incEis hm.enorm (fun g z => by rw [RH.WaveSystem.TrackC2.ext_even f g z]) hH]
  obtain ⟨C, hC, hle⟩ := incEis_le_tile ha hlow hhigh hM hMt
  have hL1 : ∫⁻ z in tile, ‖RH.WaveSystem.TrackC2.extE f z‖ₑ ≠ ⊤ := by
    have hi : Integrable (f : ℍ → ℂ) ((volume : Measure ℍ).restrict tile) := (Lp.memLp f).integrable one_le_two
    have e : ∫⁻ z in tile, ‖RH.WaveSystem.TrackC2.extE f z‖ₑ = ∫⁻ z in tile, ‖(f : ℍ → ℂ) z‖ₑ :=
      setLIntegral_congr_fun measurableSet_tile fun z hz => by
        rw [RH.WaveSystem.TrackC2.extE_of_mem_tile hz]
    rw [e]
    exact hi.2.ne
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hL1 hC) ?_
  calc ∫⁻ z in tile, ‖RH.WaveSystem.TrackC2.extE f z‖ₑ * incEis H' z
      ≤ ∫⁻ z in tile, ‖RH.WaveSystem.TrackC2.extE f z‖ₑ * C :=
        setLIntegral_mono' measurableSet_tile fun z hz => by gcongr; exact hle z hz
    _ = (∫⁻ z in tile, ‖RH.WaveSystem.TrackC2.extE f z‖ₑ) * C := lintegral_mul_const' _ _ hC

/-- **The unfolding applies to the even extension of every `f ∈ L²(tile)`.** -/
theorem integral_tile_pseis_extE (f : H) (P : Profile) :
    ∫ z in tile, conj (RH.WaveSystem.TrackC2.extE f z) * pseis P z =
      ∫ y in Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℝ) •
        ((∫ x in Ioo (0 : ℝ) (1 / 2), conj (RH.WaveSystem.TrackC2.extE f (cpt x y))) * P.h y) := by
  obtain ⟨R, M, -, -, hlow, hhigh, hM, -⟩ := enorm_window P
  exact integral_tile_pseis_coord (RH.WaveSystem.TrackC2.measurable_extE (Lp.stronglyMeasurable f).measurable)
    (RH.WaveSystem.TrackC2.ext_even f) P
    (lintegral_strip_le f (measurable_h P).enorm (Real.exp_pos (-R)) hlow hhigh hM ENNReal.ofReal_ne_top)

end RH.WaveSystem.TrackD1
