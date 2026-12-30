import Vendor.Whole.Dec30.WaveSystem.TrackJ1.CuspInvariant

/-!
# Wave system, Track K2, module 1: the constant term passes through every point-pair kernel

Track J1 showed that the constant term of `op Φ₀ F` at the height of `z` is the constant term of `F` averaged against the
kernel `hb` (`RH.WaveSystem.TrackJ1.ct_op`). Its proof uses of `hb` only that it is continuous and vanishes for `u ≥ 1/100`,
which is BilliardBound's `Cut`. Here the same argument is written for any `Cut` kernel `b`, so that it applies to the kernel
`−b2` of the Laplacian (module 2) as well as to `hb`. It also factors J1's `KopE_mem_cusp` into a statement about any
measurable even representative: a class whose even extension agrees a.e. with an even function of zero constant term (a.e. in
the height) is a cusp form.

**Hits used by name.**
* `TrackJ1/ConstantTerm.lean`: `tr`, `tr_det`, `tr_eq_cpt`, `continuous_tr`, **`integral_tr_eq`** (kernel-free).
* `TrackJ1/CuspInvariant.lean`: `even_per`, **`ct_full_eq`**.
* `ClassicalLimit/PointPair.lean`: **`opk`**, **`opk_smul`** (`opk k (F ∘ g) z = opk k F (g z)`), `crd`, `upP`, `integral_H`.
* `BilliardBound`: `Cut`, `Cut.bounded`, `Cut.zero_of_dist`, `uu`, `uu_nonneg`, `uu_smul`, `continuous_uu`, `LocInt`,
  `inner_eq`.
* `TrackC2/EvenExt.lean`: `EvenF`, `EE`, `even_EE`, `measurable_EE`, `locInt_EE`, `coe_ae_EE`.
* `TrackD1`: `cpt`, `cpt_re`, `cpt_im`, `ctHalf`, `orthogonal_iff_forall`, **`integral_tile_pseis_coord`**,
  **`lintegral_strip_le`**, `enorm_window`, `measurable_h`, `pseisH_ae`. `Plancherel.lean`: `cusp`, **`mem_cusp_iff`**.

## Here

* `integrable_prod`, `integral_opk`, **`ct_opk`**: for any `Cut` kernel `b` and `F` of period one,
  `∫₀¹ opk b F (z + t) dt = ∫_ℍ ct F (Im w) b(u(z, w)) dμ(w)`.
* `integral_ct_eq_zero`, **`integral_opk_eq_zero`**: no constant term in, none out, at every point.
* `ct_EE_zero`: for `f ∈ cusp`, `∫₀¹ EE f (x + iv) dx = 0` for a.e. `v > 0`.
* **`opk_ct_zero`**: for `f ∈ cusp` and every `y > 0`, `∫₀¹ opk b (EE f) (x + iy) dx = 0`.
* `opk_even`: `opk b` keeps even functions even.
* **`mem_cusp_of_rep`**: if `EE g = G` a.e. on `ℍ`, `G` measurable and even, and `∫₀^{½} G(x + iy) dx = 0` for a.e. `y > 0`,
  then `g ∈ cusp`. (J1's `KopE_mem_cusp` is the case `G = psiE f`.)

## What it teaches

Cuspidality is a property of the kernel's shape, not of the kernel: any point-pair kernel commutes with real translation, so
it averages constant terms and never creates one. The Laplacian, being the integral against the point-pair kernel `−b2`,
inherits this from the same two lines.

## What is not here

The operators themselves (modules 2 and 3).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK2

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile halfStrip uu uu_nonneg continuous_uu LocInt Cut inner_eq)
open RH.GravityLaw.ClassicalLimit (opk opk_smul crd upP integral_H)
open RH.WaveSystem.TrackD1 (cpt coe_cpt cpt_im cpt_re pseis pseisH pseisH_ae)
open RH.WaveSystem.TrackJ1 (tr tr_det tr_eq_cpt continuous_tr integral_tr_eq)
open RH.WaveSystem.TrackC2 (EvenF EE extE)
open scoped ENNReal Topology ComplexConjugate

variable {b : ℝ → ℝ}

/-! ## 1. Fubini for any cut-off kernel -/

theorem measurable_kernel (hb : Cut b) (z : ℍ) : Measurable fun w : ℍ => ((b (uu z w) : ℝ) : ℂ) :=
  (Complex.continuous_ofReal.comp (hb.1.comp (continuous_uu.comp
    (continuous_const.prodMk continuous_id)))).measurable

theorem opk_tr (F : ℍ → ℂ) (t : ℝ) (z : ℍ) :
    opk b F (tr t • z) = ∫ w : ℍ, F (tr t • w) * ((b (uu z w) : ℝ) : ℂ) := by
  rw [← opk_smul b F (tr_det t) z]; rfl

/-- **The Fubini integrand is integrable** on `(0, 1] × ℍ`, for any cut-off kernel. -/
theorem integrable_prod (hb : Cut b) {F : ℍ → ℂ} (hFm : Measurable F) (hF : LocInt F) (z : ℍ) :
    Integrable (fun p : ℝ × ℍ => F (tr p.1 • p.2) * ((b (uu z p.2) : ℝ) : ℂ))
      (((volume : Measure ℝ).restrict (Ioc 0 1)).prod volume) := by
  obtain ⟨M, -, hM⟩ := hb.bounded
  set B : Set ℍ := Metric.closedBall z 1 with hB
  set K : Set ℍ := (fun p : ℝ × ℍ => tr p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ B) with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall z 1)).image continuous_tr
  have hKm : MeasurableSet K := hK.measurableSet
  have hKi : ∫⁻ w in K, ‖F w‖ₑ < ⊤ := (hF K hK).2
  have hm1 : Measurable fun p : ℝ × ℍ => F (tr p.1 • p.2) := hFm.comp continuous_tr.measurable
  have hm2 : Measurable fun p : ℝ × ℍ => ((b (uu z p.2) : ℝ) : ℂ) := (measurable_kernel hb z).comp measurable_snd
  have hm : Measurable fun p : ℝ × ℍ => F (tr p.1 • p.2) * ((b (uu z p.2) : ℝ) : ℂ) := hm1.mul hm2
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
  have hGm : Measurable (K.indicator fun w => ‖F w‖ₑ) := hFm.enorm.indicator hKm
  have inner : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ w, ‖F (tr t • w) * ((b (uu z w) : ℝ) : ℂ)‖ₑ ≤
      ENNReal.ofReal M * ∫⁻ w in K, ‖F w‖ₑ := by
    intro t ht
    calc ∫⁻ w, ‖F (tr t • w) * ((b (uu z w) : ℝ) : ℂ)‖ₑ
        ≤ ∫⁻ w, ENNReal.ofReal M * K.indicator (fun w => ‖F w‖ₑ) (tr t • w) := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ B
          · have hk : tr t • w ∈ K := ⟨(t, w), ⟨Ioc_subset_Icc_self ht, hw⟩, rfl⟩
            rw [indicator_of_mem hk, enorm_mul, mul_comm]
            gcongr
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hM _ (uu_nonneg z w))
          · have hd : 1 < dist z w := by
              rw [hB, Metric.mem_closedBall, not_le, dist_comm] at hw; exact hw
            rw [hb.zero_of_dist hd]
            simp
      _ = ENNReal.ofReal M * ∫⁻ w, K.indicator (fun w => ‖F w‖ₑ) (tr t • w) :=
          lintegral_const_mul _ (hGm.comp (measurable_const_smul (tr t)))
      _ = ENNReal.ofReal M * ∫⁻ w in K, ‖F w‖ₑ := by
          rw [(measurePreserving_smul (tr t) (volume : Measure ℍ)).lintegral_comp hGm,
            lintegral_indicator hKm]
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ w, ‖F (tr (t, w).1 • (t, w).2) * ((b (uu z (t, w).2) : ℝ) : ℂ)‖ₑ
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal M * ∫⁻ w in K, ‖F w‖ₑ :=
        setLIntegral_mono' measurableSet_Ioc inner
    _ = ENNReal.ofReal M * (∫⁻ w in K, ‖F w‖ₑ) * volume (Ioc (0 : ℝ) 1) := setLIntegral_const _ _
    _ < ⊤ := by
        rw [Real.volume_Ioc]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKi) ENNReal.ofReal_lt_top

/-- **Fubini**: `∫₀¹ opk b F (z + t) dt = ∫_ℍ (∫₀¹ F(w + t) dt) b(u(z, w)) dμ(w)`. -/
theorem integral_opk (hb : Cut b) {F : ℍ → ℂ} (hFm : Measurable F) (hF : LocInt F) (z : ℍ) :
    ∫ t in (0 : ℝ)..1, opk b F (tr t • z) =
      ∫ w : ℍ, (∫ t in (0 : ℝ)..1, F (tr t • w)) * ((b (uu z w) : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [opk_tr]
  rw [integral_integral_swap (f := fun (t : ℝ) (w : ℍ) => F (tr t • w) * ((b (uu z w) : ℝ) : ℂ))
    (integrable_prod hb hFm hF z)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const]

/-- **The constant term through any cut-off kernel**: for `F` of period one,
`∫₀¹ opk b F (z + t) dt = ∫_ℍ ct F (Im w) · b(u(z, w)) dμ(w)`. -/
theorem ct_opk (hb : Cut b) {F : ℍ → ℂ} (hFm : Measurable F) (hF : LocInt F)
    (hper : ∀ x v : ℝ, 0 < v → F (cpt (x + 1) v) = F (cpt x v)) (z : ℍ) :
    ∫ t in (0 : ℝ)..1, opk b F (tr t • z) =
      ∫ w : ℍ, (∫ x in (0 : ℝ)..1, F (cpt x w.im)) * ((b (uu z w) : ℝ) : ℂ) := by
  rw [integral_opk hb hFm hF z]
  simp_rw [integral_tr_eq hper]

/-! ## 2. No constant term in, none out -/

/-- If `c v = 0` for a.e. `v > 0`, then `∫_ℍ c(Im w) b(u(z, w)) dμ(w) = 0`. -/
theorem integral_ct_eq_zero {c : ℝ → ℂ} (hc : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioi 0)), c v = 0) (z : ℍ) :
    ∫ w : ℍ, c w.im * ((b (uu z w) : ℝ) : ℂ) = 0 := by
  set G : ℝ × ℝ → ℂ := fun p => c p.2 * ((b (uu z ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) : ℝ) : ℂ) with hG
  have e : ∀ w : ℍ, c w.im * ((b (uu z w) : ℝ) : ℂ) = G (crd w) := by
    intro w
    simp only [hG, crd]
    congr 4
    exact (Complex.re_add_im (w : ℂ)).symm
  simp_rw [e]
  rw [integral_H]
  have h1 : ∀ᵐ v ∂(volume : Measure ℝ), 0 < v → c v = 0 := (ae_restrict_iff' measurableSet_Ioi).1 hc
  have h2 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.2 → c p.2 = 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae h1
  refine integral_eq_zero_of_ae ?_
  have hup : MeasurableSet upP := measurableSet_lt measurable_const measurable_snd
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hup] with p hp hpm
  have hp0 : 0 < p.2 := hpm
  simp only [hG, hp hp0, zero_mul, smul_zero, Pi.zero_apply]

/-- **No constant term in, no constant term out**, for any cut-off kernel. -/
theorem integral_opk_eq_zero (hb : Cut b) {F : ℍ → ℂ} (hFm : Measurable F) (hF : LocInt F)
    (hper : ∀ x v : ℝ, 0 < v → F (cpt (x + 1) v) = F (cpt x v))
    (hct : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioi 0)), ∫ x in (0 : ℝ)..1, F (cpt x v) = 0) (z : ℍ) :
    ∫ t in (0 : ℝ)..1, opk b F (tr t • z) = 0 := by
  rw [ct_opk hb hFm hF hper z]
  exact integral_ct_eq_zero hct z

theorem tr_cpt (t x : ℝ) {y : ℝ} (hy : 0 < y) : tr t • cpt x y = cpt (x + t) y := by
  rw [tr_eq_cpt, cpt_re hy, cpt_im hy]

/-- For `f ∈ cusp`, the full constant term of `EE f` vanishes at almost every height. -/
theorem ct_EE_zero {f : H} (hf : f ∈ RH.WaveSystem.cusp) :
    ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioi 0)), ∫ x in (0 : ℝ)..1, EE f (cpt x v) = 0 := by
  filter_upwards [(RH.WaveSystem.mem_cusp_iff f).1 hf, ae_restrict_mem measurableSet_Ioi] with v hv hv0
  rw [RH.WaveSystem.TrackJ1.ct_full_eq (RH.WaveSystem.TrackC2.even_EE f) hv0]
  have e : ∫ x in Ioo (0 : ℝ) (1 / 2), EE f (cpt x v) = RH.WaveSystem.TrackD1.ctHalf f v := rfl
  rw [e, hv, mul_zero]

/-- **A kernel applied to a cusp form has no constant term at any height.** -/
theorem opk_ct_zero (hb : Cut b) {f : H} (hf : f ∈ RH.WaveSystem.cusp) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, opk b (EE f) (cpt x y) = 0 := by
  have h := integral_opk_eq_zero hb (RH.WaveSystem.TrackC2.measurable_EE f) (RH.WaveSystem.TrackC2.locInt_EE f)
    (fun x v hv => RH.WaveSystem.TrackJ1.even_per (RH.WaveSystem.TrackC2.even_EE f) x hv) (ct_EE_zero hf) (cpt 0 y)
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [tr_cpt x 0 hy, zero_add]

/-- **A point-pair kernel keeps even functions even.** -/
theorem opk_even {F : ℍ → ℂ} (hF : EvenF F) : EvenF (opk b F) := by
  intro g z
  simp only [opk]
  rw [← integral_smul_eq_self (μ := volume) (fun w : ℍ => F w * ((b (uu (g • z : ℍ) w) : ℝ) : ℂ)) (g := g)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hF g w, RH.BilliardBound.uu_smul]

/-! ## 3. A cusp form from any measurable even representative -/

/-- **A class with an even representative of zero constant term is a cusp form.** If `EE g = G` a.e. on `ℍ`, `G` is
measurable and even, and `∫₀^{½} G(x + iy) dx = 0` for a.e. `y > 0`, then `g ∈ cusp`. -/
theorem mem_cusp_of_rep {g : H} {G : ℍ → ℂ} (hGm : Measurable G) (hGe : EvenF G) (hrep : EE g =ᵐ[volume] G)
    (hct : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi 0)), ∫ x in Ioo (0 : ℝ) (1 / 2), G (cpt x y) = 0) :
    g ∈ RH.WaveSystem.cusp := by
  rw [RH.WaveSystem.cusp, RH.WaveSystem.TrackD1.orthogonal_iff_forall]
  intro P
  have hint : ∫⁻ w in halfStrip, ‖G w‖ₑ * ‖P.h w.im‖ₑ ≠ ⊤ := by
    obtain ⟨R, M, -, -, hlow, hhigh, hM, -⟩ := RH.WaveSystem.TrackD1.enorm_window P
    have h := RH.WaveSystem.TrackD1.lintegral_strip_le g (RH.WaveSystem.TrackD1.measurable_h P).enorm
      (Real.exp_pos (-R)) hlow hhigh hM ENNReal.ofReal_ne_top
    have e : ∫⁻ w in halfStrip, ‖extE g w‖ₑ * ‖P.h w.im‖ₑ = ∫⁻ w in halfStrip, ‖G w‖ₑ * ‖P.h w.im‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hrep] with w hw
      have hw' : extE g w = G w := hw
      rw [hw']
    rwa [← e]
  have h := RH.WaveSystem.TrackD1.integral_tile_pseis_coord hGm hGe P hint
  have h0 : ∫ z in tile, conj (G z) * pseis P z = 0 := by
    rw [h]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hct] with y hy
    rw [integral_conj, hy, map_zero, zero_mul, smul_zero]
    rfl
  have hg : (g : ℍ → ℂ) =ᵐ[volume.restrict tile] G :=
    (RH.WaveSystem.TrackC2.coe_ae_EE g).trans (ae_restrict_of_ae hrep)
  rw [inner_eq _ _ (pseisH_ae P) hg]
  have h1 := congrArg conj h0
  rw [← integral_conj, map_zero] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, Complex.conj_conj, mul_comm]

end RH.WaveSystem.TrackK2
