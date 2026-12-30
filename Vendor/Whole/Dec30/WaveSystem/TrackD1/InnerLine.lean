import Vendor.Whole.Dec30.WaveSystem.TrackD1.Mellin

/-!
# Layer 2c, Track D1: the inner product of two pseudo-Eisenstein series is half the line form

Step 3 of "2c: the Eisenstein transform" (`dag/plans/2026-12-30_wave_system.md`), the deliverable that assembly joins to
Track D2's `ipLine_eq`: for `σ > 1`, **`inner_pseis : ⟪Ψ_g, Ψ_h⟫ = ½ ipLine g h σ`**.

The route: replace `Ψ_g` by its wave packet `(1/2π) ∫ ĝ(σ + it) E(·, σ + it) dt` (`ae_pseis_eq_integral`), exchange the
`t`-integral with the tile integral (Fubini: `‖E(z, σ + it)‖` is bounded where `Ψ_h ≠ 0`), evaluate each tile integral by
the unfolding (`integral_tile_Es_pseis_of_one_lt`: `½(ĥ(1 − s̄) + conj φ(s) ĥ(s̄))`), and read the two terms: the first is
`∫ conj k_g k_h e^{−u} du` by Mellin inversion of `h` on the line `1 − σ` (`parseval_line`), the second is the `φ`-term of
`ipLine` after `t ↦ −t` and `conj φ(σ − it) = φ(σ + it)`.

**Tree hits used by name.**
* `ae_pseis_eq_integral`, `continuous_hhat_line` (`TrackD1/Mellin.lean`); `integral_tile_Es_pseis_of_one_lt`
  (`TrackD1/Inner.lean`); `norm_eisensteinE_le`, `continuous_eisCont_line` (`TrackD1/LatticeSum.lean`); `pseisH_ae`,
  `norm_pseis_le_tile`, `pseis_eq_zero_of_im`, `exists_support`, `tile_verticalStrip`, `measurable_pseis`
  (`TrackD1/Pseis.lean`); `integrable_hhat_integrand` (`TrackD1/Inner.lean`).
* `RH.WaveSystem.TrackD2.hhat_inversion`, `norm_hhat_le`, `integrable_hhat_line` (`TrackD2/Transform.lean`).
* `RH.WaveSystem.ipLine`, `hhat` (`WaveSystem/Profile.lean`); `RH.Paths.Scattering.phi_conj_vendored`
  (`Vendor/Nov01/Scattering.lean`); `RH.WaveSystem.eisCont_eq` (`EisensteinLine.lean`); `RH.WaveSystem.TrackC2.Es_coe`;
  `RH.BilliardBound.inner_eq`.
* Mathlib: `integral_integral_swap`, `Integrable.mul_prod`, `Measure.quasiMeasurePreserving_fst`, `integral_neg_eq_self`.

**Here.** `parseval_line`, `phi_term`, `integrable_Phi`, **`inner_pseis`**.

**What is not here.** The move of the line to `Re s = ½` (Track D2, `ipLine_eq`) and the Plancherel assembly (step 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (W tile H halfStrip measurableSet_tile inner_eq)
open RH.WaveSystem (Profile hhat ipLine)
open RH.WaveSystem.TrackC2 (Es)
open RH.Paths.Scattering (phi eisensteinE)
open scoped ENNReal Topology ComplexConjugate Real

/-! ## 1. The first term: Mellin inversion on the line `1 − σ` -/

/-- **Parseval on two lines**: `(1/2π) ∫ conj ĝ(σ + it) ĥ(1 − σ + it) dt = ∫ conj k_g(u) k_h(u) e^{−u} du`. -/
theorem parseval_line (g h : Profile) (σ : ℝ) :
    (1 / (2 * π) : ℂ) * ∫ t : ℝ, conj (hhat g ((σ : ℂ) + t * I)) * hhat h (1 - conj ((σ : ℂ) + t * I)) =
      ∫ u : ℝ, conj (g.k u) * h.k u * (Real.exp (-u) : ℂ) := by
  have hline : ∀ t : ℝ, (1 : ℂ) - conj ((σ : ℂ) + t * I) = ((1 - σ : ℝ) : ℂ) + t * I := fun t => by
    apply Complex.ext <;> simp
  simp_rw [hline]
  -- the double integrand
  set F : ℝ × ℝ → ℂ := fun p => conj (g.k p.1) * cexp (-(((σ : ℂ) - p.2 * I) * p.1)) *
    hhat h (((1 - σ : ℝ) : ℂ) + p.2 * I) with hF
  have hconj : ∀ t : ℝ, conj (hhat g ((σ : ℂ) + t * I)) =
      ∫ u : ℝ, conj (g.k u) * cexp (-(((σ : ℂ) - t * I) * u)) := by
    intro t
    rw [hhat, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    rw [map_neg, map_mul, Complex.conj_ofReal, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hcont : Continuous F := by
    refine ((Complex.continuous_conj.comp (g.smooth.continuous.comp continuous_fst)).mul (by fun_prop)).mul ?_
    exact (continuous_hhat_line h (1 - σ)).comp continuous_snd
  have hint : Integrable F (volume.prod volume) := by
    have h1 : Integrable (fun u : ℝ => (‖g.k u‖ * Real.exp (-σ * u) : ℝ)) volume := by
      have := (integrable_hhat_integrand g σ).norm
      refine this.congr (ae_of_all _ fun u => ?_)
      simp only [norm_mul, Complex.norm_exp]
      congr 2
      simp
    have h2 := (RH.WaveSystem.TrackD2.integrable_hhat_line h (1 - σ)).norm
    refine (h1.mul_prod h2).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [hF, norm_mul, RCLike.norm_conj, Complex.norm_exp]
    have hre : (-(((σ : ℂ) - p.2 * I) * p.1)).re = -σ * p.1 := by simp
    rw [hre]
  calc (1 / (2 * π) : ℂ) * ∫ t : ℝ, conj (hhat g ((σ : ℂ) + t * I)) * hhat h (((1 - σ : ℝ) : ℂ) + t * I)
      = (1 / (2 * π) : ℂ) * ∫ t : ℝ, ∫ u : ℝ, F (u, t) := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        rw [hconj, ← integral_mul_const]
    _ = (1 / (2 * π) : ℂ) * ∫ u : ℝ, ∫ t : ℝ, F (u, t) := by
        rw [integral_integral_swap (f := fun t u => F (u, t)) (hint.swap)]
    _ = ∫ u : ℝ, conj (g.k u) * (Real.exp (-u) : ℂ) *
          ((1 / (2 * π) : ℂ) * ∫ t : ℝ, hhat h (((1 - σ : ℝ) : ℂ) + t * I) *
            cexp ((((1 - σ : ℝ) : ℂ) + t * I) * u)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        have he : ∀ t : ℝ, F (u, t) = conj (g.k u) * (Real.exp (-u) : ℂ) *
            (hhat h (((1 - σ : ℝ) : ℂ) + t * I) * cexp ((((1 - σ : ℝ) : ℂ) + t * I) * u)) := by
          intro t
          have he' : cexp (-(((σ : ℂ) - t * I) * u)) =
              (Real.exp (-u) : ℂ) * cexp ((((1 - σ : ℝ) : ℂ) + t * I) * u) := by
            rw [Complex.ofReal_exp, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          simp only [hF, he']
          ring
        simp_rw [he]
        rw [integral_const_mul]
        ring
    _ = ∫ u : ℝ, conj (g.k u) * h.k u * (Real.exp (-u) : ℂ) := by
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        rw [← RH.WaveSystem.TrackD2.hhat_inversion h (1 - σ) u]
        ring

/-! ## 2. The second term: `t ↦ −t` -/

theorem phi_term (g h : Profile) (σ : ℝ) :
    ∫ t : ℝ, conj (hhat g ((σ : ℂ) + t * I)) * (conj (phi ((σ : ℂ) + t * I)) * hhat h (conj ((σ : ℂ) + t * I))) =
      ∫ t : ℝ, phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) * conj (hhat g ((σ : ℂ) - t * I)) := by
  rw [← integral_neg_eq_self (fun t : ℝ => phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) *
    conj (hhat g ((σ : ℂ) - t * I)))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have e1 : (σ : ℂ) + ((-t : ℝ) : ℂ) * I = conj ((σ : ℂ) + t * I) := by apply Complex.ext <;> simp
  have e2 : (σ : ℂ) - ((-t : ℝ) : ℂ) * I = (σ : ℂ) + t * I := by push_cast; ring
  simp only [e1, e2, RH.Paths.Scattering.phi_conj_vendored]
  ring

/-! ## 3. Fubini on the tile × the line -/

/-- The integrand of `⟪Ψ_g, Ψ_h⟫` after inserting the wave packet of `Ψ_g`. -/
def Phi (g h : Profile) (σ : ℝ) (z : ℍ) (t : ℝ) : ℂ :=
  conj (hhat g ((σ : ℂ) + t * I)) * (conj (RH.WaveSystem.eisCont z ((σ : ℂ) + t * I)) * pseis h z)

theorem integrable_Phi (g h : Profile) {σ : ℝ} (hσ : 1 < σ) :
    Integrable (Function.uncurry (Phi g h σ)) (((volume : Measure ℍ).restrict tile).prod volume) := by
  obtain ⟨R, -, hR⟩ := exists_support h
  obtain ⟨C, hC0, hC⟩ := norm_pseis_le_tile h
  set K : ℝ := EisensteinSeries.r ⟨⟨1 / 2, 1 / 2⟩, by norm_num⟩ ^ (-(2 * σ)) *
    ∑' v : Fin 2 → ℤ, ‖v‖ ^ (-(2 * σ)) with hK
  have hK0 : 0 ≤ K := by
    have := (EisensteinSeries.r_pos ⟨⟨(1 : ℝ) / 2, 1 / 2⟩, by norm_num⟩).le
    exact mul_nonneg (Real.rpow_nonneg this _) (tsum_nonneg fun v => Real.rpow_nonneg (norm_nonneg _) _)
  set M : ℝ := Real.exp R ^ σ * K * C with hM
  have hmeas : AEStronglyMeasurable (Function.uncurry (Phi g h σ)) (((volume : Measure ℍ).restrict tile).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable fun p : ℍ × ℝ => conj (hhat g ((σ : ℂ) + p.2 * I)) :=
      (Complex.continuous_conj.comp ((continuous_hhat_line g σ).comp continuous_snd)).measurable
    have h2 : Measurable fun p : ℍ × ℝ => conj (RH.WaveSystem.eisCont p.1 ((σ : ℂ) + p.2 * I)) :=
      (Complex.continuous_conj.comp (continuous_eisCont_line hσ)).measurable
    exact h1.mul (h2.mul ((measurable_pseis h).comp measurable_fst))
  have hdom : Integrable (fun p : ℍ × ℝ => (M : ℂ) * hhat g ((σ : ℂ) + p.2 * I))
      (((volume : Measure ℍ).restrict tile).prod volume) :=
    (integrable_const (M : ℂ)).mul_prod (RH.WaveSystem.TrackD2.integrable_hhat_line g σ)
  refine hdom.norm.mono' hmeas ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_tile)] with p hp
  simp only [Function.uncurry, Phi, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have hM0 : 0 ≤ M := by positivity
  rw [abs_of_nonneg hM0]
  by_cases hy : Real.exp R < p.1.im
  · rw [pseis_eq_zero_of_im h hR hy, norm_zero, mul_zero, mul_zero]
    positivity
  · push Not at hy
    have hre : 1 < ((σ : ℂ) + p.2 * I).re := by simpa using hσ
    have hE : ‖RH.WaveSystem.eisCont p.1 ((σ : ℂ) + p.2 * I)‖ ≤ Real.exp R ^ σ * K := by
      rw [RH.WaveSystem.eisCont_eq _ hre]
      have hb := norm_eisensteinE_le hre (by norm_num) (tile_verticalStrip hp)
      have hs : ((σ : ℂ) + p.2 * I).re = σ := by simp
      rw [hs] at hb
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ hK0)
      exact Real.rpow_le_rpow p.1.im_pos.le hy (by linarith)
    calc ‖hhat g ((σ : ℂ) + p.2 * I)‖ * (‖RH.WaveSystem.eisCont p.1 ((σ : ℂ) + p.2 * I)‖ * ‖pseis h p.1‖)
        ≤ ‖hhat g ((σ : ℂ) + p.2 * I)‖ * ((Real.exp R ^ σ * K) * C) := by
          gcongr
          exact hC _ hp
      _ = M * ‖hhat g ((σ : ℂ) + p.2 * I)‖ := by rw [hM]; ring

/-! ## 4. The inner product -/

/-- **The inner product of two pseudo-Eisenstein series is half the line form**: for `σ > 1`,
`⟪Ψ_g, Ψ_h⟫ = ½ ipLine g h σ = ½ (∫ conj k_g k_h e^{−u} du + (1/2π) ∫ φ(σ + it) ĥ_h(σ + it) conj ĥ_g(σ − it) dt)`. -/
theorem inner_pseis (g h : Profile) {σ : ℝ} (hσ : 1 < σ) :
    inner ℂ (pseisH g) (pseisH h) = (1 / 2) * ipLine g h σ := by
  set s : ℝ → ℂ := fun t => (σ : ℂ) + t * I with hs
  have hre : ∀ t : ℝ, 1 < (s t).re := fun t => by simpa [hs] using hσ
  -- the tile integral of each slice
  have hslice : ∀ t : ℝ, ∫ z in tile, Phi g h σ z t =
      conj (hhat g (s t)) * ((1 / 2) * (hhat h (1 - conj (s t)) + conj (phi (s t)) * hhat h (conj (s t)))) := by
    intro t
    simp only [Phi]
    rw [integral_const_mul, ← integral_tile_Es_pseis_of_one_lt (hre t) h]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [RH.WaveSystem.TrackC2.Es_coe, hs]
  have hint := integrable_Phi g h hσ
  -- the slices are integrable in `t`
  have hT : Integrable (fun t : ℝ => ∫ z in tile, Phi g h σ z t) := hint.integral_prod_right
  set P1 : ℝ → ℂ := fun t => conj (hhat g (s t)) * hhat h (1 - conj (s t)) with hP1
  set P2 : ℝ → ℂ := fun t => conj (hhat g (s t)) * (conj (phi (s t)) * hhat h (conj (s t))) with hP2
  have hP1i : Integrable P1 := by
    obtain ⟨C, hC0, hC⟩ := RH.WaveSystem.TrackD2.norm_hhat_le h (1 - σ) (1 - σ)
    have hline : ∀ t : ℝ, (1 : ℂ) - conj (s t) = ((1 - σ : ℝ) : ℂ) + t * I := fun t => by
      apply Complex.ext <;> simp [hs]
    have hg : Integrable fun t : ℝ => conj (hhat g (s t)) :=
      (RH.WaveSystem.TrackD2.integrable_hhat_line g σ).norm.mono'
        (Complex.continuous_conj.comp (continuous_hhat_line g σ)).aestronglyMeasurable
        (ae_of_all _ fun t => by simp [hs])
    refine (hg.mul_bdd (c := C) ?_ (ae_of_all _ fun t => ?_))
    · rw [show (fun t => hhat h (1 - conj (s t))) = fun t : ℝ => hhat h (((1 - σ : ℝ) : ℂ) + t * I) from
        funext fun t => by rw [hline]]
      exact (continuous_hhat_line h (1 - σ)).aestronglyMeasurable
    · rw [hline]
      refine (hC _ ⟨le_rfl, le_rfl⟩ t).trans ?_
      exact div_le_self hC0 (by nlinarith [sq_nonneg t])
  have hsum : ∀ t, ∫ z in tile, Phi g h σ z t = (1 / 2) * (P1 t + P2 t) := fun t => by
    rw [hslice]; simp only [hP1, hP2]; ring
  have hP12 : Integrable fun t => P1 t + P2 t := by
    have := hT.const_mul 2
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [hsum]; ring
  have hP2i : Integrable P2 := (hP12.sub hP1i).congr (ae_of_all _ fun t => by simp)
  calc inner ℂ (pseisH g) (pseisH h)
      = ∫ z in tile, pseis h z * conj (pseis g z) := inner_eq _ _ (pseisH_ae g) (pseisH_ae h)
    _ = ∫ z in tile, (1 / (2 * π) : ℂ) * ∫ t : ℝ, Phi g h σ z t := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_pseis_eq_integral g hσ)] with z hz
        have h2π : conj (1 / (2 * π) : ℂ) = 1 / (2 * π) := by
          rw [map_div₀, map_one, map_mul, Complex.conj_ofReal, map_ofNat]
        have e1 : ∫ t : ℝ, Phi g h σ z t =
            conj (∫ t : ℝ, hhat g ((σ : ℂ) + t * I) * RH.WaveSystem.eisCont z ((σ : ℂ) + t * I)) * pseis h z := by
          rw [← integral_conj, ← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          simp only [Phi, map_mul]
          ring
        rw [hz, e1, map_mul, h2π]
        ring
    _ = (1 / (2 * π) : ℂ) * ∫ t : ℝ, ∫ z in tile, Phi g h σ z t := by
        rw [integral_const_mul, integral_integral_swap hint]
    _ = (1 / (2 * π) : ℂ) * ∫ t : ℝ, (1 / 2) * (P1 t + P2 t) := by simp_rw [hsum]
    _ = (1 / 2) * ((1 / (2 * π) : ℂ) * ∫ t : ℝ, P1 t) + (1 / 2) * ((1 / (2 * π) : ℂ) * ∫ t : ℝ, P2 t) := by
        rw [integral_const_mul, integral_add hP1i hP2i]
        ring
    _ = (1 / 2) * ipLine g h σ := by
        rw [hP1, hP2]
        simp only [hs]
        rw [parseval_line g h σ, phi_term g h σ, ipLine]
        ring

end RH.WaveSystem.TrackD1
