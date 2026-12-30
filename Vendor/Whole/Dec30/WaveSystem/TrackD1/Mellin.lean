import Vendor.Whole.Dec30.WaveSystem.TrackD1.LatticeSum
import Vendor.Whole.Dec30.WaveSystem.TrackD2.Transform

/-!
# Layer 2c, Track D1: the pseudo-Eisenstein series as a wave packet of Eisenstein series

Step 3 of "2c: the Eisenstein transform" (`dag/plans/2026-12-30_wave_system.md`): for `σ > 1`,
`Ψ_P(z) = (1/2π) ∫ ĥ(σ + it) E(z, σ + it) dt` at every generic point (**`pseis_eq_integral`**), so almost everywhere.

**Tree hits used by name.**
* `RH.WaveSystem.TrackD2.hhat_inversion`, `integrable_hhat_line`, `differentiable_hhat` (`TrackD2/Transform.lean`, Track D2,
  built and checked): `k(u) = (1/2π) ∫ ĥ(σ + it) e^{(σ+it)u} dt`; `t ↦ ĥ(σ + it)` integrable.
* `tsum_strip_cpow` (`TrackD1/LatticeSum.lean`): `Σ_W 1_{strip}(gz)(Im gz)^s = E(z, s)` at generic `z`, `Re s > 1`.
* `eisW_lt_top` (`TrackD1/Pseis.lean`): the real series `eisW σ z` is finite at every point for `σ > 1`.
* `RH.WaveSystem.eisCont_eq` (`EisensteinLine.lean`); `RH.BilliardBound.generic`, `ae_generic`, `eisW`
  (`Vendor/Whole/Dec22/HartnollAdelic/`).

**Here.** `h_eq_integral` (Mellin inversion on heights), `term_eq_integral`, **`pseis_eq_integral`**, `ae_pseis_eq_integral`.

**What is not here.** `⟪Ψ_g, Ψ_h⟫` (`InnerLine.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackD1

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (W halfStrip measurableSet_halfStrip eisW generic ae_generic)
open RH.WaveSystem (Profile hhat)
open scoped ENNReal Topology ComplexConjugate Real

/-- `y^w = e^{w log y}` for `y > 0`. -/
theorem ofReal_cpow_eq_exp {y : ℝ} (hy : 0 < y) (w : ℂ) : (y : ℂ) ^ w = cexp (w * Real.log y) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le, mul_comm]

/-- **Mellin inversion on heights**: `h(y) = (1/2π) ∫ ĥ(σ + it) y^{σ+it} dt` for `y > 0`. -/
theorem h_eq_integral (P : Profile) (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    P.h y = (1 / (2 * π) : ℂ) * ∫ t : ℝ, hhat P ((σ : ℂ) + t * I) * (y : ℂ) ^ ((σ : ℂ) + t * I) := by
  rw [Profile.h, RH.WaveSystem.TrackD2.hhat_inversion P σ (Real.log y)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [ofReal_cpow_eq_exp hy]

/-- The `t`-integrand of one term: `ĥ(σ + it) 1_{strip}(gz) (Im gz)^{σ+it}`. -/
def jterm (P : Profile) (σ : ℝ) (z : ℍ) (g : W) (t : ℝ) : ℂ :=
  hhat P ((σ : ℂ) + t * I) * halfStrip.indicator (fun w : ℍ => ((w.im : ℝ) : ℂ) ^ ((σ : ℂ) + t * I)) (g • z)

theorem term_eq_integral (P : Profile) (σ : ℝ) (z : ℍ) (g : W) :
    halfStrip.indicator (fun w : ℍ => P.h w.im) (g • z) = (1 / (2 * π) : ℂ) * ∫ t : ℝ, jterm P σ z g t := by
  by_cases hg : g • z ∈ halfStrip
  · rw [indicator_of_mem hg, h_eq_integral P σ (g • z).im_pos]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    rw [jterm, indicator_of_mem hg]
  · rw [indicator_of_notMem hg]
    have : ∀ t, jterm P σ z g t = 0 := fun t => by rw [jterm, indicator_of_notMem hg, mul_zero]
    simp [this]

theorem continuous_hhat_line (P : Profile) (σ : ℝ) : Continuous fun t : ℝ => hhat P ((σ : ℂ) + t * I) :=
  (RH.WaveSystem.TrackD2.differentiable_hhat P).continuous.comp (by fun_prop)

theorem continuous_jterm (P : Profile) (σ : ℝ) (z : ℍ) (g : W) : Continuous (jterm P σ z g) := by
  unfold jterm
  by_cases hg : g • z ∈ halfStrip
  · simp only [indicator_of_mem hg]
    refine (continuous_hhat_line P σ).mul ?_
    exact continuous_const.cpow (by fun_prop) fun _ => Or.inl (by simpa using (g • z).im_pos)
  · simp only [indicator_of_notMem hg, mul_zero]
    exact continuous_const

theorem enorm_jterm (P : Profile) (σ : ℝ) (z : ℍ) (g : W) (t : ℝ) :
    ‖jterm P σ z g t‖ₑ =
      ‖hhat P ((σ : ℂ) + t * I)‖ₑ * halfStrip.indicator (fun w : ℍ => ENNReal.ofReal (w.im ^ σ)) (g • z) := by
  unfold jterm
  rw [enorm_mul]
  congr 1
  by_cases hg : g • z ∈ halfStrip
  · rw [indicator_of_mem hg, indicator_of_mem hg, ← ofReal_norm,
      Complex.norm_cpow_eq_rpow_re_of_pos (g • z).im_pos]
    simp
  · rw [indicator_of_notMem hg, indicator_of_notMem hg, enorm_zero]

/-- **The pseudo-Eisenstein series is a wave packet of Eisenstein series**: for `σ > 1` and `z` generic,
`Ψ_P(z) = (1/2π) ∫ ĥ(σ + it) E(z, σ + it) dt`. -/
theorem pseis_eq_integral (P : Profile) {σ : ℝ} (hσ : 1 < σ) {z : ℍ} (hz : z ∈ generic) :
    pseis P z = (1 / (2 * π) : ℂ) * ∫ t : ℝ, hhat P ((σ : ℂ) + t * I) * RH.WaveSystem.eisCont z ((σ : ℂ) + t * I) := by
  have hmeas : ∀ g : W, AEStronglyMeasurable (jterm P σ z g) volume :=
    fun g => (continuous_jterm P σ z g).aestronglyMeasurable
  have hL : ∫⁻ t : ℝ, ‖hhat P ((σ : ℂ) + t * I)‖ₑ ≠ ⊤ :=
    (RH.WaveSystem.TrackD2.integrable_hhat_line P σ).2.ne
  have hfin : ∑' g : W, ∫⁻ t : ℝ, ‖jterm P σ z g t‖ₑ ≠ ⊤ := by
    have e : ∀ g : W, ∫⁻ t : ℝ, ‖jterm P σ z g t‖ₑ = (∫⁻ t : ℝ, ‖hhat P ((σ : ℂ) + t * I)‖ₑ) *
        halfStrip.indicator (fun w : ℍ => ENNReal.ofReal (w.im ^ σ)) (g • z) := by
      intro g
      simp_rw [enorm_jterm]
      refine lintegral_mul_const' _ _ ?_
      by_cases hg : g • z ∈ halfStrip
      · rw [indicator_of_mem hg]; exact ENNReal.ofReal_ne_top
      · rw [indicator_of_notMem hg]; exact ENNReal.zero_ne_top
    rw [tsum_congr e, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hL (eisW_lt_top hσ z).ne
  calc pseis P z
      = ∑' g : W, (1 / (2 * π) : ℂ) * ∫ t : ℝ, jterm P σ z g t := tsum_congr fun g => term_eq_integral P σ z g
    _ = (1 / (2 * π) : ℂ) * ∑' g : W, ∫ t : ℝ, jterm P σ z g t := tsum_mul_left
    _ = (1 / (2 * π) : ℂ) * ∫ t : ℝ, ∑' g : W, jterm P σ z g t := by rw [integral_tsum hmeas hfin]
    _ = _ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        have hre : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
        simp only [jterm]
        rw [tsum_mul_left, tsum_strip_cpow hre hz, RH.WaveSystem.eisCont_eq z hre]

/-- **Almost everywhere**, `Ψ_P = (1/2π) ∫ ĥ(σ + it) E(·, σ + it) dt` for `σ > 1`. -/
theorem ae_pseis_eq_integral (P : Profile) {σ : ℝ} (hσ : 1 < σ) :
    ∀ᵐ z : ℍ, pseis P z =
      (1 / (2 * π) : ℂ) * ∫ t : ℝ, hhat P ((σ : ℂ) + t * I) * RH.WaveSystem.eisCont z ((σ : ℂ) + t * I) := by
  filter_upwards [ae_generic] with z hz
  exact pseis_eq_integral P hσ hz

end RH.WaveSystem.TrackD1
