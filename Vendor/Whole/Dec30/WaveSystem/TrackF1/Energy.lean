import Vendor.Whole.Dec30.WaveSystem.TrackF1.WaveEq

/-!
# Layer L3, Track F1, module 6: the conserved energy for dense data

**Tree hits used by name.**
* `TrackE1/HalfLine.lean`: `eisHalf`, **`norm_sq_Lp`** (`‖g‖² = ∫ ‖g‖²`). `TrackE1/Transform.lean`: `Hc`, `QcL`.
* `TrackE2/Transform.lean`: `re_inner_lap`, `inner_lap_ge` (the quadratic form of `Δ` on `Ψ_P` through the line integral): read;
  here the same form for `Δ − ¼` on the continuous subspace, through `eisHalf`.
* Module 4: `cosS`, `sinS`, `cosL_ae`, `sinL_ae`, `eisHalf_cosWave`, `eisHalf_sinWave`. Module 5: `Aqc`, **`eisHalf_Aqc`**,
  `memLp_abs_mul`, `wave`, `waveVel`, `wave_zero`, `waveVel_zero`.
* Mathlib: `Complex.sq_norm`, `Complex.normSq_apply`, `Real.sin_sq_add_cos_sq`, `L2.inner_def`,
  `LinearIsometryEquiv.inner_map_map`, `memLp_two_iff_integrable_sq_norm`, `Integrable.mono'`, `integral_add`.

**Here.** For `u(τ) = cosWave τ u₀ + sinWave τ v₀`, `u₀ = Ψ_P − c_P·1`, `v₀ = Ψ_R − c_R·1`, `û = eisHalf u`:
* `energy_density`: pointwise in the spectral variable, `t²|û(τ, t)|² + |û′(τ, t)|² = t²|û₀(t)|² + |v̂₀(t)|²`.
* **`energy_conservation`**: `∫_{t>0} t²|û(τ)|² + |û′(τ)|² dt` does not depend on `τ`.
* **`inner_Aqc`**: `⟪u₀, (Δ − ¼)u₀⟫ = ∫_{t>0} t² |û₀|² dt` (real, `≥ 0`).
* **`energy_norm`**: `‖u′(τ)‖² + ∫_{t>0} t² |û(τ, t)|² dt = ‖v₀‖² + Re⟪u₀, (Δ − ¼)u₀⟫`: kinetic plus potential energy is
  conserved, with the potential energy `‖√(Δ − ¼) u‖²` written in the spectral variable.

**What it teaches.** The energy of an automorphic wave on the continuous spectrum splits frequency by frequency: at each
spectral parameter `t` the pair `(t û, û′)` rotates by the angle `τt`, so `t²|û|² + |û′|²` is constant at every `t`
separately, not only after integration. Nothing leaks between frequencies, which is the precise sense in which the Eisenstein
transform diagonalises the wave group; scattering, the phase `φ(½ + it)`, enters only through how `û` sits on the line.

**What is not here.** The energy space as a Hilbert space and the translation representation (Track F2); the outgoing and
incoming subspaces and the scattering operator (L5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF1

open Complex MeasureTheory Set Filter
open RH.WaveSystem (Profile)
open RH.WaveSystem.TrackE1 (Hc QcL L2p eisHalf)
open scoped Real Topology ComplexConjugate

/-! ## 1. The energy density -/

/-- **The energy density is conserved at each frequency**: `t²|cF + sH|² + |−s t² F + cH|² = t²|F|² + |H|²` for
`c = cos τt`, `s = sin(τt)/t`, `t ≠ 0`. -/
theorem energy_density {t : ℝ} (ht : t ≠ 0) (τ : ℝ) (F H : ℂ) :
    t ^ 2 * ‖cosS τ t * F + sinS τ t * H‖ ^ 2 + ‖-(sinS τ t * (((t ^ 2 : ℝ) : ℂ) * F)) + cosS τ t * H‖ ^ 2 =
      t ^ 2 * ‖F‖ ^ 2 + ‖H‖ ^ 2 := by
  simp only [cosS, sinS, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have h3 : Real.cos (τ * t) ^ 2 + (Real.sin (τ * t) / t) ^ 2 * t ^ 2 = 1 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ht)]
    linarith [Real.sin_sq_add_cos_sq (τ * t)]
  linear_combination (t ^ 2 * (F.re * F.re + F.im * F.im) + (H.re * H.re + H.im * H.im)) * h3

/-! ## 2. The wave in the spectral variable -/

theorem eisHalf_wave_ae (P R : Profile) (τ : ℝ) :
    (eisHalf (wave P R τ) : ℝ → ℂ) =ᵐ[μp]
      fun t => cosS τ t * eisHalf (QcL P) t + sinS τ t * eisHalf (QcL R) t := by
  rw [wave, map_add, eisHalf_cosWave, eisHalf_sinWave]
  filter_upwards [Lp.coeFn_add (cosL τ (eisHalf (QcL P))) (sinL τ (eisHalf (QcL R))), cosL_ae τ (eisHalf (QcL P)),
    sinL_ae τ (eisHalf (QcL R))] with t h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

theorem eisHalf_waveVel_ae (P R : Profile) (τ : ℝ) :
    (eisHalf (waveVel P R τ) : ℝ → ℂ) =ᵐ[μp]
      fun t => -(sinS τ t * (((t ^ 2 : ℝ) : ℂ) * eisHalf (QcL P) t)) + cosS τ t * eisHalf (QcL R) t := by
  rw [waveVel, map_add, map_neg, eisHalf_cosWave, eisHalf_sinWave]
  filter_upwards [Lp.coeFn_add (-(sinL τ (eisHalf (Aqc P)))) (cosL τ (eisHalf (QcL R))),
    Lp.coeFn_neg (sinL τ (eisHalf (Aqc P))), sinL_ae τ (eisHalf (Aqc P)), cosL_ae τ (eisHalf (QcL R)),
    eisHalf_Aqc P] with t h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.neg_apply, h3, h4, h5]

/-! ## 3. Conservation -/

/-- **Energy conservation, spectrally**: `∫_{t>0} t²|û(τ)|² + |û′(τ)|² dt = ∫_{t>0} t²|û₀|² + |v̂₀|² dt` for every `τ`. -/
theorem energy_conservation (P R : Profile) (τ : ℝ) :
    ∫ t, (t ^ 2 * ‖eisHalf (wave P R τ) t‖ ^ 2 + ‖eisHalf (waveVel P R τ) t‖ ^ 2) ∂μp =
      ∫ t, (t ^ 2 * ‖eisHalf (QcL P) t‖ ^ 2 + ‖eisHalf (QcL R) t‖ ^ 2) ∂μp := by
  refine integral_congr_ae ?_
  filter_upwards [eisHalf_wave_ae P R τ, eisHalf_waveVel_ae P R τ, ae_restrict_mem measurableSet_Ioi] with t h1 h2 h3
  rw [h1, h2]
  exact energy_density (ne_of_gt h3) τ _ _

theorem integrable_sq_norm (F : L2p) : Integrable (fun t => ‖F t‖ ^ 2) μp :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)

theorem integrable_sq_mul (P : Profile) : Integrable (fun t => t ^ 2 * ‖eisHalf (QcL P) t‖ ^ 2) μp := by
  refine (memLp_abs_mul P).integrable_sq.congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [mul_pow, sq_abs]

theorem integrable_sq_mul_wave (P R : Profile) (τ : ℝ) :
    Integrable (fun t => t ^ 2 * ‖eisHalf (wave P R τ) t‖ ^ 2) μp := by
  refine ((integrable_sq_mul P).add (integrable_sq_norm (eisHalf (QcL R)))).mono'
    ((continuous_pow 2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
  filter_upwards [eisHalf_wave_ae P R τ, eisHalf_waveVel_ae P R τ, ae_restrict_mem measurableSet_Ioi] with t h1 h2 h3
  have he := energy_density (ne_of_gt h3) τ (eisHalf (QcL P) t) (eisHalf (QcL R) t)
  rw [← h1, ← h2] at he
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
  nlinarith [sq_nonneg ‖eisHalf (waveVel P R τ) t‖]

/-- **The potential energy at time `0`**: `⟪u₀, (Δ − ¼)u₀⟫ = ∫_{t>0} t²|û₀|² dt`. -/
theorem inner_Aqc (P : Profile) :
    inner ℂ (QcL P) (Aqc P) = ((∫ t, t ^ 2 * ‖eisHalf (QcL P) t‖ ^ 2 ∂μp : ℝ) : ℂ) := by
  rw [← eisHalf.inner_map_map, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [eisHalf_Aqc P] with t ht
  rw [ht, RCLike.inner_apply, mul_assoc, Complex.mul_conj']
  push_cast
  ring

theorem re_inner_Aqc (P : Profile) :
    (inner ℂ (QcL P) (Aqc P)).re = ∫ t, t ^ 2 * ‖eisHalf (QcL P) t‖ ^ 2 ∂μp := by
  rw [inner_Aqc, Complex.ofReal_re]

/-- **Kinetic plus potential energy is conserved**:
`‖u′(τ)‖² + ∫_{t>0} t²|û(τ, t)|² dt = ‖v₀‖² + Re⟪u₀, (Δ − ¼)u₀⟫` for every `τ`. -/
theorem energy_norm (P R : Profile) (τ : ℝ) :
    ‖waveVel P R τ‖ ^ 2 + ∫ t, t ^ 2 * ‖eisHalf (wave P R τ) t‖ ^ 2 ∂μp =
      ‖QcL R‖ ^ 2 + (inner ℂ (QcL P) (Aqc P)).re := by
  have hv : ‖waveVel P R τ‖ ^ 2 = ∫ t, ‖eisHalf (waveVel P R τ) t‖ ^ 2 ∂μp := by
    rw [← eisHalf.norm_map, TrackE1.norm_sq_Lp]
  have hr : ‖QcL R‖ ^ 2 = ∫ t, ‖eisHalf (QcL R) t‖ ^ 2 ∂μp := by
    rw [← eisHalf.norm_map, TrackE1.norm_sq_Lp]
  have h := energy_conservation P R τ
  rw [integral_add (integrable_sq_mul_wave P R τ) (integrable_sq_norm _),
    integral_add (integrable_sq_mul P) (integrable_sq_norm _)] at h
  rw [hv, hr, re_inner_Aqc]
  linarith

end RH.WaveSystem.TrackF1
