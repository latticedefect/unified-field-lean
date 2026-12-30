import Vendor.Whole.Dec30.WindowAverage.WickWindow
import Vendor.Whole.Dec29.TrappedLight.PairPrimes

/-!
# The Frobenius latitudes in the window

Tom, 2026-12-30: "wire the frobenius latitudes into the window".

A window of spectral parameters (`RH.WindowAverage.window_hecke`) meets two kinds of Frobenius latitude.

* **Locked**: the beam's latitude moves with the spectral parameter, `θ = γ log p` (`RH.TrappedLight.beam_latitude`). Under Ramanujan
  and Petersson every table wave's frequency at `p` is such a beam's, with its own local rate `γ_p` (`RH.TrappedLight.rp_iff_rays`);
  **`frobenius_window`**: a window over that rate spreads the latitude by `H log p` and damps the frequency by `exp(−H² log² p/2)`.
* **Free**: across the waves of a family a latitude does not move with the spectral parameter; it is spread by Haar's law
  `(2/π) sin² θ` (`RH.HeckeAngleLaw.haar`; for one wave over the primes, `RH.PrimeLayer.stMoment_two`, `sky_turns_haar`).

**`window_locked_first`**, **`window_locked_second`**: the windowed means of `λ = 2 cos θ` and of `λ(p²) = (2 cos θ)² − 1` for a locked
latitude are `2 cos(γ₀ L) e^{−H² L²/2}` and `1 + 2 cos(2 γ₀ L) e^{−2 H² L²}`. **`wide_window_locked`**: as the window widens they go to
`0` and `1`: a locked latitude becomes uniform on the circle. **`haar_first`**, **`haar_second`**: for a free latitude both means are
`0`. **`locked_vs_free`**: the two kinds agree on `λ` and differ on `λ(p²)`, by 1.

That 1 at every prime is the even sector's obstacle: weighting by `L(1, sym² u) = ζ(2) Σ λ(n²)/n` puts `λ(p²)` in at every prime; for a
free latitude its mean is 0 and the sum converges, for the beam (the Eisenstein series, whose latitudes are locked) it is 1 at every
prime and the sum grows like `log` (join 420: the even sector's plain count was unstable). So the window sends the beam's Frobenius latitudes to the
uniform law and the waves' to Haar's, and the plain count can be taken over the waves only.

**What was there**, used by name: `RH.TrappedLight.rp_iff_rays`, `beam_latitude`, `RH.HeckeAngleLaw.haar`, PairPrimes' `cos_pow_haar`,
`W2`, `W4`, `cos_haar`; `RH.GravityLaw.WaveRamanujan.RamanujanPetersson`; join 423's `dens`, `window_exp`, `window_trapped`.

**Triviality.** The windowed means are `window_exp` twice; the Haar means are Wallis integrals. The content is the join: locked and
free latitudes, one window, and where they part.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WindowAverage

open Real MeasureTheory Filter Topology
open Complex hiding exp continuous_exp

/-- **Every table wave's Frobenius latitude is a beam's, and the window damps it**: under Ramanujan–Petersson, at each prime `p`
there is a local rate `γ` with `λ_p = λ_p(½ + iγ) = 2√p cos(γ log p)`, and the window over that rate multiplies it by
`exp(−H² log² p/2)`. -/
theorem frobenius_window (hRP : RH.GravityLaw.WaveRamanujan.RamanujanPetersson) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : RH.BilliardBound.HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {H : ℝ} (hH : 0 < H) :
    ∃ γ : ℝ, lam p = RH.LightCone.lam p (1 / 2 + γ * I) ∧ lam p = ((2 * √(p : ℝ) * Real.cos (γ * Real.log p) : ℝ) : ℂ) ∧
      ∫ x : ℝ, dens H x * RH.LightCone.lam p (1 / 2 + ((γ + x : ℝ) : ℂ) * I)
        = ((Real.exp (-(H ^ 2 * Real.log p ^ 2) / 2) : ℝ) : ℂ) * lam p := by
  obtain ⟨γ, hγ⟩ := RH.TrappedLight.rp_iff_rays.mp hRP ψ s lam h p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hb := RH.TrappedLight.beam_latitude hp0 γ
  refine ⟨γ, hγ, hγ.trans hb, ?_⟩
  rw [window_trapped hH hp0 γ, hγ, hb]
  push_cast; ring

/-- `2 cos x` of a real angle, as two exponentials. -/
theorem two_cos_exp (x : ℝ) : ((2 * Real.cos x : ℝ) : ℂ) = cexp (I * x) + cexp (-(I * x)) := by
  rw [ofReal_mul, ofReal_cos, Complex.cos]; push_cast
  rw [show I * (x : ℂ) = (x : ℂ) * I by ring, show -((x : ℂ) * I) = -(x : ℂ) * I by ring]; ring

/-- **A locked latitude, first moment**: the window over the rate averages `2 cos((γ₀ + s) L)` to `2 cos(γ₀ L) e^{−H² L²/2}`. -/
theorem window_locked_first {H : ℝ} (hH : 0 < H) (γ₀ L : ℝ) :
    ∫ x : ℝ, dens H x * ((2 * Real.cos ((γ₀ + x) * L) : ℝ) : ℂ)
      = ((2 * Real.cos (γ₀ * L) * Real.exp (-(H ^ 2 * L ^ 2) / 2) : ℝ) : ℂ) := by
  have e : ∀ x : ℝ, dens H x * ((2 * Real.cos ((γ₀ + x) * L) : ℝ) : ℂ)
      = cexp (I * (γ₀ * L : ℝ)) * (dens H x * cexp ((I * L) * x)) + cexp (-(I * (γ₀ * L : ℝ))) * (dens H x * cexp ((-(I * L)) * x)) := by
    intro x
    rw [two_cos_exp, mul_add]
    rw [show I * (((γ₀ + x) * L : ℝ) : ℂ) = I * (γ₀ * L : ℝ) + (I * L) * x by push_cast; ring,
      neg_add, Complex.exp_add, Complex.exp_add, neg_mul]
    ring
  simp_rw [e]
  rw [integral_add ((integrable_dens_exp hH _).const_mul _) ((integrable_dens_exp hH _).const_mul _),
    integral_const_mul, integral_const_mul, window_exp hH, window_exp hH]
  have q : (I * (L : ℂ)) ^ 2 = -(L : ℂ) ^ 2 := by ring_nf; rw [I_sq]; ring
  rw [neg_sq, q, ← add_mul, ← two_cos_exp]
  push_cast
  congr 2
  ring

/-- **A locked latitude, second moment**: the window averages `λ(p²) = (2 cos θ)² − 1` at `θ = (γ₀ + s) L` to
`1 + 2 cos(2 γ₀ L) e^{−2 H² L²}`. -/
theorem window_locked_second {H : ℝ} (hH : 0 < H) (γ₀ L : ℝ) :
    ∫ x : ℝ, dens H x * ((((2 * Real.cos ((γ₀ + x) * L)) ^ 2 - 1 : ℝ)) : ℂ)
      = ((1 + 2 * Real.cos (γ₀ * (2 * L)) * Real.exp (-(H ^ 2 * (2 * L) ^ 2) / 2) : ℝ) : ℂ) := by
  have e : ∀ x : ℝ, (((2 * Real.cos ((γ₀ + x) * L)) ^ 2 - 1 : ℝ) : ℂ) = 1 + ((2 * Real.cos ((γ₀ + x) * (2 * L)) : ℝ) : ℂ) := by
    intro x
    have : (2 * Real.cos ((γ₀ + x) * L)) ^ 2 - 1 = 1 + 2 * Real.cos ((γ₀ + x) * (2 * L)) := by
      rw [show (γ₀ + x) * (2 * L) = 2 * ((γ₀ + x) * L) by ring, Real.cos_two_mul]; ring
    rw [this]; push_cast; ring
  simp_rw [e, mul_add, mul_one]
  have hd : Integrable fun x : ℝ => dens H x := by
    have := integrable_dens_exp hH 0
    simpa using this
  have hd2 : Integrable fun x : ℝ => dens H x * ((2 * Real.cos ((γ₀ + x) * (2 * L)) : ℝ) : ℂ) := by
    have e2 : ∀ x : ℝ, dens H x * ((2 * Real.cos ((γ₀ + x) * (2 * L)) : ℝ) : ℂ)
        = cexp (I * (γ₀ * (2 * L) : ℝ)) * (dens H x * cexp ((I * (2 * L : ℝ)) * x))
          + cexp (-(I * (γ₀ * (2 * L) : ℝ))) * (dens H x * cexp ((-(I * (2 * L : ℝ))) * x)) := by
      intro x
      rw [two_cos_exp, mul_add]
      rw [show I * (((γ₀ + x) * (2 * L) : ℝ) : ℂ) = I * (γ₀ * (2 * L) : ℝ) + (I * (2 * L : ℝ)) * x by push_cast; ring,
        neg_add, Complex.exp_add, Complex.exp_add, neg_mul]
      ring
    simp_rw [e2]
    exact ((integrable_dens_exp hH _).const_mul _).add ((integrable_dens_exp hH _).const_mul _)
  rw [integral_add hd hd2, window_locked_first hH γ₀ (2 * L)]
  have h1 : ∫ x : ℝ, dens H x = 1 := by
    have := window_exp hH 0
    simpa using this
  rw [h1]
  push_cast; ring

/-- **A wide window makes a locked latitude uniform**: its windowed means of `λ` and `λ(p²)` go to `0` and `1` (for `L ≠ 0`). -/
theorem wide_window_locked (γ₀ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    Tendsto (fun H : ℝ => 2 * Real.cos (γ₀ * L) * Real.exp (-(H ^ 2 * L ^ 2) / 2)) atTop (𝓝 0) ∧
      Tendsto (fun H : ℝ => 1 + 2 * Real.cos (γ₀ * (2 * L)) * Real.exp (-(H ^ 2 * (2 * L) ^ 2) / 2)) atTop (𝓝 1) := by
  have key : ∀ M : ℝ, M ≠ 0 → Tendsto (fun H : ℝ => Real.exp (-(H ^ 2 * M ^ 2) / 2)) atTop (𝓝 0) := by
    intro M hM
    have hM2 : 0 < M ^ 2 / 2 := by positivity
    have h1 : Tendsto (fun H : ℝ => M ^ 2 / 2 * H ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).const_mul_atTop hM2
    have h2 : Tendsto (fun H : ℝ => -(H ^ 2 * M ^ 2) / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp h1).congr (fun H => by simp only [Function.comp]; ring)
    exact Real.tendsto_exp_atBot.comp h2
  constructor
  · simpa using (key L hL).const_mul (2 * Real.cos (γ₀ * L))
  · have := ((key (2 * L) (mul_ne_zero two_ne_zero hL)).const_mul (2 * Real.cos (γ₀ * (2 * L)))).const_add 1
    simpa using this

/-- **A free latitude, first moment**: under Haar's law the mean of `λ = 2 cos θ` is `0`. -/
theorem haar_first : ∫ θ in (0 : ℝ)..π, 2 * Real.cos θ * RH.HeckeAngleLaw.haar θ = 0 := by
  have h := RH.TrappedLight.cos_haar
  have e : ∀ θ : ℝ, 2 * Real.cos θ * RH.HeckeAngleLaw.haar θ = 2 * (Real.cos θ * RH.HeckeAngleLaw.haar θ) := fun θ => by ring
  simp only [e, intervalIntegral.integral_const_mul, h, mul_zero]

/-- **A free latitude, second moment**: under Haar's law the mean of `λ(p²) = (2 cos θ)² − 1` is `0`. -/
theorem haar_second : ∫ θ in (0 : ℝ)..π, ((2 * Real.cos θ) ^ 2 - 1) * RH.HeckeAngleLaw.haar θ = 0 := by
  have h2 := RH.TrappedLight.cos_pow_haar 2
  have h0 := RH.TrappedLight.cos_pow_haar 0
  rw [RH.TrappedLight.W2, show (2 : ℕ) + 2 = 4 by rfl, RH.TrappedLight.W4] at h2
  simp only [pow_zero, zero_add, one_mul, RH.TrappedLight.W2] at h0
  rw [intervalIntegral.integral_const] at h0
  have e : ∀ θ : ℝ, ((2 * Real.cos θ) ^ 2 - 1) * RH.HeckeAngleLaw.haar θ
      = 4 * (Real.cos θ ^ 2 * RH.HeckeAngleLaw.haar θ) - RH.HeckeAngleLaw.haar θ := fun θ => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, h2, h0]
  · have := Real.pi_pos.ne'; field_simp; ring
  · exact (Continuous.intervalIntegrable (by unfold RH.HeckeAngleLaw.haar; fun_prop) _ _).const_mul _
  · exact Continuous.intervalIntegrable (by unfold RH.HeckeAngleLaw.haar; fun_prop) _ _

/-- **Locked and free latitudes part at `λ(p²)`**: in a wide window both have mean `0` for `λ`; for `λ(p²)` the locked latitude
(the beam's) has mean `1`, the free one (a wave's, under Haar) `0`. -/
theorem locked_vs_free (γ₀ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    Tendsto (fun H : ℝ => 2 * Real.cos (γ₀ * L) * Real.exp (-(H ^ 2 * L ^ 2) / 2)) atTop
        (𝓝 (∫ θ in (0 : ℝ)..π, 2 * Real.cos θ * RH.HeckeAngleLaw.haar θ)) ∧
      Tendsto (fun H : ℝ => 1 + 2 * Real.cos (γ₀ * (2 * L)) * Real.exp (-(H ^ 2 * (2 * L) ^ 2) / 2)) atTop
        (𝓝 ((∫ θ in (0 : ℝ)..π, ((2 * Real.cos θ) ^ 2 - 1) * RH.HeckeAngleLaw.haar θ) + 1)) := by
  rw [haar_first, haar_second, zero_add]
  exact wide_window_locked γ₀ hL

end RH.WindowAverage
