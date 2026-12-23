import Vendor.Whole.Dec22.HartnollAdelic.WaveMellin

/-!
# The completed `L`-function of Hartnoll–Yang's wave

`Λ(w) = ∫₀^∞ ∂_x ψ(iy) y^{w−1} dy` (`mellin (gx ψ) w`).

* `mellin_prof`: the Mellin transform of the Bessel profile is `c^{−(w+½)} 2^{w−½} Γ((w + ½ + ν)/2) Γ((w + ½ − ν)/2)`.
* `HeckeWave.lambda` (`wave_lambda` for the wave of `exists_hecke_wave`): for every odd Hecke wave, `Λ` is entire
  (`∂_x ψ(iy)` is `O(e^{−πy})` at `∞` and, by `gx_S`, `O(y^c)` for every `c` at
  `0`), and for `Re w > 9/2`, `Λ(w) = 4πi C₁ (2π)^{−(w+½)} M(w + ½) L(w − ½)` with `L(u) = ∑ b(n) n^{−u}` and
  `M(z) = 2^{z−1} Γ((z + ν)/2) Γ((z − ν)/2)`, `ν = s − ½`.

* `mellin_gx_fe`, `HeckeWave.fe`: `Λ(w) = −Λ(2 − w)` (substituting `y ↦ 1/y` in `gx_S`), so `Λ(1) = 0`
  (`HeckeWave.lambda_one`); in `Λ(w) = G(w) L(w − ½)` the centre `w = 1` corresponds to `L` at `½`.

On the proof path: `Λ` continues the wave's `L`-function to the whole plane; `WaveNoGlue.lean` uses it to show that the
wave cannot carry the Eisenstein eigenvalues a GL₁ glue of Hartnoll–Yang's eq. 117 would force.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real Set Filter MeasureTheory Asymptotics Topology RH.Bessel.ArchBessel
open scoped MatrixGroups ContDiff

/-- `M(z) = 2^{z−1} Γ((z + ν)/2) Γ((z − ν)/2)`, the Mellin transform of `besselKernel ν`. -/
noncomputable def besselMellin (ν z : ℂ) : ℂ := (2 : ℂ) ^ (z - 1) * Complex.Gamma ((z + ν) / 2) * Complex.Gamma ((z - ν) / 2)

/-! ## 1. The Mellin transform of the profile -/

theorem prof_eq_smul (ν : ℂ) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    prof ν c t = (t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) • besselKernel ν (c * t) := by
  rw [prof, smul_eq_mul, ← Complex.ofReal_cpow ht.le, Real.sqrt_eq_rpow]

/-- **The Mellin transform of the Bessel profile.** -/
theorem mellin_prof (ν : ℂ) {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : |ν.re| < w.re + 1 / 2) :
    MellinConvergent (prof ν c) w ∧
      mellin (prof ν c) w = (c : ℂ) ^ (-(w + 1 / 2)) * besselMellin ν (w + 1 / 2) := by
  have hz : |ν.re| < (w + ((1 / 2 : ℝ) : ℂ)).re := by simpa using hw
  obtain ⟨hK1, hK2⟩ := mellin_besselKernel_eq_mul_Gamma_mul_Gamma ν (w + ((1 / 2 : ℝ) : ℂ)) hz
  have heq : EqOn (prof ν c) (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) • besselKernel ν (c * t)) (Ioi 0) :=
    fun t ht => prof_eq_smul ν c ht
  have hconv : MellinConvergent (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) • besselKernel ν (c * t)) w := by
    rw [MellinConvergent.cpow_smul, MellinConvergent.comp_mul_left hc]
    exact hK1
  have hmel : mellin (prof ν c) w = mellin (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) • besselKernel ν (c * t)) w :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [heq ht]
  refine ⟨?_, ?_⟩
  · unfold MellinConvergent at hconv ⊢
    refine hconv.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [heq ht]
  · rw [hmel, mellin_cpow_smul, mellin_comp_mul_left (fun t => besselKernel ν t) _ hc, hK2, smul_eq_mul,
      besselMellin]
    push_cast
    ring_nf

/-! ## 2. The integrals of the norms -/

/-- `∫_{y>0} ‖y^{w−1} prof ν c y‖ dy = c^{−(σ+½)} ∫_{t>0} t^{σ−½} ‖K(t)‖ dt`, `σ = Re w`. -/
theorem integral_norm_prof (ν : ℂ) {c : ℝ} (hc : 0 < c) (w : ℂ) :
    ∫ y in Ioi (0 : ℝ), ‖(y : ℂ) ^ (w - 1) • prof ν c y‖ =
      c ^ (-(w.re + 1 / 2)) * ∫ t in Ioi (0 : ℝ), t ^ (w.re - 1 / 2) * ‖besselKernel ν t‖ := by
  set h : ℝ → ℝ := fun t => t ^ (w.re - 1 / 2) * ‖besselKernel ν t‖ with hh
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ‖(y : ℂ) ^ (w - 1) • prof ν c y‖ = c ^ (-(w.re - 1 / 2)) * h (c * y) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, prof, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hh]
    simp only [sub_re, one_re]
    rw [Real.mul_rpow hc.le hy0.le, Real.sqrt_eq_rpow]
    rw [show c ^ (-(w.re - 1 / 2)) * (c ^ (w.re - 1 / 2) * y ^ (w.re - 1 / 2) * ‖besselKernel ν (c * y)‖) =
      (c ^ (-(w.re - 1 / 2)) * c ^ (w.re - 1 / 2)) * (y ^ (w.re - 1 / 2) * ‖besselKernel ν (c * y)‖) by ring]
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul, ← mul_assoc, ← Real.rpow_add hy0]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_comp_mul_left_Ioi h 0 hc, mul_zero, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Real.rpow_neg hc.le, Real.rpow_neg hc.le, ← mul_inv, ← Real.rpow_add_one hc.ne']
  ring_nf

theorem besselNormConst_nonneg (ν : ℂ) (σ : ℝ) : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ σ * ‖besselKernel ν t‖ :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (norm_nonneg _)

/-! ## 3. The wave -/

/-- `∑ b(n) n^{−u}` converges absolutely for `Re u > 4` when `|b(n)| ≤ n³`. -/
theorem summable_lseries {b : ℕ → ℂ} (hb0 : b 0 = 0) (hbn : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) {u : ℂ}
    (hu : 4 < u.re) : Summable fun n : ℕ => b n * (n : ℂ) ^ (-u) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (3 - u.re))
    (Real.summable_nat_rpow.2 (by linarith)) fun n => ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp [hb0]
    exact Real.rpow_nonneg le_rfl _
  · rw [norm_mul, Complex.norm_natCast_cpow_of_pos h, neg_re]
    have hn : (0 : ℝ) < n := by exact_mod_cast h
    calc ‖b n‖ * (n : ℝ) ^ (-u.re) ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ (-u.re) :=
          mul_le_mul_of_nonneg_right (hbn n h) (by positivity)
      _ = (n : ℝ) ^ (3 - u.re) := by
          rw [sub_eq_add_neg, Real.rpow_add hn]
          norm_cast

/-- **The functional equation**: `Λ(w) = −Λ(2 − w)` for every `w`, where `Λ(w) = ∫₀^∞ ∂_x ψ(iy) y^{w−1} dy`, for every
smooth `SL₂(ℤ)`-invariant `ψ`: substitute `y ↦ 1/y` in `∂_x ψ(iy) = −y⁻² ∂_x ψ(i/y)` (`gx_S`). -/
theorem mellin_gx_fe {ψ : ℂ → ℂ} (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) (w : ℂ) :
    mellin (gx ψ) w = -mellin (gx ψ) (2 - w) := by
  have hneg : ∀ (g : ℝ → ℂ) (u : ℂ), mellin (fun t => -g t) u = -mellin g u := fun g u => by
    simp only [mellin, smul_neg, integral_neg]
  have h1 : mellin (gx ψ) w = mellin (fun t : ℝ => (t : ℂ) ^ (-2 : ℂ) • -gx ψ t⁻¹) w := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only
    rw [gx_S hsm hinv ht0, Complex.cpow_neg, Complex.cpow_two, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h1, mellin_cpow_smul, hneg, mellin_comp_inv]
  congr 2
  ring

namespace HeckeWave

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
include h

/-- **The completed `L`-function of an odd Hecke wave.** With `ν = s − ½` and `C₁`, `b` from `HeckeWave.euler`: the
Mellin transform `Λ(w) = ∫₀^∞ ∂_x ψ(iy) y^{w−1} dy` is entire, and for `Re w > 9/2`
`Λ(w) = 4πi C₁ (2π)^{−(w+½)} M(w + ½) ∑ b(n) n^{−(w−½)}`, where `b(n) = C_n/C₁` are the wave's Hecke-normalised Fourier
coefficients and `M(z) = 2^{z−1} Γ((z + ν)/2) Γ((z − ν)/2)`. -/
theorem lambda : ∃ (C₁ : ℂ) (b : ℕ → ℂ),
    C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
    (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
    (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) ∧
    (∀ w : ℂ, 4 < w.re →
      ∏' p : Nat.Primes, (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹ = ∑' n : ℕ, b n * (n : ℂ) ^ (-w)) ∧
    (∀ w : ℂ, DifferentiableAt ℂ (mellin (gx ψ)) w) ∧
    ∀ w : ℂ, 9 / 2 < w.re →
      mellin (gx ψ) w = 4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin (s - 1 / 2) (w + 1 / 2) *
        ∑' n : ℕ, b n * (n : ℂ) ^ (-(w - 1 / 2)) := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hbn, heul⟩ := h.euler
  have hsm := h.smooth
  have hinv := h.inv
  have hodd := h.odd
  have hre := h.half
  set ν := s - 1 / 2 with hν
  have hνre : ν.re = 0 := by simp [hν, hre]
  have h1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast hsm 1
  -- the series of `∂_x ψ(iy)`
  have hser : ∀ y : ℝ, 0 < y →
      HasSum (fun n : ℕ => 4 * π * I * ((n + 1 : ℕ) : ℂ) * (C₁ * b (n + 1) * prof ν (freq (n + 1)) y)) (gx ψ y) := by
    intro y hy
    refine (gx_hasSum hsm hinv hodd hy).congr_fun fun n => ?_
    rw [hcoef (n + 1) (Nat.succ_pos n) y hy]
    push_cast
    rfl
  obtain ⟨D, hD⟩ := series_bound ν C₁ hbn
  have htop : gx ψ =O[atTop] fun t => Real.exp (-π * t) := by
    refine IsBigO.of_bound D (eventually_atTop.2 ⟨1, fun y hy => ?_⟩)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hD y hy (hser y (lt_of_lt_of_le one_pos hy))
  have hbot : ∀ c : ℝ, gx ψ =O[𝓝[>] 0] fun y : ℝ => y ^ c := by
    intro c
    have hpos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y := self_mem_nhdsWithin
    have ha : (fun y : ℝ => gx ψ y⁻¹) =O[𝓝[>] 0] fun y : ℝ => Real.exp (-π * y⁻¹) :=
      htop.comp_tendsto tendsto_inv_nhdsGT_zero
    have hb : (fun y : ℝ => Real.exp (-π * y⁻¹)) =O[𝓝[>] 0] fun y : ℝ => y ^ (c + 2) := by
      have := ((isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos (-(c + 2))).comp_tendsto
        tendsto_inv_nhdsGT_zero).isBigO
      refine this.congr' (Eventually.of_forall fun y => rfl) ?_
      filter_upwards [hpos] with y hy
      simp only [Function.comp]
      rw [Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv]
    have hcI : (fun y : ℝ => -((y : ℂ) ^ 2)⁻¹) =O[𝓝[>] 0] fun y : ℝ => y ^ (-2 : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hpos] with y hy
      rw [one_mul, norm_neg, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
        Real.norm_of_nonneg (Real.rpow_nonneg hy.le _), Real.rpow_neg hy.le]
      norm_cast
    have hprod := hcI.mul (ha.trans hb)
    refine (hprod.congr' ?_ ?_)
    · filter_upwards [hpos] with y hy
      exact (gx_S hsm hinv hy).symm
    · filter_upwards [hpos] with y hy
      rw [← Real.rpow_add hy]
      ring_nf
  have hcont : ContinuousOn (gx ψ) (Ioi 0) := by
    have hmap : Continuous fun y : ℝ => ((0 : ℝ), y) := continuous_const.prodMk continuous_id
    have := (continuousOn_px h1).comp hmap.continuousOn
      (fun y (hy : y ∈ Ioi (0 : ℝ)) => show (0 : ℝ) < ((0 : ℝ), y).2 from hy)
    exact this
  have hloc : LocallyIntegrableOn (gx ψ) (Ioi 0) := hcont.locallyIntegrableOn measurableSet_Ioi
  have hentire : ∀ w : ℂ, DifferentiableAt ℂ (mellin (gx ψ)) w := fun w =>
    mellin_differentiableAt_of_isBigO_rpow_exp (b := w.re - 1) Real.pi_pos hloc htop (hbot (-(w.re - 1)))
      (by linarith)
  refine ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hbn, heul, hentire, fun w hw => ?_⟩
  -- the Mellin transform, term by term
  set σ := w.re with hσ
  have hw' : |ν.re| < w.re + 1 / 2 := by rw [hνre, abs_zero]; linarith
  set k : ℕ → ℂ := fun n => 4 * π * I * ((n + 1 : ℕ) : ℂ) * (C₁ * b (n + 1)) with hk
  set c : ℕ → ℝ := fun n => freq (n + 1) with hc
  have hc_eq : ∀ n : ℕ, c n = 2 * π * ((n + 1 : ℕ) : ℝ) := fun n => by
    simp only [hc, freq]
    push_cast
    rw [abs_of_nonneg (by positivity)]
  have hcpos : ∀ n : ℕ, 0 < c n := fun n => by rw [hc_eq]; positivity
  set F : ℕ → ℝ → ℂ := fun n y => k n * ((y : ℂ) ^ (w - 1) • prof ν (c n) y) with hF
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n =>
    ((mellin_prof ν (hcpos n) hw').1).const_mul (k n)
  set J := ∫ t in Ioi (0 : ℝ), t ^ (σ - 1 / 2) * ‖besselKernel ν t‖ with hJ
  have hJ0 : 0 ≤ J := besselNormConst_nonneg ν _
  have hFnorm : ∀ n, ∫ y in Ioi (0 : ℝ), ‖F n y‖ = ‖k n‖ * (c n ^ (-(σ + 1 / 2)) * J) := fun n => by
    simp only [hF, norm_mul]
    rw [integral_const_mul, integral_norm_prof ν (hcpos n) w]
  have hmaj : Summable fun n : ℕ => 4 * π * ‖C₁‖ * J * (2 * π) ^ (-(σ + 1 / 2)) *
      ((n + 1 : ℕ) : ℝ) ^ (4 - (σ + 1 / 2)) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : 4 - (σ + 1 / 2) < -1))
    simpa using this
  have hFsum : Summable fun n => ∫ y in Ioi (0 : ℝ), ‖F n y‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_) hmaj
    rw [hFnorm]
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hkn : ‖k n‖ ≤ 4 * π * ‖C₁‖ * ((n + 1 : ℕ) : ℝ) ^ 4 := by
      simp only [hk, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one, Complex.norm_natCast]
      have := hbn (n + 1) (Nat.succ_pos n)
      calc 4 * π * ((n + 1 : ℕ) : ℝ) * (‖C₁‖ * ‖b (n + 1)‖)
          ≤ 4 * π * ((n + 1 : ℕ) : ℝ) * (‖C₁‖ * ((n + 1 : ℕ) : ℝ) ^ 3) := by gcongr
        _ = 4 * π * ‖C₁‖ * ((n + 1 : ℕ) : ℝ) ^ 4 := by ring
    have hcn : c n ^ (-(σ + 1 / 2)) = (2 * π) ^ (-(σ + 1 / 2)) * ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1 / 2)) := by
      rw [hc_eq, Real.mul_rpow (by positivity) hn1.le]
    rw [hcn]
    have hpow : ((n + 1 : ℕ) : ℝ) ^ (4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1 / 2)) =
        ((n + 1 : ℕ) : ℝ) ^ (4 - (σ + 1 / 2)) := by
      rw [← Real.rpow_add hn1]
      ring_nf
    have h4 : ((n + 1 : ℕ) : ℝ) ^ 4 = ((n + 1 : ℕ) : ℝ) ^ (4 : ℝ) := by norm_cast
    calc ‖k n‖ * ((2 * π) ^ (-(σ + 1 / 2)) * ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1 / 2)) * J)
        ≤ 4 * π * ‖C₁‖ * ((n + 1 : ℕ) : ℝ) ^ 4 * ((2 * π) ^ (-(σ + 1 / 2)) * ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1 / 2)) * J) :=
          mul_le_mul_of_nonneg_right hkn (by positivity)
      _ = 4 * π * ‖C₁‖ * J * (2 * π) ^ (-(σ + 1 / 2)) *
            (((n + 1 : ℕ) : ℝ) ^ (4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(σ + 1 / 2))) := by rw [h4]; ring
      _ = _ := by rw [hpow]
  have hHS := hasSum_integral_of_summable_integral_norm hFint hFsum
  -- the sum of the integrands is the Mellin integrand of `∂_x ψ`
  have hsumF : ∫ y in Ioi (0 : ℝ), ∑' n, F n y = mellin (gx ψ) w := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) < y := hy
    simp only [hF, smul_eq_mul]
    rw [← (hser y hy0).tsum_eq, ← tsum_mul_left]
    congr 1
    funext n
    simp only [hk, hc]
    ring
  rw [hsumF] at hHS
  -- each integral
  have hFn : ∀ n, ∫ y in Ioi (0 : ℝ), F n y = k n * ((c n : ℂ) ^ (-(w + 1 / 2)) * besselMellin ν (w + 1 / 2)) :=
    fun n => by
      simp only [hF]
      rw [integral_const_mul, ← (mellin_prof ν (hcpos n) hw').2]
      rfl
  simp only [hFn] at hHS
  rw [← hHS.tsum_eq]
  -- algebra: pull out the constants
  have hterm : ∀ n : ℕ, k n * ((c n : ℂ) ^ (-(w + 1 / 2)) * besselMellin ν (w + 1 / 2)) =
      (4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin ν (w + 1 / 2)) *
        (b (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(w - 1 / 2))) := by
    intro n
    have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [hc_eq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    have : ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(w + 1 / 2))) = ((n + 1 : ℕ) : ℂ) ^ (-(w - 1 / 2)) := by
      rw [Complex.ofReal_natCast]
      calc ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(w + 1 / 2))
          = ((n + 1 : ℕ) : ℂ) ^ (1 : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(w + 1 / 2)) := by rw [Complex.cpow_one]
        _ = ((n + 1 : ℕ) : ℂ) ^ ((1 : ℂ) + -(w + 1 / 2)) := (Complex.cpow_add _ _ hn0).symm
        _ = _ := by congr 1; ring
    simp only [hk]
    rw [← this]
    ring
  simp only [hterm]
  rw [tsum_mul_left]
  congr 1
  have hsum := summable_lseries hb0 hbn (u := w - 1 / 2) (by simp; linarith)
  rw [hsum.tsum_eq_zero_add]
  simp [hb0]

/-- **The functional equation of an odd Hecke wave's completed `L`-function**: `Λ(w) = −Λ(2 - w)` (`mellin_gx_fe`). -/
theorem fe (w : ℂ) : mellin (gx ψ) w = -mellin (gx ψ) (2 - w) :=
  mellin_gx_fe h.smooth h.inv w

/-- **The central value vanishes**: `Λ(1) = 0`, at `w = 1`, the fixed point of `w ↦ 2 − w`. -/
theorem lambda_one : mellin (gx ψ) 1 = 0 := by
  have := h.fe 1
  rw [show (2 : ℂ) - 1 = 1 by norm_num] at this
  linear_combination this / 2

end HeckeWave

/-- **The completed `L`-function of the wave**, for the wave of `exists_hecke_wave` (`HeckeWave.lambda`). -/
theorem wave_lambda : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (C₁ : ℂ) (b : ℕ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ (∃ p ∈ table, ψ (p.1 + p.2 * I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) ∧
    (∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) ∧
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧ s.re = 1 / 2 ∧
    C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
    (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
    (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) ∧
    (∀ w : ℂ, 4 < w.re →
      ∏' p : Nat.Primes, (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹ = ∑' n : ℕ, b n * (n : ℂ) ^ (-w)) ∧
    (∀ w : ℂ, DifferentiableAt ℂ (mellin (gx ψ)) w) ∧
    ∀ w : ℂ, 9 / 2 < w.re →
      mellin (gx ψ) w = 4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin (s - 1 / 2) (w + 1 / 2) *
        ∑' n : ℕ, b n * (n : ℂ) ^ (-(w - 1 / 2)) := by
  obtain ⟨ψ, s, lam, h, -⟩ := exists_heckeWave
  obtain ⟨C₁, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.lambda
  exact ⟨ψ, s, lam, C₁, b, h.smooth, h.ne, h.inv, h.odd, h.lap, h.half, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end RH.BilliardBound
