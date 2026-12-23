import Vendor.Whole.Dec22.HartnollAdelic.WaveEuler
import Theorems.Thm_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma

/-!
# The Mellin transform of Hartnoll–Yang's wave along `x = 0` is entire

For the wave `ψ` of `exists_hecke_wave`, `gx ψ y = ∂_x ψ(iy)` is its `x`-derivative on the imaginary axis.

* `fc_deriv_mul`: for a smooth periodic `f`, `fc f' n = 2πin fc f n`.
* `wave_gx_hasSum`: `∂_x ψ(iy) = ∑_{n ≥ 1} 4πin a_n(y)` (the Fourier series of `∂_x ψ` at `x = 0`, odd coefficients).
* `wave_gx_S`: `∂_x ψ(iy) = −y⁻² ∂_x ψ(i/y)` (the wave is invariant under `z ↦ −1/z`).
* `gx_bound`: `|∂_x ψ(iy)| ≤ D e^{−πy}` for `y ≥ 1`, from `a_n(y) = C₁ b(n) √y K(2πny)`, `|b(n)| ≤ n³` and the decay of `K`.
* `gx_isBigO_top`, `gx_isBigO_bot`: so `∂_x ψ(iy)` is `O(e^{−πy})` at `∞` and `O(y^c)` for every `c` at `0`.
* `mellin_gx_differentiable`: its Mellin transform `Λ(w) = ∫₀^∞ ∂_x ψ(iy) y^{w−1} dy` is entire.

On the proof path: `Λ(w)` is the completed `L`-function of the wave, `Λ(w) = G(w) L(w − ½)` with `G` a product of `Γ` factors
(`WaveNoGlue.lean`). Being entire, it rules out the Eisenstein eigenvalues that a GL₁ glue of Hartnoll–Yang's eq. 117 forces.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real Set Filter MeasureTheory Asymptotics Topology
open scoped MatrixGroups ContDiff

/-! ## 1. The derivative's Fourier coefficients -/

/-- For a smooth function of period one, `fc f' n = 2πin fc f n` at every `n`. -/
theorem fc_deriv_mul {f : ℝ → ℂ} (hper : Function.Periodic f 1) (hf : ContDiff ℝ ∞ f) (n : ℤ) :
    fc (deriv f) n = 2 * π * I * n * fc f n := by
  have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x => ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
  have hc : Continuous (deriv f) := by
    have := ContDiff.iterate_deriv 1 hf
    simpa using this.continuous
  by_cases hn : n = 0
  · subst hn
    rw [fc_eq_integral]
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
    have := hper 0
    rw [zero_add] at this
    rw [this, sub_self]
  · rw [fc_deriv hn (by simpa using hper 0) hd hc]
    field_simp [two_pi_I_n_ne_zero hn]

/-! ## 2. `∂_x ψ` on the imaginary axis -/

/-- `∂_x ψ(iy)`. -/
noncomputable def gx (ψ : ℂ → ℂ) (y : ℝ) : ℂ := deriv (fun x : ℝ => ψ ((x : ℂ) + (y : ℂ) * I)) 0

/-- **The Fourier series of `∂_x ψ` at `x = 0`**: `∂_x ψ(iy) = ∑_n 2πin a_n(y)` over `ℤ`. -/
theorem gx_hasSum_int {ψ : ℂ → ℂ} (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => 2 * π * I * n * coeffLine ψ n y) (gx ψ y) := by
  have hfc : ∀ m : ℤ, fc (slice ψ y) m = coeffLine ψ m y := fun m => by rw [fc_eq_integral]; rfl
  have hsl := contDiff_slice hsm hy
  have hper := slice_periodic hinv hy
  have hd1 : ContDiff ℝ ∞ (deriv (slice ψ y)) := by simpa using ContDiff.iterate_deriv 1 hsl
  have hd2 : ContDiff ℝ ∞ (deriv (deriv (slice ψ y))) := by simpa using ContDiff.iterate_deriv 2 hsl
  have hd3 : ContDiff ℝ ∞ (deriv (deriv (deriv (slice ψ y)))) := by simpa using ContDiff.iterate_deriv 3 hsl
  have hf' : ∀ x, HasDerivAt (deriv (slice ψ y)) (deriv (deriv (slice ψ y)) x) x := fun x =>
    ((hd1.differentiable (by simp)).differentiableAt).hasDerivAt
  have hf'' : ∀ x, HasDerivAt (deriv (deriv (slice ψ y))) (deriv (deriv (deriv (slice ψ y))) x) x := fun x =>
    ((hd2.differentiable (by simp)).differentiableAt).hasDerivAt
  have hper1 := periodic_deriv hper
  have h := hasSum_fc hper1 (periodic_deriv hper1) hf' hf'' hd3.continuous 0
  simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h
  have e : ∀ n : ℤ, fc (deriv (slice ψ y)) n = 2 * π * I * n * coeffLine ψ n y := fun n => by
    rw [fc_deriv_mul hper hsl, hfc]
  simp only [e] at h
  exact h

/-- **`∂_x ψ(iy) = ∑_{n ≥ 0} 4πi(n + 1) a_{n+1}(y)`**: the odd coefficients pair up. -/
theorem gx_hasSum {ψ : ℂ → ℂ} (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z)
    (hodd : ∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => 4 * π * I * ((n + 1 : ℕ) : ℂ) * coeffLine ψ ((n + 1 : ℕ) : ℤ) y) (gx ψ y) := by
  set f : ℤ → ℂ := fun n => 2 * π * I * n * coeffLine ψ n y with hf
  have hZ : HasSum f (gx ψ y) := gx_hasSum_int hsm hinv hy
  have hodd' : ∀ n : ℕ, f (-((n : ℤ) + 1)) = f ((n + 1 : ℕ) : ℤ) := by
    intro n
    simp only [hf]
    rw [wave_coeff_odd hsm hinv hodd hy]
    push_cast
    ring
  have hpair := hZ.nat_add_neg_add_one
  simp only [hodd'] at hpair
  have hinj : Function.Injective fun n : ℕ => ((n + 1 : ℕ) : ℤ) := fun a b h => by
    have : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := h
    omega
  have hS : Summable fun n : ℕ => f ((n + 1 : ℕ) : ℤ) := hZ.summable.comp_injective hinj
  set A := ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) with hA
  set g₀ : ℕ → ℂ := fun n => f (n : ℤ) with hg₀
  have hS0 : Summable g₀ := hZ.summable.comp_injective Nat.cast_injective
  have h0 : g₀ 0 = 0 := by simp [hg₀, hf]
  have htsum : ∑' n, g₀ n = A := by
    rw [hS0.tsum_eq_zero_add, h0, zero_add]
  have h2 := hS0.hasSum.add hS.hasSum
  rw [htsum] at h2
  have hgA : gx ψ y = A + A := hpair.unique h2
  have h3 : HasSum (fun n : ℕ => 2 * f ((n + 1 : ℕ) : ℤ)) (gx ψ y) := by
    rw [hgA, ← two_mul]
    exact hS.hasSum.mul_left 2
  refine h3.congr_fun fun n => ?_
  simp only [hf]
  push_cast
  ring

/-! ## 3. The relation from `z ↦ −1/z` -/

/-- **`∂_x ψ(iy) = −y⁻² ∂_x ψ(i/y)`.** -/
theorem gx_S {ψ : ℂ → ℂ} (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) {y : ℝ} (hy : 0 < y) :
    gx ψ y = -((y : ℂ) ^ 2)⁻¹ * gx ψ y⁻¹ := by
  have h1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast hsm 1
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  set u : ℝ → ℂ := fun x => (x : ℂ) + (y : ℂ) * I with hu
  have hu0 : u 0 ≠ 0 := by simp [hu, hyC, I_ne_zero]
  have hdu : HasDerivAt u 1 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).add_const ((y : ℂ) * I)
    simpa [hu] using this
  set m : ℝ → ℂ := fun x => (-(u x))⁻¹ with hm
  have hdm : HasDerivAt m (1 / (u 0) ^ 2) 0 := by
    have := (hdu.neg).inv (neg_ne_zero.2 hu0)
    rw [show (1 : ℂ) / (u 0) ^ 2 = -(-1) / (-(u 0)) ^ 2 by rw [neg_sq]; ring]
    exact this
  have hm0 : m 0 = (0 : ℂ) + ((y⁻¹ : ℝ) : ℂ) * I := by
    simp only [hm, hu, Complex.ofReal_zero, zero_add, Complex.ofReal_inv]
    apply inv_eq_of_mul_eq_one_right
    calc -((y : ℂ) * I) * ((y : ℂ)⁻¹ * I) = -((y : ℂ) * (y : ℂ)⁻¹) * (I * I) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hyC, I_mul_I]; ring
  have hmem : m 0 ∈ upper := by
    show 0 < (m 0).im
    rw [hm0]
    simp [inv_pos.2 hy]
  have hdiff : HasFDerivAt ψ (fderiv ℝ ψ (m 0)) (m 0) :=
    ((h1.differentiableOn (by simp)).differentiableAt (isOpen_upper.mem_nhds hmem)).hasFDerivAt
  have hcomp := hdiff.comp_hasDerivAt (0 : ℝ) hdm
  -- `ψ ∘ m` is `ψ` on the line, by `S`-invariance
  have heq : (fun x : ℝ => ψ (m x)) = fun x : ℝ => ψ ((x : ℂ) + (y : ℂ) * I) := by
    funext x
    have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simpa using hy
    have h := hinv ModularGroup.S ⟨(x : ℂ) + (y : ℂ) * I, hz⟩
    rw [UpperHalfPlane.modular_S_smul] at h
    exact h
  have hg : gx ψ y = fderiv ℝ ψ (m 0) (1 / (u 0) ^ 2) := by
    rw [gx, ← heq]
    exact hcomp.deriv
  -- `∂_x ψ(i/y)` is the derivative along the horizontal line through `m 0`
  have hline : HasDerivAt (fun x : ℝ => ψ ((x : ℂ) + ((y⁻¹ : ℝ) : ℂ) * I)) (fderiv ℝ ψ (m 0) 1) 0 := by
    have hl : HasDerivAt (fun x : ℝ => (x : ℂ) + ((y⁻¹ : ℝ) : ℂ) * I) 1 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).add_const (((y⁻¹ : ℝ) : ℂ) * I)
      simpa using this
    have hdiff' : HasFDerivAt ψ (fderiv ℝ ψ (m 0)) ((fun x : ℝ => (x : ℂ) + ((y⁻¹ : ℝ) : ℂ) * I) 0) := by
      convert hdiff using 1
      rw [hm0]
      simp
    exact hdiff'.comp_hasDerivAt (0 : ℝ) hl
  have hg' : gx ψ y⁻¹ = fderiv ℝ ψ (m 0) 1 := hline.deriv
  have hval : (1 : ℂ) / (u 0) ^ 2 = (-(y ^ 2)⁻¹ : ℝ) • (1 : ℂ) := by
    rw [Complex.real_smul, mul_one]
    simp only [hu, Complex.ofReal_zero, zero_add]
    rw [mul_pow, I_sq]
    push_cast
    field_simp
  rw [hg, hval, ContinuousLinearMap.map_smul, hg', Complex.real_smul]
  push_cast
  ring

/-! ## 4. Decay -/

theorem norm_prof_le (ν : ℂ) {c y : ℝ} (hcy : 1 ≤ c * y) (hy : 0 < y) :
    ‖prof ν c y‖ ≤ √y * (Real.exp (1 - c * y) * besselConst ν.re) := by
  rw [prof, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_besselKernel_le ν hcy) (Real.sqrt_nonneg _)

theorem besselConst_nonneg (σ : ℝ) : 0 ≤ besselConst σ := by
  unfold besselConst
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have : (0 : ℝ) < t := ht
  positivity

/-- **The series bound**: if `a_{n+1}(y) = C₁ b(n+1) prof ν (2π(n+1)) y` with `|b(n)| ≤ n³`, the series of `∂_x ψ(iy)` is at
most `D e^{−πy}` for `y ≥ 1`. -/
theorem series_bound (ν C₁ : ℂ) {b : ℕ → ℂ} (hb : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) :
    ∃ D : ℝ, ∀ y : ℝ, 1 ≤ y → ∀ {g : ℂ},
      HasSum (fun n : ℕ => 4 * π * I * ((n + 1 : ℕ) : ℂ) * (C₁ * b (n + 1) * prof ν (freq (n + 1)) y)) g →
      ‖g‖ ≤ D * Real.exp (-π * y) := by
  set r := Real.exp (-2 * π) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hsum : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 4 * r ^ n := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 4 (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]))
    have h2 := (summable_nat_add_iff 1).2 h
    have hr' : (0 : ℝ) < r := Real.exp_pos _
    refine (h2.div_const r).congr fun n => ?_
    push_cast
    rw [pow_succ]
    field_simp
    ring
  set S := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 * r ^ n
  refine ⟨4 * π * ‖C₁‖ * (Real.exp 1 * besselConst ν.re) * S, fun y hy g hg => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hB := besselConst_nonneg ν.re
  have hterm : ∀ n : ℕ, ‖4 * π * I * ((n + 1 : ℕ) : ℂ) * (C₁ * b (n + 1) * prof ν (freq (n + 1)) y)‖ ≤
      4 * π * ‖C₁‖ * (Real.exp 1 * besselConst ν.re) * Real.exp (-π * y) * (((n + 1 : ℕ) : ℝ) ^ 4 * r ^ n) := by
    intro n
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hfreq : freq ((n + 1 : ℕ) : ℤ) = 2 * π * ((n + 1 : ℕ) : ℝ) := by
      unfold freq
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have hcy : 1 ≤ freq ((n + 1 : ℕ) : ℤ) * y := by
      rw [hfreq]
      have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) * y := one_le_mul_of_one_le_of_one_le hn1 hy
      nlinarith [Real.pi_gt_three]
    have hp := norm_prof_le ν hcy hy0
    have hbn := hb (n + 1) (Nat.succ_pos n)
    -- `√y e^{1 − 2π(n+1)y} ≤ e · e^{−πy} r^n` for `y ≥ 1`
    have hexp : √y * Real.exp (1 - freq ((n + 1 : ℕ) : ℤ) * y) ≤ Real.exp 1 * Real.exp (-π * y) * r ^ n := by
      rw [hfreq, hr, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      have hs : √y ≤ Real.exp (π * y) := by
        have h1 : √y ≤ y := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
        have h2 : y ≤ Real.exp (π * y) := by
          have := Real.add_one_le_exp (π * y)
          nlinarith [Real.pi_gt_three]
        linarith
      calc √y * Real.exp (1 - 2 * π * ((n + 1 : ℕ) : ℝ) * y)
          ≤ Real.exp (π * y) * Real.exp (1 - 2 * π * ((n + 1 : ℕ) : ℝ) * y) :=
            mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
        _ = Real.exp (π * y + (1 - 2 * π * ((n + 1 : ℕ) : ℝ) * y)) := by rw [← Real.exp_add]
        _ ≤ Real.exp (1 + -π * y + (n : ℝ) * (-2 * π)) := by
            apply Real.exp_le_exp.2
            push_cast
            have := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ n by positivity)
            nlinarith [Real.pi_pos]
    have hnorm : ‖4 * π * I * ((n + 1 : ℕ) : ℂ) * (C₁ * b (n + 1) * prof ν (freq (n + 1)) y)‖ =
        4 * π * ((n + 1 : ℕ) : ℝ) * (‖C₁‖ * ‖b (n + 1)‖ * ‖prof ν (freq (n + 1)) y‖) := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one, Complex.norm_natCast]
      try push_cast
      try ring
    rw [hnorm]
    have hcast : (((n + 1 : ℕ) : ℤ)) = ((n : ℤ) + 1) := by push_cast; ring
    rw [show freq (n + 1) = freq ((n + 1 : ℕ) : ℤ) by rw [hcast]] at *
    calc 4 * π * ((n + 1 : ℕ) : ℝ) * (‖C₁‖ * ‖b (n + 1)‖ * ‖prof ν (freq ((n + 1 : ℕ) : ℤ)) y‖)
        ≤ 4 * π * ((n + 1 : ℕ) : ℝ) * (‖C₁‖ * ((n + 1 : ℕ) : ℝ) ^ 3 *
            (√y * (Real.exp (1 - freq ((n + 1 : ℕ) : ℤ) * y) * besselConst ν.re))) := by
          gcongr
          try exact_mod_cast hbn
      _ = 4 * π * ‖C₁‖ * besselConst ν.re * ((n + 1 : ℕ) : ℝ) ^ 4 *
            (√y * Real.exp (1 - freq ((n + 1 : ℕ) : ℤ) * y)) := by ring
      _ ≤ 4 * π * ‖C₁‖ * besselConst ν.re * ((n + 1 : ℕ) : ℝ) ^ 4 *
            (Real.exp 1 * Real.exp (-π * y) * r ^ n) := by gcongr
      _ = _ := by ring
  have hmaj : HasSum (fun n : ℕ => 4 * π * ‖C₁‖ * (Real.exp 1 * besselConst ν.re) * Real.exp (-π * y) *
      (((n + 1 : ℕ) : ℝ) ^ 4 * r ^ n)) (4 * π * ‖C₁‖ * (Real.exp 1 * besselConst ν.re) * Real.exp (-π * y) * S) :=
    hsum.hasSum.mul_left _
  have := tsum_of_norm_bounded hmaj hterm
  rw [hg.tsum_eq] at this
  linarith [show 4 * π * ‖C₁‖ * (Real.exp 1 * besselConst ν.re) * Real.exp (-π * y) * S =
    4 * π * ‖C₁‖ * (Real.exp 1 * besselConst ν.re) * S * Real.exp (-π * y) by ring]

end RH.BilliardBound
