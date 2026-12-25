import Vendor.Whole.Dec25.SymSqEntire.Shimura.ZeroModeMellin
import Vendor.Whole.Dec22.HartnollAdelic.SymSqJoin
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Shimura's integral, piece 3: the zero mode of `ψ(4z) θ̄(z)`

`zeroMode : ZeroMode` (`Interface.lean`), nothing assumed: for an odd Hecke wave `ψ` and `Re u > 4`,

  `∫₀^∞∫₀¹ ψ(4z) θ̄(z) y^{u+1/2} dx dy/y² = 4 C₁ (8π)^{−u} archInt (s−½) u · ∑_k b(k²) k^{−2u}`.

On the strip the integrand is the double series over `(n, m) ∈ ℤ²` of
`e((4n − m²)x) · 2 c(n) besselKernel ν (8π|n|y) e^{−2πm²y} y^{u−1}` (`integrand_eq_tsum`), `c(n)` the coefficients of `ψ`.
The integrals of the absolute values are summable (`summable_integral_norm`): the term `(n, m)` is at most
`2|c(n)| |n|^{−(σ−1)} max(1, m²)⁻¹` times a constant, and `∑ |c(n)| |n|^{−τ} < ∞` for `τ > 1` because
`∑ |c(n)|² |n|^{−τ} < ∞` (Rankin). So sum and integral exchange; `∫₀¹` keeps `4n = m²`, that is
`(n, m) = (k², 2k)`, `k ∈ ℤ` (`integral_xWave`), where `8πn = 2πm²` and the integral in `y` is `archInt`.

**Used by name.** `HeckeWave.symSq_bridge`, `coeff_eq_of_prof` (`Vendor/Whole/Dec22/HartnollAdelic/SymSqJoin.lean`),
`HeckeWave.rankin_average` (`RankinAverage.lean`), `wave_hasSum`, `wave_coeff_odd` (`WaveEuler.lean`), `prof`, `freq`
(`WaveL.lean`), `yTerm` and its integrals (`ZeroModeMellin.lean`); Mathlib's `hasSum_jacobiTheta₂_term`,
`hasSum_integral_of_summable_integral_norm`. **New**: the exchange and the evaluation.

**What it uses of the wave.** Only that `ψ` is its odd Fourier series with Bessel profiles and square-summable
coefficients. Hecke's recursion is carried through from `symSq_bridge` and is not used in the evaluation. The proof uses
`Re u > 2` only, so the restriction `Re u > 4` of the interface is not needed (`unfolded_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex RH.BilliardBound RH.Bessel.ArchBessel MeasureTheory Set

/-! ## 1. The `x`-integral -/

/-- `e(Nx)`. -/
def xWave (N : ℤ) (x : ℝ) : ℂ := cexp (2 * Real.pi * I * N * x)

theorem norm_xWave (N : ℤ) (x : ℝ) : ‖xWave N x‖ = 1 := by
  rw [xWave, show 2 * Real.pi * I * N * x = ((2 * Real.pi * N * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem continuous_xWave (N : ℤ) : Continuous (xWave N) := by unfold xWave; fun_prop

theorem integrableOn_xWave (N : ℤ) : IntegrableOn (xWave N) (Ioo 0 1) :=
  ((continuous_xWave N).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem integral_norm_xWave (N : ℤ) : ∫ x in Ioo (0 : ℝ) 1, ‖xWave N x‖ = 1 := by
  simp [norm_xWave]

/-- Orthogonality on `[0, 1]`. -/
theorem integral_xWave (N : ℤ) : ∫ x in Ioo (0 : ℝ) 1, xWave N x = if N = 0 then 1 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with h
  · subst h
    simp [xWave]
  · have hc : (2 * Real.pi * I * N : ℂ) ≠ 0 := two_pi_I_n_ne_zero h
    unfold xWave
    rw [integral_exp_mul_complex hc]
    have e : (2 * Real.pi * I * N * ((1 : ℝ) : ℂ) : ℂ) = (N : ℤ) * (2 * Real.pi * I) := by push_cast; ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-! ## 2. The double series -/

/-- The conjugate of theta as a series. -/
theorem hasSum_conj_theta {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m : ℤ => (starRingEnd ℂ) (cexp (Real.pi * I * (m : ℂ) ^ 2 * (2 * z)))) ((starRingEnd ℂ) (theta z)) := by
  have h2 : 0 < (2 * z).im := by simpa using hz
  have h := hasSum_jacobiTheta₂_term 0 h2
  simp only [jacobiTheta₂_term, mul_zero, zero_add, ← jacobiTheta_eq_jacobiTheta₂] at h
  exact Complex.hasSum_conj'.2 (by simpa [theta] using h)

theorem conj_theta_term (m : ℤ) (x y : ℝ) :
    (starRingEnd ℂ) (cexp (Real.pi * I * (m : ℂ) ^ 2 * (2 * ((x : ℂ) + (y : ℂ) * I)))) =
      cexp (-(2 * Real.pi * I * (m : ℂ) ^ 2 * x)) * ((Real.exp (-(2 * Real.pi * (m : ℝ) ^ 2 * y)) : ℝ) : ℂ) := by
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast
  linear_combination (2 * Real.pi * (m : ℂ) ^ 2 * y) * I_sq

/-- The term `(n, m)`: `e((4n − m²)x) · 2c(n) besselKernel ν (8π|n|y) e^{−2πm²y} y^{u−1}`. -/
def zTerm (c : ℤ → ℂ) (ν u : ℂ) (q : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  xWave (4 * q.1 - q.2 ^ 2) p.1 *
    (2 * c q.1 * yTerm ν u (8 * Real.pi * |(q.1 : ℝ)|) (2 * Real.pi * (q.2 : ℝ) ^ 2) p.2)

theorem sqrt_four_mul_cpow {y : ℝ} (hy : 0 < y) (u : ℂ) :
    ((√(4 * y) : ℝ) : ℂ) * (y : ℂ) ^ (u + 1 / 2) / ((y ^ 2 : ℝ) : ℂ) = 2 * (y : ℂ) ^ (u - 1) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h4 : √(4 * y) = 2 * √y := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : ((√y : ℝ) : ℂ) = (y : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy.le]; norm_num
  have e : (y : ℂ) ^ (1 / 2 : ℂ) * (y : ℂ) ^ (u + 1 / 2) = (y : ℂ) ^ (u - 1) * (y : ℂ) ^ 2 := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hy0, ← Complex.cpow_add _ _ hy0]
    congr 1
    push_cast
    ring
  rw [h4, Complex.ofReal_mul, hs, Complex.ofReal_pow, div_eq_iff (pow_ne_zero 2 hy0), Complex.ofReal_ofNat]
  linear_combination 2 * e

section Wave

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} {c : ℤ → ℂ}

/-- On the strip the integrand is the double series. -/
theorem integrand_eq_tsum (h : HeckeWave ψ s lam)
    (hc : ∀ n : ℤ, ∀ y : ℝ, 0 < y → coeffLine ψ n y = c n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y)
    (u : ℂ) (p : ℝ × ℝ) (hy : 0 < p.2) :
    ψ (4 * toC p) * (starRingEnd ℂ) (theta (toC p)) * ((p.2 : ℂ) ^ (u + 1 / 2)) / ((p.2 ^ 2 : ℝ) : ℂ) =
      ∑' q : ℤ × ℤ, zTerm c (s - 1 / 2) u q p := by
  obtain ⟨x, y⟩ := p
  have hy' : 0 < y := hy
  have h1 := wave_hasSum h.smooth h.inv (y := 4 * y) (by positivity) (4 * x)
  have h2 := hasSum_conj_theta (z := toC (x, y)) (by simpa [toC] using hy')
  have e0 : 4 * toC (x, y) = ((4 * x : ℝ) : ℂ) + ((4 * y : ℝ) : ℂ) * I := by simp only [toC]; push_cast; ring
  rw [e0, ← h1.tsum_eq, ← h2.tsum_eq, tsum_mul_tsum_of_summable_norm h1.summable.norm h2.summable.norm,
    mul_div_assoc, ← tsum_mul_right]
  refine tsum_congr fun q => ?_
  obtain ⟨n, m⟩ := q
  have hK : freq n * (4 * y) = 8 * Real.pi * |(n : ℝ)| * y := by unfold freq; ring
  have hx : cexp (2 * Real.pi * I * n * ((4 * x : ℝ) : ℂ)) * cexp (-(2 * Real.pi * I * (m : ℂ) ^ 2 * x)) =
      xWave (4 * n - m ^ 2) x := by
    rw [xWave, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hs := sqrt_four_mul_cpow hy' u
  simp only [zTerm, yTerm, toC, conj_theta_term, hc n (4 * y) (by positivity), RH.BilliardBound.prof, hK]
  rw [← hx]
  rw [mul_div_assoc] at hs
  linear_combination (c n * besselKernel (s - 1 / 2) (8 * Real.pi * |(n : ℝ)| * y) *
    cexp (2 * Real.pi * I * n * ((4 * x : ℝ) : ℂ)) * cexp (-(2 * Real.pi * I * (m : ℂ) ^ 2 * x)) *
    ((Real.exp (-(2 * Real.pi * (m : ℝ) ^ 2 * y)) : ℝ) : ℂ)) * hs

/-! ## 3. Absolute convergence -/

/-- `|c(n)| |n|^{−τ}` is summable where `|c(n)|² |n|^{−τ}` is, for `τ > 1`. -/
theorem summable_of_sq {τ : ℝ} (hτ : 1 < τ) (hs : Summable fun n : ℤ => ‖c n‖ ^ 2 * |(n : ℝ)| ^ (-τ)) :
    Summable fun n : ℤ => ‖c n‖ * |(n : ℝ)| ^ (-τ) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.add (Real.summable_abs_int_rpow hτ))
  have h0 : 0 ≤ |(n : ℝ)| ^ (-τ) := by positivity
  nlinarith [mul_nonneg h0 (sq_nonneg (‖c n‖ - 1)), mul_nonneg h0 (sq_nonneg (‖c n‖))]

/-- `1` at `m = 0`, `1/m²` elsewhere. -/
def wt (m : ℤ) : ℝ := if m = 0 then 1 else 1 / (m : ℝ) ^ 2

theorem wt_nonneg (m : ℤ) : 0 ≤ wt m := by unfold wt; split_ifs <;> positivity

theorem summable_wt : Summable wt := by
  refine (Real.summable_one_div_int_pow.2 one_lt_two).congr_cofinite ?_
  refine Filter.eventually_cofinite.2 ((Set.finite_singleton (0 : ℤ)).subset fun m hm => ?_)
  by_contra h0
  exact hm (by simp only [wt, if_neg (show m ≠ 0 from h0)])

variable {ν u : ℂ}

theorem integrableOn_yPart (hν : ν.re = 0) (hu : 2 < u.re) (hc0 : c 0 = 0) (n m : ℤ) :
    IntegrableOn (fun y => 2 * c n * yTerm ν u (8 * Real.pi * |(n : ℝ)|) (2 * Real.pi * (m : ℝ) ^ 2) y) (Ioi 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc0]
  · have hn' : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    exact (integrableOn_yTerm (by rw [hν, abs_zero]; linarith) (by positivity) (by positivity)).const_mul _

theorem integral_norm_yPart_le (hν : ν.re = 0) (hu : 2 < u.re) (hc0 : c 0 = 0) (n m : ℤ) :
    ∫ y in Ioi (0 : ℝ), ‖2 * c n * yTerm ν u (8 * Real.pi * |(n : ℝ)|) (2 * Real.pi * (m : ℝ) ^ 2) y‖ ≤
      (‖c n‖ * |(n : ℝ)| ^ (-(u.re - 1))) * (2 * (absMellin ν u.re + absMellin ν (u.re - 1)) * wt m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc0]
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hpi := Real.pi_gt_three
  set a : ℝ := 8 * Real.pi * |(n : ℝ)| with ha
  have han : |(n : ℝ)| ≤ a := by rw [ha]; nlinarith
  have ha1 : 1 ≤ a := hn1.trans han
  have ha0 : 0 < a := by linarith
  have hM := absMellin_nonneg ν u.re
  have hM' := absMellin_nonneg ν (u.re - 1)
  have hp1 : a ^ (-(u.re - 1)) ≤ |(n : ℝ)| ^ (-(u.re - 1)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) han (by linarith)
  have hp0 : a ^ (-u.re) ≤ |(n : ℝ)| ^ (-(u.re - 1)) :=
    (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)).trans hp1
  have hN0 : 0 ≤ |(n : ℝ)| ^ (-(u.re - 1)) := by positivity
  have key : ∫ y in Ioi (0 : ℝ), ‖yTerm ν u a (2 * Real.pi * (m : ℝ) ^ 2) y‖ ≤
      |(n : ℝ)| ^ (-(u.re - 1)) * ((absMellin ν u.re + absMellin ν (u.re - 1)) * wt m) := by
    rcases eq_or_ne m 0 with rfl | hm
    · refine (integral_norm_yTerm_le (by rw [hν, abs_zero]; linarith) ha0 (by positivity)).trans ?_
      simp only [wt, if_true, mul_one]
      exact mul_le_mul hp0 (by linarith) hM hN0
    · have hm2 : 0 < (m : ℝ) ^ 2 := by positivity
      refine (integral_norm_yTerm_le' (by rw [hν, abs_zero]; linarith) ha0 (by positivity)).trans ?_
      have hw : (2 * Real.pi * (m : ℝ) ^ 2)⁻¹ ≤ wt m := by
        simp only [wt, if_neg hm, one_div]
        exact inv_anti₀ hm2 (by nlinarith)
      calc (2 * Real.pi * (m : ℝ) ^ 2)⁻¹ * (a ^ (-(u.re - 1)) * absMellin ν (u.re - 1))
          ≤ wt m * (|(n : ℝ)| ^ (-(u.re - 1)) * (absMellin ν u.re + absMellin ν (u.re - 1))) :=
            mul_le_mul hw (mul_le_mul hp1 (by linarith) hM' hN0) (by positivity) (wt_nonneg m)
        _ = _ := by ring
  simp_rw [norm_mul, Complex.norm_two]
  rw [integral_const_mul]
  calc 2 * ‖c n‖ * ∫ y in Ioi (0 : ℝ), ‖yTerm ν u a (2 * Real.pi * (m : ℝ) ^ 2) y‖
      ≤ 2 * ‖c n‖ * (|(n : ℝ)| ^ (-(u.re - 1)) * ((absMellin ν u.re + absMellin ν (u.re - 1)) * wt m)) := by gcongr
    _ = _ := by ring

theorem integrable_zTerm (hν : ν.re = 0) (hu : 2 < u.re) (hc0 : c 0 = 0) (q : ℤ × ℤ) :
    Integrable (zTerm c ν u q) ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
  Integrable.mul_prod (integrableOn_xWave _) (integrableOn_yPart hν hu hc0 q.1 q.2)

theorem summable_integral_norm (hν : ν.re = 0) (hu : 2 < u.re) (hc0 : c 0 = 0)
    (hs : Summable fun n : ℤ => ‖c n‖ ^ 2 * |(n : ℝ)| ^ (-(u.re - 1))) :
    Summable fun q : ℤ × ℤ =>
      ∫ p, ‖zTerm c ν u q p‖ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hS := (summable_of_sq (by linarith) hs).mul_of_nonneg
    (summable_wt.mul_left (2 * (absMellin ν u.re + absMellin ν (u.re - 1)))) (fun n => by positivity)
    (fun m => mul_nonneg (by have := absMellin_nonneg ν u.re; have := absMellin_nonneg ν (u.re - 1); positivity)
      (wt_nonneg m))
  refine Summable.of_nonneg_of_le (fun q => integral_nonneg fun p => norm_nonneg _) (fun q => ?_) hS
  have e : ∫ p, ‖zTerm c ν u q p‖ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) =
      ∫ y in Ioi (0 : ℝ), ‖2 * c q.1 * yTerm ν u (8 * Real.pi * |(q.1 : ℝ)|) (2 * Real.pi * (q.2 : ℝ) ^ 2) y‖ := by
    simp_rw [zTerm, norm_mul (xWave _ _)]
    rw [integral_prod_mul (fun x => ‖xWave (4 * q.1 - q.2 ^ 2) x‖)
      (fun y => ‖2 * c q.1 * yTerm ν u (8 * Real.pi * |(q.1 : ℝ)|) (2 * Real.pi * (q.2 : ℝ) ^ 2) y‖),
      integral_norm_xWave, one_mul]
  rw [e]
  exact integral_norm_yPart_le hν hu hc0 q.1 q.2

/-! ## 4. The evaluation -/

/-- The integral of the term `(n, m)`. -/
def zInt (c : ℤ → ℂ) (ν u : ℂ) (q : ℤ × ℤ) : ℂ :=
  (if 4 * q.1 - q.2 ^ 2 = 0 then 1 else 0) *
    ∫ y in Ioi (0 : ℝ), 2 * c q.1 * yTerm ν u (8 * Real.pi * |(q.1 : ℝ)|) (2 * Real.pi * (q.2 : ℝ) ^ 2) y

theorem integral_zTerm (q : ℤ × ℤ) :
    ∫ p, zTerm c ν u q p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) = zInt c ν u q := by
  unfold zTerm zInt
  rw [integral_prod_mul (fun x => xWave (4 * q.1 - q.2 ^ 2) x)
    (fun y => 2 * c q.1 * yTerm ν u (8 * Real.pi * |(q.1 : ℝ)|) (2 * Real.pi * (q.2 : ℝ) ^ 2) y), integral_xWave]

/-- `4n = m²` exactly at `(n, m) = (k², 2k)`. -/
def diagIdx (k : ℤ) : ℤ × ℤ := (k ^ 2, 2 * k)

theorem diagIdx_injective : Function.Injective diagIdx := fun a b h => by
  have := congrArg Prod.snd h
  simp only [diagIdx] at this
  omega

theorem support_zInt : Function.support (zInt c ν u) ⊆ Set.range diagIdx := by
  rintro ⟨n, m⟩ hq
  have h0 : 4 * n - m ^ 2 = 0 := by
    by_contra h
    exact hq (by simp [zInt, h])
  have h2 : (2 : ℤ) ∣ m := Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * n, by linarith⟩
  obtain ⟨k, rfl⟩ := h2
  exact ⟨k, Prod.ext (by simp only [diagIdx]; nlinarith) rfl⟩

theorem zInt_diag (hc0 : c 0 = 0) (k : ℤ) :
    zInt c ν u (diagIdx k) = 2 * c (k ^ 2) * (((8 * Real.pi * |((k ^ 2 : ℤ) : ℝ)| : ℝ) : ℂ) ^ (-u) * archInt ν u) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [zInt, diagIdx, hc0]
  have hk2 : 0 < ((k : ℝ)) ^ 2 := by positivity
  have habs : |((k ^ 2 : ℤ) : ℝ)| = (k : ℝ) ^ 2 := by push_cast; exact abs_of_pos hk2
  have e : 2 * Real.pi * ((2 * k : ℤ) : ℝ) ^ 2 = 8 * Real.pi * |((k ^ 2 : ℤ) : ℝ)| := by
    rw [habs]; push_cast; ring
  have h0 : 4 * (diagIdx k).1 - (diagIdx k).2 ^ 2 = 0 := by simp only [diagIdx]; ring
  rw [zInt, if_pos h0, one_mul]
  simp only [diagIdx]
  rw [integral_const_mul, e, integral_yTerm_diag ν u (by rw [habs]; positivity)]

theorem cpow_diag {k : ℕ} (hk : 0 < k) (u : ℂ) :
    ((8 * Real.pi * (k : ℝ) ^ 2 : ℝ) : ℂ) ^ (-u) = (8 * (Real.pi : ℂ)) ^ (-u) * (k : ℂ) ^ (-(2 * u)) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  congr 1
  · push_cast; rfl
  · rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), Complex.ofReal_natCast,
      ← Complex.cpow_add _ _ hk0]
    congr 1
    ring

/-- **The strip integral**, for `Re u > 2`, in the coefficients `c(n)`, `n ∈ ℤ`, of the wave. -/
theorem unfolded_eq (h : HeckeWave ψ s lam) {C₁ : ℂ} {b : ℕ → ℂ} (hc0 : c 0 = 0) (hb0 : b 0 = 0)
    (hc : ∀ n : ℤ, ∀ y : ℝ, 0 < y → coeffLine ψ n y = c n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y)
    (hcb : ∀ n : ℕ, 0 < n → c n = C₁ * b n) (hu : 2 < u.re)
    (hs : Summable fun n : ℤ => ‖c n‖ ^ 2 * |(n : ℝ)| ^ (-(u.re - 1))) :
    unfoldedIntegral ψ u =
      4 * C₁ * (8 * (Real.pi : ℂ)) ^ (-u) * archInt (s - 1 / 2) u * ∑' k : ℕ, b (k ^ 2) * (k : ℂ) ^ (-(2 * u)) := by
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  have hsum := hasSum_integral_of_summable_integral_norm (integrable_zTerm (c := c) hν hu hc0)
    (summable_integral_norm hν hu hc0 hs)
  simp only [integral_zTerm] at hsum
  have h1 : unfoldedIntegral ψ u =
      ∫ p, ∑' q, zTerm c (s - 1 / 2) u q p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, unfoldedIntegral]
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi) fun p hp =>
      integrand_eq_tsum h hc u p hp.2
  rw [← h1] at hsum
  have h2 : HasSum (fun k : ℤ => zInt c (s - 1 / 2) u (diagIdx k)) (unfoldedIntegral ψ u) :=
    (diagIdx_injective.hasSum_iff fun q hq => by
      by_contra h0
      exact hq (support_zInt h0)).2 hsum
  have h3 := h2.nat_add_neg
  have hz : zInt c (s - 1 / 2) u (diagIdx 0) = 0 := by rw [zInt_diag hc0]; simp [hc0]
  rw [hz, add_zero] at h3
  rw [← h3.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [zInt_diag hc0, hc0, hb0]
  · have e1 : c ((k : ℤ) ^ 2) = C₁ * b (k ^ 2) := by
      have := hcb (k ^ 2) (by positivity)
      push_cast at this
      exact this
    have e2 : (8 * Real.pi * |(((k : ℤ) ^ 2 : ℤ) : ℝ)| : ℝ) = 8 * Real.pi * (k : ℝ) ^ 2 := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
    rw [zInt_diag hc0, zInt_diag hc0, neg_sq, e1, e2, cpow_diag hk]
    ring

end Wave

/-! ## 5. The target -/

/-- **Piece 3 of Shimura's integral**, nothing assumed. -/
theorem zeroMode : ZeroMode := by
  intro ψ s lam h
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hbn, -, -⟩ := h.symSq_bridge
  obtain ⟨C, hC, -, -, hsumC, -⟩ := h.rankin_average
  refine ⟨C₁, b, hC1, hHR, hb0, hbp, hbn, fun u hu => ?_⟩
  refine unfolded_eq (c := fun n => if n = 0 then 0 else C n) h (by simp) hb0 (fun n y hy => ?_) (fun n hn => ?_)
    (by linarith) ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · have := wave_coeff_odd h.smooth h.inv h.odd hy 0
      rw [neg_zero] at this
      simp only [if_true, zero_mul]
      linear_combination this / 2
    · simp only [if_neg hn]
      exact hC n hn y hy
  · have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [if_neg hn']
    exact coeff_eq_of_prof hC hcoef hn
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hsumC (u.re - 1) (by linarith))
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [if_true, norm_zero]
      rw [zero_pow two_ne_zero, zero_mul]
      positivity
    · simp only [if_neg hn]
      exact le_rfl

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.unfolded_eq
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.zeroMode
