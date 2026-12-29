import Vendor.Whole.Dec29.ThroatNodes.LadderMoments
import Vendor.Nov02.BKPlancherel

/-!
# PlancherelN: the throat of every rank is the Fourier transform of `|Γ(n/4 + it/2)|²`

Tom 2026-12-29: "Rank-n Plancherel. Generalize the tree's rank-1 Mellin–Plancherel proof to the n-dimensional Gaussian; closes every
rank". The tree's `Vendor/Nov02/BKPlancherel.lean` proves `1/√cosh x = (√2/(4π√π)) ∫ |Γ(¼ + it/2)|² cos(xt) dt` from the Mellin transform
of the Gaussian `ξ`. Here the same route at every rank `n ≥ 1`, with `ξ` replaced by the radial profile of the `n`-dimensional Gaussian
on the half-line, `f_n(v) = v^{(n−1)/2} e^{−πv²}`:

* `rN n u = exp(−nu/2 − πe^{−2u})`, its log-variable form; `integrable_rN`.
* **`mellin_fN`**: `𝓜f_n(s) = Γℝ(s + (n − 1)/2)/2` (Mathlib's `mellin_cpow_smul` and the tree's `mellin_gaussian_vendored`), so
  **`fourier_psiN`**: `𝓕r_n(w) = Γℝ(n/2 + 2πiw)/2` and `norm_fourier_psiN`: `|𝓕r_n(w)| = (π^{−n/4}/2) |Γ(n/4 + iπw)|`.
* `norm_Gamma_line_le`: `(1 + y²)|Γ(σ + iy)| ≤ Γ(σ) + Γ(σ + 2)` (the tree's `CohnElkies.complexGamma_vertical_polynomial_bound`), so
  `integrable_fourier_psiN`.
* `psiN_parseval`: `∫ r_n(u + y) r_n(u) du = ∫ e^{2πiyw} |𝓕r_n(w)|² dw` (the tree's `integral_fourier_mul`, `fourier_translate`, Fourier inversion).
* **`autocorr_rN`**: `∫ r_n(u + y) r_n(u) du = (Γ(n/2)/2) π^{−n/2} 2^{−n/2} cosh(y)^{−n/2}`, in closed form from Mathlib's
  `integral_rpow_mul_exp_neg_mul_rpow`; no `n`-dimensional integral is needed.
* **`throatN_spectral_exp`**: `cosh(x)^{−n/2} = cN n ∫ e^{−ixt} |Γ(n/4 + it/2)|² dt` with `cN n = 2^{n/2}/(4π Γ(n/2))`. At `n = 1, 2, 4, 8` the
  constant is `√2/(4π√π)`, `1/2π`, `1/π`, `2/3π`, the constants of joins 265, 242 and 260.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open MeasureTheory Real Filter Topology RH.BerryKeating RH.BerryKeating.Plancherel
open scoped FourierTransform

variable {n : ℕ}

/-! ## 1. The log-variable ground state of rank `n` -/

/-- `r_n(u) = exp(−nu/2 − π e^{−2u})`: the profile `v^{(n−1)/2} e^{−πv²}` in the log variable, times `e^{−u/2}`. -/
def rN (n : ℕ) (u : ℝ) : ℝ := Real.exp (-((n : ℝ) / 2) * u - π * Real.exp (-2 * u))

/-- `ψ_n = r_n` as a complex function. -/
def psiN (n : ℕ) (u : ℝ) : ℂ := (rN n u : ℂ)

/-- The half-line profile `f_n(v) = v^{(n−1)/2} e^{−πv²}`. -/
def fN (n : ℕ) (v : ℝ) : ℂ := ((v ^ (((n : ℝ) - 1) / 2) * Real.exp (-π * v ^ 2) : ℝ) : ℂ)

theorem continuous_rN (n : ℕ) : Continuous (rN n) := by unfold rN; fun_prop

theorem continuous_psiN (n : ℕ) : Continuous (psiN n) := Complex.continuous_ofReal.comp (continuous_rN n)

theorem exp_neg_sq (u : ℝ) : Real.exp (-u) ^ 2 = Real.exp (-2 * u) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem rN_eq_comp (n : ℕ) (u : ℝ) :
    rN n u = (fun v : ℝ => v ^ ((n : ℝ) / 2 - 1) * Real.exp (-π * v ^ 2)) (Real.exp (-u)) * Real.exp (-u) := by
  simp only [rN]
  rw [← Real.exp_mul, exp_neg_sq, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

theorem integrable_rN (hn : 1 ≤ n) : Integrable (rN n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : IntegrableOn (fun v : ℝ => v ^ ((n : ℝ) / 2 - 1) * Real.exp (-π * v ^ 2)) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (by linarith)
  have := (integrable_Ioi_iff_exp_neg _).1 h
  exact this.congr (Eventually.of_forall fun u => (rN_eq_comp n u).symm)

theorem integrable_psiN (hn : 1 ≤ n) : Integrable (psiN n) := (integrable_rN hn).ofReal

/-! ## 2. The Mellin spectrum on the critical line -/

/-- **`𝓜f_n(s) = Γℝ(s + (n − 1)/2)/2`.** -/
theorem mellin_fN (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    mellin (fN n) s = Complex.Gammaℝ (s + ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : mellin (fN n) s =
      mellin (fun t : ℝ => (t : ℂ) ^ (((((n : ℝ) - 1) / 2 : ℝ)) : ℂ) • ((Real.exp (-π * t ^ 2) : ℝ) : ℂ)) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [fN, smul_eq_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
  rw [h, mellin_cpow_smul, mellin_gaussian_vendored]
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith

/-- **`𝓕r_n(w) = Γℝ(n/2 + 2πiw)/2`**: the Fourier transform of the log-variable state is its Mellin spectrum on the critical line. -/
theorem fourier_psiN (hn : 1 ≤ n) (w : ℝ) :
    𝓕 (psiN n) w = Complex.Gammaℝ ((((n : ℝ) / 2 : ℝ) : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2 := by
  set s : ℂ := 1 / 2 + ((2 * π * w : ℝ) : ℂ) * Complex.I with hsdef
  have hsre : s.re = 1 / 2 := by simp [hsdef]
  have hsim : s.im = 2 * π * w := by simp [hsdef]
  have hm := mellin_fN hn (s := s) (by rw [hsre]; norm_num)
  rw [mellin_eq_fourier] at hm
  have h1 : s.im / (2 * π) = w := by rw [hsim]; field_simp
  have h2 : (fun u : ℝ => Real.exp (-s.re * u) • fN n (Real.exp (-u))) = psiN n := by
    funext u
    simp only [hsre, fN, psiN, rN, Complex.real_smul]
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← Real.exp_mul, exp_neg_sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [h1, h2] at hm
  rw [hm]
  congr 2
  rw [hsdef]; push_cast; ring

theorem norm_fourier_psiN (hn : 1 ≤ n) (w : ℝ) :
    ‖𝓕 (psiN n) w‖ = π ^ (-((n : ℝ) / 4)) / 2 * ‖Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + ((π * w : ℝ) : ℂ) * Complex.I)‖ := by
  rw [fourier_psiN hn, norm_div, Complex.Gammaℝ_def, norm_mul]
  have hz2 : ((((n : ℝ) / 2 : ℝ) : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2 =
      (((n : ℝ) / 4 : ℝ) : ℂ) + ((π * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hp : ‖(π : ℂ) ^ (-((((n : ℝ) / 2 : ℝ) : ℂ) + ((2 * π * w : ℝ) : ℂ) * Complex.I) / 2)‖ = π ^ (-((n : ℝ) / 4)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1
    simp
    ring
  rw [hz2, hp]
  simp
  ring

/-! ## 3. Decay -/

/-- `(1 + y²) |Γ(σ + iy)| ≤ Γ(σ) + Γ(σ + 2)` for `σ > 0`. -/
theorem norm_Gamma_line_le {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    (1 + y ^ 2) * ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.Gamma σ + Real.Gamma (σ + 2) := by
  have hre : ((σ : ℂ) + (y : ℂ) * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  have h0 := CohnElkies.complexGamma_vertical_polynomial_bound (z := (σ : ℂ) + (y : ℂ) * Complex.I) (by rw [hre]; exact hσ) 0
  have h2 := CohnElkies.complexGamma_vertical_polynomial_bound (z := (σ : ℂ) + (y : ℂ) * Complex.I) (by rw [hre]; exact hσ) 2
  rw [hre, him] at h0 h2
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at h0
  rw [sq_abs] at h2
  push_cast at h2
  linarith

/-- The decay constant. -/
def KN (n : ℕ) : ℝ := π ^ (-((n : ℝ) / 4)) / 2 * (Real.Gamma ((n : ℝ) / 4) + Real.Gamma ((n : ℝ) / 4 + 2))

theorem norm_fourier_psiN_le (hn : 1 ≤ n) (w : ℝ) : ‖𝓕 (psiN n) w‖ ≤ KN n * (1 + (π * w) ^ 2)⁻¹ := by
  have hσ : (0 : ℝ) < (n : ℝ) / 4 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  rw [norm_fourier_psiN hn]
  have h := norm_Gamma_line_le hσ (π * w)
  have hp : (0 : ℝ) < 1 + (π * w) ^ 2 := by positivity
  have hc : 0 ≤ π ^ (-((n : ℝ) / 4)) / 2 := by positivity
  have h1 : ‖Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + ((π * w : ℝ) : ℂ) * Complex.I)‖ ≤
      (Real.Gamma ((n : ℝ) / 4) + Real.Gamma ((n : ℝ) / 4 + 2)) * (1 + (π * w) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp]; linarith
  calc π ^ (-((n : ℝ) / 4)) / 2 * ‖Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + ((π * w : ℝ) : ℂ) * Complex.I)‖
      ≤ π ^ (-((n : ℝ) / 4)) / 2 * ((Real.Gamma ((n : ℝ) / 4) + Real.Gamma ((n : ℝ) / 4 + 2)) * (1 + (π * w) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hc
    _ = KN n * (1 + (π * w) ^ 2)⁻¹ := by rw [KN]; ring

theorem continuous_fourier_psiN (hn : 1 ≤ n) : Continuous (𝓕 (psiN n)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (integrable_psiN hn)

theorem integrable_fourier_psiN (hn : 1 ≤ n) : Integrable (𝓕 (psiN n)) := by
  have hg : Integrable (fun w : ℝ => KN n * (1 + (π * w) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_mul_left' (R := π) Real.pi_ne_zero).const_mul _
  exact hg.mono' (continuous_fourier_psiN hn).aestronglyMeasurable (Eventually.of_forall (norm_fourier_psiN_le hn))

/-! ## 4. Parseval -/

theorem psiN_parseval (hn : 1 ≤ n) (y : ℝ) :
    ∫ u, psiN n (u + y) * psiN n u =
      ∫ w, Complex.exp (((2 * π * y * w : ℝ) : ℂ) * Complex.I) * (𝓕 (psiN n) w * 𝓕 (psiN n) (-w)) := by
  have hg : 𝓕⁻ (psiN n) = fun w => 𝓕 (psiN n) (-w) := funext (fourierInv_eq_fourier_neg (psiN n))
  have hgi : Integrable (𝓕⁻ (psiN n)) := by rw [hg]; exact (integrable_fourier_psiN hn).comp_neg
  have hinv : 𝓕 (𝓕⁻ (psiN n)) = psiN n :=
    (continuous_psiN n).fourier_fourierInv_eq (integrable_psiN hn) (integrable_fourier_psiN hn)
  have h := integral_fourier_mul (f := fun u => psiN n (u + y)) (g := 𝓕⁻ (psiN n))
    ((integrable_psiN hn).comp_add_right y) hgi
  rw [hinv] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [fourier_translate, hg]
  ring

theorem fourier_psiN_neg (w : ℝ) : 𝓕 (psiN n) (-w) = (starRingEnd ℂ) (𝓕 (psiN n) w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, psiN, Complex.conj_ofReal]
  congr 2
  simp

theorem mul_fourier_psiN_neg (w : ℝ) : 𝓕 (psiN n) w * 𝓕 (psiN n) (-w) = ((‖𝓕 (psiN n) w‖ ^ 2 : ℝ) : ℂ) := by
  rw [fourier_psiN_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ## 5. The autocorrelation in closed form -/

/-- **`∫ r_n(u + y) r_n(u) du = (Γ(n/2)/2) π^{−n/2} 2^{−n/2} cosh(y)^{−n/2}`.** -/
theorem autocorr_rN (hn : 1 ≤ n) (y : ℝ) :
    ∫ u, rN n (u + y) * rN n u =
      Real.Gamma ((n : ℝ) / 2) / 2 * π ^ (-((n : ℝ) / 2)) * 2 ^ (-((n : ℝ) / 2)) * Real.cosh y ^ (-((n : ℝ) / 2)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set b : ℝ := π * (1 + Real.exp (-2 * y)) with hb
  have hb0 : 0 < b := by positivity
  set G : ℝ → ℝ := fun v => v ^ ((n : ℝ) - 1) * Real.exp (-b * v ^ (2 : ℝ)) with hG
  have hpt : ∀ u : ℝ, rN n (u + y) * rN n u = Real.exp (-((n : ℝ) / 2) * y) * (G (Real.exp (-u)) * Real.exp (-u)) := by
    intro u
    simp only [rN, hG, hb]
    rw [Real.rpow_two, exp_neg_sq, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [show -2 * (u + y) = -2 * u + -2 * y by ring, Real.exp_add]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, ← integral_Ioi_eq_exp_neg, hG,
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hb0]
  -- the constants
  have hcosh : b = π * Real.exp (-y) * (2 * Real.cosh y) := by
    rw [hb, Real.cosh_eq]
    have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-y) * Real.exp (-y) = Real.exp (-2 * y) := by rw [← Real.exp_add]; ring_nf
    nlinarith [this, h2]
  have hc := Real.cosh_pos y
  rw [hcosh, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hc.le, ← Real.exp_mul]
  have e1 : (-((n : ℝ) - 1 + 1) / 2) = -((n : ℝ) / 2) := by ring
  have e2 : ((n : ℝ) - 1 + 1) / 2 = (n : ℝ) / 2 := by ring
  rw [e1, e2]
  have e3 : Real.exp (-((n : ℝ) / 2) * y) * Real.exp (-y * -((n : ℝ) / 2)) = 1 := by
    rw [← Real.exp_add]; simp; ring_nf
  calc Real.exp (-((n : ℝ) / 2) * y) *
        (π ^ (-((n : ℝ) / 2)) * Real.exp (-y * -((n : ℝ) / 2)) * (2 ^ (-((n : ℝ) / 2)) * Real.cosh y ^ (-((n : ℝ) / 2))) *
          (1 / 2) * Real.Gamma ((n : ℝ) / 2))
      = (Real.exp (-((n : ℝ) / 2) * y) * Real.exp (-y * -((n : ℝ) / 2))) *
          (Real.Gamma ((n : ℝ) / 2) / 2 * π ^ (-((n : ℝ) / 2)) * 2 ^ (-((n : ℝ) / 2)) * Real.cosh y ^ (-((n : ℝ) / 2))) := by ring
    _ = _ := by rw [e3, one_mul]

/-! ## 6. The spectral side of the throat at rank `n` -/

/-- The constant `cN n = 2^{n/2}/(4π Γ(n/2))`. -/
def cN (n : ℕ) : ℝ := 2 ^ ((n : ℝ) / 2) / (4 * π * Real.Gamma ((n : ℝ) / 2))

/-- `‖𝓕r_n(w)‖² = (π^{−n/2}/4) |Γ(n/4 + i(2πw)/2)|²`. -/
theorem norm_fourier_psiN_sq (hn : 1 ≤ n) (w : ℝ) : ‖𝓕 (psiN n) w‖ ^ 2 = π ^ (-((n : ℝ) / 2)) / 4 * gN n (2 * π * w) := by
  rw [norm_fourier_psiN hn, mul_pow, div_pow, gN, show 2 * π * w / 2 = π * w by ring]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  norm_num
  ring_nf

/-- **The throat of rank `n`, spectral side**: `cosh(x)^{−n/2} = cN n ∫ e^{−ixt} |Γ(n/4 + it/2)|² dt`. -/
theorem throatN_spectral_exp (hn : 1 ≤ n) (x : ℝ) :
    ((Real.cosh x ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) =
      ((cN n : ℝ) : ℂ) * ∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((gN n t : ℝ) : ℂ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hG : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  -- Parseval at y = −x, with the autocorrelation in closed form
  have h1 := psiN_parseval hn (-x)
  have hreal : ∫ u, psiN n (u + -x) * psiN n u = ((∫ u, rN n (u + -x) * rN n u : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp [psiN]
  rw [hreal, autocorr_rN hn, Real.cosh_neg] at h1
  simp_rw [mul_fourier_psiN_neg, norm_fourier_psiN_sq hn] at h1
  -- change of variable t = 2πw
  have hc := Measure.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((gN n t : ℝ) : ℂ)) (2 * π)
  have e : ∀ w : ℝ, Complex.exp (((2 * π * -x * w : ℝ) : ℂ) * Complex.I) * ((π ^ (-((n : ℝ) / 2)) / 4 * gN n (2 * π * w) : ℝ) : ℂ) =
      ((π ^ (-((n : ℝ) / 2)) / 4 : ℝ) : ℂ) *
        (fun t : ℝ => Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((gN n t : ℝ) : ℂ)) (2 * π * w) := by
    intro w
    simp only
    push_cast
    ring_nf
  simp_rw [e] at h1
  rw [integral_const_mul, hc] at h1
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.mpr hpi), Complex.real_smul] at h1
  generalize (∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((gN n t : ℝ) : ℂ)) = J at h1 ⊢
  set A : ℝ := Real.Gamma ((n : ℝ) / 2) / 2 * π ^ (-((n : ℝ) / 2)) * 2 ^ (-((n : ℝ) / 2)) with hAdef
  have hA : (0 : ℝ) < A := by positivity
  have hBA : cN n * A = π ^ (-((n : ℝ) / 2)) / 4 * (2 * π)⁻¹ := by
    rw [cN, hAdef, Real.rpow_neg two_pos.le, Real.rpow_neg Real.pi_pos.le]
    have h2p : (0 : ℝ) < 2 ^ ((n : ℝ) / 2) := by positivity
    have hpp : (0 : ℝ) < π ^ ((n : ℝ) / 2) := by positivity
    field_simp
  apply mul_left_cancel₀ (show ((A : ℝ) : ℂ) ≠ 0 by exact_mod_cast hA.ne')
  rw [← Complex.ofReal_mul, h1,
    show ((A : ℝ) : ℂ) * (((cN n : ℝ) : ℂ) * J) = ((cN n * A : ℝ) : ℂ) * J by push_cast; ring, hBA]
  push_cast
  ring

end RH.ThroatNodes
