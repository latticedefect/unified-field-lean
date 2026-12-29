import Vendor.Whole.Dec29.ThroatNodes.ThroatNodes
import Theorems.Thm_sech_fourier

/-!
# GaussianMoments: at rank 2 the tower's moments are the moments of `|Γ(½ + it/2)|²`

Tom 2026-12-29: "Prove it at rank 2. Use |Γ(½ + it/2)|² = π/cosh(πt/2), then differentiate the Fourier integral". `ThroatNodes.lean`
left one step open: the moments `⟨e₀, Jʲ e₀⟩` were shown to be the throat's derivatives at `0`, not the moments of the measure
`|Γ(n/4 + it/2)|²`. At rank 2 (the Gaussian integers, `b_m = m`, throat `sech u`) this file closes it.

* **`norm_Gamma_half_sq`**: `|Γ(½ + it/2)|² = π/cosh(πt/2)`, from the reflection formula `Γ(s)Γ(1 − s) = π/sin(πs)` and `Γ(s̄) = conj Γ(s)`
  (`1 − s = s̄` on the line `Re s = ½`).
* **`fourier_sechC`**: the Fourier transform of `1/cosh(πr)` is `1/cosh(πw)`, from the tree's `sech_fourier`
  (`∫ e^{ωr}/cosh(πr) dr = 1/cos(ω/2)`, `|Re ω| < π`) at `ω = −2πiw`.
* `integrable_pow_sechC`: every moment of `1/cosh(πr)` is finite (`|x|ⁿ ≤ (2/π)ⁿ n! (e^{πx/2} + e^{−πx/2})` and `sech_fourier` at `ω = ±π/2`).
* `moment_two_fourier`: Mathlib's `Real.iteratedDeriv_fourier` differentiates the Fourier integral `j` times; with
  `ThroatNodes.iteratedDeriv_throat` at rank 2, `(iπ)ʲ ⟨e₀, Jʲ e₀⟩ = (−2πi)ʲ ∫ xʲ/cosh(πx) dx`.
* **`gaussian_moments`**: `⟨e₀, Jʲ e₀⟩ = (1/2π) ∫ tʲ |Γ(½ + it/2)|² dt` for every `j`.
* **`gaussian_cut_gauss`**: the eigenvalues of the rank-2 tower cut at `N`, with weights `(U₀ᵢ)²`, integrate `tʲ` exactly against
  `(1/2π)|Γ(½ + it/2)|² dt` for every `j ≤ 2N + 1`: the Gauss rule of the measure itself. **`gaussian_point`**: with those nodes the
  point of the amplituhedron is the Hankel matrix of the measure's moments.

**What is classical.** The reflection formula, the Fourier transform of `sech`, Gauss quadrature. The rank-2 moments are the Euler
numbers `1, 1, 5, 61, …` (checked at stdout for the cut towers). New here: the chain from the tower's coherent state to the measure.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open MeasureTheory Real
open scoped FourierTransform

/-! ## 1. `|Γ(½ + it/2)|² = π/cosh(πt/2)` -/

theorem norm_Gamma_half_sq (t : ℝ) :
    ‖Complex.Gamma (1 / 2 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = π / Real.cosh (π * t / 2) := by
  set s : ℂ := 1 / 2 + ((t / 2 : ℝ) : ℂ) * Complex.I with hs
  have hconj : (starRingEnd ℂ) s = 1 - s := by
    rw [hs, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring
  have h1 := Complex.Gamma_mul_Gamma_one_sub s
  rw [← hconj, Complex.Gamma_conj, Complex.mul_conj] at h1
  have e : (π : ℂ) * s = (π / 2 : ℂ) + ((π * t / 2 : ℝ) : ℂ) * Complex.I := by rw [hs]; push_cast; ring
  rw [e, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I, one_mul, zero_mul, add_zero,
    ← Complex.ofReal_cosh] at h1
  rw [Complex.sq_norm]
  exact_mod_cast h1

/-! ## 2. The weight `1/cosh(πr)`, its moments and its Fourier transform -/

/-- `1/cosh(πr)`, as a complex function. -/
def sechC (r : ℝ) : ℂ := (((Real.cosh (π * r))⁻¹ : ℝ) : ℂ)

lemma integrable_exp_div_cosh (a : ℝ) (ha : |a| < π) :
    Integrable (fun r : ℝ => Real.exp (a * r) * (Real.cosh (π * r))⁻¹) := by
  have h := (sech_fourier (a : ℂ) (by simpa using ha)).1.norm
  refine h.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), div_eq_mul_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma abs_pow_le_exp (x : ℝ) (n : ℕ) :
    |x| ^ n ≤ (2 / π) ^ n * n.factorial * (Real.exp (π / 2 * x) + Real.exp (-(π / 2) * x)) := by
  have hy : 0 ≤ π / 2 * |x| := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hy n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h3 : (π / 2 * |x|) ^ n ≤ n.factorial * Real.exp (π / 2 * |x|) := by
    rw [div_le_iff₀ hf] at h1; linarith
  have h2 : Real.exp (π / 2 * |x|) ≤ Real.exp (π / 2 * x) + Real.exp (-(π / 2) * x) := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-(π / 2) * x)]
    · rw [h, show π / 2 * -x = -(π / 2) * x by ring]; linarith [Real.exp_pos (π / 2 * x)]
  have hp : (0 : ℝ) ≤ (2 / π) ^ n := by positivity
  calc |x| ^ n = (2 / π) ^ n * (π / 2 * |x|) ^ n := by
        rw [← mul_pow, ← mul_assoc, show (2 : ℝ) / π * (π / 2) = 1 by field_simp, one_mul]
    _ ≤ (2 / π) ^ n * (n.factorial * Real.exp (π / 2 * |x|)) := mul_le_mul_of_nonneg_left h3 hp
    _ ≤ (2 / π) ^ n * (n.factorial * (Real.exp (π / 2 * x) + Real.exp (-(π / 2) * x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hf.le) hp
    _ = (2 / π) ^ n * n.factorial * (Real.exp (π / 2 * x) + Real.exp (-(π / 2) * x)) := by ring

/-- **Every moment of `1/cosh(πr)` is finite.** -/
theorem integrable_pow_sechC (n : ℕ) : Integrable (fun x : ℝ => x ^ n • sechC x) := by
  have hp : |π / 2| < π := by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  have hm : |-(π / 2)| < π := by rw [abs_neg]; exact hp
  have hg := ((integrable_exp_div_cosh _ hp).add (integrable_exp_div_cosh _ hm)).const_mul ((2 / π) ^ n * n.factorial)
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have : Continuous (fun x : ℝ => x ^ n • sechC x) := by
      unfold sechC
      exact (continuous_pow n).smul (Complex.continuous_ofReal.comp
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀ fun x => (Real.cosh_pos _).ne'))
    exact this.aestronglyMeasurable
  · have hc := Real.cosh_pos (π * x)
    rw [norm_smul, norm_pow, Real.norm_eq_abs, sechC, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
    have := mul_le_mul_of_nonneg_right (abs_pow_le_exp x n) (inv_nonneg.mpr hc.le)
    simp only [Pi.add_apply]
    nlinarith [this]

/-- **The Fourier transform of `1/cosh(πr)` is `1/cosh(πw)`** (`sech_fourier` at `ω = −2πiw`). -/
theorem fourier_sechC (w : ℝ) : 𝓕 sechC w = (((Real.cosh (π * w))⁻¹ : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hw : |(-2 * π * w * Complex.I : ℂ).re| < π := by simp [Real.pi_pos]
  have h := (sech_fourier (-2 * π * w * Complex.I) hw).2
  have e : ∀ v : ℝ, Complex.exp (↑(-2 * π * v * w) * Complex.I) • sechC v =
      Complex.exp ((-2 * π * w * Complex.I) * v) / ((Real.cosh (π * v) : ℝ) : ℂ) := by
    intro v
    simp only [sechC, smul_eq_mul, Complex.ofReal_inv, div_eq_mul_inv]
    congr 2
    push_cast
    ring
  simp_rw [e]
  rw [h]
  have e2 : (-2 * π * w * Complex.I : ℂ) / 2 = ((-(π * w) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e2, Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_neg, Complex.ofReal_inv, one_div]

/-! ## 3. Differentiating the Fourier integral -/

/-- The rank-2 throat, in the form of `iteratedDeriv_throat`. -/
def thr (u : ℝ) : ℂ := (((√(Real.cosh u))⁻¹ ^ 2 : ℝ) : ℂ)

theorem thr_eq (u : ℝ) : thr u = (((Real.cosh u)⁻¹ : ℝ) : ℂ) := by
  rw [thr, inv_pow, Real.sq_sqrt (Real.cosh_pos u).le]

theorem contDiff_thr (j : ℕ) : ContDiff ℝ j thr := by
  have : thr = fun u => (((Real.cosh u)⁻¹ : ℝ) : ℂ) := funext thr_eq
  rw [this]
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.inv fun x => (Real.cosh_pos x).ne')

theorem fourier_sechC_eq : 𝓕 sechC = fun w => thr (π * w) := by
  funext w
  rw [fourier_sechC, thr_eq]

/-- **The Fourier integral differentiated `j` times at zero**: `(iπ)ʲ ⟨e₀, Jʲ e₀⟩ = (−2πi)ʲ ∫ xʲ/cosh(πx) dx` at rank 2. -/
theorem moment_two_fourier (j : ℕ) :
    (π : ℂ) ^ j * (Complex.I ^ j * (moment 2 j : ℂ)) = (-2 * π * Complex.I) ^ j * ∫ x : ℝ, (x : ℂ) ^ j * sechC x := by
  have hint : ∀ n : ℕ, (n : ℕ∞) ≤ (j : ℕ∞) → Integrable (fun x : ℝ => x ^ n • sechC x) := fun n _ => integrable_pow_sechC n
  have hD := congrFun (Real.iteratedDeriv_fourier hint (le_refl _)) 0
  rw [fourier_sechC_eq, iteratedDeriv_comp_const_smul (contDiff_thr j) π] at hD
  simp only [mul_zero] at hD
  have hthr : iteratedDeriv j thr 0 = Complex.I ^ j * (moment 2 j : ℂ) := iteratedDeriv_throat 2 j
  rw [hthr, Real.fourier_real_eq_integral_exp_smul, Complex.real_smul] at hD
  push_cast at hD
  rw [hD, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [mul_zero, zero_mul, Complex.exp_zero, smul_eq_mul]
  ring

/-! ## 4. The moments of `|Γ(½ + it/2)|²` -/

theorem integral_sech_pow_symm (j : ℕ) :
    ∫ x : ℝ, (-x) ^ j * (Real.cosh (π * x))⁻¹ = ∫ x : ℝ, x ^ j * (Real.cosh (π * x))⁻¹ := by
  have := integral_neg_eq_self (fun x : ℝ => x ^ j * (Real.cosh (π * x))⁻¹) volume
  simp only [mul_neg, Real.cosh_neg] at this
  exact this

/-- **At rank 2 the tower's moments are the moments of `|Γ(½ + it/2)|²`**: `⟨e₀, Jʲ e₀⟩ = (1/2π) ∫ tʲ |Γ(½ + it/2)|² dt`. -/
theorem gaussian_moments (j : ℕ) :
    moment 2 j = 1 / (2 * π) * ∫ t : ℝ, t ^ j * ‖Complex.Gamma (1 / 2 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  set R := ∫ x : ℝ, x ^ j * (Real.cosh (π * x))⁻¹ with hR
  -- the complex identity, made real
  have h1 := moment_two_fourier j
  have hS : (∫ x : ℝ, (x : ℂ) ^ j * sechC x) = (R : ℂ) := by
    rw [hR, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [sechC]
    push_cast
    ring
  rw [hS] at h1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm : (moment 2 j : ℂ) = (-2) ^ j * R := by
    have h2 : ((π : ℂ) * Complex.I) ^ j * (moment 2 j : ℂ) = ((π : ℂ) * Complex.I) ^ j * ((-2) ^ j * R) := by
      rw [mul_pow, mul_assoc, h1]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero hpi Complex.I_ne_zero)) h2
  have hm' : moment 2 j = (-2) ^ j * R := by exact_mod_cast hm
  -- the integral is even
  have hsymm : (-1 : ℝ) ^ j * R = R := by
    rw [hR, ← integral_const_mul, ← integral_sech_pow_symm j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [neg_pow x j]
    ring
  have hm2 : moment 2 j = 2 ^ j * R := by
    rw [hm', show (-2 : ℝ) ^ j = 2 ^ j * (-1) ^ j by rw [← mul_pow]; norm_num, mul_assoc, hsymm]
  -- change of variables t = 2x
  have hsub : ∫ t : ℝ, t ^ j * ‖Complex.Gamma (1 / 2 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 2 * π * (2 ^ j * R) := by
    have hg : ∀ t : ℝ, t ^ j * ‖Complex.Gamma (1 / 2 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        (fun y : ℝ => π * ((2 * y) ^ j * (Real.cosh (π * y))⁻¹)) (t / 2) := by
      intro t
      simp only
      rw [norm_Gamma_half_sq, show 2 * (t / 2) = t by ring, show π * (t / 2) = π * t / 2 by ring, div_eq_mul_inv]
      ring
    simp_rw [hg]
    rw [Measure.integral_comp_div (fun y : ℝ => π * ((2 * y) ^ j * (Real.cosh (π * y))⁻¹)) 2, integral_const_mul, abs_two, smul_eq_mul]
    have : ∀ y : ℝ, (2 * y) ^ j * (Real.cosh (π * y))⁻¹ = 2 ^ j * (y ^ j * (Real.cosh (π * y))⁻¹) := fun y => by rw [mul_pow]; ring
    simp_rw [this]
    rw [integral_const_mul, ← hR]
    ring
  rw [hsub, hm2]
  field_simp

/-! ## 5. The Gauss rule of the measure, and its point of the amplituhedron -/

/-- **The rank-2 cut tower is the Gauss rule of `(1/2π)|Γ(½ + it/2)|² dt`**: its eigenvalues, with weights `(U₀ᵢ)²`, integrate `tʲ`
exactly for every `j ≤ 2N + 1`. -/
theorem gaussian_cut_gauss (N : ℕ) :
    Function.Injective (eig 2 N) ∧ (∀ i, 0 < U 2 N 0 i ^ 2) ∧ ∀ j ≤ 2 * N + 1,
      ∑ i, U 2 N 0 i ^ 2 * eig 2 N i ^ j =
        1 / (2 * π) * ∫ t : ℝ, t ^ j * ‖Complex.Gamma (1 / 2 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := cut_tower_gauss (n := 2) (by norm_num) N
  exact ⟨h1, h2, fun j hj => (h3 j hj).trans (gaussian_moments j)⟩

/-- **The point of the amplituhedron of `|Γ(½ + it/2)|²`**: with the Gauss nodes and weights of the rank-2 tower, the point
`momentRows x w k · nodeCurve x d` is the Hankel matrix of the measure's moments. -/
theorem gaussian_point (N : ℕ) :
    ∃ x w : Fin (N + 1) → ℝ, StrictMono x ∧ (∀ i, 0 < w i) ∧ ∀ k d, k + d ≤ 2 * N + 3 →
      RH.SyntheticRR.BlockAmplituhedron.momentRows x w k * RH.SyntheticRR.BlockAmplituhedron.nodeCurve x d =
        Matrix.of fun (a : Fin k) (I : Fin d) =>
          1 / (2 * π) * ∫ t : ℝ, t ^ ((a : ℕ) + (I : ℕ)) * ‖Complex.Gamma (1 / 2 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  obtain ⟨x, w, hx, hw, h⟩ := throat_point (n := 2) (by norm_num) N
  refine ⟨x, w, hx, hw, fun k d hkd => ?_⟩
  rw [h k d hkd]
  ext a I
  simp only [Matrix.of_apply]
  exact gaussian_moments _

end RH.ThroatNodes
