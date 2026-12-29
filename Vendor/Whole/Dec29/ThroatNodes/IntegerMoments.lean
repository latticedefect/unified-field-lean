import Vendor.Whole.Dec29.ThroatNodes.HigherMoments
import Vendor.P2M.Definitions.Def_SpherePacking
import Theorems.Thm_RH_BerryKeating_Plancherel_throat_spectral_gamma

/-!
# IntegerMoments: at rank 1 the tower's moments are the moments of `|Γ(¼ + it/2)|²`

Tom 2026-12-29: "Do rank 1". The last rung of the ladder: the integers, the bridge's tower `b_m = √(m(m − ½))`, throat `1/√cosh u`.
The tree has its Plancherel identity, `RH.BerryKeating.Plancherel.throat_spectral_gamma`:
`1/√cosh x = (√2/(4π√π)) ∫ |Γ(¼ + it/2)|² cos(xt) dt`. What was missing is that every moment of `|Γ(¼ + it/2)|²` is finite. The tree has
that too, in `Def_SpherePacking`: `complexGamma_vertical_polynomial_bound`, `|Im z|ᵏ ‖Γ(z)‖ ≤ Γ(Re z + k)` for `Re z > 0`, polynomial decay of
every order on vertical lines.

* `norm_Gamma_quarter_bound`: `|t/2|ᵏ |Γ(¼ + it/2)| ≤ Γ(¼ + k)`; `pow_mul_g1_le`: `|t|ⁿ |Γ(¼ + it/2)|² ≤ K/(1 + t²)`; **`integrable_pow_g1`**.
* `g1_even`: `|Γ(¼ − it/2)| = |Γ(¼ + it/2)|` (`Γ(s̄) = conj Γ(s)`), so the sine part of the Fourier integral vanishes.
* **`fourier_g1`**: `𝓕|Γ(¼ + i·/2)|²(ξ) = (4π√π/√2) / √cosh(2πξ)`, from `throat_spectral_gamma` at `x = 2πξ`.
* `moment_one_fourier`: Mathlib's `Real.iteratedDeriv_fourier` with `iteratedDeriv_throat` at rank 1.
* **`integers_moments`**: `⟨e₀, Jʲ e₀⟩ = (√2/(4π√π)) ∫ tʲ |Γ(¼ + it/2)|² dt` for every `j`.
* **`integers_cut_gauss`**: the bridge's tower cut at `N` is the Gauss rule of `(√2/(4π√π))|Γ(¼ + it/2)|² dt` to degree `2N + 1`.

With joins 242 and 260 the four rungs, integers, Gaussian integers, Hurwitz quaternions and octavians, are all closed: at each, the Jacobi
tower is the three-term recurrence of the Kerr factor's Gamma measure `|Γ(n/4 + it/2)|²`, its cut towers are that measure's Gauss rules,
and (`throat_point`) its Gauss nodes carry that measure's point of the amplituhedron.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open MeasureTheory Real Filter Topology
open scoped FourierTransform

/-! ## 1. The rank-1 weight and its decay -/

/-- The rank-1 weight `|Γ(¼ + it/2)|²`. -/
def g1 (t : ℝ) : ℝ := ‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2

theorem quarter_re (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I).re = 1 / 4 := by simp

theorem quarter_im (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I).im = t / 2 := by simp

/-- `|t/2|ᵏ |Γ(¼ + it/2)| ≤ Γ(¼ + k)`, from the tree's `complexGamma_vertical_polynomial_bound`. -/
theorem norm_Gamma_quarter_bound (t : ℝ) (k : ℕ) :
    |t / 2| ^ k * ‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ Real.Gamma (1 / 4 + k) := by
  have h := CohnElkies.complexGamma_vertical_polynomial_bound (z := 1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)
    (by rw [quarter_re]; norm_num) k
  rwa [quarter_re, quarter_im] at h

/-- The constant of the moment bound. -/
def K1 (n : ℕ) : ℝ := Real.Gamma (1 / 4) * (2 ^ n * Real.Gamma (1 / 4 + n) + 2 ^ (n + 2) * Real.Gamma (1 / 4 + (n + 2 : ℕ)))

theorem pow_mul_g1_le (n : ℕ) (t : ℝ) : |t| ^ n * g1 t ≤ K1 n * (1 + t ^ 2)⁻¹ := by
  set G := ‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  have h0 : G ≤ Real.Gamma (1 / 4) := by
    have := norm_Gamma_quarter_bound t 0
    rw [pow_zero, one_mul, Nat.cast_zero, add_zero] at this
    exact this
  have hn := norm_Gamma_quarter_bound t n
  have hn2 := norm_Gamma_quarter_bound t (n + 2)
  have ht : |t| = 2 * |t / 2| := by rw [abs_div, abs_two]; ring
  have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hq0 : 0 ≤ |t / 2| ^ n * G := mul_nonneg (pow_nonneg (abs_nonneg _) n) hG0
  have hq2 : 0 ≤ |t / 2| ^ (n + 2) * G := mul_nonneg (pow_nonneg (abs_nonneg _) _) hG0
  have key : (1 + t ^ 2) * (|t| ^ n * g1 t) =
      2 ^ n * (|t / 2| ^ n * G) * G + 2 ^ (n + 2) * (|t / 2| ^ (n + 2) * G) * G := by
    rw [g1, ← hG, ← sq_abs t, ht]; ring
  have hb : (1 + t ^ 2) * (|t| ^ n * g1 t) ≤ K1 n := by
    rw [key, K1]
    have a1 : 2 ^ n * (|t / 2| ^ n * G) * G ≤ 2 ^ n * Real.Gamma (1 / 4 + n) * Real.Gamma (1 / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) h0 hG0
        (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)
    have a2 : 2 ^ (n + 2) * (|t / 2| ^ (n + 2) * G) * G ≤ 2 ^ (n + 2) * Real.Gamma (1 / 4 + (n + 2 : ℕ)) * Real.Gamma (1 / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn2 (by positivity)) h0 hG0
        (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)
    nlinarith [a1, a2]
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  linarith [hb]

theorem continuous_g1 : Continuous g1 := by
  have hG : Continuous (fun t : ℝ => Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hd : DifferentiableAt ℂ Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have := congrArg Complex.re hm
      rw [quarter_re] at this
      simp at this
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact hd.continuousAt.comp (f := fun t : ℝ => (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) (x := t)
      (Continuous.continuousAt (by fun_prop))
  exact hG.norm.pow 2

/-- **Every moment of `|Γ(¼ + it/2)|²` is finite.** -/
theorem integrable_pow_g1 (n : ℕ) : Integrable (fun t : ℝ => t ^ n * g1 t) := by
  refine (integrable_inv_one_add_sq.const_mul (K1 n)).mono' ((continuous_pow n).mul continuous_g1).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h0 : 0 ≤ g1 t := sq_nonneg _
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
  exact pow_mul_g1_le n t

/-- `|Γ(¼ − it/2)| = |Γ(¼ + it/2)|`. -/
theorem g1_even (t : ℝ) : g1 (-t) = g1 t := by
  unfold g1
  have : (1 / 4 + ((-t / 2 : ℝ) : ℂ) * Complex.I) = (starRingEnd ℂ) (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
    push_cast; ring
  rw [this, Complex.Gamma_conj, Complex.norm_conj]

/-! ## 2. The Fourier transform of `|Γ(¼ + it/2)|²` -/

/-- The weight as a complex function. -/
def w1 (t : ℝ) : ℂ := (g1 t : ℂ)

theorem integrable_pow_w1 (n : ℕ) : Integrable (fun t : ℝ => t ^ n • w1 t) := by
  refine (integrable_pow_g1 n).ofReal.congr (Eventually.of_forall fun t => ?_)
  simp only [w1, Complex.real_smul]
  push_cast
  rfl

theorem integral_g1_sin (x : ℝ) : ∫ t : ℝ, g1 t * Real.sin (x * t) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => g1 t * Real.sin (x * t)) volume
  simp only [g1_even, mul_neg, Real.sin_neg] at h
  rw [integral_neg] at h
  linarith

theorem integrable_g1_mul {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ t, |f t| ≤ 1) :
    Integrable (fun t : ℝ => g1 t * f t) := by
  have hi0 : Integrable g1 := by simpa using integrable_pow_g1 0
  refine hi0.mono' (continuous_g1.mul hf).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h0 : 0 ≤ g1 t := sq_nonneg _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_of_le_one_right h0 (hb t)

/-- **The Fourier transform of `|Γ(¼ + it/2)|²` is `(4π√π/√2)/√cosh(2πξ)`** (`throat_spectral_gamma` at `x = 2πξ`). -/
theorem fourier_g1 (ξ : ℝ) : 𝓕 w1 ξ = (((4 * π * √π / √2) * (1 / √(Real.cosh (2 * π * ξ))) : ℝ) : ℂ) := by
  have hT := RH.BerryKeating.Plancherel.throat_spectral_gamma (2 * π * ξ)
  have hcos : ∫ t : ℝ, g1 t * Real.cos (2 * π * ξ * t) = (4 * π * √π / √2) * (1 / √(Real.cosh (2 * π * ξ))) := by
    rw [hT, ← mul_assoc, show (4 * π * √π / √2) * (√2 / (4 * π * √π)) = 1 by field_simp, one_mul]
    rfl
  have hic : Integrable (fun t : ℝ => g1 t * Real.cos (2 * π * ξ * t)) :=
    integrable_g1_mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)) fun t => Real.abs_cos_le_one _
  have his : Integrable (fun t : ℝ => g1 t * Real.sin (2 * π * ξ * t)) :=
    integrable_g1_mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)) fun t => Real.abs_sin_le_one _
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e : ∀ t : ℝ, Complex.exp (↑(-2 * π * t * ξ) * Complex.I) • w1 t =
      ((g1 t * Real.cos (2 * π * ξ * t) : ℝ) : ℂ) - ((g1 t * Real.sin (2 * π * ξ * t) : ℝ) : ℂ) * Complex.I := by
    intro t
    rw [Complex.exp_mul_I, smul_eq_mul, w1, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -2 * π * t * ξ = -(2 * π * ξ * t) by ring, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp_rw [e]
  rw [integral_sub hic.ofReal (his.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_g1_sin, hcos]
  simp

theorem fourier_w1_eq : 𝓕 w1 = fun ξ => ((4 * π * √π / √2 : ℝ) : ℂ) * thrN 1 (2 * π * ξ) := by
  funext ξ
  rw [fourier_g1, thrN, pow_one, one_div]
  push_cast
  ring

/-! ## 3. Differentiating the Fourier integral -/

theorem moment_one_fourier (j : ℕ) :
    ((4 * π * √π / √2 : ℝ) : ℂ) * ((2 * π) ^ j • (Complex.I ^ j * (moment 1 j : ℂ))) =
      (-2 * π * Complex.I) ^ j * ∫ t : ℝ, (t : ℂ) ^ j * w1 t := by
  have hint : ∀ n : ℕ, (n : ℕ∞) ≤ (j : ℕ∞) → Integrable (fun t : ℝ => t ^ n • w1 t) := fun n _ => integrable_pow_w1 n
  have hD := congrFun (Real.iteratedDeriv_fourier hint (le_refl _)) 0
  rw [fourier_w1_eq, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_smul (contDiff_thrN 1 j) (2 * π)] at hD
  simp only [mul_zero] at hD
  have h1 : iteratedDeriv j (thrN 1) 0 = Complex.I ^ j * (moment 1 j : ℂ) := iteratedDeriv_throat 1 j
  rw [h1, Real.fourier_real_eq_integral_exp_smul] at hD
  rw [hD, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul]
  ring

/-! ## 4. The moments of `|Γ(¼ + it/2)|²` -/

/-- **At rank 1 the tower's moments are the moments of `|Γ(¼ + it/2)|²`**: `⟨e₀, Jʲ e₀⟩ = (√2/(4π√π)) ∫ tʲ |Γ(¼ + it/2)|² dt`. -/
theorem integers_moments (j : ℕ) : moment 1 j = √2 / (4 * π * √π) * ∫ t : ℝ, t ^ j * g1 t := by
  set R := ∫ t : ℝ, t ^ j * g1 t with hR
  have h1 := moment_one_fourier j
  have hS : (∫ t : ℝ, (t : ℂ) ^ j * w1 t) = (R : ℂ) := by
    rw [hR, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [w1]
    push_cast
    ring
  rw [hS, Complex.real_smul] at h1
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hm : ((4 * π * √π / √2 : ℝ) : ℂ) * (moment 1 j : ℂ) = (-1) ^ j * (R : ℂ) := by
    have h2 : (((2 * π : ℝ) : ℂ) * Complex.I) ^ j * (((4 * π * √π / √2 : ℝ) : ℂ) * (moment 1 j : ℂ)) =
        (((2 * π : ℝ) : ℂ) * Complex.I) ^ j * ((-1) ^ j * (R : ℂ)) := by
      have hneg : ((-2 : ℂ)) ^ j = (-1) ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
      push_cast at h1 ⊢
      linear_combination h1 + ((π : ℂ) ^ j * Complex.I ^ j * (R : ℂ)) * hneg
    exact mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero h2pi Complex.I_ne_zero)) h2
  have hm' : (4 * π * √π / √2) * moment 1 j = (-1) ^ j * R := by exact_mod_cast hm
  have hsymm : (-1 : ℝ) ^ j * R = R := by
    have h := integral_neg_eq_self (fun t : ℝ => t ^ j * g1 t) volume
    have h' : ∫ t : ℝ, (-1 : ℝ) ^ j * (t ^ j * g1 t) = ∫ t : ℝ, t ^ j * g1 t := by
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show (-1 : ℝ) ^ j * (t ^ j * g1 t) = (-t) ^ j * g1 (-t)
      rw [neg_pow t j, g1_even]
      ring
    rw [hR, ← integral_const_mul, h']
  rw [hsymm] at hm'
  have hC : (4 * π * √π / √2) ≠ 0 := by positivity
  field_simp
  rw [← hm']
  field_simp

/-- **The bridge's cut tower is the Gauss rule of `(√2/(4π√π))|Γ(¼ + it/2)|² dt`.** -/
theorem integers_cut_gauss (N : ℕ) :
    Function.Injective (eig 1 N) ∧ (∀ i, 0 < U 1 N 0 i ^ 2) ∧ ∀ j ≤ 2 * N + 1,
      ∑ i, U 1 N 0 i ^ 2 * eig 1 N i ^ j = √2 / (4 * π * √π) * ∫ t : ℝ, t ^ j * g1 t := by
  obtain ⟨h1, h2, h3⟩ := cut_tower_gauss (n := 1) (by norm_num) N
  exact ⟨h1, h2, fun j hj => (h3 j hj).trans (integers_moments j)⟩

end RH.ThroatNodes
