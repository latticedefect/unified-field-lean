import Vendor.Whole.Dec29.ThroatNodes.PlancherelN

/-!
# AllRankMoments: at every rank the tower's moments are the moments of `|Γ(n/4 + it/2)|²`

Tom 2026-12-29: "Rank-n Plancherel ... closes every rank". With `throatN_spectral_exp` (`PlancherelN.lean`) the Fourier transform of
`|Γ(n/4 + it/2)|²` is known at every rank, so the moment argument of `IntegerMoments.lean` runs at every rank `n ≥ 1`, the ranks
`3, 7, 11, …` that the ladder of join 268 could not reach included.

* `norm_Gamma_rank_bound`, `pow_mul_gN_le`: `|t|ᵐ |Γ(n/4 + it/2)|² ≤ K/(1 + t²)`; **`integrable_pow_gN`**; `continuous_gN`; `gN_even`.
* **`fourier_wN`**: `𝓕|Γ(n/4 + i·/2)|²(ξ) = cosh(2πξ)^{−n/2}/cN n`, read off `throatN_spectral_exp`.
* `thrN_eq_rpow`: the throat `(1/√cosh u)ⁿ` is `cosh(u)^{−n/2}`.
* **`allrank_moments`**: `⟨e₀, Jʲ e₀⟩ = cN n ∫ tʲ |Γ(n/4 + it/2)|² dt` with `cN n = 2^{n/2}/(4πΓ(n/2))`, for every `n ≥ 1` and `j`.
* **`allrank_cut_gauss`**: at every rank the tower cut at `N` is the Gauss rule of `cN n |Γ(n/4 + it/2)|² dt` to degree `2N + 1`.
* `rank_three_moments`: the first of the ranks the ladder missed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open MeasureTheory Real Filter Topology
open scoped FourierTransform

variable {n : ℕ}

/-! ## 1. Decay and evenness of `|Γ(n/4 + it/2)|²` -/

theorem rank_re (n : ℕ) (t : ℝ) : ((((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I).re = (n : ℝ) / 4 := by simp

theorem rank_im (n : ℕ) (t : ℝ) : ((((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I).im = t / 2 := by simp

theorem norm_Gamma_rank_bound (hn : 1 ≤ n) (t : ℝ) (k : ℕ) :
    |t / 2| ^ k * ‖Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ Real.Gamma ((n : ℝ) / 4 + k) := by
  have hσ : (0 : ℝ) < (n : ℝ) / 4 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have h := CohnElkies.complexGamma_vertical_polynomial_bound
    (z := (((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) (by rw [rank_re]; exact hσ) k
  rwa [rank_re, rank_im] at h

/-- The constant of the moment bound. -/
def KG (n m : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 4) * (2 ^ m * Real.Gamma ((n : ℝ) / 4 + m) + 2 ^ (m + 2) * Real.Gamma ((n : ℝ) / 4 + (m + 2 : ℕ)))

theorem pow_mul_gN_le (hn : 1 ≤ n) (m : ℕ) (t : ℝ) : |t| ^ m * gN n t ≤ KG n m * (1 + t ^ 2)⁻¹ := by
  have hσ : (0 : ℝ) < (n : ℝ) / 4 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  set G := ‖Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  have h0 : G ≤ Real.Gamma ((n : ℝ) / 4) := by
    have := norm_Gamma_rank_bound hn t 0
    rw [pow_zero, one_mul, Nat.cast_zero, add_zero] at this
    exact this
  have hm := norm_Gamma_rank_bound hn t m
  have hm2 := norm_Gamma_rank_bound hn t (m + 2)
  have ht : |t| = 2 * |t / 2| := by rw [abs_div, abs_two]; ring
  have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have key : (1 + t ^ 2) * (|t| ^ m * gN n t) =
      2 ^ m * (|t / 2| ^ m * G) * G + 2 ^ (m + 2) * (|t / 2| ^ (m + 2) * G) * G := by
    rw [gN, ← hG, ← sq_abs t, ht]; ring
  have hb : (1 + t ^ 2) * (|t| ^ m * gN n t) ≤ KG n m := by
    rw [key, KG]
    have a1 : 2 ^ m * (|t / 2| ^ m * G) * G ≤ 2 ^ m * Real.Gamma ((n : ℝ) / 4 + m) * Real.Gamma ((n : ℝ) / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) h0 hG0
        (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)
    have a2 : 2 ^ (m + 2) * (|t / 2| ^ (m + 2) * G) * G ≤
        2 ^ (m + 2) * Real.Gamma ((n : ℝ) / 4 + (m + 2 : ℕ)) * Real.Gamma ((n : ℝ) / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm2 (by positivity)) h0 hG0
        (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)
    nlinarith [a1, a2]
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  linarith [hb]

theorem continuous_gN (hn : 1 ≤ n) : Continuous (gN n) := by
  have hσ : (0 : ℝ) < (n : ℝ) / 4 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hG : Continuous (fun t : ℝ => Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hd : DifferentiableAt ℂ Complex.Gamma ((((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have := congrArg Complex.re hm
      rw [rank_re] at this
      simp at this
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact hd.continuousAt.comp (f := fun t : ℝ => (((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) (x := t)
      (Continuous.continuousAt (by fun_prop))
  exact hG.norm.pow 2

/-- **Every moment of `|Γ(n/4 + it/2)|²` is finite**, at every rank. -/
theorem integrable_pow_gN (hn : 1 ≤ n) (m : ℕ) : Integrable (fun t : ℝ => t ^ m * gN n t) := by
  refine (integrable_inv_one_add_sq.const_mul (KG n m)).mono' ((continuous_pow m).mul (continuous_gN hn)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gN_nonneg n t)]
  exact pow_mul_gN_le hn m t

/-- `|Γ(n/4 − it/2)| = |Γ(n/4 + it/2)|`. -/
theorem gN_even (n : ℕ) (t : ℝ) : gN n (-t) = gN n t := by
  unfold gN
  have : ((((n : ℝ) / 4 : ℝ) : ℂ) + ((-t / 2 : ℝ) : ℂ) * Complex.I) =
      (starRingEnd ℂ) ((((n : ℝ) / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [this, Complex.Gamma_conj, Complex.norm_conj]

/-! ## 2. The Fourier transform of `|Γ(n/4 + it/2)|²` -/

/-- The weight as a complex function. -/
def wN (n : ℕ) (t : ℝ) : ℂ := (gN n t : ℂ)

theorem integrable_pow_wN (hn : 1 ≤ n) (m : ℕ) : Integrable (fun t : ℝ => t ^ m • wN n t) := by
  refine (integrable_pow_gN hn m).ofReal.congr (Eventually.of_forall fun t => ?_)
  simp only [wN, Complex.real_smul]
  push_cast
  rfl

theorem cN_pos (hn : 1 ≤ n) : 0 < cN n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [cN]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (n : ℝ) / 2 by positivity)
  positivity

/-- **`𝓕|Γ(n/4 + i·/2)|²(ξ) = cosh(2πξ)^{−n/2}/cN n`.** -/
theorem fourier_wN (hn : 1 ≤ n) (ξ : ℝ) :
    𝓕 (wN n) ξ = (((cN n)⁻¹ * Real.cosh (2 * π * ξ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) := by
  have hT := throatN_spectral_exp hn (2 * π * ξ)
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e : (∫ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • wN n v) =
      ∫ t : ℝ, Complex.exp (-((2 * π * ξ * t : ℝ) : ℂ) * Complex.I) * ((gN n t : ℝ) : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, wN]
    congr 2
    push_cast; ring
  rw [e]
  have hc : ((cN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (cN_pos hn).ne'
  rw [Complex.ofReal_mul, hT, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hc, one_mul]

theorem thrN_eq_rpow (n : ℕ) (u : ℝ) : thrN n u = ((Real.cosh u ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) := by
  rw [thrN]
  congr 1
  have hc := Real.cosh_pos u
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hc.le, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  ring_nf

theorem fourier_wN_eq (hn : 1 ≤ n) : 𝓕 (wN n) = fun ξ => (((cN n)⁻¹ : ℝ) : ℂ) * thrN n (2 * π * ξ) := by
  funext ξ
  rw [fourier_wN hn, thrN_eq_rpow, Complex.ofReal_mul]

/-! ## 3. Differentiating the Fourier integral at every rank -/

theorem moment_fourier (hn : 1 ≤ n) (j : ℕ) :
    (((cN n)⁻¹ : ℝ) : ℂ) * ((2 * π) ^ j • (Complex.I ^ j * (moment n j : ℂ))) =
      (-2 * π * Complex.I) ^ j * ∫ t : ℝ, (t : ℂ) ^ j * wN n t := by
  have hint : ∀ m : ℕ, (m : ℕ∞) ≤ (j : ℕ∞) → Integrable (fun t : ℝ => t ^ m • wN n t) := fun m _ => integrable_pow_wN hn m
  have hD := congrFun (Real.iteratedDeriv_fourier hint (le_refl _)) 0
  rw [fourier_wN_eq hn, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_smul (contDiff_thrN n j) (2 * π)] at hD
  simp only [mul_zero] at hD
  have h1 : iteratedDeriv j (thrN n) 0 = Complex.I ^ j * (moment n j : ℂ) := iteratedDeriv_throat n j
  rw [h1, Real.fourier_real_eq_integral_exp_smul] at hD
  rw [hD, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul]
  ring

/-! ## 4. The moments at every rank -/

/-- **At every rank `n ≥ 1` the tower's moments are the moments of `|Γ(n/4 + it/2)|²`**:
`⟨e₀, Jʲ e₀⟩ = cN n ∫ tʲ |Γ(n/4 + it/2)|² dt`, `cN n = 2^{n/2}/(4πΓ(n/2))`. -/
theorem allrank_moments (hn : 1 ≤ n) (j : ℕ) : moment n j = cN n * ∫ t : ℝ, t ^ j * gN n t := by
  set R := ∫ t : ℝ, t ^ j * gN n t with hR
  have h1 := moment_fourier hn j
  have hS : (∫ t : ℝ, (t : ℂ) ^ j * wN n t) = (R : ℂ) := by
    rw [hR, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [wN]
    push_cast
    ring
  rw [hS, Complex.real_smul] at h1
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hm : (((cN n)⁻¹ : ℝ) : ℂ) * (moment n j : ℂ) = (-1) ^ j * (R : ℂ) := by
    have h2 : (((2 * π : ℝ) : ℂ) * Complex.I) ^ j * ((((cN n)⁻¹ : ℝ) : ℂ) * (moment n j : ℂ)) =
        (((2 * π : ℝ) : ℂ) * Complex.I) ^ j * ((-1) ^ j * (R : ℂ)) := by
      have hneg : ((-2 : ℂ)) ^ j = (-1) ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
      push_cast at h1 ⊢
      linear_combination h1 + ((π : ℂ) ^ j * Complex.I ^ j * (R : ℂ)) * hneg
    exact mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero h2pi Complex.I_ne_zero)) h2
  have hm' : (cN n)⁻¹ * moment n j = (-1) ^ j * R := by exact_mod_cast hm
  have hsymm : (-1 : ℝ) ^ j * R = R := by
    have h := integral_neg_eq_self (fun t : ℝ => t ^ j * gN n t) volume
    have h' : ∫ t : ℝ, (-1 : ℝ) ^ j * (t ^ j * gN n t) = ∫ t : ℝ, t ^ j * gN n t := by
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show (-1 : ℝ) ^ j * (t ^ j * gN n t) = (-t) ^ j * gN n (-t)
      rw [neg_pow t j, gN_even]
      ring
    rw [hR, ← integral_const_mul, h']
  rw [hsymm] at hm'
  have hc := (cN_pos hn).ne'
  rw [← hm']
  field_simp

/-- **At every rank the cut tower is the Gauss rule of `cN n |Γ(n/4 + it/2)|² dt`.** -/
theorem allrank_cut_gauss (hn : 1 ≤ n) (N : ℕ) :
    Function.Injective (eig n N) ∧ (∀ i, 0 < U n N 0 i ^ 2) ∧ ∀ j ≤ 2 * N + 1,
      ∑ i, U n N 0 i ^ 2 * eig n N i ^ j = cN n * ∫ t : ℝ, t ^ j * gN n t := by
  obtain ⟨h1, h2, h3⟩ := cut_tower_gauss (n := n) (by omega) N
  exact ⟨h1, h2, fun j hj => (h3 j hj).trans (allrank_moments hn j)⟩

/-- **Rank 3**, the first rank the ladder of join 268 missed: `⟨e₀, Jʲ e₀⟩ = cN 3 ∫ tʲ |Γ(¾ + it/2)|² dt`. -/
theorem rank_three_moments (j : ℕ) : moment 3 j = cN 3 * ∫ t : ℝ, t ^ j * gN 3 t := allrank_moments (by norm_num) j

end RH.ThroatNodes
