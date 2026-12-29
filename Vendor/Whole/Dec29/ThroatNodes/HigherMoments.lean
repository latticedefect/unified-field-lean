import Vendor.Whole.Dec29.ThroatNodes.GaussianMoments

/-!
# HigherMoments: at ranks 4 and 8 the tower's moments are the moments of `|Γ(1 + it/2)|²` and `|Γ(2 + it/2)|²`

Tom 2026-12-29: "Now do ranks 4 and 8". `GaussianMoments.lean` closed rank 2 (`⟨e₀, Jʲ e₀⟩ = (1/2π) ∫ tʲ |Γ(½ + it/2)|² dt`). The tree has
no Fourier transform at ranks 4 or 8 (its Plancherel identity is rank 1, `sech_fourier` is rank 2), so they are built here from rank 2.

**Rank 4, the Hurwitz quaternions** (`b_m = √(m(m + 1))`, throat `sech² u`).
* `moment_mul`: the throat of rank `a + b` is the product of those of ranks `a` and `b`, so by Leibniz
  `⟨e₀, Jʲ e₀⟩_{a+b} = ∑ₖ C(j, k) ⟨e₀, Jᵏ e₀⟩_a ⟨e₀, J^{j−k} e₀⟩_b`.
* **`norm_Gamma_one_sq`**: `|Γ(1 + it/2)|² = (πt/2)/sinh(πt/2)` (`Γ(1 + z) = zΓ(z)` and the reflection formula).
* **`integral_sech_conv`**: `∫ sech a · sech(B − a) da = 2B/sinh B`, because `sinh B · sech a · sech(B − a) = tanh a + tanh(B − a)`, whose
  integral over `[−R, R]` is `log cosh(B + R) − log cosh(B − R) → 2B`. So **`conv_g2`**: the rank-2 weight convolved with itself is `4π`
  times the rank-4 weight.
* `conv_moment_ae`, **`moment_conv`**: the moments of a convolution are the binomial sums of the moments (Mathlib's `integral_convolution`).
* **`hurwitz_moments`**: `⟨e₀, Jʲ e₀⟩ = (1/π) ∫ tʲ |Γ(1 + it/2)|² dt`.

**Rank 8, the octavians** (`b_m = √(m(m + 3))`, throat `sech⁴ u`).
* **`norm_Gamma_two_sq`**: `|Γ(2 + it/2)|² = (1 + t²/4) |Γ(1 + it/2)|²`.
* `deriv_deriv_thr4`: `(sech²)'' = 4 sech² − 6 sech⁴`, so `octavian_tower`: `⟨e₀, Jʲ e₀⟩₈ = (2/3)(⟨e₀, Jʲ e₀⟩₄ + ¼ ⟨e₀, J^{j+2} e₀⟩₄)`.
* **`octavian_moments`**: `⟨e₀, Jʲ e₀⟩ = (2/3π) ∫ tʲ |Γ(2 + it/2)|² dt`.

With `cut_tower_gauss`: **`hurwitz_cut_gauss`**, **`octavian_cut_gauss`**: the cut towers of ranks 4 and 8 are the Gauss rules of
`(1/π)|Γ(1 + it/2)|² dt` and `(2/3π)|Γ(2 + it/2)|² dt`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open MeasureTheory Real Filter Topology

/-! ## 1. The weights -/

/-- The rank-2 weight `|Γ(½ + it/2)|²`. -/
def g2 (t : ℝ) : ℝ := ‖Complex.Gamma (1 / 2 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2
/-- The rank-4 weight `|Γ(1 + it/2)|²`. -/
def g4 (t : ℝ) : ℝ := ‖Complex.Gamma (1 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2
/-- The rank-8 weight `|Γ(2 + it/2)|²`. -/
def g8 (t : ℝ) : ℝ := ‖Complex.Gamma (2 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2

theorem g2_eq (t : ℝ) : g2 t = π / Real.cosh (π * t / 2) := norm_Gamma_half_sq t

theorem sinh_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 :=
  fun h => hx (Real.sinh_injective (h.trans Real.sinh_zero.symm))

/-- **`|Γ(1 + it/2)|² = (πt/2)/sinh(πt/2)`** for `t ≠ 0`. -/
theorem norm_Gamma_one_sq {t : ℝ} (ht : t ≠ 0) : g4 t = (π * t / 2) / Real.sinh (π * t / 2) := by
  set z : ℂ := ((t / 2 : ℝ) : ℂ) * Complex.I with hz
  have ht2 : ((t / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero ht two_ne_zero
  have hz0 : z ≠ 0 := mul_ne_zero ht2 Complex.I_ne_zero
  have hconj : (starRingEnd ℂ) (1 + z) = 1 - z := by
    rw [hz, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hn : ((‖Complex.Gamma (1 + z)‖ ^ 2 : ℝ) : ℂ) = Complex.Gamma (1 + z) * Complex.Gamma (1 - z) := by
    rw [← hconj, Complex.Gamma_conj, Complex.mul_conj, Complex.sq_norm]
  have h2 : Complex.Gamma (1 + z) = z * Complex.Gamma z := by rw [add_comm]; exact Complex.Gamma_add_one z hz0
  have hs : Complex.sin (π * z) = (Real.sinh (π * t / 2) : ℂ) * Complex.I := by
    rw [hz, show (π : ℂ) * (((t / 2 : ℝ) : ℂ) * Complex.I) = ((π * t / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hsh : (Real.sinh (π * t / 2) : ℂ) ≠ 0 := by
    exact_mod_cast sinh_ne_zero (by positivity : π * t / 2 ≠ 0)
  have key : Complex.Gamma (1 + z) * Complex.Gamma (1 - z) = ((π * t / 2 / Real.sinh (π * t / 2) : ℝ) : ℂ) := by
    rw [h2, mul_assoc, Complex.Gamma_mul_Gamma_one_sub, hs, hz]
    push_cast
    field_simp
  unfold g4
  exact_mod_cast hn.trans key

/-- **`|Γ(2 + it/2)|² = (1 + t²/4) |Γ(1 + it/2)|²`.** -/
theorem norm_Gamma_two_sq (t : ℝ) : g8 t = (1 + t ^ 2 / 4) * g4 t := by
  have h1 : (1 + ((t / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have h : Complex.Gamma (2 + ((t / 2 : ℝ) : ℂ) * Complex.I) =
      (1 + ((t / 2 : ℝ) : ℂ) * Complex.I) * Complex.Gamma (1 + ((t / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [show (2 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I = (1 + ((t / 2 : ℝ) : ℂ) * Complex.I) + 1 by ring]
    exact Complex.Gamma_add_one _ h1
  unfold g8 g4
  rw [h, norm_mul, mul_pow]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-! ## 2. `∫ sech a · sech(B − a) da = 2B/sinh B` -/

theorem sinh_mul_sech_sech (B a : ℝ) :
    Real.sinh B * ((Real.cosh a)⁻¹ * (Real.cosh (B - a))⁻¹) = Real.tanh a + Real.tanh (B - a) := by
  have h1 := (Real.cosh_pos a).ne'
  have h2 := (Real.cosh_pos (B - a)).ne'
  have hB : Real.sinh B = Real.sinh a * Real.cosh (B - a) + Real.cosh a * Real.sinh (B - a) := by
    rw [← Real.sinh_add]; congr 1; ring
  rw [hB, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem integrable_sech : Integrable (fun x : ℝ => (Real.cosh x)⁻¹) := by
  have h := (integrable_exp_div_cosh 0 (by rw [abs_zero]; exact Real.pi_pos)).comp_div Real.pi_ne_zero
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [zero_mul, Real.exp_zero, one_mul]
  rw [mul_div_cancel₀ x Real.pi_ne_zero]

theorem integrable_sech_sech (B : ℝ) : Integrable (fun a : ℝ => (Real.cosh a)⁻¹ * (Real.cosh (B - a))⁻¹) := by
  refine integrable_sech.mono' ?_ (Eventually.of_forall fun a => ?_)
  · exact (((Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne').mul
      ((Real.continuous_cosh.comp (continuous_const.sub continuous_id)).inv₀ fun x => (Real.cosh_pos _).ne'))).aestronglyMeasurable
  · have h1 := Real.cosh_pos a
    have h2 := Real.cosh_pos (B - a)
    have h3 : (Real.cosh (B - a))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (Real.cosh a)⁻¹ * (Real.cosh (B - a))⁻¹ ≤ (Real.cosh a)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr h1.le)
      _ = (Real.cosh a)⁻¹ := mul_one _

theorem log_cosh_eq (x : ℝ) : Real.log (Real.cosh x) = x - Real.log 2 + Real.log (1 + Real.exp (-2 * x)) := by
  have he : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
  have hc : Real.cosh x = Real.exp x * (1 + Real.exp (-2 * x)) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, he]
  rw [hc, Real.log_div (by positivity) two_ne_zero, Real.log_mul (Real.exp_pos x).ne' (by positivity), Real.log_exp]
  ring

theorem log_cosh_eq' (x : ℝ) : Real.log (Real.cosh x) = -x - Real.log 2 + Real.log (1 + Real.exp (2 * x)) := by
  have h := log_cosh_eq (-x)
  rw [Real.cosh_neg] at h
  rw [h]; ring_nf

theorem tendsto_exp_lin {c : ℝ} : Tendsto (fun R : ℝ => Real.exp (c - 2 * R)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have : Tendsto (fun R : ℝ => 2 * R - c) atTop atTop :=
    tendsto_atTop_add_const_right _ (-c) (tendsto_id.const_mul_atTop two_pos) |>.congr fun R => by simp only [id]; ring
  exact (tendsto_neg_atTop_atBot.comp this).congr fun R => by simp

/-- **`∫ (tanh a + tanh(B − a)) da = 2B`.** -/
theorem integral_tanh_add (B : ℝ) : ∫ a : ℝ, (Real.tanh a + Real.tanh (B - a)) = 2 * B := by
  have hfun : (fun a : ℝ => Real.tanh a + Real.tanh (B - a)) =
      fun a => Real.sinh B * ((Real.cosh a)⁻¹ * (Real.cosh (B - a))⁻¹) := funext fun a => (sinh_mul_sech_sech B a).symm
  have hint : Integrable (fun a : ℝ => Real.tanh a + Real.tanh (B - a)) := by
    rw [hfun]; exact (integrable_sech_sech B).const_mul _
  have hlim := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  set F : ℝ → ℝ := fun a => Real.log (Real.cosh a) - Real.log (Real.cosh (B - a)) with hFdef
  have hF : ∀ R : ℝ, ∫ a in (-R)..R, (Real.tanh a + Real.tanh (B - a)) = F R - F (-R) := by
    intro R
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have h1 : HasDerivAt (fun a => Real.log (Real.cosh a)) (Real.tanh x) x := by
        have := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
        rwa [← Real.tanh_eq_sinh_div_cosh] at this
      have h2 : HasDerivAt (fun a => Real.log (Real.cosh (B - a))) (-Real.tanh (B - x)) x := by
        have := ((hasDerivAt_id' x).const_sub B).cosh.log (Real.cosh_pos _).ne'
        rw [Real.tanh_eq_sinh_div_cosh]
        convert this using 1
        ring
      convert h1.sub h2 using 1
      ring
    · exact hint.intervalIntegrable
  have heq : ∀ R : ℝ, F R - F (-R) =
      2 * B + Real.log (1 + Real.exp (-2 * B - 2 * R)) - Real.log (1 + Real.exp (2 * B - 2 * R)) := by
    intro R
    simp only [hFdef, Real.cosh_neg, sub_neg_eq_add]
    rw [log_cosh_eq (B + R), log_cosh_eq' (B - R)]
    ring_nf
  have hval : Tendsto (fun R : ℝ => F R - F (-R)) atTop (𝓝 (2 * B)) := by
    have e1 := ((tendsto_exp_lin (c := -2 * B)).const_add 1).log (by norm_num)
    have e2 := ((tendsto_exp_lin (c := 2 * B)).const_add 1).log (by norm_num)
    have := (tendsto_const_nhds (x := 2 * B)).add e1 |>.sub e2
    simp only [add_zero, Real.log_one, sub_zero] at this
    exact this.congr fun R => (heq R).symm
  have hlim' : Tendsto (fun R : ℝ => ∫ a in (-R)..R, (Real.tanh a + Real.tanh (B - a))) atTop
      (𝓝 (∫ a : ℝ, (Real.tanh a + Real.tanh (B - a)))) := by simpa using hlim
  exact tendsto_nhds_unique hlim' (hval.congr fun R => (hF R).symm)

/-- **`∫ sech a · sech(B − a) da = 2B/sinh B`** for `B ≠ 0`. -/
theorem integral_sech_conv {B : ℝ} (hB : B ≠ 0) :
    ∫ a : ℝ, (Real.cosh a)⁻¹ * (Real.cosh (B - a))⁻¹ = 2 * B / Real.sinh B := by
  have h := integral_tanh_add B
  rw [show (fun a : ℝ => Real.tanh a + Real.tanh (B - a)) =
      fun a => Real.sinh B * ((Real.cosh a)⁻¹ * (Real.cosh (B - a))⁻¹) from funext fun a => (sinh_mul_sech_sech B a).symm,
    integral_const_mul] at h
  rw [eq_div_iff (sinh_ne_zero hB), mul_comm, h]

/-- **The rank-2 weight convolved with itself is `4π` times the rank-4 weight**: `∫ g₂(s) g₂(τ − s) ds = 4π g₄(τ)`, `τ ≠ 0`. -/
theorem conv_g2 {τ : ℝ} (hτ : τ ≠ 0) : ∫ s : ℝ, g2 s * g2 (τ - s) = 4 * π * g4 τ := by
  have hB : π * τ / 2 ≠ 0 := by positivity
  have h1 : ∀ s : ℝ, g2 s * g2 (τ - s) =
      π ^ 2 * (fun y : ℝ => (Real.cosh y)⁻¹ * (Real.cosh (π * τ / 2 - y))⁻¹) (π / 2 * s) := by
    intro s
    simp only [g2_eq]
    rw [show π * (τ - s) / 2 = π * τ / 2 - π / 2 * s by ring, show π * s / 2 = π / 2 * s by ring]
    field_simp
  have hsub : ∫ s : ℝ, (Real.cosh (π / 2 * s))⁻¹ * (Real.cosh (π * τ / 2 - π / 2 * s))⁻¹ =
      |(π / 2)⁻¹| • ∫ y : ℝ, (Real.cosh y)⁻¹ * (Real.cosh (π * τ / 2 - y))⁻¹ :=
    Measure.integral_comp_mul_left (fun y : ℝ => (Real.cosh y)⁻¹ * (Real.cosh (π * τ / 2 - y))⁻¹) (π / 2)
  simp_rw [h1]
  rw [integral_const_mul, hsub, integral_sech_conv hB, norm_Gamma_one_sq hτ, smul_eq_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (π / 2)⁻¹)]
  field_simp
  ring

/-! ## 3. The moments of the convolution -/

theorem integrable_pow_g2 (n : ℕ) : Integrable (fun s : ℝ => s ^ n * g2 s) := by
  have h := ((integrable_pow_sechC n).re.comp_div two_ne_zero).const_mul (2 ^ n * π)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [sechC, g2_eq, RCLike.re_to_complex, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
  rw [div_pow, show π * (x / 2) = π * x / 2 by ring]
  field_simp

/-- `s ↦ sᵏ g₂(s)`. -/
def G (k : ℕ) (s : ℝ) : ℝ := s ^ k * g2 s

theorem integrable_G (k : ℕ) : Integrable (G k) := by
  unfold G; exact integrable_pow_g2 k

theorem conv_G (k l : ℕ) (τ : ℝ) :
    convolution (G k) (G l) (ContinuousLinearMap.mul ℝ ℝ) volume τ = ∫ s : ℝ, s ^ k * (τ - s) ^ l * (g2 s * g2 (τ - s)) := by
  rw [convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [ContinuousLinearMap.mul_apply', G]
  ring

/-- **The moments of the self-convolution, almost everywhere**: `τʲ (g₂ ⋆ g₂)(τ) = ∑ₖ C(j, k) (sᵏg₂ ⋆ s^{j−k}g₂)(τ)`. -/
theorem conv_moment_ae (j : ℕ) :
    (fun τ : ℝ => τ ^ j * ∫ s : ℝ, g2 s * g2 (τ - s)) =ᵐ[volume]
      fun τ => ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * convolution (G k) (G (j - k)) (ContinuousLinearMap.mul ℝ ℝ) volume τ := by
  have hex : ∀ᵐ τ : ℝ, ∀ k ∈ Finset.range (j + 1), ConvolutionExistsAt (G k) (G (j - k)) τ (ContinuousLinearMap.mul ℝ ℝ) volume :=
    (eventually_all_finset _).mpr fun k _ =>
      (integrable_G k).ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
        (integrable_G (j - k))
  filter_upwards [hex] with τ hτ
  simp only [conv_G]
  have hi : ∀ k ∈ Finset.range (j + 1),
      Integrable (fun s : ℝ => (j.choose k : ℝ) * (s ^ k * (τ - s) ^ (j - k) * (g2 s * g2 (τ - s)))) := by
    intro k hk
    have := (hτ k hk).const_mul (j.choose k : ℝ)
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only [ContinuousLinearMap.mul_apply', G]
    ring
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have hb : τ ^ j = (s + (τ - s)) ^ j := by ring
  simp only
  rw [hb, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem integrable_conv_moment (j : ℕ) : Integrable (fun τ : ℝ => τ ^ j * ∫ s : ℝ, g2 s * g2 (τ - s)) := by
  refine Integrable.congr ?_ (conv_moment_ae j).symm
  refine integrable_finsetSum _ fun k _ => ?_
  exact (((integrable_G k)).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_G (j - k))).const_mul _

/-- **The moments of a convolution are the binomial sums of the moments.** -/
theorem moment_conv (j : ℕ) :
    ∫ τ : ℝ, τ ^ j * (∫ s : ℝ, g2 s * g2 (τ - s)) =
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * ((∫ s, s ^ k * g2 s) * (∫ s, s ^ (j - k) * g2 s)) := by
  have hG : ∀ k, Integrable (G k) := integrable_G
  rw [integral_congr_ae (conv_moment_ae j), integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_convolution (ContinuousLinearMap.mul ℝ ℝ) (hG k) (hG (j - k))]
    simp only [ContinuousLinearMap.mul_apply', G]
  · intro k _
    exact (((integrable_G k)).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_G (j - k))).const_mul _

/-! ## 4. The tower side: Leibniz -/

/-- The throat of rank `n`, as `iteratedDeriv_throat` writes it. -/
def thrN (n : ℕ) (u : ℝ) : ℂ := (((√(Real.cosh u))⁻¹ ^ n : ℝ) : ℂ)

theorem contDiff_thrN (n : ℕ) (j : ℕ) : ContDiff ℝ j (thrN n) := by
  unfold thrN
  have hs : ContDiff ℝ j fun u => √(Real.cosh u) := Real.contDiff_cosh.sqrt fun x => (Real.cosh_pos x).ne'
  have hi : ContDiff ℝ j fun u => (√(Real.cosh u))⁻¹ :=
    hs.inv fun x => (Real.sqrt_pos.mpr (Real.cosh_pos x)).ne'
  exact Complex.ofRealCLM.contDiff.comp (hi.pow n)

theorem thrN_add (a b : ℕ) : thrN (a + b) = thrN a * thrN b := by
  funext u
  simp only [thrN, Pi.mul_apply, pow_add]
  push_cast
  ring

/-- **Leibniz on the tower**: `⟨e₀, Jʲ e₀⟩_{a+b} = ∑ₖ C(j, k) ⟨e₀, Jᵏ e₀⟩_a ⟨e₀, J^{j−k} e₀⟩_b`. -/
theorem moment_mul (a b j : ℕ) :
    moment (a + b) j = ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * moment a k * moment b (j - k) := by
  have h := iteratedDeriv_throat (a + b) j
  change iteratedDeriv j (thrN (a + b)) 0 = _ at h
  rw [thrN_add, iteratedDeriv_mul ((contDiff_thrN a j).contDiffAt) ((contDiff_thrN b j).contDiffAt)] at h
  have ha : ∀ k, iteratedDeriv k (thrN a) 0 = Complex.I ^ k * (moment a k : ℂ) := fun k => iteratedDeriv_throat a k
  have hb : ∀ k, iteratedDeriv k (thrN b) 0 = Complex.I ^ k * (moment b k : ℂ) := fun k => iteratedDeriv_throat b k
  simp only [ha, hb] at h
  have h2 : Complex.I ^ j * (moment (a + b) j : ℂ) =
      Complex.I ^ j * ((∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * moment a k * moment b (j - k) : ℝ) : ℂ) := by
    rw [← h]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have : Complex.I ^ j = Complex.I ^ k * Complex.I ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
    rw [this]
    ring
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) h2

/-! ## 5. Rank 4: the Hurwitz quaternions -/

theorem conv_ae_g4 (j : ℕ) :
    (fun τ : ℝ => τ ^ j * ∫ s : ℝ, g2 s * g2 (τ - s)) =ᵐ[volume] fun τ => 4 * π * (τ ^ j * g4 τ) := by
  have h0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton 0
  filter_upwards [h0] with τ hτ
  rw [conv_g2 hτ]; ring

theorem integrable_pow_g4 (j : ℕ) : Integrable (fun τ : ℝ => τ ^ j * g4 τ) := by
  have h := ((integrable_conv_moment j).congr (conv_ae_g4 j)).const_mul (4 * π)⁻¹
  refine h.congr (Eventually.of_forall fun τ => ?_)
  simp only
  field_simp

/-- **At rank 4 the tower's moments are the moments of `|Γ(1 + it/2)|²`**: `⟨e₀, Jʲ e₀⟩ = (1/π) ∫ tʲ |Γ(1 + it/2)|² dt`. -/
theorem hurwitz_moments (j : ℕ) : moment 4 j = 1 / π * ∫ t : ℝ, t ^ j * g4 t := by
  have hmul := moment_mul 2 2 j
  norm_num at hmul
  have hc := moment_conv j
  rw [integral_congr_ae (conv_ae_g4 j), integral_const_mul] at hc
  have h2 : ∀ k, moment 2 k = 1 / (2 * π) * ∫ s : ℝ, s ^ k * g2 s := fun k => gaussian_moments k
  rw [hmul]
  simp only [h2]
  have hpi := Real.pi_pos
  have : ∫ t : ℝ, t ^ j * g4 t = (4 * π)⁻¹ * ∑ k ∈ Finset.range (j + 1),
      (j.choose k : ℝ) * ((∫ s, s ^ k * g2 s) * (∫ s, s ^ (j - k) * g2 s)) := by
    rw [← hc]; field_simp
  rw [this, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp
  ring

/-! ## 6. Rank 8: the octavians -/

theorem thrN_four (u : ℝ) : thrN 4 u = (((Real.cosh u)⁻¹ ^ 2 : ℝ) : ℂ) := by
  rw [thrN, show 4 = 2 * 2 by rfl, pow_mul, inv_pow, Real.sq_sqrt (Real.cosh_pos u).le, inv_pow]

theorem thrN_eight (u : ℝ) : thrN 8 u = (((Real.cosh u)⁻¹ ^ 4 : ℝ) : ℂ) := by
  rw [thrN, show 8 = 2 * 4 by rfl, pow_mul, inv_pow, Real.sq_sqrt (Real.cosh_pos u).le, inv_pow]

/-- `p = sech²`: `p' = −2 tanh · p`. -/
theorem hasDerivAt_sech_sq (u : ℝ) :
    HasDerivAt (fun x => (Real.cosh x)⁻¹ ^ 2) (-2 * Real.tanh u * (Real.cosh u)⁻¹ ^ 2) u := by
  have hc := (Real.cosh_pos u).ne'
  have h := ((Real.hasDerivAt_cosh u).inv hc).pow 2
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [Pi.inv_apply]
  norm_num
  field_simp

theorem hasDerivAt_tanh' (u : ℝ) : HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := by
  have hc := (Real.cosh_pos u).ne'
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc
  have hf : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [hf]
  convert h using 1
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  field_simp
  linarith

/-- **`(sech²)'' = 4 sech² − 6 sech⁴`**, on the throats: `(thrN 4)'' = 4 thrN 4 − 6 thrN 8`. -/
theorem deriv_deriv_thr4 : deriv (deriv (thrN 4)) = fun u => 4 * thrN 4 u - 6 * thrN 8 u := by
  have d1 : deriv (thrN 4) = fun u => (((-2 * Real.tanh u * (Real.cosh u)⁻¹ ^ 2) : ℝ) : ℂ) := by
    funext u
    have : thrN 4 = fun x => (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) := funext thrN_four
    rw [this]
    exact ((hasDerivAt_sech_sq u).ofReal_comp).deriv
  funext u
  rw [d1]
  have hR : HasDerivAt (fun x => -2 * Real.tanh x * (Real.cosh x)⁻¹ ^ 2)
      (-2 * (Real.cosh u)⁻¹ ^ 2 * (Real.cosh u)⁻¹ ^ 2 + -2 * Real.tanh u * (-2 * Real.tanh u * (Real.cosh u)⁻¹ ^ 2)) u := by
    have := ((hasDerivAt_tanh' u).const_mul (-2)).mul (hasDerivAt_sech_sq u)
    exact this
  rw [hR.ofReal_comp.deriv, thrN_four, thrN_eight]
  have hc := (Real.cosh_pos u).ne'
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have ht2 : Real.tanh u ^ 2 = 1 - (Real.cosh u)⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
  have hreal : -2 * (Real.cosh u)⁻¹ ^ 2 * (Real.cosh u)⁻¹ ^ 2 + -2 * Real.tanh u * (-2 * Real.tanh u * (Real.cosh u)⁻¹ ^ 2) =
      4 * (Real.cosh u)⁻¹ ^ 2 - 6 * (Real.cosh u)⁻¹ ^ 4 := by
    have e : -2 * (Real.cosh u)⁻¹ ^ 2 * (Real.cosh u)⁻¹ ^ 2 + -2 * Real.tanh u * (-2 * Real.tanh u * (Real.cosh u)⁻¹ ^ 2) =
        -2 * (Real.cosh u)⁻¹ ^ 2 * (Real.cosh u)⁻¹ ^ 2 + 4 * Real.tanh u ^ 2 * (Real.cosh u)⁻¹ ^ 2 := by ring
    rw [e, ht2]; ring
  rw [hreal]
  push_cast
  ring

theorem thrN_eight_eq : thrN 8 = fun u => 2 / 3 * thrN 4 u - 1 / 6 * deriv (deriv (thrN 4)) u := by
  funext u
  rw [deriv_deriv_thr4]
  ring

/-- **The octavian tower from the Hurwitz tower**: `⟨e₀, Jʲ e₀⟩₈ = (2/3)(⟨e₀, Jʲ e₀⟩₄ + ¼ ⟨e₀, J^{j+2} e₀⟩₄)`. -/
theorem octavian_tower (j : ℕ) : moment 8 j = 2 / 3 * (moment 4 j + 1 / 4 * moment 4 (j + 2)) := by
  have h := iteratedDeriv_throat 8 j
  change iteratedDeriv j (thrN 8) 0 = _ at h
  have hdd : ContDiff ℝ j (deriv (deriv (thrN 4))) := by
    rw [deriv_deriv_thr4]
    exact (contDiff_const.mul (contDiff_thrN 4 j)).sub (contDiff_const.mul (contDiff_thrN 8 j))
  rw [thrN_eight_eq] at h
  have e : (fun u => 2 / 3 * thrN 4 u - 1 / 6 * deriv (deriv (thrN 4)) u) =
      (fun u => 2 / 3 * thrN 4 u) - (fun u => 1 / 6 * deriv (deriv (thrN 4)) u) := rfl
  rw [e] at h
  rw [iteratedDeriv_sub ((contDiff_const.mul (contDiff_thrN 4 j)).contDiffAt) ((contDiff_const.mul hdd).contDiffAt),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field] at h
  have h4 : iteratedDeriv j (thrN 4) 0 = Complex.I ^ j * (moment 4 j : ℂ) := iteratedDeriv_throat 4 j
  have h42 : iteratedDeriv j (deriv (deriv (thrN 4))) 0 = Complex.I ^ (j + 2) * (moment 4 (j + 2) : ℂ) := by
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact iteratedDeriv_throat 4 (j + 2)
  rw [h4, h42] at h
  have h2 : Complex.I ^ j * (moment 8 j : ℂ) = Complex.I ^ j * ((2 / 3 * (moment 4 j + 1 / 4 * moment 4 (j + 2)) : ℝ) : ℂ) := by
    rw [← h, pow_add, Complex.I_sq]
    push_cast
    ring
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) h2

/-- **At rank 8 the tower's moments are the moments of `|Γ(2 + it/2)|²`**: `⟨e₀, Jʲ e₀⟩ = (2/3π) ∫ tʲ |Γ(2 + it/2)|² dt`. -/
theorem octavian_moments (j : ℕ) : moment 8 j = 2 / (3 * π) * ∫ t : ℝ, t ^ j * g8 t := by
  have hsplit : ∫ t : ℝ, t ^ j * g8 t = (∫ t : ℝ, t ^ j * g4 t) + 1 / 4 * ∫ t : ℝ, t ^ (j + 2) * g4 t := by
    have e : (fun t : ℝ => t ^ j * g8 t) = fun t => t ^ j * g4 t + 1 / 4 * (t ^ (j + 2) * g4 t) :=
      funext fun t => by rw [norm_Gamma_two_sq]; ring
    rw [e, integral_add (integrable_pow_g4 j) ((integrable_pow_g4 (j + 2)).const_mul (1 / 4)), integral_const_mul]
  rw [octavian_tower, hurwitz_moments, hurwitz_moments, hsplit]
  have hpi := Real.pi_pos
  field_simp

/-! ## 7. The Gauss rules of the measures -/

/-- **The rank-4 cut tower is the Gauss rule of `(1/π)|Γ(1 + it/2)|² dt`.** -/
theorem hurwitz_cut_gauss (N : ℕ) :
    Function.Injective (eig 4 N) ∧ (∀ i, 0 < U 4 N 0 i ^ 2) ∧ ∀ j ≤ 2 * N + 1,
      ∑ i, U 4 N 0 i ^ 2 * eig 4 N i ^ j = 1 / π * ∫ t : ℝ, t ^ j * g4 t := by
  obtain ⟨h1, h2, h3⟩ := cut_tower_gauss (n := 4) (by norm_num) N
  exact ⟨h1, h2, fun j hj => (h3 j hj).trans (hurwitz_moments j)⟩

/-- **The rank-8 cut tower is the Gauss rule of `(2/3π)|Γ(2 + it/2)|² dt`.** -/
theorem octavian_cut_gauss (N : ℕ) :
    Function.Injective (eig 8 N) ∧ (∀ i, 0 < U 8 N 0 i ^ 2) ∧ ∀ j ≤ 2 * N + 1,
      ∑ i, U 8 N 0 i ^ 2 * eig 8 N i ^ j = 2 / (3 * π) * ∫ t : ℝ, t ^ j * g8 t := by
  obtain ⟨h1, h2, h3⟩ := cut_tower_gauss (n := 8) (by norm_num) N
  exact ⟨h1, h2, fun j hj => (h3 j hj).trans (octavian_moments j)⟩

end RH.ThroatNodes
