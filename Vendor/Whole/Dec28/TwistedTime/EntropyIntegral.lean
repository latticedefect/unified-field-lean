import Vendor.Whole.Dec28.TwistedTime.Periods

/-!
# The integral behind Turok and Boyle's gravitational entropy

Tom, 2026-12-28: "Prove the entropy".

Turok and Boyle (arXiv:2201.07279) take the gravitational entropy of a universe to be the exponent `iS/ħ` of its action around one loop of imaginary conformal time. In the units
`a'² = a⁴ − K a² + 1` that exponent is a constant times `loopE K`, the integral of `a'²` around the loop (`Instanton.lean`). Here `loopE` is written on the half circle, for `K > −2`,
with `lapse K θ = 4 cos² θ + (2 + K) sin² θ`:

  `loopE K = (2 − K) ∫₀^π cos² θ (lapse − 2)/√lapse dθ`.

* `J₀_eq_life`: `∫₀^π dθ/√lapse` is the conformal length `life (−K)` of the universe of opposite curvature, half the loop of imaginary time.
* `loopE_eq`: `3 loopE K = 2 (2 + K) J₀ − K J₁`, `J₁ = ∫₀^π √lapse`.
* `loopE_two`: it vanishes at Einstein's static universe `K = 2`. `loopE_pos`, `loopE_neg`: it is positive for `−2 < K < 2` and negative for `K > 2`.
* **`first_law_unit`**: `3 loopE − 2 K loopE' = 4 life (−K)`. This is the first law, in `GravitationalEntropy.lean`.
* `loopE_tendsto`: `loopE K / K^{3/2} → −2/3` as `K → ∞`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTime

open Real Set Filter Topology MeasureTheory
open RH.GaussMean (mean gauss_circle)
open RH.TwistedTime.IsAeon (life)

/-- `4 cos² θ + (2 + K) sin² θ`. -/
def lapse (K θ : ℝ) : ℝ := 4 * cos θ ^ 2 + (2 + K) * sin θ ^ 2

theorem lapse_eq (K θ : ℝ) : lapse K θ = 4 - (2 - K) * sin θ ^ 2 := by
  unfold lapse; linear_combination 4 * sin_sq_add_cos_sq θ

theorem lapse_ge {K δ : ℝ} (h4 : δ ≤ 4) (hK : δ ≤ 2 + K) (θ : ℝ) : δ ≤ lapse K θ := by
  unfold lapse
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (cos θ), sq_nonneg (sin θ), mul_nonneg (sub_nonneg.2 h4) (sq_nonneg (cos θ)),
    mul_nonneg (sub_nonneg.2 hK) (sq_nonneg (sin θ))]

theorem lapse_pos {K : ℝ} (hK : -2 < K) (θ : ℝ) : 0 < lapse K θ :=
  lt_of_lt_of_le (lt_min (by norm_num) (by linarith : (0 : ℝ) < 2 + K)) (lapse_ge (min_le_left _ _) (min_le_right _ _) θ)

theorem continuous_lapse (K : ℝ) : Continuous (lapse K) := by unfold lapse; fun_prop

theorem continuous_sqrt_lapse (K : ℝ) : Continuous fun θ => √(lapse K θ) := continuous_sqrt.comp (continuous_lapse K)

theorem hasDerivAt_lapse (K θ : ℝ) : HasDerivAt (lapse K) (-2 * (2 - K) * (sin θ * cos θ)) θ := by
  have h : HasDerivAt (fun θ => 4 - (2 - K) * sin θ ^ 2) _ θ := (((hasDerivAt_sin θ).fun_pow 2).const_mul (2 - K)).const_sub 4
  rw [show lapse K = fun θ => 4 - (2 - K) * sin θ ^ 2 from funext (lapse_eq K)]
  exact h.congr_deriv (by push_cast; ring)

theorem hasDerivAt_sqrt_lapse {K : ℝ} (hK : -2 < K) (θ : ℝ) :
    HasDerivAt (fun θ => √(lapse K θ)) (-(2 - K) * (sin θ * cos θ) / √(lapse K θ)) θ := by
  refine ((hasDerivAt_lapse K θ).sqrt (lapse_pos hK θ).ne').congr_deriv ?_
  have := (sqrt_pos.2 (lapse_pos hK θ)).ne'
  field_simp

/-- Half the loop of imaginary time. -/
def J₀ (K : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, 1 / √(lapse K θ)

/-- The integral of the root. -/
def J₁ (K : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, √(lapse K θ)

/-- **The integral of `a'²` around the loop of imaginary time**, on the half circle. -/
def loopE (K : ℝ) : ℝ := (2 - K) * ∫ θ in (0 : ℝ)..π, cos θ ^ 2 * (lapse K θ - 2) / √(lapse K θ)

/-- **Half the loop of imaginary time is the conformal length of the universe of opposite curvature.** -/
theorem J₀_eq_life {K : ℝ} (hK : -2 < K) : J₀ K = life (-K) := by
  have h := gauss_circle (α := 2) (β := √(2 + K)) two_pos (sqrt_pos.2 (by linarith))
  rw [life_of_lt (by linarith), sub_neg_eq_add, ← h, J₀]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show 1 / √(lapse K θ) = 1 / √(2 ^ 2 * cos θ ^ 2 + √(2 + K) ^ 2 * sin θ ^ 2)
  rw [sq_sqrt (by linarith), lapse]
  norm_num

section Integrals

variable {K : ℝ}

theorem cont_div (hK : -2 < K) {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun θ => f θ / √(lapse K θ) :=
  hf.div (continuous_sqrt_lapse K) fun θ => (sqrt_pos.2 (lapse_pos hK θ)).ne'

/-- **Integration by parts**: the loop integral in terms of the two complete integrals. -/
theorem loopE_eq (hK : -2 < K) : 3 * loopE K = 2 * (2 + K) * J₀ K - K * J₁ K := by
  have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt (fun θ => sin θ * cos θ * √(lapse K θ))
      ((4 - (8 + 2 * (2 - K)) * sin θ ^ 2 + 3 * (2 - K) * sin θ ^ 4) / √(lapse K θ)) θ := fun θ _ => by
    have hs := sqrt_pos.2 (lapse_pos hK θ)
    have h := ((hasDerivAt_sin θ).fun_mul (hasDerivAt_cos θ)).fun_mul (hasDerivAt_sqrt_lapse hK θ)
    refine h.congr_deriv ?_
    have e1 : √(lapse K θ) ^ 2 = 4 - (2 - K) * sin θ ^ 2 := by rw [sq_sqrt (lapse_pos hK θ).le, lapse_eq]
    have e2 : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    field_simp
    rw [e1, e2]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cont_div hK (by fun_prop)).intervalIntegrable 0 π)
  simp only [sin_pi, sin_zero, zero_mul, sub_zero] at hi
  have key : ∀ θ, 3 * ((2 - K) * (cos θ ^ 2 * (lapse K θ - 2) / √(lapse K θ))) =
      2 * (2 + K) * (1 / √(lapse K θ)) - K * √(lapse K θ) +
        (2 - K) * ((4 - (8 + 2 * (2 - K)) * sin θ ^ 2 + 3 * (2 - K) * sin θ ^ 4) / √(lapse K θ)) := fun θ => by
    have hs := sqrt_pos.2 (lapse_pos hK θ)
    have e1 : √(lapse K θ) ^ 2 = 4 - (2 - K) * sin θ ^ 2 := by rw [sq_sqrt (lapse_pos hK θ).le, lapse_eq]
    have e2 : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    field_simp
    rw [e1, e2, lapse_eq]
    ring
  have i1 := (cont_div hK (continuous_const (y := (1 : ℝ)))).intervalIntegrable (μ := volume) 0 π
  have i2 := (continuous_sqrt_lapse K).intervalIntegrable (μ := volume) 0 π
  have i3 := (cont_div hK (f := fun θ => 4 - (8 + 2 * (2 - K)) * sin θ ^ 2 + 3 * (2 - K) * sin θ ^ 4) (by fun_prop)).intervalIntegrable (μ := volume) 0 π
  unfold loopE J₀ J₁
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr fun θ _ => key θ,
    intervalIntegral.integral_add ((i1.const_mul _).sub (i2.const_mul _)) (i3.const_mul _), intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi]
  ring

/-- **It vanishes at Einstein's static universe.** -/
theorem loopE_two : loopE 2 = 0 := by simp [loopE]

theorem J₀_pos (hK : -2 < K) : 0 < J₀ K :=
  intervalIntegral.intervalIntegral_pos_of_pos (cont_div hK continuous_const |>.intervalIntegrable 0 π)
    (fun θ => one_div_pos.2 (sqrt_pos.2 (lapse_pos hK θ))) pi_pos

theorem J₁_pos (hK : -2 < K) : 0 < J₁ K :=
  intervalIntegral.intervalIntegral_pos_of_pos ((continuous_sqrt_lapse K).intervalIntegrable 0 π) (fun θ => sqrt_pos.2 (lapse_pos hK θ)) pi_pos

theorem inner_pos (hK : 0 < K) : 0 < ∫ θ in (0 : ℝ)..π, cos θ ^ 2 * (lapse K θ - 2) / √(lapse K θ) := by
  have hK' : -2 < K := by linarith
  have hge : ∀ θ, 0 < lapse K θ - 2 := fun θ => by
    have := lt_of_lt_of_le (lt_min (by norm_num) (by linarith) : (2 : ℝ) < min 4 (2 + K)) (lapse_ge (min_le_left _ _) (min_le_right _ _) θ)
    linarith
  refine intervalIntegral.integral_pos pi_pos (cont_div hK' ((continuous_cos.pow 2).mul ((continuous_lapse K).sub continuous_const))).continuousOn
    (fun θ _ => ?_) ⟨0, ⟨le_rfl, pi_pos.le⟩, ?_⟩
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (hge θ).le) (sqrt_nonneg _)
  · rw [cos_zero]
    exact div_pos (mul_pos (by norm_num) (hge 0)) (sqrt_pos.2 (lapse_pos hK' 0))

/-- It is positive for `−2 < K < 2`. -/
theorem loopE_pos (h1 : -2 < K) (h2 : K < 2) : 0 < loopE K := by
  rcases lt_or_ge 0 K with h | h
  · exact mul_pos (by linarith) (inner_pos h)
  · have h3 := loopE_eq h1
    nlinarith [J₀_pos h1, J₁_pos h1, mul_nonneg (neg_nonneg.2 h) (J₁_pos h1).le, mul_pos (by linarith : 0 < 2 + K) (J₀_pos h1)]

/-- It is negative for `K > 2`. -/
theorem loopE_neg (h : 2 < K) : loopE K < 0 := mul_neg_of_neg_of_pos (by linarith) (inner_pos (by linarith))

/-! ## The derivative in the curvature -/

theorem hasDerivAt_param {F F' : ℝ → ℝ → ℝ} {C ε : ℝ} (hε : 0 < ε) (hF : ∀ k ∈ Metric.ball K ε, Continuous (F k)) (hF' : Continuous (F' K))
    (hb : ∀ k ∈ Metric.ball K ε, ∀ θ, |F' k θ| ≤ C) (hd : ∀ k ∈ Metric.ball K ε, ∀ θ, HasDerivAt (fun k => F k θ) (F' k θ) k) :
    HasDerivAt (fun k => ∫ θ in (0 : ℝ)..π, F k θ) (∫ θ in (0 : ℝ)..π, F' K θ) K :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) (Metric.ball_mem_nhds K hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds K hε) fun k hk => (hF k hk).aestronglyMeasurable)
    ((hF K (Metric.mem_ball_self hε)).intervalIntegrable 0 π) hF'.aestronglyMeasurable (Eventually.of_forall fun θ _ k hk => hb k hk θ)
    intervalIntegrable_const (Eventually.of_forall fun θ _ k hk => hd k hk θ)).2

theorem ball_ge (hK : -2 < K) {k : ℝ} (hk : k ∈ Metric.ball K (min 1 ((2 + K) / 2))) : min 1 ((2 + K) / 2) ≤ 2 + k ∧ -2 < k := by
  have h1 : 0 < min 1 ((2 + K) / 2) := lt_min one_pos (by linarith)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hk
  have h2 := min_le_right 1 ((2 + K) / 2)
  constructor <;> linarith [hk.1]

theorem hasDerivAt_lapse_param (k θ : ℝ) : HasDerivAt (fun k => lapse k θ) (sin θ ^ 2) k := by
  have h : HasDerivAt (fun k => 4 * cos θ ^ 2 + (2 + k) * sin θ ^ 2) (1 * sin θ ^ 2) k := (((hasDerivAt_id k).const_add 2).mul_const _).const_add _
  rwa [one_mul] at h

theorem hasDerivAt_J₁ (hK : -2 < K) : HasDerivAt J₁ (∫ θ in (0 : ℝ)..π, sin θ ^ 2 / (2 * √(lapse K θ))) K := by
  set δ := min 1 ((2 + K) / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  refine hasDerivAt_param (F := fun k θ => √(lapse k θ)) (F' := fun k θ => sin θ ^ 2 / (2 * √(lapse k θ))) (C := 1 / (2 * √δ)) hδ0 (fun k _ => continuous_sqrt_lapse k) ?_ (fun k hk θ => ?_) fun k hk θ => ?_
  · exact (by fun_prop : Continuous fun θ => sin θ ^ 2).div (continuous_const.mul (continuous_sqrt_lapse K)) fun θ =>
      mul_ne_zero two_ne_zero (sqrt_pos.2 (lapse_pos hK θ)).ne'
  · obtain ⟨h1, h2⟩ := ball_ge hK hk
    have h3 : √δ ≤ √(lapse k θ) := sqrt_le_sqrt (lapse_ge ((min_le_left _ _).trans (by norm_num)) h1 θ)
    have h4 := sqrt_pos.2 hδ0
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div₀ zero_le_one (sin_sq_le_one θ) (by positivity) (by linarith)
  · exact (hasDerivAt_lapse_param k θ).sqrt (lapse_pos (ball_ge hK hk).2 θ).ne'

theorem hasDerivAt_J₀ (hK : -2 < K) : HasDerivAt J₀ (∫ θ in (0 : ℝ)..π, -(sin θ ^ 2 / (2 * √(lapse K θ) ^ 3))) K := by
  set δ := min 1 ((2 + K) / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  refine hasDerivAt_param (F := fun k θ => 1 / √(lapse k θ)) (F' := fun k θ => -(sin θ ^ 2 / (2 * √(lapse k θ) ^ 3))) (C := 1 / (2 * √δ ^ 3)) hδ0 (fun k hk => cont_div (ball_ge hK hk).2 continuous_const) ?_ (fun k hk θ => ?_) fun k hk θ => ?_
  · exact ((by fun_prop : Continuous fun θ => sin θ ^ 2).div (continuous_const.mul ((continuous_sqrt_lapse K).pow 3)) fun θ =>
      mul_ne_zero two_ne_zero (pow_ne_zero 3 (sqrt_pos.2 (lapse_pos hK θ)).ne')).neg
  · obtain ⟨h1, h2⟩ := ball_ge hK hk
    have h3 : √δ ≤ √(lapse k θ) := sqrt_le_sqrt (lapse_ge ((min_le_left _ _).trans (by norm_num)) h1 θ)
    have h4 := sqrt_pos.2 hδ0
    have h5 : √δ ^ 3 ≤ √(lapse k θ) ^ 3 := pow_le_pow_left₀ h4.le h3 3
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div₀ zero_le_one (sin_sq_le_one θ) (by positivity) (by linarith)
  · have hp := lapse_pos (ball_ge hK hk).2 θ
    have hs := sqrt_pos.2 hp
    refine (((hasDerivAt_lapse_param k θ).sqrt hp.ne').inv hs.ne').congr_of_eventuallyEq (Eventually.of_forall fun k => ?_) |>.congr_deriv ?_
    · show 1 / √(lapse k θ) = (√(lapse k θ))⁻¹
      exact one_div _
    · field_simp

/-- **The first law, in unit form**: `3 loopE K − 2 K loopE'(K) = 4 life (−K)`. -/
theorem first_law_unit (hK : -2 < K) : ∃ d, HasDerivAt loopE d K ∧ 3 * loopE K - 2 * K * d = 4 * life (-K) := by
  have h0 := hasDerivAt_J₀ hK
  have h1 := hasDerivAt_J₁ hK
  set D₀ := ∫ θ in (0 : ℝ)..π, -(sin θ ^ 2 / (2 * √(lapse K θ) ^ 3)) with hD₀
  set D₁ := ∫ θ in (0 : ℝ)..π, sin θ ^ 2 / (2 * √(lapse K θ)) with hD₁
  have h2 : HasDerivAt (fun k => (2 * (2 + k) * J₀ k - k * J₁ k) / 3) ((2 * J₀ K + 2 * (2 + K) * D₀ - (J₁ K + K * D₁)) / 3) K := by
    have a1 : HasDerivAt (fun k => 2 * (2 + k) * J₀ k) (2 * 1 * J₀ K + 2 * (2 + K) * D₀) K := (((hasDerivAt_id K).const_add 2).const_mul 2).fun_mul h0
    have a2 : HasDerivAt (fun k => k * J₁ k) (1 * J₁ K + K * D₁) K := (hasDerivAt_id K).fun_mul h1
    exact ((a1.fun_sub a2).div_const 3).congr_deriv (by ring)
  have h3 : HasDerivAt loopE ((2 * J₀ K + 2 * (2 + K) * D₀ - (J₁ K + K * D₁)) / 3) K := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hK] with k hk
    rw [← loopE_eq hk]; ring
  refine ⟨_, h3, ?_⟩
  -- the other integration by parts
  have hd : ∀ θ ∈ uIcc 0 π, HasDerivAt (fun θ => sin θ * cos θ / √(lapse K θ)) ((4 - 8 * sin θ ^ 2 + (2 - K) * sin θ ^ 4) / √(lapse K θ) ^ 3) θ := fun θ _ => by
    have hs := sqrt_pos.2 (lapse_pos hK θ)
    refine (((hasDerivAt_sin θ).fun_mul (hasDerivAt_cos θ)).fun_div (hasDerivAt_sqrt_lapse hK θ) hs.ne').congr_deriv ?_
    have e1 : √(lapse K θ) ^ 2 = 4 - (2 - K) * sin θ ^ 2 := by rw [sq_sqrt (lapse_pos hK θ).le, lapse_eq]
    have e2 : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    rw [div_eq_div_iff (pow_ne_zero 2 hs.ne') (pow_ne_zero 3 hs.ne')]
    field_simp
    rw [e1, e2]
    ring
  have hc3 : ∀ {f : ℝ → ℝ}, Continuous f → Continuous fun θ => f θ / √(lapse K θ) ^ 3 := fun hf =>
    hf.div ((continuous_sqrt_lapse K).pow 3) fun θ => pow_ne_zero 3 (sqrt_pos.2 (lapse_pos hK θ)).ne'
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc3 (by fun_prop)).intervalIntegrable 0 π)
  simp only [sin_pi, sin_zero, zero_mul, sub_zero, zero_div] at hi
  have key : ∀ θ, 2 * (1 / √(lapse K θ)) - √(lapse K θ) - 4 * (2 + K) * -(sin θ ^ 2 / (2 * √(lapse K θ) ^ 3)) + 2 * K * (sin θ ^ 2 / (2 * √(lapse K θ))) =
      -2 * ((4 - 8 * sin θ ^ 2 + (2 - K) * sin θ ^ 4) / √(lapse K θ) ^ 3) := fun θ => by
    have hs := sqrt_pos.2 (lapse_pos hK θ)
    have e1 : √(lapse K θ) ^ 2 = 4 - (2 - K) * sin θ ^ 2 := by rw [sq_sqrt (lapse_pos hK θ).le, lapse_eq]
    field_simp
    rw [e1]
    ring
  have i1 := (cont_div hK (continuous_const (y := (1 : ℝ)))).intervalIntegrable (μ := volume) 0 π
  have i2 := (continuous_sqrt_lapse K).intervalIntegrable (μ := volume) 0 π
  have i3 : IntervalIntegrable (fun θ => -(sin θ ^ 2 / (2 * √(lapse K θ) ^ 3))) volume 0 π := by
    refine (Continuous.neg ?_).intervalIntegrable 0 π
    exact (by fun_prop : Continuous fun θ => sin θ ^ 2).div (continuous_const.mul ((continuous_sqrt_lapse K).pow 3)) fun θ =>
      mul_ne_zero two_ne_zero (pow_ne_zero 3 (sqrt_pos.2 (lapse_pos hK θ)).ne')
  have i4 : IntervalIntegrable (fun θ => sin θ ^ 2 / (2 * √(lapse K θ))) volume 0 π :=
    ((by fun_prop : Continuous fun θ => sin θ ^ 2).div (continuous_const.mul (continuous_sqrt_lapse K)) fun θ =>
      mul_ne_zero two_ne_zero (sqrt_pos.2 (lapse_pos hK θ)).ne').intervalIntegrable 0 π
  have hsum : 2 * J₀ K - J₁ K - 4 * (2 + K) * D₀ + 2 * K * D₁ = 0 := by
    have h5 := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := π) fun θ _ => key θ
    rw [intervalIntegral.integral_const_mul, hi, mul_zero, intervalIntegral.integral_add (((i1.const_mul _).sub i2).sub (i3.const_mul _)) (i4.const_mul _),
      intervalIntegral.integral_sub ((i1.const_mul _).sub i2) (i3.const_mul _), intervalIntegral.integral_sub (i1.const_mul _) i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h5
    exact h5
  have h6 := loopE_eq hK
  rw [← J₀_eq_life hK]
  linear_combination h6 + (K / 3) * hsum

/-! ## Without radiation -/

/-- As `K → ∞` the loop integral is `−(2/3) K^{3/2}`. -/
theorem loopE_tendsto : Tendsto (fun K => -loopE K / (K * √K)) atTop (𝓝 (2 / 3)) := by
  -- `J₁` is between `2√(2 + K)` and `2√(2 + K) + 4`, `J₀ ≤ π/2`
  have hsin : ∫ θ in (0 : ℝ)..π, sin θ = 2 := by rw [integral_sin]; norm_num
  have h1 : ∀ K : ℝ, 2 < K → 2 * √(2 + K) ≤ J₁ K ∧ J₁ K ≤ 2 * √(2 + K) + 2 * π := fun K hK => by
    have hb : 0 ≤ √(2 + K) := sqrt_nonneg _
    have hb2 : √(2 + K) ^ 2 = 2 + K := sq_sqrt (by linarith)
    have hic := (continuous_sqrt_lapse K).intervalIntegrable (μ := volume) 0 π
    have hsi : IntervalIntegrable (fun θ => √(2 + K) * sin θ) volume 0 π := (by fun_prop : Continuous fun θ => √(2 + K) * sin θ).intervalIntegrable 0 π
    have e1 : ∫ θ in (0 : ℝ)..π, √(2 + K) * sin θ = 2 * √(2 + K) := by rw [intervalIntegral.integral_const_mul, hsin]; ring
    constructor
    · rw [← e1]
      refine intervalIntegral.integral_mono_on pi_pos.le hsi hic fun θ hθ => ?_
      refine le_sqrt_of_sq_le ?_
      rw [mul_pow, hb2, lapse]
      nlinarith [sq_nonneg (cos θ)]
    · have e2 : ∫ θ in (0 : ℝ)..π, (√(2 + K) * sin θ + 2) = 2 * √(2 + K) + 2 * π := by
        rw [intervalIntegral.integral_add hsi intervalIntegrable_const, e1, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      rw [← e2]
      refine intervalIntegral.integral_mono_on pi_pos.le hic (hsi.add intervalIntegrable_const) fun θ hθ => ?_
      have hs := sin_nonneg_of_mem_Icc hθ
      refine (sqrt_le_left (by positivity)).2 ?_
      rw [lapse]
      nlinarith [cos_sq_le_one θ, mul_nonneg hb hs, sin_sq_add_cos_sq θ]
  have h2 : ∀ K : ℝ, 2 < K → 0 ≤ J₀ K ∧ J₀ K ≤ π := fun K hK => by
    refine ⟨(J₀_pos (by linarith)).le, ?_⟩
    have e : ∫ _ in (0 : ℝ)..π, (1 : ℝ) = π := by simp
    rw [← e]
    refine intervalIntegral.integral_mono_on pi_pos.le ((cont_div (by linarith) continuous_const).intervalIntegrable 0 π) intervalIntegrable_const fun θ _ => ?_
    have h3 : (1 : ℝ) ≤ √(lapse K θ) := by
      rw [show (1 : ℝ) = √1 by simp]
      exact sqrt_le_sqrt (lapse_ge (by norm_num) (by linarith) θ)
    exact (div_le_one (by linarith)).2 h3
  -- everything over `K √K`
  have hsq : Tendsto (fun K : ℝ => √K) atTop atTop := tendsto_sqrt_atTop
  have hinv : Tendsto (fun K : ℝ => (√K)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hsq
  have hrat : Tendsto (fun K : ℝ => √(2 + K) / √K) atTop (𝓝 1) := by
    have h3 : Tendsto (fun K : ℝ => √(2 * K⁻¹ + 1)) atTop (𝓝 √(2 * 0 + 1)) := (continuous_sqrt.tendsto _).comp ((tendsto_inv_atTop_zero.const_mul 2).add_const 1)
    rw [mul_zero, zero_add, sqrt_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [← sqrt_div' _ hK.le]
    congr 1; field_simp
  have hJ₁ : Tendsto (fun K => J₁ K / √K) atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun K => 2 * (√(2 + K) / √K)) (h := fun K => 2 * (√(2 + K) / √K) + 2 * π * (√K)⁻¹)
      (by simpa using hrat.const_mul 2) (by simpa using (hrat.const_mul 2).add (hinv.const_mul (2 * π))) ?_ ?_
    · filter_upwards [eventually_gt_atTop 2] with K hK
      have hK0 := sqrt_pos.2 (show 0 < K by linarith)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h1 K hK).1 hK0.le
    · filter_upwards [eventually_gt_atTop 2] with K hK
      have hK0 := sqrt_pos.2 (show 0 < K by linarith)
      rw [← mul_div_assoc, ← div_eq_mul_inv, ← add_div]
      exact div_le_div_of_nonneg_right (h1 K hK).2 hK0.le
  have hJ₀ : Tendsto (fun K : ℝ => J₀ K * (√K)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun K => π * (√K)⁻¹) ?_ ?_ (by simpa using hinv.const_mul π)
    · filter_upwards [eventually_gt_atTop 2] with K hK using mul_nonneg (h2 K hK).1 (by positivity)
    · filter_upwards [eventually_gt_atTop 2] with K hK using mul_le_mul_of_nonneg_right (h2 K hK).2 (by positivity)
  have hfin : Tendsto (fun K : ℝ => 1 / 3 * (J₁ K / √K) - 2 / 3 * (2 * K⁻¹ + 1) * (J₀ K * (√K)⁻¹)) atTop (𝓝 (1 / 3 * 2 - 2 / 3 * (2 * 0 + 1) * 0)) :=
    (hJ₁.const_mul _).sub ((((tendsto_inv_atTop_zero.const_mul 2).add_const 1).const_mul (2 / 3)).mul hJ₀)
  rw [show (1 : ℝ) / 3 * 2 - 2 / 3 * (2 * 0 + 1) * 0 = 2 / 3 by norm_num] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with K hK
  have hK0 := sqrt_pos.2 (show 0 < K by linarith)
  have h3 := loopE_eq (K := K) (by linarith)
  have h4 : loopE K = (2 * (2 + K) * J₀ K - K * J₁ K) / 3 := by linarith
  have h5 : K ≠ 0 := by linarith
  rw [h4]
  field_simp
  ring

end Integrals

end RH.TwistedTime
