import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Cusp
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Existence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# How far light travels toward the singularity of a closed universe

Tom, 2026-12-30: "is there any open problems on singularities we should be able to solve them now", "we should try and solve with all the
peices we have".

**The question.** B. Brehm (arXiv:1606.08058, Question 7.1): is there a vacuum Bianchi IX universe, other than Taub's with two equal sides,
in which no particle horizon forms? A horizon forms when light covers only a finite angle of the closed space on its way from the
singularity.

**What the tree had**, used by name: the metric `mixmasterMetric` and its line element `quad_bianchiNine`; the vacuum flow `Flow` with
`hasDerivAt_sumB`, `sum_sq`; the unevenness of two sides `gapE` and the constraint written with it (inside `Flow.cusp_equal`). Light's reach was
there for other spaces: for the Gowdy universes `RH.GravityLaw.Root.cone_lt` (after the time `T₀` no light cone reaches farther than `e^(−T₀)`), outside a
Kerr hole `RH.GravityLaw.KerrGeodesic.tortoise_is_time`, between its horizons `KerrWhole.lean`; for Bianchi IX it was not found.

* `lightRate b k t = e^(∑ b − bₖ)`, `travel b k T E = ∫_T^E lightRate`. **`light_rate`**: it is read off the metric: a step `(1, 0, 0, r)`
  along the third axis is null exactly when `|r|` is that rate.
* **`era_bounds`**: while the sum of the other two velocities lies between `m` and `M`, the angle is between `1/M` and `1/m` times the
  change of the rate. **`era_formula`**: while that sum stays within the share `δ` of `a`, the angle is `(lightRate E − lightRate T)/a` up to
  `1/(1 ± δ)`.
* `gapE_eq`: the constraint fixes that sum: `gapE = A (½ A + 2 v₂) + e₂ (e₀ + e₁) − ½ e₂²`. So light goes far exactly when two sides and
  their rates nearly agree.
* **`taub_no_horizon`**: with two equal sides light goes round the third axis without bound toward the singularity.

**Triviality check.** `era_bounds` is `∫ f' = f` once the rate is known to have the derivative `A · rate`; the content is `light_rate`, that
the integrand comes from the metric. The sum is not asked to be constant: by `Flow.pair_accel` it is constant only while `e₂ = e₀ + e₁`, so a
formula for a constant sum would say nothing of a universe with a third wall. `taub_no_horizon` has content: a lower bound on the rate for all past times, from the conserved
`v₂² + ¼ e^(4 b₂)`. That Taub's universes have no horizon is known.

What is not here: an answer to Brehm's question. Brehm's theorem that almost every solution has a horizon is not in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightTravel

open RH.GravityLaw RH.GravityLaw.BianchiNine
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set MeasureTheory
open scoped BigOperators Topology

/-! ## 1. The rate of light, from the metric -/

/-- The rate of light along the `k`-th axis in the time of the gauge `N = e^(∑ b)`: `e^(∑ b − bₖ)`. -/
def lightRate (b : Fin 3 → ℝ → ℝ) (k : Fin 3) (t : ℝ) : ℝ := exp (sumB b t - b k t)

/-- The angle light covers along the `k`-th axis between the times `T` and `E`. -/
def travel (b : Fin 3 → ℝ → ℝ) (k : Fin 3) (T E : ℝ) : ℝ := ∫ t in T..E, lightRate b k t

theorem lightRate_pos (b : Fin 3 → ℝ → ℝ) (k : Fin 3) (t : ℝ) : 0 < lightRate b k t := Real.exp_pos _

/-- **The rate is read off the metric**: the step `(1, 0, 0, r)`, a unit of time and `r` along the third axis, is null exactly when
`|r| = lightRate b 2`. -/
theorem light_rate (b : Fin 3 → ℝ → ℝ) (x : Coord 4) (r : ℝ) :
    quad (mixmasterMetric b) x ![1, 0, 0, r] = 0 ↔ |r| = lightRate b 2 (x 0) := by
  have e1 : exp (∑ i, b i (x 0)) = exp (b 2 (x 0)) * lightRate b 2 (x 0) := by
    rw [lightRate, ← Real.exp_add, sumB, Fin.sum_univ_three]; congr 1; ring
  have e2 : exp (2 * b 2 (x 0)) = exp (b 2 (x 0)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hp := Real.exp_pos (b 2 (x 0))
  have hr := lightRate_pos b 2 (x 0)
  have key : quad (mixmasterMetric b) x ![1, 0, 0, r] =
      exp (b 2 (x 0)) ^ 2 * (r ^ 2 - lightRate b 2 (x 0) ^ 2) := by
    rw [mixmasterMetric, quad_bianchiNine, e1, e2]
    simp
    ring
  rw [key, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero, sq_eq_sq_iff_abs_eq_abs, abs_of_pos hr]

/-! ## 2. One era -/

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

/-- The rate grows in time by the sum of the other two velocities. -/
theorem hasDerivAt_lightRate {t : ℝ} (ht : t < t₀) (k : Fin 3) :
    HasDerivAt (lightRate b k) (lightRate b k t * (expan v t - v k t)) t :=
  ((h.hasDerivAt_sumB ht).fun_sub (h.d1 t ht k)).exp

theorem continuousOn_lightRate (k : Fin 3) : ContinuousOn (lightRate b k) (Iio t₀) := fun _ ht =>
  (hasDerivAt_lightRate h ht k).continuousAt.continuousWithinAt

theorem continuousOn_pairSum (k : Fin 3) : ContinuousOn (fun t => expan v t - v k t) (Iio t₀) := fun _ ht =>
  (h.pair_accel ht k).continuousAt.continuousWithinAt

theorem intervalIntegrable_lightRate {T E : ℝ} (hTE : T ≤ E) (hE : E < t₀) (k : Fin 3) :
    IntervalIntegrable (lightRate b k) volume T E := by
  refine ((continuousOn_lightRate h k).mono fun t ht => ?_).intervalIntegrable
  rw [uIcc_of_le hTE] at ht
  exact ht.2.trans_lt hE

/-- **The light of one era**: while the sum of the other two velocities lies between `m > 0` and `M`, the angle covered is between `1/M` and
`1/m` times the change of the rate. -/
theorem era_bounds {T E m M : ℝ} (hTE : T ≤ E) (hE : E < t₀) (hm : 0 < m) (k : Fin 3)
    (hA : ∀ t ∈ Icc T E, m ≤ expan v t - v k t ∧ expan v t - v k t ≤ M) :
    (lightRate b k E - lightRate b k T) / M ≤ travel b k T E ∧
      travel b k T E ≤ (lightRate b k E - lightRate b k T) / m := by
  have hM : 0 < M := hm.trans_le ((hA T ⟨le_rfl, hTE⟩).1.trans (hA T ⟨le_rfl, hTE⟩).2)
  have hsub : uIcc T E ⊆ Iio t₀ := fun t ht => by
    rw [uIcc_of_le hTE] at ht; exact ht.2.trans_lt hE
  have i1 := intervalIntegrable_lightRate h hTE hE k
  have i2 : IntervalIntegrable (fun t => lightRate b k t * (expan v t - v k t)) volume T E :=
    (((continuousOn_lightRate h k).mul (continuousOn_pairSum h k)).mono hsub).intervalIntegrable
  have hF : ∫ t in T..E, lightRate b k t * (expan v t - v k t) = lightRate b k E - lightRate b k T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hasDerivAt_lightRate h (hsub ht) k) i2
  constructor
  · rw [div_le_iff₀ hM, ← hF, travel, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hTE i2 (i1.mul_const M) fun t ht =>
      mul_le_mul_of_nonneg_left (hA t ht).2 (lightRate_pos b k t).le
  · rw [le_div_iff₀ hm, ← hF, travel, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hTE (i1.mul_const m) i2 fun t ht =>
      mul_le_mul_of_nonneg_left (hA t ht).1 (lightRate_pos b k t).le

/-- **The era formula**: while the sum of the other two velocities stays within the share `δ < 1` of a number `a > 0`, the angle light covers is
the change of its rate over `a`, up to the factors `1/(1 + δ)` and `1/(1 − δ)`. -/
theorem era_formula {T E a δ : ℝ} (hTE : T ≤ E) (hE : E < t₀) (ha : 0 < a) (hδ : δ < 1) (k : Fin 3)
    (hA : ∀ t ∈ Icc T E, |expan v t - v k t - a| ≤ δ * a) :
    (lightRate b k E - lightRate b k T) / ((1 + δ) * a) ≤ travel b k T E ∧
      travel b k T E ≤ (lightRate b k E - lightRate b k T) / ((1 - δ) * a) :=
  era_bounds h hTE hE (mul_pos (by linarith) ha) k fun t ht => by
    have := abs_le.1 (hA t ht)
    constructor <;> linarith [this.1, this.2]

/-- **The constraint fixes the sum**: `gapE = A (½ A + 2 v₂) + e₂ (e₀ + e₁) − ½ e₂²`, `A = v₀ + v₁`. -/
theorem gapE_eq {t : ℝ} (ht : t < t₀) :
    gapE b v t = (expan v t - v 2 t) * (1 / 2 * (expan v t - v 2 t) + 2 * v 2 t) +
      exp (2 * b 2 t) * (exp (2 * b 0 t) + exp (2 * b 1 t)) - 1 / 2 * exp (2 * b 2 t) ^ 2 := by
  have h1 := h.sum_sq ht
  have hV : pot b t = _ := wallPot_eq fun k => b k t
  rw [hV] at h1
  unfold expan at h1 ⊢
  rw [gapE]
  linear_combination h1

/-! ## 3. Two equal sides: no horizon -/

/-- **Taub's universes have no particle horizon round the axis**: if two sides are equal at all times, the angle light covers along the third
axis, from the time `T` on, grows without bound as `T → −∞`. -/
theorem taub_no_horizon (heq : ∀ t < t₀, b 0 t = b 1 t) {E : ℝ} (hE : E < t₀) :
    Tendsto (fun T => travel b 2 T E) atBot atTop := by
  have hv : ∀ t < t₀, v 0 t = v 1 t := fun t ht => by
    refine (h.d1 t ht 0).unique ((h.d1 t ht 1).congr_of_eventuallyEq ?_)
    filter_upwards [Iio_mem_nhds ht] with r hr using heq r hr
  have hacc : ∀ t < t₀, HasDerivAt (v 2) (-(1 / 2 * exp (2 * b 2 t) ^ 2)) t := fun t ht => by
    refine (h.d2 t ht 2).congr_deriv ?_
    rw [wallForce_two, heq t ht]; ring
  have hexp : ∀ t < t₀, HasDerivAt (fun r => exp (2 * b 2 r)) (exp (2 * b 2 t) * (2 * v 2 t)) t := fun t ht =>
    ((h.d1 t ht 2).const_mul 2).exp
  -- a time at which the third velocity is not negative
  obtain ⟨t₁, ht₁E, hv₁⟩ : ∃ t₁ ≤ E, 0 ≤ v 2 t₁ := by
    by_contra hc
    push Not at hc
    set c := 1 / 2 * exp (2 * b 2 E) ^ 2 with hcdef
    have hc0 : 0 < c := by positivity
    have hle : E + v 2 E / c ≤ E := by
      have : v 2 E / c < 0 := div_neg_of_neg_of_pos (hc E le_rfl) hc0
      linarith
    have hb : ∀ t ≤ E, b 2 E ≤ b 2 t := fun t ht => by
      have := mono_of_deriv (f := fun r => -b 2 r) (f' := fun r => -v 2 r) (fun r hr => (h.d1 r hr 2).fun_neg) ht hE
        fun r hr => by linarith [hc r hr.2.le]
      linarith
    have h1 := mono_of_deriv (f := fun r => -(v 2 r + c * r)) (f' := fun r => -(-(1 / 2 * exp (2 * b 2 r) ^ 2) + c))
      (fun r hr => ((hacc r hr).fun_add (by simpa using (hasDerivAt_id' r).const_mul c)).fun_neg) hle hE fun r hr => by
        have h2 : exp (2 * b 2 E) ≤ exp (2 * b 2 r) := Real.exp_le_exp.2 (by linarith [hb r hr.2.le])
        have h3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
        rw [hcdef]; linarith
    beta_reduce at h1
    have h4 : c * (E + v 2 E / c) = c * E + v 2 E := by field_simp
    have h5 := hc _ hle
    linarith
  have ht₁ : t₁ < t₀ := ht₁E.trans_lt hE
  -- the conserved energy of the third axis
  set Q := v 2 t₁ ^ 2 + 1 / 4 * exp (2 * b 2 t₁) ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  have hcons : ∀ t < t₀, v 2 t ^ 2 + 1 / 4 * exp (2 * b 2 t) ^ 2 = Q := fun t ht => by
    have hd : ∀ r < t₀, HasDerivAt (fun r => v 2 r ^ 2 + 1 / 4 * exp (2 * b 2 r) ^ 2) 0 r := fun r hr =>
      (((hacc r hr).fun_pow 2).fun_add (((hexp r hr).fun_pow 2).const_mul (1 / 4))).congr_deriv (by push_cast; ring)
    exact isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hd r hr).deriv) ht ht₁
  set κ := √Q with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 hQ0
  have hκ2 : κ ^ 2 = Q := Real.sq_sqrt hQ0.le
  have hvle : ∀ t < t₀, v 2 t ≤ κ := fun t ht =>
    Real.le_sqrt_of_sq_le (by have := hcons t ht; have := sq_nonneg (exp (2 * b 2 t)); linarith)
  have hv2 : ∀ t ≤ t₁, 0 ≤ v 2 t := fun t ht => by
    have := mono_of_deriv (f := fun r => -v 2 r) (f' := fun r => -(-(1 / 2 * exp (2 * b 2 r) ^ 2)))
      (fun r hr => (hacc r hr).fun_neg) ht ht₁ fun r _ => by have := sq_nonneg (exp (2 * b 2 r)); linarith
    linarith
  -- the sum of the two equal velocities is at most `e^(4 b₂)/(2κ)`
  have hA : ∀ t ≤ t₁, expan v t - v 2 t ≤ 1 / 2 * exp (2 * b 2 t) ^ 2 / κ := fun t ht => by
    have htt := ht.trans_lt ht₁
    have g := gapE_eq h htt
    have e0 : gapE b v t = 0 := by rw [gapE, hv t htt, heq t htt]; ring
    rw [e0, heq t htt] at g
    set A := expan v t - v 2 t with hAdef
    have hz := Real.exp_pos (2 * b 2 t)
    have hx := Real.exp_pos (2 * b 1 t)
    have q := hcons t htt
    have h2 := hv2 t ht
    have h3 : (1 / 2 * A + v 2 t) ^ 2 ≤ κ ^ 2 := by
      rw [hκ2, ← q]; nlinarith [mul_pos hz hx]
    have h4 : 1 / 2 * A + v 2 t ≤ κ := le_of_sq_le_sq h3 hκ0.le
    rw [le_div_iff₀ hκ0]
    have h5 : κ - v 2 t ≥ 0 := by linarith [hvle t htt]
    have h6 : (κ - v 2 t) * κ ≤ (κ - v 2 t) * (κ + v 2 t) := mul_le_mul_of_nonneg_left (by linarith) h5
    have h7 : (κ - v 2 t) * (κ + v 2 t) = 1 / 4 * exp (2 * b 2 t) ^ 2 := by linear_combination hκ2 - q
    nlinarith
  -- so the rate of light is bounded below
  set c := exp (sumB b t₁ - b 2 t₁ - 1) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hlow : ∀ t ≤ t₁, c ≤ lightRate b 2 t := fun t ht => by
    have htt := ht.trans_lt ht₁
    have h1 := mono_of_deriv (f := fun r => -(sumB b r - b 2 r + v 2 r / κ))
      (f' := fun r => -(expan v r - v 2 r + -(1 / 2 * exp (2 * b 2 r) ^ 2) / κ))
      (fun r hr => (((h.hasDerivAt_sumB hr).fun_sub (h.d1 r hr 2)).fun_add ((hacc r hr).div_const κ)).fun_neg) ht ht₁
      fun r hr => by have := hA r hr.2.le; rw [neg_div]; linarith
    beta_reduce at h1
    have h2 : v 2 t / κ ≤ 1 := (div_le_one hκ0).2 (hvle t htt)
    have h3 : 0 ≤ v 2 t₁ / κ := div_nonneg hv₁ hκ0.le
    exact Real.exp_le_exp.2 (by linarith)
  -- and its integral is not
  have hlin : Tendsto (fun T => c * (t₁ - T)) atBot atTop :=
    (tendsto_atTop_add_const_left _ t₁ tendsto_neg_atBot_atTop).const_mul_atTop hc0
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_le_atBot t₁] with T hT
  have i1 := intervalIntegrable_lightRate h hT ht₁ 2
  have i2 := intervalIntegrable_lightRate h ht₁E hE 2
  have s : travel b 2 T E = (∫ t in T..t₁, lightRate b 2 t) + ∫ t in t₁..E, lightRate b 2 t :=
    (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
  have p : 0 ≤ ∫ t in t₁..E, lightRate b 2 t :=
    intervalIntegral.integral_nonneg ht₁E fun t _ => (lightRate_pos b 2 t).le
  have q := intervalIntegral.integral_mono_on hT (intervalIntegrable_const (c := c)) i1 fun t ht => hlow t ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at q
  rw [s]
  linarith

end

end RH.LightTravel

end
