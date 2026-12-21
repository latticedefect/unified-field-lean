import Mathlib

/-!
# One slice: a function that vanishes at both ends of an interval

* `slice_real`, `slice_complex`: if `f(a) = f(b) = 0` then `(π/(b − a))² ∫|f|² ≤ ∫|f′|²`. For `k < π/(b − a)` the square
  `(f′ + k tan(k(x − m)) f)²`, `m` the midpoint, is `f′² − k²f²` plus a derivative that integrates to zero; then
  `k → π/(b − a)`.
* `slice_lintegral`: the same in `[0, ∞]`, with any constant `c ≤ (π/(b − a))²`.

On the proof path: applied to each horizontal slice of Hartnoll–Yang's table in `RH.BilliardBound.energy_bound`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Real MeasureTheory Set Filter Topology

/-! ## 1. One slice -/

/-- For `k(b − a) < π`: `k² ∫ f² ≤ ∫ f′²` when `f` vanishes at `a` and `b`. -/
theorem slice_lt {a b k : ℝ} (hab : a < b) (hk0 : 0 ≤ k) (hk : k * (b - a) < π) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) (ha : f a = 0) (hb : f b = 0) :
    k ^ 2 * ∫ x in a..b, f x ^ 2 ≤ ∫ x in a..b, f' x ^ 2 := by
  have hIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  set m := (a + b) / 2 with hm
  have hcos : ∀ x ∈ Icc a b, cos (k * (x - m)) ≠ 0 := by
    intro x hx
    apply ne_of_gt
    apply cos_pos_of_mem_Ioo
    constructor <;> nlinarith [hx.1, hx.2]
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hlin : ∀ x : ℝ, HasDerivAt (fun x => k * (x - m)) k x := by
    intro x
    simpa using ((hasDerivAt_id x).sub_const m).const_mul k
  have htan : ∀ x ∈ Icc a b, HasDerivAt (fun x => tan (k * (x - m))) (1 / cos (k * (x - m)) ^ 2 * k) x := by
    intro x hx
    exact (Real.hasDerivAt_tan (hcos x hx)).comp x (hlin x)
  have htc : ContinuousOn (fun x => tan (k * (x - m))) (Icc a b) :=
    fun x hx => (htan x hx).continuousAt.continuousWithinAt
  set G : ℝ → ℝ := fun x => k * tan (k * (x - m)) * f x ^ 2 with hG
  set G' : ℝ → ℝ := fun x => k ^ 2 * (1 + tan (k * (x - m)) ^ 2) * f x ^ 2 + 2 * k * tan (k * (x - m)) * f x * f' x
    with hG'
  have hder : ∀ x ∈ uIcc a b, HasDerivAt G (G' x) x := by
    intro x hx
    rw [hIcc] at hx
    have h := ((htan x hx).const_mul k).mul ((hf x hx).pow 2)
    refine h.congr_deriv ?_
    have hs : 1 / cos (k * (x - m)) ^ 2 = 1 + tan (k * (x - m)) ^ 2 := by
      rw [one_div, ← Real.inv_one_add_tan_sq (hcos x hx), inv_inv]
    simp only [hG', hs, Pi.pow_apply]
    push_cast
    ring
  have hG'c : ContinuousOn G' (Icc a b) := by
    simp only [hG']
    fun_prop
  have hG'i : IntervalIntegrable G' volume a b := (hIcc ▸ hG'c).intervalIntegrable
  have hf2i : IntervalIntegrable (fun x => f x ^ 2) volume a b := (hIcc ▸ hfc.pow 2).intervalIntegrable
  have hf'2i : IntervalIntegrable (fun x => f' x ^ 2) volume a b := (hIcc ▸ hf'.pow 2).intervalIntegrable
  have hzero : ∫ x in a..b, G' x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hG'i]
    simp [hG, ha, hb]
  have hpos : 0 ≤ ∫ x in a..b, (f' x ^ 2 - k ^ 2 * f x ^ 2 + G' x) := by
    apply intervalIntegral.integral_nonneg hab.le
    intro x _
    have : f' x ^ 2 - k ^ 2 * f x ^ 2 + G' x = (f' x + k * tan (k * (x - m)) * f x) ^ 2 := by
      simp only [hG']; ring
    rw [this]
    positivity
  rw [intervalIntegral.integral_add (hf'2i.sub (hf2i.const_mul _)) hG'i,
    intervalIntegral.integral_sub hf'2i (hf2i.const_mul _), intervalIntegral.integral_const_mul, hzero] at hpos
  linarith

/-- **The slice inequality**: `(π/(b − a))² ∫ f² ≤ ∫ f′²` when `f` vanishes at `a` and `b`. -/
theorem slice_real {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) (ha : f a = 0) (hb : f b = 0) :
    (π / (b - a)) ^ 2 * ∫ x in a..b, f x ^ 2 ≤ ∫ x in a..b, f' x ^ 2 := by
  have hd : 0 < b - a := sub_pos.2 hab
  have hq : 0 < π / (b - a) := by positivity
  have hlim : Tendsto (fun k : ℝ => k ^ 2 * ∫ x in a..b, f x ^ 2) (𝓝[<] (π / (b - a)))
      (𝓝 ((π / (b - a)) ^ 2 * ∫ x in a..b, f x ^ 2)) :=
    ((continuous_id.pow 2).mul continuous_const).continuousWithinAt.tendsto
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hq] with k hk
  exact slice_lt hab hk.1.le ((lt_div_iff₀ hd).1 hk.2) hf hf' ha hb

theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The slice inequality for complex-valued functions. -/
theorem slice_complex {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) (ha : f a = 0) (hb : f b = 0) :
    (π / (b - a)) ^ 2 * ∫ x in a..b, ‖f x‖ ^ 2 ≤ ∫ x in a..b, ‖f' x‖ ^ 2 := by
  have hIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hre := slice_real hab (f := fun x => (f x).re) (f' := fun x => (f' x).re)
    (fun x hx => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf x hx))
    (Complex.continuous_re.comp_continuousOn hf') (by simp [ha]) (by simp [hb])
  have him := slice_real hab (f := fun x => (f x).im) (f' := fun x => (f' x).im)
    (fun x hx => Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf x hx))
    (Complex.continuous_im.comp_continuousOn hf') (by simp [ha]) (by simp [hb])
  have key : ∀ g : ℝ → ℂ, ContinuousOn g (Icc a b) →
      ∫ x in a..b, ‖g x‖ ^ 2 = (∫ x in a..b, (g x).re ^ 2) + ∫ x in a..b, (g x).im ^ 2 := by
    intro g hg
    rw [← intervalIntegral.integral_add]
    · simp only [sq_norm_eq]
    · exact (hIcc ▸ (Complex.continuous_re.comp_continuousOn hg).pow 2).intervalIntegrable
    · exact (hIcc ▸ (Complex.continuous_im.comp_continuousOn hg).pow 2).intervalIntegrable
  rw [key f hfc, key f' hf', mul_add]
  exact add_le_add hre him

/-- The slice inequality in `[0, ∞]`, with any constant `c ≤ (π/(b − a))²`. -/
theorem slice_lintegral {a b c : ℝ} (hab : a < b) (hc0 : 0 ≤ c) (hc : c ≤ (π / (b - a)) ^ 2) {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) (ha : f a = 0) (hb : f b = 0) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (c * ‖f x‖ ^ 2) ≤ ∫⁻ x in Ioo a b, ENNReal.ofReal (‖f' x‖ ^ 2) := by
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hi1 : IntegrableOn (fun x => c * ‖f x‖ ^ 2) (Ioo a b) :=
    ((hfc.norm.pow 2).const_mul c |>.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun x => ‖f' x‖ ^ 2) (Ioo a b) :=
    ((hf'.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun x => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun x => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_right hc ?_) (slice_complex hab hf hf' ha hb)
  exact intervalIntegral.integral_nonneg hab.le fun x _ => by positivity

end RH.BilliardBound
