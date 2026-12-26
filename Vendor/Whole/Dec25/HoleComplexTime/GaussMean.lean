import Vendor.Whole.Dec25.AeonCurve.Length
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Gauss's integral, and the lifetime of an aeon

Tom, 2026-12-25: "keep chasing this", "proving penroses wacky ideas".

* **`gauss_mean`**: `∫ dt/√((t² + α²)(t² + β²))` over the line is `π` over the arithmetic–geometric mean of `α` and `β`. The step from `(α, β)` to the two means leaves the integral alone (`line_step`, by
  the substitution `u = (t − αβ/t)/2`), and between the means it is squeezed to `π/m` (`line_bounds`).
* **`gauss_circle`**: the same over the circle, `∫₀^π dθ/√(α² cos²θ + β² sin²θ) = π/agm(α, β)`. `circle_harmonic`: without the root it is `π/(αβ)`.
* **`aeon_life`**: Penrose's aeon `a'² = a⁴ − K a² + 1` (`RH.AeonCurve`, curvature `K < 2`) lasts, from the big bang to infinity, the conformal time `π/agm(2, √(2 − K))`. `Length.lean` had that it is finite.

**Triviality check.** Gauss's theorem of 1799; Mathlib has the mean and not the integral. The lifetime is the real period of the aeon's curve, known in this form for any such quartic; the same substitution
that proves Gauss's step gives it, with `αβ = 1`: the fixed size `1` of Penrose's crossover `a ↦ 1/a`.

What is not here: the second period; the join of the lifetime to `L(E, 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GaussMean

open MeasureTheory Set Filter
open scoped Real Topology NNReal

/-! ## 1. The integral over the line -/

/-- `1/√((t² + α²)(t² + β²))`. -/
def kern (α β t : ℝ) : ℝ := 1 / √((t ^ 2 + α ^ 2) * (t ^ 2 + β ^ 2))

/-- Gauss's integral over the line. -/
def line (α β : ℝ) : ℝ := ∫ t, kern α β t

theorem line_comm (α β : ℝ) : line α β = line β α := by
  unfold line kern
  simp only [mul_comm]

theorem kern_self {m : ℝ} (hm : 0 < m) (t : ℝ) : kern m m t = (m ^ 2)⁻¹ * (1 + (t / m) ^ 2)⁻¹ := by
  unfold kern
  rw [Real.sqrt_mul_self (by positivity)]
  field_simp
  ring

theorem integrable_self {m : ℝ} (hm : 0 < m) : Integrable (kern m m) := by
  have h : Integrable fun t : ℝ => (m ^ 2)⁻¹ * (1 + (t / m) ^ 2)⁻¹ := (integrable_inv_one_add_sq.comp_div hm.ne').const_mul _
  exact h.congr (Eventually.of_forall fun t => (kern_self hm t).symm)

theorem line_self {m : ℝ} (hm : 0 < m) : line m m = π / m := by
  unfold line
  simp only [kern_self hm]
  rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹) m, integral_univ_inv_one_add_sq, abs_of_pos hm, smul_eq_mul]
  field_simp

theorem kern_anti {α β α' β' : ℝ} (hα : 0 < α) (hβ : 0 < β) (h1 : α ≤ α') (h2 : β ≤ β') (t : ℝ) : kern α' β' t ≤ kern α β t := by
  unfold kern
  refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_)
  have e1 : α ^ 2 ≤ α' ^ 2 := pow_le_pow_left₀ hα.le h1 2
  have e2 : β ^ 2 ≤ β' ^ 2 := pow_le_pow_left₀ hβ.le h2 2
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem kern_nonneg (α β t : ℝ) : 0 ≤ kern α β t := by unfold kern; positivity

theorem continuous_kern {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : Continuous (kern α β) :=
  continuous_const.div (by fun_prop) fun t => (Real.sqrt_pos.2 (by positivity)).ne'

theorem integrable_kern {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : Integrable (kern α β) := by
  have hm : 0 < min α β := lt_min hα hβ
  refine (integrable_self hm).mono' (continuous_kern hα hβ).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (kern_nonneg _ _ _)]
  exact kern_anti hm hm (min_le_left _ _) (min_le_right _ _) t

/-- Between two sizes the integral is between `π` over each. -/
theorem line_bounds {α β : ℝ} (hα : 0 < α) (h : α ≤ β) : π / β ≤ line α β ∧ line α β ≤ π / α := by
  have hβ : 0 < β := hα.trans_le h
  rw [← line_self hβ, ← line_self hα]
  exact ⟨integral_mono (integrable_self hβ) (integrable_kern hα hβ) fun t => kern_anti hα hβ h le_rfl t,
    integral_mono (integrable_kern hα hβ) (integrable_self hα) fun t => kern_anti hα hα le_rfl h t⟩

/-! ## 2. The substitution -/

/-- `u = (t − c/t)/2`. -/
def fold (c t : ℝ) : ℝ := (t - c / t) / 2

theorem fold_image {c : ℝ} (hc : 0 < c) : fold c '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun u => ?_
  have hs : √(u ^ 2 + c) ^ 2 = u ^ 2 + c := Real.sq_sqrt (by positivity)
  have hlt : |u| < √(u ^ 2 + c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hp : 0 < u + √(u ^ 2 + c) := by linarith [neg_abs_le u]
  refine ⟨u + √(u ^ 2 + c), hp, ?_⟩
  unfold fold
  field_simp
  linear_combination hs

theorem fold_injOn {c : ℝ} (hc : 0 < c) : InjOn (fold c) (Ioi 0) := by
  intro t ht s hs h
  have ht' : (0 : ℝ) < t := ht
  have hs' : (0 : ℝ) < s := hs
  unfold fold at h
  field_simp at h
  have e : (t - s) * (t * s + c) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (by positivity))

theorem fold_deriv (c : ℝ) : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fold c) ((1 + c / t ^ 2) / 2) (Ioi 0) t := by
  intro t ht
  have ht' : t ≠ 0 := (show (0 : ℝ) < t from ht).ne'
  have h : HasDerivAt (fold c) ((1 + c / t ^ 2) / 2) t := by
    have h1 := ((hasDerivAt_id' t).fun_sub ((hasDerivAt_inv ht').const_mul c)).div_const 2
    have e : (fun x : ℝ => (x - c * x⁻¹) / 2) = fold c := by
      funext x
      unfold fold
      rw [div_eq_mul_inv c x]
    rw [e] at h1
    refine h1.congr_deriv ?_
    field_simp
    ring
  exact h.hasDerivWithinAt

/-- An integral over the line, folded onto the half line. -/
theorem integral_fold {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) : ∫ u, g u = ∫ t in Ioi 0, (1 + c / t ^ 2) / 2 * g (fold c t) := by
  rw [← setIntegral_univ, ← fold_image hc, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fold_deriv c) (fold_injOn hc)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  show |(1 + c / t ^ 2) / 2| • g (fold c t) = _
  rw [abs_of_pos (by positivity), smul_eq_mul]

theorem fold_sq_add {c t : ℝ} (ht : 0 < t) : fold c t ^ 2 + c = ((t ^ 2 + c) / (2 * t)) ^ 2 := by
  unfold fold
  field_simp
  ring

/-- **The step to the two means leaves the integral alone.** -/
theorem line_step {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : line (√(α * β)) ((α + β) / 2) = line α β := by
  have hc : 0 < α * β := by positivity
  have h2 : line α β = 2 * ∫ t in Ioi 0, kern α β t := by
    rw [← integral_comp_abs]
    unfold line kern
    simp only [sq_abs]
  rw [h2, line, integral_fold hc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have e2 : fold (α * β) t ^ 2 + ((α + β) / 2) ^ 2 = (t ^ 2 + α ^ 2) * (t ^ 2 + β ^ 2) / (2 * t) ^ 2 := by
    unfold fold
    field_simp
    ring
  show (1 + α * β / t ^ 2) / 2 * kern (√(α * β)) ((α + β) / 2) (fold (α * β) t) = 2 * kern α β t
  unfold kern
  rw [Real.sq_sqrt hc.le, fold_sq_add ht', e2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hq : 0 < √((t ^ 2 + α ^ 2) * (t ^ 2 + β ^ 2)) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-! ## 3. Gauss's theorem -/

theorem line_agmSequences (n : ℕ) : ∀ {x y : ℝ≥0}, 0 < x → 0 < y →
    0 < (NNReal.agmSequences x y n).1 ∧ line (NNReal.agmSequences x y n).1 (NNReal.agmSequences x y n).2 = line x y := by
  induction n with
  | zero =>
    intro x y hx hy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    rw [NNReal.agmSequences_zero]
    refine ⟨NNReal.sqrt_pos.2 (mul_pos hx hy), ?_⟩
    have := line_step hx' hy'
    simp only [Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    exact this
  | succ n ih =>
    intro x y hx hy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    rw [NNReal.agmSequences_succ]
    obtain ⟨h1, h2⟩ := ih (x := NNReal.sqrt (x * y)) (y := (x + y) / 2) (NNReal.sqrt_pos.2 (mul_pos hx hy)) (by positivity)
    refine ⟨h1, h2.trans ?_⟩
    have := line_step hx' hy'
    simp only [Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    exact this

/-- The mean of two positive numbers, as a real number. -/
def mean (α β : ℝ) : ℝ := NNReal.agm α.toNNReal β.toNNReal

theorem mean_comm (α β : ℝ) : mean α β = mean β α := by unfold mean; rw [NNReal.agm_comm]

theorem mean_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < mean α β :=
  NNReal.coe_pos.2 (NNReal.agm_pos (Real.toNNReal_pos.2 hα) (Real.toNNReal_pos.2 hβ))

theorem mean_mul {k α β : ℝ} (hk : 0 ≤ k) : mean (k * α) (k * β) = k * mean α β := by
  unfold mean
  rw [Real.toNNReal_mul hk, Real.toNNReal_mul hk, NNReal.agm_mul_distrib, NNReal.coe_mul, Real.coe_toNNReal _ hk]

/-- **Gauss: the integral over the line is `π` over the arithmetic–geometric mean.** -/
theorem gauss_mean {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : ∫ t, 1 / √((t ^ 2 + α ^ 2) * (t ^ 2 + β ^ 2)) = π / mean α β := by
  show line α β = π / mean α β
  have hx := Real.toNNReal_pos.2 hα
  have hy := Real.toNNReal_pos.2 hβ
  have hm := mean_pos hα hβ
  have key : ∀ n, π / ((NNReal.agmSequences α.toNNReal β.toNNReal n).2 : ℝ) ≤ line α β ∧ line α β ≤ π / ((NNReal.agmSequences α.toNNReal β.toNNReal n).1 : ℝ) := by
    intro n
    obtain ⟨h1, h2⟩ := line_agmSequences n hx hy
    rw [Real.coe_toNNReal _ hα.le, Real.coe_toNNReal _ hβ.le] at h2
    rw [← h2]
    exact line_bounds (NNReal.coe_pos.2 h1) (NNReal.coe_le_coe.2 (NNReal.agmSequences_fst_le_snd n n))
  have t1 : Tendsto (fun n => π / ((NNReal.agmSequences α.toNNReal β.toNNReal n).1 : ℝ)) atTop (𝓝 (π / mean α β)) :=
    tendsto_const_nhds.div ((NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_fst_agm) hm.ne'
  have t2 : Tendsto (fun n => π / ((NNReal.agmSequences α.toNNReal β.toNNReal n).2 : ℝ)) atTop (𝓝 (π / mean α β)) :=
    tendsto_const_nhds.div ((NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_snd_agm) hm.ne'
  exact le_antisymm (ge_of_tendsto' t1 fun n => (key n).2) (le_of_tendsto' t2 fun n => (key n).1)

/-! ## 4. Over the circle -/

theorem circle_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ℝ) : 0 < α ^ 2 * Real.cos θ ^ 2 + β ^ 2 * Real.sin θ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  rcases eq_or_ne (Real.cos θ) 0 with h0 | h0
  · have hs : Real.sin θ ^ 2 = 1 := by rw [h0] at h; linarith
    rw [h0, hs]
    positivity
  · have h1 : 0 < α ^ 2 * Real.cos θ ^ 2 := by positivity
    have h2 : 0 ≤ β ^ 2 * Real.sin θ ^ 2 := by positivity
    linarith

/-- An integral over the line, wound on the half circle by `t = β tan θ`. -/
theorem integral_tan {β : ℝ} (hβ : 0 < β) (g : ℝ → ℝ) : ∫ t, g t = ∫ θ in Ioo (-(π / 2)) (π / 2), β / Real.cos θ ^ 2 * g (β * Real.tan θ) := by
  have him : (fun θ => β * Real.tan θ) '' Ioo (-(π / 2)) (π / 2) = univ := by
    rw [← image_image (fun x => β * x) Real.tan, Real.image_tan_Ioo, image_univ]
    exact (mul_left_surjective₀ hβ.ne').range_eq
  have hinj : InjOn (fun θ => β * Real.tan θ) (Ioo (-(π / 2)) (π / 2)) := fun x hx y hy h => Real.injOn_tan hx hy (mul_left_cancel₀ hβ.ne' h)
  have hd : ∀ θ ∈ Ioo (-(π / 2)) (π / 2), HasDerivWithinAt (fun θ => β * Real.tan θ) (β / Real.cos θ ^ 2) (Ioo (-(π / 2)) (π / 2)) θ := by
    intro θ hθ
    exact (((Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo hθ).ne').const_mul β).congr_deriv (by ring)).hasDerivWithinAt
  rw [← setIntegral_univ, ← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc := Real.cos_pos_of_mem_Ioo hθ
  show |β / Real.cos θ ^ 2| • g (β * Real.tan θ) = _
  rw [abs_of_pos (by positivity), smul_eq_mul]

/-- A function of `cos²` and `sin²` has the same integral over the two half circles. -/
theorem half_circle {f : ℝ → ℝ} (hf : Function.Periodic f π) : ∫ θ in Ioo (-(π / 2)) (π / 2), f θ = ∫ θ in (0 : ℝ)..π, f θ := by
  have hpi := Real.pi_pos
  have h := hf.intervalIntegral_add_eq (-(π / 2)) 0
  have e : -(π / 2) + π = π / 2 := by ring
  rw [e, zero_add] at h
  rw [← h, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

theorem periodic_sq (F : ℝ → ℝ → ℝ) : Function.Periodic (fun θ => F (Real.cos θ ^ 2) (Real.sin θ ^ 2)) π := by
  intro θ
  simp only [Real.cos_add_pi, Real.sin_add_pi, neg_sq]

/-- **Gauss's integral over the circle.** -/
theorem gauss_circle {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ θ in (0 : ℝ)..π, 1 / √(α ^ 2 * Real.cos θ ^ 2 + β ^ 2 * Real.sin θ ^ 2) = π / mean α β := by
  rw [← half_circle (periodic_sq fun x y => 1 / √(α ^ 2 * x + β ^ 2 * y)), ← gauss_mean hα hβ, integral_tan hβ]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc := Real.cos_pos_of_mem_Ioo hθ
  have hs := circle_pos hα hβ θ
  have hcs := Real.sin_sq_add_cos_sq θ
  have e : ((β * Real.tan θ) ^ 2 + α ^ 2) * ((β * Real.tan θ) ^ 2 + β ^ 2) =
      (α ^ 2 * Real.cos θ ^ 2 + β ^ 2 * Real.sin θ ^ 2) * (β / Real.cos θ ^ 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination (α ^ 2 * Real.cos θ ^ 2 + β ^ 2 * Real.sin θ ^ 2) * hcs
  show 1 / √(α ^ 2 * Real.cos θ ^ 2 + β ^ 2 * Real.sin θ ^ 2) = β / Real.cos θ ^ 2 * (1 / √(((β * Real.tan θ) ^ 2 + α ^ 2) * ((β * Real.tan θ) ^ 2 + β ^ 2)))
  rw [e, Real.sqrt_mul hs.le, Real.sqrt_sq (by positivity)]
  have := Real.sqrt_pos.2 hs
  field_simp

/-- Without the root: `∫₀^π dθ/(α² cos²θ + β² sin²θ) = π/(αβ)`. -/
theorem circle_harmonic {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ θ in (0 : ℝ)..π, 1 / (α ^ 2 * Real.cos θ ^ 2 + β ^ 2 * Real.sin θ ^ 2) = π / (α * β) := by
  have h1 := line_self hα
  unfold line at h1
  have e0 : ∀ t, kern α α t = 1 / (t ^ 2 + α ^ 2) := fun t => by unfold kern; rw [Real.sqrt_mul_self (by positivity)]
  simp only [e0] at h1
  rw [← half_circle (periodic_sq fun x y => 1 / (α ^ 2 * x + β ^ 2 * y))]
  have h2 : π / (α * β) = β⁻¹ * ∫ t : ℝ, 1 / (t ^ 2 + α ^ 2) := by rw [h1]; field_simp
  rw [h2, integral_tan hβ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc := Real.cos_pos_of_mem_Ioo hθ
  have hs := circle_pos hα hβ θ
  have e : (β * Real.tan θ) ^ 2 + α ^ 2 = (α ^ 2 * Real.cos θ ^ 2 + β ^ 2 * Real.sin θ ^ 2) / Real.cos θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    ring
  show 1 / (α ^ 2 * Real.cos θ ^ 2 + β ^ 2 * Real.sin θ ^ 2) = β⁻¹ * (β / Real.cos θ ^ 2 * (1 / ((β * Real.tan θ) ^ 2 + α ^ 2)))
  rw [e]
  field_simp

/-! ## 5. The lifetime of an aeon -/

/-- **An aeon of curvature `K < 2` lasts the conformal time `π/agm(2, √(2 − K))`**, from the big bang to infinity. -/
theorem aeon_life {K : ℝ} (hK : K < 2) : ∫ t in Ioi 0, RH.AeonCurve.clock K t = π / mean 2 (√(2 - K)) := by
  have hd : 0 < √(2 - K) := Real.sqrt_pos.2 (by linarith)
  have hd2 : √(2 - K) ^ 2 = 2 - K := Real.sq_sqrt (by linarith)
  have hm : mean 2 (√(2 - K)) = 2 * mean 1 (√(2 - K) / 2) := by
    rw [← mean_mul zero_le_two]
    congr 1
    · ring
    · ring
  have h := gauss_mean one_pos (half_pos hd)
  have h2 : ∫ t in Ioi 0, 2 * RH.AeonCurve.clock K t = π / mean 1 (√(2 - K) / 2) := by
    rw [← h, integral_fold one_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    have hq := RH.AeonCurve.quartic_pos hK t
    have e1 : fold 1 t ^ 2 + 1 ^ 2 = ((t ^ 2 + 1) / (2 * t)) ^ 2 := by rw [one_pow]; exact fold_sq_add ht'
    have e2 : fold 1 t ^ 2 + (√(2 - K) / 2) ^ 2 = (t ^ 4 - K * t ^ 2 + 1) / (2 * t) ^ 2 := by
      rw [div_pow, hd2]
      unfold fold
      field_simp
      ring
    show 2 * RH.AeonCurve.clock K t = (1 + 1 / t ^ 2) / 2 * (1 / √((fold 1 t ^ 2 + 1 ^ 2) * (fold 1 t ^ 2 + (√(2 - K) / 2) ^ 2)))
    unfold RH.AeonCurve.clock
    rw [e1, e2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
    have := Real.sqrt_pos.2 hq
    field_simp
  rw [integral_const_mul] at h2
  have hm1 := mean_pos one_pos (half_pos hd)
  rw [hm]
  have e : (∫ t in Ioi 0, RH.AeonCurve.clock K t) = π / mean 1 (√(2 - K) / 2) / 2 := by linarith
  rw [e]
  field_simp

end RH.GaussMean

#print axioms RH.GaussMean.line_step
#print axioms RH.GaussMean.gauss_mean
#print axioms RH.GaussMean.gauss_circle
#print axioms RH.GaussMean.circle_harmonic
#print axioms RH.GaussMean.aeon_life
