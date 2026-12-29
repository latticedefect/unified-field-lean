import Vendor.Whole.Dec28.TwistedTime.Loop
import Vendor.Whole.Dec28.TwistedTime.TwistedTime

/-!
# The periods of a universe in dark energy, curvature and radiation

Tom, 2026-12-28: "Prove the length".

`Loop.lean` has the periods of `a'² = a⁴ − K a² + 1` as twice the lives of the universes `K` and `−K`. Here:

* `life_of_lt`, `life_of_gt`: the life is `π/M(2, √(2 − K))` for `K < 2` (`RH.GaussMean.aeon_life`) and `π/M(√(K + 2), √(K − 2))` for `K > 2`, `M` Gauss's
  arithmetic–geometric mean.
* `conformalLength λ κ r`: the life in the units of `a'² = (λ a⁴ − 3κ a² + r)/3`. `conformalLength_eq_integral`: for `3κ < 2√(λr)` it is
  `∫₀^∞ da/√((λ a⁴ − 3κ a² + r)/3)`, the conformal time from the bang to infinite size.
* **`conformalLength_eq_mean`**, **`conformalLength_eq_mean_of_gt`**: it is `√3 π / M(2 (λr)^{1/4}, √(2√(λr) − 3κ))`, and for the universe that recollapses
  `√3 π / M(√(3κ + 2√(λr)), √(3κ − 2√(λr)))`.
* **`IsComplexUniverse.period_iff`**: the periods of the universe `λ, κ, r` over complex time are the rectangle lattice with sides
  `2 · conformalLength λ κ r` in ordinary and `2 · conformalLength λ (−κ) r` in imaginary time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTime

open Complex Filter Topology Set MeasureTheory RH.SheetSwap
open RH.AeonCurve (clock)
open RH.GaussMean (mean gauss_mean mean_mul mean_comm line line_step gauss_circle half_circle periodic_sq)
open RH.TwistedTime.IsAeon (life maxSize toInfinity)

/-! ## 1. Closed forms -/

/-- **The life of a universe that never turns**: `π/M(2, √(2 − K))`. -/
theorem life_of_lt {K : ℝ} (hK : K < 2) : life K = Real.pi / mean 2 (√(2 - K)) := by
  rw [life, if_pos hK]; exact RH.GaussMean.aeon_life hK

/-- Gauss's step for the mean. -/
theorem mean_step {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : mean (√(α * β)) ((α + β) / 2) = mean α β := by
  have h1 := gauss_mean hα hβ
  have h2 := gauss_mean (Real.sqrt_pos.2 (mul_pos hα hβ)) (half_pos (add_pos hα hβ))
  have h3 : line (√(α * β)) ((α + β) / 2) = line α β := line_step hα hβ
  unfold line RH.GaussMean.kern at h3
  rw [h1, h2] at h3
  have p1 := RH.GaussMean.mean_pos hα hβ
  have p2 := RH.GaussMean.mean_pos (Real.sqrt_pos.2 (mul_pos hα hβ)) (half_pos (add_pos hα hβ))
  rw [div_eq_div_iff p2.ne' p1.ne'] at h3
  exact (mul_left_cancel₀ Real.pi_pos.ne' h3).symm

/-- `∫₀^α dx/√((α² − x²)(β² − x²))` over the quarter circle, `x = α sin θ`. -/
theorem quarter {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∫ x in Ioo 0 α, 1 / √((α ^ 2 - x ^ 2) * (β ^ 2 - x ^ 2)) =
      ∫ θ in Ioo 0 (Real.pi / 2), 1 / √(β ^ 2 * Real.cos θ ^ 2 + (√(β ^ 2 - α ^ 2)) ^ 2 * Real.sin θ ^ 2) := by
  have hpi := Real.pi_pos
  have him : (fun θ => α * Real.sin θ) '' Ioo 0 (Real.pi / 2) = Ioo 0 α := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
      have h2 : Real.sin θ < 1 := by
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1]) le_rfl hθ.2
        rwa [Real.sin_pi_div_two] at this
      exact ⟨mul_pos hα h1, by nlinarith⟩
    · intro hx
      have h1 : 0 < x / α := div_pos hx.1 hα
      have h2 : x / α < 1 := (div_lt_one hα).2 hx.2
      refine ⟨Real.arcsin (x / α), ⟨Real.arcsin_pos.2 h1, ?_⟩, ?_⟩
      · exact Real.arcsin_lt_pi_div_two.2 h2
      · show α * Real.sin (Real.arcsin (x / α)) = x
        rw [Real.sin_arcsin (by linarith) h2.le, mul_div_cancel₀ _ hα.ne']
  have hinj : InjOn (fun θ => α * Real.sin θ) (Ioo 0 (Real.pi / 2)) := fun x hx y hy h =>
    Real.injOn_sin ⟨by linarith [hx.1], hx.2.le⟩ ⟨by linarith [hy.1], hy.2.le⟩ (mul_left_cancel₀ hα.ne' h)
  have hd : ∀ θ ∈ Ioo 0 (Real.pi / 2), HasDerivWithinAt (fun θ => α * Real.sin θ) (α * Real.cos θ) (Ioo 0 (Real.pi / 2)) θ :=
    fun θ _ => ((Real.hasDerivAt_sin θ).const_mul α).hasDerivWithinAt
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hcs := Real.sin_sq_add_cos_sq θ
  have hb : 0 < β ^ 2 - α ^ 2 := by nlinarith
  have e1 : (α ^ 2 - (α * Real.sin θ) ^ 2) * (β ^ 2 - (α * Real.sin θ) ^ 2) =
      (β ^ 2 * Real.cos θ ^ 2 + (√(β ^ 2 - α ^ 2)) ^ 2 * Real.sin θ ^ 2) * (α * Real.cos θ) ^ 2 := by
    have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    rw [Real.sq_sqrt hb.le, mul_pow α (Real.cos θ), hc2]
    ring
  have hpos : 0 < β ^ 2 * Real.cos θ ^ 2 + (√(β ^ 2 - α ^ 2)) ^ 2 * Real.sin θ ^ 2 :=
    RH.GaussMean.circle_pos (hα.trans hαβ) (Real.sqrt_pos.2 hb) θ
  show |α * Real.cos θ| • (1 / √((α ^ 2 - (α * Real.sin θ) ^ 2) * (β ^ 2 - (α * Real.sin θ) ^ 2))) = _
  rw [e1, abs_of_pos (mul_pos hα hc), smul_eq_mul, Real.sqrt_mul hpos.le, Real.sqrt_sq (mul_pos hα hc).le]
  have := Real.sqrt_pos.2 hpos
  field_simp

/-- **The life of a universe that recollapses**: `π/M(√(K + 2), √(K − 2))`, from the bang to the crunch. -/
theorem life_of_gt {K : ℝ} (hK : 2 < K) : life K = Real.pi / mean (√(K + 2)) (√(K - 2)) := by
  have hpi := Real.pi_pos
  set p := √(K + 2) with hp
  set q := √(K - 2) with hq
  have hp2 : p ^ 2 = K + 2 := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = K - 2 := Real.sq_sqrt (by linarith)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hpq : q < p := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hp0 : 0 < p := hq0.trans hpq
  set α := (p - q) / 2 with hα
  set β := (p + q) / 2 with hβ
  have hα0 : 0 < α := by simp only [hα]; linarith
  have hαβ : α < β := by simp only [hα, hβ]; linarith
  have e1 : α * β = 1 := by simp only [hα, hβ]; nlinarith
  have e2 : α ^ 2 + β ^ 2 = K := by simp only [hα, hβ]; nlinarith
  have e3 : β ^ 2 - α ^ 2 = q * p := by simp only [hα, hβ]; ring
  have hfac : ∀ x : ℝ, x ^ 4 - K * x ^ 2 + 1 = (α ^ 2 - x ^ 2) * (β ^ 2 - x ^ 2) := fun x => by
    rw [← e2]; linear_combination (-(α * β) - 1) * e1
  have hmax : maxSize K = α := by
    refine (IsAeon.eq_maxSize hK hα0 (by rw [hfac]; ring) fun x hx => ?_).symm
    rw [hfac]
    exact mul_pos (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2])
  rw [life, if_neg (not_lt.2 hK.le), hmax, intervalIntegral.integral_of_le hα0.le, integral_Ioc_eq_integral_Ioo]
  have h1 : ∫ x in Ioo 0 α, clock K x = ∫ x in Ioo 0 α, 1 / √((α ^ 2 - x ^ 2) * (β ^ 2 - x ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioo fun x _ => by unfold RH.AeonCurve.clock; rw [hfac]
  rw [h1, quarter hα0 hαβ]
  set f : ℝ → ℝ := fun θ => 1 / √(β ^ 2 * Real.cos θ ^ 2 + (√(β ^ 2 - α ^ 2)) ^ 2 * Real.sin θ ^ 2) with hf
  have hb : 0 < β ^ 2 - α ^ 2 := by rw [e3]; exact mul_pos hq0 hp0
  have hfc : Continuous f := continuous_const.div (by fun_prop) fun θ =>
    (Real.sqrt_pos.2 (RH.GaussMean.circle_pos (hα0.trans hαβ) (Real.sqrt_pos.2 hb) θ)).ne'
  have heven : ∀ θ, f (-θ) = f θ := fun θ => by simp only [hf, Real.cos_neg, Real.sin_neg, neg_sq]
  have h2 : ∫ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), f θ = Real.pi / mean β (√(β ^ 2 - α ^ 2)) := by
    rw [half_circle (periodic_sq fun x y => 1 / √(β ^ 2 * x + (√(β ^ 2 - α ^ 2)) ^ 2 * y))]
    exact gauss_circle (hα0.trans hαβ) (Real.sqrt_pos.2 hb)
  have h3 : ∫ θ in Ioo (-(Real.pi / 2)) (Real.pi / 2), f θ = 2 * ∫ θ in Ioo 0 (Real.pi / 2), f θ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ 0) (hfc.intervalIntegrable 0 _)]
    have h4 := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi / 2) f
    simp only [heven, neg_zero] at h4
    rw [← h4]; ring
  rw [← h3, h2, e3, mean_comm, show β = (q + p) / 2 by simp only [hβ]; ring, mean_step hq0 hp0, mean_comm]

/-! ## 2. In dark energy, curvature and radiation -/

/-- **The conformal length of the universe `λ, κ, r`**: from the bang to infinite size, or to the crunch if it recollapses. -/
def conformalLength (lam κ r : ℝ) : ℝ := life (curv lam κ r) / unitT lam r

variable {lam κ r : ℝ} {a : ℂ → ℂ}

theorem unitT_eq (hl : 0 < lam) (hr : 0 < r) : unitT lam r = √√(lam * r) / √3 := by
  have h0 := unitT_pos hl hr
  have h1 : 0 < √√(lam * r) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (mul_pos hl hr))
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  refine (pow_left_inj₀ h0.le (div_pos h1 h3).le two_ne_zero).1 ?_
  have hrl : 0 < √(r / lam) := Real.sqrt_pos.2 (div_pos hr hl)
  rw [unitT, div_pow, div_pow, unitA_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    div_eq_div_iff hrl.ne' (by norm_num)]
  have h4 : √(lam * r) * √(r / lam) = r := by
    rw [← Real.sqrt_mul (mul_pos hl hr).le, show lam * r * (r / lam) = r ^ 2 by field_simp, Real.sqrt_sq hr.le]
  rw [h4]; ring

theorem curv_lt_iff (hl : 0 < lam) (hr : 0 < r) : curv lam κ r < 2 ↔ 3 * κ < 2 * √(lam * r) := by
  rw [curv, div_lt_iff₀ (Real.sqrt_pos.2 (mul_pos hl hr))]

theorem lt_curv_iff (hl : 0 < lam) (hr : 0 < r) : 2 < curv lam κ r ↔ 2 * √(lam * r) < 3 * κ := by
  rw [curv, lt_div_iff₀ (Real.sqrt_pos.2 (mul_pos hl hr))]

theorem curv_neg (lam κ r : ℝ) : curv lam (-κ) r = -curv lam κ r := by unfold curv; ring

theorem scale_sqrt {x y : ℝ} (h : √(lam * r) * x = y) : √√(lam * r) * √x = √y := by
  rw [← Real.sqrt_mul (Real.sqrt_nonneg _), h]

/-- **The conformal length of a universe that never turns**: `√3 π / M(2 (λr)^{1/4}, √(2√(λr) − 3κ))`. -/
theorem conformalLength_eq_mean (hl : 0 < lam) (hr : 0 < r) (h : 3 * κ < 2 * √(lam * r)) :
    conformalLength lam κ r = √3 * Real.pi / mean (2 * √√(lam * r)) (√(2 * √(lam * r) - 3 * κ)) := by
  have hs : 0 < √(lam * r) := Real.sqrt_pos.2 (mul_pos hl hr)
  have hq : 0 < √√(lam * r) := Real.sqrt_pos.2 hs
  rw [conformalLength, life_of_lt ((curv_lt_iff hl hr).2 h), unitT_eq hl hr, mul_comm 2 (√√(lam * r)),
    ← scale_sqrt (lam := lam) (r := r) (x := 2 - curv lam κ r) (y := 2 * √(lam * r) - 3 * κ) (by unfold curv; field_simp), mean_mul hq.le]
  have := RH.GaussMean.mean_pos (α := 2) (β := √(2 - curv lam κ r)) two_pos (Real.sqrt_pos.2 (by linarith [(curv_lt_iff hl hr).2 h]))
  field_simp

/-- **The conformal length of a universe that recollapses**, from the bang to the crunch: `√3 π / M(√(3κ + 2√(λr)), √(3κ − 2√(λr)))`. -/
theorem conformalLength_eq_mean_of_gt (hl : 0 < lam) (hr : 0 < r) (h : 2 * √(lam * r) < 3 * κ) :
    conformalLength lam κ r = √3 * Real.pi / mean (√(3 * κ + 2 * √(lam * r))) (√(3 * κ - 2 * √(lam * r))) := by
  have hs : 0 < √(lam * r) := Real.sqrt_pos.2 (mul_pos hl hr)
  have hq : 0 < √√(lam * r) := Real.sqrt_pos.2 hs
  have h2 := (lt_curv_iff hl hr).2 h
  rw [conformalLength, life_of_gt h2, unitT_eq hl hr,
    ← scale_sqrt (lam := lam) (r := r) (x := curv lam κ r + 2) (y := 3 * κ + 2 * √(lam * r)) (by unfold curv; field_simp),
    ← scale_sqrt (lam := lam) (r := r) (x := curv lam κ r - 2) (y := 3 * κ - 2 * √(lam * r)) (by unfold curv; field_simp), mean_mul hq.le]
  have := RH.GaussMean.mean_pos (α := √(curv lam κ r + 2)) (β := √(curv lam κ r - 2)) (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
  field_simp

/-- **For a universe that never turns it is the conformal time from the bang to infinite size**, `∫₀^∞ da/√((λ a⁴ − 3κ a² + r)/3)`. -/
theorem conformalLength_eq_integral (hl : 0 < lam) (hr : 0 < r) (h : 3 * κ < 2 * √(lam * r)) :
    conformalLength lam κ r = ∫ x in Ioi (0 : ℝ), 1 / √(turning lam κ r (x ^ 2) / 3) := by
  have hA := unitA_pos hl hr
  have hT := unitT_pos hl hr
  have h1 := integral_comp_mul_left_Ioi' (fun x : ℝ => 1 / √(turning lam κ r (x ^ 2) / 3)) 0 hA
  rw [mul_zero] at h1
  rw [← h1, conformalLength, life, if_pos ((curv_lt_iff hl hr).2 h), toInfinity, div_eq_inv_mul, ← integral_const_mul, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have e1 : turning lam κ r ((unitA lam r * x) ^ 2) / 3 = (unitT lam r * unitA lam r) ^ 2 * (x ^ 4 - curv lam κ r * x ^ 2 + 1) := by
    have k1 : (unitT lam r * unitA lam r) ^ 2 = r / 3 := by rw [unitT_mul hl hr, Real.sq_sqrt (by positivity)]
    rw [k1]
    unfold turning
    linear_combination (x ^ 4 / 3) * lam_unitA hl hr - (x ^ 2 / 3) * kap_unitA (κ := κ) hl hr
  show (unitT lam r)⁻¹ * clock (curv lam κ r) x = unitA lam r * (1 / √(turning lam κ r ((unitA lam r * x) ^ 2) / 3))
  have h2 := Real.sqrt_pos.2 (RH.AeonCurve.quartic_pos ((curv_lt_iff hl hr).2 h) x)
  rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_pos hT hA).le, RH.AeonCurve.clock]
  field_simp

namespace IsComplexUniverse

/-- **The periods of a universe over complex time**: the rectangle lattice with sides twice its conformal length in ordinary time, and twice the conformal
length of the universe of opposite curvature in imaginary time. -/
theorem period_iff (hl : 0 < lam) (hr : 0 < r) (hne : (3 * κ) ^ 2 ≠ 4 * lam * r) (ha : IsComplexUniverse lam κ r a) (ω : ℂ) :
    Shift a 1 ω ↔ ∃ m n : ℤ, ω = m * (2 * conformalLength lam κ r : ℝ) + n * (2 * conformalLength lam (-κ) r : ℝ) * I := by
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  rw [shift_units hl hr, (ha.isAeon hl hr).period_iff (curv_sq_ne hl hr hne)]
  refine exists₂_congr fun m n => ?_
  unfold conformalLength
  rw [curv_neg]
  constructor
  · intro h
    refine mul_left_cancel₀ hT (h.trans ?_)
    push_cast; field_simp
  · rintro rfl
    push_cast; field_simp

/-- **The loop of ordinary time is twice the universe's conformal length.** -/
theorem real_period_iff (hl : 0 < lam) (hr : 0 < r) (hne : (3 * κ) ^ 2 ≠ 4 * lam * r) (ha : IsComplexUniverse lam κ r a) (t : ℝ) :
    Shift a 1 t ↔ ∃ n : ℤ, t = n * (2 * conformalLength lam κ r) := by
  have hT := (unitT_pos hl hr).ne'
  have h1 := (ha.isAeon hl hr).real_period_iff (curv_sq_ne hl hr hne) (unitT lam r * t)
  rw [shift_units hl hr]
  push_cast at h1
  rw [h1]
  refine exists_congr fun n => ?_
  unfold conformalLength
  constructor
  · intro h
    refine mul_left_cancel₀ hT (h.trans ?_)
    field_simp
  · rintro rfl
    field_simp

end IsComplexUniverse

end RH.TwistedTime
