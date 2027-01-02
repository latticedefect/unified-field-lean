import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Spectral

/-!
# One wave at the gap: the chance to cross is `e^(−πκ²)`, exactly

Tom, 2027-01-01: "now prove how often pairs form". `PairMaking.never_turns` says that no path of a charge turns round in time. A wave can. Here is the wave alone, with two parts `a`, `b`, whose levels of energy come together and part again:

`i a' = x a + κ b`,  `i b' = κ a − x b`.

Its levels are `±√(x² + κ²)`, so they are never nearer than `2κ`. Long before, `a` is the lower one; long after, it is the upper one.

* **`chance`**: whatever wave starts wholly in the lower level (`b → 0` at `−∞`), the share of it that is in the upper level at the end is `e^(−πκ²)`, and the rest stays below. No approximation, and no other condition.
* `starts_below`: such waves exist. `share_kept`: the whole is kept.

**How it is proved.** One solution is an integral, `F s x = ∫ t^(s−1) e^(−(1+i)xt − t²/2) dt` with `s = 1 + iκ²/2`. It goes to zero at one end (`F_small`). The law is the same when `x` is turned to `−x` (`Wave.reverse`), so what the solution does at the other end is read off at the middle, where the levels are nearest: the share is `((|a|² − |b|²)/(|a|² + |b|²))²` at `x = 0`. And there the two sizes are values of `Γ`: `π/(2 sinh y)` and `π/(2 cosh y)`, `y = πκ²/4`, by Euler's `Γ(z) Γ(1 − z) = π/sin πz`. Their ratio is `e^(−2y)`.

**What it teaches.** The `e^(−π…)` comes from the middle, and it is the same `π/sinh` that makes Hawking's radiation in `Bogoliubov/Spectral.lean` (`gammaSq_eq`).

**Triviality check.** Landau, Zener, Majorana and Stückelberg, 1932, by Weber's functions; here without their asymptotics. New in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.OneWave

open Complex MeasureTheory Set Filter Topology
open RH.GravityLaw.Bogoliubov (integrableOn_rpow_exp gammaSq gammaSq_eq)

/-! ## 1. The integral -/

/-- The exponent. -/
def ph (x t : ℝ) : ℂ := -((1 + I) * x * t + (t : ℂ) ^ 2 / 2)

/-- `∫ t^(s−1) e^(−(1+i)xt − t²/2) dt` over `t > 0`. -/
def F (s : ℂ) (x : ℝ) : ℂ := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (ph x t)

theorem norm_ph (x t : ℝ) : ‖cexp (ph x t)‖ = Real.exp (-(x * t) - t ^ 2 / 2) := by
  have h : ph x t = ((-(x * t) - t ^ 2 / 2 : ℝ) : ℂ) + ((-(x * t) : ℝ) : ℂ) * I := by rw [ph]; push_cast; ring
  rw [Complex.norm_exp, h, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

theorem ph_le {x X t : ℝ} (hx : |x| ≤ X) (ht : 0 < t) : Real.exp (-(x * t) - t ^ 2 / 2) ≤ Real.exp ((X + 1) ^ 2 / 2) * Real.exp (-(1 * t)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : -x * t ≤ X * t := mul_le_mul_of_nonneg_right (by linarith [neg_le_of_abs_le hx]) ht.le
  nlinarith [sq_nonneg (t - (X + 1))]

theorem kern_meas (s : ℂ) (x : ℝ) : Measurable fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (ph x t) := by unfold ph; fun_prop

theorem kern_norm (s : ℂ) (x : ℝ) {t : ℝ} (ht : 0 < t) : ‖(t : ℂ) ^ (s - 1) * cexp (ph x t)‖ = t ^ (s.re - 1) * Real.exp (-(x * t) - t ^ 2 / 2) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_ph]; simp

theorem kern_le (s : ℂ) {x X t : ℝ} (hx : |x| ≤ X) (ht : 0 < t) : ‖(t : ℂ) ^ (s - 1) * cexp (ph x t)‖ ≤ Real.exp ((X + 1) ^ 2 / 2) * (t ^ (s.re - 1) * Real.exp (-(1 * t))) := by
  rw [kern_norm s x ht, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ph_le hx ht) (Real.rpow_nonneg ht.le _)

theorem kern_int {s : ℂ} (hs : 0 < s.re) (x : ℝ) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (ph x t)) (Ioi 0) := by
  refine ((integrableOn_rpow_exp (s := s.re - 1) (by linarith) one_pos).const_mul (Real.exp ((|x| + 1) ^ 2 / 2))).mono' (kern_meas s x).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht using kern_le s le_rfl ht

/-- Its slope is the next one. -/
theorem F_deriv {s : ℂ} (hs : 0 < s.re) (x : ℝ) : HasDerivAt (F s) (-(1 + I) * F (s + 1) x) x := by
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun (y t : ℝ) => (t : ℂ) ^ (s - 1) * cexp (ph y t)) (x₀ := x)
    (F' := fun (y t : ℝ) => (t : ℂ) ^ (s - 1) * (cexp (ph y t) * (-((1 + I) * t))))
    (bound := fun t : ℝ => ‖(1 : ℂ) + I‖ * (Real.exp ((|x| + 1 + 1) ^ 2 / 2) * (t ^ ((s + 1).re - 1) * Real.exp (-(1 * t))))) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (kern_meas s y).aestronglyMeasurable) (kern_int hs x) ?_ ?_ ?_ ?_).2
  · refine key.congr_deriv ?_
    rw [F, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have e : (t : ℂ) ^ (s + 1 - 1) = (t : ℂ) ^ (s - 1) * t := by rw [show s + 1 - 1 = (s - 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
    show (t : ℂ) ^ (s - 1) * (cexp (ph x t) * (-((1 + I) * t))) = -(1 + I) * ((t : ℂ) ^ (s + 1 - 1) * cexp (ph x t))
    rw [e]; ring
  · refine Measurable.aestronglyMeasurable ?_
    unfold ph; fun_prop
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht y hy
    have ht0 : (0 : ℝ) < t := ht
    have hy' : |y| ≤ |x| + 1 := by
      have h1 := abs_sub_abs_le_abs_sub y x
      have h2 : |y - x| < 1 := by simpa [Real.dist_eq] using hy
      linarith
    have e : t ^ ((s + 1).re - 1) = t ^ (s.re - 1) * t := by rw [show (s + 1).re - 1 = (s.re - 1) + 1 by simp, Real.rpow_add_one ht0.ne']
    have h1 := kern_le s hy' ht0
    have n1 : ‖(t : ℂ) ^ (s - 1) * (cexp (ph y t) * (-((1 + I) * t)))‖ = ‖(t : ℂ) ^ (s - 1) * cexp (ph y t)‖ * (‖(1 : ℂ) + I‖ * t) := by
      rw [← mul_assoc, norm_mul _ (-((1 + I) * (t : ℂ))), norm_neg, norm_mul (1 + I) (t : ℂ), norm_real, Real.norm_of_nonneg ht0.le]
    rw [n1, e]
    calc ‖(t : ℂ) ^ (s - 1) * cexp (ph y t)‖ * (‖(1 : ℂ) + I‖ * t) ≤ (Real.exp ((|x| + 1 + 1) ^ 2 / 2) * (t ^ (s.re - 1) * Real.exp (-(1 * t)))) * (‖(1 : ℂ) + I‖ * t) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  · exact ((integrableOn_rpow_exp (s := (s + 1).re - 1) (by simp; linarith) one_pos).const_mul _).const_mul _
  · refine Eventually.of_forall fun t y _ => ?_
    have h1 : HasDerivAt (fun y : ℝ => ph y t) (-((1 + I) * t)) y := by
      have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
      exact ((((h2.const_mul (1 + I)).mul_const (t : ℂ)).add_const ((t : ℂ) ^ 2 / 2)).neg).congr_deriv (by ring)
    exact (h1.cexp).const_mul _

/-- Integration by parts. -/
theorem F_parts {s : ℂ} (hs : 0 < s.re) (x : ℝ) : s * F s x = (1 + I) * x * F (s + 1) x + F (s + 1 + 1) x := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have hs2 : 0 < (s + 1 + 1).re := by simp; linarith
  have s0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have i0 := (kern_int hs x).const_mul s
  have i1 := (kern_int hs1 x).const_mul ((1 + I) * x)
  have i2 := kern_int hs2 x
  have i12 : IntegrableOn (fun t : ℝ => (1 + I) * x * ((t : ℂ) ^ (s + 1 - 1) * cexp (ph x t)) + (t : ℂ) ^ (s + 1 + 1 - 1) * cexp (ph x t)) (Ioi 0) := i1.add i2
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (t : ℂ) ^ s * cexp (ph x t)) (s * ((t : ℂ) ^ (s - 1) * cexp (ph x t)) - ((1 + I) * x * ((t : ℂ) ^ (s + 1 - 1) * cexp (ph x t)) + (t : ℂ) ^ (s + 1 + 1 - 1) * cexp (ph x t))) t := fun t ht => by
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
      have := (((hasDerivAt_id (t : ℂ)).cpow_const (c := s) (Or.inl (by simpa using ht))).comp_ofReal)
      simpa using this
    have h4 : HasDerivAt (fun t : ℝ => ph x t) (-((1 + I) * x + t)) t := by
      have h5 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 / 2) (t : ℂ) t := ((h2.pow 2).div_const 2).congr_deriv (by push_cast; ring)
      exact ((h2.const_mul ((1 + I) * x)).add h5).neg.congr_deriv (by ring)
    refine (h3.mul h4.cexp).congr_deriv ?_
    have e1 : (t : ℂ) ^ (s + 1 - 1) = (t : ℂ) ^ s := by rw [add_sub_cancel_right]
    have e2 : (t : ℂ) ^ (s + 1 + 1 - 1) = (t : ℂ) ^ s * t := by rw [add_sub_cancel_right, cpow_add _ _ ht', cpow_one]
    rw [e1, e2]; ring
  have hc : ContinuousWithinAt (fun t : ℝ => (t : ℂ) ^ s * cexp (ph x t)) (Ici 0) 0 := by
    have h1 : Continuous fun t : ℝ => (t : ℂ) ^ s := continuous_ofReal_cpow_const hs
    have h2 : Continuous fun t : ℝ => cexp (ph x t) := by unfold ph; fun_prop
    exact (h1.mul h2).continuousAt.continuousWithinAt
  have hl : Tendsto (fun t : ℝ => (t : ℂ) ^ s * cexp (ph x t)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re 1 one_pos).const_mul (Real.exp ((|x| + 1) ^ 2 / 2))
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h2 := kern_le (s + 1) (le_refl |x|) ht
    rw [add_sub_cancel_right] at h2
    simpa using h2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd (i0.sub i12) hl
  have e : ∫ t in Ioi (0 : ℝ), (s * ((t : ℂ) ^ (s - 1) * cexp (ph x t)) - ((1 + I) * x * ((t : ℂ) ^ (s + 1 - 1) * cexp (ph x t)) + (t : ℂ) ^ (s + 1 + 1 - 1) * cexp (ph x t))) = s * F s x - ((1 + I) * x * F (s + 1) x + F (s + 1 + 1) x) := by
    rw [integral_sub i0 i12, integral_add i1 i2, integral_const_mul, integral_const_mul]; rfl
  rw [e, ofReal_zero, zero_cpow s0, zero_mul, sub_zero] at h
  exact sub_eq_zero.1 h

/-- **It goes to zero at one end.** -/
theorem F_small {s : ℂ} (hs : 0 < s.re) : Tendsto (F s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 / x) ^ s.re * Real.Gamma s.re) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => (1 / x) ^ s.re) atTop (𝓝 0) := by
      have h3 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
      have := h3.rpow_const (p := s.re) (Or.inr hs.le)
      rwa [Real.zero_rpow hs.ne'] at this
    simpa using h2.mul_const (Real.Gamma s.re)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hs hx]
  refine norm_integral_le_of_norm_le (integrableOn_rpow_exp (by linarith) hx) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [kern_norm s x ht]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])) (Real.rpow_nonneg (le_of_lt ht) _)

/-- In the middle it is a value of `Γ`. -/
theorem F_zero {s : ℂ} (hs : 0 < s.re) : F s 0 = 1 / 2 * (((2 : ℝ) : ℂ) ^ (s / 2) * Gamma (s / 2)) := by
  have h1 := mellin_comp_rpow (fun u : ℝ => cexp (-(((1 / 2 : ℝ) : ℂ) * u))) s 2
  have h2 := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s / 2) (r := (1 / 2 : ℝ)) (by simpa using hs) (by norm_num)
  have e1 : F s 0 = mellin (fun t : ℝ => cexp (-(((1 / 2 : ℝ) : ℂ) * ((t ^ (2 : ℝ) : ℝ) : ℂ)))) s := by
    rw [F, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    show (t : ℂ) ^ (s - 1) * cexp (ph 0 t) = (t : ℂ) ^ (s - 1) • cexp (-(((1 / 2 : ℝ) : ℂ) * ((t ^ (2 : ℝ) : ℝ) : ℂ)))
    rw [smul_eq_mul, Real.rpow_two, ph]
    congr 2
    push_cast; ring
  have e2 : mellin (fun u : ℝ => cexp (-(((1 / 2 : ℝ) : ℂ) * u))) (s / (2 : ℝ)) = ((2 : ℝ) : ℂ) ^ (s / 2) * Gamma (s / 2) := by
    rw [mellin]
    simp only [smul_eq_mul]
    rw [show (s / ((2 : ℝ) : ℂ)) = s / 2 by push_cast; rfl, h2, show (1 : ℂ) / ((1 / 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by push_cast; norm_num]
  rw [e1, h1, e2, abs_of_pos (two_pos : (0 : ℝ) < 2), Complex.real_smul]
  push_cast; ring

/-- The size of `Γ` on the line `1/2`. -/
theorem gamma_half (ν : ℝ) : ‖Gamma (1 / 2 + (ν : ℂ) * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * ν) := by
  have h1 := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + (ν : ℂ) * I)
  have e1 : (1 : ℂ) - (1 / 2 + (ν : ℂ) * I) = (starRingEnd ℂ) (1 / 2 + (ν : ℂ) * I) := by
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]; ring
  have e2 : Complex.sin (Real.pi * (1 / 2 + (ν : ℂ) * I)) = ((Real.cosh (Real.pi * ν) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + (ν : ℂ) * I) = ((Real.pi * ν : ℝ) : ℂ) * I + Real.pi / 2 by push_cast; ring, Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← ofReal_cosh]
  rw [e1, Gamma_conj, mul_conj, e2, ← ofReal_div] at h1
  have h2 := ofReal_injective h1
  rwa [normSq_eq_norm_sq] at h2

/-! ## 2. The wave -/

/-- **The wave**: `i a' = x a + κ b`, `i b' = κ a − x b`. -/
structure Wave (κ : ℝ) (a b : ℝ → ℂ) : Prop where
  top : ∀ x : ℝ, HasDerivAt a (-I * (x * a x + κ * b x)) x
  low : ∀ x : ℝ, HasDerivAt b (-I * (κ * a x - x * b x)) x

section waves
variable {κ : ℝ} {a b c d : ℝ → ℂ}

/-- The law is the same when `x` is turned to `−x`. -/
theorem Wave.reverse (h : Wave κ a b) : Wave κ (fun x => a (-x)) fun x => -b (-x) := by
  constructor
  · intro x
    refine ((h.top (-x)).scomp x (hasDerivAt_neg' x)).congr_deriv ?_
    rw [neg_one_smul]; push_cast; ring
  · intro x
    refine ((h.low (-x)).scomp x (hasDerivAt_neg' x)).neg.congr_deriv ?_
    rw [neg_one_smul]; push_cast; ring

/-- What two waves keep between them. -/
theorem overlap_kept (h : Wave κ a b) (h' : Wave κ c d) (x y : ℝ) : star (a x) * c x + star (b x) * d x = star (a y) * c y + star (b y) * d y := by
  have key : ∀ x, HasDerivAt (fun x => star (a x) * c x + star (b x) * d x) 0 x := fun x => by
    refine (((h.top x).star.mul (h'.top x)).add ((h.low x).star.mul (h'.low x))).congr_deriv ?_
    simp only [star_def, map_mul, map_neg, map_add, map_sub, conj_ofReal, conj_I]
    ring
  exact is_const_of_deriv_eq_zero (fun x => (key x).differentiableAt) (fun x => (key x).deriv) x y

theorem cross_kept (h : Wave κ a b) (h' : Wave κ c d) (x y : ℝ) : a x * d x - b x * c x = a y * d y - b y * c y := by
  have key : ∀ x, HasDerivAt (fun x => a x * d x - b x * c x) 0 x := fun x => by
    refine (((h.top x).mul (h'.low x)).sub ((h.low x).mul (h'.top x))).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun x => (key x).differentiableAt) (fun x => (key x).deriv) x y

/-- **The whole is kept.** -/
theorem share_kept (h : Wave κ a b) (x y : ℝ) : ‖a x‖ ^ 2 + ‖b x‖ ^ 2 = ‖a y‖ ^ 2 + ‖b y‖ ^ 2 := by
  have h1 := overlap_kept h h x y
  simp only [star_def, conj_mul'] at h1
  exact_mod_cast h1

end waves

/-! ## 3. One solution, by the integral -/

/-- The exponent `1 + iκ²/2`. -/
def ex (κ : ℝ) : ℂ := 1 + ((κ ^ 2 / 2 : ℝ) : ℂ) * I

theorem ex_re (κ : ℝ) : 0 < (ex κ).re ∧ 0 < (ex κ + 1).re := by
  have : (ex κ).re = 1 := by rw [ex, add_re, one_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  constructor
  · rw [this]; norm_num
  · rw [add_re, this]; norm_num

/-- `e^(−ix²/2)`. -/
def turn (x : ℝ) : ℂ := cexp (-(I * (x : ℂ) ^ 2 / 2))

theorem norm_turn (x : ℝ) : ‖turn x‖ = 1 := by
  rw [turn, show -(I * (x : ℂ) ^ 2 / 2) = ((-(x ^ 2 / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem turn_deriv (x : ℝ) : HasDerivAt turn (turn x * (-(I * x))) x := by
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  exact (((h2.pow 2).const_mul I).div_const 2).neg.congr_deriv (by push_cast; ring) |>.cexp

def lowF (κ x : ℝ) : ℂ := turn x * F (ex κ) x

def topF (κ x : ℝ) : ℂ := (1 - I) / κ * (turn x * ((1 + I) * x * F (ex κ) x + F (ex κ + 1) x))

theorem special {κ : ℝ} (hκ : κ ≠ 0) : Wave κ (topF κ) (lowF κ) := by
  obtain ⟨r0, r1⟩ := ex_re κ
  have hk : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ
  have hc : (1 - I) / (κ : ℂ) * (1 + I) = 2 / κ := by
    rw [div_mul_eq_mul_div]; congr 1; linear_combination -I_sq
  constructor
  · intro x
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have hs : 2 / (κ : ℂ) * (1 - ex κ) = -I * κ := by rw [ex]; push_cast; field_simp; ring
    have hP := F_parts r0 x
    have dG : HasDerivAt (fun y : ℝ => (1 + I) * y * F (ex κ) y + F (ex κ + 1) y) ((1 + I) * 1 * F (ex κ) x + (1 + I) * x * (-(1 + I) * F (ex κ + 1) x) + -(1 + I) * F (ex κ + 1 + 1) x) x := ((h2.const_mul (1 + I)).mul (F_deriv r0 x)).add (F_deriv r1 x)
    have dT : HasDerivAt (fun y : ℝ => turn y * ((1 + I) * y * F (ex κ) y + F (ex κ + 1) y)) (turn x * (-(I * x)) * ((1 + I) * x * F (ex κ) x + F (ex κ + 1) x) + turn x * ((1 + I) * 1 * F (ex κ) x + (1 + I) * x * (-(1 + I) * F (ex κ + 1) x) + -(1 + I) * F (ex κ + 1 + 1) x)) x := (turn_deriv x).mul dG
    refine (dT.const_mul ((1 - I) / (κ : ℂ))).congr_deriv ?_
    rw [topF, lowF]
    linear_combination (turn x * (1 - ex κ) * F (ex κ) x) * hc + (turn x * F (ex κ) x) * hs + ((1 - I) / κ * (1 + I) * turn x) * hP
  · intro x
    refine ((turn_deriv x).mul (F_deriv r0 x)).congr_deriv ?_
    have h3 : (κ : ℂ) * topF κ x = (1 - I) * (turn x * ((1 + I) * x * F (ex κ) x + F (ex κ + 1) x)) := by rw [topF]; field_simp
    rw [h3, lowF]
    linear_combination (-(turn x * F (ex κ + 1) x) - I * x * turn x * F (ex κ) x) * I_sq

theorem low_small (κ : ℝ) : Tendsto (lowF κ) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have h := tendsto_zero_iff_norm_tendsto_zero.1 (F_small (ex_re κ).1)
  refine h.congr fun x => ?_
  rw [lowF, norm_mul, norm_turn, one_mul]

/-- **The two sizes in the middle.** -/
theorem middle {κ : ℝ} (hκ : 0 < κ) : ‖topF κ 0‖ ^ 2 = Real.pi / 2 / Real.sinh (Real.pi * (κ ^ 2 / 4)) ∧ ‖lowF κ 0‖ ^ 2 = Real.pi / 2 / Real.cosh (Real.pi * (κ ^ 2 / 4)) := by
  obtain ⟨r0, r1⟩ := ex_re κ
  have ν0 : 0 < κ ^ 2 / 4 := by positivity
  have two : ∀ p : ℂ, ‖((2 : ℝ) : ℂ) ^ p‖ = 2 ^ p.re := fun p => norm_cpow_eq_rpow_re_of_pos two_pos p
  constructor
  · have e1 : (ex κ + 1) / 2 = 1 + ((κ ^ 2 / 4 : ℝ) : ℂ) * I := by rw [ex]; push_cast; ring
    have e2 : topF κ 0 = (1 - I) / κ * (turn 0 * F (ex κ + 1) 0) := by rw [topF]; simp
    have n1 : ‖(1 : ℂ) - I‖ ^ 2 = 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp; norm_num
    have n2 : ‖F (ex κ + 1) 0‖ ^ 2 = gammaSq (κ ^ 2 / 4) := by
      rw [F_zero r1, e1, norm_mul, norm_mul, two, gammaSq]
      have : (1 + ((κ ^ 2 / 4 : ℝ) : ℂ) * I).re = 1 := by rw [add_re, one_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      rw [this, Real.rpow_one, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; ring
    rw [e2, norm_mul, norm_div, norm_mul, norm_turn, one_mul, mul_pow, div_pow, n1, n2, gammaSq_eq ν0, norm_real, Real.norm_of_nonneg hκ.le]
    field_simp
    ring
  · have e1 : ex κ / 2 = 1 / 2 + ((κ ^ 2 / 4 : ℝ) : ℂ) * I := by rw [ex]; push_cast; ring
    have h2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have h3 : (1 / 2 + ((κ ^ 2 / 4 : ℝ) : ℂ) * I).re = (1 / 2 : ℝ) := by rw [add_re, re_ofReal_mul, I_re, mul_zero, add_zero]; norm_num
    rw [lowF, norm_mul, norm_turn, one_mul, F_zero r0, e1, norm_mul, norm_mul, two, h3, mul_pow, mul_pow, h2, gamma_half, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    ring

/-! ## 4. The chance -/

section chance
variable {κ : ℝ} {a b : ℝ → ℂ}

/-- What one solution says of every other. -/
theorem of_special (h : Wave κ a b) (hb : Tendsto b atBot (𝓝 0)) {A B : ℝ → ℂ} (H : Wave κ A B) (hB : Tendsto B atTop (𝓝 0)) {N : ℝ} (hN : ‖A 0‖ ^ 2 + ‖B 0‖ ^ 2 = N) (N0 : 0 < N) :
    Tendsto (fun x => ‖a x‖ ^ 2) atTop (𝓝 ((‖a 0‖ ^ 2 + ‖b 0‖ ^ 2) * ((‖A 0‖ ^ 2 - ‖B 0‖ ^ 2) / N) ^ 2)) := by
  set n := ‖a 0‖ ^ 2 + ‖b 0‖ ^ 2 with hn
  have kn : ∀ x, ‖a x‖ ^ 2 + ‖b x‖ ^ 2 = n := fun x => share_kept h x 0
  have kN : ∀ x, ‖A x‖ ^ 2 + ‖B x‖ ^ 2 = N := fun x => (share_kept H x 0).trans hN
  have bd : ∀ {m : ℝ} {p q : ℂ}, ‖p‖ ^ 2 + ‖q‖ ^ 2 = m → ‖p‖ ≤ √m ∧ ‖q‖ ≤ √m := fun {m p q} h => ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖q‖]), Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖])⟩
  have small : ∀ {l : Filter ℝ} {f g : ℝ → ℂ} {m : ℝ}, Tendsto f l (𝓝 0) → (∀ x, ‖g x‖ ≤ m) → Tendsto (fun x => f x * g x) l (𝓝 0) := fun {l f g m} hf hg => by
    refine squeeze_zero_norm (a := fun x => ‖f x‖ * m) (fun x => ?_) (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hf).mul_const m)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _)
  -- the wave is a multiple of the solution turned round
  have c0 : ∀ x, a x * -B (-x) - b x * A (-x) = 0 := by
    have l1 : Tendsto (fun x => B (-x) * a x) atBot (𝓝 0) := small (hB.comp tendsto_neg_atBot_atTop) fun x => (bd (kn x)).1
    have l2 : Tendsto (fun x => b x * A (-x)) atBot (𝓝 0) := small hb fun x => (bd (kN (-x))).1
    have l3 : Tendsto (fun x => a x * -B (-x) - b x * A (-x)) atBot (𝓝 0) := by
      have := l1.neg.sub l2
      simp only [neg_zero, sub_zero] at this
      exact this.congr fun x => by ring
    intro x
    have l4 : Tendsto (fun _ : ℝ => a x * -B (-x) - b x * A (-x)) atBot (𝓝 0) := l3.congr fun y => cross_kept h H.reverse y x
    exact tendsto_nhds_unique tendsto_const_nhds l4
  have sz : ∀ x, ‖a x‖ ^ 2 = n / N * ‖A (-x)‖ ^ 2 := fun x => by
    have h1 : ‖a x‖ * ‖B (-x)‖ = ‖b x‖ * ‖A (-x)‖ := by
      rw [← norm_mul, ← norm_mul, ← norm_neg (a x * B (-x))]
      congr 1; linear_combination c0 x
    have h2 : ‖a x‖ ^ 2 * ‖B (-x)‖ ^ 2 = ‖b x‖ ^ 2 * ‖A (-x)‖ ^ 2 := by rw [← mul_pow, ← mul_pow, h1]
    rw [show ‖B (-x)‖ ^ 2 = N - ‖A (-x)‖ ^ 2 by linarith [kN (-x)], show ‖b x‖ ^ 2 = n - ‖a x‖ ^ 2 by linarith [kn x]] at h2
    rw [div_mul_eq_mul_div, eq_div_iff N0.ne']; linarith
  -- what the solution turned round has of itself
  have ov : Tendsto (fun x => star (A x) * A (-x)) atTop (𝓝 ((‖A 0‖ ^ 2 - ‖B 0‖ ^ 2 : ℝ) : ℂ)) := by
    have h1 : ∀ x, star (A x) * A (-x) = ((‖A 0‖ ^ 2 - ‖B 0‖ ^ 2 : ℝ) : ℂ) + star (B x) * B (-x) := fun x => by
      have h2 := overlap_kept H H.reverse x 0
      simp only [neg_zero, star_def, mul_neg, conj_mul'] at h2
      rw [star_def]; push_cast
      linear_combination h2
    have h3 : Tendsto (fun x => star (B x) * B (-x)) atTop (𝓝 0) := by
      refine small ?_ fun x => (bd (kN (-x))).2
      have := hB.star
      rwa [star_zero] at this
    have h4 := (tendsto_const_nhds (x := ((‖A 0‖ ^ 2 - ‖B 0‖ ^ 2 : ℝ) : ℂ))).add h3
    rw [add_zero] at h4
    exact h4.congr fun x => (h1 x).symm
  have hA : Tendsto (fun x => ‖A x‖ ^ 2) atTop (𝓝 N) := by
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hB).pow 2
    have h2 := (tendsto_const_nhds (x := N)).sub h1
    rw [zero_pow two_ne_zero, sub_zero] at h2
    exact h2.congr fun x => by linarith [kN x]
  have h5 : Tendsto (fun x => ‖A x‖ ^ 2 * ‖A (-x)‖ ^ 2) atTop (𝓝 ((‖A 0‖ ^ 2 - ‖B 0‖ ^ 2) ^ 2)) := by
    have h6 := ov.norm.pow 2
    rw [norm_real, Real.norm_eq_abs, sq_abs] at h6
    exact h6.congr fun x => by rw [norm_mul, norm_star, mul_pow]
  have h7 : Tendsto (fun x => ‖A (-x)‖ ^ 2) atTop (𝓝 ((‖A 0‖ ^ 2 - ‖B 0‖ ^ 2) ^ 2 / N)) := by
    refine (h5.div hA N0.ne').congr' ?_
    filter_upwards [hA.eventually (lt_mem_nhds N0)] with x hx
    exact mul_div_cancel_left₀ _ hx.ne'
  have h8 := (h7.const_mul (n / N)).congr fun x => (sz x).symm
  rwa [show n / N * ((‖A 0‖ ^ 2 - ‖B 0‖ ^ 2) ^ 2 / N) = n * ((‖A 0‖ ^ 2 - ‖B 0‖ ^ 2) / N) ^ 2 by ring] at h8

/-- **The chance to cross the gap is `e^(−πκ²)`, exactly**: of every wave that starts wholly in the lower level, this share is in the upper level at the end, and the rest is in the lower. -/
theorem chance (hκ : 0 < κ) (h : Wave κ a b) (hb : Tendsto b atBot (𝓝 0)) :
    Tendsto (fun x => ‖a x‖ ^ 2) atTop (𝓝 ((‖a 0‖ ^ 2 + ‖b 0‖ ^ 2) * Real.exp (-(Real.pi * κ ^ 2)))) ∧
      Tendsto (fun x => ‖b x‖ ^ 2) atTop (𝓝 ((‖a 0‖ ^ 2 + ‖b 0‖ ^ 2) * (1 - Real.exp (-(Real.pi * κ ^ 2))))) := by
  obtain ⟨m1, m2⟩ := middle hκ
  have y0 : 0 < Real.pi * (κ ^ 2 / 4) := by positivity
  have s0 := Real.sinh_pos_iff.2 y0
  have c0 := Real.cosh_pos (Real.pi * (κ ^ 2 / 4))
  have N0 : 0 < ‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2 := by rw [m1, m2]; positivity
  have key := of_special h hb (special hκ.ne') (low_small κ) rfl N0
  have e : ((‖topF κ 0‖ ^ 2 - ‖lowF κ 0‖ ^ 2) / (‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2)) ^ 2 = Real.exp (-(Real.pi * κ ^ 2)) := by
    rw [m1, m2]
    have e1 : (Real.pi / 2 / Real.sinh (Real.pi * (κ ^ 2 / 4)) - Real.pi / 2 / Real.cosh (Real.pi * (κ ^ 2 / 4))) / (Real.pi / 2 / Real.sinh (Real.pi * (κ ^ 2 / 4)) + Real.pi / 2 / Real.cosh (Real.pi * (κ ^ 2 / 4)))
        = (Real.cosh (Real.pi * (κ ^ 2 / 4)) - Real.sinh (Real.pi * (κ ^ 2 / 4))) / (Real.cosh (Real.pi * (κ ^ 2 / 4)) + Real.sinh (Real.pi * (κ ^ 2 / 4))) := by
      have hp := Real.pi_pos.ne'
      have hsum : Real.cosh (Real.pi * (κ ^ 2 / 4)) + Real.sinh (Real.pi * (κ ^ 2 / 4)) ≠ 0 := by positivity
      field_simp
    rw [e1, Real.cosh_sub_sinh, Real.cosh_add_sinh, ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [e] at key
  refine ⟨key, ?_⟩
  have h1 := (tendsto_const_nhds (x := ‖a 0‖ ^ 2 + ‖b 0‖ ^ 2)).sub key
  rw [show (‖a 0‖ ^ 2 + ‖b 0‖ ^ 2) - (‖a 0‖ ^ 2 + ‖b 0‖ ^ 2) * Real.exp (-(Real.pi * κ ^ 2)) = (‖a 0‖ ^ 2 + ‖b 0‖ ^ 2) * (1 - Real.exp (-(Real.pi * κ ^ 2))) by ring] at h1
  exact h1.congr fun x => by linarith [share_kept h x 0]

/-- **Such waves exist**, and not only the empty one. -/
theorem starts_below (hκ : 0 < κ) : ∃ a b, Wave κ a b ∧ Tendsto b atBot (𝓝 0) ∧ 0 < ‖a 0‖ ^ 2 + ‖b 0‖ ^ 2 := by
  refine ⟨_, _, (special hκ.ne').reverse, ?_, ?_⟩
  · have := ((low_small κ).comp tendsto_neg_atBot_atTop).neg
    rwa [neg_zero] at this
  · obtain ⟨m1, m2⟩ := middle hκ
    have s0 := Real.sinh_pos_iff.2 (show 0 < Real.pi * (κ ^ 2 / 4) by positivity)
    have c0 := Real.cosh_pos (Real.pi * (κ ^ 2 / 4))
    show 0 < ‖topF κ (-0)‖ ^ 2 + ‖-lowF κ (-0)‖ ^ 2
    rw [norm_neg, neg_zero, m1, m2]; positivity

end chance

end RH.ShrinkingPair.OneWave

end

#print axioms RH.ShrinkingPair.OneWave.special
#print axioms RH.ShrinkingPair.OneWave.middle
#print axioms RH.ShrinkingPair.OneWave.share_kept
#print axioms RH.ShrinkingPair.OneWave.chance
#print axioms RH.ShrinkingPair.OneWave.starts_below
