import Vendor.Whole.Dec25.AbcStacking.TwelveCrystals

/-!
# The colours are a clock, and the handedness of the universe is its rate

Tom, 2026-12-25: "3 is color … 111 is time and there we have likely our codes", "yeah its a time crystal and chirality abc stacking", "Push, keep chasing".

`TwelveCrystals.lean`: the handedness of a universe is `b(a³ − b³)` up to a power and a scale, with `a = share 0 y` the share of no colour in one crystal and `b = share 1 y` that of a colour. It is zero only with the colour
frozen out or the three alike. Here is why these two: they are where the colours stand still.

* **`clock_rate`**: `clock y = b/a` has the rate `−(2π/3) · b(a³ − b³)/a²` in the time `y`. **`rate_is_hand`**: in the time `u = −2πy` of the universe of the theta functions, `(a² · rate)³ = (32 hand)²`.
* **`clock_bijOn`**: the clock falls strictly from `1`, the three colours alike, to `0`, the colour frozen out, and takes each value between them at one time. `clock_strictAnti`.
* `colour_flow`: with the sum of the faces, `e₂ = −8(p + q + r)`, the shares have equations of their own, `a′ = (e₂ a − a³ + 4b³)/12`, `b′ = (e₂ b + 3a² b)/12`.
* `colours_thaw`: in a modular universe the clock rises with the age `T`, below its value at the height `−u₀/2π`. **`spin_is_colour`**: for Kerr holes the clock rises strictly with `a/M`: without spin the colour is frozen out, and near
  the greatest spin the three are nearly alike.

**The proof.** The Ricci flow of the universe moves `e₄ = a⁴ + 8ab³` and `27 δ = (b(a³ − b³))³` by Ramanujan's identities (`ramanujan_of_halphen`). These are two equations for `a′` and `b′`, singular at `y = 1`, and leave
`ab′ − a′b = ±(2π/3) b(a³ − b³)` elsewhere. The shares are analytic (`share_analytic`), so one sign holds at all times, and it is the one with which the colour freezes out in the cold (`cold_confines`).

**Triviality check.** The equations are known for the cubic theta functions of the Borweins (`ab′ − a′b` is a form of weight `4`, so a multiple of `η⁸`). New in the tree: the equations, by the flow of the universe and not by modular forms of level `3`, and
the readings: handedness as a rate, colour as a function of spin.

What is not here: a direction of time from the hand, which enters by its square; a crystal that a universe or a hole is made of: the shares are functions of the same variable, and what is proved is that they agree. A modular universe is a closed universe
only at the ages when its faces are positive (`modular_universe`), and `colours_thaw` is about its height at every age.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourStack

open RH.ColourGlue RH.HoleComplexTime RH.HalphenFlow RH.GaussMean RH.AbcStacking SPPort
open Filter Topology Set
open scoped Real

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq

/-! ## 1. The shares are analytic in the time -/

/-- The share at a complex time. -/
def shareC (c : ZMod 3) (w : ℂ) : ℂ := ∑' z : ℤ × ℤ, if tint z = c then Complex.exp (-(2 * π / 3) * w * quad z) else 0

theorem shareC_term {e : ℝ} (c : ZMod 3) (z : ℤ × ℤ) {w : ℂ} (hw : e < w.re) :
    ‖(if tint z = c then Complex.exp (-(2 * π / 3) * w * quad z) else 0 : ℂ)‖ ≤ heat e z := by
  split_ifs
  · rw [Complex.norm_exp, heat]
    refine Real.exp_le_exp.2 ?_
    have h : (-(2 * π / 3) * w * quad z : ℂ).re = -(2 * π / 3) * w.re * quad z := by
      have k : (-(2 * π / 3) * w * quad z : ℂ) = ((-(2 * π / 3) * quad z : ℝ) : ℂ) * w := by push_cast; ring
      rw [k, Complex.re_ofReal_mul]
      ring
    rw [h]
    have h1 : (0 : ℝ) ≤ quad z := by exact_mod_cast quad_nonneg z
    have h2 := Real.pi_pos
    have h3 : 0 ≤ 2 * π / 3 * ((w.re - e) * quad z) := by
      have : 0 ≤ (w.re - e) * quad z := mul_nonneg (by linarith) h1
      positivity
    linarith
  · rw [norm_zero]
    exact (heat_pos _ _).le

theorem shareC_diff (c : ZMod 3) {e : ℝ} (he : 0 < e) : DifferentiableOn ℂ (shareC c) {w | e < w.re} := by
  unfold shareC
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_heat he) (fun z => ?_) (isOpen_lt continuous_const Complex.continuous_re) fun z w hw => shareC_term c z hw
  split_ifs
  · fun_prop
  · fun_prop

theorem shareC_real (c : ZMod 3) (y : ℝ) : (shareC c (y : ℂ)).re = share c y := by
  have h : shareC c (y : ℂ) = ((share c y : ℝ) : ℂ) := by
    unfold shareC share
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun z => ?_
    split_ifs
    · rw [heat, Complex.ofReal_exp]
      push_cast
      rfl
    · rw [Complex.ofReal_zero]
  rw [h, Complex.ofReal_re]

theorem share_analytic (c : ZMod 3) : AnalyticOnNhd ℝ (share c) (Ioi 0) := by
  intro y hy
  have hy' : (0 : ℝ) < y := hy
  have ho : IsOpen {w : ℂ | y / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : AnalyticAt ℂ (shareC c) (y : ℂ) := (shareC_diff c (half_pos hy')).analyticAt (ho.mem_nhds (by simpa using hy'))
  exact h1.re_ofReal.congr (Eventually.of_forall fun x => shareC_real c x)

/-! ## 2. What the flow of the universe says of the shares -/

/-- `b(a³ − b³)`, the cube root of `27 Δ`. -/
def tick (y : ℝ) : ℝ := share 1 y * (share 0 y ^ 3 - share 1 y ^ 3)

theorem tick_pos {y : ℝ} (hy : 0 < y) : 0 < tick y := by
  obtain ⟨h1, h2⟩ := never_balanced hy
  exact mul_pos h1 (sub_pos.2 (pow_lt_pow_left₀ h2 h1.le three_ne_zero))

theorem back {y : ℝ} : -(-(2 * π) * y) / (2 * π) = y := by
  have := Real.pi_pos
  field_simp

theorem neg_time {y : ℝ} (hy : 0 < y) : -(2 * π) * y < 0 := by
  have := Real.pi_pos
  nlinarith [mul_pos this hy]

/-- `b(a³ − b³)`, cubed, is `27 δ` of the universe of the theta functions. -/
theorem tick_cube {y : ℝ} (hy : 0 < y) : tick y ^ 3 = 27 * delta (th0 (-(2 * π) * y)) (th1 (-(2 * π) * y)) (th2 (-(2 * π) * y)) := by
  obtain ⟨-, -, h1, h2, h3⟩ := theta_invariants (neg_time hy)
  rw [back] at h1 h2 h3
  obtain ⟨e2, e4', e3⟩ := sq_axis hy
  have h3' : th2 (-(2 * π) * y) - th0 (-(2 * π) * y) = -(ax H₃ y / 8) := by linarith
  rw [tick, colours_make_disc hy, delta, h1, h2, h3', ← e2, ← e4', ← e3]
  ring

theorem four_eq {y : ℝ} (hy : 0 < y) : share 0 y ^ 4 + 8 * (share 0 y * share 1 y ^ 3) = e4 (th0 (-(2 * π) * y)) (th1 (-(2 * π) * y)) (th2 (-(2 * π) * y)) := by
  rw [theta_universe_crystals (neg_time hy), back, fourSum_eq]

/-- The two equations for the rates of the shares. -/
theorem rates {y a' b' : ℝ} (hy : 0 < y) (ha : HasDerivAt (share 0) a' y) (hb : HasDerivAt (share 1) b' y) :
    ((4 * share 0 y ^ 3 + 8 * share 1 y ^ 3) * a' + 24 * share 0 y * share 1 y ^ 2 * b' =
      -(2 * π) * ((e2 (th0 (-(2 * π) * y)) (th1 (-(2 * π) * y)) (th2 (-(2 * π) * y)) * (share 0 y ^ 4 + 8 * (share 0 y * share 1 y ^ 3)) -
        e6 (th0 (-(2 * π) * y)) (th1 (-(2 * π) * y)) (th2 (-(2 * π) * y))) / 3)) ∧
    3 * share 0 y ^ 2 * share 1 y * a' + (share 0 y ^ 3 - 4 * share 1 y ^ 3) * b' =
      -(2 * π) * (e2 (th0 (-(2 * π) * y)) (th1 (-(2 * π) * y)) (th2 (-(2 * π) * y)) * tick y / 3) := by
  obtain ⟨-, h4, -, hd⟩ := ramanujan_of_halphen (theta_halphen (neg_time hy))
  have hl : HasDerivAt (fun x : ℝ => -(2 * π) * x) (-(2 * π)) y := by simpa using (hasDerivAt_id' y).const_mul (-(2 * π))
  have ev : ∀ᶠ x in 𝓝 y, 0 < x := lt_mem_nhds hy
  constructor
  · have k1 := (h4.comp y hl).congr_of_eventuallyEq (f₁ := fun x => share 0 x ^ 4 + 8 * (share 0 x * share 1 x ^ 3)) (ev.mono fun x hx => four_eq hx)
    have k2 := (ha.fun_pow 4).fun_add ((ha.fun_mul (hb.fun_pow 3)).const_mul 8)
    have k := k2.unique k1
    rw [← four_eq hy] at k
    push_cast at k
    linear_combination k
  · have k1 := ((hd.comp y hl).const_mul 27).congr_of_eventuallyEq (f₁ := fun x => tick x ^ 3) (ev.mono fun x hx => tick_cube hx)
    have k2 := (hb.fun_mul ((ha.fun_pow 3).fun_sub (hb.fun_pow 3))).fun_pow 3
    have k := k2.unique k1
    have hc := tick_cube hy
    have hp := tick_pos hy
    have h0 : 3 * tick y ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ h0 ?_
    push_cast at k
    unfold tick at hc ⊢
    linear_combination k + 2 * π * e2 (th0 (-(2 * π) * y)) (th1 (-(2 * π) * y)) (th2 (-(2 * π) * y)) * hc

/-- `a⁶ − 20a³b³ − 8b⁶`. -/
def six (y : ℝ) : ℝ := share 0 y ^ 6 - 20 * share 0 y ^ 3 * share 1 y ^ 3 - 8 * share 1 y ^ 6

theorem six_sq {y : ℝ} (hy : 0 < y) : e6 (th0 (-(2 * π) * y)) (th1 (-(2 * π) * y)) (th2 (-(2 * π) * y)) ^ 2 = six y ^ 2 := by
  have h := e4_cube_sub (th0 (-(2 * π) * y)) (th1 (-(2 * π) * y)) (th2 (-(2 * π) * y))
  have h1 := tick_cube hy
  rw [← four_eq hy] at h
  unfold tick at h1
  unfold six
  linear_combination (-1) * h + 64 * h1

/-- What the two equations leave for `ab' − a'b`. -/
theorem cross_eq {y a' b' : ℝ} (hy : 0 < y) (ha : HasDerivAt (share 0) a' y) (hb : HasDerivAt (share 1) b' y) :
    3 * (six y * (share 0 y * b' - a' * share 1 y)) = -(2 * π) * (e6 (th0 (-(2 * π) * y)) (th1 (-(2 * π) * y)) (th2 (-(2 * π) * y)) * tick y) := by
  obtain ⟨h1, h2⟩ := rates hy ha hb
  unfold six
  unfold tick at h2 ⊢
  linear_combination (-3 * (share 1 y * (share 0 y ^ 3 - share 1 y ^ 3))) * h1 + 3 * (share 0 y ^ 4 + 8 * (share 0 y * share 1 y ^ 3)) * h2

/-! ## 3. The clock -/

/-- The share of a colour in units of the share of no colour. -/
def clock (y : ℝ) : ℝ := share 1 y / share 0 y

theorem share_zero_pos {y : ℝ} (hy : 0 < y) : 0 < share 0 y := lt_of_lt_of_le one_pos (share_zero_ge hy)

theorem share_hasDeriv (c : ZMod 3) {y : ℝ} (hy : 0 < y) : HasDerivAt (share c) (deriv (share c) y) y := (share_analytic c y hy).differentiableAt.hasDerivAt

theorem clock_hasDeriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt clock ((share 0 y * deriv (share 1) y - deriv (share 0) y * share 1 y) / share 0 y ^ 2) y :=
  ((share_hasDeriv 1 hy).fun_div (share_hasDeriv 0 hy) (share_zero_pos hy).ne').congr_deriv (by ring)

/-- Late, the form of degree six is positive. -/
theorem six_late : ∃ y, 0 < y ∧ six y ≠ 0 := by
  obtain ⟨y, h1, hy⟩ := ((cold_confines.eventually_lt_const (show (0 : ℝ) < 1 / 10 by norm_num)).and (eventually_gt_atTop 0)).exists
  refine ⟨y, hy, ne_of_gt ?_⟩
  have hA := share_zero_pos hy
  have hB := share_nonneg 1 y
  rw [div_lt_iff₀ hA] at h1
  have h3 : share 1 y ^ 3 ≤ share 0 y ^ 3 / 1000 := by
    calc share 1 y ^ 3 ≤ (1 / 10 * share 0 y) ^ 3 := pow_le_pow_left₀ hB h1.le 3
      _ = share 0 y ^ 3 / 1000 := by ring
  have h4 : 0 < share 0 y ^ 3 := pow_pos hA 3
  have h5 : 0 ≤ share 1 y ^ 3 := pow_nonneg hB 3
  have e : six y = share 0 y ^ 3 * share 0 y ^ 3 - 20 * (share 0 y ^ 3 * share 1 y ^ 3) - 8 * (share 1 y ^ 3 * share 1 y ^ 3) := by unfold six; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h3 h4.le, mul_le_mul h3 h3 h5 (by positivity), mul_pos h4 h4]

/-- **`ab' − a'b = −(2π/3) b(a³ − b³)`**: of the two signs that the equations leave, the colour that freezes out in the cold takes the lower. -/
theorem cross {y : ℝ} (hy : 0 < y) : 3 * (share 0 y * deriv (share 1) y - deriv (share 0) y * share 1 y) = -(2 * π) * tick y := by
  have hpi := Real.pi_pos
  have a0 := share_analytic 0
  have a1 := share_analytic 1
  have aW : AnalyticOnNhd ℝ (fun y => share 0 y * deriv (share 1) y - deriv (share 0) y * share 1 y) (Ioi 0) := (a0.mul a1.deriv).sub (a0.deriv.mul a1)
  have aT : AnalyticOnNhd ℝ tick (Ioi 0) := a1.mul ((a0.pow 3).sub (a1.pow 3))
  have aS : AnalyticOnNhd ℝ six (Ioi 0) := ((a0.pow 6).sub ((analyticOnNhd_const.mul (a0.pow 3)).mul (a1.pow 3))).sub (analyticOnNhd_const.mul (a1.pow 6))
  have aM : AnalyticOnNhd ℝ (fun y => 3 * (share 0 y * deriv (share 1) y - deriv (share 0) y * share 1 y) - 2 * π * tick y) (Ioi 0) :=
    (analyticOnNhd_const.mul aW).sub (analyticOnNhd_const.mul aT)
  have aP : AnalyticOnNhd ℝ (fun y => 3 * (share 0 y * deriv (share 1) y - deriv (share 0) y * share 1 y) + 2 * π * tick y) (Ioi 0) :=
    (analyticOnNhd_const.mul aW).add (analyticOnNhd_const.mul aT)
  have h : ∀ z ∈ Ioi (0 : ℝ), six z * ((3 * (share 0 z * deriv (share 1) z - deriv (share 0) z * share 1 z) - 2 * π * tick z) *
      (3 * (share 0 z * deriv (share 1) z - deriv (share 0) z * share 1 z) + 2 * π * tick z)) = 0 := fun z hz => by
    have h1 := cross_eq hz (share_hasDeriv 0 hz) (share_hasDeriv 1 hz)
    have h2 := six_sq hz
    have h3 : six z * (six z * ((3 * (share 0 z * deriv (share 1) z - deriv (share 0) z * share 1 z) - 2 * π * tick z) *
        (3 * (share 0 z * deriv (share 1) z - deriv (share 0) z * share 1 z) + 2 * π * tick z))) = 0 := by
      linear_combination (3 * (six z * (share 0 z * deriv (share 1) z - deriv (share 0) z * share 1 z)) -
        2 * π * (e6 (th0 (-(2 * π) * z)) (th1 (-(2 * π) * z)) (th2 (-(2 * π) * z)) * tick z)) * h1 + 4 * π ^ 2 * tick z ^ 2 * h2
    rcases mul_eq_zero.1 h3 with k | k
    · rw [k, zero_mul]
    · exact k
  rcases aS.eq_zero_or_eq_zero_of_mul_eq_zero (aM.mul aP) h isPreconnected_Ioi with k | k
  · obtain ⟨z, hz, h0⟩ := six_late
    exact absurd (k z hz) h0
  · rcases aM.eq_zero_or_eq_zero_of_mul_eq_zero aP k isPreconnected_Ioi with k | k
    · exfalso
      have hm : StrictMonoOn clock (Ioi 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun y hy => (clock_hasDeriv hy).continuousAt.continuousWithinAt) fun y hy => ?_
        rw [interior_Ioi] at hy
        rw [(clock_hasDeriv hy).deriv]
        have h1 := k y hy
        have h2 := tick_pos hy
        have h3 : 0 < share 0 y * deriv (share 1) y - deriv (share 0) y * share 1 y := by nlinarith [mul_pos hpi h2]
        exact div_pos h3 (pow_pos (share_zero_pos hy) 2)
      have h1 : 0 < clock 1 := div_pos (never_balanced one_pos).1 (share_zero_pos one_pos)
      obtain ⟨z, hz, hz1⟩ := ((cold_confines.eventually_lt_const h1).and (eventually_gt_atTop 1)).exists
      exact lt_asymm hz (hm (show (0 : ℝ) < 1 from one_pos) (show (0 : ℝ) < z by linarith) hz1)
    · linear_combination k y hy

/-- **The rate of the clock.** -/
theorem clock_rate {y : ℝ} (hy : 0 < y) : HasDerivAt clock (-(2 * π / 3) * tick y / share 0 y ^ 2) y :=
  (clock_hasDeriv hy).congr_deriv (by congr 1; linear_combination (1 / 3) * cross hy)

theorem clock_strictAnti : StrictAntiOn clock (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun y hy => (clock_rate hy).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Ioi] at hy
  rw [(clock_rate hy).deriv]
  have h1 := tick_pos hy
  have h2 := Real.pi_pos
  refine div_neg_of_neg_of_pos ?_ (pow_pos (share_zero_pos hy) 2)
  have : 0 < 2 * π / 3 * tick y := by positivity
  linarith

/-- **The colours tell the time**: each ratio between `0` and `1` is there at one time and no other. -/
theorem clock_bijOn : BijOn clock (Ioi 0) (Ioo 0 1) := by
  refine ⟨fun y hy => ?_, clock_strictAnti.injOn, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := never_balanced hy
    exact ⟨div_pos h1 (h1.trans h2), (div_lt_one (h1.trans h2)).2 h2⟩
  · obtain ⟨y₁, h1, hy1⟩ := ((hot_frees.eventually_const_lt hr.2).and self_mem_nhdsWithin).exists
    obtain ⟨y₂, h2, hy2⟩ := ((cold_confines.eventually_lt_const hr.1).and (eventually_gt_atTop 0)).exists
    have hc : ContinuousOn clock (Ioi 0) := fun y hy => (clock_rate hy).continuousAt.continuousWithinAt
    obtain ⟨y, hy, e⟩ := isPreconnected_Ioi.intermediate_value (show y₂ ∈ Ioi (0 : ℝ) from hy2) (show y₁ ∈ Ioi (0 : ℝ) from hy1) hc ⟨h2.le, h1.le⟩
    exact ⟨y, hy, e⟩

/-! ## 4. The universe and the hole on the clock -/

/-- **The colours along the flow of the universe**: with the sum of the faces, `e₂`, they close on themselves. -/
theorem colour_flow {u : ℝ} (hu : u < 0) :
    HasDerivAt (fun s => share 0 (-s / (2 * π))) ((e2 (th0 u) (th1 u) (th2 u) * share 0 (-u / (2 * π)) - share 0 (-u / (2 * π)) ^ 3 + 4 * share 1 (-u / (2 * π)) ^ 3) / 12) u ∧
    HasDerivAt (fun s => share 1 (-s / (2 * π))) ((e2 (th0 u) (th1 u) (th2 u) * share 1 (-u / (2 * π)) + 3 * share 0 (-u / (2 * π)) ^ 2 * share 1 (-u / (2 * π))) / 12) u := by
  have hpi := Real.pi_pos
  have hy : 0 < -u / (2 * π) := div_pos (neg_pos.2 hu) (by positivity)
  have hl : HasDerivAt (fun s : ℝ => -s / (2 * π)) (-1 / (2 * π)) u := (hasDerivAt_id' u).fun_neg.div_const _
  have eu : -(2 * π) * (-u / (2 * π)) = u := by field_simp
  have h1 := cross hy
  obtain ⟨-, h2⟩ := rates hy (share_hasDeriv 0 hy) (share_hasDeriv 1 hy)
  rw [eu] at h2
  have ht := tick_pos hy
  have hA := share_zero_pos hy
  have hB := (never_balanced hy).1
  have d0 := (share_hasDeriv 0 hy).comp u hl
  have d1 := (share_hasDeriv 1 hy).comp u hl
  generalize -u / (2 * π) = y at *
  have k0 : deriv (share 0) y = -(2 * π) * ((e2 (th0 u) (th1 u) (th2 u) * share 0 y - share 0 y ^ 3 + 4 * share 1 y ^ 3) / 12) := by
    refine mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 4) ht).ne' ?_
    unfold tick at h1 h2 ⊢
    linear_combination share 0 y * h2 - (share 0 y ^ 3 - 4 * share 1 y ^ 3) / 3 * h1
  have k1 : deriv (share 1) y = -(2 * π) * ((e2 (th0 u) (th1 u) (th2 u) * share 1 y + 3 * share 0 y ^ 2 * share 1 y) / 12) := by
    refine mul_left_cancel₀ hA.ne' ?_
    unfold tick at h1
    linear_combination (1 / 3) * h1 + share 1 y * k0
  refine ⟨d0.congr_deriv ?_, d1.congr_deriv ?_⟩
  · rw [k0]
    field_simp
  · rw [k1]
    field_simp

/-- **The rate of the clock is the handedness**: in the time of the universe of the theta functions, `(a² · rate)³ = (32 hand)²`. -/
theorem rate_is_hand {u : ℝ} (hu : u < 0) : ∃ v, 0 < v ∧ HasDerivAt (fun s => clock (-s / (2 * π))) v u ∧
    (share 0 (-u / (2 * π)) ^ 2 * v) ^ 3 = (32 * hand (th0 u) (th1 u) (th2 u)) ^ 2 := by
  have hpi := Real.pi_pos
  have hy : 0 < -u / (2 * π) := div_pos (neg_pos.2 hu) (by positivity)
  have hl : HasDerivAt (fun s : ℝ => -s / (2 * π)) (-1 / (2 * π)) u := (hasDerivAt_id' u).fun_neg.div_const _
  have eu : -(2 * π) * (-u / (2 * π)) = u := by field_simp
  have hA := share_zero_pos hy
  have ht := tick_pos hy
  have d := (clock_rate hy).comp u hl
  refine ⟨tick (-u / (2 * π)) / (3 * share 0 (-u / (2 * π)) ^ 2), by positivity, d.congr_deriv ?_, ?_⟩
  · field_simp
  · have h := tick_cube hy
    rw [eu] at h
    have k : ∀ A t : ℝ, A ≠ 0 → A ^ 2 * (t / (3 * A ^ 2)) = t / 3 := fun A t hA => by field_simp
    rw [← delta_eq_hand, k _ _ hA.ne']
    linear_combination (1 / 27) * h

/-- **A modular universe thaws**: its colours come nearer to each other all its life, and stop short of the ratio at the height `−u₀/2π`. -/
theorem colours_thaw {u₀ m : ℝ} (hu : u₀ < 0) (hm : 0 < m) :
    StrictMonoOn (fun T => clock (RH.HalphenFlow.height u₀ m T)) (Ioi 0) ∧ ∀ T, 0 < T → clock (RH.HalphenFlow.height u₀ m T) < clock (-u₀ / (2 * π)) := by
  have hpi := Real.pi_pos
  have e : ∀ T, 0 < T → RH.HalphenFlow.height u₀ m T = -u₀ / (2 * π) + m / T / (2 * π) := fun T hT => by
    unfold RH.HalphenFlow.height
    field_simp
    ring
  have h0 : 0 < -u₀ / (2 * π) := div_pos (neg_pos.2 hu) (by positivity)
  constructor
  · intro T hT T' hT' h
    have hT0 : 0 < T := hT
    have hT0' : 0 < T' := hT'
    refine clock_strictAnti (show 0 < RH.HalphenFlow.height u₀ m T' from ?_) (show 0 < RH.HalphenFlow.height u₀ m T from ?_) ?_
    · rw [e T' hT0']; positivity
    · rw [e T hT0]; positivity
    · rw [e T' hT0', e T hT0]
      have : m / T' < m / T := div_lt_div_of_pos_left hm hT0 h
      gcongr
  · intro T hT
    refine clock_strictAnti h0 (show 0 < RH.HalphenFlow.height u₀ m T from ?_) ?_
    · rw [e T hT]; positivity
    · rw [e T hT]
      have : 0 < m / T / (2 * π) := by positivity
      linarith

/-- **More spin for the mass, more colour**: the clock at the time of a hole rises with `a/M`. -/
theorem spin_is_colour {M a y M' a' y' : ℝ} (h : a < M) (ha : 0 < a) (h' : a' < M') (ha' : 0 < a') (ht : HasTime M a y) (ht' : HasTime M' a' y') :
    a / M < a' / M' ↔ clock y < clock y' := by
  have e1 := (hasTime_iff h ha ht.1).1 ht
  have e2 := (hasTime_iff h' ha' ht'.1).1 ht'
  have p1 : 0 < a / M := div_pos ha (ha.trans h)
  have p2 : 0 < a' / M' := div_pos ha' (ha'.trans h')
  rw [clock_strictAnti.lt_iff_gt ht.1 ht'.1, ← shape_strictAnti.lt_iff_gt ht.1 ht'.1, ← e1, ← e2, pow_lt_pow_iff_left₀ p1.le p2.le two_ne_zero]

end RH.ColourStack

#print axioms RH.ColourStack.share_analytic
#print axioms RH.ColourStack.cross
#print axioms RH.ColourStack.clock_rate
#print axioms RH.ColourStack.clock_strictAnti
#print axioms RH.ColourStack.clock_bijOn
#print axioms RH.ColourStack.colour_flow
#print axioms RH.ColourStack.rate_is_hand
#print axioms RH.ColourStack.colours_thaw
#print axioms RH.ColourStack.spin_is_colour
