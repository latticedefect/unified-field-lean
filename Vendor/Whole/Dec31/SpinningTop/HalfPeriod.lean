import Vendor.Whole.Dec31.SpinningTop.Flip
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One loop of the curve is one flip of the body

Tom, 2026-12-31: "The Dzhanibekov Effect", "this is deep chase".

* **`half_period`**: let `0 < a < b < c`. Every motion of the top that is not on the level of the middle axis has a time `T > 0` such that at every moment `t` the spin at `t + T` is the spin at `t` after a half-turn of the
  body: about the first axis if `off b > 0`, about the last if `off b < 0`. In both cases the spin about the middle axis is reversed, `y(t + T) = −y(t)`. That is the flip that Dzhanibekov saw, at every energy but one.
* **`point_returns`**: after `T` the point on the curve is back where it was. The body needs `2T` (`body_returns`). So a loop of the curve is a flip of the body, as a full turn is a change of sign for a spin.
* `Motion.unique`: a motion of the top is fixed by its spin at one moment.

**The argument.** On one side of the middle level the spin about an end axis, `x` say, never vanishes. Then `(y, z)` turns round the origin at the rate `ν x`, `ν² = (a − b)(a − c)/(bc)`, always in one direction, so there is a time when it has
turned by `π`; there `(y, z)` is reversed, `x` is the same by the energy, and uniqueness carries this to every moment.

**Triviality check.** Classical (Jacobi: `sn(u + 2K) = −sn u`). No elliptic function is used, so it does not rest on the curve; `point_returns` joins it to the curve.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open Filter Topology Real

variable {a b c : ℝ} {x y z x' y' z' : ℝ → ℝ}

namespace Motion

theorem cont (h : Motion a b c x y z) : Continuous x ∧ Continuous y ∧ Continuous z :=
  ⟨continuous_iff_continuousAt.2 fun t => (h.first t).continuousAt, continuous_iff_continuousAt.2 fun t => (h.second t).continuousAt,
    continuous_iff_continuousAt.2 fun t => (h.third t).continuousAt⟩

/-- The half-turn about the last axis. -/
theorem half_turn_last (h : Motion a b c x y z) : Motion a b c (fun t => -x t) (fun t => -y t) z := h.cycle.cycle.half_turn.cycle

/-- **A motion is fixed by its spin at one moment.** -/
theorem unique (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : Motion a b c x y z) (h' : Motion a b c x' y' z') {t₀ : ℝ} (e : (x t₀, y t₀, z t₀) = (x' t₀, y' t₀, z' t₀)) (t : ℝ) :
    (x t, y t, z t) = (x' t, y' t, z' t) := by
  set E := en a b c (x t₀) (y t₀) (z t₀) with hE
  have hE' : en a b c (x' t₀) (y' t₀) (z' t₀) = E := by
    simp only [Prod.mk.injEq] at e; rw [hE, e.1, e.2.1, e.2.2]
  set R := √(E / a) + √(E / b) + √(E / c) with hR
  have r1 := Real.sqrt_nonneg (E / a)
  have r2 := Real.sqrt_nonneg (E / b)
  have r3 := Real.sqrt_nonneg (E / c)
  have inBall : ∀ {p q r : ℝ}, en a b c p q r = E → (p, q, r) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R := fun {p q r} he => by
    have b1 : 0 ≤ a * p ^ 2 := by positivity
    have b2 : 0 ≤ b * q ^ 2 := by positivity
    have b3 : 0 ≤ c * r ^ 2 := by positivity
    unfold en at he
    have c1 : |p| ≤ √(E / a) := Real.abs_le_sqrt (by rw [le_div_iff₀ ha]; linarith)
    have c2 : |q| ≤ √(E / b) := Real.abs_le_sqrt (by rw [le_div_iff₀ hb]; linarith)
    have c3 : |r| ≤ √(E / c) := Real.abs_le_sqrt (by rw [le_div_iff₀ hc]; linarith)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, sup_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsm : ContDiff ℝ 1 (euler a b c) := by unfold euler; fun_prop
  obtain ⟨K, hK⟩ := hsm.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall (0 : ℝ × ℝ × ℝ) R) (isCompact_closedBall _ _)
  have := ODE_solution_unique_univ (v := fun _ => euler a b c) (s := fun _ => Metric.closedBall (0 : ℝ × ℝ × ℝ) R) (fun _ => hK)
    (fun t => ⟨motion_iff.1 h t, inBall (h.en_const ha.ne' hb.ne' hc.ne' t t₀)⟩) (fun t => ⟨motion_iff.1 h' t, inBall ((h'.en_const ha.ne' hb.ne' hc.ne' t t₀).trans hE')⟩) e
  exact congrFun this t

/-- The turn of the other two spins, when the spin about the first axis stays above `m > 0`. -/
theorem turn_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hside : 0 < (a - b) * (a - c)) (h : Motion a b c x y z) {m : ℝ} (hm : 0 < m) (hx : ∀ t, m ≤ x t) :
    ∃ T > 0, ∀ t, x (t + T) = x t ∧ y (t + T) = -y t ∧ z (t + T) = -z t := by
  obtain ⟨cx, cy, cz⟩ := h.cont
  set ν := √((a - b) * (a - c) / (b * c)) with hν
  have ν0 : 0 < ν := Real.sqrt_pos.2 (by positivity)
  have ν2 : ν ^ 2 = (a - b) * (a - c) / (b * c) := Real.sq_sqrt (by positivity)
  have hk : (c - a) / b * ((a - b) / c) = -ν ^ 2 := by rw [ν2]; field_simp; ring
  set k₁ := (c - a) / b with hk₁
  set k₂ := (a - b) / c with hk₂
  -- the angle
  let θ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ν * x s
  have dθ : ∀ t, HasDerivAt θ (ν * x t) t := fun t => ((continuous_const.mul cx).integral_hasStrictDerivAt 0 t).hasDerivAt
  have θ0 : θ 0 = 0 := intervalIntegral.integral_same
  have dU : ∀ t, HasDerivAt (fun t => y t * cos (θ t) - k₁ / ν * (z t * sin (θ t))) 0 t := fun t => by
    refine (((h.second t).fun_mul (dθ t).cos).fun_sub (((h.third t).fun_mul (dθ t).sin).const_mul (k₁ / ν))).congr_deriv ?_
    have : k₁ / ν * k₂ = -ν := by rw [div_mul_eq_mul_div, hk]; field_simp
    linear_combination (-(x t * y t * sin (θ t))) * this + (-(z t * cos (θ t) * x t)) * (div_mul_cancel₀ k₁ ν0.ne')
  have dW : ∀ t, HasDerivAt (fun t => z t * cos (θ t) - k₂ / ν * (y t * sin (θ t))) 0 t := fun t => by
    refine (((h.third t).fun_mul (dθ t).cos).fun_sub (((h.second t).fun_mul (dθ t).sin).const_mul (k₂ / ν))).congr_deriv ?_
    have : k₂ / ν * k₁ = -ν := by rw [div_mul_eq_mul_div, mul_comm k₂, hk]; field_simp
    linear_combination (-(x t * z t * sin (θ t))) * this + (-(y t * cos (θ t) * x t)) * (div_mul_cancel₀ k₂ ν0.ne')
  -- a time when the angle is `π`
  have grow : ∀ t, 0 ≤ t → ν * m * t ≤ θ t := fun t ht => by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht ((continuous_const (y := ν * m)).intervalIntegrable 0 t) ((continuous_const.mul cx).intervalIntegrable 0 t)
      (fun s _ => mul_le_mul_of_nonneg_left (hx s) ν0.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at this
    exact this
  have hL : 0 ≤ π / (ν * m) := by positivity
  have cθ : Continuous θ := continuous_iff_continuousAt.2 fun t => (dθ t).continuousAt
  obtain ⟨T, hT, eT⟩ := intermediate_value_Icc hL cθ.continuousOn (show π ∈ Set.Icc (θ 0) (θ (π / (ν * m))) from
    ⟨by rw [θ0]; exact pi_pos.le, by have := grow _ hL; rwa [mul_div_cancel₀ _ (by positivity : ν * m ≠ 0)] at this⟩)
  have T0 : 0 < T := lt_of_le_of_ne hT.1 fun e => by rw [← e, θ0] at eT; exact pi_pos.ne eT
  have yT : y T = -y 0 := by
    have := is_const_of_deriv_eq_zero (fun t => (dU t).differentiableAt) (fun t => (dU t).deriv) T 0
    simp only [eT, θ0, cos_pi, sin_pi, cos_zero, sin_zero] at this; linarith
  have zT : z T = -z 0 := by
    have := is_const_of_deriv_eq_zero (fun t => (dW t).differentiableAt) (fun t => (dW t).deriv) T 0
    simp only [eT, θ0, cos_pi, sin_pi, cos_zero, sin_zero] at this; linarith
  have xT : x T = x 0 := by
    have := h.en_const ha.ne' hb.ne' hc.ne' T 0
    rw [en, en, yT, zT] at this
    have e2 : x T ^ 2 = x 0 ^ 2 := mul_left_cancel₀ ha.ne' (by linear_combination this)
    exact (pow_left_inj₀ (hm.le.trans (hx T)) (hm.le.trans (hx 0)) two_ne_zero).1 e2
  refine ⟨T, T0, fun t => ?_⟩
  have := (h.later T).unique ha hb hc h.half_turn (t₀ := 0) (by simp only [zero_add, xT, yT, zT]) t
  simpa using this

/-- The same when only the square of the spin about the first axis is known to stay above a positive number. -/
theorem turn (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hside : 0 < (a - b) * (a - c)) (h : Motion a b c x y z) {m : ℝ} (hm : 0 < m) (hx : ∀ t, m ≤ x t ^ 2) :
    ∃ T > 0, ∀ t, x (t + T) = x t ∧ y (t + T) = -y t ∧ z (t + T) = -z t := by
  have big : ∀ t, √m ≤ |x t| := fun t => by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hx t)
  have hm' : 0 < √m := Real.sqrt_pos.2 hm
  have ne : ∀ t, x t ≠ 0 := fun t e => by have := big t; rw [e, abs_zero] at this; linarith
  have same : ∀ s t, x s < 0 → 0 < x t → False := fun s t h1 h2 => by
    obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (a := s) (b := t) (f := x) h.cont.1.continuousOn (show (0 : ℝ) ∈ Set.uIcc (x s) (x t) from Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩))
    exact ne r hr
  rcases lt_or_gt_of_ne (ne 0) with h0 | h0
  · have neg : ∀ t, x t < 0 := fun t => lt_of_le_of_ne (not_lt.1 fun h1 => same 0 t h0 h1) (ne t)
    obtain ⟨T, hT, e⟩ := h.half_turn_last.turn_pos ha hb hc hside hm' fun t => by have := big t; rwa [abs_of_neg (neg t)] at this
    refine ⟨T, hT, fun t => ?_⟩
    obtain ⟨e1, e2, e3⟩ := e t
    exact ⟨neg_injective e1, neg_injective e2, e3⟩
  · have pos : ∀ t, 0 < x t := fun t => lt_of_le_of_ne (not_lt.1 fun h1 => same t 0 h1 h0) (ne t).symm
    exact h.turn_pos ha hb hc hside hm' fun t => by have := big t; rwa [abs_of_pos (pos t)] at this

end Motion

/-- **The flip at every energy.** Let `0 < a < b < c`. On either side of the level of the middle axis there is a time `T > 0` after which, at every moment, the body has made a half-turn: the spin about the middle axis is reversed, and with it
the spin about one end axis. -/
theorem half_period (ha : 0 < a) (hab : a < b) (hbc : b < c) (h : Motion a b c x y z) :
    (0 < off a b c (x 0) (y 0) (z 0) b → ∃ T > 0, ∀ t, x (t + T) = x t ∧ y (t + T) = -y t ∧ z (t + T) = -z t) ∧
      (off a b c (x 0) (y 0) (z 0) b < 0 → ∃ T > 0, ∀ t, x (t + T) = -x t ∧ y (t + T) = -y t ∧ z (t + T) = z t) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h1 := sub_pos.2 hab
  have h2 := sub_pos.2 hbc
  have h3 := sub_pos.2 (hab.trans hbc)
  have e : ∀ t, a * (b - a) * x t ^ 2 - c * (c - b) * z t ^ 2 = off a b c (x 0) (y 0) (z 0) b := fun t => by
    rw [off, ← h.en_const ha.ne' hb.ne' hc.ne' t 0, ← h.mo_const ha.ne' hb.ne' hc.ne' t 0, en, mo]; ring
  constructor
  · intro hD
    refine h.turn ha hb hc (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (m := off a b c (x 0) (y 0) (z 0) b / (a * (b - a))) (by positivity) fun t => ?_
    have := e t
    have h4 : 0 ≤ c * (c - b) * z t ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]; linarith
  · intro hD
    obtain ⟨T, hT, k⟩ := h.cycle.cycle.turn hc ha hb (mul_pos h3 h2) (m := -off a b c (x 0) (y 0) (z 0) b / (c * (c - b))) (div_pos (neg_pos.2 hD) (by positivity)) fun t => by
      have := e t
      have h4 : 0 ≤ a * (b - a) * x t ^ 2 := by positivity
      rw [div_le_iff₀ (by positivity)]; linarith
    exact ⟨T, hT, fun t => ⟨(k t).2.1, (k t).2.2, (k t).1⟩⟩

/-- **After one flip the point on the curve is back.** Off the level of the middle axis there is a `T > 0` with `y(t + T) = −y(t)` at every moment, and both coordinates on the curve are the same at `t + T` as at `t`. -/
theorem point_returns (ha : 0 < a) (hab : a < b) (hbc : b < c) (h : Motion a b c x y z) (hD : off a b c (x 0) (y 0) (z 0) b ≠ 0) :
    ∃ T > 0, ∀ t, y (t + T) = -y t ∧ ptX a b c (x (t + T)) (y (t + T)) (z (t + T)) = ptX a b c (x t) (y t) (z t) ∧ ptY a b c (x (t + T)) (y (t + T)) (z (t + T)) = ptY a b c (x t) (y t) (z t) := by
  rcases lt_or_gt_of_ne hD with hD | hD
  · obtain ⟨T, hT, k⟩ := (half_period ha hab hbc h).2 hD
    refine ⟨T, hT, fun t => ?_⟩
    obtain ⟨e1, e2, e3⟩ := k t
    rw [e1, e2, e3]
    exact ⟨rfl, (half_turn_same_point a b c (x t) (y t) (z t)).2.2⟩
  · obtain ⟨T, hT, k⟩ := (half_period ha hab hbc h).1 hD
    refine ⟨T, hT, fun t => ?_⟩
    obtain ⟨e1, e2, e3⟩ := k t
    rw [e1, e2, e3]
    exact ⟨rfl, (half_turn_same_point a b c (x t) (y t) (z t)).1⟩

/-- **The body needs two loops.** After `2T` the whole spin is back. -/
theorem body_returns (ha : 0 < a) (hab : a < b) (hbc : b < c) (h : Motion a b c x y z) (hD : off a b c (x 0) (y 0) (z 0) b ≠ 0) :
    ∃ T > 0, ∀ t, y (t + T) = -y t ∧ (x (t + 2 * T), y (t + 2 * T), z (t + 2 * T)) = (x t, y t, z t) := by
  rcases lt_or_gt_of_ne hD with hD | hD
  · obtain ⟨T, hT, k⟩ := (half_period ha hab hbc h).2 hD
    refine ⟨T, hT, fun t => ⟨(k t).2.1, ?_⟩⟩
    rw [show t + 2 * T = t + T + T by ring, (k (t + T)).1, (k (t + T)).2.1, (k (t + T)).2.2, (k t).1, (k t).2.1, (k t).2.2, neg_neg, neg_neg]
  · obtain ⟨T, hT, k⟩ := (half_period ha hab hbc h).1 hD
    refine ⟨T, hT, fun t => ⟨(k t).2.1, ?_⟩⟩
    rw [show t + 2 * T = t + T + T by ring, (k (t + T)).1, (k (t + T)).2.1, (k (t + T)).2.2, (k t).1, (k t).2.1, (k t).2.2, neg_neg, neg_neg]

end RH.SpinningTop
