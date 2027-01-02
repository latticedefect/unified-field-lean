import Vendor.Whole.Jan01.MatterFlow.Race

/-!
# For every shape exactly one strength of the field ends on the line

Tom, 2027-01-01: "Chase it" (whether only one field strength ends on the line for each shape). `EveryShape.lean` has one such field for any three sides. Here it is the only one, and it divides the others.

* **`critical_field`**: for any three sides and any `q > 0` there is one number `f > 0` such that every flow from these sides ends round when the field is weaker than `f`, on the line when it is `f`, and crushed when it is stronger.
* **`one_field`**: two flows from the same three sides that both stay in the window for ever have the same strength of field.

**How.** Two such flows from one shape are compared at equal values of a quantity that only grows along each of them, not at equal times. If `Y + W ≥ X` the quantity is `X`-free, `−log (Y/W)`: the window depends on it alone, and the ratio of the two strengths can only grow (`same_shape`). If `Y + W < X` it is `log (YW/X²)`, until the two shapes agree again, when `Y + W ≥ X` (`long_side`). But in the window for ever both strengths tend to the square of the side along the field, so their ratio tends to `1`.

**Triviality check.** It is a comparison of two solutions, and the work is to find the clock and the weight in which the comparison is monotone: each of the three steps is then one polynomial identity (`half_step`, `zero_step`, `two_step`). For two equal sides across it is `qf² = X` (`on_the_line`).

**Not here.** The value of `f` for three different sides. Fields along more than one side; a fluid beside the field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open Filter Topology Set
open RH.GravityLaw.BianchiNine RH.HalphenFlow
open Real (exp log)

/-! ## 1. A flow that stays in the window -/

/-- A flow on the squares `X`, `Y > W` of the sides and the strength `s = qφ²` that stays in the window for ever. -/
structure Inside (X Y W s : ℝ → ℝ) : Prop where
  Xp : ∀ t, 0 < X t
  Yp : ∀ t, 0 < Y t
  Wp : ∀ t, 0 < W t
  dX : ∀ t ≥ 0, HasDerivAt X (X t * ((Y t - W t) ^ 2 - X t ^ 2 - X t * s t)) t
  dY : ∀ t ≥ 0, HasDerivAt Y (Y t * ((W t - X t) ^ 2 - Y t ^ 2 + X t * s t)) t
  dW : ∀ t ≥ 0, HasDerivAt W (W t * ((X t - Y t) ^ 2 - W t ^ 2 + X t * s t)) t
  dS : ∀ t ≥ 0, HasDerivAt s (-(2 * X t ^ 2 * s t)) t
  lt : ∀ t ≥ 0, W t < Y t
  lo : ∀ t ≥ 0, X t ≤ s t
  hi : ∀ t ≥ 0, 4 * (Y t * W t) * s t ≤ X t * (Y t + W t) ^ 2
  two : Tendsto (fun t => Y t / X t) atTop (𝓝 2)
  one : Tendsto (fun t => Y t / W t) atTop (𝓝 1)

/-- The sign behind `Inside.turns`. -/
theorem turn_up {x v d : ℝ} (hx : 0 < x) (hv : 0 < v) (hd : 0 < d) (hdv : d < v) (h1 : 4 * x ^ 2 - x * v ≤ d ^ 2) :
    0 < -d ^ 4 + 2 * d ^ 2 * (2 * v ^ 2 - x * v - 2 * x ^ 2) + x ^ 2 * (v - 2 * x) * (v - 4 * x) := by
  have hS : d ^ 2 < v ^ 2 := pow_lt_pow_left₀ hdv hd.le two_ne_zero
  have hS0 : 0 < d ^ 2 := pow_pos hd 2
  have hv1 : 3 / 2 * x < v := by
    by_contra h2
    have h2 := not_lt.1 h2
    have h3 : v ^ 2 ≤ (3 / 2 * x) ^ 2 := pow_le_pow_left₀ hv.le h2 2
    have h4 := mul_le_mul_of_nonneg_left h2 hx.le
    have h5 := pow_pos hx 2
    nlinarith
  have hQ : 0 < 3 * v ^ 2 - 2 * x * v - 4 * x ^ 2 := by
    rcases le_total v (8 / 5 * x) with h2 | h2
    · have h4 := mul_le_mul_of_nonneg_left h2 hx.le
      have h5 := pow_pos hx 2
      nlinarith
    · have h5 := pow_pos hx 2
      have h6 : 0 ≤ (v - 8 / 5 * x) * (3 * v + 14 / 5 * x) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  have e : -d ^ 4 + 2 * d ^ 2 * (2 * v ^ 2 - x * v - 2 * x ^ 2) + x ^ 2 * (v - 2 * x) * (v - 4 * x) = d ^ 2 * (v ^ 2 - d ^ 2) + d ^ 2 * (3 * v ^ 2 - 2 * x * v - 4 * x ^ 2) + x ^ 2 * ((v - 2 * x) * (v - 4 * x)) := by ring
  rw [e]
  have p1 : 0 < d ^ 2 * (v ^ 2 - d ^ 2) := mul_pos hS0 (by linarith)
  have p2 : 0 < d ^ 2 * (3 * v ^ 2 - 2 * x * v - 4 * x ^ 2) := mul_pos hS0 hQ
  rcases le_total v (2 * x) with h2 | h2
  · have : 0 ≤ x ^ 2 * ((v - 2 * x) * (v - 4 * x)) := mul_nonneg (sq_nonneg _) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    linarith
  rcases le_total (4 * x) v with h3 | h3
  · have : 0 ≤ x ^ 2 * ((v - 2 * x) * (v - 4 * x)) := mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    linarith
  · have q1 : 4 * x ^ 2 ≤ 3 * v ^ 2 - 2 * x * v - 4 * x ^ 2 := by
      have : 0 ≤ (v - 2 * x) * (3 * v + 4 * x) := mul_nonneg (by linarith) (by linarith)
      linarith
    have q2 : 0 ≤ x * (4 * x - v) := mul_nonneg hx.le (by linarith)
    have q3 : x * (4 * x - v) * (4 * x ^ 2) ≤ d ^ 2 * (3 * v ^ 2 - 2 * x * v - 4 * x ^ 2) := mul_le_mul (by linarith) q1 (by positivity) hS0.le
    have q4 : 0 ≤ x ^ 2 * (4 * x - v) * (4 * x - (v - 2 * x)) := mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
    linarith

namespace Inside
variable {X Y W s : ℝ → ℝ} (h : Inside X Y W s)
include h

theorem sp {t : ℝ} (ht : 0 ≤ t) : 0 < s t := (h.Xp t).trans_le (h.lo t ht)

theorem shift {T : ℝ} (hT : 0 ≤ T) : Inside (fun t => X (T + t)) (fun t => Y (T + t)) (fun t => W (T + t)) fun t => s (T + t) where
  Xp t := h.Xp _
  Yp t := h.Yp _
  Wp t := h.Wp _
  dX t ht := HasDerivAt.comp_const_add T t (h.dX (T + t) (add_nonneg hT ht))
  dY t ht := HasDerivAt.comp_const_add T t (h.dY (T + t) (add_nonneg hT ht))
  dW t ht := HasDerivAt.comp_const_add T t (h.dW (T + t) (add_nonneg hT ht))
  dS t ht := HasDerivAt.comp_const_add T t (h.dS (T + t) (add_nonneg hT ht))
  lt t ht := h.lt _ (add_nonneg hT ht)
  lo t ht := h.lo _ (add_nonneg hT ht)
  hi t ht := h.hi _ (add_nonneg hT ht)
  two := h.two.comp (tendsto_atTop_add_const_left atTop T tendsto_id)
  one := h.one.comp (tendsto_atTop_add_const_left atTop T tendsto_id)

theorem cX : ContinuousOn X (Ici 0) := fun t ht => (h.dX t ht).continuousAt.continuousWithinAt
theorem cY : ContinuousOn Y (Ici 0) := fun t ht => (h.dY t ht).continuousAt.continuousWithinAt
theorem cW : ContinuousOn W (Ici 0) := fun t ht => (h.dW t ht).continuousAt.continuousWithinAt
theorem cS : ContinuousOn s (Ici 0) := fun t ht => (h.dS t ht).continuousAt.continuousWithinAt

/-- Once `Y + W ≥ X`, from then on `Y + W > X`. -/
theorem wide {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (h0 : X u ≤ Y u + W u) : X t < Y t + W t := by
  have cX := h.cX; have cY := h.cY; have cW := h.cW; have cS := h.cS
  have h1 := rises (m := fun t => Y t + W t - X t) (q := fun t => 4 * (Y t * W t) + X t * s t - (X t + Y t + W t) ^ 2) (c := fun t => 4 * (X t * Y t * W t) + 2 * (X t ^ 2 * s t))
    (fun t ht => (((h.dY t ht).fun_add (h.dW t ht)).fun_sub (h.dX t ht)).congr_deriv (by ring)) (by fun_prop) (fun t ht => by
      have := h.Xp t; have := h.Yp t; have := h.Wp t; have := h.sp ht
      positivity) hu hut (by show 0 ≤ Y u + W u - X u; linarith)
  have h2 : 0 < Y t + W t - X t := h1
  linarith

/-- Once `W ≥ X`, from then on `W > X`. -/
theorem past {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (h0 : X u ≤ W u) : X t < W t := by
  have cX := h.cX; have cY := h.cY; have cW := h.cW; have cS := h.cS
  have h1 := rises (m := fun t => W t - X t) (q := fun t => X t * s t + Y t ^ 2 - (X t + W t) ^ 2) (c := fun t => 2 * (X t ^ 2 * s t))
    (fun t ht => ((h.dW t ht).fun_sub (h.dX t ht)).congr_deriv (by ring)) (by fun_prop) (fun t ht => by
      have := h.Xp t; have := h.sp ht
      positivity) hu hut (by show 0 ≤ W u - X u; linarith)
  have h2 : 0 < W t - X t := h1
  linarith

theorem dL {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => log (Y t) - log (W t)) (-(2 * ((Y t - W t) * (Y t + W t - X t)))) t :=
  (((h.dY t ht).log (h.Yp t).ne').fun_sub ((h.dW t ht).log (h.Wp t).ne')).congr_deriv (by
    rw [mul_div_cancel_left₀ _ (h.Yp t).ne', mul_div_cancel_left₀ _ (h.Wp t).ne']; ring)

theorem dP {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => log (Y t) + log (W t) - 2 * log (X t)) (2 * (2 * X t ^ 2 + 2 * (X t * s t) - X t * (Y t + W t) - (Y t - W t) ^ 2)) t :=
  ((((h.dY t ht).log (h.Yp t).ne').fun_add ((h.dW t ht).log (h.Wp t).ne')).fun_sub (((h.dX t ht).log (h.Xp t).ne').const_mul 2)).congr_deriv (by
    rw [mul_div_cancel_left₀ _ (h.Yp t).ne', mul_div_cancel_left₀ _ (h.Wp t).ne', mul_div_cancel_left₀ _ (h.Xp t).ne']; ring)

theorem dV {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => log (s t) - log (X t)) (X t * s t - X t ^ 2 - (Y t - W t) ^ 2) t :=
  (((h.dS t ht).log (h.sp ht).ne').fun_sub ((h.dX t ht).log (h.Xp t).ne')).congr_deriv (by
    have := (h.sp ht).ne'
    rw [mul_div_cancel_left₀ _ (h.Xp t).ne']; field_simp; ring)

/-- The rate of the weighted strength `log (s/X) + ½ log ((Y + W)/X)`. -/
theorem dT {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => log (s t) - log (X t) + 1 / 2 * (log (Y t + W t) - log (X t)))
    (2 * X t ^ 2 + 2 * (X t * s t) - X t * (Y t + W t) - (Y t - W t) ^ 2 - (2 * X t ^ 2 + (Y t - W t) ^ 2 - X t * (Y t + W t) + 2 * (X t * (Y t * W t)) / (Y t + W t))) t := by
  have hV : Y t + W t ≠ 0 := (add_pos (h.Yp t) (h.Wp t)).ne'
  refine ((h.dV ht).fun_add (((((h.dY t ht).fun_add (h.dW t ht)).log hV).fun_sub ((h.dX t ht).log (h.Xp t).ne')).const_mul (1 / 2))).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ (h.Xp t).ne']; field_simp; ring

theorem L_zero : Tendsto (fun t => log (Y t) - log (W t)) atTop (𝓝 0) := by
  have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp h.one
  rw [Real.log_one] at h1
  exact h1.congr fun t => Real.log_div (h.Yp t).ne' (h.Wp t).ne'

theorem P_four : Tendsto (fun t => log (Y t) + log (W t) - 2 * log (X t)) atTop (𝓝 (log 4)) := by
  have h1 := (h.two.pow 2).div h.one one_ne_zero
  have h2 := (Real.continuousAt_log (show (2 : ℝ) ^ 2 / 1 ≠ 0 by norm_num)).tendsto.comp h1
  rw [show (2 : ℝ) ^ 2 / 1 = 4 by norm_num] at h2
  refine h2.congr fun t => ?_
  have hx := (h.Xp t).ne'
  have hy := (h.Yp t).ne'
  have hw := (h.Wp t).ne'
  simp only [Function.comp, Pi.div_apply]
  rw [Real.log_div (pow_ne_zero 2 (div_ne_zero hy hx)) (div_ne_zero hy hw), Real.log_pow, Real.log_div hy hx, Real.log_div hy hw]
  push_cast; ring

theorem V_zero : Tendsto (fun t => log (s t) - log (X t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => (Y t / W t + 1) ^ 2 / (4 * (Y t / W t))) atTop (𝓝 1) := by
    have h2 := ((h.one.add_const 1).pow 2).div (h.one.const_mul 4) (by norm_num)
    rw [show ((1 : ℝ) + 1) ^ 2 / (4 * 1) = 1 by norm_num] at h2
    exact h2
  have h3 : Tendsto (fun t => s t / X t) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht using (one_le_div (h.Xp t)).2 (h.lo t ht)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have hx := h.Xp t
      have hy := h.Yp t
      have hw := h.Wp t
      have e : (Y t / W t + 1) ^ 2 / (4 * (Y t / W t)) = (Y t + W t) ^ 2 / (4 * (Y t * W t)) := by field_simp
      rw [e, div_le_div_iff₀ hx (by positivity)]
      linarith [h.hi t ht]
  have h4 := (Real.continuousAt_log one_ne_zero).tendsto.comp h3
  rw [Real.log_one] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using Real.log_div (h.sp ht).ne' (h.Xp t).ne'

/-- From a start with `Y + W ≤ X`, for all time `(Y + W)² ≤ 4X(Y + W) + X(s − X)`. -/
theorem room (h0 : Y 0 + W 0 ≤ X 0) : ∀ t ≥ 0, 0 ≤ X t * s t - X t ^ 2 + 4 * (X t * (Y t + W t)) - (Y t + W t) ^ 2 := fun t ht => by
  have h1 := stays_below (f := fun t => -(X t * s t - X t ^ 2 + 4 * (X t * (Y t + W t)) - (Y t + W t) ^ 2)) (T := 0) (a := 0)
    (f' := fun t => -((X t * s t - X t ^ 2 + 4 * (X t * (Y t + W t)) - (Y t + W t) ^ 2) * (-2 * W t ^ 2 + 4 * W t * X t - 8 * W t * Y t - 2 * X t ^ 2 + 4 * X t * Y t - X t * s t - 2 * Y t ^ 2) + 12 * (Y t + W t - X t) ^ 2 * (X t * (Y t + W t) - Y t * W t)))
    (fun t ht => ((((((h.dX t ht).fun_mul (h.dS t ht)).fun_sub ((h.dX t ht).fun_pow 2)).fun_add (((h.dX t ht).fun_mul ((h.dY t ht).fun_add (h.dW t ht))).const_mul 4)).fun_sub (((h.dY t ht).fun_add (h.dW t ht)).fun_pow 2)).fun_neg).congr_deriv (by push_cast; ring))
    (by
      have hx := h.Xp 0; have hy := h.Yp 0; have hw := h.Wp 0
      have h2 := mul_le_mul_of_nonneg_left (h.lo 0 le_rfl) hx.le
      have h3 : (Y 0 + W 0) ^ 2 ≤ X 0 * (Y 0 + W 0) := by rw [pow_two]; exact mul_le_mul_of_nonneg_right h0 (add_pos hy hw).le
      have h4 : 0 < X 0 * (Y 0 + W 0) := by positivity
      show -(X 0 * s 0 - X 0 ^ 2 + 4 * (X 0 * (Y 0 + W 0)) - (Y 0 + W 0) ^ 2) ≤ 0
      nlinarith)
    (fun t ht e => by
      have e' : X t * s t - X t ^ 2 + 4 * (X t * (Y t + W t)) - (Y t + W t) ^ 2 = 0 := neg_eq_zero.1 e
      show -(_ * _ + _) < 0
      rw [e', zero_mul, zero_add, neg_lt_zero]
      have hx := h.Xp t; have hy := h.Yp t; have hw := h.Wp t
      have hlt := h.lt t ht
      have hhi := h.hi t ht
      have hlo := mul_le_mul_of_nonneg_left (h.lo t ht) hx.le
      have hV : 4 * X t ≤ Y t + W t := by
        have h2 : 0 ≤ (Y t + W t) * (Y t + W t - 4 * X t) := by nlinarith
        have := nonneg_of_mul_nonneg_right h2 (add_pos hy hw)
        linarith
      have hd : 0 < (Y t - W t) ^ 2 := pow_pos (sub_pos.2 hlt) 2
      have hYW : Y t * W t < X t * (Y t + W t) := by
        rcases eq_or_lt_of_le hV with h2 | h2
        · have h3 : X t * (Y t + W t) = (Y t + W t) ^ 2 / 4 := by rw [← h2]; ring
          rw [h3]; nlinarith
        · by_contra h3
          have h3 := not_lt.1 h3
          have hs := h.sp ht
          have h5 : 4 * (X t * (Y t + W t)) * s t ≤ X t * (Y t + W t) ^ 2 := (mul_le_mul_of_nonneg_right (by linarith) hs.le).trans hhi
          have hp : 0 < X t * (Y t + W t) := by positivity
          have h6 : 4 * s t ≤ Y t + W t := by
            have h7 : X t * (Y t + W t) * (4 * s t) ≤ X t * (Y t + W t) * (Y t + W t) := by linarith
            exact le_of_mul_le_mul_left h7 hp
          have h8 := mul_le_mul_of_nonneg_left h6 hx.le
          have h9 : 0 < (Y t + W t - 4 * X t) * (4 * (Y t + W t) - X t) := mul_pos (by linarith) (by linarith)
          nlinarith
      have h7 : 0 < (Y t + W t - X t) ^ 2 := pow_pos (by linarith) 2
      have h8 : 0 < X t * (Y t + W t) - Y t * W t := by linarith
      positivity) t ht
  have h2 : -(X t * s t - X t ^ 2 + 4 * (X t * (Y t + W t)) - (Y t + W t) ^ 2) ≤ 0 := h1
  linarith

/-- **From a start with `Y + W ≤ X` the quantity `YW/X²` only grows.** -/
theorem turns (h0 : Y 0 + W 0 ≤ X 0) : ∀ t ≥ 0, 0 < 2 * X t ^ 2 + 2 * (X t * s t) - X t * (Y t + W t) - (Y t - W t) ^ 2 := by
  refine stays_pos (f := fun t => 2 * X t ^ 2 + 2 * (X t * s t) - X t * (Y t + W t) - (Y t - W t) ^ 2)
    (f' := fun t => (2 * X t ^ 2 + 2 * (X t * s t) - X t * (Y t + W t) - (Y t - W t) ^ 2) * (-W t ^ 2 / 2 - W t * X t / 2 + W t * Y t - 4 * X t ^ 2 - X t * Y t / 2 - X t * s t - Y t ^ 2 / 2) +
      1 / 2 * (-(Y t - W t) ^ 4 + 2 * (Y t - W t) ^ 2 * (2 * (Y t + W t) ^ 2 - X t * (Y t + W t) - 2 * X t ^ 2) + X t ^ 2 * (Y t + W t - 2 * X t) * (Y t + W t - 4 * X t)))
    (fun t ht => (((((h.dX t ht).fun_pow 2).const_mul 2).fun_add (((h.dX t ht).fun_mul (h.dS t ht)).const_mul 2)).fun_sub ((h.dX t ht).fun_mul ((h.dY t ht).fun_add (h.dW t ht)))).fun_sub (((h.dY t ht).fun_sub (h.dW t ht)).fun_pow 2) |>.congr_deriv (by push_cast; ring)) ?_ fun t ht e => ?_
  · have hx := h.Xp 0; have hy := h.Yp 0; have hw := h.Wp 0
    have h2 := mul_le_mul_of_nonneg_left (h.lo 0 le_rfl) hx.le
    have h3 := mul_le_mul_of_nonneg_left h0 hx.le
    have h4 : (Y 0 + W 0) ^ 2 ≤ X 0 ^ 2 := pow_le_pow_left₀ (add_pos hy hw).le h0 2
    have h5 := mul_pos hy hw
    have h6 := pow_pos hx 2
    show 0 < 2 * X 0 ^ 2 + 2 * (X 0 * s 0) - X 0 * (Y 0 + W 0) - (Y 0 - W 0) ^ 2
    nlinarith
  · have e' : 2 * X t ^ 2 + 2 * (X t * s t) - X t * (Y t + W t) - (Y t - W t) ^ 2 = 0 := e
    show 0 < _ * _ + _
    rw [e', zero_mul, zero_add]
    have hx := h.Xp t; have hy := h.Yp t; have hw := h.Wp t
    have hlo := mul_le_mul_of_nonneg_left (h.lo t ht) hx.le
    have h2 := turn_up hx (add_pos hy hw) (sub_pos.2 (h.lt t ht)) (by linarith) (by nlinarith)
    linarith

end Inside

/-! ## 2. The flow read off its own clock -/

theorem turn_eq {X Y W s : ℝ} (hX : X ≠ 0) : turn (Y / X) (W / X) (s / X) = (2 * X ^ 2 + 2 * (X * s) - X * (Y + W) - (Y - W) ^ 2) / X ^ 2 := by unfold turn; field_simp

theorem fall_eq {X Y W : ℝ} (hX : X ≠ 0) : fall (Y / X) (W / X) = (Y - W) * (Y + W - X) / X ^ 2 := by unfold fall; field_simp

theorem quot {G J x : ℝ} (hx : x ≠ 0) : 2 * G * (2 * J)⁻¹ = G / x ^ 2 / (J / x ^ 2) := by
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hx), ← div_eq_mul_inv, mul_div_mul_left _ _ two_ne_zero]

theorem quot' {G J x : ℝ} (hx : x ≠ 0) : G * (2 * J)⁻¹ = G / x ^ 2 / (2 * (J / x ^ 2)) := by
  rw [← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 hx), div_eq_mul_inv]

/-- A flow in the window read off `x = −log (Y/W)`, which grows to `0` when `Y + W ≥ X`. `a = Y/X`, `b = W/X`, `r = s/X`. -/
structure Falling (x₀ : ℝ) (a b r : ℝ → ℝ) : Prop where
  ca : ∀ x < 0, ContinuousAt a x
  cb : ∀ x < 0, ContinuousAt b x
  cr : ∀ x < 0, ContinuousAt r x
  ap : ∀ x, 0 < a x
  bp : ∀ x, 0 < b x
  rp : ∀ x, 0 < r x
  rate : ∀ x ∈ Ico x₀ 0, a x = exp (-x) * b x
  one_le : ∀ x ∈ Ico x₀ 0, 1 ≤ r x
  win : ∀ x ∈ Ico x₀ 0, 4 * (a x * b x) * r x ≤ (a x + b x) ^ 2
  wide : ∀ x ∈ Ioo x₀ 0, 1 < a x + b x
  dp : ∀ x ∈ Ioo x₀ 0, HasDerivAt (fun x => log (a x) + log (b x)) (turn (a x) (b x) (r x) / fall (a x) (b x)) x
  dr : ∀ x ∈ Ioo x₀ 0, HasDerivAt (fun x => log (r x)) ((r x - 1 - (a x - b x) ^ 2) / (2 * fall (a x) (b x))) x
  past : ∀ x ∈ Ico x₀ 0, ∀ y, x < y → y < 0 → 1 ≤ b x → 1 < b y
  lim : Tendsto (fun x => log (r x)) (𝓝[<] 0) (𝓝 0)

theorem Inside.falling {X Y W s : ℝ → ℝ} (h : Inside X Y W s) (k0 : X 0 ≤ Y 0 + W 0) {x₀ : ℝ} (hx : x₀ = -(log (Y 0 / X 0) - log (W 0 / X 0))) :
    x₀ < 0 ∧ ∃ a b r : ℝ → ℝ, a x₀ = Y 0 / X 0 ∧ b x₀ = W 0 / X 0 ∧ r x₀ = s 0 / X 0 ∧ Falling x₀ a b r := by
  have e0 : -(log (Y 0) - log (W 0)) = x₀ := by rw [hx, Real.log_div (h.Yp 0).ne' (h.Xp 0).ne', Real.log_div (h.Wp 0).ne' (h.Xp 0).ne']; ring
  have key := reclock (θ := fun t => -(log (Y t) - log (W t))) (θ' := fun t => 2 * ((Y t - W t) * (Y t + W t - X t))) (Θ := 0) (fun t ht => (h.dL ht).fun_neg.congr_deriv (by ring))
    (fun t ht => by
      have h1 := h.wide le_rfl ht k0
      have h2 := h.lt t (le_of_lt ht)
      have h3 : 0 < (Y t - W t) * (Y t + W t - X t) := mul_pos (by linarith) (by linarith)
      linarith) (by simpa using h.L_zero.neg)
  simp only [e0] at key
  obtain ⟨hx0, τ, τ0, t1, t2, t3, t4, t5⟩ := key
  set T : ℝ → ℝ := fun x => max (τ x) 0 with hT
  have Tn : ∀ x, 0 ≤ T x := fun x => le_max_right _ _
  have Te : ∀ x ∈ Ico x₀ 0, T x = τ x := fun x hx => max_eq_left (t1 x hx).1
  have T0 : T x₀ = 0 := by rw [Te x₀ ⟨le_rfl, hx0⟩, τ0]
  have cT : ∀ x < 0, ContinuousAt T x := fun x hx => (t2 x hx).max continuousAt_const
  have cmp : ∀ {g : ℝ → ℝ}, (∀ t ≥ 0, ContinuousAt g t) → ∀ x < 0, ContinuousAt (fun x => g (T x)) x := fun {g} hg x hx => ContinuousAt.comp (g := g) (f := T) (hg _ (Tn x)) (cT x hx)
  have cX := cmp fun t ht => (h.dX t ht).continuousAt
  have cY := cmp fun t ht => (h.dY t ht).continuousAt
  have cW := cmp fun t ht => (h.dW t ht).continuousAt
  have cS := cmp fun t ht => (h.dS t ht).continuousAt
  have hsub : ∀ x ∈ Ioo x₀ 0, x ∈ Ico x₀ 0 := fun x hx => ⟨hx.1.le, hx.2⟩
  have dT : ∀ x ∈ Ioo x₀ 0, HasDerivAt T (2 * ((Y (T x) - W (T x)) * (Y (T x) + W (T x) - X (T x))))⁻¹ x := fun x hx => by
    rw [Te x (hsub x hx)]
    exact (t4 x hx).2.congr_of_eventuallyEq (by filter_upwards [(t2 x hx.2).eventually (lt_mem_nhds (t4 x hx).1)] with y hy using max_eq_left hy.le)
  have hX : ∀ x, X (T x) ≠ 0 := fun x => (h.Xp _).ne'
  refine ⟨hx0, fun x => Y (T x) / X (T x), fun x => W (T x) / X (T x), fun x => s (T x) / X (T x), by simp only [T0], by simp only [T0], by simp only [T0], ?_⟩
  exact {
    ca := fun x hx => (cY x hx).div (cX x hx) (hX x)
    cb := fun x hx => (cW x hx).div (cX x hx) (hX x)
    cr := fun x hx => (cS x hx).div (cX x hx) (hX x)
    ap := fun x => div_pos (h.Yp _) (h.Xp _)
    bp := fun x => div_pos (h.Wp _) (h.Xp _)
    rp := fun x => div_pos (h.sp (Tn x)) (h.Xp _)
    rate := fun x hx => by
      have h1 : -(log (Y (τ x)) - log (W (τ x))) = x := (t1 x hx).2
      have h2 : exp (-x) = Y (T x) / W (T x) := by
        rw [Te x hx, show -x = log (Y (τ x)) - log (W (τ x)) by linarith, Real.exp_sub, Real.exp_log (h.Yp _), Real.exp_log (h.Wp _)]
      have h3 := (h.Wp (T x)).ne'
      have h4 := hX x
      show Y (T x) / X (T x) = exp (-x) * (W (T x) / X (T x))
      rw [h2]; field_simp
    one_le := fun x hx => (one_le_div (h.Xp _)).2 (h.lo _ (Tn x))
    win := fun x hx => by
      have h1 := h.hi _ (Tn x)
      have h2 := h.Xp (T x)
      have e1 : 4 * (Y (T x) / X (T x) * (W (T x) / X (T x))) * (s (T x) / X (T x)) = 4 * (Y (T x) * W (T x)) * s (T x) / X (T x) ^ 3 := by field_simp
      have e2 : (Y (T x) / X (T x) + W (T x) / X (T x)) ^ 2 = X (T x) * (Y (T x) + W (T x)) ^ 2 / X (T x) ^ 3 := by field_simp
      show 4 * (Y (T x) / X (T x) * (W (T x) / X (T x))) * (s (T x) / X (T x)) ≤ (Y (T x) / X (T x) + W (T x) / X (T x)) ^ 2
      rw [e1, e2]; exact div_le_div_of_nonneg_right h1 (pow_pos h2 3).le
    wide := fun x hx => by
      have h1 := h.wide le_rfl (t4 x hx).1 k0
      rw [← Te x (hsub x hx)] at h1
      show 1 < Y (T x) / X (T x) + W (T x) / X (T x)
      rw [← add_div, one_lt_div (h.Xp _)]; exact h1
    dp := fun x hx => by
      have h1 := (h.dP (Tn x)).comp x (dT x hx)
      have fe : (fun x => log (Y (T x) / X (T x)) + log (W (T x) / X (T x))) = (fun t => log (Y t) + log (W t) - 2 * log (X t)) ∘ T := by
        funext x; simp only [Function.comp]; rw [Real.log_div (h.Yp _).ne' (hX x), Real.log_div (h.Wp _).ne' (hX x)]; ring
      show HasDerivAt (fun x => log (Y (T x) / X (T x)) + log (W (T x) / X (T x))) _ x
      rw [fe]
      exact h1.congr_deriv (by rw [turn_eq (hX x), fall_eq (hX x)]; exact quot (hX x))
    dr := fun x hx => by
      have h1 := (h.dV (Tn x)).comp x (dT x hx)
      have fe : (fun x => log (s (T x) / X (T x))) = (fun t => log (s t) - log (X t)) ∘ T := by
        funext x; simp only [Function.comp]; rw [Real.log_div (h.sp (Tn x)).ne' (hX x)]
      show HasDerivAt (fun x => log (s (T x) / X (T x))) _ x
      rw [fe]
      refine h1.congr_deriv ?_
      have e1 : s (T x) / X (T x) - 1 - (Y (T x) / X (T x) - W (T x) / X (T x)) ^ 2 = (X (T x) * s (T x) - X (T x) ^ 2 - (Y (T x) - W (T x)) ^ 2) / X (T x) ^ 2 := by
        have := hX x
        field_simp
      rw [fall_eq (hX x), e1]; exact quot' (hX x)
    past := fun x hx y hxy hy h1 => by
      have hy' : y ∈ Ico x₀ 0 := ⟨hx.1.trans hxy.le, hy⟩
      have h2 : T x < T y := by rw [Te x hx, Te y hy']; exact t3 x y hxy hy
      have h3 := h.past (Tn x) h2 ((one_le_div (h.Xp _)).1 h1)
      exact (one_lt_div (h.Xp _)).2 h3
    lim := by
      have h1 : Tendsto T (𝓝[<] 0) atTop := tendsto_atTop_mono (fun x => le_max_left _ _) t5
      exact (h.V_zero.comp h1).congr fun x => (Real.log_div (h.sp (Tn x)).ne' (hX x)).symm }

/-- A flow in the window read off `x = log (YW/X²)`, which grows to `log 4` from a start with `Y + W ≤ X`. -/
structure Rising (x₀ x₁ : ℝ) (a b r : ℝ → ℝ) : Prop where
  ca : ∀ x < x₁, ContinuousAt a x
  cb : ∀ x < x₁, ContinuousAt b x
  cr : ∀ x < x₁, ContinuousAt r x
  ap : ∀ x, 0 < a x
  bp : ∀ x, 0 < b x
  rp : ∀ x, 0 < r x
  prod : ∀ x ∈ Ico x₀ x₁, a x * b x = exp x
  lt : ∀ x ∈ Ico x₀ x₁, b x < a x
  one_le : ∀ x ∈ Ico x₀ x₁, 1 ≤ r x
  up : ∀ x ∈ Ico x₀ x₁, 0 < turn (a x) (b x) (r x)
  spare : ∀ x ∈ Ico x₀ x₁, 0 ≤ 2 + (a x + b x) ^ 2 - 4 * exp x - (a x + b x) + 2 * exp x / (a x + b x)
  dl : ∀ x ∈ Ioo x₀ x₁, HasDerivAt (fun x => log (a x) - log (b x)) (-(fall (a x) (b x) / turn (a x) (b x) (r x))) x
  dt : ∀ x ∈ Ioo x₀ x₁, HasDerivAt (fun x => log (r x) + 1 / 2 * log (a x + b x)) (1 / 2 * (1 - (2 + (a x + b x) ^ 2 - 4 * exp x - (a x + b x) + 2 * exp x / (a x + b x)) / turn (a x) (b x) (r x))) x
  lim : Tendsto (fun x => log (r x)) (𝓝[<] x₁) (𝓝 0)

theorem Inside.rising {X Y W s : ℝ → ℝ} (h : Inside X Y W s) (k0 : Y 0 + W 0 ≤ X 0) {x₀ : ℝ} (hx : x₀ = log (Y 0 / X 0) + log (W 0 / X 0)) :
    x₀ < log 4 ∧ ∃ a b r : ℝ → ℝ, a x₀ = Y 0 / X 0 ∧ b x₀ = W 0 / X 0 ∧ r x₀ = s 0 / X 0 ∧ (∀ x ∈ Ico x₀ (log 4), ∃ t ≥ 0, a x = Y t / X t ∧ b x = W t / X t ∧ r x = s t / X t) ∧ Rising x₀ (log 4) a b r := by
  have e0 : log (Y 0) + log (W 0) - 2 * log (X 0) = x₀ := by rw [hx, Real.log_div (h.Yp 0).ne' (h.Xp 0).ne', Real.log_div (h.Wp 0).ne' (h.Xp 0).ne']; ring
  have hup := h.turns k0
  have key := reclock (θ := fun t => log (Y t) + log (W t) - 2 * log (X t)) (θ' := fun t => 2 * (2 * X t ^ 2 + 2 * (X t * s t) - X t * (Y t + W t) - (Y t - W t) ^ 2)) (Θ := log 4) (fun t ht => h.dP ht)
    (fun t ht => by have := hup t (le_of_lt ht); linarith) h.P_four
  simp only [e0] at key
  obtain ⟨hx0, τ, τ0, t1, t2, t3, t4, t5⟩ := key
  set T : ℝ → ℝ := fun x => max (τ x) 0 with hT
  have Tn : ∀ x, 0 ≤ T x := fun x => le_max_right _ _
  have Te : ∀ x ∈ Ico x₀ (log 4), T x = τ x := fun x hx => max_eq_left (t1 x hx).1
  have T0 : T x₀ = 0 := by rw [Te x₀ ⟨le_rfl, hx0⟩, τ0]
  have cT : ∀ x < log 4, ContinuousAt T x := fun x hx => (t2 x hx).max continuousAt_const
  have cmp : ∀ {g : ℝ → ℝ}, (∀ t ≥ 0, ContinuousAt g t) → ∀ x < log 4, ContinuousAt (fun x => g (T x)) x := fun {g} hg x hx => ContinuousAt.comp (g := g) (f := T) (hg _ (Tn x)) (cT x hx)
  have cX := cmp fun t ht => (h.dX t ht).continuousAt
  have cY := cmp fun t ht => (h.dY t ht).continuousAt
  have cW := cmp fun t ht => (h.dW t ht).continuousAt
  have cS := cmp fun t ht => (h.dS t ht).continuousAt
  have hsub : ∀ x ∈ Ioo x₀ (log 4), x ∈ Ico x₀ (log 4) := fun x hx => ⟨hx.1.le, hx.2⟩
  have dT : ∀ x ∈ Ioo x₀ (log 4), HasDerivAt T (2 * (2 * X (T x) ^ 2 + 2 * (X (T x) * s (T x)) - X (T x) * (Y (T x) + W (T x)) - (Y (T x) - W (T x)) ^ 2))⁻¹ x := fun x hx => by
    rw [Te x (hsub x hx)]
    exact (t4 x hx).2.congr_of_eventuallyEq (by filter_upwards [(t2 x hx.2).eventually (lt_mem_nhds (t4 x hx).1)] with y hy using max_eq_left hy.le)
  have hX : ∀ x, X (T x) ≠ 0 := fun x => (h.Xp _).ne'
  have hprod : ∀ x ∈ Ico x₀ (log 4), Y (T x) / X (T x) * (W (T x) / X (T x)) = exp x := fun x hx => by
    have h1 : log (Y (τ x)) + log (W (τ x)) - 2 * log (X (τ x)) = x := (t1 x hx).2
    have h2 : exp (log (Y (τ x)) + log (W (τ x)) - 2 * log (X (τ x))) = Y (τ x) * W (τ x) / X (τ x) ^ 2 := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (h.Yp _), Real.exp_log (h.Wp _), two_mul, Real.exp_add, Real.exp_log (h.Xp _), ← pow_two]
    rw [h1, ← Te x hx] at h2
    rw [h2]; field_simp
  refine ⟨hx0, fun x => Y (T x) / X (T x), fun x => W (T x) / X (T x), fun x => s (T x) / X (T x), by simp only [T0], by simp only [T0], by simp only [T0], fun x _ => ⟨T x, Tn x, rfl, rfl, rfl⟩, ?_⟩
  exact {
    ca := fun x hx => (cY x hx).div (cX x hx) (hX x)
    cb := fun x hx => (cW x hx).div (cX x hx) (hX x)
    cr := fun x hx => (cS x hx).div (cX x hx) (hX x)
    ap := fun x => div_pos (h.Yp _) (h.Xp _)
    bp := fun x => div_pos (h.Wp _) (h.Xp _)
    rp := fun x => div_pos (h.sp (Tn x)) (h.Xp _)
    prod := hprod
    lt := fun x hx => div_lt_div_of_pos_right (h.lt _ (Tn x)) (h.Xp _)
    one_le := fun x hx => (one_le_div (h.Xp _)).2 (h.lo _ (Tn x))
    up := fun x hx => by
      show 0 < turn (Y (T x) / X (T x)) (W (T x) / X (T x)) (s (T x) / X (T x))
      rw [turn_eq (hX x)]; exact div_pos (hup _ (Tn x)) (pow_pos (h.Xp _) 2)
    spare := fun x hx => by
      have hx1 := h.Xp (T x)
      have hy1 := h.Yp (T x)
      have hw1 := h.Wp (T x)
      have hne := hX x
      refine spare_nonneg (r := s (T x) / X (T x)) (Real.exp_pos x) (add_pos (div_pos hy1 hx1) (div_pos hw1 hx1)) ?_ ?_ ?_
      · rw [← hprod x hx]; linarith [sq_nonneg (Y (T x) / X (T x) - W (T x) / X (T x))]
      · have h1 := div_nonneg (h.room k0 _ (Tn x)) (pow_pos hx1 2).le
        have e1 : (X (T x) * s (T x) - X (T x) ^ 2 + 4 * (X (T x) * (Y (T x) + W (T x))) - (Y (T x) + W (T x)) ^ 2) / X (T x) ^ 2 =
            s (T x) / X (T x) - 1 + 4 * (Y (T x) / X (T x) + W (T x) / X (T x)) - (Y (T x) / X (T x) + W (T x) / X (T x)) ^ 2 := by field_simp
        rw [e1] at h1; linarith
      · rw [← hprod x hx]
        have h1 := h.hi _ (Tn x)
        have e1 : 4 * (Y (T x) / X (T x) * (W (T x) / X (T x))) * (s (T x) / X (T x)) = 4 * (Y (T x) * W (T x)) * s (T x) / X (T x) ^ 3 := by field_simp
        have e2 : (Y (T x) / X (T x) + W (T x) / X (T x)) ^ 2 = X (T x) * (Y (T x) + W (T x)) ^ 2 / X (T x) ^ 3 := by field_simp
        rw [e1, e2]; exact div_le_div_of_nonneg_right h1 (pow_pos hx1 3).le
    dl := fun x hx => by
      have h1 := (h.dL (Tn x)).comp x (dT x hx)
      have fe : (fun x => log (Y (T x) / X (T x)) - log (W (T x) / X (T x))) = (fun t => log (Y t) - log (W t)) ∘ T := by
        funext x; simp only [Function.comp]; rw [Real.log_div (h.Yp _).ne' (hX x), Real.log_div (h.Wp _).ne' (hX x)]; ring
      show HasDerivAt (fun x => log (Y (T x) / X (T x)) - log (W (T x) / X (T x))) _ x
      rw [fe]
      exact h1.congr_deriv (by rw [turn_eq (hX x), fall_eq (hX x), neg_mul, quot (hX x)])
    dt := fun x hx => by
      have h1 := (h.dT (Tn x)).comp x (dT x hx)
      have hV : Y (T x) + W (T x) ≠ 0 := (add_pos (h.Yp _) (h.Wp _)).ne'
      have fe : (fun x => log (s (T x) / X (T x)) + 1 / 2 * log (Y (T x) / X (T x) + W (T x) / X (T x))) = (fun t => log (s t) - log (X t) + 1 / 2 * (log (Y t + W t) - log (X t))) ∘ T := by
        funext x; simp only [Function.comp]; rw [← add_div, Real.log_div (h.sp (Tn x)).ne' (hX x), Real.log_div (add_pos (h.Yp _) (h.Wp _)).ne' (hX x)]
      show HasDerivAt (fun x => log (s (T x) / X (T x)) + 1 / 2 * log (Y (T x) / X (T x) + W (T x) / X (T x))) _ x
      rw [fe]
      refine h1.congr_deriv ?_
      have hG := (hup _ (Tn x)).ne'
      have hne := hX x
      have e1 : 2 + (Y (T x) / X (T x) + W (T x) / X (T x)) ^ 2 - 4 * exp x - (Y (T x) / X (T x) + W (T x) / X (T x)) + 2 * exp x / (Y (T x) / X (T x) + W (T x) / X (T x)) =
          (2 * X (T x) ^ 2 + (Y (T x) - W (T x)) ^ 2 - X (T x) * (Y (T x) + W (T x)) + 2 * (X (T x) * (Y (T x) * W (T x))) / (Y (T x) + W (T x))) / X (T x) ^ 2 := by
        rw [← hprod x (hsub x hx)]; field_simp; ring
      rw [e1, turn_eq hne, div_div_div_cancel_right₀ (pow_ne_zero 2 hne)]
      generalize 2 * X (T x) ^ 2 + 2 * (X (T x) * s (T x)) - X (T x) * (Y (T x) + W (T x)) - (Y (T x) - W (T x)) ^ 2 = G at hG ⊢
      generalize 2 * X (T x) ^ 2 + (Y (T x) - W (T x)) ^ 2 - X (T x) * (Y (T x) + W (T x)) + 2 * (X (T x) * (Y (T x) * W (T x))) / (Y (T x) + W (T x)) = U
      field_simp
    lim := by
      have h1 : Tendsto T (𝓝[<] (log 4)) atTop := tendsto_atTop_mono (fun x => le_max_left _ _) t5
      exact (h.V_zero.comp h1).congr fun x => (Real.log_div (h.sp (Tn x)).ne' (hX x)).symm }

/-! ## 3. Two flows from one shape -/

theorem turn_cont {a b r : ℝ → ℝ} {x : ℝ} (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hr : ContinuousAt r x) : ContinuousAt (fun x => turn (a x) (b x) (r x)) x := by unfold turn; fun_prop

theorem fall_cont {a b : ℝ → ℝ} {x : ℝ} (ha : ContinuousAt a x) (hb : ContinuousAt b x) : ContinuousAt (fun x => fall (a x) (b x)) x := by unfold fall; fun_prop

theorem weight {a b r : ℝ} (hJ : fall a b ≠ 0) : (r - 1 - (a - b) ^ 2) / (2 * fall a b) - 1 / 4 * (turn a b r / fall a b) = (-4 + (a + b) - (a - b) ^ 2) / (4 * fall a b) := by
  unfold turn; field_simp; ring

/-- **From a shape with `Y + W ≥ X` no two flows with different strengths stay in the window for ever.** -/
theorem same_shape {X Y W s X' Y' W' s' : ℝ → ℝ} (h : Inside X Y W s) (h' : Inside X' Y' W' s') (k0 : X 0 ≤ Y 0 + W 0) (e1 : Y' 0 / X' 0 = Y 0 / X 0) (e2 : W' 0 / X' 0 = W 0 / X 0)
    (hr : s 0 / X 0 < s' 0 / X' 0) : False := by
  have k1 : 1 ≤ Y 0 / X 0 + W 0 / X 0 := by rw [← add_div, one_le_div (h.Xp 0)]; exact k0
  have k0' : X' 0 ≤ Y' 0 + W' 0 := by
    have k2 := k1
    rw [← e1, ← e2, ← add_div, one_le_div (h'.Xp 0)] at k2; exact k2
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = -(log (Y 0 / X 0) - log (W 0 / X 0)) := ⟨_, rfl⟩
  obtain ⟨hx0, a, b, r, a0, b0, r0, F⟩ := h.falling k0 hx₀
  obtain ⟨-, a', b', r', a0', b0', r0', F'⟩ := h'.falling k0' (x₀ := x₀) (by rw [e1, e2]; exact hx₀)
  rw [e1] at a0'
  rw [e2] at b0'
  have hsub : ∀ x ∈ Ioo x₀ 0, x ∈ Ico x₀ 0 := fun x hx => ⟨hx.1.le, hx.2⟩
  have hρ : ∀ x ∈ Ico x₀ 0, 1 < exp (-x) := fun x hx => Real.one_lt_exp_iff.2 (by linarith [hx.2])
  have v0 : 0 < log (r' x₀) - log (r x₀) := by rw [r0, r0']; exact sub_pos.2 (Real.log_lt_log (div_pos (h.sp le_rfl) (h.Xp 0)) hr)
  have loga : ∀ x ∈ Ico x₀ 0, log (a x) = -x + log (b x) := fun x hx => by rw [F.rate x hx, Real.log_mul (Real.exp_pos _).ne' (F.bp x).ne', Real.log_exp]
  have loga' : ∀ x ∈ Ico x₀ 0, log (a' x) = -x + log (b' x) := fun x hx => by rw [F'.rate x hx, Real.log_mul (Real.exp_pos _).ne' (F'.bp x).ne', Real.log_exp]
  have lead : ∀ x ∈ Ico x₀ 0, 0 ≤ log (a' x) + log (b' x) - (log (a x) + log (b x)) → b x ≤ b' x := fun x hx hf =>
    (Real.log_le_log_iff (F.bp x) (F'.bp x)).1 (by rw [loga x hx, loga' x hx] at hf; linarith)
  have behind : ∀ x ∈ Ico x₀ 0, log (a' x) + log (b' x) - (log (a x) + log (b x)) ≤ 0 → b' x ≤ b x := fun x hx hf =>
    (Real.log_le_log_iff (F'.bp x) (F.bp x)).1 (by rw [loga x hx, loga' x hx] at hf; linarith)
  have fp : ∀ {a b r : ℝ → ℝ}, Falling x₀ a b r → ∀ x ∈ Ioo x₀ 0, 0 < fall (a x) (b x) := fun {a b r} F x hx => by
    have h1 := F.wide x hx
    have h2 : b x < a x := by
      rw [F.rate x (hsub x hx)]; exact lt_mul_of_one_lt_left (F.bp x) (hρ x (hsub x hx))
    exact mul_pos (by linarith) (by linarith)
  have cf : ∀ x ∈ Ico x₀ 0, ContinuousAt (fun x => log (a' x) + log (b' x) - (log (a x) + log (b x))) x := fun x hx =>
    (((F'.ca x hx.2).log (F'.ap x).ne').add ((F'.cb x hx.2).log (F'.bp x).ne')).sub (((F.ca x hx.2).log (F.ap x).ne').add ((F.cb x hx.2).log (F.bp x).ne'))
  have cv : ∀ x ∈ Ico x₀ 0, ContinuousAt (fun x => log (r' x) - log (r x)) x := fun x hx => ((F'.cr x hx.2).log (F'.rp x).ne').sub ((F.cr x hx.2).log (F.rp x).ne')
  have df := fun x (hx : x ∈ Ioo x₀ 0) => (F'.dp x hx).fun_sub (F.dp x hx)
  have dv := fun x (hx : x ∈ Ioo x₀ 0) => (F'.dr x hx).fun_sub (F.dr x hx)
  have f0 : log (a' x₀) + log (b' x₀) - (log (a x₀) + log (b x₀)) = 0 := by rw [a0, b0, a0', b0']; ring
  have R := race (f := fun x => log (a' x) + log (b' x) - (log (a x) + log (b x))) (v := fun x => log (r' x) - log (r x)) cf df f0 (fun y hy hf => ?_) fun y hy fy hv => ?_
  · have hl : Tendsto (fun x => log (r' x) - log (r x)) (𝓝[<] 0) (𝓝 0) := by simpa using F'.lim.sub F.lim
    have := ge_of_tendsto hl (by filter_upwards [Ioo_mem_nhdsLT hx0] with x hx using R x (hsub x hx))
    linarith
  · -- the lead in strength is kept
    have inI : ∀ x ∈ Icc x₀ y, x ∈ Ico x₀ 0 := fun x hx => ⟨hx.1, hx.2.trans_lt hy.2⟩
    have first : ∀ m ∈ Icc x₀ y, (∀ x ∈ Ioo x₀ m, b x ≤ 1) → log (r' x₀) - log (r x₀) ≤ log (r' m) - log (r m) := fun m hm hb => by
      have hi : ∀ x ∈ interior (Icc x₀ m), x ∈ Ioo x₀ m := fun x hx => by rwa [interior_Icc] at hx
      have hi' : ∀ x ∈ Ioo x₀ m, x ∈ Ioo x₀ 0 := fun x hx => ⟨hx.1, hx.2.trans_le (hm.2.trans hy.2.le)⟩
      have hd := fun x (hx : x ∈ Ioo x₀ m) => (dv x (hi' x hx)).fun_sub ((df x (hi' x hx)).const_mul (1 / 4))
      have hmon : MonotoneOn (fun x => log (r' x) - log (r x) - 1 / 4 * (log (a' x) + log (b' x) - (log (a x) + log (b x)))) (Icc x₀ m) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x₀ m) (fun x hx => ?_) (fun x hx => (hd x (hi x hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
        · have hx' := inI x ⟨hx.1, hx.2.trans hm.2⟩
          exact ((cv x hx').sub (continuousAt_const.mul (cf x hx'))).continuousWithinAt
        · have hxm := hi x hx
          have hx1 := hi' x hxm
          have hx2 := hsub x hx1
          rw [(hd x hxm).deriv]
          have w1 := weight (r := r x) (fp F x hx1).ne'
          have w2 := weight (r := r' x) (fp F' x hx1).ne'
          have hk := F.wide x hx1
          have A := F.rate x hx2
          have A' := F'.rate x hx2
          have hs := half_step (hρ x hx2) (F.bp x) (lead x hx2 (hf x ⟨hxm.1.le, hxm.2.le.trans hm.2⟩)) (hb x hxm) (by rw [A] at hk; linarith)
          have g1 : (-4 + (a x + b x) - (a x - b x) ^ 2) / (4 * fall (a x) (b x)) = (-4 + (exp (-x) + 1) * b x - ((exp (-x) - 1) * b x) ^ 2) / (4 * ((exp (-x) - 1) * b x * ((exp (-x) + 1) * b x - 1))) := by
            rw [A]; unfold fall; congr 1 <;> ring
          have g2 : (-4 + (a' x + b' x) - (a' x - b' x) ^ 2) / (4 * fall (a' x) (b' x)) = (-4 + (exp (-x) + 1) * b' x - ((exp (-x) - 1) * b' x) ^ 2) / (4 * ((exp (-x) - 1) * b' x * ((exp (-x) + 1) * b' x - 1))) := by
            rw [A']; unfold fall; congr 1 <;> ring
          rw [← g1, ← g2, ← w1, ← w2] at hs
          linarith
      have h1 := hmon (left_mem_Icc.2 hm.1) (right_mem_Icc.2 hm.1) hm.1
      have h2 : 0 ≤ log (a' m) + log (b' m) - (log (a m) + log (b m)) := hf m hm
      simp only [f0, mul_zero, sub_zero] at h1
      linarith
    have second : ∀ m ∈ Icc x₀ y, log (r' x₀) - log (r x₀) ≤ log (r' m) - log (r m) → (∀ x ∈ Ioo m y, 1 ≤ b x) → log (r' x₀) - log (r x₀) ≤ log (r' y) - log (r y) := fun m hm hvm hb => by
      have hi : ∀ x ∈ Ioo m y, x ∈ Ioo x₀ 0 := fun x hx => ⟨hm.1.trans_lt hx.1, hx.2.trans hy.2⟩
      refine hvm.trans (holds_up (v := fun x => log (r' x) - log (r x)) hm.2 (fun x hx => (cv x (inI x ⟨hm.1.trans hx.1, hx.2⟩)).continuousWithinAt) (fun x hx => dv x (hi x hx)) (by linarith) fun x hx hv => ?_)
      have hx1 := hi x hx
      have hx2 := hsub x hx1
      have A := F.rate x hx2
      have A' := F'.rate x hx2
      have hrr : r x ≤ r' x := (Real.log_le_log_iff (F.rp x) (F'.rp x)).1 (by linarith)
      have hw : 4 * exp (-x) * (r x - 1) ≤ (exp (-x) - 1) ^ 2 := by
        have h1 := F.win x hx2
        rw [A] at h1
        have h2 : b x ^ 2 * (4 * exp (-x) * r x) ≤ b x ^ 2 * (exp (-x) + 1) ^ 2 := by linarith
        have h3 := le_of_mul_le_mul_left h2 (pow_pos (F.bp x) 2)
        linarith
      have hs := zero_step (hρ x hx2) (hb x hx) (lead x hx2 (hf x ⟨hx1.1.le, hx.2.le⟩)) hrr (F.one_le x hx2) hw
      have g1 : (r x - 1 - (a x - b x) ^ 2) / (2 * fall (a x) (b x)) = (r x - 1 - ((exp (-x) - 1) * b x) ^ 2) / (2 * ((exp (-x) - 1) * b x * ((exp (-x) + 1) * b x - 1))) := by
        rw [A]; unfold fall; congr 1 <;> ring
      have g2 : (r' x - 1 - (a' x - b' x) ^ 2) / (2 * fall (a' x) (b' x)) = (r' x - 1 - ((exp (-x) - 1) * b' x) ^ 2) / (2 * ((exp (-x) - 1) * b' x * ((exp (-x) + 1) * b' x - 1))) := by
        rw [A']; unfold fall; congr 1 <;> ring
      rw [← g1, ← g2] at hs
      linarith
    show log (r' x₀) - log (r x₀) ≤ log (r' y) - log (r y)
    rcases lt_or_ge (b y) 1 with h1 | h1
    · refine first y (right_mem_Icc.2 hy.1) fun x hx => ?_
      by_contra h2
      have := F.past x (inI x ⟨hx.1.le, hx.2.le⟩) y hx.2 hy.2 (not_le.1 h2).le
      linarith
    rcases lt_or_ge (b x₀) 1 with h2 | h2
    · obtain ⟨m, hm, hbm⟩ := intermediate_value_Icc hy.1 (fun x hx => (F.cb x (inI x hx).2).continuousWithinAt : ContinuousOn b (Icc x₀ y)) ⟨h2.le, h1⟩
      refine second m hm (first m hm fun x hx => ?_) fun x hx => (F.past m (inI m hm) x hx.1 (hx.2.trans hy.2) hbm.ge).le
      by_contra h3
      have := F.past x (inI x ⟨hx.1.le, hx.2.le.trans hm.2⟩) m hx.2 (inI m hm).2 (not_le.1 h3).le
      linarith
    · exact second x₀ (left_mem_Icc.2 hy.1) le_rfl fun x hx => (F.past x₀ ⟨le_rfl, hx0⟩ x hx.1 (hx.2.trans hy.2) h2).le
  · -- the lead in shape is pushed up whenever it is zero
    have fy' : log (a' y) + log (b' y) - (log (a y) + log (b y)) = 0 := fy
    have hv' : log (r' x₀) - log (r x₀) ≤ log (r' y) - log (r y) := hv
    have hb : b' y = b y := le_antisymm (behind y hy fy'.le) (lead y hy fy'.ge)
    have ha : a' y = a y := by rw [F.rate y hy, F'.rate y hy, hb]
    have hrr : r y < r' y := (Real.log_lt_log_iff (F.rp y) (F'.rp y)).1 (by linarith)
    have hk : 1 ≤ a y + b y := by
      rcases eq_or_lt_of_le hy.1 with h1 | h1
      · rw [← h1, a0, b0]; exact k1
      · exact (F.wide y ⟨h1, hy.2⟩).le
    have hba : b y < a y := by rw [F.rate y hy]; exact lt_mul_of_one_lt_left (F.bp y) (hρ y hy)
    have ct := turn_cont (F.ca y hy.2) (F.cb y hy.2) (F.cr y hy.2)
    have ct' := turn_cont (F'.ca y hy.2) (F'.cb y hy.2) (F'.cr y hy.2)
    have cj := fall_cont (F.ca y hy.2) (F.cb y hy.2)
    have cj' := fall_cont (F'.ca y hy.2) (F'.cb y hy.2)
    have inside : ∀ᶠ x in 𝓝[>] y, x ∈ Ioo y 0 := Ioo_mem_nhdsGT hy.2
    have goal : ∀ x ∈ Ioo y 0, turn (a x) (b x) (r x) * fall (a' x) (b' x) < turn (a' x) (b' x) (r' x) * fall (a x) (b x) → 0 < turn (a' x) (b' x) (r' x) / fall (a' x) (b' x) - turn (a x) (b x) (r x) / fall (a x) (b x) := fun x hx h1 => by
      have hx' : x ∈ Ioo x₀ 0 := ⟨hy.1.trans_lt hx.1, hx.2⟩
      rw [sub_pos, div_lt_div_iff₀ (fp F x hx') (fp F' x hx')]; exact h1
    rcases eq_or_lt_of_le hk with h1 | h1
    · have htp : 0 < turn (a y) (b y) (r y) := by
        have h2 := F.one_le y hy
        have h3 := F.bp y
        have h4 : (a y - b y) ^ 2 < 1 := by
          have : (a y - b y) ^ 2 < (a y + b y) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
          rwa [← h1, one_pow] at this
        unfold turn; linarith
      have q1 : ∀ᶠ x in 𝓝[>] y, 0 < turn (a x) (b x) (r x) := (ct.eventually (lt_mem_nhds htp)).filter_mono nhdsWithin_le_nhds
      have q2 : ∀ᶠ x in 𝓝[>] y, r x < r' x := ((F.cr y hy.2).eventually_lt (F'.cr y hy.2) hrr).filter_mono nhdsWithin_le_nhds
      filter_upwards [q1, q2, inside] with x h2 h3 hx hfx
      refine goal x hx ?_
      have hx1 : x ∈ Ioo x₀ 0 := ⟨hy.1.trans_lt hx.1, hx.2⟩
      have hx2 := hsub x hx1
      have hbb := behind x hx2 hfx
      have hρx := hρ x hx2
      have hbp := F'.bp x
      have A := F.rate x hx2
      have A' := F'.rate x hx2
      have hsq : b' x ^ 2 ≤ b x ^ 2 := pow_le_pow_left₀ hbp.le hbb 2
      have g1 : turn (a x) (b x) (r x) < turn (a' x) (b' x) (r' x) := by
        have i1 := mul_le_mul_of_nonneg_left hbb (show 0 ≤ exp (-x) + 1 by linarith)
        have i2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (exp (-x) - 1))
        rw [A, A']; unfold turn; linarith
      have g2 : fall (a' x) (b' x) ≤ fall (a x) (b x) := by
        have hw := F'.wide x hx1
        rw [A'] at hw
        rw [A, A']; unfold fall
        refine mul_le_mul ?_ ?_ (by linarith) ?_
        · have := mul_le_mul_of_nonneg_left hbb (show 0 ≤ exp (-x) - 1 by linarith)
          linarith
        · have := mul_le_mul_of_nonneg_left hbb (show 0 ≤ exp (-x) + 1 by linarith)
          linarith
        · have := mul_nonneg (show 0 ≤ exp (-x) - 1 by linarith) (F.bp x).le
          linarith
      exact (mul_le_mul_of_nonneg_left g2 h2.le).trans_lt (mul_lt_mul_of_pos_right g1 (fp F x hx1))
    · have hJ : 0 < fall (a y) (b y) := mul_pos (by linarith) (by linarith)
      have hlt : turn (a y) (b y) (r y) * fall (a' y) (b' y) < turn (a' y) (b' y) (r' y) * fall (a y) (b y) := by
        rw [ha, hb]; refine mul_lt_mul_of_pos_right ?_ hJ
        unfold turn; linarith
      have q1 := ((ct.mul cj').eventually_lt (ct'.mul cj) hlt).filter_mono (nhdsWithin_le_nhds (s := Ioi y))
      filter_upwards [q1, inside] with x h2 hx _ using goal x hx h2

/-- **The same from a shape with `Y + W < X`.** -/
theorem long_side {X Y W s X' Y' W' s' : ℝ → ℝ} (h : Inside X Y W s) (h' : Inside X' Y' W' s') (k0 : Y 0 + W 0 < X 0) (e1 : Y' 0 / X' 0 = Y 0 / X 0) (e2 : W' 0 / X' 0 = W 0 / X 0)
    (hr : s 0 / X 0 < s' 0 / X' 0) : False := by
  have k0' : Y' 0 + W' 0 ≤ X' 0 := by
    have k2 : Y 0 / X 0 + W 0 / X 0 ≤ 1 := by rw [← add_div, div_le_one (h.Xp 0)]; exact k0.le
    rw [← e1, ← e2, ← add_div, div_le_one (h'.Xp 0)] at k2; exact k2
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = log (Y 0 / X 0) + log (W 0 / X 0) := ⟨_, rfl⟩
  obtain ⟨hx0, a, b, r, a0, b0, r0, C, F⟩ := h.rising k0.le hx₀
  obtain ⟨-, a', b', r', a0', b0', r0', C', F'⟩ := h'.rising k0' (x₀ := x₀) (by rw [e1, e2]; exact hx₀)
  rw [e1] at a0'
  rw [e2] at b0'
  have hsub : ∀ x ∈ Ioo x₀ (log 4), x ∈ Ico x₀ (log 4) := fun x hx => ⟨hx.1.le, hx.2⟩
  have v0 : 0 < log (r' x₀) - log (r x₀) := by rw [r0, r0']; exact sub_pos.2 (Real.log_lt_log (div_pos (h.sp le_rfl) (h.Xp 0)) hr)
  have sum : ∀ x ∈ Ico x₀ (log 4), log (a x) + log (b x) = x := fun x hx => by rw [← Real.log_mul (F.ap x).ne' (F.bp x).ne', F.prod x hx, Real.log_exp]
  have sum' : ∀ x ∈ Ico x₀ (log 4), log (a' x) + log (b' x) = x := fun x hx => by rw [← Real.log_mul (F'.ap x).ne' (F'.bp x).ne', F'.prod x hx, Real.log_exp]
  have lead : ∀ x ∈ Ico x₀ (log 4), 0 ≤ log (a x) - log (b x) - (log (a' x) - log (b' x)) → a' x + b' x ≤ a x + b x := fun x hx hf => by
    have s1 := sum x hx
    have s2 := sum' x hx
    have h1 : a' x ≤ a x := (Real.log_le_log_iff (F'.ap x) (F.ap x)).1 (by linarith)
    have h2 := F'.lt x hx
    have h3 : a x * b x = a' x * b' x := by rw [F.prod x hx, F'.prod x hx]
    have h4 : 0 ≤ a x * ((a x + b x) - (a' x + b' x)) := by
      have h5 := mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ a x - b' x by linarith)
      linarith
    have := nonneg_of_mul_nonneg_right h4 (F.ap x)
    linarith
  have cf : ∀ x ∈ Ico x₀ (log 4), ContinuousAt (fun x => log (a x) - log (b x) - (log (a' x) - log (b' x))) x := fun x hx =>
    (((F.ca x hx.2).log (F.ap x).ne').sub ((F.cb x hx.2).log (F.bp x).ne')).sub (((F'.ca x hx.2).log (F'.ap x).ne').sub ((F'.cb x hx.2).log (F'.bp x).ne'))
  have df := fun x (hx : x ∈ Ioo x₀ (log 4)) => (F.dl x hx).fun_sub (F'.dl x hx)
  have dw := fun x (hx : x ∈ Ioo x₀ (log 4)) => (F'.dt x hx).fun_sub (F.dt x hx)
  have f0 : log (a x₀) - log (b x₀) - (log (a' x₀) - log (b' x₀)) = 0 := by rw [a0, b0, a0', b0']; ring
  have R := race (f := fun x => log (a x) - log (b x) - (log (a' x) - log (b' x))) (v := fun x => log (r' x) - log (r x)) cf df f0 (fun y hy hf => ?_) fun y hy fy hv => ?_
  · have hl : Tendsto (fun x => log (r' x) - log (r x)) (𝓝[<] (log 4)) (𝓝 0) := by simpa using F'.lim.sub F.lim
    have := ge_of_tendsto hl (by filter_upwards [Ioo_mem_nhdsLT hx0] with x hx using R x (hsub x hx))
    linarith
  · have inI : ∀ x ∈ Icc x₀ y, x ∈ Ico x₀ (log 4) := fun x hx => ⟨hx.1, hx.2.trans_lt hy.2⟩
    have inO : ∀ x ∈ Ioo x₀ y, x ∈ Ioo x₀ (log 4) := fun x hx => ⟨hx.1, hx.2.trans hy.2⟩
    have kp : ∀ x, 0 < a x + b x := fun x => add_pos (F.ap x) (F.bp x)
    have kp' : ∀ x, 0 < a' x + b' x := fun x => add_pos (F'.ap x) (F'.bp x)
    have w0 : log (r' x₀) + 1 / 2 * log (a' x₀ + b' x₀) - (log (r x₀) + 1 / 2 * log (a x₀ + b x₀)) = log (r' x₀) - log (r x₀) := by rw [a0, b0, a0', b0']; ring
    have H := holds_up (v := fun x => log (r' x) + 1 / 2 * log (a' x + b' x) - (log (r x) + 1 / 2 * log (a x + b x))) hy.1 (fun x hx => by
        have hx' := (inI x hx).2
        exact ((((F'.cr x hx').log (F'.rp x).ne').add (continuousAt_const.mul (((F'.ca x hx').add (F'.cb x hx')).log (kp' x).ne'))).sub (((F.cr x hx').log (F.rp x).ne').add (continuousAt_const.mul (((F.ca x hx').add (F.cb x hx')).log (kp x).ne')))).continuousWithinAt)
      (fun x hx => dw x (inO x hx)) (by show 0 < log (r' x₀) + 1 / 2 * log (a' x₀ + b' x₀) - (log (r x₀) + 1 / 2 * log (a x₀ + b x₀)); rw [w0]; exact v0) fun x hx hw => by
        have hx2 := hsub x (inO x hx)
        have hw' : 0 < log (r' x) + 1 / 2 * log (a' x + b' x) - (log (r x) + 1 / 2 * log (a x + b x)) := hw
        have hlk := lead x hx2 (hf x ⟨hx.1.le, hx.2.le⟩)
        have hg := Real.exp_pos x
        have t1 := F.up x hx2
        have t2 := F'.up x hx2
        have tk : turn (a x) (b x) (r x) = 2 + 2 * r x - (a x + b x) - (a x + b x) ^ 2 + 4 * exp x := by rw [← F.prod x hx2]; unfold turn; ring
        have tk' : turn (a' x) (b' x) (r' x) = 2 + 2 * r' x - (a' x + b' x) - (a' x + b' x) ^ 2 + 4 * exp x := by rw [← F'.prod x hx2]; unfold turn; ring
        have h4 : 4 * exp x ≤ (a' x + b' x) ^ 2 := by rw [← F'.prod x hx2]; linarith [sq_nonneg (a' x - b' x)]
        have hT : r x ^ 2 * (a x + b x) ≤ r' x ^ 2 * (a' x + b' x) := by
          refine (Real.log_le_log_iff (mul_pos (pow_pos (F.rp x) 2) (kp x)) (mul_pos (pow_pos (F'.rp x) 2) (kp' x))).1 ?_
          rw [Real.log_mul (pow_pos (F.rp x) 2).ne' (kp x).ne', Real.log_mul (pow_pos (F'.rp x) 2).ne' (kp' x).ne', Real.log_pow, Real.log_pow]
          push_cast; linarith
        have hs := two_step hg (kp' x) hlk h4 (F.one_le x hx2) (F'.rp x) hT (by rw [← tk]; exact t1) (F.spare x hx2)
        rw [← tk, ← tk'] at hs
        have h5 := (div_le_div_iff₀ t2 t1).2 hs
        linarith
    have H' : log (r' x₀) + 1 / 2 * log (a' x₀ + b' x₀) - (log (r x₀) + 1 / 2 * log (a x₀ + b x₀)) ≤ log (r' y) + 1 / 2 * log (a' y + b' y) - (log (r y) + 1 / 2 * log (a y + b y)) := H
    rw [w0] at H'
    have h1 := Real.log_le_log (kp' y) (lead y hy (hf y (right_mem_Icc.2 hy.1)))
    show log (r' x₀) - log (r x₀) ≤ log (r' y) - log (r y)
    linarith
  · have fy' : log (a y) - log (b y) - (log (a' y) - log (b' y)) = 0 := fy
    have hv' : log (r' x₀) - log (r x₀) ≤ log (r' y) - log (r y) := hv
    have s1 := sum y hy
    have s2 := sum' y hy
    have ha : a' y = a y := Real.log_injOn_pos (mem_Ioi.2 (F'.ap y)) (mem_Ioi.2 (F.ap y)) (by linarith)
    have hb : b' y = b y := Real.log_injOn_pos (mem_Ioi.2 (F'.bp y)) (mem_Ioi.2 (F.bp y)) (by linarith)
    have hrr : r y < r' y := (Real.log_lt_log_iff (F.rp y) (F'.rp y)).1 (by linarith)
    rcases le_or_gt 1 (a y + b y) with h1 | h1
    · exfalso
      obtain ⟨t, ht, q1, q2, q3⟩ := C y hy
      obtain ⟨t', ht', q1', q2', q3'⟩ := C' y hy
      refine same_shape (h.shift ht) (h'.shift ht') ?_ ?_ ?_ ?_
      · show X (t + 0) ≤ Y (t + 0) + W (t + 0)
        rw [add_zero]; rw [q1, q2, ← add_div, one_le_div (h.Xp t)] at h1; exact h1
      · show Y' (t' + 0) / X' (t' + 0) = Y (t + 0) / X (t + 0)
        rw [add_zero, add_zero, ← q1, ← q1', ha]
      · show W' (t' + 0) / X' (t' + 0) = W (t + 0) / X (t + 0)
        rw [add_zero, add_zero, ← q2, ← q2', hb]
      · show s (t + 0) / X (t + 0) < s' (t' + 0) / X' (t' + 0)
        rw [add_zero, add_zero, ← q3, ← q3']; exact hrr
    · have t1 := F.up y hy
      have t2 := F'.up y hy
      have hJ : fall (a y) (b y) < 0 := mul_neg_of_pos_of_neg (sub_pos.2 (F.lt y hy)) (by linarith)
      have ct := turn_cont (F.ca y hy.2) (F.cb y hy.2) (F.cr y hy.2)
      have ct' := turn_cont (F'.ca y hy.2) (F'.cb y hy.2) (F'.cr y hy.2)
      have cj := fall_cont (F.ca y hy.2) (F.cb y hy.2)
      have cj' := fall_cont (F'.ca y hy.2) (F'.cb y hy.2)
      have hlt : 0 < -(fall (a y) (b y) / turn (a y) (b y) (r y)) - -(fall (a' y) (b' y) / turn (a' y) (b' y) (r' y)) := by
        have h2 : fall (a y) (b y) / turn (a y) (b y) (r y) < fall (a' y) (b' y) / turn (a' y) (b' y) (r' y) := by
          rw [div_lt_div_iff₀ t1 t2, ha, hb]
          refine mul_lt_mul_of_neg_left ?_ hJ
          unfold turn; linarith
        linarith
      have q1 := ((((cj.div ct t1.ne').neg).sub ((cj'.div ct' t2.ne').neg)).eventually (lt_mem_nhds hlt)).filter_mono (nhdsWithin_le_nhds (s := Ioi y))
      filter_upwards [q1] with x h2 _ using h2

/-- Of two flows in the window for ever from one shape, none is ahead in strength. -/
theorem not_ahead {X Y W s X' Y' W' s' : ℝ → ℝ} (h : Inside X Y W s) (h' : Inside X' Y' W' s') (e1 : Y' 0 / X' 0 = Y 0 / X 0) (e2 : W' 0 / X' 0 = W 0 / X 0) : ¬s 0 / X 0 < s' 0 / X' 0 := fun hr => by
  rcases le_or_gt (X 0) (Y 0 + W 0) with k | k
  · exact same_shape h h' k e1 e2 hr
  · exact long_side h h' k e1 e2 hr

/-! ## 4. The one field -/

/-- In the window at the time `t`. -/
def InWindow (q : ℝ) (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ) (t : ℝ) : Prop := exp (2 * c t 0) ≤ q * φ t ^ 2 ∧ q * φ t ^ 2 ≤ edge (c t)

theorem FieldFlow.inside {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ) (hq : 0 < q) (h12 : c 0 2 < c 0 1) (hw : ∀ t ≥ 0, InWindow q c φ t) :
    Inside (fun t => exp (2 * c t 0)) (fun t => exp (2 * c t 1)) (fun t => exp (2 * c t 2)) fun t => q * φ t ^ 2 := by
  have u := h.uneven hq.le h12.le
  obtain ⟨l1, l2⟩ := u.line (fun t ht => (hw t ht).1) fun t ht => (hw t ht).2
  have c0 := h.cont 0
  have c1 := h.cont 1
  have c2 := h.cont 2
  have cφ := h.cont_field
  refine ⟨u.Xp, u.Yp, u.Wp, fun t ht => (u.dX t ht).congr_deriv (by ring), fun t ht => (u.dY t ht).congr_deriv (by ring), fun t ht => (u.dW t ht).congr_deriv (by ring),
    fun t ht => (((u.dF t ht).fun_pow 2).const_mul q).congr_deriv (by push_cast; ring), ?_, fun t ht => (hw t ht).1, fun t ht => ?_, ?_, l2⟩
  · obtain ⟨E, -, e1, -, hE⟩ := linear_exp (G := fun t => exp (2 * c t 0) ^ 2 - (exp (2 * c t 1) + exp (2 * c t 2)) ^ 2 + q * (exp (2 * c t 0) * φ t ^ 2))
      (((c0.pow 2).sub ((c1.add c2).pow 2)).add (continuousOn_const.mul (c0.mul (cφ.pow 2))))
    intro t ht
    have hv := hE (fun t => exp (2 * c t 1) - exp (2 * c t 2)) (fun t ht => ((u.dY t ht).fun_sub (u.dW t ht)).congr_deriv (by ring)) t ht
    have h1 : 0 < (exp (2 * c 0 1) - exp (2 * c 0 2)) * E t := mul_pos (sub_pos.2 (Real.exp_lt_exp.2 (by linarith))) (e1 t)
    show exp (2 * c t 2) < exp (2 * c t 1)
    linarith
  · have h1 := (hw t ht).2
    have p1 := Real.exp_pos (2 * c t 1)
    have p2 := Real.exp_pos (2 * c t 2)
    rw [edge, le_div_iff₀ (by positivity)] at h1
    show 4 * (exp (2 * c t 1) * exp (2 * c t 2)) * (q * φ t ^ 2) ≤ exp (2 * c t 0) * (exp (2 * c t 1) + exp (2 * c t 2)) ^ 2
    linarith
  · have h1 := (Real.continuous_exp.tendsto (log 2)).comp l1
    rw [Real.exp_log two_pos] at h1
    refine h1.congr fun t => ?_
    simp only [Function.comp]
    rw [Real.exp_sub, Real.exp_log (Real.exp_pos _), Real.exp_log (Real.exp_pos _)]

/-- **Two flows from the same three sides that stay in the window for ever have the same strength of field.** -/
theorem one_field {q : ℝ} (hq : 0 < q) {c c' : ℝ → Fin 3 → ℝ} {φ φ' : ℝ → ℝ} (h : FieldFlow q c φ) (h' : FieldFlow q c' φ') (e : c 0 = c' 0) (hw : ∀ t ≥ 0, InWindow q c φ t) (hw' : ∀ t ≥ 0, InWindow q c' φ' t) : φ 0 ^ 2 = φ' 0 ^ 2 := by
  have A : ∀ {c c' : ℝ → Fin 3 → ℝ} {φ φ' : ℝ → ℝ}, FieldFlow q c φ → FieldFlow q c' φ' → c 0 = c' 0 → c 0 2 < c 0 1 → (∀ t ≥ 0, InWindow q c φ t) → (∀ t ≥ 0, InWindow q c' φ' t) → φ' 0 ^ 2 ≤ φ 0 ^ 2 := fun {c c' φ φ'} h h' e h12 hw hw' => by
    by_contra hlt
    refine not_ahead (h.inside hq h12 hw) (h'.inside hq (by rw [← e]; exact h12) hw') ?_ ?_ ?_
    · show exp (2 * c' 0 1) / exp (2 * c' 0 0) = exp (2 * c 0 1) / exp (2 * c 0 0)
      rw [e]
    · show exp (2 * c' 0 2) / exp (2 * c' 0 0) = exp (2 * c 0 2) / exp (2 * c 0 0)
      rw [e]
    · show q * φ 0 ^ 2 / exp (2 * c 0 0) < q * φ' 0 ^ 2 / exp (2 * c' 0 0)
      rw [e]; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (not_le.1 hlt) hq) (Real.exp_pos _)
  have B : ∀ {c c' : ℝ → Fin 3 → ℝ} {φ φ' : ℝ → ℝ}, FieldFlow q c φ → FieldFlow q c' φ' → c 0 = c' 0 → c 0 2 < c 0 1 → (∀ t ≥ 0, InWindow q c φ t) → (∀ t ≥ 0, InWindow q c' φ' t) → φ 0 ^ 2 = φ' 0 ^ 2 := fun h h' e h12 hw hw' =>
    le_antisymm (A h' h e.symm (by rw [← e]; exact h12) hw' hw) (A h h' e h12 hw hw')
  rcases lt_trichotomy (c 0 2) (c 0 1) with h12 | h12 | h12
  · exact B h h' e h12 hw hw'
  · have one : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, c 0 2 = c 0 1 → InWindow q c φ 0 → q * φ 0 ^ 2 = exp (2 * c 0 0) := fun {c φ} h12 hw => by
      have h1 := hw.2
      have h2 := Real.exp_pos (2 * c 0 1)
      have e1 : edge (c 0) = exp (2 * c 0 0) := by rw [edge, h12]; field_simp; ring
      rw [e1] at h1; exact le_antisymm h1 hw.1
    have h1 := one h12 (hw 0 le_rfl)
    have h2 := one (by rw [← e]; exact h12) (hw' 0 le_rfl)
    rw [← e, ← h1] at h2
    exact (mul_left_cancel₀ hq.ne' h2).symm
  · have sw : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, (∀ t ≥ 0, InWindow q c φ t) → ∀ t ≥ 0, InWindow q (fun t => ![c t 0, c t 2, c t 1]) φ t := fun {c φ} hw t ht => by
      have e1 : edge ![c t 0, c t 2, c t 1] = edge (c t) := by simp only [edge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      refine ⟨by simpa using (hw t ht).1, ?_⟩
      show q * φ t ^ 2 ≤ edge ![c t 0, c t 2, c t 1]
      rw [e1]; exact (hw t ht).2
    exact B h.swap h'.swap (by simp only [e]) (by simpa using h12) (sw hw) (sw hw')

/-- The field may change its sign. -/
theorem FieldFlow.neg {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ) : FieldFlow q c fun t => -φ t :=
  ⟨fun t ht i => by simpa using h.sides t ht i, fun t ht => (h.field t ht).fun_neg.congr_deriv (by ring)⟩

/-- Two flows from the same sides with the same strength are the same, up to the sign of the field. -/
theorem same_strength {q : ℝ} {c c' : ℝ → Fin 3 → ℝ} {φ φ' : ℝ → ℝ} (h : FieldFlow q c φ) (h' : FieldFlow q c' φ') (e : c 0 = c' 0) (e1 : φ 0 ^ 2 = φ' 0 ^ 2) : ∀ t ≥ 0, c t = c' t ∧ φ t ^ 2 = φ' t ^ 2 := fun t ht => by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with h1 | h1
  · obtain ⟨h2, h3⟩ := flow_unique h h' e h1 t ht
    exact ⟨h2, by rw [h3]⟩
  · obtain ⟨h2, h3⟩ := flow_unique h h'.neg e h1 t ht
    exact ⟨h2, by rw [h3]; ring⟩

/-- The fields whose flow is ever below the window are an open set, and so are those whose flow is ever above it. -/
theorem open_ends {q : ℝ} (hq : 0 < q) {c₀ : Fin 3 → ℝ} {c : ℝ → ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ → ℝ} (h0 : ∀ s, c s 0 = c₀) (h1 : ∀ s, φ s 0 = s) (h : ∀ s, FieldFlow q (c s) (φ s)) :
    IsOpen {s | ∃ T ≥ 0, q * φ s T ^ 2 < exp (2 * c s T 0)} ∧ IsOpen {s | ∃ T ≥ 0, edge (c s T) < q * φ s T ^ 2} := by
  have hdist : ∀ s s', dist (c s' 0, φ s' 0) (c s 0, φ s 0) = dist s' s := fun s s' => by rw [h0, h0, h1, h1, Prod.dist_eq, dist_self]; exact max_eq_right dist_nonneg
  have hopen : ∀ V : Set ((Fin 3 → ℝ) × ℝ), IsOpen V → IsOpen {s | ∃ T ≥ 0, (c s T, φ s T) ∈ V} := fun V hV => isOpen_iff_mem_nhds.2 fun s ⟨T, hT, hs⟩ => by
    obtain ⟨δ, hδ, hn⟩ := near hq.le (h s) hT (hV.mem_nhds hs)
    filter_upwards [Metric.ball_mem_nhds s hδ] with s' hs'
    exact ⟨T, hT, hn (h s') (by rw [hdist]; exact hs')⟩
  have cs : Continuous fun y : (Fin 3 → ℝ) × ℝ => q * y.2 ^ 2 := by fun_prop
  exact ⟨hopen {y | q * y.2 ^ 2 < exp (2 * y.1 0)} (isOpen_lt cs (by fun_prop)), hopen {y | edge y.1 < q * y.2 ^ 2} (isOpen_lt (continuous_edge.comp continuous_fst) cs)⟩

/-- **For every shape one number decides.** For any three sides and any coupling `q > 0` there is exactly one strength `f > 0` of the field along the first side on which the flow ends on the line; below it every flow from these sides ends round, above it every one is crushed. -/
theorem critical_field {q : ℝ} (hq : 0 < q) (c₀ : Fin 3 → ℝ) : ∃ f > 0, ∀ (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ), FieldFlow q c φ → c 0 = c₀ →
    (EndsRound c ↔ |φ 0| < f) ∧ (EndsOnLine c ↔ |φ 0| = f) ∧ (EndsCrushed q c φ ↔ f < |φ 0|) := by
  obtain ⟨cl, φl, g0, g1, g2, gw, gl⟩ := some_field_on_line hq c₀
  choose c φ h0 h1 h using fun s : ℝ => flow_from hq.le c₀ s
  obtain ⟨hA, hB⟩ := open_ends hq h0 h1 h
  set A := {s | ∃ T ≥ 0, q * φ s T ^ 2 < exp (2 * c s T 0)} with hAd
  set B := {s | ∃ T ≥ 0, edge (c s T) < q * φ s T ^ 2} with hBd
  have hAB : Disjoint A B := Set.disjoint_left.2 fun s ⟨T, hT, a⟩ ⟨T', hT', b⟩ => not_both ((h s).ends_round hq.le hT a) ((h s).ends_crushed hq.le hT' b)
  have cover : ∀ s ≥ 0, s ≠ φl 0 → s ∈ A ∪ B := fun s hs hne => by
    by_contra hcon
    have hw : ∀ t ≥ 0, InWindow q (c s) (φ s) t := fun t ht => ⟨not_lt.1 fun hlt => hcon (Or.inl ⟨t, ht, hlt⟩), not_lt.1 fun hlt => hcon (Or.inr ⟨t, ht, hlt⟩)⟩
    have h2 := one_field hq (h s) g2 (by rw [h0, g0]) hw gw
    rw [h1] at h2
    exact hne ((sq_eq_sq₀ hs g1.le).1 h2)
  have low : Ico 0 (φl 0) ⊆ A := isPreconnected_Ico.subset_left_of_subset_union hA hB hAB (fun s hs => cover s hs.1 hs.2.ne)
    ⟨0, ⟨le_rfl, g1⟩, 0, le_rfl, by rw [h1]; simpa using Real.exp_pos _⟩
  have he := edge_pos c₀
  have high : Ioi (φl 0) ⊆ B := by
    refine isPreconnected_Ioi.subset_right_of_subset_union hA hB hAB (fun s hs => cover s (g1.le.trans (le_of_lt hs)) (ne_of_gt hs)) ⟨√(edge c₀ / q) + φl 0 + 1, ?_, 0, le_rfl, ?_⟩
    · have := Real.sqrt_nonneg (edge c₀ / q)
      show φl 0 < √(edge c₀ / q) + φl 0 + 1
      linarith
    · rw [h1, h0]
      have a1 : √(edge c₀ / q) ^ 2 = edge c₀ / q := Real.sq_sqrt (by positivity)
      have a2 : q * (edge c₀ / q) = edge c₀ := by field_simp
      have a3 : √(edge c₀ / q) ^ 2 < (√(edge c₀ / q) + φl 0 + 1) ^ 2 := pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) two_ne_zero
      have a4 := mul_lt_mul_of_pos_left a3 hq
      rw [a1, a2] at a4; exact a4
  refine ⟨φl 0, g1, fun c' φ' h' e' => ?_⟩
  have same := same_strength h' (h |φ' 0|) (by rw [e', h0]) (by rw [h1, sq_abs])
  have i1 : |φ' 0| < φl 0 → EndsRound c' := fun hlt => by
    obtain ⟨T, hT, a⟩ := low ⟨abs_nonneg _, hlt⟩
    obtain ⟨s1, s2⟩ := same T hT
    exact h'.ends_round hq.le hT (by rw [s1, s2]; exact a)
  have i2 : |φ' 0| = φl 0 → EndsOnLine c' := fun heq => by
    have hs := same_strength g2 h' (by rw [g0, e']) (by rw [← heq, sq_abs])
    have ev : ∀ᶠ t in atTop, cl t = c' t := by filter_upwards [eventually_ge_atTop 0] with t ht using (hs t ht).1
    exact ⟨gl.1.congr' (by filter_upwards [ev] with t ht; rw [ht]), gl.2.congr' (by filter_upwards [ev] with t ht; rw [ht])⟩
  have i3 : φl 0 < |φ' 0| → EndsCrushed q c' φ' := fun hlt => by
    obtain ⟨T, hT, a⟩ := high hlt
    obtain ⟨s1, s2⟩ := same T hT
    exact h'.ends_crushed hq.le hT (by rw [s1, s2]; exact a)
  have n12 : EndsRound c' → ¬EndsOnLine c' := fun a b => by
    have b1 : Tendsto (fun t => (c' t 1 - c' t 0) ^ 2) atTop (𝓝 ((log 2 / 2) ^ 2)) := b.1.pow 2
    have b2 : (log 2 / 2) ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' b1 a fun t => by unfold aniso; nlinarith [sq_nonneg (c' t 1 - c' t 2), sq_nonneg (c' t 2 - c' t 0)]
    have b3 : 0 < (log 2 / 2) ^ 2 := by have := Real.log_pos one_lt_two; positivity
    linarith
  have n13 : EndsRound c' → ¬EndsCrushed q c' φ' := fun a b => not_both a b
  have n23 : EndsOnLine c' → ¬EndsCrushed q c' φ' := fun a ⟨f, _, _, _, _, _, b, _⟩ => not_tendsto_nhds_of_tendsto_atTop b _ a.1
  refine ⟨⟨fun a => ?_, i1⟩, ⟨fun a => ?_, i2⟩, ⟨fun a => ?_, i3⟩⟩
  · rcases lt_trichotomy |φ' 0| (φl 0) with k | k | k
    · exact k
    · exact absurd (i2 k) (n12 a)
    · exact absurd (i3 k) (n13 a)
  · rcases lt_trichotomy |φ' 0| (φl 0) with k | k | k
    · exact absurd a (n12 (i1 k))
    · exact k
    · exact absurd (i3 k) (n23 a)
  · rcases lt_trichotomy |φ' 0| (φl 0) with k | k | k
    · exact absurd a (n13 (i1 k))
    · exact absurd a (n23 (i2 k))
    · exact k

end RH.MatterFlow

end

#print axioms RH.MatterFlow.Inside.room
#print axioms RH.MatterFlow.Inside.turns
#print axioms RH.MatterFlow.Inside.falling
#print axioms RH.MatterFlow.Inside.rising
#print axioms RH.MatterFlow.same_shape
#print axioms RH.MatterFlow.long_side
#print axioms RH.MatterFlow.one_field
#print axioms RH.MatterFlow.critical_field
