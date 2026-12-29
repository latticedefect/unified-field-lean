import Vendor.Whole.Dec28.HopfLink.WholeNumber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two straight wires passing each other

Tom, 2026-12-28: "Prove the total jumps by one when they cross".

Two straight wires with the directions `a` and `b`, at the distance `s c` from touching: the vector from a point of the second to a point of the first is `lin c a b s x y = s c + x a − y b`. The part of Gauss's
integral over `|x|, |y| ≤ T` is a solid angle and has a closed form.

* `corner`: `arctan (((a·b)|r|² − (a·r)(b·r))/(|r| · r·(a × b)))`, `r = lin …`; `corner_x`, `edge_y`: its derivative in both variables is Gauss's element. **`wires_exact`**: so the integral is the alternating sum of the
  four corners.
* **`two_wires`**: when the wires pass each other the integral tends to `2π` from one side and to `−2π` from the other, with the sign of `c · (a × b)`: the directions from one wire to the other fill half the sky, and it changes over.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology

/-- From a point of the second wire to a point of the first. -/
def lin (c a b : V3) (s x y : ℝ) : V3 := fun i => s * c i + x * a i - y * b i

variable {c a b : V3}

theorem lin_det (s x y : ℝ) : det3 (lin c a b s x y) a b = s * det3 c a b := by simp only [det3, lin]; ring

theorem lin_ne (hD : det3 c a b ≠ 0) {s : ℝ} (hs : s ≠ 0) (x y : ℝ) : lin c a b s x y ≠ 0 := fun h => by
  have := lin_det (c := c) (a := a) (b := b) s x y
  rw [h, show det3 0 a b = 0 by simp [det3]] at this
  exact mul_ne_zero hs hD this.symm

theorem lin_x (s x y : ℝ) : HasDerivAt (fun x => lin c a b s x y) a x := hasDerivAt_pi.2 fun i => by
  simpa [lin] using (((hasDerivAt_id x).mul_const (a i)).const_add (s * c i)).sub_const (y * b i)

theorem lin_y (s x y : ℝ) : HasDerivAt (fun y => lin c a b s x y) (-b) y := hasDerivAt_pi.2 fun i => by
  simpa [lin] using ((hasDerivAt_id y).mul_const (b i)).const_sub (s * c i + x * a i)

/-- `|v|²|r|² − (v·r)²`, the square of the area of `v` and `r`. -/
def area (v r : V3) : ℝ := nsq v * nsq r - dot3 v r ^ 2

theorem area_pos {v r w : V3} (h : det3 r w v ≠ 0) : 0 < area v r := by
  have e : area v r = (v 1 * r 2 - v 2 * r 1) ^ 2 + (v 2 * r 0 - v 0 * r 2) ^ 2 + (v 0 * r 1 - v 1 * r 0) ^ 2 := by simp only [area, nsq, dot3]; ring
  refine lt_of_le_of_ne (by rw [e]; positivity) fun h0 => h ?_
  rw [e] at h0
  have s0 := sq_nonneg (v 1 * r 2 - v 2 * r 1); have s1 := sq_nonneg (v 2 * r 0 - v 0 * r 2); have s2 := sq_nonneg (v 0 * r 1 - v 1 * r 0)
  have k0 : v 1 * r 2 - v 2 * r 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have k1 : v 2 * r 0 - v 0 * r 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have k2 : v 0 * r 1 - v 1 * r 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  simp only [det3]; linear_combination w 0 * k0 + w 1 * k1 + w 2 * k2

/-- The primitive along the second wire. -/
def edge (c a b : V3) (s x y : ℝ) : ℝ := -(s * det3 c a b * dot3 b (lin c a b s x y)) / (len (lin c a b s x y) * area b (lin c a b s x 0))

/-- **The primitive in both variables.** -/
def corner (c a b : V3) (s x y : ℝ) : ℝ :=
  Real.arctan ((dot3 a b * nsq (lin c a b s x y) - dot3 a (lin c a b s x y) * dot3 b (lin c a b s x y)) / (len (lin c a b s x y) * (s * det3 c a b)))

theorem area_lin (s x y : ℝ) : area b (lin c a b s x y) = area b (lin c a b s x 0) := by simp only [area, nsq, dot3, lin]; ring

theorem edge_y (hD : det3 c a b ≠ 0) {s : ℝ} (hs : s ≠ 0) (x y : ℝ) : HasDerivAt (fun y => edge c a b s x y) (W (lin c a b s x y) a b) y := by
  have hn := lin_ne hD hs x y
  have hl : 0 < len (lin c a b s x y) := Real.sqrt_pos.2 (nsq_pos hn)
  have hA : 0 < area b (lin c a b s x 0) := area_pos (w := a) (by rw [lin_det]; exact mul_ne_zero hs hD)
  have d1 := len_deriv (lin_y (c := c) (a := a) (b := b) s x y) hl
  have d2 := dot_deriv b (lin_y (c := c) (a := a) (b := b) s x y)
  refine ((d2.const_mul (s * det3 c a b)).fun_neg.fun_div (d1.mul_const (area b (lin c a b s x 0))) (by positivity)).congr_deriv ?_
  rw [W, lin_det]
  have e := area_lin (c := c) (a := a) (b := b) s x y
  rw [← e] at hA ⊢
  have hl2 := len_sq (lin c a b s x y)
  have n1 : dot3 (lin c a b s x y) (-b) = -dot3 b (lin c a b s x y) := by simp only [dot3, Pi.neg_apply]; ring
  have n2 : dot3 b (-b) = -nsq b := by simp only [dot3, nsq, Pi.neg_apply]; ring
  rw [n1, n2]
  change _ = _ / len (lin c a b s x y) ^ 3
  generalize hAd : area b (lin c a b s x y) = A at *
  rw [area, ← hl2] at hAd
  generalize len (lin c a b s x y) = N at *
  generalize dot3 b (lin c a b s x y) = q at *
  field_simp
  linear_combination hAd

theorem corner_x (hD : det3 c a b ≠ 0) {s : ℝ} (hs : s ≠ 0) (x y : ℝ) : HasDerivAt (fun x => corner c a b s x y) (edge c a b s x y) x := by
  have hn := lin_ne hD hs x y
  have hl : 0 < len (lin c a b s x y) := Real.sqrt_pos.2 (nsq_pos hn)
  have hΔ : s * det3 c a b ≠ 0 := mul_ne_zero hs hD
  have hA : 0 < area b (lin c a b s x y) := area_pos (w := a) (by rw [lin_det]; exact hΔ)
  have hB : 0 < area a (lin c a b s x y) := area_pos (w := b) (by
    have : det3 (lin c a b s x y) b a = -(s * det3 c a b) := by rw [← lin_det (c := c) (a := a) (b := b) s x y]; simp only [det3]; ring
    rw [this]; exact neg_ne_zero.2 hΔ)
  have r := hasDerivAt_pi.1 (lin_x (c := c) (a := a) (b := b) s x y)
  have d0 : HasDerivAt (fun x => nsq (lin c a b s x y)) (2 * dot3 a (lin c a b s x y)) x := by
    unfold nsq dot3
    exact ((((r 0).fun_pow 2).add ((r 1).fun_pow 2)).add ((r 2).fun_pow 2)).congr_deriv (by push_cast; ring)
  have d1 := len_deriv (lin_x (c := c) (a := a) (b := b) s x y) hl
  have da := dot_deriv a (lin_x (c := c) (a := a) (b := b) s x y)
  have db := dot_deriv b (lin_x (c := c) (a := a) (b := b) s x y)
  refine (((d0.const_mul (dot3 a b)).fun_sub (da.fun_mul db)).fun_div (d1.mul_const (s * det3 c a b)) (mul_ne_zero hl.ne' hΔ)).arctan.congr_deriv ?_
  have hl2 := len_sq (lin c a b s x y)
  have g : (s * det3 c a b) ^ 2 = nsq a * nsq b * nsq (lin c a b s x y) + 2 * dot3 a b * dot3 a (lin c a b s x y) * dot3 b (lin c a b s x y) - nsq a * dot3 b (lin c a b s x y) ^ 2 -
      nsq b * dot3 a (lin c a b s x y) ^ 2 - nsq (lin c a b s x y) * dot3 a b ^ 2 := by
    rw [← lin_det (c := c) (a := a) (b := b) s x y]; simp only [det3, dot3, nsq]; ring
  have n1 : dot3 (lin c a b s x y) a = dot3 a (lin c a b s x y) := by simp only [dot3]; ring
  have n2 : dot3 a a = nsq a := by simp only [dot3, nsq]; ring
  have n3 : dot3 b a = dot3 a b := by simp only [dot3]; ring
  rw [edge, ← area_lin (c := c) (a := a) (b := b) s x y, n1, n2, n3]
  have hA' : area b (lin c a b s x y) = nsq b * len (lin c a b s x y) ^ 2 - dot3 b (lin c a b s x y) ^ 2 := by rw [area, hl2]
  have hB' : area a (lin c a b s x y) = nsq a * len (lin c a b s x y) ^ 2 - dot3 a (lin c a b s x y) ^ 2 := by rw [area, hl2]
  rw [← hl2] at g ⊢
  generalize area b (lin c a b s x y) = A at *
  generalize area a (lin c a b s x y) = B at *
  generalize len (lin c a b s x y) = N at *
  generalize dot3 a (lin c a b s x y) = p at *
  generalize dot3 b (lin c a b s x y) = q at *
  generalize s * det3 c a b = Δ at *
  generalize dot3 a b = m at *
  have gram : N ^ 2 * Δ ^ 2 + (m * N ^ 2 - p * q) ^ 2 = B * A := by rw [hA', hB']; linear_combination N ^ 2 * g
  have pos : 0 < N ^ 2 * Δ ^ 2 + (m * N ^ 2 - p * q) ^ 2 := by rw [gram]; positivity
  have one : 1 + ((m * N ^ 2 - p * q) / (N * Δ)) ^ 2 = B * A / (N ^ 2 * Δ ^ 2) := by rw [← gram]; field_simp
  rw [one]
  have hA0 := hA.ne'
  have hB0 := hB.ne'
  field_simp
  linear_combination q * hB'

/-- The part of Gauss's integral over `|x|, |y| ≤ T`. -/
def wires (c a b : V3) (T s : ℝ) : ℝ := ∫ x in (-T)..T, ∫ y in (-T)..T, W (lin c a b s x y) a b

theorem lin_cont (c a b : V3) : Continuous fun p : ℝ × ℝ × ℝ => lin c a b p.1 p.2.1 p.2.2 := continuous_pi fun i => by unfold lin; fun_prop

/-- **The integral is the alternating sum of the corners.** -/
theorem wires_exact (hD : det3 c a b ≠ 0) (T : ℝ) {s : ℝ} (hs : s ≠ 0) : wires c a b T s = corner c a b s T T - corner c a b s (-T) T - (corner c a b s T (-T) - corner c a b s (-T) (-T)) := by
  have cy : ∀ x, Continuous fun y => W (lin c a b s x y) a b := fun x =>
    W_cont ((lin_cont c a b).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) continuous_const continuous_const fun y => lin_ne hD hs x y
  have ce : ∀ y, Continuous fun x => edge c a b s x y := fun y => by
    have l1 : ∀ y, Continuous fun x => lin c a b s x y := fun y => (lin_cont c a b).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have a1 : Continuous fun x => area b (lin c a b s x 0) := by
      have := l1 0
      unfold area
      exact (continuous_const.mul ((len_cont.comp this).pow 2 |>.congr fun x => len_sq _)).sub ((dot3_cont.comp (continuous_const.prodMk this)).pow 2)
    exact ((continuous_const.mul (dot3_cont.comp (continuous_const.prodMk (l1 y)))).neg).div ((len_cont.comp (l1 y)).mul a1) fun x =>
      (mul_pos (Real.sqrt_pos.2 (nsq_pos (lin_ne hD hs x y))) (area_pos (w := a) (by rw [lin_det]; exact mul_ne_zero hs hD))).ne'
  have i1 : ∀ x, ∫ y in (-T)..T, W (lin c a b s x y) a b = edge c a b s x T - edge c a b s x (-T) := fun x =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => edge_y hD hs x y) ((cy x).intervalIntegrable _ _)
  have i2 : ∀ y, ∫ x in (-T)..T, edge c a b s x y = corner c a b s T y - corner c a b s (-T) y := fun y =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => corner_x hD hs x y) ((ce y).intervalIntegrable _ _)
  simp only [wires, i1]
  rw [intervalIntegral.integral_sub ((ce T).intervalIntegrable _ _) ((ce (-T)).intervalIntegrable _ _), i2, i2]

/-! ## The limit -/

/-- The sign, `1` or `−1`. -/
def sgn (D : ℝ) : ℝ := if 0 < D then 1 else -1

theorem arctan_side {f : ℝ → ℝ} {L : ℝ} (hf : ContinuousAt f 0) (h0 : f 0 = L) (hL : L ≠ 0) :
    Tendsto (fun s => Real.arctan (f s * s⁻¹)) (𝓝[>] 0) (𝓝 (sgn L * (Real.pi / 2))) ∧ Tendsto (fun s => Real.arctan (f s * s⁻¹)) (𝓝[<] 0) (𝓝 (-(sgn L * (Real.pi / 2)))) := by
  have t : Tendsto f (𝓝 0) (𝓝 L) := by rw [← h0]; exact hf
  have r := t.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have l := t.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have top := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have bot := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
  rcases lt_or_gt_of_ne hL with h | h
  · rw [sgn, if_neg (not_lt.2 h.le), neg_one_mul, neg_neg]
    have b2 : Tendsto (fun s => Real.arctan (f s * s⁻¹)) (𝓝[>] 0) (𝓝 (-(Real.pi / 2))) := bot.comp (r.neg_mul_atTop h tendsto_inv_nhdsGT_zero)
    exact ⟨b2, top.comp (l.neg_mul_atBot h tendsto_inv_nhdsLT_zero)⟩
  · rw [sgn, if_pos h, one_mul]
    exact ⟨top.comp (r.pos_mul_atTop h tendsto_inv_nhdsGT_zero), bot.comp (l.pos_mul_atBot h tendsto_inv_nhdsLT_zero)⟩

theorem corner_limit (hD : det3 c a b ≠ 0) {x y : ℝ} (hxy : x * y ≠ 0) :
    Tendsto (fun s => corner c a b s x y) (𝓝[>] 0) (𝓝 (sgn (x * y) * sgn (det3 c a b) * (Real.pi / 2))) ∧
    Tendsto (fun s => corner c a b s x y) (𝓝[<] 0) (𝓝 (-(sgn (x * y) * sgn (det3 c a b) * (Real.pi / 2)))) := by
  have hab : 0 < area a b := area_pos (w := c) (by
    have : det3 b c a = det3 c a b := by simp only [det3]; ring
    rwa [this])
  have h0 : lin c a b 0 x y ≠ 0 := fun h => by
    have e : area a b * x ^ 2 = area b (lin c a b 0 x y) := by simp only [area, nsq, dot3, lin]; ring
    rw [h] at e
    have : area b 0 = 0 := by simp [area, nsq, dot3]
    rw [this] at e
    exact (mul_pos hab (by have := left_ne_zero_of_mul hxy; positivity)).ne' e
  have hl : 0 < len (lin c a b 0 x y) := Real.sqrt_pos.2 (nsq_pos h0)
  have cl : Continuous fun s => lin c a b s x y := (lin_cont c a b).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  let f : ℝ → ℝ := fun s => (dot3 a b * nsq (lin c a b s x y) - dot3 a (lin c a b s x y) * dot3 b (lin c a b s x y)) / (len (lin c a b s x y) * det3 c a b)
  have hf : ContinuousAt f 0 := by
    have n : Continuous fun s => nsq (lin c a b s x y) := ((len_cont.comp cl).pow 2).congr fun s => len_sq _
    have d : ∀ v : V3, Continuous fun s => dot3 v (lin c a b s x y) := fun v => dot3_cont.comp (continuous_const.prodMk cl)
    exact ((continuous_const.mul n).sub ((d a).mul (d b))).continuousAt.div ((len_cont.comp cl).mul continuous_const).continuousAt (mul_ne_zero hl.ne' hD)
  have f0 : f 0 = x * y * area a b / (len (lin c a b 0 x y) * det3 c a b) := by
    simp only [f]; congr 1; simp only [area, nsq, dot3, lin]; ring
  have hL : x * y * area a b / (len (lin c a b 0 x y) * det3 c a b) ≠ 0 := div_ne_zero (mul_ne_zero hxy hab.ne') (mul_ne_zero hl.ne' hD)
  have sg : sgn (x * y * area a b / (len (lin c a b 0 x y) * det3 c a b)) = sgn (x * y) * sgn (det3 c a b) := by
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hD with h2 | h2
    · rw [sgn, sgn, sgn, if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h2.le), if_pos (div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 hab) (mul_neg_of_pos_of_neg hl h2))]; norm_num
    · rw [sgn, sgn, sgn, if_neg (not_lt.2 h1.le), if_pos h2, if_neg (not_lt.2 (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 hab) (mul_pos hl h2)).le)]; norm_num
    · rw [sgn, sgn, sgn, if_pos h1, if_neg (not_lt.2 h2.le), if_neg (not_lt.2 (div_neg_of_pos_of_neg (mul_pos h1 hab) (mul_neg_of_pos_of_neg hl h2)).le)]; norm_num
    · rw [sgn, sgn, sgn, if_pos h1, if_pos h2, if_pos (div_pos (mul_pos h1 hab) (mul_pos hl h2))]; norm_num
  have t := arctan_side hf f0 hL
  rw [sg] at t
  have e : (fun s => corner c a b s x y) = fun s => Real.arctan (f s * s⁻¹) := funext fun s => by
    simp only [corner, f]; congr 1; rw [← div_eq_mul_inv, div_div]; congr 1; ring
  rw [e]; exact t

/-- **When two straight wires pass each other the integral changes from `−2π` to `2π`**, times the sign of `c · (a × b)`. -/
theorem two_wires (hD : det3 c a b ≠ 0) {T : ℝ} (hT : 0 < T) :
    Tendsto (wires c a b T) (𝓝[>] 0) (𝓝 (2 * Real.pi * sgn (det3 c a b))) ∧ Tendsto (wires c a b T) (𝓝[<] 0) (𝓝 (-(2 * Real.pi * sgn (det3 c a b)))) := by
  have p : (0 : ℝ) < T * T := by positivity
  have k1 := corner_limit hD (x := T) (y := T) p.ne'
  have k2 := corner_limit hD (x := -T) (y := T) (by nlinarith)
  have k3 := corner_limit hD (x := T) (y := -T) (by nlinarith)
  have k4 := corner_limit hD (x := -T) (y := -T) (by nlinarith)
  rw [show sgn (T * T) = 1 from if_pos p] at k1
  rw [show sgn (-T * T) = -1 from if_neg (by nlinarith)] at k2
  rw [show sgn (T * -T) = -1 from if_neg (by nlinarith)] at k3
  rw [show sgn (-T * -T) = 1 from if_pos (by nlinarith)] at k4
  constructor
  · have k := (k1.1.sub k2.1).sub (k3.1.sub k4.1)
    refine (k.congr' ?_).trans (le_of_eq (by congr 1; ring))
    filter_upwards [self_mem_nhdsWithin] with s hs using (wires_exact hD T (ne_of_gt hs)).symm
  · have k := (k1.2.sub k2.2).sub (k3.2.sub k4.2)
    refine (k.congr' ?_).trans (le_of_eq (by congr 1; ring))
    filter_upwards [self_mem_nhdsWithin] with s hs using (wires_exact hD T (ne_of_lt hs)).symm

end RH.HopfLink
