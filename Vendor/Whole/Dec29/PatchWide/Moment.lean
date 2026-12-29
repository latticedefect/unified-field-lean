import Vendor.Whole.Dec25.PatchGap.TwoSpin

/-!
# The second moment of a component, weighted with the length

Tom, 2026-12-29: "Raise 2/5".

`v` a unit vector in a field `h` (`RH.PatchGap.IsSpin`), `m = mn h` its mean, `Y = v − m`.

* `mean_le_half`, `var_le`, `norm_dev_le`: the facts of `RH.PatchGap` on the mean, the variance and the length of `Y`, for `‖h‖ ≤ 121/50` in place of `11/5`.
* `moment_dir`: the derivative of a moment along any direction of the field; so the moments with one factor `⟪h, v⟫` (`along`).
* **`var_len`**: `∫ ⟪x, Y⟫² ‖Y‖² ≤ ‖x‖²/4`, the value with no field. With this weight the second order of the coupling of two spins is bounded as an operator (`Spin.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchWide

open MeasureTheory Filter Topology RH.PatchGap
open scoped InnerProductSpace

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : G → E} (H : IsSpin μ v)

/-! ## The mean, the variance and the length -/

omit [IsProbabilityMeasure μ] in
theorem mean_le_half {h : E} (hh : ‖h‖ ≤ 121 / 50) : ‖mn h‖ ≤ 1 / 2 := by
  have hr := ratios (sq4 h)
  have h0 := norm_nonneg h
  set r := ‖h‖ / 2 with hrd
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 121 / 100 := by linarith
  have es : ‖h‖ ^ 2 / 4 = r ^ 2 := by rw [hrd]; ring
  have h1 := mul_le_mul_of_nonneg_left hr.a_le' r0
  rw [es] at h1
  have h2 : r * (6 + r ^ 2 / 2) ≤ 1 / 2 * (12 + 3 * r ^ 2) := by nlinarith [mul_nonneg r0 r0, sq_nonneg (r - 1), mul_nonneg (sub_nonneg.2 r1) (sq_nonneg r)]
  have h3 : 0 < 12 + 3 * r ^ 2 := by positivity
  have h4 : r * rA (r ^ 2) ≤ 1 / 2 := le_of_mul_le_mul_right (by linarith) h3
  rw [mn, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.a0 zero_le_two), es]
  linarith [show rA (r ^ 2) / 2 * ‖h‖ = r * rA (r ^ 2) by rw [hrd]; ring]

theorem s_le {h : E} (hh : ‖h‖ ≤ 121 / 50) : ‖h‖ ^ 2 / 4 ≤ 147 / 100 := by nlinarith [norm_nonneg h]

include H

theorem norm_dev_le {h : E} (hh : ‖h‖ ≤ 121 / 50) (g : G) : ‖v g - mn h‖ ≤ 3 / 2 := by
  have := norm_sub_le (v g) (mn h)
  rw [H.one] at this
  linarith [mean_le_half hh]

theorem var_unit {e : E} (he : ‖e‖ = 1) {h : E} (hh : ‖h‖ ≤ 121 / 50) : ∫ g, ⟪e, v g - mn h⟫_ℝ ^ 2 * Real.exp ⟪h, v g⟫_ℝ ∂μ ≤ 1 / 4 * J 1 (‖h‖ ^ 2 / 4) := by
  obtain ⟨m0, m1, m2, -, -⟩ := moments H he h
  have hr := ratios (sq4 h)
  have hp := J_pos 1 (sq4 h)
  have key := hr.var_le ((s_le hh).trans (by norm_num)) (sq_nonneg ⟪h, e⟫_ℝ)
  have := poly4 H e h (⟪e, mn h⟫_ℝ ^ 2) (-2 * ⟪e, mn h⟫_ℝ) 1 0 0
  rw [m0, m1, m2] at this
  have e1 : ⟪e, mn h⟫_ℝ = rA (‖h‖ ^ 2 / 4) / 2 * ⟪h, e⟫_ℝ := by rw [mn, real_inner_smul_right, real_inner_comm]
  have e2 : J 2 (‖h‖ ^ 2 / 4) = rA (‖h‖ ^ 2 / 4) * J 1 (‖h‖ ^ 2 / 4) := (div_mul_cancel₀ _ hp.ne').symm
  have e3 : J 3 (‖h‖ ^ 2 / 4) = rB (‖h‖ ^ 2 / 4) * J 1 (‖h‖ ^ 2 / 4) := (div_mul_cancel₀ _ hp.ne').symm
  calc _ = ∫ g, (⟪e, mn h⟫_ℝ ^ 2 + -2 * ⟪e, mn h⟫_ℝ * ⟪e, v g⟫_ℝ + 1 * ⟪e, v g⟫_ℝ ^ 2 + 0 * ⟪e, v g⟫_ℝ ^ 3 + 0 * ⟪e, v g⟫_ℝ ^ 4) * Real.exp ⟪h, v g⟫_ℝ ∂μ := by congr 1; funext g; rw [inner_sub_right]; ring
    _ = (rA (‖h‖ ^ 2 / 4) / 2 + ⟪h, e⟫_ℝ ^ 2 / 4 * (rB (‖h‖ ^ 2 / 4) - rA (‖h‖ ^ 2 / 4) ^ 2)) * J 1 (‖h‖ ^ 2 / 4) := by rw [this, e1, e2, e3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right key hp.le

theorem var_le (x : E) {h : E} (hh : ‖h‖ ≤ 121 / 50) : ∫ g, ⟪x, v g - mn h⟫_ℝ ^ 2 * Real.exp ⟪h, v g⟫_ℝ ∂μ ≤ ‖x‖ ^ 2 / 4 * J 1 (‖h‖ ^ 2 / 4) := by
  rcases dir x with rfl | ⟨e, he, hx⟩
  · simp
  · have := mul_le_mul_of_nonneg_left (var_unit H he hh) (sq_nonneg ‖x‖)
    rw [← integral_const_mul] at this
    calc _ = ∫ g, ‖x‖ ^ 2 * (⟪e, v g - mn h⟫_ℝ ^ 2 * Real.exp ⟪h, v g⟫_ℝ) ∂μ := by
          congr 1; funext g; conv_lhs => rw [hx, real_inner_smul_left]
          ring
      _ ≤ _ := this.trans (le_of_eq (by ring))

/-! ## The moments with one factor along the field -/

theorem moment_dir (n : ℕ) (e h p : E) : HasDerivAt (fun t : ℝ => Mo μ v n e (h + t • p)) (∫ g, ⟪e, v g⟫_ℝ ^ n * ⟪p, v g⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ ∂μ) 0 := by
  have hv := H.cont
  have hc : ∀ t : ℝ, Continuous fun g => ⟪e, v g⟫_ℝ ^ n * Real.exp ⟪h + t • p, v g⟫_ℝ := fun t => by fun_prop
  have hc' : Continuous fun g => ⟪e, v g⟫_ℝ ^ n * ⟪p, v g⟫_ℝ * Real.exp ⟪h + (0 : ℝ) • p, v g⟫_ℝ := by fun_prop
  have hb : ∀ (x : E) (g : G), |⟪x, v g⟫_ℝ| ≤ ‖x‖ := fun x g => by
    have := abs_real_inner_le_norm x (v g); rwa [H.one, mul_one] at this
  have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun (t : ℝ) g => ⟪e, v g⟫_ℝ ^ n * Real.exp ⟪h + t • p, v g⟫_ℝ)
    (F' := fun (t : ℝ) g => ⟪e, v g⟫_ℝ ^ n * ⟪p, v g⟫_ℝ * Real.exp ⟪h + t • p, v g⟫_ℝ) (x₀ := 0)
    (bound := fun _ => ‖e‖ ^ n * ‖p‖ * Real.exp (‖h‖ + ‖p‖)) (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable) (intg H (hc 0)) hc'.aestronglyMeasurable
    (Eventually.of_forall fun g t ht => ?_) (integrable_const _) (Eventually.of_forall fun g t _ => ?_)
  · have h2 := h1.2
    simp only [zero_smul, add_zero] at h2
    exact h2
  · have ht' : |t| ≤ 1 := by rw [← Real.norm_eq_abs]; exact (mem_ball_zero_iff.1 ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Real.abs_exp]
    refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hb e g) _) (hb p g) (abs_nonneg _) (by positivity)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    refine (le_abs_self _).trans ((hb _ g).trans ((norm_add_le _ _).trans ?_))
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right ht' (norm_nonneg p)
    linarith
  · have e1 : ∀ t : ℝ, ⟪h + t • p, v g⟫_ℝ = ⟪h, v g⟫_ℝ + t * ⟪p, v g⟫_ℝ := fun t => by rw [inner_add_left, real_inner_smul_left]
    simp only [e1]
    have h3 : HasDerivAt (fun t : ℝ => ⟪h, v g⟫_ℝ + t * ⟪p, v g⟫_ℝ) ⟪p, v g⟫_ℝ t := by
      simpa using ((hasDerivAt_id t).mul_const ⟪p, v g⟫_ℝ).const_add ⟪h, v g⟫_ℝ
    exact (h3.exp.const_mul (⟪e, v g⟫_ℝ ^ n)).congr_deriv (by ring)

omit H in
theorem deriv_scale (h : E) (j : ℕ) : HasDerivAt (fun t : ℝ => J j (‖h + t • h‖ ^ 2 / 4)) (2 * (‖h‖ ^ 2 / 4) * J (j + 1) (‖h‖ ^ 2 / 4)) 0 := by
  have e : ∀ t : ℝ, ‖h + t • h‖ ^ 2 / 4 = (1 + t) ^ 2 * (‖h‖ ^ 2 / 4) := fun t => by
    rw [show h + t • h = (1 + t) • h by rw [add_smul, one_smul], norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp only [e]
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * (‖h‖ ^ 2 / 4)) (2 * (‖h‖ ^ 2 / 4)) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖h‖ ^ 2 / 4)).congr_deriv ?_
    simp
  have h2 := hasDerivAt_J j ((1 + (0 : ℝ)) ^ 2 * (‖h‖ ^ 2 / 4))
  refine (h2.comp (0 : ℝ) h1).congr_deriv ?_
  rw [add_zero, one_pow, one_mul]; ring

/-- **The moments `1`, `⟪e, v⟫`, `⟪e, v⟫²` with one factor `⟪h, v⟫`.** -/
theorem along {e : E} (he : ‖e‖ = 1) (h : E) :
    ∫ g, ⟪h, v g⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ ∂μ = 2 * (‖h‖ ^ 2 / 4) * J 2 (‖h‖ ^ 2 / 4) ∧
    ∫ g, ⟪e, v g⟫_ℝ * ⟪h, v g⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ ∂μ = ⟪h, e⟫_ℝ / 2 * J 2 (‖h‖ ^ 2 / 4) + ⟪h, e⟫_ℝ * (‖h‖ ^ 2 / 4) * J 3 (‖h‖ ^ 2 / 4) ∧
    ∫ g, ⟪e, v g⟫_ℝ ^ 2 * ⟪h, v g⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ ∂μ =
      (‖h‖ ^ 2 / 4) * J 3 (‖h‖ ^ 2 / 4) + ⟪h, e⟫_ℝ ^ 2 / 2 * J 3 (‖h‖ ^ 2 / 4) + ⟪h, e⟫_ℝ ^ 2 / 2 * (‖h‖ ^ 2 / 4) * J 4 (‖h‖ ^ 2 / 4) := by
  have m0 : ∀ k : E, Mo μ v 0 e k = J 1 (‖k‖ ^ 2 / 4) := fun k => (moments H he k).1
  have m1 : ∀ k : E, Mo μ v 1 e k = ⟪k, e⟫_ℝ / 2 * J 2 (‖k‖ ^ 2 / 4) := fun k => (moments H he k).2.1
  have m2 : ∀ k : E, Mo μ v 2 e k = J 2 (‖k‖ ^ 2 / 4) / 2 + ⟪k, e⟫_ℝ ^ 2 / 4 * J 3 (‖k‖ ^ 2 / 4) := fun k => (moments H he k).2.2.1
  have z : h + (0 : ℝ) • h = h := by rw [zero_smul, add_zero]
  have dX : HasDerivAt (fun t : ℝ => ⟪h + t • h, e⟫_ℝ) ⟪h, e⟫_ℝ 0 := by
    have e1 : ∀ t : ℝ, ⟪h + t • h, e⟫_ℝ = ⟪h, e⟫_ℝ + t * ⟪h, e⟫_ℝ := fun t => by rw [inner_add_left, real_inner_smul_left]
    simp only [e1]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪h, e⟫_ℝ).const_add ⟪h, e⟫_ℝ
  refine ⟨?_, ?_, ?_⟩
  · have a := moment_dir H 0 e h h
    simp only [m0, pow_zero, one_mul] at a
    exact a.unique (deriv_scale h 1)
  · have a := moment_dir H 1 e h h
    simp only [m1, pow_one] at a
    refine (a.unique ((dX.div_const 2).mul (deriv_scale h 2))).trans ?_
    rw [z]; ring
  · have a := moment_dir H 2 e h h
    simp only [m2] at a
    refine (a.unique (((deriv_scale h 2).div_const 2).add (((dX.pow 2).div_const 4).mul (deriv_scale h 3)))).trans ?_
    simp only [z]; norm_num; ring

omit H in
theorem quartic {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1 / 10) : -(1 / 16) + 1 / 8 * u + 23 / 4 * u ^ 2 - 39 / 2 * u ^ 3 + 18 * u ^ 4 ≤ 0 := by
  have h1 : 0 ≤ (1 / 10 - u) * (398 / 100 - 177 / 10 * u) := mul_nonneg (by linarith) (by linarith)
  have h2 := mul_nonneg u0 h1
  have h3 : 0 ≤ u ^ 3 * (1 / 10 - u) := mul_nonneg (by positivity) (by linarith)
  linarith [show u * ((1 / 10 - u) * (398 / 100 - 177 / 10 * u)) = 398 / 1000 * u - 23 / 4 * u ^ 2 + 177 / 10 * u ^ 3 by ring, show u ^ 3 * (1 / 10 - u) = u ^ 3 / 10 - u ^ 4 by ring]

omit H in
/-- The value of the weighted moment, in the ratios, is at most `1/4`. -/
theorem ratio_bound {s a b c d W : ℝ} (h : Ratios s a b c d) (hs : s ≤ 147 / 100) (hW : 0 ≤ W) (hW4 : W ≤ 4 * s) :
    (1 + a ^ 2 * s) * (a / 2 + W * b / 4) - (1 + a ^ 2 * s) * (a ^ 2 * W / 4) - a * (s * b + W * b / 2 + W * s * c / 2) + a ^ 2 * W * (a / 2 + s * b) - a ^ 4 * W * s / 2 ≤ 1 / 4 := by
  have e1 := h.e1
  have e2 := h.e2
  have hb3 := h.b_le
  have hbg := h.b_ge
  have ha0 := h.a0
  have hb0 := h.b0
  have hs0 := h.s0
  set u := 1 / 2 - a with hu
  have hsb : s * b = 2 * u := by rw [hu]; linarith
  have ha : a = 1 / 2 - u := by rw [hu]; ring
  have u0 : 0 ≤ u := by linarith [mul_nonneg hs0 hb0]
  have b1 : 6 * b ≤ 1 - 2 * u := by linarith
  have b2 : 1 ≤ 6 * b + 3 * u := by
    have e3 : b * (6 + 3 / 2 * s) = 6 * b + 3 / 2 * (s * b) := by ring
    rw [e3, hsb] at hbg; linarith
  have u1 : u ≤ 1 / 10 := by linarith [mul_le_mul_of_nonneg_right hs hb0]
  have a1 : 2 / 5 ≤ a := by linarith
  have a2 : a ≤ 1 / 2 := by linarith
  -- the two ends of the range of `W`
  have r0 : -b / 4 + a ^ 3 / 2 - a * b ≤ 0 := by
    have h1 : a * a ≤ 1 / 2 * (1 / 2) := mul_le_mul a2 a2 ha0 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 ha0
    have h3 := mul_nonneg ha0 (by linarith : 0 ≤ 6 * b + 3 * u - 1)
    have h4 := mul_le_mul_of_nonneg_left u1 ha0
    linarith [show a * (a * a) = a ^ 3 by ring, show a * (6 * b + 3 * u - 1) = 6 * (a * b) + 3 * (a * u) - a by ring]
  have r1 : 3 / 4 * b - a - a ^ 2 + 5 / 2 * a ^ 3 + 3 * a * b + 2 * a * u + 10 * a ^ 2 * u - 3 * a ^ 4 * s ≤ 0 := by
    have q1 : 6 * u ≤ a * s := by linarith [mul_le_mul_of_nonneg_left hb3 hs0, show s * (3 * b) = 3 * (s * b) by ring, mul_comm a s]
    have q2 : 18 * a ^ 3 * u ≤ 3 * a ^ 4 * s := by
      have := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ 3 * a ^ 3)
      linarith [show 3 * a ^ 3 * (6 * u) = 18 * a ^ 3 * u by ring, show 3 * a ^ 3 * (a * s) = 3 * a ^ 4 * s by ring]
    have q3 : 3 / 4 * b + 3 * a * b ≤ 3 / 8 - 3 / 4 * u - 1 / 2 * u + 3 / 2 * u ^ 2 := by
      have h1 : 3 / 4 * b + 3 * a * b = 9 / 4 * b - 3 * b * u := by rw [ha]; ring
      have h2 : u * (1 - 3 * u) ≤ u * (6 * b) := mul_le_mul_of_nonneg_left (by linarith) u0
      rw [h1]; linarith
    have q4 : -a - a ^ 2 + 5 / 2 * a ^ 3 + 2 * a * u + 10 * a ^ 2 * u - 18 * a ^ 3 * u = -(7 / 16) + 11 / 8 * u + 17 / 4 * u ^ 2 - 39 / 2 * u ^ 3 + 18 * u ^ 4 := by rw [ha]; ring
    linarith [quartic u0 u1]
  have key : (1 + a ^ 2 * s) * (a / 2 + W * b / 4) - (1 + a ^ 2 * s) * (a ^ 2 * W / 4) - a * (s * b + W * b / 2 + W * s * c / 2) + a ^ 2 * W * (a / 2 + s * b) - a ^ 4 * W * s / 2 - 1 / 4 =
      (s - W / 4) * (-b / 4 + a ^ 3 / 2 - a * b) + W / 4 * (3 / 4 * b - a - a ^ 2 + 5 / 2 * a ^ 3 + 3 * a * b + 2 * a * u + 10 * a ^ 2 * u - 3 * a ^ 4 * s) := by
    rw [hu]
    linear_combination (-(1 / 4) - 5 / 4 * a ^ 2 * W) * e1 + a * W / 2 * e2
  have k1 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ s - W / 4) r0
  have k2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ W / 4) r1
  linarith

/-- **The second moment of a component, weighted with the square of the length.** -/
theorem var_len (x : E) {h : E} (hh : ‖h‖ ≤ 121 / 50) : ∫ g, ⟪x, v g - mn h⟫_ℝ ^ 2 * ‖v g - mn h‖ ^ 2 * Real.exp ⟪h, v g⟫_ℝ ∂μ ≤ ‖x‖ ^ 2 / 4 * J 1 (‖h‖ ^ 2 / 4) := by
  have hv := H.cont
  have unit : ∀ e : E, ‖e‖ = 1 → ∫ g, ⟪e, v g - mn h⟫_ℝ ^ 2 * ‖v g - mn h‖ ^ 2 * Real.exp ⟪h, v g⟫_ℝ ∂μ ≤ 1 / 4 * J 1 (‖h‖ ^ 2 / 4) := fun e he => by
    obtain ⟨m0, m1, m2, -, -⟩ := moments H he h
    obtain ⟨l0, l1, l2⟩ := along H he h
    have hr := ratios (sq4 h)
    have hp := J_pos 1 (sq4 h)
    set s := ‖h‖ ^ 2 / 4 with hsd
    set y := ⟪h, e⟫_ℝ with hyd
    have hy : y ^ 2 ≤ 4 * s := by
      have h1 := abs_real_inner_le_norm h e
      rw [he, mul_one] at h1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      rw [hsd]; linarith
    have key := ratio_bound hr (s_le hh) (sq_nonneg y) hy
    have e1 : ⟪e, mn h⟫_ℝ = rA s / 2 * y := by rw [mn, real_inner_smul_right, real_inner_comm]
    have e2 : J 2 s = rA s * J 1 s := (div_mul_cancel₀ _ hp.ne').symm
    have e3 : J 3 s = rB s * J 1 s := (div_mul_cancel₀ _ hp.ne').symm
    have e4 : J 4 s = rC s * J 1 s := (div_mul_cancel₀ _ hp.ne').symm
    have eN : ∀ g, ‖v g - mn h‖ ^ 2 = (1 + rA s ^ 2 * s) - rA s * ⟪h, v g⟫_ℝ := fun g => by
      rw [norm_sub_sq_real, H.one, mn, ← hsd, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.a0 zero_le_two), real_inner_comm (v g) h, hsd]; ring
    set K := 1 + rA s ^ 2 * s
    set x₀ := rA s / 2 * y
    have ex : ∀ g, ⟪e, v g - mn h⟫_ℝ ^ 2 * ‖v g - mn h‖ ^ 2 * Real.exp ⟪h, v g⟫_ℝ =
        (K * x₀ ^ 2 + -(2 * K * x₀) * ⟪e, v g⟫_ℝ + K * ⟪e, v g⟫_ℝ ^ 2 + 0 * ⟪e, v g⟫_ℝ ^ 3 + 0 * ⟪e, v g⟫_ℝ ^ 4) * Real.exp ⟪h, v g⟫_ℝ +
          (-(rA s * x₀ ^ 2) * (⟪h, v g⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ) + 2 * rA s * x₀ * (⟪e, v g⟫_ℝ * ⟪h, v g⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ) + -rA s * (⟪e, v g⟫_ℝ ^ 2 * ⟪h, v g⟫_ℝ * Real.exp ⟪h, v g⟫_ℝ)) := fun g => by
      rw [eN, inner_sub_right, e1]; ring
    simp only [ex]
    rw [integral_add (intg H (by fun_prop)) (intg H (by fun_prop)), poly4 H, integral_add (intg H (by fun_prop)) (intg H (by fun_prop)), integral_add (intg H (by fun_prop)) (intg H (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul, l0, l1, l2, m0, m1, m2, e2, e3, e4]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right key hp.le)
    simp only [K, x₀]; ring
  rcases dir x with rfl | ⟨e, he, hx⟩
  · simp
  · have := mul_le_mul_of_nonneg_left (unit e he) (sq_nonneg ‖x‖)
    rw [← integral_const_mul] at this
    calc _ = ∫ g, ‖x‖ ^ 2 * (⟪e, v g - mn h⟫_ℝ ^ 2 * ‖v g - mn h‖ ^ 2 * Real.exp ⟪h, v g⟫_ℝ) ∂μ := by
          congr 1; funext g; conv_lhs => rw [hx, real_inner_smul_left]
          ring
      _ ≤ _ := this.trans (le_of_eq (by ring))

end RH.PatchWide

end

#print axioms RH.PatchWide.var_len
