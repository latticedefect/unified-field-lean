import Vendor.Whole.Jan01.MatterFlow.ForAllTime

/-!
# Three different sides and a field: the two sides across always meet, and a window decides the ending

Tom, 2027-01-01: "chase it with the two sides across different". `BackToRound.lean` has the three endings when the two sides across the field are equal. Here all three sides are different. `X` is the square of the side along the field, `Y ≥ W` of the two across it, `qφ²` the strength of the field. The window is from `X` to **`X (Y + W)²/(4YW)`**; it is shut when `Y = W`.

* **`FieldFlow.across_meet`**: the two sides across the field always draw together: their ratio tends to `1`, whatever the field.
* **`FieldFlow.ends_round`**: if the strength is ever below the window, the universe ends round.
* **`FieldFlow.ends_crushed`**: if it is ever above, the side along the field goes to nothing beside the others, the field tends to a value that is not zero, and `Y` and `W` tend to half of the strength that is left.
* **`FieldFlow.ends_on_line`**: if it stays in the window for ever, `Y/X` and `W/X` tend to `2`.
* **`FieldFlow.three_endings`**: so every flow with a field, from any three sides, has one of these three endings, and the start decides outright when the strength is not in the window there.

**What it teaches.** The line `X = qφ²` of the even case opens into a window when the two sides across differ, and the window shuts as they meet. A pair of uneven sides helps the universe back to round: inside the window the field is already stronger than the side along it, and the universe may still come back.

**How.** With `e = 1/W − 1/Y`, `p = Y + W − X`, `s = qXφ²`: `e' = −e (s + p²)`, `(X(Y − W))' = −4YW · X(Y − W)`, and for the upper edge `N = X(Y + W)²/(4YW) − qφ²`, `N' = −X²N + ¼ e X(Y − W)(X(X − qφ²) − p²)`. So below the lower edge and above the upper edge a flow stays there.

**Triviality check.** The three identities are found by hand and are one `ring` each. The endings are then comparisons. For the flow without a field that the sides end equal is known.

**Where the rest is.** That from every three sides some field does stay in the window for ever is `EveryShape.lean`. **Not here.** Which starts inside the window end which way: both happen, in numbers. Fields along more than one side; a fluid beside the field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open Filter Topology Set
open RH.GravityLaw.BianchiNine RH.HalphenFlow
open Real (exp log)

/-! ## 1. Tools -/

theorem anti_of {f f' : ℝ → ℝ} {T : ℝ} (hd : ∀ t ≥ T, HasDerivAt f (f' t) t) (h : ∀ t ≥ T, f' t ≤ 0) : AntitoneOn f (Ici T) :=
  antitoneOn_of_deriv_nonpos (convex_Ici T) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => by
    rw [(hd s (interior_subset hs)).deriv]; exact h s (interior_subset hs)

theorem mono_of {f f' : ℝ → ℝ} {T : ℝ} (hd : ∀ t ≥ T, HasDerivAt f (f' t) t) (h : ∀ t ≥ T, 0 ≤ f' t) : MonotoneOn f (Ici T) :=
  monotoneOn_of_deriv_nonneg (convex_Ici T) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => by
    rw [(hd s (interior_subset hs)).deriv]; exact h s (interior_subset hs)

theorem exp_small {x : ℝ} (h : x < 0) : exp x < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h

/-- A function that starts at most at `a` and falls whenever it is there stays at most at `a`. -/
theorem stays_below {f f' : ℝ → ℝ} {T a : ℝ} (hf : ∀ t ≥ T, HasDerivAt f (f' t) t) (h0 : f T ≤ a) (h : ∀ t ≥ T, f t = a → f' t < 0) : ∀ t ≥ T, f t ≤ a := fun t ht =>
  image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f') (B := fun _ => a) (B' := fun _ => 0) (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt) (fun s hs => (hf s hs.1).hasDerivWithinAt) h0
    continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _) (fun s hs e => h s hs.1 e) (right_mem_Icc.2 ht)

/-- Against a clock that runs to infinity: if above `a` the function falls at least as fast as `k` times the clock runs, it ends at most at `a`. -/
theorem trap {f f' θ w : ℝ → ℝ} {T a k : ℝ} (hk : 0 < k) (hf : ∀ t ≥ T, HasDerivAt f (f' t) t) (hθ : ∀ t ≥ T, HasDerivAt θ (w t) t) (hw : ∀ t ≥ T, 0 < w t) (hlim : Tendsto θ atTop atTop)
    (h : ∀ t ≥ T, a ≤ f t → f' t ≤ -(k * w t)) : ∀ᶠ t in atTop, f t ≤ a := by
  by_cases hex : ∃ t ≥ T, f t ≤ a
  · obtain ⟨t₁, h1, h2⟩ := hex
    filter_upwards [eventually_ge_atTop t₁] with t ht
    exact stays_below (fun s hs => hf s (h1.trans hs)) h2 (fun s hs e => by have := h s (h1.trans hs) e.ge; have := mul_pos hk (hw s (h1.trans hs)); linarith) t ht
  · push Not at hex
    have hm := anti_of (f := fun t => f t + k * θ t) (fun t ht => (hf t ht).fun_add ((hθ t ht).const_mul k)) fun t ht => by have := h t ht (hex t ht).le; linarith
    filter_upwards [hlim.eventually_gt_atTop ((f T + k * θ T - a) / k), eventually_ge_atTop T] with t h1 h2
    have h3 := hm (mem_Ici.2 (le_refl T)) (mem_Ici.2 h2) h2
    rw [div_lt_iff₀ hk] at h1
    simp only at h3; linarith

/-- A function that is never negative and falls at least at a fixed share of itself goes to zero. -/
theorem decays {u u' : ℝ → ℝ} {T k : ℝ} (hk : 0 < k) (hu : ∀ t ≥ T, HasDerivAt u (u' t) t) (h0 : ∀ t ≥ T, 0 ≤ u t) (h : ∀ t ≥ T, u' t ≤ -(k * u t)) : Tendsto u atTop (𝓝 0) := by
  have hm := anti_of (f := fun t => u t * exp (k * t)) (f' := fun t => (u' t + k * u t) * exp (k * t)) (fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => exp (k * t)) (exp (k * t) * k) t := by simpa using ((hasDerivAt_id t).const_mul k).exp
    exact ((hu t ht).fun_mul h1).congr_deriv (by ring)) fun t ht => mul_nonpos_of_nonpos_of_nonneg (by have := h t ht; linarith) (Real.exp_pos _).le
  have hz : Tendsto (fun t => u T * exp (k * T) * exp (-(k * t))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
    simpa using h1.const_mul (u T * exp (k * T))
  refine squeeze_zero' ?_ ?_ hz
  · filter_upwards [eventually_ge_atTop T] with t ht using h0 t ht
  · filter_upwards [eventually_ge_atTop T] with t ht
    have h1 := hm (mem_Ici.2 (le_refl T)) (mem_Ici.2 ht) ht
    simp only at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(k * t))).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2

/-! ## 2. The three squares and the field -/

/-- The flow on the squares of the sides, with `Y ≥ W`. -/
structure Uneven (q : ℝ) (X Y W φ : ℝ → ℝ) : Prop where
  q0 : 0 ≤ q
  Xp : ∀ t, 0 < X t
  Yp : ∀ t, 0 < Y t
  Wp : ∀ t, 0 < W t
  dX : ∀ t ≥ 0, HasDerivAt X (X t * ((Y t - W t) ^ 2 - X t ^ 2 - q * X t * φ t ^ 2)) t
  dY : ∀ t ≥ 0, HasDerivAt Y (Y t * ((W t - X t) ^ 2 - Y t ^ 2 + q * X t * φ t ^ 2)) t
  dW : ∀ t ≥ 0, HasDerivAt W (W t * ((X t - Y t) ^ 2 - W t ^ 2 + q * X t * φ t ^ 2)) t
  dF : ∀ t ≥ 0, HasDerivAt φ (-(X t ^ 2 * φ t)) t
  le : ∀ t ≥ 0, W t ≤ Y t

namespace Uneven
variable {q : ℝ} {X Y W φ : ℝ → ℝ} (h : Uneven q X Y W φ)
include h

/-- The common factor of the field: `φ = φ₀ E`, `E' = −X² E`. -/
theorem clock : ∃ E : ℝ → ℝ, E 0 = 1 ∧ (∀ t, 0 < E t) ∧ (∀ t ≥ 0, HasDerivAt E (-(X t ^ 2) * E t) t) ∧ (∀ t ≥ 0, φ t = φ 0 * E t) ∧ AntitoneOn E (Ici 0) ∧ ∀ t ≥ 0, E t ≤ 1 := by
  obtain ⟨E, e0, e1, e2, e3⟩ := linear_exp (G := fun t => -(X t ^ 2)) (fun t ht => (((h.dX t ht).continuousAt.pow 2).neg).continuousWithinAt)
  have ha := anti_of e2 fun t ht => by have := e1 t; have := sq_nonneg (X t); nlinarith
  refine ⟨E, e0, e1, e2, e3 φ fun t ht => (h.dF t ht).congr_deriv (by ring), ha, fun t ht => ?_⟩
  have := ha (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
  rwa [e0] at this

/-- `1/(XY)` grows at the rate `2 (W/Y)(1 + (Y − W)/X)`. -/
theorem dP {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => (X t * Y t)⁻¹) (2 * (W t / Y t) * (1 + (Y t - W t) / X t)) t := by
  have hX := (h.Xp t).ne'
  have hY := (h.Yp t).ne'
  exact (((h.dX t ht).fun_mul (h.dY t ht)).fun_inv (mul_ne_zero hX hY)).congr_deriv (by field_simp; ring)

/-- `e = 1/W − 1/Y` falls: `e' = −e (qXφ² + (Y + W − X)²)`. -/
theorem de {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => (W t)⁻¹ - (Y t)⁻¹) (-((W t)⁻¹ - (Y t)⁻¹) * (q * X t * φ t ^ 2 + (Y t + W t - X t) ^ 2)) t := by
  have hW := (h.Wp t).ne'
  have hY := (h.Yp t).ne'
  exact (((h.dW t ht).fun_inv hW).fun_sub ((h.dY t ht).fun_inv hY)).congr_deriv (by field_simp; ring)

theorem e_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (W t)⁻¹ - (Y t)⁻¹ := sub_nonneg.2 (inv_anti₀ (h.Wp t) (h.le t ht))

theorem e_le {t : ℝ} (ht : 0 ≤ t) : (W t)⁻¹ - (Y t)⁻¹ ≤ (W 0)⁻¹ - (Y 0)⁻¹ := by
  refine anti_of (fun t ht => h.de ht) (fun t ht => ?_) (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
  have h1 := h.e_nonneg ht
  have h2 : 0 ≤ q * X t * φ t ^ 2 := mul_nonneg (mul_nonneg h.q0 (h.Xp t).le) (sq_nonneg _)
  have := mul_nonneg h1 (add_nonneg h2 (sq_nonneg (Y t + W t - X t)))
  linarith

theorem ratio_eq {t : ℝ} : Y t / W t = 1 + ((W t)⁻¹ - (Y t)⁻¹) * Y t := by
  have hW := (h.Wp t).ne'
  have hY := (h.Yp t).ne'
  field_simp; ring

/-- `1/(XY)` does not fall. -/
theorem P_mono : MonotoneOn (fun t => (X t * Y t)⁻¹) (Ici 0) := mono_of (fun t ht => h.dP ht) fun t ht => by
  have hW := h.Wp t
  have hY := h.Yp t
  have hX := h.Xp t
  have := sub_nonneg.2 (h.le t ht)
  positivity

theorem XY_le {t : ℝ} (ht : 0 ≤ t) : X t * Y t ≤ X 0 * Y 0 := by
  have h1 := h.P_mono (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
  exact (inv_le_inv₀ (mul_pos (h.Xp 0) (h.Yp 0)) (mul_pos (h.Xp t) (h.Yp t))).1 h1

theorem field_le {t : ℝ} (ht : 0 ≤ t) : φ t ^ 2 ≤ φ 0 ^ 2 := by
  obtain ⟨E, -, e1, -, e3, -, e5⟩ := h.clock
  rw [e3 t ht, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (e1 t).le (e5 t ht))

/-- **The sides across stay bounded** for all time. -/
theorem Y_le : ∃ B > 0, ∀ t ≥ 0, Y t ≤ B := by
  set A := X 0 * Y 0 with hA
  have hA0 : 0 < A := mul_pos (h.Xp 0) (h.Yp 0)
  have hsA := Real.sqrt_pos.2 hA0
  have hk : 0 ≤ q * φ 0 ^ 2 := mul_nonneg h.q0 (sq_nonneg _)
  refine ⟨max (Y 0) (q * φ 0 ^ 2 + √A), lt_max_of_lt_left (h.Yp 0), stays_below h.dY (le_max_left _ _) fun t ht e => ?_⟩
  have hX := h.Xp t
  have hY := h.Yp t
  have hW := h.Wp t
  have hYb : q * φ 0 ^ 2 + √A ≤ Y t := e ▸ le_max_right _ _
  have hXs : X t ≤ √A := by
    by_contra hc
    push Not at hc
    have h1 := h.XY_le ht
    have h2 := mul_lt_mul_of_pos_right hc hY
    have h3 := mul_le_mul_of_nonneg_left (show √A ≤ Y t by linarith) hsA.le
    rw [Real.mul_self_sqrt hA0.le] at h3
    linarith
  have hp : q * φ t ^ 2 < Y t + W t - X t := by have := mul_le_mul_of_nonneg_left (h.field_le ht) h.q0; linarith
  have hv := sub_nonneg.2 (h.le t ht)
  have hs : 0 ≤ q * φ t ^ 2 := mul_nonneg h.q0 (sq_nonneg _)
  have h1 : (W t - X t) ^ 2 - Y t ^ 2 + q * X t * φ t ^ 2 = -(Y t - W t) * (Y t + W t - X t) - X t * (Y t + W t - X t - q * φ t ^ 2) := by ring
  rw [h1]
  refine mul_neg_of_pos_of_neg hY ?_
  have h2 := mul_pos hX (sub_pos.2 hp)
  have h3 := mul_nonneg hv (hs.trans hp.le)
  linarith

/-- **`XY` goes to zero**, whatever the field. -/
theorem XY_zero : Tendsto (fun t => X t * Y t) atTop (𝓝 0) := by
  obtain ⟨B, hB, hYB⟩ := h.Y_le
  have he0 := h.e_nonneg (le_refl 0)
  set r := 1 + ((W 0)⁻¹ - (Y 0)⁻¹) * B with hr
  have hr0 : 0 < r := by positivity
  have hm := mono_of (f := fun t => (X t * Y t)⁻¹ - 2 / r * t) (fun t ht => (h.dP ht).fun_sub ((hasDerivAt_id t).const_mul (2 / r))) fun t ht => by
    have hW := h.Wp t
    have hY := h.Yp t
    have hX := h.Xp t
    have hv := sub_nonneg.2 (h.le t ht)
    have h1 : Y t / W t ≤ r := by rw [h.ratio_eq, hr]; exact add_le_add_right (mul_le_mul (h.e_le ht) (hYB t ht) hY.le he0) 1
    have h2 : 1 / r ≤ W t / Y t := by rw [div_le_div_iff₀ hr0 hY, one_mul]; rwa [div_le_iff₀ hW, mul_comm] at h1
    have h3 : 1 ≤ 1 + (Y t - W t) / X t := by have := div_nonneg hv hX.le; linarith
    have h4 : 1 / r * 1 ≤ W t / Y t * (1 + (Y t - W t) / X t) := mul_le_mul h2 h3 zero_le_one (div_pos hW hY).le
    have h5 : 2 / r * 1 = 2 * (1 / r * 1) := by ring
    rw [h5]; linarith
  have hinv : Tendsto (fun t => (X t * Y t)⁻¹) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (show 0 < 2 / r by positivity))
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 := hm (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
    have h2 : 0 < (X 0 * Y 0)⁻¹ := inv_pos.2 (mul_pos (h.Xp 0) (h.Yp 0))
    simp only [mul_zero, sub_zero, id] at h1 ⊢; linarith
  exact (tendsto_inv_atTop_zero.comp hinv).congr fun t => by simp

/-- If `Y/X` stays bounded, `Y` goes to zero. -/
theorem Y_zero {M : ℝ} (hM : ∀ᶠ t in atTop, Y t ≤ M * X t) : Tendsto Y atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => Y t ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => M * (X t * Y t)) atTop (𝓝 0) := by simpa using h.XY_zero.const_mul M
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ h2
    filter_upwards [hM] with t ht
    have := mul_le_mul_of_nonneg_right ht (h.Yp t).le
    nlinarith
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun t => Real.sqrt_sq (h.Yp t).le

/-- And then the two sides across meet. -/
theorem meet_of_zero (hY : Tendsto Y atTop (𝓝 0)) : Tendsto (fun t => Y t / W t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t => 1 + ((W 0)⁻¹ - (Y 0)⁻¹) * Y t) atTop (𝓝 1) := by simpa using (hY.const_mul ((W 0)⁻¹ - (Y 0)⁻¹)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using (one_le_div (h.Wp t)).2 (h.le t ht)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [h.ratio_eq]; exact add_le_add_right (mul_le_mul_of_nonneg_right (h.e_le ht) (h.Yp t).le) 1

/-- `1/X²` grows at the rate `2 (1 + qφ²/X) − 2 (Y − W)²/X²`. -/
theorem dz {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => (X t ^ 2)⁻¹) (2 * (1 + q * φ t ^ 2 / X t) - 2 * ((Y t - W t) ^ 2 / X t ^ 2)) t := by
  have hX := (h.Xp t).ne'
  exact (((h.dX t ht).fun_pow 2).fun_inv (pow_ne_zero 2 hX)).congr_deriv (by push_cast; field_simp; ring)

/-- If `qφ²/X` stays bounded, the field fades away. -/
theorem fade {K : ℝ} (hK : 0 ≤ K) (hg : ∀ t ≥ 0, q * φ t ^ 2 / X t ≤ K) {E : ℝ → ℝ} (e0 : E 0 = 1) (e1 : ∀ t, 0 < E t) (e2 : ∀ t ≥ 0, HasDerivAt E (-(X t ^ 2) * E t) t) : Tendsto E atTop (𝓝 0) := by
  set z := (X 0 ^ 2)⁻¹ with hzd
  have hz0 : 0 < z := inv_pos.2 (pow_pos (h.Xp 0) 2)
  set L := 2 * (1 + K) with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt L
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; linarith
  have hz : ∀ t ≥ 0, (X t ^ 2)⁻¹ ≤ z + L * t := fun t ht => by
    have hm := anti_of (f := fun t => (X t ^ 2)⁻¹ - L * t) (fun t ht => (h.dz ht).fun_sub ((hasDerivAt_id t).const_mul L)) fun t ht => by
      have h1 := hg t ht
      have h2 : 0 ≤ (Y t - W t) ^ 2 / X t ^ 2 := by positivity
      linarith
    have := hm (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
    simp only [mul_zero, sub_zero] at this; linarith
  have hE : ∀ t ≥ 0, E t ^ n ≤ z / (z + L * t) := fun t ht => by
    have hm := anti_of (f := fun t => E t ^ n * (z + L * t)) (f' := fun t => E t ^ n * (L - n * (X t ^ 2 * (z + L * t)))) (fun t ht => by
      refine (((e2 t ht).fun_pow n).fun_mul (((hasDerivAt_id t).const_mul L).const_add z)).congr_deriv ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, id, pow_succ]; ring) fun t ht => by
      have hX2 : 0 < X t ^ 2 := pow_pos (h.Xp t) 2
      have h1 : 1 ≤ X t ^ 2 * (z + L * t) := by
        have := mul_le_mul_of_nonneg_left (hz t ht) hX2.le
        rwa [mul_inv_cancel₀ hX2.ne'] at this
      have h2 : (n : ℝ) * 1 ≤ n * (X t ^ 2 * (z + L * t)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      exact mul_nonpos_of_nonneg_of_nonpos (pow_pos (e1 t) n).le (by linarith)
    have := hm (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
    simp only [e0, one_pow, one_mul, mul_zero, add_zero] at this
    have hp : 0 < z + L * t := by have : (0 : ℝ) ≤ t := ht; positivity
    rwa [le_div_iff₀ hp]
  have hlim : Tendsto (fun t : ℝ => z / (z + L * t)) atTop (𝓝 0) := (tendsto_const_nhds (x := z)).div_atTop (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hL0))
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun t => ha.trans (e1 t), fun a ha => ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (pow_pos ha n)), eventually_ge_atTop 0] with t h1 h2
  exact lt_of_pow_lt_pow_left₀ n ha.le ((hE t h2).trans_lt h1)

/-- The logarithm of `Y/X` and its rate. -/
theorem dh {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => log (Y t) - log (X t)) (2 * ((X t - Y t) * (X t + Y t - W t) + q * X t * φ t ^ 2)) t := by
  have hX := (h.Xp t).ne'
  have hY := (h.Yp t).ne'
  exact (((h.dY t ht).log hY).fun_sub ((h.dX t ht).log hX)).congr_deriv (by field_simp; ring)

omit h in
theorem dθ {E : ℝ → ℝ} (e1 : ∀ t, 0 < E t) (e2 : ∀ t ≥ 0, HasDerivAt E (-(X t ^ 2) * E t) t) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => -log (E t)) (X t ^ 2) t := by
  have := (e1 t).ne'
  exact ((e2 t ht).log this).fun_neg.congr_deriv (by field_simp)

/-! ## 3. Below the window -/

/-- **Below the window the universe ends round**: `Y/X` and `Y/W` tend to `1`. -/
theorem round (h0 : q * φ 0 ^ 2 < X 0) : Tendsto (fun t => log (Y t) - log (X t)) atTop (𝓝 0) ∧ Tendsto (fun t => Y t / W t) atTop (𝓝 1) := by
  obtain ⟨E, e0, e1, e2, e3, -, e5⟩ := h.clock
  set η := X 0 - q * φ 0 ^ 2 with hη
  have hη0 : 0 < η := sub_pos.2 h0
  have hψ : ∀ t ≥ 0, η * E t ≤ X t - q * φ t ^ 2 := fun t ht => by
    have hm := mono_of (f := fun t => (X t - q * φ t ^ 2) * (E t)⁻¹) (f' := fun t => X t * (Y t - W t) ^ 2 * (E t)⁻¹) (fun t ht => by
      have := (e1 t).ne'
      exact (((h.dX t ht).fun_sub (((h.dF t ht).fun_pow 2).const_mul q)).fun_mul ((e2 t ht).fun_inv this)).congr_deriv (by push_cast; field_simp; ring)) fun t ht => by
      have := h.Xp t
      have := inv_pos.2 (e1 t)
      positivity
    have h1 := hm (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
    simp only [e0, inv_one, mul_one] at h1
    rwa [← div_eq_mul_inv, le_div_iff₀ (e1 t)] at h1
  have hs : ∀ t, 0 ≤ q * φ t ^ 2 := fun t => mul_nonneg h.q0 (sq_nonneg _)
  have hg1 : ∀ t ≥ 0, q * φ t ^ 2 / X t ≤ 1 := fun t ht => by
    rw [div_le_one (h.Xp t)]; have := hψ t ht; have := mul_pos hη0 (e1 t); linarith
  have hE := h.fade zero_le_one hg1 e0 e1 e2
  have hg : Tendsto (fun t => q * φ t ^ 2 / X t) atTop (𝓝 0) := by
    have hb : Tendsto (fun t => q * φ 0 ^ 2 / η * E t) atTop (𝓝 0) := by simpa using hE.const_mul (q * φ 0 ^ 2 / η)
    refine squeeze_zero' (Eventually.of_forall fun t => div_nonneg (hs t) (h.Xp t).le) ?_ hb
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 : η * E t ≤ X t := by have := hψ t ht; have := hs t; linarith
    calc q * φ t ^ 2 / X t ≤ q * φ t ^ 2 / (η * E t) := div_le_div_of_nonneg_left (hs t) (mul_pos hη0 (e1 t)) h1
      _ = _ := by rw [e3 t ht]; have := (e1 t).ne'; field_simp
  have hθ : Tendsto (fun t => -log (E t)) atTop atTop := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hE, Eventually.of_forall e1⟩))
  have hlim : Tendsto (fun t => log (Y t) - log (X t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hup : ∀ᶠ t in atTop, log (Y t) - log (X t) ≤ δ / 2 := by
      set ε := exp (δ / 2) - 1 with hε
      have hε0 : 0 < ε := by rw [hε, sub_pos]; exact Real.one_lt_exp_iff.2 (by linarith)
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds (half_pos hε0)))
      refine trap (T := max T 0) hε0 (fun t ht => h.dh ((le_max_right _ _).trans ht)) (fun t ht => dθ e1 e2 ((le_max_right _ _).trans ht)) (fun t _ => pow_pos (h.Xp t) 2) hθ fun t ht ha => ?_
      have hX := h.Xp t
      have hY := h.Yp t
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      have h1 : (1 + ε) * X t ≤ Y t := by
        rw [← Real.log_div hY.ne' hX.ne', Real.le_log_iff_exp_le (div_pos hY hX), le_div_iff₀ hX] at ha
        rw [hε]; linarith
      have h2 := hT t ((le_max_left _ _).trans ht)
      rw [div_lt_iff₀ hX] at h2
      have h3 := sub_nonneg.2 (h.le t ht0)
      have h4 : ε * X t * X t ≤ (Y t - X t) * (X t + Y t - W t) := mul_le_mul (by linarith) (by linarith) hX.le (by nlinarith)
      have h5 := mul_le_mul_of_nonneg_left h2.le hX.le
      nlinarith
    have hlow : ∀ᶠ t in atTop, -(log (Y t) - log (X t)) ≤ δ / 2 := by
      set ε := 1 - exp (-(δ / 2)) with hε
      have hε0 : 0 < ε := by rw [hε, sub_pos]; exact exp_small (by linarith)
      refine trap (T := 0) (show 0 < 2 * ε by linarith) (fun t ht => (h.dh ht).fun_neg) (fun t ht => dθ e1 e2 ht) (fun t _ => pow_pos (h.Xp t) 2) hθ fun t ht ha => ?_
      have hX := h.Xp t
      have hY := h.Yp t
      have h1 : Y t ≤ (1 - ε) * X t := by
        have h2 : log (Y t / X t) ≤ -(δ / 2) := by rw [Real.log_div hY.ne' hX.ne']; linarith
        rw [Real.log_le_iff_le_exp (div_pos hY hX), div_le_iff₀ hX] at h2
        rw [hε]; linarith
      have h3 := sub_nonneg.2 (h.le t ht)
      have h4 : ε * X t * X t ≤ (X t - Y t) * (X t + Y t - W t) := mul_le_mul (by linarith) (by linarith) hX.le (by nlinarith)
      have h5 := mul_nonneg hX.le (hs t)
      nlinarith
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hup.and hlow)
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hT t ht
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith
  refine ⟨hlim, h.meet_of_zero (h.Y_zero (M := exp 1) ?_)⟩
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with t ht
  have hX := h.Xp t
  have hY := h.Yp t
  rw [← Real.log_div hY.ne' hX.ne', Real.log_lt_iff_lt_exp (div_pos hY hX), div_lt_iff₀ hX] at ht
  exact ht.le

/-! ## 4. In the window for ever -/

/-- **In the window for ever**: `Y/X` tends to `2` and `Y/W` to `1`. -/
theorem line (hlo : ∀ t ≥ 0, X t ≤ q * φ t ^ 2) (hhi : ∀ t ≥ 0, q * φ t ^ 2 ≤ X t * (Y t + W t) ^ 2 / (4 * Y t * W t)) : Tendsto (fun t => log (Y t) - log (X t)) atTop (𝓝 (log 2)) ∧ Tendsto (fun t => Y t / W t) atTop (𝓝 1) := by
  obtain ⟨E, e0, e1, e2, -, -, -⟩ := h.clock
  obtain ⟨B, hB, hYB⟩ := h.Y_le
  have hen := h.e_nonneg (le_refl 0)
  -- the width of the window
  have hwid : ∀ t ≥ 0, q * φ t ^ 2 / X t ≤ 1 + (Y t / W t - 1) ^ 2 := fun t ht => by
    have hX := h.Xp t
    have hY := h.Yp t
    have hW := h.Wp t
    rw [div_le_iff₀ hX]
    refine (hhi t ht).trans ?_
    have e : X t * (Y t + W t) ^ 2 / (4 * Y t * W t) = (1 + (Y t / W t - 1) ^ 2 * (W t / (4 * Y t))) * X t := by field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_of_le_one_right (sq_nonneg _) ?_) 1) hX.le
    rw [div_le_one (by positivity)]; linarith [h.le t ht]
  set K := 1 + (((W 0)⁻¹ - (Y 0)⁻¹) * B) ^ 2 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [sq_nonneg (((W 0)⁻¹ - (Y 0)⁻¹) * B)]
  have hgK : ∀ t ≥ 0, q * φ t ^ 2 / X t ≤ K := fun t ht => (hwid t ht).trans (by
    rw [h.ratio_eq, add_sub_cancel_left, hK]
    exact add_le_add_right (pow_le_pow_left₀ (mul_nonneg (h.e_nonneg ht) (h.Yp t).le) (mul_le_mul (h.e_le ht) (hYB t ht) (h.Yp t).le hen) 2) 1)
  have hE := h.fade (by linarith) hgK e0 e1 e2
  have hθ : Tendsto (fun t => -log (E t)) atTop atTop := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hE, Eventually.of_forall e1⟩))
  have hbd : ∀ᶠ t in atTop, log (Y t) - log (X t) ≤ log (2 + K) := by
    refine trap (T := 0) (show (0 : ℝ) < 2 by norm_num) (fun t ht => h.dh ht) (fun t ht => dθ e1 e2 ht) (fun t _ => pow_pos (h.Xp t) 2) hθ fun t ht ha => ?_
    have hX := h.Xp t
    have hY := h.Yp t
    have h1 : (2 + K) * X t ≤ Y t := by
      rwa [← Real.log_div hY.ne' hX.ne', Real.log_le_log_iff (by linarith) (div_pos hY hX), le_div_iff₀ hX] at ha
    have h2 := hgK t ht
    rw [div_le_iff₀ hX] at h2
    have h3 := sub_nonneg.2 (h.le t ht)
    have h4 : (1 + K) * X t * X t ≤ (Y t - X t) * (X t + Y t - W t) := mul_le_mul (by linarith) (by linarith) hX.le (by nlinarith)
    have h5 := mul_le_mul_of_nonneg_left h2 hX.le
    nlinarith
  have hmeet := h.meet_of_zero (h.Y_zero (M := 2 + K) (by
    filter_upwards [hbd] with t ht
    have hX := h.Xp t
    have hY := h.Yp t
    rwa [← Real.log_div hY.ne' hX.ne', Real.log_le_log_iff (div_pos hY hX) (by linarith), div_le_iff₀ hX] at ht))
  refine ⟨?_, hmeet⟩
  have hg1 : Tendsto (fun t => 1 + (Y t / W t - 1) ^ 2) atTop (𝓝 1) := by simpa using ((hmeet.sub_const 1).pow 2).const_add 1
  have hWY : Tendsto (fun t => 1 - W t / Y t) atTop (𝓝 0) := by
    have := (hmeet.inv₀ one_ne_zero).const_sub 1
    simpa using this
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hup : ∀ᶠ t in atTop, log (Y t) - log (X t) ≤ log 2 + δ / 2 := by
    set ε := exp (δ / 2) - 1 with hε
    have hε0 : 0 < ε := by rw [hε, sub_pos]; exact Real.one_lt_exp_iff.2 (by linarith)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hg1.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith)))
    refine trap (T := max T 0) hε0 (fun t ht => h.dh ((le_max_right _ _).trans ht)) (fun t ht => dθ e1 e2 ((le_max_right _ _).trans ht)) (fun t _ => pow_pos (h.Xp t) 2) hθ fun t ht ha => ?_
    have hX := h.Xp t
    have hY := h.Yp t
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have h1 : 2 * (1 + ε) * X t ≤ Y t := by
      rw [← Real.log_div hY.ne' hX.ne', Real.le_log_iff_exp_le (div_pos hY hX), le_div_iff₀ hX, Real.exp_add, Real.exp_log two_pos] at ha
      rw [hε]; linarith
    have h2 := (hwid t ht0).trans (hT t ((le_max_left _ _).trans ht)).le
    rw [div_le_iff₀ hX] at h2
    have h3 := sub_nonneg.2 (h.le t ht0)
    have h4 : (1 + 2 * ε) * X t * X t ≤ (Y t - X t) * (X t + Y t - W t) := mul_le_mul (by linarith) (by linarith) hX.le (by nlinarith)
    have h5 := mul_le_mul_of_nonneg_left h2 hX.le
    nlinarith
  have hlow : ∀ᶠ t in atTop, -(log (Y t) - log (X t)) ≤ -log 2 + δ / 2 := by
    set ρ := exp (-(δ / 2)) with hρ
    have hρ0 : 0 < ρ := Real.exp_pos _
    have hρ1 : ρ < 1 := exp_small (by linarith)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hWY.eventually (gt_mem_nhds (show (0 : ℝ) < (1 - ρ) / 2 by linarith)))
    refine trap (T := max T 0) (show 0 < 2 * (1 - ρ) by linarith) (fun t ht => (h.dh ((le_max_right _ _).trans ht)).fun_neg) (fun t ht => dθ e1 e2 ((le_max_right _ _).trans ht)) (fun t _ => pow_pos (h.Xp t) 2) hθ fun t ht ha => ?_
    have hX := h.Xp t
    have hY := h.Yp t
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have h1 : Y t ≤ 2 * ρ * X t := by
      have h2 : log (Y t / X t) ≤ log 2 + -(δ / 2) := by rw [Real.log_div hY.ne' hX.ne']; linarith
      rwa [Real.log_le_iff_le_exp (div_pos hY hX), div_le_iff₀ hX, Real.exp_add, Real.exp_log two_pos] at h2
    have h2 := hT t ((le_max_left _ _).trans ht)
    have h3 := sub_nonneg.2 (h.le t ht0)
    have h4 : Y t - W t ≤ (1 - ρ) * X t := by
      have h5 : Y t - W t = (1 - W t / Y t) * Y t := by field_simp
      have h6 : (1 - W t / Y t) * Y t ≤ (1 - ρ) / 2 * Y t := mul_le_mul_of_nonneg_right h2.le hY.le
      have h7 : (1 - ρ) / 2 * Y t ≤ (1 - ρ) / 2 * (2 * X t) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      rw [h5]; linarith
    have h5 : (Y t - X t) * (X t + Y t - W t) ≤ ρ * X t * X t := by
      rcases le_total (Y t) (X t) with h6 | h6
      · have h7 : (Y t - X t) * (X t + Y t - W t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have h8 : 0 ≤ ρ * X t * X t := by positivity
        linarith
      · have h7 : (Y t - X t) * (X t + Y t - W t) ≤ (2 * ρ - 1) * X t * ((2 - ρ) * X t) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have h8 : (2 * ρ - 1) * X t * ((2 - ρ) * X t) ≤ ρ * X t * X t := by nlinarith [mul_pos hX hX, sq_nonneg (ρ - 1), mul_nonneg (sq_nonneg (ρ - 1)) (mul_pos hX hX).le]
        exact h7.trans h8
    have h6 := mul_le_mul_of_nonneg_left (hlo t ht0) hX.le
    nlinarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hup.and hlow)
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hT t ht
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ## 5. Above the window -/

/-- The upper edge of the window less the strength: `N' = −X²N + ¼ e X(Y − W) (X(X − qφ²) − (Y + W − X)²)`. -/
theorem dN {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => X t * (Y t + W t) ^ 2 / (4 * Y t * W t) - q * φ t ^ 2)
    (-(X t ^ 2) * (X t * (Y t + W t) ^ 2 / (4 * Y t * W t) - q * φ t ^ 2) + 1 / 4 * ((W t)⁻¹ - (Y t)⁻¹) * (X t * (Y t - W t)) * (X t * (X t - q * φ t ^ 2) - (Y t + W t - X t) ^ 2)) t := by
  have hY := (h.Yp t).ne'
  have hW := (h.Wp t).ne'
  refine ((((h.dX t ht).fun_mul (((h.dY t ht).fun_add (h.dW t ht)).fun_pow 2)).fun_div (((h.dY t ht).const_mul 4).fun_mul (h.dW t ht)) (by positivity)).fun_sub (((h.dF t ht).fun_pow 2).const_mul q)).congr_deriv ?_
  push_cast; field_simp; ring

/-- **Above the window a flow stays above it**, and the distance falls no faster than the field. -/
theorem above (h0 : X 0 * (Y 0 + W 0) ^ 2 / (4 * Y 0 * W 0) < q * φ 0 ^ 2) {E : ℝ → ℝ} (e0 : E 0 = 1) (e1 : ∀ t, 0 < E t) (e2 : ∀ t ≥ 0, HasDerivAt E (-(X t ^ 2) * E t) t) :
    ∀ t ≥ 0, X t - q * φ t ^ 2 ≤ -((q * φ 0 ^ 2 - X 0 * (Y 0 + W 0) ^ 2 / (4 * Y 0 * W 0)) * E t) := by
  set N := fun t => X t * (Y t + W t) ^ 2 / (4 * Y t * W t) - q * φ t ^ 2 with hN
  have hN0 : N 0 < 0 := by rw [hN]; simp only; linarith
  have hψN : ∀ t, X t - q * φ t ^ 2 ≤ N t := fun t => by
    have hX := h.Xp t
    have hY := h.Yp t
    have hW := h.Wp t
    have e : N t = X t - q * φ t ^ 2 + X t * (Y t - W t) ^ 2 / (4 * Y t * W t) := by rw [hN]; field_simp; ring
    rw [e]; have : 0 ≤ X t * (Y t - W t) ^ 2 / (4 * Y t * W t) := by positivity
    linarith
  have hc0 : ∀ t ≥ 0, 0 ≤ 1 / 4 * ((W t)⁻¹ - (Y t)⁻¹) * (X t * (Y t - W t)) := fun t ht => mul_nonneg (mul_nonneg (by norm_num) (h.e_nonneg ht)) (mul_nonneg (h.Xp t).le (sub_nonneg.2 (h.le t ht)))
  have cX : ContinuousOn X (Ici 0) := fun t ht => (h.dX t ht).continuousAt.continuousWithinAt
  have cY : ContinuousOn Y (Ici 0) := fun t ht => (h.dY t ht).continuousAt.continuousWithinAt
  have cW : ContinuousOn W (Ici 0) := fun t ht => (h.dW t ht).continuousAt.continuousWithinAt
  obtain ⟨F, f0, f1, f2, -⟩ := linear_exp (G := fun t => -(X t ^ 2) + 1 / 4 * ((W t)⁻¹ - (Y t)⁻¹) * (X t * (Y t - W t)) * X t)
    ((cX.pow 2).neg.add (((continuousOn_const.mul ((cW.inv₀ fun t _ => (h.Wp t).ne').sub (cY.inv₀ fun t _ => (h.Yp t).ne'))).mul (cX.mul (cY.sub cW))).mul cX))
  have hneg : ∀ t ≥ 0, N t < 0 := fun t ht => by
    have hm := anti_of (f := fun t => N t * (F t)⁻¹) (f' := fun t => 1 / 4 * ((W t)⁻¹ - (Y t)⁻¹) * (X t * (Y t - W t)) * (X t * (X t - q * φ t ^ 2 - N t) - (Y t + W t - X t) ^ 2) * (F t)⁻¹) (fun t ht => by
      have := (f1 t).ne'
      refine ((h.dN ht).fun_mul ((f2 t ht).fun_inv this)).congr_deriv ?_
      show _ = _
      rw [hN]; field_simp; ring) fun t ht => by
      refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hc0 t ht) ?_) (inv_pos.2 (f1 t)).le
      have h1 := mul_nonneg (h.Xp t).le (sub_nonneg.2 (hψN t))
      have h2 := sq_nonneg (Y t + W t - X t)
      linarith
    have h1 := hm (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
    simp only [f0, inv_one, mul_one] at h1
    have h2 : N t * (F t)⁻¹ < 0 := h1.trans_lt hN0
    exact (pos_iff_neg_of_mul_neg (by rwa [mul_comm] at h2)).1 (inv_pos.2 (f1 t))
  intro t ht
  have hm := anti_of (f := fun t => N t * (E t)⁻¹) (f' := fun t => 1 / 4 * ((W t)⁻¹ - (Y t)⁻¹) * (X t * (Y t - W t)) * (X t * (X t - q * φ t ^ 2) - (Y t + W t - X t) ^ 2) * (E t)⁻¹) (fun t ht => by
    have := (e1 t).ne'
    have hY := (h.Yp t).ne'
    have hW := (h.Wp t).ne'
    refine ((h.dN ht).fun_mul ((e2 t ht).fun_inv this)).congr_deriv ?_
    field_simp; ring) fun t ht => by
    refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hc0 t ht) ?_) (inv_pos.2 (e1 t)).le
    have h1 := mul_nonneg (h.Xp t).le (show 0 ≤ -(X t - q * φ t ^ 2) by linarith [hψN t, hneg t ht])
    have h2 := sq_nonneg (Y t + W t - X t)
    linarith
  have h1 := hm (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
  simp only [e0, inv_one, mul_one] at h1
  rw [← div_eq_mul_inv, div_le_iff₀ (e1 t)] at h1
  have h2 := hψN t
  have h3 : N 0 * E t = -((q * φ 0 ^ 2 - X 0 * (Y 0 + W 0) ^ 2 / (4 * Y 0 * W 0)) * E t) := by rw [hN]; ring
  linarith

/-- **Above the window the universe is crushed along the field**: the field tends to a value `f ≠ 0`, `Y` to `q f²/2`, `Y/X` to infinity and `Y/W` to `1`. -/
theorem crushed (h0 : X 0 * (Y 0 + W 0) ^ 2 / (4 * Y 0 * W 0) < q * φ 0 ^ 2) :
    ∃ f ≠ 0, Tendsto φ atTop (𝓝 f) ∧ 0 < q * f ^ 2 / 2 ∧ Tendsto Y atTop (𝓝 (q * f ^ 2 / 2)) ∧ Tendsto (fun t => log (Y t) - log (X t)) atTop atTop ∧ Tendsto (fun t => Y t / W t) atTop (𝓝 1) := by
  obtain ⟨E, e0, e1, e2, e3, e4, e5⟩ := h.clock
  obtain ⟨B, hB, hYB⟩ := h.Y_le
  have hab := h.above h0 e0 e1 e2
  set η := q * φ 0 ^ 2 - X 0 * (Y 0 + W 0) ^ 2 / (4 * Y 0 * W 0) with hη
  have hη0 : 0 < η := sub_pos.2 h0
  set k := q * φ 0 ^ 2 with hk
  have hk0 : 0 < k := lt_trans (by have := h.Xp 0; have := h.Yp 0; have := h.Wp 0; positivity) h0
  have hst : ∀ t ≥ 0, q * φ t ^ 2 = k * E t ^ 2 := fun t ht => by rw [e3 t ht, hk]; ring
  have hEm : ∀ t ≥ 0, η / k ≤ E t := fun t ht => by
    have h1 := hab t ht
    have h2 := h.Xp t
    rw [hst t ht] at h1
    have h3 : 0 < E t * (k * E t - η) := by nlinarith
    have h4 := (pos_iff_pos_of_mul_pos h3).1 (e1 t)
    rw [div_le_iff₀ hk0]; linarith
  -- the field has a limit
  obtain ⟨l, hl⟩ : ∃ l, Tendsto E atTop (𝓝 l) := by
    have ha : Antitone fun t => E (max t 0) := fun a b hab => e4 (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hab)
    refine ⟨_, (tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨t, rfl⟩; exact (e1 _).le⟩).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
  have hl0 : 0 < l := (div_pos hη0 hk0).trans_le (ge_of_tendsto hl (by filter_upwards [eventually_ge_atTop 0] with t ht using hEm t ht))
  have hlE : ∀ t ≥ 0, l ≤ E t := fun t ht => le_of_tendsto hl (by filter_upwards [eventually_ge_atTop t] with s hs using e4 (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs)
  -- the side along the field goes to zero
  have hX : Tendsto X atTop (𝓝 0) := by
    obtain ⟨j, hj⟩ : ∃ j, Tendsto (fun t => (X t - q * φ t ^ 2) * (E t)⁻¹) atTop (𝓝 j) := by
      have hm := mono_of (f := fun t => (X t - q * φ t ^ 2) * (E t)⁻¹) (f' := fun t => X t * (Y t - W t) ^ 2 * (E t)⁻¹) (fun t ht => by
        have := (e1 t).ne'
        exact (((h.dX t ht).fun_sub (((h.dF t ht).fun_pow 2).const_mul q)).fun_mul ((e2 t ht).fun_inv this)).congr_deriv (by push_cast; field_simp; ring)) fun t ht => by
        have := h.Xp t
        have := inv_pos.2 (e1 t)
        positivity
      have hmono : Monotone fun t => (X (max t 0) - q * φ (max t 0) ^ 2) * (E (max t 0))⁻¹ := fun a b hab => hm (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hab)
      refine ⟨_, (tendsto_atTop_ciSup hmono ⟨0, ?_⟩).congr' ?_⟩
      · rintro _ ⟨t, rfl⟩
        have h1 := hab (max t 0) (le_max_right _ _)
        have h2 := mul_pos hη0 (e1 (max t 0))
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_pos.2 (e1 _)).le
      · filter_upwards [eventually_ge_atTop 0] with t ht
        rw [max_eq_left ht]
    have hXl : Tendsto X atTop (𝓝 (l * (k * l + j))) := by
      refine (hl.mul ((hl.const_mul k).add hj)).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := (e1 t).ne'
      rw [hst t ht]; field_simp; ring
    have hnn : 0 ≤ l * (k * l + j) := ge_of_tendsto hXl (Eventually.of_forall fun t => (h.Xp t).le)
    rcases eq_or_lt_of_le hnn with h1 | h1
    · rwa [← h1] at hXl
    · exfalso
      set r := l * (k * l + j) with hr
      obtain ⟨T, hT⟩ := eventually_atTop.1 ((hXl.eventually (lt_mem_nhds (half_lt_self h1))).and (eventually_ge_atTop 0))
      have hm := mono_of (T := T) (f := fun t => -log (E t) - (r / 2) ^ 2 * t) (fun t ht => (dθ e1 e2 (hT t ht).2).fun_sub ((hasDerivAt_id t).const_mul ((r / 2) ^ 2))) fun t ht => by
        have := pow_le_pow_left₀ (half_pos h1).le (hT t ht).1.le 2
        linarith
      have htop : Tendsto (fun t => -log (E t)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-log (E T) - (r / 2) ^ 2 * T) (tendsto_id.const_mul_atTop (show 0 < (r / 2) ^ 2 by positivity)))
        filter_upwards [eventually_ge_atTop T] with t ht
        have := hm (mem_Ici.2 (le_refl T)) (mem_Ici.2 ht) ht
        simp only [id] at this ⊢; linarith
      exact not_tendsto_nhds_of_tendsto_atTop htop _ ((Real.continuousAt_log hl0.ne').tendsto.comp hl).neg
  have hφ : Tendsto φ atTop (𝓝 (φ 0 * l)) := (hl.const_mul (φ 0)).congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (e3 t ht).symm)
  have hφ0 : φ 0 ≠ 0 := fun h1 => by rw [hk, h1] at hk0; simp at hk0
  have hq : 0 < q := by rcases eq_or_lt_of_le h.q0 with h1 | h1; · rw [hk, ← h1] at hk0; simp at hk0
                        · exact h1
  set a := q * (φ 0 * l) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hsa : ∀ t ≥ 0, a ≤ q * φ t ^ 2 := fun t ht => by
    rw [hst t ht, ha, hk, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le (hlE t ht) 2) hk0.le
  -- the two sides across do not go to zero
  have hen := h.e_nonneg (le_refl 0)
  set K := 1 + ((W 0)⁻¹ - (Y 0)⁻¹) * B with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [mul_nonneg hen hB.le]
  have hrat : ∀ t ≥ 0, Y t ≤ K * W t := fun t ht => by
    have h1 : Y t / W t ≤ K := by rw [h.ratio_eq, hK]; exact add_le_add_right (mul_le_mul (h.e_le ht) (hYB t ht) (h.Yp t).le hen) 1
    rwa [div_le_iff₀ (h.Wp t)] at h1
  set b := min (Y 0 * W 0) (a ^ 2 / (2 * (K + 3))) with hb
  have hb0 : 0 < b := lt_min (mul_pos (h.Yp 0) (h.Wp 0)) (by positivity)
  have hYW : ∀ t ≥ 0, b ≤ Y t * W t := fun t ht => by
    have h1 := stays_below (f := fun t => -(Y t * W t)) (f' := fun t => -(Y t * W t * (2 * X t * (X t + q * φ t ^ 2 - (Y t + W t))))) (T := 0) (a := -b) (fun t ht => ((h.dY t ht).fun_mul (h.dW t ht)).fun_neg.congr_deriv (by ring)) (neg_le_neg (min_le_left _ _)) (fun t ht e => by
      have hX' := h.Xp t
      have hY := h.Yp t
      have hW := h.Wp t
      have h2 : Y t * W t = b := neg_injective e
      have h3 : (Y t + W t) ^ 2 ≤ (K + 3) * b := by
        rw [← h2]
        have h4 := mul_le_mul_of_nonneg_left (hrat t ht) hY.le
        have h5 := mul_le_mul_of_nonneg_left (h.le t ht) hW.le
        nlinarith
      have h4 : (K + 3) * b ≤ a ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_left (min_le_right (Y 0 * W 0) (a ^ 2 / (2 * (K + 3)))) (show 0 ≤ K + 3 by linarith)
        have h5 : (K + 3) * (a ^ 2 / (2 * (K + 3))) = a ^ 2 / 2 := by field_simp
        rw [h5] at this; exact this
      have h5 : Y t + W t < a := lt_of_pow_lt_pow_left₀ 2 ha0.le (by have := pow_pos ha0 2; linarith)
      have h6 := hsa t ht
      have h7 : 0 < X t + q * φ t ^ 2 - (Y t + W t) := by linarith
      rw [neg_lt_zero]; positivity) t ht
    linarith
  -- the difference across, over the side along the field
  have hu : Tendsto (fun t => (Y t - W t) / X t) atTop (𝓝 0) := by
    have hsmall : Tendsto (fun t => 2 * X t ^ 2 + 2 * (q * X t * φ t ^ 2)) atTop (𝓝 0) := by
      have h1 := ((hX.pow 2).const_mul 2).add (((hX.const_mul q).mul (hφ.pow 2)).const_mul 2)
      simpa using h1
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hsmall.eventually (gt_mem_nhds (show 0 < 2 * b by linarith))).and (eventually_ge_atTop 0))
    refine decays (T := T) (k := 2 * b) (u' := fun t => (Y t - W t) / X t * (2 * X t ^ 2 + 2 * (q * X t * φ t ^ 2) - (Y t + W t) ^ 2 - (Y t - W t) ^ 2)) (by linarith) (fun t ht => ?_) (fun t ht => div_nonneg (sub_nonneg.2 (h.le t (hT t ht).2)) (h.Xp t).le) fun t ht => ?_
    · have hx := (h.Xp t).ne'
      have ht0 := (hT t ht).2
      exact (((h.dY t ht0).fun_sub (h.dW t ht0)).fun_div (h.dX t ht0) hx).congr_deriv (by field_simp; ring)
    · have h1 := hYW t (hT t ht).2
      have h2 := (hT t ht).1
      have h3 : 2 * X t ^ 2 + 2 * (q * X t * φ t ^ 2) - (Y t + W t) ^ 2 - (Y t - W t) ^ 2 ≤ -(2 * b) := by nlinarith [sq_nonneg (Y t - W t)]
      have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg (sub_nonneg.2 (h.le t (hT t ht).2)) (h.Xp t).le)
      linarith
  have hmeet : Tendsto (fun t => Y t / W t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t => 1 + (Y t - W t) / X t * X t * (B / b)) atTop (𝓝 1) := by simpa using ((hu.mul hX).mul_const (B / b)).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht using (one_le_div (h.Wp t)).2 (h.le t ht)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have hx := (h.Xp t).ne'
      have hW := h.Wp t
      have hv := sub_nonneg.2 (h.le t ht)
      have h2 : 1 / W t ≤ B / b := by
        rw [div_le_div_iff₀ hW hb0, one_mul]
        exact (hYW t ht).trans (mul_le_mul_of_nonneg_right (hYB t ht) hW.le)
      have h3 : Y t / W t = 1 + (Y t - W t) * (1 / W t) := by field_simp; ring
      rw [h3, div_mul_cancel₀ _ hx]
      exact add_le_add_right (mul_le_mul_of_nonneg_left h2 hv) 1
  -- the side across
  have hY : Tendsto Y atTop (𝓝 (a / 2)) := by
    have r1 : Tendsto (fun t => (X t)⁻¹ / (1 + 2 * t)) atTop (𝓝 (a / 2)) := by
      refine rate_limit one_pos (f' := fun t => X t + q * φ t ^ 2 - ((Y t - W t) / X t) ^ 2 * X t) (fun t ht => ?_) ?_
      · have hx := (h.Xp t).ne'
        exact ((h.dX t ht).fun_inv hx).congr_deriv (by field_simp; ring)
      · simpa using (hX.add ((hφ.pow 2).const_mul q)).sub ((hu.pow 2).mul hX)
    have r2 : Tendsto (fun t => (X t * Y t)⁻¹ / (1 + 2 * t)) atTop (𝓝 (2 / 2)) := by
      refine rate_limit one_pos (fun t ht => h.dP ht) ?_
      have h1 : Tendsto (fun t => W t / Y t) atTop (𝓝 1) := by simpa using hmeet.inv₀ one_ne_zero
      simpa using (h1.const_mul 2).mul (hu.const_add 1)
    have r3 := r1.div r2 (by norm_num)
    rw [div_self two_ne_zero, div_one] at r3
    refine r3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hx := (h.Xp t).ne'
    have hy := (h.Yp t).ne'
    have hp : 1 + 2 * t ≠ 0 := by have : (0 : ℝ) ≤ t := ht; positivity
    simp only [Pi.div_apply]; field_simp
  refine ⟨φ 0 * l, mul_ne_zero hφ0 hl0.ne', hφ, half_pos ha0, hY, ?_, hmeet⟩
  have h1 : Tendsto (fun t => -log (X t)) atTop atTop := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hX, Eventually.of_forall h.Xp⟩))
  exact (((Real.continuousAt_log (half_pos ha0).ne').tendsto.comp hY).add_atTop h1).congr fun t => by simp [sub_eq_add_neg]

end Uneven

/-! ## 6. Every flow with a field -/

/-- The upper edge of the window, `X (Y + W)²/(4YW)`. -/
def edge (c : Fin 3 → ℝ) : ℝ := exp (2 * c 0) * (exp (2 * c 1) + exp (2 * c 2)) ^ 2 / (4 * exp (2 * c 1) * exp (2 * c 2))

/-- The universe ends round. -/
def EndsRound (c : ℝ → Fin 3 → ℝ) : Prop := Tendsto (fun t => aniso (c t)) atTop (𝓝 0)

/-- It ends with the squares of both sides across the field twice that of the side along it. -/
def EndsOnLine (c : ℝ → Fin 3 → ℝ) : Prop := Tendsto (fun t => c t 1 - c t 0) atTop (𝓝 (log 2 / 2)) ∧ Tendsto (fun t => c t 2 - c t 0) atTop (𝓝 (log 2 / 2))

/-- It is crushed along the field: the field tends to `f ≠ 0`, the squares of both sides across it to `q f²/2`, and the side along it goes to nothing beside them. -/
def EndsCrushed (q : ℝ) (c : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ f ≠ 0, Tendsto φ atTop (𝓝 f) ∧ 0 < q * f ^ 2 / 2 ∧ Tendsto (fun t => exp (2 * c t 1)) atTop (𝓝 (q * f ^ 2 / 2)) ∧ Tendsto (fun t => exp (2 * c t 2)) atTop (𝓝 (q * f ^ 2 / 2)) ∧
    Tendsto (fun t => c t 1 - c t 0) atTop atTop ∧ Tendsto (fun t => c t 2 - c t 0) atTop atTop

section assemble
variable {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ)
include h

theorem FieldFlow.shift {T : ℝ} (hT : 0 ≤ T) : FieldFlow q (fun t => c (T + t)) fun t => φ (T + t) :=
  ⟨fun t ht i => HasDerivAt.comp_const_add T t (h.sides (T + t) (add_nonneg hT ht) i), fun t ht => HasDerivAt.comp_const_add T t (h.field (T + t) (add_nonneg hT ht))⟩

/-- The two sides across the field may change their names. -/
theorem FieldFlow.swap : FieldFlow q (fun t => ![c t 0, c t 2, c t 1]) φ := by
  have s1 : side 1 = 1 := rfl
  have s2 : side 2 = 1 := rfl
  refine ⟨fun t ht i => ?_, h.field⟩
  fin_cases i
  · refine (h.sides t ht 0).congr_deriv ?_
    show wallForce (c t) 0 + side 0 * _ = wallForce ![c t 0, c t 2, c t 1] 0 + side 0 * _
    rw [wallForce_zero, wallForce_zero]; simp; ring
  · refine (h.sides t ht 2).congr_deriv ?_
    show wallForce (c t) 2 + side 2 * _ = wallForce ![c t 0, c t 2, c t 1] 1 + side 1 * _
    rw [wallForce_two, wallForce_one, s1, s2]; simp; ring
  · refine (h.sides t ht 1).congr_deriv ?_
    show wallForce (c t) 1 + side 1 * _ = wallForce ![c t 0, c t 2, c t 1] 2 + side 2 * _
    rw [wallForce_one, wallForce_two, s1, s2]; simp; ring

/-- The order of the two sides across is kept. -/
theorem FieldFlow.uneven (hq : 0 ≤ q) (h12 : c 0 2 ≤ c 0 1) : Uneven q (fun t => exp (2 * c t 0)) (fun t => exp (2 * c t 1)) (fun t => exp (2 * c t 2)) φ := by
  have s0 : side 0 = -1 := rfl
  have s1 : side 1 = 1 := rfl
  have s2 : side 2 = 1 := rfl
  refine ⟨hq, fun t => Real.exp_pos _, fun t => Real.exp_pos _, fun t => Real.exp_pos _, fun t ht => (h.dside ht 0).congr_deriv (by rw [wallForce_zero, s0]; ring), fun t ht => (h.dside ht 1).congr_deriv (by rw [wallForce_one, s1]; ring),
    fun t ht => (h.dside ht 2).congr_deriv (by rw [wallForce_two, s2]; ring), h.field, ?_⟩
  obtain ⟨E, -, e1, -, hE⟩ := linear_exp (G := fun t => exp (2 * c t 0) ^ 2 - (exp (2 * c t 1) + exp (2 * c t 2)) ^ 2 + q * (exp (2 * c t 0) * φ t ^ 2))
    ((((h.cont 0).pow 2).sub (((h.cont 1).add (h.cont 2)).pow 2)).add (continuousOn_const.mul ((h.cont 0).mul (h.cont_field.pow 2))))
  intro t ht
  have hv := hE (fun t => exp (2 * c t 1) - exp (2 * c t 2)) (fun t ht => ((h.dside ht 1).fun_sub (h.dside ht 2)).congr_deriv (by rw [wallForce_one, wallForce_two, s1, s2]; ring)) t ht
  have h1 : 0 ≤ (exp (2 * c 0 1) - exp (2 * c 0 2)) * E t := mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (e1 t).le
  show exp (2 * c t 2) ≤ exp (2 * c t 1)
  linarith

end assemble

theorem from_shift {α : Type*} {l : Filter α} {f : ℝ → α} (T : ℝ) (h : Tendsto (fun t => f (T + t)) atTop l) : Tendsto f atTop l :=
  (h.comp (tendsto_atTop_add_const_left atTop (-T) tendsto_id)).congr fun t => by simp

/-- From the limits of the squares to the limits of the sides. -/
theorem sides_limit {c : ℝ → Fin 3 → ℝ} (h2 : Tendsto (fun t => exp (2 * c t 1) / exp (2 * c t 2)) atTop (𝓝 1)) : Tendsto (fun t => c t 1 - c t 2) atTop (𝓝 0) := by
  have h3 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).div_const 2
  rw [Real.log_one, zero_div] at h3
  refine h3.congr fun t => ?_
  simp only [Function.comp]
  rw [← Real.exp_sub, Real.log_exp]; ring

theorem half_log {c : ℝ → Fin 3 → ℝ} (t : ℝ) : (log (exp (2 * c t 1)) - log (exp (2 * c t 0))) / 2 = c t 1 - c t 0 := by rw [Real.log_exp, Real.log_exp]; ring

/-- **Below the window: round.** If at some time the strength `qφ²` of the field is below `X`, the universe ends round. -/
theorem FieldFlow.ends_round {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ) (hq : 0 ≤ q) {T : ℝ} (hT : 0 ≤ T) (h0 : q * φ T ^ 2 < exp (2 * c T 0)) : EndsRound c := by
  have key : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, FieldFlow q c φ → c 0 2 ≤ c 0 1 → q * φ 0 ^ 2 < exp (2 * c 0 0) → EndsRound c := fun {c φ} h h12 h0 => by
    obtain ⟨h1, h2⟩ := (h.uneven hq h12).round h0
    have h3 := (h1.div_const 2).congr fun t => half_log (c := c) t
    have h4 := sides_limit h2
    rw [zero_div] at h3
    have h5 := ((h3.pow 2).add (h4.pow 2)).add ((h3.sub h4).pow 2)
    have e : (0 : ℝ) ^ 2 + 0 ^ 2 + (0 - 0) ^ 2 = 0 := by norm_num
    rw [e] at h5
    exact h5.congr fun t => by rw [aniso]; ring
  have hs := h.shift hT
  refine from_shift (f := fun t => aniso (c t)) T ?_
  rcases le_total (c (T + 0) 2) (c (T + 0) 1) with h1 | h1
  · exact key hs h1 (by simpa using h0)
  · have h2 := key hs.swap (by simpa using h1) (by simpa using h0)
    refine h2.congr fun t => ?_
    simp only [aniso, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- **Above the window: crushed.** If at some time the strength is above the upper edge, the universe is crushed along the field. -/
theorem FieldFlow.ends_crushed {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ) (hq : 0 ≤ q) {T : ℝ} (hT : 0 ≤ T) (h0 : edge (c T) < q * φ T ^ 2) : EndsCrushed q c φ := by
  have key : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, FieldFlow q c φ → c 0 2 ≤ c 0 1 → edge (c 0) < q * φ 0 ^ 2 → EndsCrushed q c φ := fun {c φ} h h12 h0 => by
    obtain ⟨f, hf, h1, h2, h3, h4, h5⟩ := (h.uneven hq h12).crushed h0
    have h6 := sides_limit h5
    have h7 := (h4.atTop_div_const two_pos).congr fun t => half_log (c := c) t
    refine ⟨f, hf, h1, h2, h3, ?_, h7, ?_⟩
    · have h8 := h3.div h5 one_ne_zero
      rw [div_one] at h8
      refine h8.congr fun t => ?_
      have a1 := Real.exp_ne_zero (2 * c t 1)
      have a2 := Real.exp_ne_zero (2 * c t 2)
      simp only [Pi.div_apply]; field_simp
    · exact (h7.atTop_add h6.neg).congr fun t => by ring
  have hs := h.shift hT
  have back : EndsCrushed q (fun t => c (T + t)) (fun t => φ (T + t)) → EndsCrushed q c φ := fun ⟨f, hf, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨f, hf, from_shift T h1, h2, from_shift (f := fun t => exp (2 * c t 1)) T h3, from_shift (f := fun t => exp (2 * c t 2)) T h4, from_shift (f := fun t => c t 1 - c t 0) T h5, from_shift (f := fun t => c t 2 - c t 0) T h6⟩
  refine back ?_
  rcases le_total (c (T + 0) 2) (c (T + 0) 1) with h1 | h1
  · exact key hs h1 (by simpa using h0)
  · obtain ⟨f, hf, a1, a2, a3, a4, a5, a6⟩ := key hs.swap (by simpa using h1) (by
      have e : edge ![c T 0, c T 2, c T 1] = edge (c T) := by simp only [edge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      simpa [e] using h0)
    exact ⟨f, hf, a1, a2, by simpa using a4, by simpa using a3, by simpa using a6, by simpa using a5⟩

/-- **In the window for ever: on the line.** -/
theorem FieldFlow.ends_on_line {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ) (hq : 0 ≤ q) (hlo : ∀ t ≥ 0, exp (2 * c t 0) ≤ q * φ t ^ 2) (hhi : ∀ t ≥ 0, q * φ t ^ 2 ≤ edge (c t)) : EndsOnLine c := by
  have key : ∀ {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ}, FieldFlow q c φ → c 0 2 ≤ c 0 1 → (∀ t ≥ 0, exp (2 * c t 0) ≤ q * φ t ^ 2) → (∀ t ≥ 0, q * φ t ^ 2 ≤ edge (c t)) → EndsOnLine c := fun {c φ} h h12 hlo hhi => by
    obtain ⟨h1, h2⟩ := (h.uneven hq h12).line hlo hhi
    have h3 := (h1.div_const 2).congr fun t => half_log (c := c) t
    refine ⟨h3, ?_⟩
    have h4 := h3.sub (sides_limit h2)
    rw [sub_zero] at h4
    exact h4.congr fun t => by ring
  rcases le_total (c 0 2) (c 0 1) with h1 | h1
  · exact key h h1 hlo hhi
  · obtain ⟨a1, a2⟩ := key h.swap (by simpa using h1) (by simpa using hlo) (fun t ht => by
      have e : edge ![c t 0, c t 2, c t 1] = edge (c t) := by simp only [edge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [e]; exact hhi t ht)
    exact ⟨by simpa using a2, by simpa using a1⟩

/-- **The three endings**, for every flow with a field along one side, from any three sides. -/
theorem FieldFlow.three_endings {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ) (hq : 0 ≤ q) : EndsRound c ∨ EndsOnLine c ∨ EndsCrushed q c φ := by
  by_cases h1 : ∃ T ≥ 0, q * φ T ^ 2 < exp (2 * c T 0)
  · obtain ⟨T, hT, h1⟩ := h1; exact Or.inl (h.ends_round hq hT h1)
  by_cases h2 : ∃ T ≥ 0, edge (c T) < q * φ T ^ 2
  · obtain ⟨T, hT, h2⟩ := h2; exact Or.inr (Or.inr (h.ends_crushed hq hT h2))
  push Not at h1 h2
  exact Or.inr (Or.inl (h.ends_on_line hq h1 h2))

/-- **The two sides across the field always meet.** -/
theorem FieldFlow.across_meet {q : ℝ} {c : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} (h : FieldFlow q c φ) (hq : 0 ≤ q) : Tendsto (fun t => c t 1 - c t 2) atTop (𝓝 0) := by
  rcases h.three_endings hq with h1 | ⟨h1, h2⟩ | ⟨f, hf, -, h2, h3, h4, -, -⟩
  · have h2 : Tendsto (fun t => |c t 1 - c t 2|) atTop (𝓝 0) := by
      have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h3
      refine squeeze_zero (fun t => abs_nonneg _) (fun t => ?_) h3
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      unfold aniso; nlinarith [sq_nonneg (c t 0 - c t 1), sq_nonneg (c t 2 - c t 0)]
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2
  · have h3 := h1.sub h2
    rw [sub_self] at h3
    exact h3.congr fun t => by ring
  · refine sides_limit ?_
    have h5 := h3.div h4 h2.ne'
    rwa [div_self h2.ne'] at h5

end RH.MatterFlow

end

#print axioms RH.MatterFlow.trap
#print axioms RH.MatterFlow.Uneven.Y_le
#print axioms RH.MatterFlow.Uneven.XY_zero
#print axioms RH.MatterFlow.Uneven.fade
#print axioms RH.MatterFlow.Uneven.round
#print axioms RH.MatterFlow.Uneven.line
#print axioms RH.MatterFlow.Uneven.above
#print axioms RH.MatterFlow.Uneven.crushed
#print axioms RH.MatterFlow.FieldFlow.ends_round
#print axioms RH.MatterFlow.FieldFlow.ends_crushed
#print axioms RH.MatterFlow.FieldFlow.ends_on_line
#print axioms RH.MatterFlow.FieldFlow.three_endings
#print axioms RH.MatterFlow.FieldFlow.across_meet
