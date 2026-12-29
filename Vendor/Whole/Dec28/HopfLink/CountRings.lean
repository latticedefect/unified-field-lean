import Vendor.Whole.Dec28.HopfLink.Count
import Vendor.Whole.Dec28.HopfLink.Frames

/-!
# Two rings and two square frames, by counting

Tom, 2026-12-29: "Prove the crossing count".

A test of `Drawing.crossing_count` on the rings of `Rings.lean`. Seen from above the upright ring is a stretch of a line, run through there and back; when its centre is at `2 − s`, `0 < s < 2`, it crosses the flat ring at the point
`(1, 0)` twice, once above and once below. **`rings_count`**: both signs are `−1`, so the number is `−1`, as `rings_linked` found it from the jump.
**`squares_count`**: the same for two square frames, whose corners do not come into the drawing's crossings; it agrees with `shapes_linked`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set Filter Topology Matrix

theorem rings_drawing {s : ℝ} (h0 : 0 < s) (h2 : s < 2) : Drawing (ring₁ s) (ring₂ s) (fun _ : Fin 2 => 0) ![Real.arccos (s - 1), -Real.arccos (s - 1)] := by
  have hπ := Real.pi_pos
  have cθ : Real.cos (Real.arccos (s - 1)) = s - 1 := Real.cos_arccos (by linarith) (by linarith)
  have θ0 : 0 < Real.arccos (s - 1) := Real.arccos_pos.2 (by linarith)
  have θ1 : Real.arccos (s - 1) < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by rw [h, Real.cos_pi] at cθ; linarith
  have sθ : 0 < Real.sin (Real.arccos (s - 1)) := Real.sin_pos_of_pos_of_lt_pi θ0 θ1
  have c₁ := rings_family.closed₁ s
  have c₂ := rings_family.closed₂ s
  have s₁ := slice rings_family.smooth₁ s
  have s₂ := slice rings_family.smooth₂ s
  refine
    { lip₁ := lip_of_smooth (s₁.of_le (by norm_num)) c₁
      lip₂ := lip_of_smooth (s₂.of_le (by norm_num)) c₂
      closed₁ := c₁
      closed₂ := c₂
      apart := rings_miss h2 h0.ne'
      smooth₁ := fun i => s₁.contDiffAt
      smooth₂ := fun i => s₂.contDiffAt
      over₀ := fun i => ?_
      over₁ := fun i => ?_
      clean := fun i => ?_
      all := fun x y e₀ e₁ => ?_
      once := fun i j m n _ h => ?_ }
  · fin_cases i <;> simp [ring₁, ring₂, cθ] <;> norm_num
  · fin_cases i <;> simp [ring₁, ring₂]
  · rw [(ring₁_deriv s _).deriv, (ring₂_deriv s _).deriv]
    fin_cases i <;> simp [flatArea, sθ.ne']
  · simp only [ring₁, ring₂, cons_val_zero, cons_val_one] at e₀ e₁
    have cx : Real.cos x = 1 := by
      rcases unit_of_sin e₁ with h | h
      · exact h
      · rw [h] at e₀; linarith [Real.neg_one_le_cos y]
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff x).1 cx
    have cy : Real.cos (Real.arccos (s - 1)) = Real.cos y := by rw [cθ]; linarith
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 cy
    · exact ⟨0, m, k, by simp only [zero_add]; exact hm.symm, by change y = Real.arccos (s - 1) + k * (2 * Real.pi); rw [hk]; ring⟩
    · exact ⟨1, m, k, by simp only [zero_add]; exact hm.symm, by change y = -Real.arccos (s - 1) + k * (2 * Real.pi); rw [hk]; ring⟩
  · have no : ∀ n : ℤ, 2 * Real.arccos (s - 1) ≠ n * (2 * Real.pi) := fun n e => by
      have a : (0 : ℝ) < n := by by_contra hn; nlinarith [not_lt.1 hn]
      have b : (n : ℝ) < 1 := by by_contra hn; nlinarith [not_lt.1 hn]
      have a' : 0 < n := by exact_mod_cast a
      have b' : n < 1 := by exact_mod_cast b
      omega
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one] at h ⊢
    · exact absurd (show 2 * Real.arccos (s - 1) = n * (2 * Real.pi) by linarith) (no n)
    · exact absurd (show 2 * Real.arccos (s - 1) = ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith) (no (-n))

/-- **Two crossings, both `−1`: the number is `−1`.** -/
theorem rings_count {s : ℝ} (h0 : 0 < s) (h2 : s < 2) : gaussLink (ring₁ s) (ring₂ s) = -1 := by
  have cθ : Real.cos (Real.arccos (s - 1)) = s - 1 := Real.cos_arccos (by linarith) (by linarith)
  have θ1 : Real.arccos (s - 1) < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by rw [h, Real.cos_pi] at cθ; linarith
  have sθ : 0 < Real.sin (Real.arccos (s - 1)) := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 (by linarith)) θ1
  have e : ∀ v, Real.sin v ≠ 0 → crossSign (ring₁ s) (ring₂ s) 0 v = -1 := fun v hv => by
    have n : ¬ 0 < (ring₁ s 0 2 - ring₂ s v 2) * flatArea (deriv (ring₁ s) 0) (deriv (ring₂ s) v) := by
      rw [(ring₁_deriv s _).deriv, (ring₂_deriv s _).deriv]
      simp only [ring₁, ring₂, flatArea, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, Real.sin_zero, Real.cos_zero]
      nlinarith [sq_nonneg (Real.sin v)]
    rw [crossSign, sgn, if_neg n]
  rw [(rings_drawing h0 h2).crossing_count, Fin.sum_univ_two]
  simp only [cons_val_zero, cons_val_one]
  rw [e _ sθ.ne', e _ (by rw [Real.sin_neg]; exact neg_ne_zero.2 sθ.ne')]
  norm_num

/-! ## Two square frames -/

/-- Near the middle of its upper and lower side the square is `|sin|`. -/
theorem square_side {v ε : ℝ} (hs : Real.sin v = ε) (hc : Real.cos v = 0) (hε : ε * ε = 1) : square =ᶠ[𝓝 v] fun u => ε * Real.sin u := by
  have a : ∀ᶠ u in 𝓝 v, |Real.cos u| < ε * Real.sin u := Real.continuous_cos.abs.continuousAt.eventually_lt (continuous_const.mul Real.continuous_sin).continuousAt (by rw [hc, hs, hε, abs_zero]; exact one_pos)
  have b : |ε| = 1 := by have := abs_mul_abs_self ε; rw [hε] at this; nlinarith [abs_nonneg ε]
  filter_upwards [a] with u hu
  have p : 0 < ε * Real.sin u := (abs_nonneg _).trans_lt hu
  have k : |Real.sin u| = ε * Real.sin u := by rw [← abs_of_pos p, abs_mul, b, one_mul]
  rw [square, k]; exact max_eq_right hu.le

theorem side_slope (x y : ℝ) {v ε : ℝ} (hs : Real.sin v = ε) (hc : Real.cos v = 0) (hε : ε * ε = 1) : HasDerivAt (stand square x y) ![-ε, 0, 0] v := by
  have e0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  have h := square_side hs hc hε
  have d₁ : HasDerivAt (fun u => ε * Real.sin u) 0 v := by simpa [hc] using (Real.hasDerivAt_sin v).const_mul ε
  have d₂ := d₁.congr_of_eventuallyEq h
  have q : square v = 1 := by rw [h.eq_of_nhds, hs, hε]
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · have k := ((Real.hasDerivAt_cos v).fun_div d₂ (by rw [q]; exact one_ne_zero)).const_add x
    change HasDerivAt (fun u => x + Real.cos u / square u) (-ε) v
    simpa [q, hs, hc] using k
  · exact hasDerivAt_const v y
  · have k := (Real.hasDerivAt_sin v).fun_div d₂ (by rw [q]; exact one_ne_zero)
    change HasDerivAt (fun u => Real.sin u / square u) 0 v
    simpa [q, hs, hc] using k

theorem squares_drawing : Drawing (flat square 1) (upright square 1) (fun _ : Fin 2 => 0) ![Real.pi / 2, -(Real.pi / 2)] := by
  have hπ := Real.pi_pos
  have a0 : HasDerivAt square 0 0 := by simpa using (Real.hasDerivAt_cos 0).congr_of_eventuallyEq square_near_zero
  have sl := flat_slope a0 (square_shape.axis 0 Real.sin_zero) 1
  have sm : ∀ {v ε : ℝ}, Real.sin v = ε → Real.cos v = 0 → ε * ε = 1 → ContDiffAt ℝ 2 (upright square 1) v := fun {v ε} hs hc hε =>
    ContDiffAt.comp v (g := fun p : ℝ × ℝ => stand square (2 - p.1) 0 p.2) (f := fun u : ℝ => ((1 : ℝ), u))
      (stand_smooth ((contDiff_const.mul Real.contDiff_sin).contDiffAt.congr_of_eventuallyEq (square_side hs hc hε)) (square_shape.pos v).ne' (contDiff_const.sub contDiff_id) contDiff_const 1) (contDiff_const.prodMk contDiff_id).contDiffAt
  refine
    { lip₁ := flat_lip square_shape 1
      lip₂ := stand_lip square_shape _ _
      closed₁ := flat_closed square_shape 1
      closed₂ := stand_closed square_shape _ _
      apart := fun t u e => rings_miss (s := 1) (by norm_num) one_ne_zero t u (frames_touch square_shape square_shape e)
      smooth₁ := fun i => ContDiffAt.comp (0 : ℝ) (g := fun p : ℝ × ℝ => flat square p.1 p.2) (f := fun u : ℝ => ((1 : ℝ), u)) (flat_smooth square_smooth_zero (square_shape.pos 0).ne' 1) (contDiff_const.prodMk contDiff_id).contDiffAt
      smooth₂ := fun i => ?_
      over₀ := fun i => ?_
      over₁ := fun i => ?_
      clean := fun i => ?_
      all := fun x y e₀ e₁ => ?_
      once := fun i j m n _ h => ?_ }
  · fin_cases i
    · exact sm (ε := 1) Real.sin_pi_div_two Real.cos_pi_div_two (by norm_num)
    · exact sm (v := -(Real.pi / 2)) (ε := -1) (by rw [Real.sin_neg, Real.sin_pi_div_two]) (by rw [Real.cos_neg, Real.cos_pi_div_two]) (by norm_num)
  · fin_cases i <;> simp [flat, upright, stand, square_shape.axis 0 Real.sin_zero] <;> norm_num
  · fin_cases i <;> simp [flat, upright, stand]
  · rw [sl.deriv]
    fin_cases i
    · change flatArea _ (deriv (stand square (2 - 1) 0) (Real.pi / 2)) ≠ 0
      rw [(side_slope (2 - 1) 0 (ε := 1) Real.sin_pi_div_two Real.cos_pi_div_two (by norm_num)).deriv]; simp [flatArea]
    · change flatArea _ (deriv (stand square (2 - 1) 0) (-(Real.pi / 2))) ≠ 0
      rw [(side_slope (2 - 1) 0 (ε := -1) (by rw [Real.sin_neg, Real.sin_pi_div_two]) (by rw [Real.cos_neg, Real.cos_pi_div_two]) (by norm_num)).deriv]; simp [flatArea]
  · simp only [flat, upright, stand, cons_val_zero, cons_val_one] at e₀ e₁
    have sx : Real.sin x = 0 := by rcases div_eq_zero_iff.1 e₁ with k | k; exacts [k, absurd k (square_shape.pos x).ne']
    rw [square_shape.axis x sx, div_one] at e₀
    have by1 : -1 ≤ Real.cos y / square y := by
      rw [le_div_iff₀ (square_shape.pos y)]
      have : |Real.cos y| ≤ square y := le_max_left _ _
      linarith [(abs_le.1 this).1]
    have cx : Real.cos x = 1 := by
      rcases unit_of_sin sx with h | h
      · exact h
      · rw [h] at e₀; linarith
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff x).1 cx
    have cy : Real.cos y = 0 := by
      have : Real.cos y / square y = 0 := by linarith
      rcases div_eq_zero_iff.1 this with k | k; exacts [k, absurd k (square_shape.pos y).ne']
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 (show Real.cos (Real.pi / 2) = Real.cos y by rw [cy, Real.cos_pi_div_two])
    · exact ⟨0, m, k, by simp only [zero_add]; exact hm.symm, by change y = Real.pi / 2 + k * (2 * Real.pi); rw [hk]; ring⟩
    · exact ⟨1, m, k, by simp only [zero_add]; exact hm.symm, by change y = -(Real.pi / 2) + k * (2 * Real.pi); rw [hk]; ring⟩
  · have no : ∀ n : ℤ, Real.pi ≠ n * (2 * Real.pi) := fun n e => by
      have a : (0 : ℝ) < n := by by_contra hn; nlinarith [not_lt.1 hn]
      have b : (n : ℝ) < 1 := by by_contra hn; nlinarith [not_lt.1 hn]
      have a' : 0 < n := by exact_mod_cast a
      have b' : n < 1 := by exact_mod_cast b
      omega
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one] at h ⊢
    · exact absurd (show Real.pi = n * (2 * Real.pi) by linarith) (no n)
    · exact absurd (show Real.pi = ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith) (no (-n))

/-- **The square frames, by counting: `−1`.** -/
theorem squares_count : gaussLink (flat square 1) (upright square 1) = -1 := by
  have a0 : HasDerivAt square 0 0 := by simpa using (Real.hasDerivAt_cos 0).congr_of_eventuallyEq square_near_zero
  have sl := flat_slope a0 (square_shape.axis 0 Real.sin_zero) 1
  have e : ∀ {v ε : ℝ}, Real.sin v = ε → Real.cos v = 0 → ε * ε = 1 → crossSign (flat square 1) (upright square 1) 0 v = -1 := fun {v ε} hs hc hε => by
    have q : square v = 1 := by rw [(square_side hs hc hε).eq_of_nhds, hs, hε]
    have k : (flat square 1 0 2 - upright square 1 v 2) * flatArea (deriv (flat square 1) 0) (deriv (upright square 1) v) = -(ε * ε) := by
      rw [sl.deriv, show upright square 1 = stand square (2 - 1) 0 from rfl, (side_slope (2 - 1) 0 hs hc hε).deriv]
      simp [flat, stand, flatArea, q, hs]
    rw [crossSign, k, hε, sgn, if_neg (by norm_num)]
  rw [squares_drawing.crossing_count, Fin.sum_univ_two]
  simp only [cons_val_zero, cons_val_one]
  rw [e Real.sin_pi_div_two Real.cos_pi_div_two (by norm_num), e (v := -(Real.pi / 2)) (ε := -1) (by rw [Real.sin_neg, Real.sin_pi_div_two]) (by rw [Real.cos_neg, Real.cos_pi_div_two]) (by norm_num)]
  norm_num

end RH.HopfLink
