import Vendor.Whole.Dec28.HopfLink.CornerPass
import Vendor.Whole.Dec28.HopfLink.Rings

/-!
# Square frames

Tom, 2026-12-28: "Prove it for curves with sharp corners".

A test of the corner theorems on real corners. A frame is the unit circle drawn out to another shape: the point in the direction `t` is divided by `q t`. `Shape q` asks that `q` is closed, has no jumps in it, stays above `1/2`,
and is `1` in the four directions that matter; `square t = max |cos t| |sin t|` and `diamond t = |cos t| + |sin t|` are shapes.

* **`shapes_linked`**, **`shapes_apart`**: a flat frame and an upright one, of any two shapes, have the linking number `−1` when the one is through the other and `0` when it is not. They are drawn out of the two rings without
  touching (`link_homotopy`).
* **`squares_cross`**, **`squares_jump`**: two square frames cross at the middle of a side; `CornerCrossing.corner_jump` gives `−1`, as it should.
* **`tip_through`**, **`tip_jump`**: the corner of a diamond goes through a square frame. The arms agree: `−1`.
* **`tip_brush`**, **`brush_jump`**: the square frame goes past the tip of the diamond from the side and touches it. The arms differ: nothing changes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology Matrix
open scoped NNReal

/-! ## 1. Shapes -/

structure Shape (q : ℝ → ℝ) : Prop where
  closed : ∀ t, q (t + 2 * Real.pi) = q t
  lip : ∃ L : ℝ≥0, LipschitzWith L q
  low : ∀ t, 1 / 2 ≤ q t
  axis : ∀ t, Real.sin t = 0 → q t = 1

def square (t : ℝ) : ℝ := max |Real.cos t| |Real.sin t|
def diamond (t : ℝ) : ℝ := |Real.cos t| + |Real.sin t|

theorem abs_cos_lip : LipschitzWith 1 fun t => |Real.cos t| := LipschitzWith.of_dist_le_mul fun x y => by
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by have := Real.lipschitzWith_cos.dist_le_mul x y; rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this)
theorem abs_sin_lip : LipschitzWith 1 fun t => |Real.sin t| := LipschitzWith.of_dist_le_mul fun x y => by
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by have := Real.lipschitzWith_sin.dist_le_mul x y; rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this)

theorem abs_cos_axis {t : ℝ} (h : Real.sin t = 0) : |Real.cos t| = 1 := by rcases unit_of_sin h with e | e <;> simp [e]

theorem square_shape : Shape square where
  closed t := by simp only [square, Real.cos_add_two_pi, Real.sin_add_two_pi]
  lip := ⟨_, abs_cos_lip.max abs_sin_lip⟩
  low t := by
    by_contra h
    obtain ⟨a, b⟩ := max_lt_iff.1 (not_le.1 h)
    have := Real.sin_sq_add_cos_sq t
    rw [← sq_abs (Real.sin t), ← sq_abs (Real.cos t)] at this
    nlinarith [abs_nonneg (Real.sin t), abs_nonneg (Real.cos t)]
  axis t h := by rw [square, abs_cos_axis h, h, abs_zero]; exact max_eq_left zero_le_one

theorem diamond_shape : Shape diamond where
  closed t := by simp only [diamond, Real.cos_add_two_pi, Real.sin_add_two_pi]
  lip := ⟨_, abs_cos_lip.add abs_sin_lip⟩
  low t := by
    have := Real.sin_sq_add_cos_sq t
    rw [← sq_abs (Real.sin t), ← sq_abs (Real.cos t)] at this
    unfold diamond
    nlinarith [abs_nonneg (Real.sin t), abs_nonneg (Real.cos t)]
  axis t h := by rw [diamond, abs_cos_axis h, h, abs_zero, add_zero]

theorem Shape.pos {q : ℝ → ℝ} (h : Shape q) (t : ℝ) : 0 < q t := by linarith [h.low t]
theorem Shape.cont {q : ℝ → ℝ} (h : Shape q) : Continuous q := h.lip.choose_spec.continuous

/-- From the circle to the shape. -/
def mix (q : ℝ → ℝ) (s t : ℝ) : ℝ := 1 - s + s * q t

theorem mix_shape {q : ℝ → ℝ} (h : Shape q) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Shape (mix q s) where
  closed t := by simp only [mix, h.closed]
  lip := by
    obtain ⟨L, hL⟩ := h.lip
    refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := hL.dist_le_mul x y
    rw [Real.dist_eq] at this ⊢
    rw [show mix q s x - mix q s y = s * (q x - q y) by simp only [mix]; ring, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans this
  low t := by have := h.low t; simp only [mix]; nlinarith
  axis t a := by simp only [mix, h.axis t a]; ring

/-! ## 2. Frames -/

/-- The flat frame. -/
def flat (q : ℝ → ℝ) (_ t : ℝ) : V3 := ![Real.cos t / q t, Real.sin t / q t, 0]
/-- An upright frame with its centre at `(x, y, 0)`. -/
def stand (q : ℝ → ℝ) (x y u : ℝ) : V3 := ![x + Real.cos u / q u, y, Real.sin u / q u]
/-- The upright frame that comes nearer. -/
def upright (q : ℝ → ℝ) (s u : ℝ) : V3 := stand q (2 - s) 0 u

theorem lip_over {q : ℝ → ℝ} (h : Shape q) {v : ℝ → V3} (hv : ContDiff ℝ 1 v) (c : ∀ t, v (t + 2 * Real.pi) = v t) (e : V3) : ∃ L : ℝ≥0, LipschitzWith L fun t => (q t)⁻¹ • v t + e := by
  obtain ⟨A, hA⟩ := lip_of_smooth hv c
  obtain ⟨B, hB⟩ := h.lip
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hv.continuous.continuousOn
  have hM' : ∀ t, ‖v t‖ ≤ M := fun t => by obtain ⟨s, hs, k⟩ := back c t; rw [k]; exact hM s hs
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  refine ⟨2 * A + 4 * B * Real.toNNReal M, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have px := h.pos x
  have py := h.pos y
  have ix : (q x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ px two_pos]; linarith [h.low x]
  have iy : (q y)⁻¹ ≤ 2 := by rw [inv_le_comm₀ py two_pos]; linarith [h.low y]
  have a := hA.dist_le_mul x y
  have b := hB.dist_le_mul x y
  rw [dist_eq_norm] at a
  rw [Real.dist_eq] at b
  have b' : |(q x)⁻¹ - (q y)⁻¹| ≤ 4 * (B * dist x y) := by
    rw [inv_sub_inv px.ne' py.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos px py), div_eq_mul_inv, mul_inv, mul_comm]
    have : (q x)⁻¹ * (q y)⁻¹ ≤ 2 * 2 := by gcongr
    calc (q x)⁻¹ * (q y)⁻¹ * |q x - q y| ≤ 2 * 2 * (B * dist x y) := by gcongr
      _ = 4 * (B * dist x y) := by ring
  rw [dist_add_right, dist_eq_norm, show (q x)⁻¹ • v x - (q y)⁻¹ • v y = (q x)⁻¹ • (v x - v y) + ((q x)⁻¹ - (q y)⁻¹) • v y by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 px)]
  calc (q x)⁻¹ * ‖v x - v y‖ + |(q x)⁻¹ - (q y)⁻¹| * ‖v y‖ ≤ 2 * (A * dist x y) + 4 * (B * dist x y) * M := by gcongr; exact hM' y
    _ = _ := by push_cast; rw [Real.coe_toNNReal M M0]; ring

theorem flat_lip {q : ℝ → ℝ} (h : Shape q) (s : ℝ) : ∃ L : ℝ≥0, LipschitzWith L (flat q s) := by
  have k := lip_over h (v := ring₁ 0) ((slice rings_family.smooth₁ 0).of_le (by norm_num)) (rings_family.closed₁ 0) 0
  convert k using 4 with L t
  funext i; fin_cases i <;> simp [flat, ring₁, div_eq_inv_mul]

theorem stand_lip {q : ℝ → ℝ} (h : Shape q) (x y : ℝ) : ∃ L : ℝ≥0, LipschitzWith L (stand q x y) := by
  have k := lip_over h (v := fun u => ring₂ 2 u) ((slice rings_family.smooth₂ 2).of_le (by norm_num)) (rings_family.closed₂ 2) ![x, y, 0]
  convert k using 4 with L u
  funext i; fin_cases i <;> simp [stand, ring₂, div_eq_inv_mul, add_comm]

theorem flat_closed {q : ℝ → ℝ} (h : Shape q) (s t : ℝ) : flat q s (t + 2 * Real.pi) = flat q s t := by simp only [flat, h.closed, Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem stand_closed {q : ℝ → ℝ} (h : Shape q) (x y t : ℝ) : stand q x y (t + 2 * Real.pi) = stand q x y t := by simp only [stand, h.closed, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Continuity of a frame whose shape, place and direction all change. -/
theorem flat_cont {A : Type*} [TopologicalSpace A] {q : A → ℝ → ℝ} {t : A → ℝ} (hq : Continuous fun a => q a (t a)) (ht : Continuous t) (h0 : ∀ a, q a (t a) ≠ 0) : Continuous fun a => flat (q a) 0 (t a) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (Real.continuous_cos.comp ht).div hq h0
  · exact (Real.continuous_sin.comp ht).div hq h0
  · exact continuous_const
theorem stand_cont {A : Type*} [TopologicalSpace A] {q : A → ℝ → ℝ} {x y t : A → ℝ} (hq : Continuous fun a => q a (t a)) (hx : Continuous x) (hy : Continuous y) (ht : Continuous t) (h0 : ∀ a, q a (t a) ≠ 0) : Continuous fun a => stand (q a) (x a) (y a) (t a) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hx.add ((Real.continuous_cos.comp ht).div hq h0)
  · exact hy
  · exact (Real.continuous_sin.comp ht).div hq h0

/-- **Frames touch only where the rings touch.** -/
theorem frames_touch {q q' : ℝ → ℝ} (h : Shape q) (h' : Shape q') {s t u : ℝ} (e : flat q s t = upright q' s u) : ring₁ s t = ring₂ s u := by
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp only [flat, upright, stand, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons] at e0 e1 e2
  have a : Real.sin t = 0 := by rcases div_eq_zero_iff.1 e1 with k | k; exacts [k, absurd k (h.pos t).ne']
  have b : Real.sin u = 0 := by rcases div_eq_zero_iff.1 e2.symm with k | k; exacts [k, absurd k (h'.pos u).ne']
  rw [h.axis t a, h'.axis u b, div_one, div_one] at e0
  funext i; fin_cases i <;> simp [ring₁, ring₂, a, b, e0]

/-- The frames of any two shapes have the linking number of the rings. -/
theorem shapes_rings {q q' : ℝ → ℝ} (h : Shape q) (h' : Shape q') {s : ℝ} (h1 : s < 2) (h0 : s ≠ 0) : gaussLink (flat q s) (upright q' s) = gaussLink (ring₁ s) (ring₂ s) := by
  have pq : ∀ {q : ℝ → ℝ}, Shape q → ∀ p : ℝ × ℝ, mix q (projIcc 0 1 zero_le_one p.1) p.2 ≠ 0 := fun h p => ((mix_shape h (projIcc 0 1 zero_le_one p.1).2.1 (projIcc 0 1 zero_le_one p.1).2.2).pos p.2).ne'
  have cq : ∀ {q : ℝ → ℝ}, Shape q → Continuous fun p : ℝ × ℝ => mix q (projIcc (0 : ℝ) 1 zero_le_one p.1) p.2 := fun h => by
    have c : Continuous fun p : ℝ × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one p.1 : Icc (0 : ℝ) 1) : ℝ) := continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    exact (continuous_const.sub c).add (c.mul (h.cont.comp continuous_snd))
  have k := link_homotopy (Γ := fun r t => flat (mix q (projIcc (0 : ℝ) 1 zero_le_one r)) 0 t) (Δ := fun r u => stand (mix q' (projIcc (0 : ℝ) 1 zero_le_one r)) (2 - s) 0 u)
    (flat_cont (q := fun p : ℝ × ℝ => mix q (projIcc (0 : ℝ) 1 zero_le_one p.1)) (cq h) continuous_snd (pq h))
    (stand_cont (q := fun p : ℝ × ℝ => mix q' (projIcc (0 : ℝ) 1 zero_le_one p.1)) (cq h') continuous_const continuous_const continuous_snd (pq h'))
    (fun r t => flat_closed (mix_shape h (projIcc 0 1 zero_le_one r).2.1 (projIcc 0 1 zero_le_one r).2.2) 0 t) (fun r t => stand_closed (mix_shape h' (projIcc 0 1 zero_le_one r).2.1 (projIcc 0 1 zero_le_one r).2.2) _ _ t)
    (I := Icc 0 1) isPreconnected_Icc (fun r _ => flat_lip (mix_shape h (projIcc 0 1 zero_le_one r).2.1 (projIcc 0 1 zero_le_one r).2.2) 0) (fun r _ => stand_lip (mix_shape h' (projIcc 0 1 zero_le_one r).2.1 (projIcc 0 1 zero_le_one r).2.2) _ _)
    (fun r _ t u e => rings_miss h1 h0 t u (frames_touch (mix_shape h (projIcc 0 1 zero_le_one r).2.1 (projIcc 0 1 zero_le_one r).2.2) (mix_shape h' (projIcc 0 1 zero_le_one r).2.1 (projIcc 0 1 zero_le_one r).2.2) (s := s) e))
    (s₁ := 0) (s₂ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have m0 : ∀ q : ℝ → ℝ, mix q (projIcc (0 : ℝ) 1 zero_le_one 0) = fun _ => 1 := fun q => funext fun t => by rw [projIcc_left]; simp [mix]
  have m1 : ∀ q : ℝ → ℝ, mix q (projIcc (0 : ℝ) 1 zero_le_one 1) = q := fun q => funext fun t => by rw [projIcc_right]; simp [mix]
  simp only [m0, m1] at k
  have r1 : (fun t => flat (fun _ => 1) 0 t) = ring₁ s := funext fun t => by simp [flat, ring₁]
  have r2 : (fun u => stand (fun _ => 1) (2 - s) 0 u) = ring₂ s := funext fun u => by simp [stand, ring₂]
  rw [r1, r2] at k
  exact k

/-- **Two frames of any shapes, one through the other: `−1`.** -/
theorem shapes_linked {q q' : ℝ → ℝ} (h : Shape q) (h' : Shape q') {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : gaussLink (flat q s) (upright q' s) = -1 := by
  rw [shapes_rings h h' (by linarith) h0.ne', rings_linked h0 h1]

/-- **Before that: `0`.** -/
theorem shapes_apart {q q' : ℝ → ℝ} (h : Shape q) (h' : Shape q') {s : ℝ} (hs : s < 0) : gaussLink (flat q s) (upright q' s) = 0 := by
  rw [shapes_rings h h' (by linarith) hs.ne, rings_apart hs]

/-! ## 3. Two square frames cross at the middle of a side -/

theorem flat_smooth {q : ℝ → ℝ} {t₀ : ℝ} (hq : ContDiffAt ℝ 2 q t₀) (h0 : q t₀ ≠ 0) (s : ℝ) : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => flat q p.1 p.2) (s, t₀) := by
  have k : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => q p.2) (s, t₀) := ContDiffAt.comp (s, t₀) (g := q) (f := Prod.snd) hq contDiffAt_snd
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (Real.contDiff_cos.comp contDiff_snd).contDiffAt.div k h0
  · exact (Real.contDiff_sin.comp contDiff_snd).contDiffAt.div k h0
  · exact contDiffAt_const
theorem stand_smooth {q x y : ℝ → ℝ} {t₀ : ℝ} (hq : ContDiffAt ℝ 2 q t₀) (h0 : q t₀ ≠ 0) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y) (s : ℝ) : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => stand q (x p.1) (y p.1) p.2) (s, t₀) := by
  have k : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => q p.2) (s, t₀) := ContDiffAt.comp (s, t₀) (g := q) (f := Prod.snd) hq contDiffAt_snd
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (hx.comp contDiff_fst).contDiffAt.add ((Real.contDiff_cos.comp contDiff_snd).contDiffAt.div k h0)
  · exact (hy.comp contDiff_fst).contDiffAt
  · exact (Real.contDiff_sin.comp contDiff_snd).contDiffAt.div k h0

theorem flat_slope {q : ℝ → ℝ} {k : ℝ} (hq : HasDerivAt q k 0) (h0 : q 0 = 1) (s : ℝ) : HasDerivAt (flat q s) ![-k, 1, 0] 0 := hasDerivAt_pi.2 fun i => by
  fin_cases i
  · have := (Real.hasDerivAt_cos 0).fun_div hq (by rw [h0]; exact one_ne_zero)
    change HasDerivAt (fun t => Real.cos t / q t) (-k) 0
    simpa [h0] using this
  · have := (Real.hasDerivAt_sin 0).fun_div hq (by rw [h0]; exact one_ne_zero)
    change HasDerivAt (fun t => Real.sin t / q t) 1 0
    simpa [h0] using this
  · exact hasDerivAt_const 0 0

/-- Near the middle of its side the square is `|cos|`. -/
theorem square_near {t₀ : ℝ} (h : Real.sin t₀ = 0) : square =ᶠ[𝓝 t₀] fun t => |Real.cos t| := by
  have a : ∀ᶠ t in 𝓝 t₀, |Real.sin t| < |Real.cos t| := (Real.continuous_sin.abs.continuousAt).eventually_lt Real.continuous_cos.abs.continuousAt (by rw [h, abs_zero, abs_cos_axis h]; exact one_pos)
  filter_upwards [a] with t ht using max_eq_left ht.le

theorem square_near_pi : square =ᶠ[𝓝 Real.pi] fun t => -Real.cos t := by
  refine (square_near Real.sin_pi).trans ?_
  have a : ∀ᶠ t in 𝓝 Real.pi, Real.cos t < 0 := Real.continuous_cos.continuousAt.eventually (gt_mem_nhds (by rw [Real.cos_pi]; norm_num))
  filter_upwards [a] with t ht using abs_of_neg ht

theorem square_near_zero : square =ᶠ[𝓝 0] fun t => Real.cos t := by
  refine (square_near Real.sin_zero).trans ?_
  have a : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Real.cos t := Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by rw [Real.cos_zero]; norm_num))
  filter_upwards [a] with t ht using abs_of_pos ht

theorem square_smooth_pi : ContDiffAt ℝ 2 square Real.pi := (Real.contDiff_cos.neg.contDiffAt).congr_of_eventuallyEq square_near_pi
theorem square_smooth_zero : ContDiffAt ℝ 2 square 0 := (Real.contDiff_cos.contDiffAt).congr_of_eventuallyEq square_near_zero

/-- The side of the upright square goes straight down at its middle. -/
theorem stand_slope (x y : ℝ) : HasDerivAt (stand square x y) ![0, 0, -1] Real.pi := by
  have e : stand square x y =ᶠ[𝓝 Real.pi] fun u => ![x - 1, y, -Real.tan u] := by
    have a : ∀ᶠ t in 𝓝 Real.pi, Real.cos t < 0 := Real.continuous_cos.continuousAt.eventually (gt_mem_nhds (by rw [Real.cos_pi]; norm_num))
    filter_upwards [square_near_pi, a] with u hu hc
    rw [stand, hu, div_neg, div_self hc.ne, div_neg, ← Real.tan_eq_sin_div_cos]; rfl
  refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_pi.2 fun i => ?_) e
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · have := (Real.hasDerivAt_tan (x := Real.pi) (by simp)).fun_neg
    change HasDerivAt (fun t => -Real.tan t) (-1) Real.pi
    simpa using this

theorem square_cont₂ {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) : Continuous fun p : ℝ × ℝ => stand square (x p.1) (y p.1) p.2 :=
  stand_cont (q := fun _ => square) (square_shape.cont.comp continuous_snd) (hx.comp continuous_fst) (hy.comp continuous_fst) continuous_snd fun p => (square_shape.pos p.2).ne'

/-- The velocity of the flat frame against the upright one. -/
theorem frame_motion (q : ℝ → ℝ) : deriv (fun s => flat q s 0 - upright square s Real.pi) 0 = ![1, 0, 0] := by
  have e : (fun s => flat q s 0 - upright square s Real.pi) = fun s : ℝ => s • (![1, 0, 0] : V3) + (flat q 0 0 - upright square 0 Real.pi) := funext fun s => by
    funext i; fin_cases i <;> simp [flat, upright, stand]; ring
  rw [e]
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (![1, 0, 0] : V3)).add_const (flat q 0 0 - upright square 0 Real.pi)).deriv

theorem squares_cross : CornerCrossing (flat square) (upright square) 1 0 Real.pi where
  cont₁ := flat_cont (q := fun _ : ℝ × ℝ => square) (square_shape.cont.comp continuous_snd) continuous_snd fun p => (square_shape.pos p.2).ne'
  cont₂ := square_cont₂ (continuous_const.sub continuous_id) continuous_const
  lip₁ := flat_lip square_shape
  lip₂ _ := stand_lip square_shape _ _
  closed₁ := flat_closed square_shape
  closed₂ _ := stand_closed square_shape _ _
  smooth₁ := flat_smooth square_smooth_zero (square_shape.pos 0).ne' 0
  smooth₂ := stand_smooth square_smooth_pi (square_shape.pos Real.pi).ne' (contDiff_const.sub contDiff_id) contDiff_const 0
  pos := one_pos
  apart s h1 h0 t u e := rings_cross.apart s h1 h0 t u (frames_touch square_shape square_shape e)
  meet := by
    funext i; fin_cases i <;> simp [flat, upright, stand, square_shape.axis 0 Real.sin_zero, square_shape.axis Real.pi Real.sin_pi]; norm_num
  once x y hx hy e := rings_cross.once x y hx hy (frames_touch square_shape square_shape e)

theorem squares_speed : speed (flat square) (upright square) 0 Real.pi = -1 := by
  have a : HasDerivAt square 0 0 := by
    have := (Real.hasDerivAt_cos 0).congr_of_eventuallyEq square_near_zero
    simpa using this
  rw [speed, frame_motion, (flat_slope a (square_shape.axis 0 Real.sin_zero) 0).deriv, show upright square 0 = stand square (2 - 0) 0 from rfl, (stand_slope _ _).deriv]
  simp [det3]

/-- **The jump of two square frames is `−1`**: `CornerCrossing.corner_jump` agrees with `shapes_linked` and `shapes_apart`. -/
theorem squares_jump {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hs' : s' < 0) (hs2 : -1 ≤ s') : gaussLink (flat square s) (upright square s) - gaussLink (flat square s') (upright square s') = -1 := by
  rw [squares_cross.corner_jump (by rw [squares_speed]; norm_num) hs hs1 hs' hs2, squares_speed, sgn, if_neg (by norm_num)]

/-! ## 4. The tip of a diamond -/

theorem diamond_left {t : ℝ} (h : 0 - 1 ≤ t) (h' : t ≤ 0) : diamond t = Real.cos t - Real.sin t := by
  have hπ := Real.pi_gt_three
  rw [diamond, abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)), abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h' (by linarith))]; ring
theorem diamond_right {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 0 + 1) : diamond t = Real.cos t + Real.sin t := by
  have hπ := Real.pi_gt_three
  rw [diamond, abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)), abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))]

/-- **The corner of a diamond goes through a square frame.** -/
theorem tip_through : CornerPass (flat diamond) (flat fun t => Real.cos t - Real.sin t) (flat fun t => Real.cos t + Real.sin t) (upright square) 1 1 0 Real.pi where
  cont₁ := flat_cont (q := fun _ : ℝ × ℝ => diamond) (diamond_shape.cont.comp continuous_snd) continuous_snd fun p => (diamond_shape.pos p.2).ne'
  cont₂ := square_cont₂ (continuous_const.sub continuous_id) continuous_const
  lip₁ := flat_lip diamond_shape
  lip₂ _ := stand_lip square_shape _ _
  closed₁ := flat_closed diamond_shape
  closed₂ _ := stand_closed square_shape _ _
  room := one_pos
  left s t _ h h' := by simp only [flat, diamond_left h h']
  right s t _ h h' := by simp only [flat, diamond_right h h']
  smoothl := flat_smooth (Real.contDiff_cos.sub Real.contDiff_sin).contDiffAt (by simp) 0
  smoothr := flat_smooth (Real.contDiff_cos.add Real.contDiff_sin).contDiffAt (by simp) 0
  smooth₂ := stand_smooth square_smooth_pi (square_shape.pos Real.pi).ne' (contDiff_const.sub contDiff_id) contDiff_const 0
  pos := one_pos
  apart s h1 h0 t u e := rings_cross.apart s h1 h0 t u (frames_touch diamond_shape square_shape e)
  meet := by
    funext i; fin_cases i <;> simp [flat, upright, stand, diamond_shape.axis 0 Real.sin_zero, square_shape.axis Real.pi Real.sin_pi]; norm_num
  once x y hx hy e := rings_cross.once x y hx hy (frames_touch diamond_shape square_shape e)

theorem left_slope : HasDerivAt (flat (fun t => Real.cos t - Real.sin t) 0) ![1, 1, 0] 0 := by
  have a : HasDerivAt (fun t => Real.cos t - Real.sin t) (-1) 0 := by simpa using (Real.hasDerivAt_cos 0).fun_sub (Real.hasDerivAt_sin 0)
  simpa using flat_slope a (by simp) 0
theorem right_slope : HasDerivAt (flat (fun t => Real.cos t + Real.sin t) 0) ![-1, 1, 0] 0 := by
  have a : HasDerivAt (fun t => Real.cos t + Real.sin t) 1 0 := by simpa using (Real.hasDerivAt_cos 0).fun_add (Real.hasDerivAt_sin 0)
  exact flat_slope a (by simp) 0

/-- Both arms go through the same way. -/
theorem tip_speeds : speed (flat fun t => Real.cos t - Real.sin t) (upright square) 0 Real.pi = -1 ∧ speed (flat fun t => Real.cos t + Real.sin t) (upright square) 0 Real.pi = -1 := by
  constructor
  · rw [speed, frame_motion, left_slope.deriv, show upright square 0 = stand square (2 - 0) 0 from rfl, (stand_slope _ _).deriv]; simp [det3]
  · rw [speed, frame_motion, right_slope.deriv, show upright square 0 = stand square (2 - 0) 0 from rfl, (stand_slope _ _).deriv]; simp [det3]

/-- **When the corner goes through, the jump is `−1`**, as for the rings and the squares. -/
theorem tip_jump {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hs' : s' < 0) (hs2 : -1 ≤ s') : gaussLink (flat diamond s) (upright square s) - gaussLink (flat diamond s') (upright square s') = -1 := by
  obtain ⟨a, b⟩ := tip_speeds
  rw [tip_through.corner_half (by rw [a]; norm_num) (by rw [b]; norm_num) hs hs1 hs' hs2, a, b, sgn, if_neg (by norm_num)]; norm_num

/-- The square frame goes past the tip, from the side. -/
def brush (s u : ℝ) : V3 := stand square 2 s u

theorem brush_touch {s t u : ℝ} (e : flat diamond s t = brush s u) : s = 0 ∧ ring₁ 0 t = ring₂ 0 u := by
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp only [flat, brush, stand, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons] at e0 e1 e2
  have p := diamond_shape.pos t
  have b : Real.sin u = 0 := by rcases div_eq_zero_iff.1 e2.symm with k | k; exacts [k, absurd k (square_shape.pos u).ne']
  rw [square_shape.axis u b, div_one, div_eq_iff p.ne'] at e0
  have c := Real.neg_one_le_cos u
  have d : diamond t = |Real.cos t| + |Real.sin t| := rfl
  have a : |Real.sin t| ≤ 0 := by nlinarith [le_abs_self (Real.cos t)]
  have a' : Real.sin t = 0 := abs_nonpos_iff.1 a
  rw [a', zero_div] at e1
  rw [diamond_shape.axis t a', mul_one] at e0
  refine ⟨e1.symm, ?_⟩
  funext i; fin_cases i <;> simp [ring₁, ring₂, a', b, e0]

/-- **It touches the tip once**, and goes on. -/
theorem tip_brush : CornerPass (flat diamond) (flat fun t => Real.cos t - Real.sin t) (flat fun t => Real.cos t + Real.sin t) brush 1 1 0 Real.pi where
  cont₁ := tip_through.cont₁
  cont₂ := square_cont₂ continuous_const continuous_id
  lip₁ := tip_through.lip₁
  lip₂ _ := stand_lip square_shape _ _
  closed₁ := tip_through.closed₁
  closed₂ _ := stand_closed square_shape _ _
  room := one_pos
  left := tip_through.left
  right := tip_through.right
  smoothl := tip_through.smoothl
  smoothr := tip_through.smoothr
  smooth₂ := stand_smooth square_smooth_pi (square_shape.pos Real.pi).ne' contDiff_const contDiff_id 0
  pos := one_pos
  apart s _ h0 t u e := h0 (brush_touch e).1
  meet := by
    funext i; fin_cases i <;> simp [flat, brush, stand, diamond_shape.axis 0 Real.sin_zero, square_shape.axis Real.pi Real.sin_pi]; norm_num
  once x y hx hy e := rings_cross.once x y hx hy (brush_touch e).2

theorem brush_motion (q : ℝ → ℝ) : deriv (fun s => flat q s 0 - brush s Real.pi) 0 = ![0, -1, 0] := by
  have e : (fun s => flat q s 0 - brush s Real.pi) = fun s : ℝ => s • (![0, -1, 0] : V3) + (flat q 0 0 - brush 0 Real.pi) := funext fun s => by
    funext i; fin_cases i <;> simp [flat, brush, stand]
  rw [e]
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (![0, -1, 0] : V3)).add_const (flat q 0 0 - brush 0 Real.pi)).deriv

/-- The arms go past it opposite ways. -/
theorem brush_speeds : speed (flat fun t => Real.cos t - Real.sin t) brush 0 Real.pi = -1 ∧ speed (flat fun t => Real.cos t + Real.sin t) brush 0 Real.pi = 1 := by
  constructor
  · rw [speed, brush_motion, left_slope.deriv, show brush 0 = stand square 2 0 from rfl, (stand_slope _ _).deriv]; simp [det3]
  · rw [speed, brush_motion, right_slope.deriv, show brush 0 = stand square 2 0 from rfl, (stand_slope _ _).deriv]; simp [det3]

/-- **When the tip is only brushed the number stays the same.** -/
theorem brush_jump {s s' : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hs' : s' < 0) (hs2 : -1 ≤ s') : gaussLink (flat diamond s) (brush s) - gaussLink (flat diamond s') (brush s') = 0 := by
  obtain ⟨a, b⟩ := brush_speeds
  exact tip_brush.jump_differ (by rw [a, b]; norm_num) hs hs1 hs' hs2

end RH.HopfLink
