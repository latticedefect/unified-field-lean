import Vendor.Whole.Dec30.WaveSystem.TrackK1.BoundState

/-!
# Wave system, Track K1, module 5b: the bound states beyond the two band edges, counted by `Pz(±1)`

## Hits used

* Module 5: `tq`, **`eval_Pz_real`** (`Pz(x) = f(x/√q)` on the real line), `q_div_sq`, `q_div`, `sqrt_pos`, `cd_q`.
* Modules 2, 2b: **`below_unique`**, **`below_exists`**, **`below_none`**, **`above_unique`**, **`above_exists`**,
  **`above_none`**.

## This module, in the echo's variable `z`

* Below the band, `z ∈ (−1, 0)`: **`below_unique_z`**; **`below_exists_z`** if `Pz(−1) < 0`; **`below_none_z`** if `Pz(−1) > 0`.
* Between the band and the vacuum, `z ∈ (1/√q, 1)`: **`above_unique_z`**; **`above_exists_z`** if `Pz(1) > 0`;
  **`above_none_z`** if `Pz(1) < 0`.

`Pz(±1)` is real (`eval_Pz_real`): it is `D_op(±1/√q)`, the echo's denominator at the band edges `E = ±2√q`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Polynomial Complex

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) (hq : 2 ≤ F.q)
  (c : ι)

include hq in
theorem in_unit {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : (F.q : ℝ) * (x / √(F.q : ℝ)) ^ 2 < 1 := by
  rw [q_div_sq F hq]
  nlinarith

include hq in
theorem of_u {u : ℝ} (h : (F.q : ℝ) * u ^ 2 < 1) :
    -1 < √(F.q : ℝ) * u ∧ √(F.q : ℝ) * u < 1 ∧ √(F.q : ℝ) * u / √(F.q : ℝ) = u := by
  have hs := sqrt_pos F hq
  have e : (√(F.q : ℝ) * u) ^ 2 < 1 := by rw [mul_pow, Real.sq_sqrt (q_pos F hq).le]; exact h
  refine ⟨by nlinarith, by nlinarith, by field_simp⟩

theorem eval_neg_one : ((-1 : ℝ) : ℂ) = -1 := by push_cast; rfl

include hR hq in
theorem eval_edge_neg : (eval (-1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re =
    (cellData F hR hq c).f (-(1 / √(cellData F hR hq c).q)) := by
  rw [← eval_neg_one, eval_Pz_real F hR hq, ofReal_re, cd_q, neg_div]

include hR hq in
theorem eval_edge_pos : (eval (1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re =
    (cellData F hR hq c).f (1 / √(cellData F hR hq c).q) := by
  rw [← ofReal_one, eval_Pz_real F hR hq, ofReal_re, cd_q]

include hR hq in
/-- **At most one bound state below the band.** -/
theorem below_unique_z {x y : ℝ} (hx1 : -1 < x) (hx0 : x < 0) (hy1 : -1 < y) (hy0 : y < 0)
    (hfx : eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0) (hfy : eval (y : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0) :
    x = y := by
  have hs := sqrt_pos F hq
  rw [eval_Pz_real F hR hq, ofReal_eq_zero] at hfx hfy
  have := (cellData F hR hq c).below_unique (div_neg_of_neg_of_pos hx0 hs) (in_unit F hq hx1 (by linarith))
    (div_neg_of_neg_of_pos hy0 hs) (in_unit F hq hy1 (by linarith)) hfx hfy
  exact (div_left_inj' hs.ne').1 this

include hR hq in
/-- **One bound state below the band if `Pz(−1) < 0`.** -/
theorem below_exists_z (h : (eval (-1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re < 0) :
    ∃ x : ℝ, -1 < x ∧ x < 0 ∧ eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  rw [eval_edge_neg F hR hq] at h
  obtain ⟨u, hu0, hu1, hfu⟩ := (cellData F hR hq c).below_exists h
  obtain ⟨h1, -, he⟩ := of_u F hq hu1
  refine ⟨√(F.q : ℝ) * u, h1, mul_neg_of_pos_of_neg (sqrt_pos F hq) hu0, ?_⟩
  rw [eval_Pz_real F hR hq, he, hfu, ofReal_zero]

include hR hq in
/-- **No bound state below the band if `Pz(−1) > 0`.** -/
theorem below_none_z (h : 0 < (eval (-1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re) :
    ¬ ∃ x : ℝ, -1 < x ∧ x < 0 ∧ eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  rw [eval_edge_neg F hR hq] at h
  rintro ⟨x, hx1, hx0, hfx⟩
  rw [eval_Pz_real F hR hq, ofReal_eq_zero] at hfx
  exact (cellData F hR hq c).below_none h
    ⟨x / √(F.q : ℝ), div_neg_of_neg_of_pos hx0 (sqrt_pos F hq), in_unit F hq hx1 (by linarith), hfx⟩

include hq in
theorem above_iff {x : ℝ} : 1 < (F.q : ℝ) * (x / √(F.q : ℝ)) ↔ 1 / √(F.q : ℝ) < x := by
  rw [q_div F hq, div_lt_iff₀ (sqrt_pos F hq), mul_comm]

include hR hq in
/-- **At most one bound state between the band and the vacuum.** -/
theorem above_unique_z {x y : ℝ} (hx1 : 1 / √(F.q : ℝ) < x) (hx2 : x < 1) (hy1 : 1 / √(F.q : ℝ) < y) (hy2 : y < 1)
    (hfx : eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0) (hfy : eval (y : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0) :
    x = y := by
  have hs := sqrt_pos F hq
  have hx0 : 0 < x := lt_trans (by positivity) hx1
  have hy0 : 0 < y := lt_trans (by positivity) hy1
  rw [eval_Pz_real F hR hq, ofReal_eq_zero] at hfx hfy
  have := (cellData F hR hq c).above_unique ((above_iff F hq).2 hx1) (in_unit F hq (by linarith) hx2)
    ((above_iff F hq).2 hy1) (in_unit F hq (by linarith) hy2) hfx hfy
  exact (div_left_inj' hs.ne').1 this

include hR hq in
/-- **One bound state between the band and the vacuum if `Pz(1) > 0`.** -/
theorem above_exists_z (h : 0 < (eval (1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re) :
    ∃ x : ℝ, 1 / √(F.q : ℝ) < x ∧ x < 1 ∧ eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  rw [eval_edge_pos F hR hq] at h
  obtain ⟨u, hu0, hu1, hfu⟩ := (cellData F hR hq c).above_exists h
  obtain ⟨-, h2, he⟩ := of_u F hq hu1
  refine ⟨√(F.q : ℝ) * u, (above_iff F hq).1 (by rw [he]; exact hu0), h2, ?_⟩
  rw [eval_Pz_real F hR hq, he, hfu, ofReal_zero]

include hR hq in
/-- **No bound state between the band and the vacuum if `Pz(1) < 0`.** -/
theorem above_none_z (h : (eval (1 : ℂ) (TrackJ2.Pz (Bc F) c (tq F))).re < 0) :
    ¬ ∃ x : ℝ, 1 / √(F.q : ℝ) < x ∧ x < 1 ∧ eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  rw [eval_edge_pos F hR hq] at h
  rintro ⟨x, hx1, hx2, hfx⟩
  have hx0 : 0 < x := lt_trans (by have := sqrt_pos F hq; positivity) hx1
  rw [eval_Pz_real F hR hq, ofReal_eq_zero] at hfx
  exact (cellData F hR hq c).above_none h
    ⟨x / √(F.q : ℝ), (above_iff F hq).2 hx1, in_unit F hq (by linarith) hx2, hfx⟩

end Family

end RH.WaveSystem.TrackK1
