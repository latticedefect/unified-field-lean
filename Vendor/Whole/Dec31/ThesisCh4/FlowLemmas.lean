import Mathlib

/-!
# Thesis chapter 4 (September text), §4.6.7: the normalised Ricci flow's lemmas A, B and Theorem P

The flow on edge weights `w_e > 0` with curvatures `κ_e` and step `δ > 0`: one step is `w_e ↦ s · w_e (1 − δ κ_e)`, with `s > 0`
the normalisation, and a self-loop (no curvature update) scales by `s` alone. The chapter's three statements, for any curvature
whatever (so they hold for the Ollivier curvature it uses):

* **Lemma A (fixed points are constant-curvature weightings, the discrete Einstein condition).** `w` is fixed iff
  `s (1 − δ κ_e) = 1` on every live edge, iff `κ_e` takes the one value `(1 − 1/s)/δ` there (`lemmaA`).
* **Lemma B (death is relative).** `log(w_e(n)/w_f(n)) = log(w_e(0)/w_f(0)) + Σ_{k<n} log((1 − δκ_e(k))/(1 − δκ_f(k)))`; the
  normalisation cancels (`lemmaB`).
* **Theorem P (persistent negativity sheds the leaves).** If the normalisation is `s = 1/(1 − δ κ̄)` with the weighted mean
  curvature `κ̄ ≤ −m < 0` at every step, every self-loop decays geometrically, `w(n) ≤ w(0) · (1 + δm)^{−n}` (`theoremP_loop`),
  and so does every edge whose curvature stays `≥ 0` (a loop-free leaf's bridge, by the chapter's Lemma L) relative to its own
  start (`theoremP_edge`).

*Reading (chapter):* the flow is gravity compressing the network; a fixed point is a discrete Einstein metric with constant
`Λ = κ*`; at 167 the persistent negativity (`κ̄` from `−3/20` down to `κ* = −0.2176…`) sheds the three CM cells.
-/

set_option autoImplicit false

namespace RH.ThesisCh4.Flow

open Real Finset

/-- **Lemma A.** On a live edge, `w` is fixed by the step iff `s(1 − δκ) = 1`, iff `κ = (1 − 1/s)/δ`. -/
theorem lemmaA {s δ κ w : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hw : 0 < w) :
    s * w * (1 - δ * κ) = w ↔ κ = (1 - 1 / s) / δ := by
  constructor
  · intro h
    have h1 : s * (1 - δ * κ) = 1 := by
      have := mul_right_cancel₀ hw.ne' (show s * (1 - δ * κ) * w = 1 * w by linarith)
      exact this
    field_simp
    have : s - s * δ * κ = 1 := by linarith
    nlinarith
  · intro h
    rw [h]
    field_simp
    ring

/-- **Lemma A, the constant.** If every live edge is fixed then all live edges carry the same curvature. -/
theorem lemmaA_const {ι : Type*} {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {w κ : ι → ℝ} (hw : ∀ e, 0 < w e)
    (hfix : ∀ e, s * w e * (1 - δ * κ e) = w e) (e f : ι) : κ e = κ f := by
  rw [(lemmaA hs hδ (hw e)).1 (hfix e), (lemmaA hs hδ (hw f)).1 (hfix f)]

/-- **Lemma B.** For the flow `w(k+1) = s(k) w(k) (1 − δ κ(k))`, the log-ratio of two edges moves by the log-ratio of their
factors; the normalisation `s` cancels. -/
theorem lemmaB {s : ℕ → ℝ} {δ : ℝ} {we wf ke kf : ℕ → ℝ} (hs : ∀ k, 0 < s k)
    (he : ∀ k, 0 < 1 - δ * ke k) (hf : ∀ k, 0 < 1 - δ * kf k)
    (hwe0 : 0 < we 0) (hwf0 : 0 < wf 0)
    (stepe : ∀ k, we (k + 1) = s k * we k * (1 - δ * ke k)) (stepf : ∀ k, wf (k + 1) = s k * wf k * (1 - δ * kf k)) (n : ℕ) :
    Real.log (we n / wf n) = Real.log (we 0 / wf 0) + ∑ k ∈ range n, Real.log ((1 - δ * ke k) / (1 - δ * kf k)) := by
  have pos : ∀ k, 0 < we k ∧ 0 < wf k := by
    intro k
    induction k with
    | zero => exact ⟨hwe0, hwf0⟩
    | succ k ih =>
      rw [stepe, stepf]
      exact ⟨mul_pos (mul_pos (hs k) ih.1) (he k), mul_pos (mul_pos (hs k) ih.2) (hf k)⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, stepe, stepf]
    have h1 := (pos n).1; have h2 := (pos n).2; have h3 := hs n; have h4 := he n; have h5 := hf n
    rw [← Real.log_mul (div_pos h1 h2).ne' (div_pos h4 h5).ne']
    congr 1
    field_simp

/-- **Theorem P, the self-loops.** With `s(k) = 1/(1 − δ κ̄(k))` and `κ̄(k) ≤ −m < 0`, a weight that only rescales by `s`
decays at least geometrically: `w(n) ≤ w(0) (1 + δm)^{−n}`. -/
theorem theoremP_loop {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) {kbar w : ℕ → ℝ} (hk : ∀ k, kbar k ≤ -m)
    (hw0 : 0 ≤ w 0) (step : ∀ k, w (k + 1) = w k / (1 - δ * kbar k)) (n : ℕ) :
    w n ≤ w 0 / (1 + δ * m) ^ n := by
  have hwpos : ∀ k, 0 ≤ w k := by
    intro k
    induction k with
    | zero => exact hw0
    | succ j ihj =>
      rw [step]
      have : 0 < 1 - δ * kbar j := by nlinarith [hk j]
      exact div_nonneg ihj this.le
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : 1 + δ * m ≤ 1 - δ * kbar n := by nlinarith [hk n]
    have hpos : 0 < 1 + δ * m := by positivity
    have hwn := hwpos n
    rw [step, pow_succ]
    calc w n / (1 - δ * kbar n) ≤ w n / (1 + δ * m) := div_le_div_of_nonneg_left hwn hpos hd
      _ ≤ (w 0 / (1 + δ * m) ^ n) / (1 + δ * m) := div_le_div_of_nonneg_right ih hpos.le
      _ = w 0 / ((1 + δ * m) ^ n * (1 + δ * m)) := by rw [div_div]

/-- **Theorem P, a leaf's bridge.** An edge with `κ_e(k) ≥ 0` at every step decays at least geometrically too:
`w_e(n) ≤ w_e(0) (1 + δm)^{−n}`, since its factor `s(1 − δκ_e) ≤ 1/(1 + δm)`. -/
theorem theoremP_edge {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) {kbar ke w : ℕ → ℝ} (hk : ∀ k, kbar k ≤ -m)
    (hke : ∀ k, 0 ≤ ke k) (hke1 : ∀ k, δ * ke k ≤ 1) (hw0 : 0 ≤ w 0)
    (step : ∀ k, w (k + 1) = w k * (1 - δ * ke k) / (1 - δ * kbar k)) (n : ℕ) :
    w n ≤ w 0 / (1 + δ * m) ^ n := by
  have hwpos : ∀ k, 0 ≤ w k := by
    intro k
    induction k with
    | zero => exact hw0
    | succ j ihj =>
      rw [step]
      have : 0 < 1 - δ * kbar j := by nlinarith [hk j]
      exact div_nonneg (mul_nonneg ihj (by linarith [hke1 j])) this.le
  have hloop : ∀ k, w (k + 1) ≤ w k / (1 - δ * kbar k) := by
    intro k
    rw [step]
    have : 0 < 1 - δ * kbar k := by nlinarith [hk k]
    apply div_le_div_of_nonneg_right _ this.le
    exact mul_le_of_le_one_right (hwpos k) (by nlinarith [mul_nonneg hδ.le (hke k)])
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : 1 + δ * m ≤ 1 - δ * kbar n := by nlinarith [hk n]
    have hpos : 0 < 1 + δ * m := by positivity
    rw [pow_succ]
    calc w (n + 1) ≤ w n / (1 - δ * kbar n) := hloop n
      _ ≤ w n / (1 + δ * m) := div_le_div_of_nonneg_left (hwpos n) hpos hd
      _ ≤ (w 0 / (1 + δ * m) ^ n) / (1 + δ * m) := div_le_div_of_nonneg_right ih hpos.le
      _ = w 0 / ((1 + δ * m) ^ n * (1 + δ * m)) := by rw [div_div]

end RH.ThesisCh4.Flow
