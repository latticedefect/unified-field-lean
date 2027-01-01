import Vendor.Whole.Jan01.CrystalStep.Flux

/-!
# With the flux on, no gluon wave runs free along the crystal

A gluon field on the crystal is a matrix `f t` without trace for each layer `t`. Small waves on the flux solve `8 f t = avg (f (t+1)) + avg (f (t−1))`: eight links at every point, and each link turns the
colour by the flux.

* **`wave_decay`**: a wave that stays bounded is `f t = (−(2 − √3))^t · slow + (4 − √15)^t · fast`. **`wave_bound`**: every entry falls at least as fast as `(2 − √3)^t`.
  `slow_factor`: `2 − √3 = (√3 − 1)²/2`.
* Without the flux the same equation is `8 f t = 4 f (t+1) + 4 f (t−1)`, and constant fields solve it (`free_without_flux`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open Finset Matrix StatementsV3 Real

/-! ## One colour -/

/-- A bounded solution of `u (t+2) + u t = (l + 1/l) u (t+1)` with `|l| < 1` is `l^t u 0`. -/
theorem bounded_root {l m : ℝ} (hlm : l * m = 1) (hl : |l| < 1) {u : ℕ → ℂ} (h : ∀ t, u (t + 2) + u t = ((l + m : ℝ) : ℂ) * u (t + 1)) {B : ℝ} (hB : ∀ t, ‖u t‖ ≤ B) (t : ℕ) :
    u t = (l : ℂ) ^ t * u 0 := by
  have hm : 1 < |m| := by
    have h1 : |l| * |m| = 1 := by rw [← abs_mul, hlm, abs_one]
    by_contra hc
    nlinarith [abs_nonneg l, abs_nonneg m, not_lt.1 hc]
  have hlm' : (l : ℂ) * m = 1 := by exact_mod_cast hlm
  have h1 : ∀ t, u (t + 1) - l * u t = (m : ℂ) ^ t * (u 1 - l * u 0) := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      have h2 := h n
      push_cast at h2
      rw [pow_succ]
      linear_combination h2 + (m : ℂ) * ih + u n * hlm'
  have h0 : u 1 - l * u 0 = 0 := by
    by_contra hne
    have hp : 0 < ‖u 1 - l * u 0‖ := norm_pos_iff.2 hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * B / ‖u 1 - l * u 0‖) hm
    have h3 : |m| ^ n * ‖u 1 - l * u 0‖ ≤ 2 * B := by
      have h4 := congrArg norm (h1 n)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h4
      rw [← h4]
      calc ‖u (n + 1) - l * u n‖ ≤ ‖u (n + 1)‖ + ‖(l : ℂ) * u n‖ := norm_sub_le _ _
        _ ≤ B + 1 * B := by
            refine add_le_add (hB _) ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hl.le (hB n) (norm_nonneg _) zero_le_one
        _ = 2 * B := by ring
    rw [div_lt_iff₀ hp] at hn
    linarith
  induction t with
  | zero => simp
  | succ n ih =>
    have h2 := h1 n
    rw [h0, mul_zero] at h2
    rw [pow_succ]
    linear_combination h2 + (l : ℂ) * ih

/-! ## The eight colours -/

/-- The part of a gluon on the four slow colours. -/
def slow (X : M3) : M3 := (1 / 3 : ℂ) • (X - avg X)

/-- The part on the four fast colours. -/
def fast (X : M3) : M3 := (1 / 3 : ℂ) • ((2 : ℂ) • X + avg X)

theorem slow_add_fast (X : M3) : slow X + fast X = X := by
  ext i j; simp only [slow, fast, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- `8 f t = avg (f (t+1)) + avg (f (t−1))`, written for `t ≥ 1`. -/
def IsWave (f : ℕ → M3) : Prop := ∀ t, (8 : ℂ) • f (t + 1) = avg (f (t + 2)) + avg (f t)

theorem avg_add (X Y : M3) : avg (X + Y) = avg X + avg Y := by
  unfold avg; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [Matrix.mul_add, Matrix.add_mul]

theorem avg_smul (z : ℂ) (X : M3) : avg (z • X) = z • avg X := by
  unfold avg; rw [smul_sum]; exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

theorem slow_eq {f : ℕ → M3} (h0 : ∀ t, (f t).trace = 0) (h : IsWave f) (t : ℕ) (i j : Fin 3) :
    slow (f (t + 2)) i j + slow (f t) i j = ((-(2 - √3) + -(2 + √3) : ℝ) : ℂ) * slow (f (t + 1)) i j := by
  have e1 := congrFun (congrFun (h t) i) j
  have e2 := congrFun (congrFun (congrArg avg (h t)) i) j
  have s2 := congrFun (congrFun (avg_sq (h0 (t + 2))) i) j
  have s0 := congrFun (congrFun (avg_sq (h0 t)) i) j
  rw [avg_smul, avg_add] at e2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, slow, Matrix.sub_apply] at e1 e2 s2 s0 ⊢
  have e : ((-(2 - √3) + -(2 + √3) : ℝ) : ℂ) = -4 := by push_cast; ring
  rw [e]
  linear_combination (e1 - e2 - s2 - s0) / 6

theorem fast_eq {f : ℕ → M3} (h0 : ∀ t, (f t).trace = 0) (h : IsWave f) (t : ℕ) (i j : Fin 3) :
    fast (f (t + 2)) i j + fast (f t) i j = ((4 - √15 + (4 + √15) : ℝ) : ℂ) * fast (f (t + 1)) i j := by
  have e1 := congrFun (congrFun (h t) i) j
  have e2 := congrFun (congrFun (congrArg avg (h t)) i) j
  have s2 := congrFun (congrFun (avg_sq (h0 (t + 2))) i) j
  have s0 := congrFun (congrFun (avg_sq (h0 t)) i) j
  rw [avg_smul, avg_add] at e2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fast] at e1 e2 s2 s0 ⊢
  have e : ((4 - √15 + (4 + √15) : ℝ) : ℂ) = 8 := by push_cast; ring
  rw [e]
  linear_combination (-2 * e1 - e2 - s2 - s0) / 3

theorem slow_root : -(2 - √3) * -(2 + √3) = 1 ∧ |-(2 - √3)| < 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h1 : 1 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linear_combination -h, by rw [abs_neg, abs_of_pos (by linarith)]; linarith⟩

theorem fast_root : (4 - √15) * (4 + √15) = 1 ∧ |4 - √15| < 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  have h1 : 3 < √15 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √15 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linear_combination -h, by rw [abs_of_pos (by linarith)]; linarith⟩

/-- The slow factor is the square of `√3 − 1`, halved. -/
theorem slow_factor : 2 - √3 = (√3 - 1) ^ 2 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  linear_combination -h / 2

theorem bounded_avg {f : ℕ → M3} {B : ℝ} (hB : ∀ t i j, ‖f t i j‖ ≤ B) (t : ℕ) (i j : Fin 3) : ‖avg (f t) i j‖ ≤ 5 * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 0)
  rw [avg_entry]
  split_ifs with h
  · rw [Matrix.trace_fin_three]
    calc _ ≤ ‖f t 0 0‖ + ‖f t 1 1‖ + ‖f t 2 2‖ + ‖f t i i‖ := (norm_add_le _ _).trans (add_le_add (norm_add₃_le) le_rfl)
      _ ≤ _ := by linarith [hB t 0 0, hB t 1 1, hB t 2 2, hB t i i]
  · calc _ ≤ ‖f t i j‖ + ‖f t (i + 1) (j + 1)‖ + ‖f t (i + 2) (j + 2)‖ + ‖2 * f t i j‖ := (norm_sub_le _ _).trans (add_le_add (norm_add₃_le) le_rfl)
      _ ≤ _ := by rw [norm_mul, Complex.norm_ofNat]; linarith [hB t i j, hB t (i + 1) (j + 1), hB t (i + 2) (j + 2)]

/-- **A gluon wave that stays bounded dies**: four colours by `−(2 − √3)` and four by `4 − √15` at each step. -/
theorem wave_decay {f : ℕ → M3} (h0 : ∀ t, (f t).trace = 0) (h : IsWave f) {B : ℝ} (hB : ∀ t i j, ‖f t i j‖ ≤ B) (t : ℕ) :
    f t = ((-(2 - √3) : ℝ) : ℂ) ^ t • slow (f 0) + ((4 - √15 : ℝ) : ℂ) ^ t • fast (f 0) := by
  have n3 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by rw [norm_div, norm_one, Complex.norm_ofNat]
  have hs : ∀ i j t, ‖slow (f t) i j‖ ≤ 2 * B := fun i j t => by
    simp only [slow, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, norm_mul, n3]
    linarith [norm_sub_le (f t i j) (avg (f t) i j), hB t i j, bounded_avg hB t i j]
  have hf : ∀ i j t, ‖fast (f t) i j‖ ≤ 3 * B := fun i j t => by
    have h2 : ‖(2 : ℂ) * f t i j‖ = 2 * ‖f t i j‖ := by rw [norm_mul, Complex.norm_ofNat]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 0)
    simp only [fast, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, norm_mul, n3]
    linarith [norm_add_le (2 * f t i j) (avg (f t) i j), hB t i j, bounded_avg hB t i j]
  ext i j
  have e1 := bounded_root slow_root.1 slow_root.2 (fun t => slow_eq h0 h t i j) (hs i j) t
  have e2 := bounded_root fast_root.1 fast_root.2 (fun t => fast_eq h0 h t i j) (hf i j) t
  have e3 := congrFun (congrFun (slow_add_fast (f t)) i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e3 ⊢
  rw [← e3, e1, e2]

/-- **Every entry falls at least as fast as `(2 − √3)^t`.** -/
theorem wave_bound {f : ℕ → M3} (h0 : ∀ t, (f t).trace = 0) (h : IsWave f) {B : ℝ} (hB : ∀ t i j, ‖f t i j‖ ≤ B) (t : ℕ) (i j : Fin 3) :
    ‖f t i j‖ ≤ (2 - √3) ^ t * (‖slow (f 0) i j‖ + ‖fast (f 0) i j‖) := by
  have h3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h15 : √15 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hle : 4 - √15 ≤ 2 - √3 := by
    have h1 : 3.8 < √15 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : √3 < 1.8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  rw [wave_decay h0 h hB t]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : 0 < 2 - √3),
    abs_of_pos (by linarith : 0 < 4 - √15), mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hle t) (norm_nonneg _))

/-- Without the flux every link keeps the colour, and a constant field is a wave that never dies. -/
theorem free_without_flux (X : M3) : (8 : ℂ) • X = (∑ _i : Fin 4, X) + ∑ _i : Fin 4, X := by
  rw [Fin.sum_const, ← two_nsmul, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]; norm_num

end RH.CrystalStep
