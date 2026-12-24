import Mathlib

/-!
# Windows on the line whose integer translates have squares adding up to one

`win t = cos (π/2 · min |t| 1)` vanishes for `|t| ≥ 1`. Over the integers `q`, `∑ win (t - q)² = 1` (`sum_win_sq`, `sum_win_sq_le`), and
`∑ (win (t - q) - win (t' - q))² ≤ 10 (t - t')²` for `|t - t'| ≤ 1` (`sum_win_diff`). `sum_two_pow_sq`: the square of a sum of distinct
powers of two is at most three times the sum of their squares.

Why it is here: products of two such windows cut a square lattice into cells of any size at a cost proportional to the inverse square
of the size; the cells at the scales `1, 2, 4, …` carry the family of functions that bounds the response of an annulus.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Finset

/-- The window. -/
noncomputable def win (t : ℝ) : ℝ := Real.cos (Real.pi / 2 * min |t| 1)

theorem win_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : win t = 0 := by
  rw [win, min_eq_right ht, mul_one, Real.cos_pi_div_two]

theorem abs_win_le (t : ℝ) : |win t| ≤ 1 := Real.abs_cos_le_one _

theorem abs_win_sub_le (t t' : ℝ) : |win t - win t'| ≤ Real.pi / 2 * |t - t'| := by
  have h1 : |win t - win t'| ≤ |Real.pi / 2 * min |t| 1 - Real.pi / 2 * min |t'| 1| := by
    have h := Real.lipschitzWith_cos.dist_le_mul (Real.pi / 2 * min |t| 1) (Real.pi / 2 * min |t'| 1)
    simpa [Real.dist_eq, win] using h
  refine h1.trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_div_two_pos]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_div_two_pos.le
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  exact abs_abs_sub_abs_le_abs_sub t t'

theorem win_support {t : ℝ} {q : ℤ} (h : win (t - q) ≠ 0) : q = ⌊t⌋ ∨ q = ⌊t⌋ + 1 := by
  have h1 : |t - q| < 1 := by
    by_contra hc
    exact h (win_eq_zero (not_lt.1 hc))
  rw [abs_lt] at h1
  have h2 := Int.floor_le t
  have h3 := Int.lt_floor_add_one t
  have h4 : ⌊t⌋ < q + 1 := by exact_mod_cast (by linarith : (⌊t⌋ : ℝ) < q + 1)
  have h5 : q < ⌊t⌋ + 2 := by exact_mod_cast (by linarith : (q : ℝ) < ⌊t⌋ + 2)
  omega

theorem win_pair (t : ℝ) : win (t - ⌊t⌋) ^ 2 + win (t - (⌊t⌋ + 1 : ℤ)) ^ 2 = 1 := by
  have h2 := Int.floor_le t
  have h3 := Int.lt_floor_add_one t
  have e1 : min |t - ⌊t⌋| 1 = t - ⌊t⌋ := by rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]
  have e2 : min |t - (⌊t⌋ + 1 : ℤ)| 1 = 1 - (t - ⌊t⌋) := by
    push_cast
    rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
  rw [win, win, e1, e2, show Real.pi / 2 * (1 - (t - ⌊t⌋)) = Real.pi / 2 - Real.pi / 2 * (t - ⌊t⌋) by ring, Real.cos_pi_div_two_sub,
    Real.cos_sq_add_sin_sq]

theorem sum_win_sq_le (Q : Finset ℤ) (t : ℝ) : ∑ q ∈ Q, win (t - q) ^ 2 ≤ 1 := by
  have hne : ⌊t⌋ ≠ ⌊t⌋ + 1 := by omega
  calc ∑ q ∈ Q, win (t - q) ^ 2 ≤ ∑ q ∈ Q ∪ {⌊t⌋, ⌊t⌋ + 1}, win (t - q) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => sq_nonneg _
    _ = ∑ q ∈ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ), win (t - q) ^ 2 := by
        refine (sum_subset subset_union_right fun q _ hq => ?_).symm
        by_contra hc
        have := win_support (t := t) (q := q) fun h => hc (by rw [h]; ring)
        exact hq (by simpa using this)
    _ = 1 := by rw [sum_pair hne]; exact win_pair t

theorem sum_win_sq {L : ℤ} {t : ℝ} (ht : |t| ≤ L - 1) : ∑ q ∈ Icc (-L) L, win (t - q) ^ 2 = 1 := by
  have hne : ⌊t⌋ ≠ ⌊t⌋ + 1 := by omega
  rw [abs_le] at ht
  have h2 := Int.floor_le t
  have h3 := Int.lt_floor_add_one t
  have h4 : -L ≤ ⌊t⌋ := by
    have : (-L : ℝ) < ⌊t⌋ + 1 := by linarith
    have : -L < ⌊t⌋ + 1 := by exact_mod_cast this
    omega
  have h5 : ⌊t⌋ + 1 ≤ L := by
    have : (⌊t⌋ : ℝ) + 1 ≤ L := by linarith
    exact_mod_cast this
  have hsub : ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ) ⊆ Icc (-L) L := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rw [mem_Icc]; omega
  rw [← sum_subset hsub fun q _ hq => ?_]
  · rw [sum_pair hne]; exact win_pair t
  · by_contra hc
    have := win_support (t := t) (q := q) fun h => hc (by rw [h]; ring)
    exact hq (by simpa using this)

theorem sum_win_diff (Q : Finset ℤ) {t t' : ℝ} (ht : |t - t'| ≤ 1) : ∑ q ∈ Q, (win (t - q) - win (t' - q)) ^ 2 ≤ 10 * (t - t') ^ 2 := by
  have h1 : ∀ q : ℤ, (win (t - q) - win (t' - q)) ^ 2 ≤ 5 / 2 * (t - t') ^ 2 := by
    intro q
    have h := abs_win_sub_le (t - q) (t' - q)
    rw [show t - q - (t' - q) = t - t' by ring] at h
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, sq_abs] at h2
    have h3 : (Real.pi / 2) ^ 2 ≤ 5 / 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  have hsupp : ∀ q : ℤ, q ∉ Icc (⌊t⌋ - 1) (⌊t⌋ + 2) → (win (t - q) - win (t' - q)) ^ 2 = 0 := by
    intro q hq
    have h2 := Int.floor_le t
    have h3 := Int.lt_floor_add_one t
    have hge : 2 ≤ |t - q| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hq
      rcases hq with hq | hq
      · have : (q : ℝ) + 1 ≤ ⌊t⌋ - 1 := by exact_mod_cast hq
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (⌊t⌋ : ℝ) + 2 + 1 ≤ q := by exact_mod_cast hq
        rw [abs_of_nonpos (by linarith)]; linarith
    have hge' : 1 ≤ |t' - q| := by
      have := abs_sub_abs_le_abs_sub (t - q) (t' - q)
      rw [show t - q - (t' - q) = t - t' by ring] at this
      linarith
    rw [win_eq_zero (by linarith), win_eq_zero hge']; norm_num
  calc ∑ q ∈ Q, (win (t - q) - win (t' - q)) ^ 2 ≤ ∑ q ∈ Q ∪ Icc (⌊t⌋ - 1) (⌊t⌋ + 2), (win (t - q) - win (t' - q)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => sq_nonneg _
    _ = ∑ q ∈ Icc (⌊t⌋ - 1) (⌊t⌋ + 2), (win (t - q) - win (t' - q)) ^ 2 := (sum_subset subset_union_right fun q _ hq => hsupp q hq).symm
    _ ≤ ∑ q ∈ Icc (⌊t⌋ - 1) (⌊t⌋ + 2), 5 / 2 * (t - t') ^ 2 := sum_le_sum fun q _ => h1 q
    _ = 10 * (t - t') ^ 2 := by
        rw [sum_const, Int.card_Icc, nsmul_eq_mul]
        rw [show ⌊t⌋ + 2 + 1 - (⌊t⌋ - 1) = 4 by ring, show Int.toNat 4 = 4 from rfl]
        push_cast; ring

/-- The square of a sum of numbers `a k ≤ 2^k` over `k < n`. -/
theorem sum_two_pow_sq (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ k ∈ range n, if P k then (2 : ℝ) ^ k else 0) ^ 2 ≤ 3 * ∑ k ∈ range n, if P k then (4 : ℝ) ^ k else 0 := by
  have hle : ∀ n, ∑ k ∈ range n, (if P k then (2 : ℝ) ^ k else 0) ≤ 2 ^ n := by
    intro n
    calc _ ≤ ∑ k ∈ range n, (2 : ℝ) ^ k := sum_le_sum fun k _ => by split_ifs; exacts [le_rfl, by positivity]
      _ = 2 ^ n - 1 := by rw [geom_sum_eq (by norm_num)]; norm_num
      _ ≤ _ := by linarith
  have h0 : ∀ n, 0 ≤ ∑ k ∈ range n, (if P k then (2 : ℝ) ^ k else 0) := fun n => sum_nonneg fun k _ => by split_ifs <;> positivity
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    by_cases h : P n
    · rw [if_pos h, if_pos h]
      have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      rw [h4]
      nlinarith [hle n, h0 n, pow_pos (two_pos : (0 : ℝ) < 2) n]
    · rw [if_neg h, if_neg h]; simpa using ih

theorem sum_four_pow_le (n : ℕ) : ∑ k ∈ range n, (4 : ℝ) ^ k ≤ 4 ^ n := by
  rw [geom_sum_eq (by norm_num)]
  have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  rw [div_le_iff₀ (by norm_num)]; linarith

end RH.RotorGap
