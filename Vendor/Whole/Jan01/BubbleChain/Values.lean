import Vendor.Whole.Jan01.BubbleChain.Powers

/-!
# The bubble chain: the moments of the regular piece, computed by the recursion

`Q(k, a) = ∫₀¹ R₁₃(u)ᵏ (1 − u)ᵃ du` for every `(k, a)` that `chain 2, …, chain 6` use: 105 values with `k ≥ 1` (the `k = 0` ones are
`rmoment_zero`). Each is one step of `Powers.lean`: `rmoment_up` for `a ≥ 3k`, `rmoment_down` for `a ≤ 3k − 2`, `rmoment_zeta'`
at `a = 3k − 1`, where `(−1)ᵏ k! ζ(k + 1)` enters, with the rows below it put in. The values were computed by the same recursion
(`intake/raw/plans_2027-01-01/bubble_chain/gen_moments.py`) and are checked here by `norm_num` and `ring`.

Row `k` carries `ζ(2), …, ζ(k + 1)`. For `a ≥ 3k` the moments are rational (the recursion up never reaches `a = 3k' − 1`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.BubbleChain

open Real Set MeasureTheory
open scoped Nat

theorem rmoment_1_0 : rmoment 1 0 = (-3 / 4 : ℝ) := by
  rw [rmoment_down (k := 1) (a := 0) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_1 : rmoment 1 1 = (-1 / 2 : ℝ) := by
  rw [rmoment_down (k := 1) (a := 1) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_2 : rmoment 1 2 = (5 / 4 : ℝ) + (-1 : ℝ) * zr 2 := by
  rw [rmoment_zeta' 1 2 (by norm_num) (by norm_num)
    [((1 : ℝ), 0, 0), ((1 / 2 : ℝ), 0, 1)]
    (fun u hu => by
      have hs : 1 - u ≠ 0 := by linarith [hu.2]
      rw [log_eq_R3 hu]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term]
      field_simp
      ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [Nat.factorial, rmoment_zero] <;> ring

theorem rmoment_1_3 : rmoment 1 3 = (-1 / 3 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 3) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_4 : rmoment 1 4 = (-7 / 24 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 4) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_5 : rmoment 1 5 = (-47 / 180 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 5) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_6 : rmoment 1 6 = (-19 / 80 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 6) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_7 : rmoment 1 7 = (-153 / 700 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 7) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_8 : rmoment 1 8 = (-341 / 1680 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 8) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_9 : rmoment 1 9 = (-3349 / 17640 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 9) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_10 : rmoment 1 10 = (-3601 / 20160 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 10) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_11 : rmoment 1 11 = (-42131 / 249480 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 11) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_12 : rmoment 1 12 = (-44441 / 277200 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 12) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_13 : rmoment 1 13 = (-605453 / 3963960 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 13) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_1_14 : rmoment 1 14 = (-631193 / 4324320 : ℝ) := by
  rw [rmoment_up (k := 1) (a := 14) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero] <;> ring

theorem rmoment_2_0 : rmoment 2 0 = (1 / 4 : ℝ) + (2 / 5 : ℝ) * zr 2 := by
  rw [rmoment_down (k := 2) (a := 0) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_0, rmoment_1_1, rmoment_1_2, rmoment_1_3, rmoment_1_4] <;> ring

theorem rmoment_2_1 : rmoment 2 1 = (-1 / 16 : ℝ) + (1 / 2 : ℝ) * zr 2 := by
  rw [rmoment_down (k := 2) (a := 1) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_1, rmoment_1_2, rmoment_1_3, rmoment_1_4] <;> ring

theorem rmoment_2_2 : rmoment 2 2 = (-5 / 12 : ℝ) + (2 / 3 : ℝ) * zr 2 := by
  rw [rmoment_down (k := 2) (a := 2) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_2, rmoment_1_3, rmoment_1_4] <;> ring

theorem rmoment_2_3 : rmoment 2 3 = (5 / 8 : ℝ) := by
  rw [rmoment_down (k := 2) (a := 3) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_3, rmoment_1_4] <;> ring

theorem rmoment_2_4 : rmoment 2 4 = (7 / 12 : ℝ) := by
  rw [rmoment_down (k := 2) (a := 4) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_4] <;> ring

theorem rmoment_2_5 : rmoment 2 5 = (-89 / 48 : ℝ) + (2 : ℝ) * zr 3 := by
  rw [rmoment_zeta' 2 5 (by norm_num) (by norm_num)
    [((-1 : ℝ), 0, 1), ((-1 : ℝ), 0, 2), ((-1 / 4 : ℝ), 0, 3), ((2 : ℝ), 1, 3), ((1 : ℝ), 1, 4)]
    (fun u hu => by
      have hs : 1 - u ≠ 0 := by linarith [hu.2]
      rw [log_eq_R3 hu]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term]
      field_simp
      ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [Nat.factorial, rmoment_zero, rmoment_1_3, rmoment_1_4] <;> ring

theorem rmoment_2_6 : rmoment 2 6 = (47 / 90 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 6) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_5] <;> ring

theorem rmoment_2_7 : rmoment 2 7 = (359 / 720 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 7) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_5, rmoment_1_6] <;> ring

theorem rmoment_2_8 : rmoment 2 8 = (18073 / 37800 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 8) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_5, rmoment_1_6, rmoment_1_7] <;> ring

theorem rmoment_2_9 : rmoment 2 9 = (5797 / 12600 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 9) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8] <;> ring

theorem rmoment_2_10 : rmoment 2 10 = (97903 / 220500 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 10) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9] <;> ring

theorem rmoment_2_11 : rmoment 2 11 = (909259 / 2116800 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 11) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_10, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9] <;> ring

theorem rmoment_2_12 : rmoment 2 12 = (101813321 / 244490400 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 12) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_10, rmoment_1_11, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9] <;> ring

theorem rmoment_2_13 : rmoment 2 13 = (113012453 / 279417600 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 13) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_10, rmoment_1_11, rmoment_1_12, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9] <;> ring

theorem rmoment_2_14 : rmoment 2 14 = (17686522339 / 44951306400 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 14) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_10, rmoment_1_11, rmoment_1_12, rmoment_1_13, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9] <;> ring

theorem rmoment_2_15 : rmoment 2 15 = (19144578169 / 49945896000 : ℝ) := by
  rw [rmoment_up (k := 2) (a := 15) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_1_10, rmoment_1_11, rmoment_1_12, rmoment_1_13, rmoment_1_14, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9] <;> ring

theorem rmoment_3_0 : rmoment 3 0 = (-7 / 128 : ℝ) + (-47 / 80 : ℝ) * zr 2 + (-3 / 4 : ℝ) * zr 3 := by
  rw [rmoment_down (k := 3) (a := 0) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_0, rmoment_2_1, rmoment_2_2, rmoment_2_3, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7] <;> ring

theorem rmoment_3_1 : rmoment 3 1 = (5 / 112 : ℝ) + (-1 / 2 : ℝ) * zr 2 + (-6 / 7 : ℝ) * zr 3 := by
  rw [rmoment_down (k := 3) (a := 1) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_1, rmoment_2_2, rmoment_2_3, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7] <;> ring

theorem rmoment_3_2 : rmoment 3 2 = (1 / 48 : ℝ) + (-1 / 3 : ℝ) * zr 2 + (-1 : ℝ) * zr 3 := by
  rw [rmoment_down (k := 3) (a := 2) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_2, rmoment_2_3, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7] <;> ring

theorem rmoment_3_3 : rmoment 3 3 = (-9 / 40 : ℝ) + (-6 / 5 : ℝ) * zr 3 := by
  rw [rmoment_down (k := 3) (a := 3) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_3, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7] <;> ring

theorem rmoment_3_4 : rmoment 3 4 = (3 / 16 : ℝ) + (-3 / 2 : ℝ) * zr 3 := by
  rw [rmoment_down (k := 3) (a := 4) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7] <;> ring

theorem rmoment_3_5 : rmoment 3 5 = (5 / 6 : ℝ) + (-2 : ℝ) * zr 3 := by
  rw [rmoment_down (k := 3) (a := 5) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_5, rmoment_2_6, rmoment_2_7] <;> ring

theorem rmoment_3_6 : rmoment 3 6 = (-49 / 32 : ℝ) := by
  rw [rmoment_down (k := 3) (a := 6) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_6, rmoment_2_7] <;> ring

theorem rmoment_3_7 : rmoment 3 7 = (-359 / 240 : ℝ) := by
  rw [rmoment_down (k := 3) (a := 7) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_7] <;> ring

theorem rmoment_3_8 : rmoment 3 8 = (4829 / 960 : ℝ) + (-6 : ℝ) * zr 4 := by
  rw [rmoment_zeta' 3 8 (by norm_num) (by norm_num)
    [((1 : ℝ), 0, 2), ((3 / 2 : ℝ), 0, 3), ((3 / 4 : ℝ), 0, 4), ((1 / 8 : ℝ), 0, 5), ((-3 : ℝ), 1, 4),
      ((-3 : ℝ), 1, 5), ((-3 / 4 : ℝ), 1, 6), ((3 : ℝ), 2, 6), ((3 / 2 : ℝ), 2, 7)]
    (fun u hu => by
      have hs : 1 - u ≠ 0 := by linarith [hu.2]
      rw [log_eq_R3 hu]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term]
      field_simp
      ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [Nat.factorial, rmoment_zero, rmoment_1_4, rmoment_1_5, rmoment_1_6, rmoment_2_6, rmoment_2_7] <;> ring

theorem rmoment_3_9 : rmoment 3 9 = (-18073 / 12600 : ℝ) := by
  rw [rmoment_up (k := 3) (a := 9) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_8] <;> ring

theorem rmoment_3_10 : rmoment 3 10 = (-4433 / 3150 : ℝ) := by
  rw [rmoment_up (k := 3) (a := 10) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_8, rmoment_2_9] <;> ring

theorem rmoment_3_11 : rmoment 3 11 = (-914329 / 661500 : ℝ) := by
  rw [rmoment_up (k := 3) (a := 11) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_10, rmoment_2_8, rmoment_2_9] <;> ring

theorem rmoment_3_12 : rmoment 3 12 = (-6391853 / 4704000 : ℝ) := by
  rw [rmoment_up (k := 3) (a := 12) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_10, rmoment_2_11, rmoment_2_8, rmoment_2_9] <;> ring

theorem rmoment_3_13 : rmoment 3 13 = (-5447687339 / 4074840000 : ℝ) := by
  rw [rmoment_up (k := 3) (a := 13) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_10, rmoment_2_11, rmoment_2_12, rmoment_2_8, rmoment_2_9] <;> ring

theorem rmoment_3_14 : rmoment 3 14 = (-8582061737 / 6519744000 : ℝ) := by
  rw [rmoment_up (k := 3) (a := 14) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_10, rmoment_2_11, rmoment_2_12, rmoment_2_13, rmoment_2_8, rmoment_2_9] <;> ring

theorem rmoment_3_15 : rmoment 3 15 = (-38087566621477 / 29368186848000 : ℝ) := by
  rw [rmoment_up (k := 3) (a := 15) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_10, rmoment_2_11, rmoment_2_12, rmoment_2_13, rmoment_2_14, rmoment_2_8, rmoment_2_9] <;> ring

theorem rmoment_3_16 : rmoment 3 16 = (-8582400064013 / 6712728422400 : ℝ) := by
  rw [rmoment_up (k := 3) (a := 16) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_2_10, rmoment_2_11, rmoment_2_12, rmoment_2_13, rmoment_2_14, rmoment_2_15, rmoment_2_8, rmoment_2_9] <;> ring

theorem rmoment_4_0 : rmoment 4 0 = (13 / 1120 : ℝ) + (31 / 60 : ℝ) * zr 2 + (93 / 35 : ℝ) * zr 3 + (24 / 11 : ℝ) * zr 4 := by
  rw [rmoment_down (k := 4) (a := 0) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_0, rmoment_3_1, rmoment_3_10, rmoment_3_2, rmoment_3_3, rmoment_3_4, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9] <;> ring

theorem rmoment_4_1 : rmoment 4 1 = (-51 / 5600 : ℝ) + (1 / 3 : ℝ) * zr 2 + (459 / 175 : ℝ) * zr 3 + (12 / 5 : ℝ) * zr 4 := by
  rw [rmoment_down (k := 4) (a := 1) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_1, rmoment_3_10, rmoment_3_2, rmoment_3_3, rmoment_3_4, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9] <;> ring

theorem rmoment_4_2 : rmoment 4 2 = (7 / 720 : ℝ) + (4 / 27 : ℝ) * zr 2 + (38 / 15 : ℝ) * zr 3 + (8 / 3 : ℝ) * zr 4 := by
  rw [rmoment_down (k := 4) (a := 2) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_10, rmoment_3_2, rmoment_3_3, rmoment_3_4, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9] <;> ring

theorem rmoment_4_3 : rmoment 4 3 = (41 / 1920 : ℝ) + (47 / 20 : ℝ) * zr 3 + (3 : ℝ) * zr 4 := by
  rw [rmoment_down (k := 4) (a := 3) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_10, rmoment_3_3, rmoment_3_4, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9] <;> ring

theorem rmoment_4_4 : rmoment 4 4 = (-5 / 48 : ℝ) + (2 : ℝ) * zr 3 + (24 / 7 : ℝ) * zr 4 := by
  rw [rmoment_down (k := 4) (a := 4) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_10, rmoment_3_4, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9] <;> ring

theorem rmoment_4_5 : rmoment 4 5 = (1 / 288 : ℝ) + (4 / 3 : ℝ) * zr 3 + (4 : ℝ) * zr 4 := by
  rw [rmoment_down (k := 4) (a := 5) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_10, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9] <;> ring

theorem rmoment_4_6 : rmoment 4 6 = (161 / 240 : ℝ) + (24 / 5 : ℝ) * zr 4 := by
  rw [rmoment_down (k := 4) (a := 6) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_10, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9] <;> ring

theorem rmoment_4_7 : rmoment 4 7 = (-133 / 192 : ℝ) + (6 : ℝ) * zr 4 := by
  rw [rmoment_down (k := 4) (a := 7) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_10, rmoment_3_7, rmoment_3_8, rmoment_3_9] <;> ring

theorem rmoment_4_8 : rmoment 4 8 = (-2101 / 720 : ℝ) + (8 : ℝ) * zr 4 := by
  rw [rmoment_down (k := 4) (a := 8) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_10, rmoment_3_8, rmoment_3_9] <;> ring

theorem rmoment_4_9 : rmoment 4 9 = (341 / 60 : ℝ) := by
  rw [rmoment_down (k := 4) (a := 9) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_10, rmoment_3_9] <;> ring

theorem rmoment_4_10 : rmoment 4 10 = (8866 / 1575 : ℝ) := by
  rw [rmoment_down (k := 4) (a := 10) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_10] <;> ring

theorem rmoment_4_11 : rmoment 4 11 = (-1297529 / 67200 : ℝ) + (24 : ℝ) * zr 5 := by
  rw [rmoment_zeta' 4 11 (by norm_num) (by norm_num)
    [((-1 : ℝ), 0, 3), ((-2 : ℝ), 0, 4), ((-3 / 2 : ℝ), 0, 5), ((-1 / 2 : ℝ), 0, 6),
      ((-1 / 16 : ℝ), 0, 7), ((4 : ℝ), 1, 5), ((6 : ℝ), 1, 6), ((3 : ℝ), 1, 7), ((1 / 2 : ℝ), 1, 8),
      ((-6 : ℝ), 2, 7), ((-6 : ℝ), 2, 8), ((-3 / 2 : ℝ), 2, 9), ((4 : ℝ), 3, 9), ((2 : ℝ), 3, 10)]
    (fun u hu => by
      have hs : 1 - u ≠ 0 := by linarith [hu.2]
      rw [log_eq_R3 hu]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term]
      field_simp
      ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [Nat.factorial, rmoment_zero, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_2_7, rmoment_2_8, rmoment_2_9, rmoment_3_10, rmoment_3_9] <;> ring

theorem rmoment_4_12 : rmoment 4 12 = (914329 / 165375 : ℝ) := by
  rw [rmoment_up (k := 4) (a := 12) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_11] <;> ring

theorem rmoment_4_13 : rmoment 4 13 = (116043733 / 21168000 : ℝ) := by
  rw [rmoment_up (k := 4) (a := 13) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_11, rmoment_3_12] <;> ring

theorem rmoment_4_14 : rmoment 4 14 = (22155862187 / 4074840000 : ℝ) := by
  rw [rmoment_up (k := 4) (a := 14) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_11, rmoment_3_12, rmoment_3_13] <;> ring

theorem rmoment_4_15 : rmoment 4 15 = (175845481807 / 32598720000 : ℝ) := by
  rw [rmoment_up (k := 4) (a := 15) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_11, rmoment_3_12, rmoment_3_13, rmoment_3_14] <;> ring

theorem rmoment_4_16 : rmoment 4 16 = (1965067611814033 / 367102335600000 : ℝ) := by
  rw [rmoment_up (k := 4) (a := 16) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_11, rmoment_3_12, rmoment_3_13, rmoment_3_14, rmoment_3_15] <;> ring

theorem rmoment_4_17 : rmoment 4 17 = (3120730152819469 / 587363736960000 : ℝ) := by
  rw [rmoment_up (k := 4) (a := 17) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_3_11, rmoment_3_12, rmoment_3_13, rmoment_3_14, rmoment_3_15, rmoment_3_16] <;> ring

theorem rmoment_5_0 : rmoment 5 0 = (-227 / 80640 : ℝ) + (-77 / 216 : ℝ) * zr 2 + (-4049 / 840 : ℝ) * zr 3 + (-42131 / 3234 : ℝ) * zr 4 + (-60 / 7 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 0) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_0, rmoment_4_1, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_2, rmoment_4_3, rmoment_4_4, rmoment_4_5, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9] <;> ring

theorem rmoment_5_1 : rmoment 5 1 = (751 / 524160 : ℝ) + (-5 / 27 : ℝ) * zr 2 + (-1751 / 420 : ℝ) * zr 3 + (-277 / 21 : ℝ) * zr 4 + (-120 / 13 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 1) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_1, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_2, rmoment_4_3, rmoment_4_4, rmoment_4_5, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9] <;> ring

theorem rmoment_5_2 : rmoment 5 2 = (-31 / 13824 : ℝ) + (-5 / 81 : ℝ) * zr 2 + (-493 / 144 : ℝ) * zr 3 + (-3349 / 252 : ℝ) * zr 4 + (-10 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 2) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_2, rmoment_4_3, rmoment_4_4, rmoment_4_5, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9] <;> ring

theorem rmoment_5_3 : rmoment 5 3 = (25 / 12672 : ℝ) + (-31 / 12 : ℝ) * zr 3 + (-93 / 7 : ℝ) * zr 4 + (-120 / 11 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 3) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_3, rmoment_4_4, rmoment_4_5, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9] <;> ring

theorem rmoment_5_4 : rmoment 5 4 = (37 / 2880 : ℝ) + (-5 / 3 : ℝ) * zr 3 + (-459 / 35 : ℝ) * zr 4 + (-12 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 4) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_4, rmoment_4_5, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9] <;> ring

theorem rmoment_5_5 : rmoment 5 5 = (-113 / 2592 : ℝ) + (-20 / 27 : ℝ) * zr 3 + (-38 / 3 : ℝ) * zr 4 + (-40 / 3 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 5) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_5, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9] <;> ring

theorem rmoment_5_6 : rmoment 5 6 = (-3 / 64 : ℝ) + (-47 / 4 : ℝ) * zr 4 + (-15 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 6) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9] <;> ring

theorem rmoment_5_7 : rmoment 5 7 = (143 / 336 : ℝ) + (-10 : ℝ) * zr 4 + (-120 / 7 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 7) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_7, rmoment_4_8, rmoment_4_9] <;> ring

theorem rmoment_5_8 : rmoment 5 8 = (-31 / 384 : ℝ) + (-20 / 3 : ℝ) * zr 4 + (-20 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 8) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_8, rmoment_4_9] <;> ring

theorem rmoment_5_9 : rmoment 5 9 = (-8683 / 2880 : ℝ) + (-24 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 9) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_9] <;> ring

theorem rmoment_5_10 : rmoment 5 10 = (7685 / 2304 : ℝ) + (-30 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 10) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13] <;> ring

theorem rmoment_5_11 : rmoment 5 11 = (836399 / 60480 : ℝ) + (-40 : ℝ) * zr 5 := by
  rw [rmoment_down (k := 5) (a := 11) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_11, rmoment_4_12, rmoment_4_13] <;> ring

theorem rmoment_5_12 : rmoment 5 12 = (-2219789 / 80640 : ℝ) := by
  rw [rmoment_down (k := 5) (a := 12) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_12, rmoment_4_13] <;> ring

theorem rmoment_5_13 : rmoment 5 13 = (-116043733 / 4233600 : ℝ) := by
  rw [rmoment_down (k := 5) (a := 13) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_13] <;> ring

theorem rmoment_5_14 : rmoment 5 14 = (3210239591 / 33868800 : ℝ) + (-120 : ℝ) * zr 6 := by
  rw [rmoment_zeta' 5 14 (by norm_num) (by norm_num)
    [((1 : ℝ), 0, 4), ((5 / 2 : ℝ), 0, 5), ((5 / 2 : ℝ), 0, 6), ((5 / 4 : ℝ), 0, 7), ((5 / 16 : ℝ), 0, 8),
      ((1 / 32 : ℝ), 0, 9), ((-5 : ℝ), 1, 6), ((-10 : ℝ), 1, 7), ((-15 / 2 : ℝ), 1, 8),
      ((-5 / 2 : ℝ), 1, 9), ((-5 / 16 : ℝ), 1, 10), ((10 : ℝ), 2, 8), ((15 : ℝ), 2, 9),
      ((15 / 2 : ℝ), 2, 10), ((5 / 4 : ℝ), 2, 11), ((-10 : ℝ), 3, 10), ((-10 : ℝ), 3, 11),
      ((-5 / 2 : ℝ), 3, 12), ((5 : ℝ), 4, 12), ((5 / 2 : ℝ), 4, 13)]
    (fun u hu => by
      have hs : 1 - u ≠ 0 := by linarith [hu.2]
      rw [log_eq_R3 hu]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term]
      field_simp
      ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [Nat.factorial, rmoment_zero, rmoment_1_10, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9, rmoment_2_10, rmoment_2_11, rmoment_2_8, rmoment_2_9, rmoment_3_10, rmoment_3_11, rmoment_3_12, rmoment_4_12, rmoment_4_13] <;> ring

theorem rmoment_5_15 : rmoment 5 15 = (-22155862187 / 814968000 : ℝ) := by
  rw [rmoment_up (k := 5) (a := 15) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_14] <;> ring

theorem rmoment_5_16 : rmoment 5 16 = (-353092379303 / 13039488000 : ℝ) := by
  rw [rmoment_up (k := 5) (a := 16) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_14, rmoment_4_15] <;> ring

theorem rmoment_5_17 : rmoment 5 17 = (-23765316672959767 / 881045605440000 : ℝ) := by
  rw [rmoment_up (k := 5) (a := 17) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_14, rmoment_4_15, rmoment_4_16] <;> ring

theorem rmoment_5_18 : rmoment 5 18 = (-63134284110016879 / 2349454947840000 : ℝ) := by
  rw [rmoment_up (k := 5) (a := 18) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_4_14, rmoment_4_15, rmoment_4_16, rmoment_4_17] <;> ring

theorem rmoment_6_0 : rmoment 6 0 = (5171 / 6918912 : ℝ) + (23 / 108 : ℝ) * zr 2 + (15479 / 2520 : ℝ) * zr 3 + (305302 / 8085 : ℝ) * zr 4 + (74258 / 1001 : ℝ) * zr 5 + (720 / 17 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 0) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_0, rmoment_5_1, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_2, rmoment_5_3, rmoment_5_4, rmoment_5_5, rmoment_5_6, rmoment_5_7, rmoment_5_8, rmoment_5_9] <;> ring

theorem rmoment_6_1 : rmoment 6 1 = (-144763 / 553512960 : ℝ) + (5 / 54 : ℝ) * zr 2 + (190261 / 40320 : ℝ) * zr 3 + (59197 / 1680 : ℝ) * zr 4 + (605453 / 8008 : ℝ) * zr 5 + (45 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 1) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_1, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_2, rmoment_5_3, rmoment_5_4, rmoment_5_5, rmoment_5_6, rmoment_5_7, rmoment_5_8, rmoment_5_9] <;> ring

theorem rmoment_6_2 : rmoment 6 2 = (11741 / 39916800 : ℝ) + (2 / 81 : ℝ) * zr 2 + (727 / 216 : ℝ) * zr 3 + (50887 / 1575 : ℝ) * zr 4 + (88882 / 1155 : ℝ) * zr 5 + (48 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 2) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_2, rmoment_5_3, rmoment_5_4, rmoment_5_5, rmoment_5_6, rmoment_5_7, rmoment_5_8, rmoment_5_9] <;> ring

theorem rmoment_6_3 : rmoment 6 3 = (-47 / 72765 : ℝ) + (77 / 36 : ℝ) * zr 3 + (4049 / 140 : ℝ) * zr 4 + (42131 / 539 : ℝ) * zr 5 + (360 / 7 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 3) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_3, rmoment_5_4, rmoment_5_5, rmoment_5_6, rmoment_5_7, rmoment_5_8, rmoment_5_9] <;> ring

theorem rmoment_6_4 : rmoment 6 4 = (13 / 60480 : ℝ) + (10 / 9 : ℝ) * zr 3 + (1751 / 70 : ℝ) * zr 4 + (554 / 7 : ℝ) * zr 5 + (720 / 13 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 4) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_4, rmoment_5_5, rmoment_5_6, rmoment_5_7, rmoment_5_8, rmoment_5_9] <;> ring

theorem rmoment_6_5 : rmoment 6 5 = (4831 / 725760 : ℝ) + (10 / 27 : ℝ) * zr 3 + (493 / 24 : ℝ) * zr 4 + (3349 / 42 : ℝ) * zr 5 + (60 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 5) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_5, rmoment_5_6, rmoment_5_7, rmoment_5_8, rmoment_5_9] <;> ring

theorem rmoment_6_6 : rmoment 6 6 = (-37 / 2240 : ℝ) + (31 / 2 : ℝ) * zr 4 + (558 / 7 : ℝ) * zr 5 + (720 / 11 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 6) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_6, rmoment_5_7, rmoment_5_8, rmoment_5_9] <;> ring

theorem rmoment_6_7 : rmoment 6 7 = (-1037 / 22400 : ℝ) + (10 : ℝ) * zr 4 + (2754 / 35 : ℝ) * zr 5 + (72 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 7) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_7, rmoment_5_8, rmoment_5_9] <;> ring

theorem rmoment_6_8 : rmoment 6 8 = (223 / 960 : ℝ) + (40 / 9 : ℝ) * zr 4 + (76 : ℝ) * zr 5 + (80 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 8) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_8, rmoment_5_9] <;> ring

theorem rmoment_6_9 : rmoment 6 9 = (257 / 1280 : ℝ) + (141 / 2 : ℝ) * zr 5 + (90 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 9) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_9] <;> ring

theorem rmoment_6_10 : rmoment 6 10 = (-989 / 420 : ℝ) + (60 : ℝ) * zr 5 + (720 / 7 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 10) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16] <;> ring

theorem rmoment_6_11 : rmoment 6 11 = (753 / 1280 : ℝ) + (40 : ℝ) * zr 5 + (120 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 11) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16] <;> ring

theorem rmoment_6_12 : rmoment 6 12 = (3487913 / 201600 : ℝ) + (144 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 12) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16] <;> ring

theorem rmoment_6_13 : rmoment 6 13 = (-1585727 / 80640 : ℝ) + (180 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 13) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16] <;> ring

theorem rmoment_6_14 : rmoment 6 14 = (-85772089 / 1058400 : ℝ) + (240 : ℝ) * zr 6 := by
  rw [rmoment_down (k := 6) (a := 14) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_14, rmoment_5_15, rmoment_5_16] <;> ring

theorem rmoment_6_15 : rmoment 6 15 = (1837886167 / 11289600 : ℝ) := by
  rw [rmoment_down (k := 6) (a := 15) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_15, rmoment_5_16] <;> ring

theorem rmoment_6_16 : rmoment 6 16 = (353092379303 / 2173248000 : ℝ) := by
  rw [rmoment_down (k := 6) (a := 16) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_16] <;> ring

theorem rmoment_6_17 : rmoment 6 17 = (-29409578725453 / 52157952000 : ℝ) + (720 : ℝ) * zr 7 := by
  rw [rmoment_zeta' 6 17 (by norm_num) (by norm_num)
    [((-1 : ℝ), 0, 5), ((-3 : ℝ), 0, 6), ((-15 / 4 : ℝ), 0, 7), ((-5 / 2 : ℝ), 0, 8),
      ((-15 / 16 : ℝ), 0, 9), ((-3 / 16 : ℝ), 0, 10), ((-1 / 64 : ℝ), 0, 11), ((6 : ℝ), 1, 7),
      ((15 : ℝ), 1, 8), ((15 : ℝ), 1, 9), ((15 / 2 : ℝ), 1, 10), ((15 / 8 : ℝ), 1, 11),
      ((3 / 16 : ℝ), 1, 12), ((-15 : ℝ), 2, 9), ((-30 : ℝ), 2, 10), ((-45 / 2 : ℝ), 2, 11),
      ((-15 / 2 : ℝ), 2, 12), ((-15 / 16 : ℝ), 2, 13), ((20 : ℝ), 3, 11), ((30 : ℝ), 3, 12),
      ((15 : ℝ), 3, 13), ((5 / 2 : ℝ), 3, 14), ((-15 : ℝ), 4, 13), ((-15 : ℝ), 4, 14),
      ((-15 / 4 : ℝ), 4, 15), ((6 : ℝ), 5, 15), ((3 : ℝ), 5, 16)]
    (fun u hu => by
      have hs : 1 - u ≠ 0 := by linarith [hu.2]
      rw [log_eq_R3 hu]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term]
      field_simp
      ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [Nat.factorial, rmoment_zero, rmoment_1_10, rmoment_1_11, rmoment_1_12, rmoment_1_7, rmoment_1_8, rmoment_1_9, rmoment_2_10, rmoment_2_11, rmoment_2_12, rmoment_2_13, rmoment_2_9, rmoment_3_11, rmoment_3_12, rmoment_3_13, rmoment_3_14, rmoment_4_13, rmoment_4_14, rmoment_4_15, rmoment_5_15, rmoment_5_16] <;> ring

theorem rmoment_6_18 : rmoment 6 18 = (23765316672959767 / 146840934240000 : ℝ) := by
  rw [rmoment_up (k := 6) (a := 18) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_17] <;> ring

theorem rmoment_6_19 : rmoment 6 19 = (379525385713728773 / 2349454947840000 : ℝ) := by
  rw [rmoment_up (k := 6) (a := 19) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, rmoment_zero, rmoment_5_17, rmoment_5_18] <;> ring

end RH.BubbleChain

end
