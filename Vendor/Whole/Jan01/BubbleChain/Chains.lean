import Vendor.Whole.Jan01.BubbleChain.Values
import Vendor.Whole.Dec21.FrontierDeSitter.ReferencePotential

/-!
# The bubble chain, steps 5 and 6: `chain 2, …, chain 6` in closed form

Tom, 2027-01-01: "Do these steps in order, then stop: … 5. chain 2, chain 3 (Laporta's set 17) 6. chain 4, 5, 6: orders 5–7", and
"Build it". Plan: `dag/plans/2027-01-01_bubble_chain_lean.md`.

Each `chain n = ∫₀^∞ e^{−2η} (2 loop(η/2))ⁿ dη` is, through `chain_list`, the sum of the moments of the expansion of
`u (rest s + weight s · R₁₃)ⁿ`, and the moments are `Values.lean`:

* `chain 2 = −943/324 − (8/45) ζ(2) + (8/3) ζ(3)`;
* `chain 3 = 151849/40824 + (32/63) ζ(3) − 4 ζ(4)`, Laporta's set 17;
* `chain 4 = −3689383/656100 − (128/675) ζ(3) − (43856/31185) ζ(4) + (64/9) ζ(5)`;
* `chain 5 = 428632663/42987672 + (39344/35721) ζ(4) + (83360/22113) ζ(5) − (400/27) ζ(6)`;
* `chain 6 = −23973913987/1169170200 − (512/14175) ζ(4) − (1119488/280665) ζ(5) − (15136640/1378377) ζ(6) + (320/9) ζ(7)`.

These are the values found numerically at 170 digits (`intake/raw/plans_2027-01-01/bubble_chain/chain_170_out.txt`); here they
are theorems of the tree's loop, with no numerics.

**What it teaches.** The zeta value `ζ(k + 1)` enters only through the moment `Q(k, 3k − 1)` of the power `Rᵏ`, so the top value
`ζ(n + 1)` of `chain n` comes from the top power of the logarithm alone, and every lower one from a lower power. In these five
values `ζ(m)` occurs exactly for `m − 1 ≤ n ≤ 2m − 2`: `ζ(2)` in `chain 1, 2`, `ζ(3)` in `chain 2, 3, 4`, `ζ(4)` in `chain 3, …, 6`.
That range is read off the five values, not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BubbleChain

open Real Set MeasureTheory
open scoped Nat

theorem chain_two : chain 2 = (-943 / 324 : ℝ) + (-8 / 45 : ℝ) * zr 2 + (8 / 3 : ℝ) * zr 3 := by
  rw [chain_list 2
    [((16 / 81 : ℝ), 0, 0), ((-40 / 81 : ℝ), 0, 1), ((7 / 27 : ℝ), 0, 2), ((4 / 27 : ℝ), 0, 3),
      ((-1 / 12 : ℝ), 0, 4), ((-1 / 36 : ℝ), 0, 5), ((32 / 27 : ℝ), 1, 0), ((-104 / 27 : ℝ), 1, 1),
      ((32 / 9 : ℝ), 1, 2), ((2 / 27 : ℝ), 1, 3), ((-32 / 27 : ℝ), 1, 4), ((1 / 9 : ℝ), 1, 5),
      ((1 / 9 : ℝ), 1, 6), ((16 / 9 : ℝ), 2, 0), ((-64 / 9 : ℝ), 2, 1), ((28 / 3 : ℝ), 2, 2),
      ((-28 / 9 : ℝ), 2, 3), ((-20 / 9 : ℝ), 2, 4), ((4 / 3 : ℝ), 2, 5), ((1 / 9 : ℝ), 2, 6),
      ((-1 / 9 : ℝ), 2, 7)]
    (fun u => by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term, rest, weight]; ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [rmoment_zero, rmoment_1_0, rmoment_1_1, rmoment_1_2, rmoment_1_3, rmoment_1_4, rmoment_1_5, rmoment_1_6, rmoment_2_0, rmoment_2_1, rmoment_2_2, rmoment_2_3, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7] <;> ring

theorem chain_three : chain 3 = (151849 / 40824 : ℝ) + (32 / 63 : ℝ) * zr 3 + (-4 : ℝ) * zr 4 := by
  rw [chain_list 3
    [((64 / 729 : ℝ), 0, 0), ((-208 / 729 : ℝ), 0, 1), ((20 / 81 : ℝ), 0, 2), ((5 / 81 : ℝ), 0, 3),
      ((-7 / 54 : ℝ), 0, 4), ((-1 / 108 : ℝ), 0, 5), ((5 / 216 : ℝ), 0, 6), ((1 / 216 : ℝ), 0, 7),
      ((64 / 81 : ℝ), 1, 0), ((-256 / 81 : ℝ), 1, 1), ((4 : ℝ), 1, 2), ((-62 / 81 : ℝ), 1, 3),
      ((-139 / 81 : ℝ), 1, 4), ((35 / 54 : ℝ), 1, 5), ((17 / 54 : ℝ), 1, 6), ((-1 / 12 : ℝ), 1, 7),
      ((-1 / 36 : ℝ), 1, 8), ((64 / 27 : ℝ), 2, 0), ((-304 / 27 : ℝ), 2, 1), ((56 / 3 : ℝ), 2, 2),
      ((-268 / 27 : ℝ), 2, 3), ((-122 / 27 : ℝ), 2, 4), ((50 / 9 : ℝ), 2, 5), ((-2 / 27 : ℝ), 2, 6),
      ((-25 / 27 : ℝ), 2, 7), ((1 / 18 : ℝ), 2, 8), ((1 / 18 : ℝ), 2, 9), ((64 / 27 : ℝ), 3, 0),
      ((-352 / 27 : ℝ), 3, 1), ((80 / 3 : ℝ), 3, 2), ((-200 / 9 : ℝ), 3, 3), ((8 / 9 : ℝ), 3, 4),
      ((28 / 3 : ℝ), 3, 5), ((-32 / 9 : ℝ), 3, 6), ((-10 / 9 : ℝ), 3, 7), ((2 / 3 : ℝ), 3, 8),
      ((1 / 27 : ℝ), 3, 9), ((-1 / 27 : ℝ), 3, 10)]
    (fun u => by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term, rest, weight]; ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [rmoment_zero, rmoment_1_0, rmoment_1_1, rmoment_1_2, rmoment_1_3, rmoment_1_4, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_2_0, rmoment_2_1, rmoment_2_2, rmoment_2_3, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7, rmoment_2_8, rmoment_2_9, rmoment_3_0, rmoment_3_1, rmoment_3_10, rmoment_3_2, rmoment_3_3, rmoment_3_4, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9] <;> ring

theorem chain_four : chain 4 = (-3689383 / 656100 : ℝ) + (-128 / 675 : ℝ) * zr 3 + (-43856 / 31185 : ℝ) * zr 4 + (64 / 9 : ℝ) * zr 5 := by
  rw [chain_list 4
    [((256 / 6561 : ℝ), 0, 0), ((-1024 / 6561 : ℝ), 0, 1), ((416 / 2187 : ℝ), 0, 2),
      ((-16 / 2187 : ℝ), 0, 3), ((-29 / 243 : ℝ), 0, 4), ((7 / 243 : ℝ), 0, 5), ((17 / 486 : ℝ), 0, 6),
      ((-1 / 243 : ℝ), 0, 7), ((-7 / 1296 : ℝ), 0, 8), ((-1 / 1296 : ℝ), 0, 9), ((1024 / 2187 : ℝ), 1, 0),
      ((-4864 / 2187 : ℝ), 1, 1), ((2624 / 729 : ℝ), 1, 2), ((-3344 / 2187 : ℝ), 1, 3),
      ((-3424 / 2187 : ℝ), 1, 4), ((320 / 243 : ℝ), 1, 5), ((68 / 243 : ℝ), 1, 6), ((-1 / 3 : ℝ), 1, 7),
      ((-4 / 81 : ℝ), 1, 8), ((5 / 162 : ℝ), 1, 9), ((1 / 162 : ℝ), 1, 10), ((512 / 243 : ℝ), 2, 0),
      ((-2816 / 243 : ℝ), 2, 1), ((1888 / 81 : ℝ), 2, 2), ((-4256 / 243 : ℝ), 2, 3),
      ((-880 / 243 : ℝ), 2, 4), ((304 / 27 : ℝ), 2, 5), ((-550 / 243 : ℝ), 2, 6), ((-638 / 243 : ℝ), 2, 7),
      ((56 / 81 : ℝ), 2, 8), ((26 / 81 : ℝ), 2, 9), ((-1 / 18 : ℝ), 2, 10), ((-1 / 54 : ℝ), 2, 11),
      ((1024 / 243 : ℝ), 3, 0), ((-6400 / 243 : ℝ), 3, 1), ((5120 / 81 : ℝ), 3, 2),
      ((-1792 / 27 : ℝ), 3, 3), ((1088 / 81 : ℝ), 3, 4), ((272 / 9 : ℝ), 3, 5), ((-1568 / 81 : ℝ), 3, 6),
      ((-280 / 81 : ℝ), 3, 7), ((136 / 27 : ℝ), 3, 8), ((-20 / 243 : ℝ), 3, 9), ((-136 / 243 : ℝ), 3, 10),
      ((2 / 81 : ℝ), 3, 11), ((2 / 81 : ℝ), 3, 12), ((256 / 81 : ℝ), 4, 0), ((-1792 / 81 : ℝ), 4, 1),
      ((1664 / 27 : ℝ), 4, 2), ((-6656 / 81 : ℝ), 4, 3), ((3344 / 81 : ℝ), 4, 4), ((176 / 9 : ℝ), 4, 5),
      ((-832 / 27 : ℝ), 4, 6), ((160 / 27 : ℝ), 4, 7), ((56 / 9 : ℝ), 4, 8), ((-200 / 81 : ℝ), 4, 9),
      ((-40 / 81 : ℝ), 4, 10), ((8 / 27 : ℝ), 4, 11), ((1 / 81 : ℝ), 4, 12), ((-1 / 81 : ℝ), 4, 13)]
    (fun u => by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term, rest, weight]; ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [rmoment_zero, rmoment_1_0, rmoment_1_1, rmoment_1_10, rmoment_1_2, rmoment_1_3, rmoment_1_4, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9, rmoment_2_0, rmoment_2_1, rmoment_2_10, rmoment_2_11, rmoment_2_2, rmoment_2_3, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7, rmoment_2_8, rmoment_2_9, rmoment_3_0, rmoment_3_1, rmoment_3_10, rmoment_3_11, rmoment_3_12, rmoment_3_2, rmoment_3_3, rmoment_3_4, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9, rmoment_4_0, rmoment_4_1, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_2, rmoment_4_3, rmoment_4_4, rmoment_4_5, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9] <;> ring

theorem chain_five : chain 5 = (428632663 / 42987672 : ℝ) + (39344 / 35721 : ℝ) * zr 4 + (83360 / 22113 : ℝ) * zr 5 + (-400 / 27 : ℝ) * zr 6 := by
  rw [chain_list 5
    [((1024 / 59049 : ℝ), 0, 0), ((-4864 / 59049 : ℝ), 0, 1), ((2560 / 19683 : ℝ), 0, 2),
      ((-800 / 19683 : ℝ), 0, 3), ((-20 / 243 : ℝ), 0, 4), ((353 / 6561 : ℝ), 0, 5),
      ((113 / 4374 : ℝ), 0, 6), ((-40 / 2187 : ℝ), 0, 7), ((-5 / 729 : ℝ), 0, 8), ((25 / 11664 : ℝ), 0, 9),
      ((1 / 864 : ℝ), 0, 10), ((1 / 7776 : ℝ), 0, 11), ((5120 / 19683 : ℝ), 1, 0),
      ((-28160 / 19683 : ℝ), 1, 1), ((18560 / 6561 : ℝ), 1, 2), ((-37120 / 19683 : ℝ), 1, 3),
      ((-19340 / 19683 : ℝ), 1, 4), ((11170 / 6561 : ℝ), 1, 5), ((-440 / 6561 : ℝ), 1, 6),
      ((-140 / 243 : ℝ), 1, 7), ((155 / 2916 : ℝ), 1, 8), ((625 / 5832 : ℝ), 1, 9),
      ((5 / 5832 : ℝ), 1, 10), ((-35 / 3888 : ℝ), 1, 11), ((-5 / 3888 : ℝ), 1, 12),
      ((10240 / 6561 : ℝ), 2, 0), ((-64000 / 6561 : ℝ), 2, 1), ((50560 / 2187 : ℝ), 2, 2),
      ((-148960 / 6561 : ℝ), 2, 3), ((3760 / 6561 : ℝ), 2, 4), ((33280 / 2187 : ℝ), 2, 5),
      ((-45440 / 6561 : ℝ), 2, 6), ((-25030 / 6561 : ℝ), 2, 7), ((1895 / 729 : ℝ), 2, 8),
      ((425 / 729 : ℝ), 2, 9), ((-100 / 243 : ℝ), 2, 10), ((-35 / 486 : ℝ), 2, 11),
      ((25 / 972 : ℝ), 2, 12), ((5 / 972 : ℝ), 2, 13), ((10240 / 2187 : ℝ), 3, 0),
      ((-71680 / 2187 : ℝ), 3, 1), ((65920 / 729 : ℝ), 3, 2), ((-84160 / 729 : ℝ), 3, 3),
      ((32000 / 729 : ℝ), 3, 4), ((12160 / 243 : ℝ), 3, 5), ((-38120 / 729 : ℝ), 3, 6),
      ((-220 / 729 : ℝ), 3, 7), ((1340 / 81 : ℝ), 3, 8), ((-6230 / 2187 : ℝ), 3, 9),
      ((-5800 / 2187 : ℝ), 3, 10), ((385 / 729 : ℝ), 3, 11), ((175 / 729 : ℝ), 3, 12),
      ((-5 / 162 : ℝ), 3, 13), ((-5 / 486 : ℝ), 3, 14), ((5120 / 729 : ℝ), 4, 0),
      ((-39680 / 729 : ℝ), 4, 1), ((41600 / 243 : ℝ), 4, 2), ((-194560 / 729 : ℝ), 4, 3),
      ((129280 / 729 : ℝ), 4, 4), ((10480 / 243 : ℝ), 4, 5), ((-32920 / 243 : ℝ), 4, 6),
      ((11720 / 243 : ℝ), 4, 7), ((800 / 27 : ℝ), 4, 8), ((-15160 / 729 : ℝ), 4, 9),
      ((-1580 / 729 : ℝ), 4, 10), ((860 / 243 : ℝ), 4, 11), ((-40 / 729 : ℝ), 4, 12),
      ((-215 / 729 : ℝ), 4, 13), ((5 / 486 : ℝ), 4, 14), ((5 / 486 : ℝ), 4, 15), ((1024 / 243 : ℝ), 5, 0),
      ((-8704 / 243 : ℝ), 5, 1), ((10240 / 81 : ℝ), 5, 2), ((-56320 / 243 : ℝ), 5, 3),
      ((51520 / 243 : ℝ), 5, 4), ((-2912 / 81 : ℝ), 5, 5), ((-26144 / 243 : ℝ), 5, 6),
      ((20240 / 243 : ℝ), 5, 7), ((80 / 27 : ℝ), 5, 8), ((-6320 / 243 : ℝ), 5, 9),
      ((1520 / 243 : ℝ), 5, 10), ((280 / 81 : ℝ), 5, 11), ((-340 / 243 : ℝ), 5, 12),
      ((-50 / 243 : ℝ), 5, 13), ((10 / 81 : ℝ), 5, 14), ((1 / 243 : ℝ), 5, 15), ((-1 / 243 : ℝ), 5, 16)]
    (fun u => by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term, rest, weight]; ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [rmoment_zero, rmoment_1_0, rmoment_1_1, rmoment_1_10, rmoment_1_11, rmoment_1_12, rmoment_1_2, rmoment_1_3, rmoment_1_4, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9, rmoment_2_0, rmoment_2_1, rmoment_2_10, rmoment_2_11, rmoment_2_12, rmoment_2_13, rmoment_2_2, rmoment_2_3, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7, rmoment_2_8, rmoment_2_9, rmoment_3_0, rmoment_3_1, rmoment_3_10, rmoment_3_11, rmoment_3_12, rmoment_3_13, rmoment_3_14, rmoment_3_2, rmoment_3_3, rmoment_3_4, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9, rmoment_4_0, rmoment_4_1, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_14, rmoment_4_15, rmoment_4_2, rmoment_4_3, rmoment_4_4, rmoment_4_5, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9, rmoment_5_0, rmoment_5_1, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_2, rmoment_5_3, rmoment_5_4, rmoment_5_5, rmoment_5_6, rmoment_5_7, rmoment_5_8, rmoment_5_9] <;> ring

theorem chain_six : chain 6 = (-23973913987 / 1169170200 : ℝ) + (-512 / 14175 : ℝ) * zr 4 + (-1119488 / 280665 : ℝ) * zr 5 + (-15136640 / 1378377 : ℝ) * zr 6 + (320 / 9 : ℝ) * zr 7 := by
  rw [chain_list 6
    [((4096 / 531441 : ℝ), 0, 0), ((-22528 / 531441 : ℝ), 0, 1), ((4864 / 59049 : ℝ), 0, 2),
      ((-2816 / 59049 : ℝ), 0, 3), ((-880 / 19683 : ℝ), 0, 4), ((1144 / 19683 : ℝ), 0, 5),
      ((143 / 19683 : ℝ), 0, 6), ((-506 / 19683 : ℝ), 0, 7), ((-11 / 8748 : ℝ), 0, 8),
      ((55 / 8748 : ℝ), 0, 9), ((11 / 11664 : ℝ), 0, 10), ((-1 / 1458 : ℝ), 0, 11),
      ((-11 / 46656 : ℝ), 0, 12), ((-1 / 46656 : ℝ), 0, 13), ((8192 / 59049 : ℝ), 1, 0),
      ((-51200 / 59049 : ℝ), 1, 1), ((13312 / 6561 : ℝ), 1, 2), ((-109312 / 59049 : ℝ), 1, 3),
      ((-19808 / 59049 : ℝ), 1, 4), ((33032 / 19683 : ℝ), 1, 5), ((-10240 / 19683 : ℝ), 1, 6),
      ((-1358 / 2187 : ℝ), 1, 7), ((1786 / 6561 : ℝ), 1, 8), ((661 / 4374 : ℝ), 1, 9),
      ((-116 / 2187 : ℝ), 1, 10), ((-155 / 5832 : ℝ), 1, 11), ((2 / 729 : ℝ), 1, 12),
      ((1 / 432 : ℝ), 1, 13), ((1 / 3888 : ℝ), 1, 14), ((20480 / 19683 : ℝ), 2, 0),
      ((-143360 / 19683 : ℝ), 2, 1), ((43520 / 2187 : ℝ), 2, 2), ((-477440 / 19683 : ℝ), 2, 3),
      ((117200 / 19683 : ℝ), 2, 4), ((101920 / 6561 : ℝ), 2, 5), ((-243460 / 19683 : ℝ), 2, 6),
      ((-56780 / 19683 : ℝ), 2, 7), ((35245 / 6561 : ℝ), 2, 8), ((280 / 6561 : ℝ), 2, 9),
      ((-3545 / 2916 : ℝ), 2, 10), ((35 / 2916 : ℝ), 2, 11), ((455 / 2916 : ℝ), 2, 12),
      ((25 / 2916 : ℝ), 2, 13), ((-35 / 3888 : ℝ), 2, 14), ((-5 / 3888 : ℝ), 2, 15),
      ((81920 / 19683 : ℝ), 3, 0), ((-634880 / 19683 : ℝ), 3, 1), ((220160 / 2187 : ℝ), 3, 2),
      ((-997120 / 6561 : ℝ), 3, 3), ((563200 / 6561 : ℝ), 3, 4), ((117440 / 2187 : ℝ), 3, 5),
      ((-619840 / 6561 : ℝ), 3, 6), ((117520 / 6561 : ℝ), 3, 7), ((70720 / 2187 : ℝ), 3, 8),
      ((-264940 / 19683 : ℝ), 3, 9), ((-117560 / 19683 : ℝ), 3, 10), ((6970 / 2187 : ℝ), 3, 11),
      ((1630 / 2187 : ℝ), 3, 12), ((-265 / 729 : ℝ), 3, 13), ((-50 / 729 : ℝ), 3, 14),
      ((25 / 1458 : ℝ), 3, 15), ((5 / 1458 : ℝ), 3, 16), ((20480 / 2187 : ℝ), 4, 0),
      ((-174080 / 2187 : ℝ), 4, 1), ((67840 / 243 : ℝ), 4, 2), ((-1093120 / 2187 : ℝ), 4, 3),
      ((913600 / 2187 : ℝ), 4, 4), ((9920 / 729 : ℝ), 4, 5), ((-75920 / 243 : ℝ), 4, 6),
      ((129920 / 729 : ℝ), 4, 7), ((4780 / 81 : ℝ), 4, 8), ((-178180 / 2187 : ℝ), 4, 9),
      ((6760 / 2187 : ℝ), 4, 10), ((1400 / 81 : ℝ), 4, 11), ((-5530 / 2187 : ℝ), 4, 12),
      ((-4610 / 2187 : ℝ), 4, 13), ((245 / 729 : ℝ), 4, 14), ((110 / 729 : ℝ), 4, 15),
      ((-5 / 324 : ℝ), 4, 16), ((-5 / 972 : ℝ), 4, 17), ((8192 / 729 : ℝ), 5, 0),
      ((-75776 / 729 : ℝ), 5, 1), ((32768 / 81 : ℝ), 5, 2), ((-608768 / 729 : ℝ), 5, 3),
      ((657920 / 729 : ℝ), 5, 4), ((-70016 / 243 : ℝ), 5, 5), ((-311296 / 729 : ℝ), 5, 6),
      ((344992 / 729 : ℝ), 5, 7), ((-12416 / 243 : ℝ), 5, 8), ((-115600 / 729 : ℝ), 5, 9),
      ((47920 / 729 : ℝ), 5, 10), ((1840 / 81 : ℝ), 5, 11), ((-12320 / 729 : ℝ), 5, 12),
      ((-880 / 729 : ℝ), 5, 13), ((520 / 243 : ℝ), 5, 14), ((-22 / 729 : ℝ), 5, 15),
      ((-104 / 729 : ℝ), 5, 16), ((1 / 243 : ℝ), 5, 17), ((1 / 243 : ℝ), 5, 18), ((4096 / 729 : ℝ), 6, 0),
      ((-40960 / 729 : ℝ), 6, 1), ((19456 / 81 : ℝ), 6, 2), ((-136192 / 243 : ℝ), 6, 3),
      ((178432 / 243 : ℝ), 6, 4), ((-34816 / 81 : ℝ), 6, 5), ((-36160 / 243 : ℝ), 6, 6),
      ((96448 / 243 : ℝ), 6, 7), ((-14144 / 81 : ℝ), 6, 8), ((-55744 / 729 : ℝ), 6, 9),
      ((64240 / 729 : ℝ), 6, 10), ((-560 / 81 : ℝ), 6, 11), ((-4240 / 243 : ℝ), 6, 12),
      ((1120 / 243 : ℝ), 6, 13), ((140 / 81 : ℝ), 6, 14), ((-172 / 243 : ℝ), 6, 15),
      ((-20 / 243 : ℝ), 6, 16), ((4 / 81 : ℝ), 6, 17), ((1 / 729 : ℝ), 6, 18), ((-1 / 729 : ℝ), 6, 19)]
    (fun u => by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term, rest, weight]; ring)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termVal]
  norm_num [rmoment_zero, rmoment_1_0, rmoment_1_1, rmoment_1_10, rmoment_1_11, rmoment_1_12, rmoment_1_13, rmoment_1_14, rmoment_1_2, rmoment_1_3, rmoment_1_4, rmoment_1_5, rmoment_1_6, rmoment_1_7, rmoment_1_8, rmoment_1_9, rmoment_2_0, rmoment_2_1, rmoment_2_10, rmoment_2_11, rmoment_2_12, rmoment_2_13, rmoment_2_14, rmoment_2_15, rmoment_2_2, rmoment_2_3, rmoment_2_4, rmoment_2_5, rmoment_2_6, rmoment_2_7, rmoment_2_8, rmoment_2_9, rmoment_3_0, rmoment_3_1, rmoment_3_10, rmoment_3_11, rmoment_3_12, rmoment_3_13, rmoment_3_14, rmoment_3_15, rmoment_3_16, rmoment_3_2, rmoment_3_3, rmoment_3_4, rmoment_3_5, rmoment_3_6, rmoment_3_7, rmoment_3_8, rmoment_3_9, rmoment_4_0, rmoment_4_1, rmoment_4_10, rmoment_4_11, rmoment_4_12, rmoment_4_13, rmoment_4_14, rmoment_4_15, rmoment_4_16, rmoment_4_17, rmoment_4_2, rmoment_4_3, rmoment_4_4, rmoment_4_5, rmoment_4_6, rmoment_4_7, rmoment_4_8, rmoment_4_9, rmoment_5_0, rmoment_5_1, rmoment_5_10, rmoment_5_11, rmoment_5_12, rmoment_5_13, rmoment_5_14, rmoment_5_15, rmoment_5_16, rmoment_5_17, rmoment_5_18, rmoment_5_2, rmoment_5_3, rmoment_5_4, rmoment_5_5, rmoment_5_6, rmoment_5_7, rmoment_5_8, rmoment_5_9, rmoment_6_0, rmoment_6_1, rmoment_6_10, rmoment_6_11, rmoment_6_12, rmoment_6_13, rmoment_6_14, rmoment_6_15, rmoment_6_16, rmoment_6_17, rmoment_6_18, rmoment_6_19, rmoment_6_2, rmoment_6_3, rmoment_6_4, rmoment_6_5, rmoment_6_6, rmoment_6_7, rmoment_6_8, rmoment_6_9] <;> ring

/-- **`chain 2` in `π`.** -/
theorem chain_two_pi : chain 2 = -943 / 324 - 4 / 135 * π ^ 2 + 8 / 3 * zr 3 := by
  rw [chain_two, zr_two]; ring

/-- **Laporta's set 17 in `π`: `chain 3 = 151849/40824 + (32/63) ζ(3) − (2/45) π⁴`.** -/
theorem chain_three_pi : chain 3 = 151849 / 40824 + 32 / 63 * zr 3 - 2 / 45 * π ^ 4 := by
  rw [chain_three, zr_four]; ring

/-- **`ζ(6) = π⁶/945`**, from the tree's `RH.ReferenceWell.zeta_six` (the Casimir constant of the reference well). -/
theorem zr_six : zr 6 = π ^ 6 / 945 := by
  have h := zr_eq_riemannZeta (s := 6) (by norm_num)
  rw [show ((6 : ℕ) : ℂ) = 6 by norm_num, RH.ReferenceWell.zeta_six] at h
  exact_mod_cast h

/-- **`chain 4` in `π`.** -/
theorem chain_four_pi :
    chain 4 = -3689383 / 656100 - 128 / 675 * zr 3 - 21928 / 1403325 * π ^ 4 + 64 / 9 * zr 5 := by
  rw [chain_four, zr_four]; ring

/-- **`chain 5` in `π`.** -/
theorem chain_five_pi :
    chain 5 = 428632663 / 42987672 + 19672 / 1607445 * π ^ 4 + 83360 / 22113 * zr 5 - 80 / 5103 * π ^ 6 := by
  rw [chain_five, zr_four, zr_six]; ring

/-- **`chain 6` in `π`.** -/
theorem chain_six_pi :
    chain 6 = -23973913987 / 1169170200 - 256 / 637875 * π ^ 4 - 1119488 / 280665 * zr 5 -
      3027328 / 260513253 * π ^ 6 + 320 / 9 * zr 7 := by
  rw [chain_six, zr_four, zr_six]; ring

end RH.BubbleChain

end
