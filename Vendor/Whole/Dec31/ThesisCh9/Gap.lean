import Mathlib
import Vendor.Whole.Dec30.ThesisCh9.Joint
import Vendor.Whole.Dec30.ThesisCh9.GapFloor
import Vendor.Whole.Dec30.ThesisCh9.Tiling
import Vendor.Whole.Nov17.YmGapNewer.Ramanujan167a
import Theorems.Thm_YangMills_level167_two_ramanujan
import Theorems.Thm_YangMills_level167_three_ramanujan
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins2
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 9 (September text) §9.1: the gap `(√q − 1)²`, the four condensates at 167, the weak and gravity places

Work list `dag/plans/2026-12-31_thesis_ch9_lean_todo.md`, §9.1. Tom's statements (`Framework/YangMills/MassGapDeligne.lean`,
`MassGapPositivityInteger.lean`, `Riemann/ComposedProof.four_condensates_gapped`) under his names, grounded in the tree.

**The join.** The chapter's gap is Deligne's bound on the cusp values of the `q`-isogeny step. In the tree that bound is proved
at level 167 for `q = 2, 3, 5, 7` by sum-of-squares certificates (`YangMills.level167_two_ramanujan`,
`level167_three_ramanujan`, `YangMills.Ramanujan167.level167q5_ramanujan`, `level167q7_ramanujan`), and every cusp value of
a Ramanujan family is at most `2√q` (`RH.ThesisCh9.val_le`). So `four_condensates_gapped` is a theorem about the tree's
four level-167 families, not an integer identity: every cusp value `λ` of `T_q(167)` has `(q + 1) − λ ≥ (√q − 1)²`. Along
the tower at every prime the same floor holds and is the greatest lower bound (`RH.ThesisCh9.tower_gap`), which is the
chapter's "vertical-tower continuum limit" of §9.1.3.

**The weak place `q = 5`.** `Δ(5) = (√5 − 1)² = 4/φ²` (`gap_five_golden`) since `√5 − 1 = 2/φ`. On the golden plane `T₅ = −1`
(`t5_golden`): the two golden eigenvalues meet at the integer `−1`, the chapter's "collapse". `5` ramifies in `ℚ(√5)`:
`X² + X − 1 ≡ (X − 2)²` mod 5 (`ramified_five`), and `2, 3, 7` are inert (`inert_two_three_seven`), `11` splits
(`split_eleven`). The chapter's reason for the collapse ("ramification forces `a₅ ∈ ℤ`") is not a theorem: ramification of `p`
in the Hecke field does not force `a_p` rational in general; here `a₅ = −1` is read off the tree's matrix.

**Gravity `q = 7`.** On the golden plane `T₇ = −2 + T₂` (`t7_golden`), so its golden eigenvalues are `λ − 2` and solve
`x² + 5x + 5 = 0` (`gravity_orbit_a`): shifted by `−2`, still in `ℚ(√5)` (the chapter writes "by `−q = −2`"; the shift is `−2`,
not `−q`). Its discriminant is `25 − 28 = −3` (the tree's `RH.ThesisCh5.HeckeTable.hashimoto_table`).

**Why things are.** `(q + 1) − 2√q = (√q − 1)²`: the photon's value `q + 1` is the arithmetic mean of `q` and `1`, Deligne's
ceiling `2√q` twice their geometric mean, and the gap is their difference, positive for `q ≠ 1`. The floor grows with `q`
(`gap_strict_mono`), which is the chapter's ordering of the four condensates. At `q = 11`, `(q + 1)² = 144 = NB₆`
(`gap_square_eleven`).

**Triviality check.** `four_condensates_gapped` uses the four certificates; `gap_strict_mono` is for all real `q ≥ 1`; the
mod-`p` facts are kernel checks over `ZMod p`.
-/

set_option autoImplicit false

attribute [local instance 2000] Int.decLt Int.decLe Int.decEq

namespace RH.Thesis.Framework.YangMills

open Real Matrix

/-- **`(q + 1) − 2√q = (√q − 1)²`** (Tom's `massGap_eq`; the tree's `RH.ThesisCh9.floor_eq`). -/
theorem massGap_eq {q : ℝ} (hq : 0 ≤ q) : (q + 1) - 2 * √q = (√q - 1) ^ 2 := (RH.ThesisCh9.floor_eq hq).symm

/-- **`Δ(q) > 0` for `q > 1`** (Tom's `massGap_pos`). -/
theorem massGap_pos {q : ℝ} (hq : 1 < q) : 0 < (q + 1) - 2 * √q := by
  rw [massGap_eq (by linarith)]
  have : 1 < √q := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hq
  positivity

/-- **The integer form** (Tom's `mass_gap_positive_at_q*`, for every `q`): `(q + 1)² − 4q = (q − 1)²`, so `(q + 1)² > 4q`
for `q ≥ 2`. -/
theorem mass_gap_integer (q : ℤ) : (q + 1) ^ 2 - 4 * q = (q - 1) ^ 2 := by ring

theorem mass_gap_positive {q : ℕ} (hq : 2 ≤ q) : 4 * q < (q + 1) ^ 2 := by nlinarith

/-- **The floor grows with `q`**: `(√q − 1)²` is strictly increasing on `q ≥ 1`. -/
theorem gap_strict_mono {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) : (√q - 1) ^ 2 < (√r - 1) ^ 2 := by
  have h1 : 1 ≤ √q := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hq
  have h2 : √q < √r := Real.sqrt_lt_sqrt (by linarith) hqr
  nlinarith

/-- The four floors in order: EM < strong < weak < gravity. -/
theorem four_floors_ordered :
    (√2 - 1) ^ 2 < (√3 - 1) ^ 2 ∧ (√3 - 1) ^ 2 < (√5 - 1) ^ 2 ∧ (√5 - 1) ^ 2 < (√7 - 1) ^ 2 :=
  ⟨gap_strict_mono (by norm_num) (by norm_num), gap_strict_mono (by norm_num) (by norm_num),
    gap_strict_mono (by norm_num) (by norm_num)⟩

/-- The gap of one Ramanujan family: every cusp value `λ` has `(q + 1) − λ ≥ (√q − 1)²`. -/
theorem gap_of_ramanujan {ι : Type*} [Fintype ι] (F : _root_.YangMills.HalfStepFamily ι) (hR : F.Ramanujan) {l : ℝ}
    (hl : l ∈ (RH.PastExtremal.brandtStep F).vals) : (√(F.q : ℝ) - 1) ^ 2 ≤ ((F.q : ℝ) + 1) - l := by
  have := RH.ThesisCh9.val_le F hR hl
  rw [← massGap_eq (by positivity)]
  linarith

/-- **The four condensates are gapped** (Tom's `four_condensates_gapped`): at level 167, for `q = 2, 3, 5, 7`, every cusp
value of the tree's `q`-step has gap at least `(√q − 1)²`. -/
theorem four_condensates_gapped :
    (∀ l ∈ (RH.PastExtremal.brandtStep _root_.YangMills.level167_two).vals, (√2 - 1) ^ 2 ≤ (2 + 1) - l) ∧
      (∀ l ∈ (RH.PastExtremal.brandtStep _root_.YangMills.level167_three).vals, (√3 - 1) ^ 2 ≤ (3 + 1) - l) ∧
      (∀ l ∈ (RH.PastExtremal.brandtStep _root_.YangMills.Ramanujan167.level167q5).vals, (√5 - 1) ^ 2 ≤ (5 + 1) - l) ∧
      (∀ l ∈ (RH.PastExtremal.brandtStep _root_.YangMills.Ramanujan167.level167q7).vals, (√7 - 1) ^ 2 ≤ (7 + 1) - l) := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · have h := gap_of_ramanujan _ _root_.YangMills.level167_two_ramanujan hl
    have hq : (_root_.YangMills.level167_two.q : ℝ) = 2 := by norm_num [_root_.YangMills.level167_two]
    rwa [hq] at h
  · have h := gap_of_ramanujan _ _root_.YangMills.level167_three_ramanujan hl
    have hq : (_root_.YangMills.level167_three.q : ℝ) = 3 := by norm_num [_root_.YangMills.level167_three]
    rwa [hq] at h
  · have h := gap_of_ramanujan _ _root_.YangMills.Ramanujan167.level167q5_ramanujan hl
    have hq : (_root_.YangMills.Ramanujan167.level167q5.q : ℝ) = 5 := by
      norm_num [_root_.YangMills.Ramanujan167.level167q5]
    rwa [hq] at h
  · have h := gap_of_ramanujan _ _root_.YangMills.Ramanujan167.level167q7_ramanujan hl
    have hq : (_root_.YangMills.Ramanujan167.level167q7.q : ℝ) = 7 := by
      norm_num [_root_.YangMills.Ramanujan167.level167q7]
    rwa [hq] at h

/-- **The photon's value `q + 1`** at `q = 2, 3, 5, 7`: every row of the tree's `B_q(167)` sums to `3, 4, 6, 8` (Tom's
`condensate_perron_eigenvalues`, there `2 + 1 = 3` by `sage`). -/
theorem condensate_perron_eigenvalues :
    RH.Thesis.Framework.Brandt.B167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 3) ∧
      RH.Thesis.Framework.Brandt.B3_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 4) ∧
      RH.Thesis.Framework.Brandt.B5_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 6) ∧
      RH.Thesis.Framework.Brandt.B7_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 8) := by
  refine ⟨?_, ?_, RH.Thesis.Framework.Brandt.b5_167_six_regular, RH.Thesis.Framework.Brandt.b7_167_eight_regular⟩ <;>
    decide +kernel

/-- At the matter prime `q = 11`, `(q + 1)² = 144 = NB₆(B₂(167))`. -/
theorem gap_square_eleven : ((11 + 1) ^ 2 : ℤ) = RH.Thesis.Framework.Constants.NB₆ := by
  rw [RH.Thesis.Framework.Constants.NB₆_eq]; norm_num

/-! ## The weak place -/

open goldenRatio in
/-- `√5 − 1 = 2/φ`. -/
theorem sqrt5_sub_one : √5 - 1 = 2 / φ := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have e : φ = (1 + √5) / 2 := rfl
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [eq_div_iff hφ, e]
  nlinarith

open goldenRatio in
/-- **`Δ(5) = (√5 − 1)² = 4/φ²`**, the Brandt trace `σ₁ = 4` over `φ²`. -/
theorem gap_five_golden : (5 + 1) - 2 * √5 = 4 / φ ^ 2 := by
  rw [massGap_eq (by norm_num), sqrt5_sub_one, div_pow]; norm_num

open goldenRatio in
/-- `√5 = 2φ − 1`. -/
theorem sqrt5_eq : √5 = 2 * φ - 1 := by
  have e : φ = (1 + √5) / 2 := rfl
  rw [e]; ring

open RH.ThesisCh4.HeckeLadder in
/-- **`T₅ = −1` on the golden plane**: both golden eigenvalues of `T₅(167)` are the integer `−1`. -/
theorem t5_golden : OnGolden RH.Thesis.Framework.Brandt.B5_167 (-1) 0 := by decide +kernel

open RH.ThesisCh4.HeckeLadder in
/-- **`T₇ = −2 + T₂` on the golden plane.** -/
theorem t7_golden : OnGolden RH.Thesis.Framework.Brandt.B7_167 (-2) 1 := by decide +kernel

/-- The golden eigenvalues of `T₇` solve `x² + 5x + 5 = 0`. -/
theorem gravity_orbit_a {l : ℝ} (hl : l ^ 2 + l - 1 = 0) : (l - 2) ^ 2 + 5 * (l - 2) + 5 = 0 := by
  linear_combination hl

/-- **`5` ramifies in `ℚ(√5)`**: `X² + X − 1 = (X − 2)²` over `𝔽₅`; its discriminant is `1 + 4 = 5`. -/
theorem ramified_five : (∀ x : ZMod 5, x ^ 2 + x - 1 = (x - 2) ^ 2) ∧ (1 : ℤ) ^ 2 + 4 * 1 = 5 := by
  refine ⟨?_, by norm_num⟩; decide

/-- **`2, 3, 7` are inert in `ℚ(√5)`**: `X² + X − 1` has no root mod 2, 3, 7 (the chapter's "7 inert, the first inert prime
after 2 and 3"). -/
theorem inert_two_three_seven :
    (∀ x : ZMod 2, x ^ 2 + x - 1 ≠ 0) ∧ (∀ x : ZMod 3, x ^ 2 + x - 1 ≠ 0) ∧ (∀ x : ZMod 7, x ^ 2 + x - 1 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `11` splits: `3² + 3 − 1 = 11`. -/
theorem split_eleven : (3 : ZMod 11) ^ 2 + 3 - 1 = 0 := by decide

/-! ## Chebyshev values `2cos(π/n)` -/

open goldenRatio in
/-- `2cos(π/5) = φ`, `2cos(π/4) = √2`, `2cos(π/6) = √3`. -/
theorem chebyshev_values : 2 * cos (π / 5) = φ ∧ 2 * cos (π / 4) = √2 ∧ 2 * cos (π / 6) = √3 := by
  refine ⟨?_, ?_, ?_⟩
  · have e : φ = (1 + √5) / 2 := rfl
    rw [Real.cos_pi_div_five, e]; ring
  · rw [Real.cos_pi_div_four]; ring
  · rw [Real.cos_pi_div_six]; ring

/-- **The tiling pair and the non-tiling pair** (the tree's `RH.ThesisCh9.chord_sq_int_iff`): `4cos²(π/n)` is an integer at
`n = 4, 6` and not at `n = 5, 7`. -/
theorem tiling_pairs :
    (∃ k : ℤ, 4 * cos (π / (4 : ℕ)) ^ 2 = k) ∧ (∃ k : ℤ, 4 * cos (π / (6 : ℕ)) ^ 2 = k) ∧
      ¬ (∃ k : ℤ, 4 * cos (π / (5 : ℕ)) ^ 2 = k) ∧ ¬ (∃ k : ℤ, 4 * cos (π / (7 : ℕ)) ^ 2 = k) := by
  refine ⟨(RH.ThesisCh9.chord_sq_int_iff (by norm_num)).2 (by norm_num),
    (RH.ThesisCh9.chord_sq_int_iff (by norm_num)).2 (by norm_num), fun h => ?_, fun h => ?_⟩
  · have := (RH.ThesisCh9.chord_sq_int_iff (by norm_num)).1 h; omega
  · have := (RH.ThesisCh9.chord_sq_int_iff (by norm_num)).1 h; omega

/-! ## The cascade orbit subtraction -/

/-- **The nine inter-rung subtractions** photon label `(S + 1)²` minus ISCO root `2S' + 1` over `S, S' ∈ {3, 7, 11}`:
`9, 1, −7, 57, 49, 41, 137, 129, 121`. Exactly one is negative, `16 − 23 = −7`. (The chapter lists seven positive values and
leaves out `144 − 23 = 121`.) -/
theorem orbit_subtractions :
    ([3, 7, 11].flatMap fun S : ℤ => [3, 7, 11].map fun S' : ℤ => (S + 1) ^ 2 - (2 * S' + 1)) =
        [9, 1, -7, 57, 49, 41, 137, 129, 121] ∧
      (([3, 7, 11].flatMap fun S : ℤ => [3, 7, 11].map fun S' : ℤ => (S + 1) ^ 2 - (2 * S' + 1)).filter (· < 0)) = [-7] := by
  decide

end RH.Thesis.Framework.YangMills
