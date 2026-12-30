import Vendor.Whole.Dec30.WaveSystem.TrackK1.Edges

/-!
# Wave system, Track K1, module 6: the edge signs are Koster and Slater's thresholds

## Hits used

* `Dec14/TreeTrapping/TreeTrapping.lean`: **`bound_state_iff_green`** (a point defect `V` on the tree binds at `E` iff
  `V G(E) = 1`, `G` the root Green function), `threshold_eq_inv_green` (the threshold is `1/G(2√q)`). Here the defect is the
  lead's self-energy `V(E) = tz(E) − 1` at the opened cell, and `G` the closed network's Green function at that cell.
* `OpenEnd/Resonances167.lean`: **`open_green`** (`det(N + sP_c) = det N · (1 + s (N⁻¹)_{cc})`), `Pc`.
* Module 3: **`det_open_spectral`**; module 4: `BR`, `P`, `Q`, `Q_mul_P`, `B_diag`, `spec`, `wt`; module 5b:
  **`above_none_z`**, **`above_exists_z`**, **`below_none_z`**, **`below_exists_z`**, `eval_edge_pos`, `eval_edge_neg`.

## This module

`Nr F u = (1 + qu²) − uB` (the closed network's resolvent matrix in the Ihara variable).
* **`f_eq_det`**: the real opened determinant is `det(Nr + sP_c)`; **`det_Nr`**: `det Nr = Π_i Q_i(u)`.
* **`det_Nr_edge_pos`**, **`det_Nr_edge_neg`**: at the band edges `u = ±1/√q`, if `Nr` is invertible, `det Nr(1/√q) < 0` (the
  vacuum's factor is the only negative one) and `det Nr(−1/√q) > 0`.
* **`above_none_ks`**, **`above_exists_ks`**: no bound state between the band and the vacuum iff (resp. one if)
  `1 + s(1/√q) G₊ > 0` (`< 0`), `G₊ = (Nr(1/√q)⁻¹)_{cc}`. **`below_none_ks`**, **`below_exists_ks`**: the same below the band
  with `G₋ = (Nr(−1/√q)⁻¹)_{cc}`.

Since `Nr(±1/√q) = (2√q ∓ B)/√q` and `s(±1/√q) = ±1/√q − 1`, the two conditions read `(√q − 1)·((2√q − B)⁻¹)_{cc} < 1` and
`(√q + 1)·((2√q + B)⁻¹)_{cc} < 1`: `V(±2√q)·G(±2√q) < 1` with `V(2√q) = √q − 1`, `V(−2√q) = −(√q + 1)`, `G(E) = ((E − B)⁻¹)_{cc}`,
which is TreeTrapping's threshold for the defect the lead puts on the cell. Sage: the count `1 + [(√q + 1)G₋ > 1] + [(√q − 1)G₊ > 1]`
agrees with the number of zeros of `Pz` in the disc on all 168 opened cells tested.

What it teaches: opening a cell is a Koster–Slater defect whose strength is the lead's own self-energy, so the bound states of
the open network are the tree's trapping theory applied to the closed network's spectral measure at that cell.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Matrix Finset Polynomial Complex RH.OpenEnd.Resonances

/-- A cusp mode's Ihara factor is nonnegative on the circle `qu² = 1` and inside. -/
theorem Q_nonneg {q l x : ℝ} (hq : 0 < q) (hl : l ^ 2 ≤ 4 * q) : 0 ≤ Qk q l x := by
  have h1 : (2 * q * x - l) ^ 2 + (4 * q - l ^ 2) = 4 * q * Qk q l x := by unfold Qk; ring
  nlinarith [sq_nonneg (2 * q * x - l)]

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) (hq : 2 ≤ F.q)
  (c : ι)

/-- The closed network's matrix `(1 + qu²) − uB`. -/
def Nr (u : ℝ) : Matrix ι ι ℝ := (1 + (F.q : ℝ) * u ^ 2) • (1 : Matrix ι ι ℝ) - u • BR F

/-- **The real opened determinant is `det(Nr + sP_c)`.** -/
theorem f_eq_det (u : ℝ) : (cellData F hR hq c).f u = (Nr F u + (u - (F.q : ℝ) * u ^ 2) • Pc c).det :=
  (det_open_spectral (Q_mul_P F) (B_diag F) c (F.q : ℝ) u).symm

theorem det_Nr (u : ℝ) : (Nr F u).det = ∏ i, Qk (F.q : ℝ) (spec F i) u := by
  have hPQ : P F * Q F = 1 := mul_eq_one_comm.1 (Q_mul_P F)
  have hdg : diagonal (fun i => Qk (F.q : ℝ) (spec F i) u) =
      (1 + (F.q : ℝ) * u ^ 2) • (1 : Matrix ι ι ℝ) - u • diagonal (spec F) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Qk]; ring
    · simp [h]
  have hN : Nr F u = P F * diagonal (fun i => Qk (F.q : ℝ) (spec F i) u) * Q F := by
    rw [Nr, hdg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ, Matrix.mul_smul,
      Matrix.smul_mul, ← B_diag]
  have hdetQP : (Q F).det * (P F).det = 1 := by rw [← det_mul, Q_mul_P, det_one]
  rw [hN, det_mul, det_mul, det_diagonal]
  linear_combination (∏ i, Qk (F.q : ℝ) (spec F i) u) * hdetQP

theorem f_green {u : ℝ} (hdet : (Nr F u).det ≠ 0) :
    (cellData F hR hq c).f u = (Nr F u).det * (1 + (u - (F.q : ℝ) * u ^ 2) * (Nr F u)⁻¹ c c) := by
  rw [f_eq_det, open_green _ c _ hdet]

include hR hq in
theorem prod_erase_pos {u : ℝ} (hdet : (Nr F u).det ≠ 0) :
    0 < ∏ i ∈ univ.erase (vac F c), Qk (F.q : ℝ) (spec F i) u := by
  have hpos := (cellData F hR hq c).q_pos
  have hne : ∏ i ∈ univ.erase (vac F c), Qk (F.q : ℝ) (spec F i) u ≠ 0 := by
    intro h0
    apply hdet
    rw [det_Nr, ← mul_prod_erase univ _ (mem_univ (vac F c)), h0, mul_zero]
  exact lt_of_le_of_ne (prod_nonneg fun i hi => Q_nonneg hpos ((cellData F hR hq c).ram i (mem_erase.1 hi).1))
    (Ne.symm hne)

include hR hq c in
theorem det_Nr_edge_neg (hdet : (Nr F (1 / √(F.q : ℝ))).det ≠ 0) : (Nr F (1 / √(F.q : ℝ))).det < 0 := by
  have h1 : (1 : ℝ) < √(F.q : ℝ) := (cellData F hR hq c).one_lt_sqrt
  have hs : 0 < √(F.q : ℝ) := by linarith
  rw [det_Nr, ← mul_prod_erase univ _ (mem_univ (vac F c)), spec_vac, Qk_vac]
  refine mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ?_ ?_) (prod_erase_pos F hR hq c hdet)
  · rw [sub_pos, div_lt_one hs]; exact h1
  · have := (cellData F hR hq c).q_mul_edge
    rw [cd_q] at this
    rw [this]; linarith

include hR hq c in
theorem det_Nr_edge_pos (hdet : (Nr F (-(1 / √(F.q : ℝ)))).det ≠ 0) : 0 < (Nr F (-(1 / √(F.q : ℝ)))).det := by
  have h1 : (1 : ℝ) < √(F.q : ℝ) := (cellData F hR hq c).one_lt_sqrt
  have hs : 0 < 1 / √(F.q : ℝ) := by have : 0 < √(F.q : ℝ) := by linarith
                                     positivity
  have hq0 : (0 : ℝ) < F.q := (cellData F hR hq c).q_pos
  rw [det_Nr, ← mul_prod_erase univ _ (mem_univ (vac F c)), spec_vac, Qk_vac]
  exact mul_pos (mul_pos (by linarith) (by nlinarith)) (prod_erase_pos F hR hq c hdet)

include hR hq in
/-- **Koster–Slater above the band**: no bound state between the band and the vacuum when `1 + s G₊ > 0`. -/
theorem above_none_ks (hdet : (Nr F (1 / √(F.q : ℝ))).det ≠ 0)
    (hG : 0 < 1 + (1 / √(F.q : ℝ) - (F.q : ℝ) * (1 / √(F.q : ℝ)) ^ 2) * (Nr F (1 / √(F.q : ℝ)))⁻¹ c c) :
    ¬ ∃ x : ℝ, 1 / √(F.q : ℝ) < x ∧ x < 1 ∧ eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  refine above_none_z F hR hq c ?_
  rw [eval_edge_pos F hR hq, cd_q, f_green F hR hq c hdet]
  exact mul_neg_of_neg_of_pos (det_Nr_edge_neg F hR hq c hdet) hG

include hR hq in
/-- **Koster–Slater above the band**: one bound state between the band and the vacuum when `1 + s G₊ < 0`. -/
theorem above_exists_ks (hdet : (Nr F (1 / √(F.q : ℝ))).det ≠ 0)
    (hG : 1 + (1 / √(F.q : ℝ) - (F.q : ℝ) * (1 / √(F.q : ℝ)) ^ 2) * (Nr F (1 / √(F.q : ℝ)))⁻¹ c c < 0) :
    ∃ x : ℝ, 1 / √(F.q : ℝ) < x ∧ x < 1 ∧ eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  refine above_exists_z F hR hq c ?_
  rw [eval_edge_pos F hR hq, cd_q, f_green F hR hq c hdet]
  exact mul_pos_of_neg_of_neg (det_Nr_edge_neg F hR hq c hdet) hG

include hR hq in
/-- **Koster–Slater below the band**: no bound state below the band when `1 + s G₋ > 0`. -/
theorem below_none_ks (hdet : (Nr F (-(1 / √(F.q : ℝ)))).det ≠ 0)
    (hG : 0 < 1 + (-(1 / √(F.q : ℝ)) - (F.q : ℝ) * (-(1 / √(F.q : ℝ))) ^ 2) * (Nr F (-(1 / √(F.q : ℝ))))⁻¹ c c) :
    ¬ ∃ x : ℝ, -1 < x ∧ x < 0 ∧ eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  refine below_none_z F hR hq c ?_
  rw [eval_edge_neg F hR hq, cd_q, f_green F hR hq c hdet]
  exact mul_pos (det_Nr_edge_pos F hR hq c hdet) hG

include hR hq in
/-- **Koster–Slater below the band**: one bound state below the band when `1 + s G₋ < 0`. -/
theorem below_exists_ks (hdet : (Nr F (-(1 / √(F.q : ℝ)))).det ≠ 0)
    (hG : 1 + (-(1 / √(F.q : ℝ)) - (F.q : ℝ) * (-(1 / √(F.q : ℝ))) ^ 2) * (Nr F (-(1 / √(F.q : ℝ))))⁻¹ c c < 0) :
    ∃ x : ℝ, -1 < x ∧ x < 0 ∧ eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  refine below_exists_z F hR hq c ?_
  rw [eval_edge_neg F hR hq, cd_q, f_green F hR hq c hdet]
  exact mul_neg_of_pos_of_neg (det_Nr_edge_pos F hR hq c hdet) hG

end Family

end RH.WaveSystem.TrackK1
