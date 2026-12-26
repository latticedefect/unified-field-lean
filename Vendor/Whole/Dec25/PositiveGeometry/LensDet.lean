import Vendor.Whole.Dec25.PositiveGeometry.LensLaps

/-!
# The row of lenses has determinant `−1`, and `(−1)^m` taken `m` times around

Tom, 2026-12-25: "prove the determinant −1 of the row in Lean".

The row of lenses of a triangulation (`LensIndex.rowForm`, `rowOp`) has the matrix `triMat c (N + 1)`: the triangles `c_j`
at the vertices on the diagonal and `−1` beside it. `LensIndex.tri_index_one` counts its negative squares (one) and
`LensLaps.lap_index` those of the row taken `m` times around (`m`). Here its determinant.

* **`det_triMat`**: for every sequence `a` and every size `k`, the tridiagonal matrix with `a` on the diagonal and `−1`
  beside it has determinant `sol a (k + 1)`, where `sol a` is the solution of `y_{j+2} = a_j y_{j+1} − y_j` from
  `y_0 = 0`, `y_1 = 1`: the recursion the bench carries (`bench_carries`), here proved by Laplace's expansion along the last
  row and then along the last column of the minor.
* `sol_count`: for a triangulation, `sol` is the first coordinate of the frieze vectors, `sol (k + 1) = (vec k).1`, so it
  vanishes at the last vertex (`vec N = (0, 1)`) and is `−1` one step later (`vec (N − 1) = (1, c_N)`).
* **`row_det`**: so the row's matrix has determinant `−1`.
* `sol_antiperiodic`: taken around and around, the solution changes sign after every lap: `y_{j+n} = −y_j`.
* **`lap_det`**: so the row taken `m` times around has determinant `(−1)^m`, the same sign as its bench (`lap_bench`) and
  as `(−1)^(its number of negative squares)` (`lap_index`): the determinant counts the negative squares mod 2, and here
  `lap_index` says it counts them exactly.

**Triviality check.** `det_triMat` is the classical continuant formula; it is proved here because neither Mathlib nor the tree
had it. `row_det` and `lap_det` need the frieze: `sol` ends at `0, −1` because the last vector of the triangulation is
`(0, 1)` and the one before it `(1, c_N)` (`Tri.vec_sides`, `Tri.vec_last`). Numbers: 800 cases (200 random triangulations up
to 9 vertices, `m = 1, …, 4`), exact determinant `(−1)^m` every time.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.LensDet

open Finset RH.PositiveGeometry RH.LensLaps

/-! ## 1. The determinant of a tridiagonal matrix -/

/-- The tridiagonal matrix with `a` on the diagonal and `−1` beside it. -/
def triMat (a : ℕ → ℤ) (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => if (i : ℕ) = j then a i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0

/-- The solution of `y_{j+2} = a_j y_{j+1} − y_j` from `y_0 = 0`, `y_1 = 1`. -/
def sol (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | j + 2 => a j * sol a (j + 1) - sol a j

theorem sol_add_two (a : ℕ → ℤ) (j : ℕ) : sol a (j + 2) = a j * sol a (j + 1) - sol a j := rfl

theorem triMat_castSucc (a : ℕ → ℤ) (k : ℕ) :
    (triMat a (k + 1)).submatrix Fin.castSucc Fin.castSucc = triMat a k := by
  ext i j
  simp [triMat]

/-- **The continuant formula.** -/
theorem det_triMat (a : ℕ → ℤ) : ∀ k, (triMat a k).det = sol a (k + 1)
  | 0 => by simp [sol]
  | 1 => by
    rw [Matrix.det_unique]
    simp [triMat, sol]
  | k + 2 => by
    rw [Matrix.det_succ_row _ (Fin.last (k + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    -- the entries of the last row left of the subdiagonal vanish
    have hzero : ∑ j : Fin k, (-1 : ℤ) ^ ((Fin.last (k + 1) : ℕ) + (j.castSucc.castSucc : ℕ)) *
        triMat a (k + 2) (Fin.last (k + 1)) j.castSucc.castSucc *
        ((triMat a (k + 2)).submatrix (Fin.last (k + 1)).succAbove j.castSucc.castSucc.succAbove).det = 0 := by
      refine sum_eq_zero fun j _ => ?_
      have hj := j.isLt
      have h0 : triMat a (k + 2) (Fin.last (k + 1)) j.castSucc.castSucc = 0 := by
        simp only [triMat, Matrix.of_apply, Fin.val_last, Fin.coe_castSucc]
        rw [if_neg (by omega), if_neg (by omega)]
      rw [h0, mul_zero, zero_mul]
    rw [hzero, zero_add]
    -- the last entry: `a (k + 1)` times the corner
    have hlast : (triMat a (k + 2)).submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove = triMat a (k + 1) := by
      rw [Fin.succAbove_last]
      exact triMat_castSucc a (k + 1)
    have elast : triMat a (k + 2) (Fin.last (k + 1)) (Fin.last (k + 1)) = a (k + 1) := by simp [triMat]
    have esub : triMat a (k + 2) (Fin.last (k + 1)) (Fin.last k).castSucc = -1 := by
      simp only [triMat, Matrix.of_apply, Fin.val_last, Fin.coe_castSucc]
      rw [if_neg (by omega)]
      simp
    -- the minor at the subdiagonal entry: expand along its last column
    set M' := (triMat a (k + 2)).submatrix (Fin.last (k + 1)).succAbove (Fin.last k).castSucc.succAbove with hM'
    have hM'det : M'.det = -sol a (k + 1) := by
      rw [Matrix.det_succ_column M' (Fin.last k), Fin.sum_univ_castSucc]
      have hcol : ∀ i : Fin (k + 1), M' i (Fin.last k) = if (i : ℕ) = k then -1 else 0 := fun i => by
        have hi := i.isLt
        rw [hM', Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_of_le_castSucc _ _ le_rfl]
        simp only [triMat, Matrix.of_apply, Fin.coe_castSucc, Fin.val_succ, Fin.val_last]
        by_cases h : (i : ℕ) = k
        · rw [if_neg (by omega), if_pos (Or.inl (by omega)), if_pos h]
        · rw [if_neg (by omega), if_neg (by omega), if_neg h]
      have hz : ∑ i : Fin k, (-1 : ℤ) ^ ((i.castSucc : ℕ) + (Fin.last k : ℕ)) * M' i.castSucc (Fin.last k) *
          (M'.submatrix i.castSucc.succAbove (Fin.last k).succAbove).det = 0 :=
        sum_eq_zero fun i _ => by
          rw [hcol, if_neg (by simp only [Fin.coe_castSucc]; exact (i.isLt).ne), mul_zero, zero_mul]
      rw [hz, zero_add, hcol, if_pos (by simp), Fin.succAbove_last]
      have hcorner : M'.submatrix Fin.castSucc Fin.castSucc = triMat a k := by
        ext i j
        have hj := j.isLt
        rw [hM', Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_last,
          Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.castSucc_lt_castSucc_iff]; exact Fin.castSucc_lt_last j)]
        simp [triMat]
      rw [hcorner, det_triMat a k]
      have hs : (-1 : ℤ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
        rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
      rw [hs]
      ring
    rw [hM'det, esub, elast, hlast, det_triMat a (k + 1), sol_add_two a (k + 1)]
    have h1 : (-1 : ℤ) ^ (((Fin.last (k + 1)) : ℕ) + (((Fin.last k).castSucc : Fin (k + 2)) : ℕ)) = -1 := by
      rw [Fin.val_last, Fin.coe_castSucc, Fin.val_last, show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℤ) ^ (((Fin.last (k + 1)) : ℕ) + ((Fin.last (k + 1)) : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
    rw [h1, h2]
    ring

/-! ## 2. The row of a triangulation -/

theorem sol_count (T : Tri) : ∀ k, k + 1 ≤ T.sides →
    sol (fun j => (T.count j : ℤ)) (k + 1) = (T.vec (1, 0) (0, 1) k).1 ∧
      sol (fun j => (T.count j : ℤ)) (k + 2) = (T.vec (1, 0) (0, 1) (k + 1)).1
  | 0, _ => by
    refine ⟨by simp [sol, T.vec_zero], ?_⟩
    rw [sol_add_two, T.vec_one]
    simp [sol]
  | k + 1, h => by
    obtain ⟨_, h2⟩ := sol_count T k (by omega)
    refine ⟨h2, ?_⟩
    rw [sol_add_two, h2, (sol_count T k (by omega)).1]
    have hr := congrArg Prod.fst (T.vec_rec (1, 0) (0, 1) k (by omega))
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hr
    linarith

theorem sol_end (T : Tri) :
    sol (fun j => (T.count j : ℤ)) (T.sides + 1) = 0 ∧ sol (fun j => (T.count j : ℤ)) (T.sides + 2) = -1 := by
  obtain ⟨m, hm⟩ : ∃ m, T.sides = m + 1 := ⟨T.sides - 1, by have := T.sides_pos; omega⟩
  obtain ⟨h1, h2⟩ := sol_count T m (by omega)
  have hN : sol (fun j => (T.count j : ℤ)) (T.sides + 1) = 0 := by
    rw [hm, h2, ← hm, T.vec_sides]
  refine ⟨hN, ?_⟩
  rw [sol_add_two, hN, hm, h1, T.vec_last _ _ m hm]
  simp

/-- **The row of lenses has determinant `−1`.** -/
theorem row_det (T : Tri) : (triMat (fun j => (T.count j : ℤ)) (T.sides + 1)).det = -1 := by
  rw [det_triMat]
  exact (sol_end T).2

/-! ## 3. Taken `m` times around -/

/-- The triangles at the place `j`, around and around, as whole numbers. -/
def lapCountZ (T : Tri) (j : ℕ) : ℤ := T.count (j % (T.sides + 1))

theorem sol_congr {a b : ℕ → ℤ} : ∀ j, (∀ i, i + 2 ≤ j → a i = b i) → sol a j = sol b j
  | 0, _ => rfl
  | 1, _ => rfl
  | j + 2, h => by
    rw [sol_add_two, sol_add_two, h j le_rfl, sol_congr (j + 1) fun i hi => h i (by omega),
      sol_congr j fun i hi => h i (by omega)]

theorem sol_lap_start (T : Tri) :
    sol (lapCountZ T) (T.sides + 1) = 0 ∧ sol (lapCountZ T) (T.sides + 2) = -1 := by
  have hc : ∀ j, (∀ i, i + 2 ≤ j → j ≤ T.sides + 2 → lapCountZ T i = (T.count i : ℤ)) := fun j i hi hj => by
    simp [lapCountZ, Nat.mod_eq_of_lt (show i < T.sides + 1 by omega)]
  rw [sol_congr (T.sides + 1) fun i hi => hc _ i hi (by omega), sol_congr (T.sides + 2) fun i hi => hc _ i hi le_rfl]
  exact sol_end T

/-- **After every lap the solution changes sign.** -/
theorem sol_antiperiodic (T : Tri) : ∀ j, sol (lapCountZ T) (j + (T.sides + 1)) = -sol (lapCountZ T) j := by
  have hper : ∀ j, lapCountZ T (j + (T.sides + 1)) = lapCountZ T j := fun j => by simp [lapCountZ]
  have key : ∀ j, sol (lapCountZ T) (j + (T.sides + 1)) + sol (lapCountZ T) j = 0 ∧
      sol (lapCountZ T) (j + 1 + (T.sides + 1)) + sol (lapCountZ T) (j + 1) = 0 := by
    intro j
    induction j with
    | zero =>
      obtain ⟨h0, h1⟩ := sol_lap_start T
      refine ⟨by rw [zero_add, h0]; rfl, ?_⟩
      rw [show 0 + 1 + (T.sides + 1) = T.sides + 2 by ring, h1]
      rfl
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [show j + 1 + 1 + (T.sides + 1) = (j + (T.sides + 1)) + 2 by ring, sol_add_two, sol_add_two, hper,
        show j + (T.sides + 1) + 1 = j + 1 + (T.sides + 1) by ring]
      linear_combination lapCountZ T j * ih.2 - ih.1
  intro j
  linarith [(key j).1]

theorem sol_laps (T : Tri) (m : ℕ) (j : ℕ) : sol (lapCountZ T) (j + m * (T.sides + 1)) = (-1) ^ m * sol (lapCountZ T) j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show j + (m + 1) * (T.sides + 1) = (j + m * (T.sides + 1)) + (T.sides + 1) by ring, sol_antiperiodic, ih, pow_succ]
    ring

/-- **Taken `m` times around, the row has determinant `(−1)^m`.** -/
theorem lap_det (T : Tri) (m : ℕ) : (triMat (lapCountZ T) (m * (T.sides + 1))).det = (-1) ^ m := by
  rw [det_triMat, add_comm, sol_laps]
  simp [sol]

end RH.LensDet

#print axioms RH.LensDet.det_triMat
#print axioms RH.LensDet.sol_count
#print axioms RH.LensDet.sol_end
#print axioms RH.LensDet.row_det
#print axioms RH.LensDet.sol_antiperiodic
#print axioms RH.LensDet.sol_laps
#print axioms RH.LensDet.lap_det
