import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Three five-by-five determinants for `Pentagon.lean`

Computed here, with only the determinant's imports, so that Laplace expansion runs with Mathlib's own instances; the tree's
`Classical.decEq` instance stops `Matrix.det_succ_row_zero` from firing in `Pentagon.lean`, which carries them over with
`RH.OpenEnd.Pentagon.det_inst`.

* `rimDet`: `det(x − rim ε) = x⁵ − 5x³ + 5x − 2ε` when `ε² = 1` (in general `x⁵ − (4 + ε²)x³ + (3 + 2ε²)x − 2ε`).
* `pDet`: the photon and the two golden planes of the pentagon have determinant `−5`.
* `lapDet`: the pentagon's Laplacian `2 − rim 1` has `det(x − L) = x (x² − 5x + 5)²`.
-/

set_option autoImplicit false

namespace RH.OpenEnd.PentagonDet

/-- **The ring of five with seam `ε = ±1`**: `det(x − rim ε) = x⁵ − 5x³ + 5x − 2ε`. -/
theorem rimDet {R : Type*} [CommRing R] (ε x : R) (hε : ε ^ 2 = 1) :
    (!![x, -1, 0, 0, -ε; -1, x, -1, 0, 0; 0, -1, x, -1, 0; 0, 0, -1, x, -1; -ε, 0, 0, -1, x] :
      Matrix (Fin 5) (Fin 5) R).det = x ^ 5 - 5 * x ^ 3 + 5 * x - 2 * ε := by
  simp +decide [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination (2 * x - x ^ 3) * hε

/-- **The photon and two golden planes span**: the determinant is `−5`. -/
theorem pDet {R : Type*} [CommRing R] :
    (!![1, 0, 0, -1, 0; 1, 1, 0, 0, 0; 1, 0, -1, 1, 0; 1, 0, 1, 0, -1; 1, -1, 0, 0, 1] :
      Matrix (Fin 5) (Fin 5) R).det = -5 := by
  simp +decide [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **The pentagon's Laplacian** `2 − rim 1`: `det(x − L) = x (x² − 5x + 5)²`. -/
theorem lapDet {R : Type*} [CommRing R] (x : R) :
    (!![x - 2, 1, 0, 0, 1; 1, x - 2, 1, 0, 0; 0, 1, x - 2, 1, 0; 0, 0, 1, x - 2, 1; 1, 0, 0, 1, x - 2] :
      Matrix (Fin 5) (Fin 5) R).det = x * (x ^ 2 - 5 * x + 5) ^ 2 := by
  simp +decide [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end RH.OpenEnd.PentagonDet
