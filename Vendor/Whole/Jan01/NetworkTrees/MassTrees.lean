import Vendor.Whole.Jan01.NetworkTrees.MatrixTree
import Vendor.Whole.Dec14.ShtukaMassLaw.ShtukaMassLaw

/-!
# The trees are the mass: Kirchhoff's count joined to the tree's mass law

For a network `B` with constant row sums `N`, `Σ_j treeCount B j` is the cusp determinant `Tr adj(N·I − B)` of
`RH.ShtukaMassLaw` (`sum_treeCount_eq_cuspDet`), so the tree's mass laws are statements about spanning trees:

* **`trees_eq_const_mul`** (the Markov chain tree theorem): if `B` is in detailed balance with an integral weight `m` of
  gcd 1, the trees toward `j` are `c · m_j` for one integer `c`: the trees are the stationary law of the walk.
* **`mass_dvd_trees`**: `Σ_j m_j` divides the number of rooted spanning trees.
* **`massNum_dvd_trees`**: with masses `1/|Aut_i|` (`B_ij |Aut_j| = B_ji |Aut_i|`), the numerator of `Σ_i 1/|Aut_i|` divides
  it: for a genus of lattices or the supersingular classes, the numerator of the mass (Siegel's, Eichler's) counts trees.

At 167 (`Level167`): the trees toward class `j` are `1089 · m_j`, and `Σ m = 83`, Mazur's numerator of `(167 − 1)/12`
(`Mazur167`). At every prime level on the tree's network (`EveryLevel`).
-/

set_option autoImplicit false

namespace RH.NetworkTrees

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The cusp determinant counts the rooted spanning trees.** -/
theorem sum_treeCount_eq_cuspDet (B : Matrix ι ι ℤ) (N : ℤ) (hrow : ∀ i, ∑ k, B i k = N) :
    ∑ j, treeCount B j = RH.ShtukaMassLaw.cuspDet N B := by
  unfold RH.ShtukaMassLaw.cuspDet Matrix.trace
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (matrix_tree B N hrow j).symm

/-- **The Markov chain tree theorem**: in detailed balance with `m` (gcd 1), the trees toward `j` are `c · m_j`. -/
theorem trees_eq_const_mul (B : Matrix ι ι ℤ) (N : ℤ) (m : ι → ℤ) (hrow : ∀ i, ∑ k, B i k = N)
    (hrec : ∀ i j, m i * B i j = m j * B j i) (hgcd : univ.gcd m = 1) :
    ∃ c : ℤ, (∀ j, treeCount B j = c * m j) ∧ ∑ j, treeCount B j = c * ∑ j, m j := by
  obtain ⟨c, hc, hadj⟩ := RH.ShtukaMassLaw.cuspDet_eq_const_mul B N m hrow
    (RH.ShtukaMassLaw.left_eigen_of_reciprocal hrow hrec) hgcd
  refine ⟨c, fun j => ?_, by rw [sum_treeCount_eq_cuspDet B N hrow, hc]⟩
  rw [← matrix_tree B N hrow j]
  exact hadj j j

/-- **The mass divides the trees.** -/
theorem mass_dvd_trees (B : Matrix ι ι ℤ) (N : ℤ) (m : ι → ℤ) (hrow : ∀ i, ∑ k, B i k = N)
    (hrec : ∀ i j, m i * B i j = m j * B j i) (hgcd : univ.gcd m = 1) : (∑ j, m j) ∣ ∑ j, treeCount B j := by
  rw [sum_treeCount_eq_cuspDet B N hrow]
  exact RH.ShtukaMassLaw.mass_dvd_cuspDet_of_reciprocal B N m hrow hrec hgcd

/-- **The numerator of the mass `Σ 1/|Aut_i|` divides the number of rooted spanning trees.** -/
theorem massNum_dvd_trees (aut : ι → ℕ) (haut : ∀ i, 0 < aut i) (B : Matrix ι ι ℤ) (N : ℤ) (hrow : ∀ i, ∑ k, B i k = N)
    (hrec : ∀ i j, B i j * aut j = B j i * aut i) : (∑ i, (1 : ℚ) / aut i).num ∣ ∑ j, treeCount B j := by
  rw [sum_treeCount_eq_cuspDet B N hrow]
  exact RH.ShtukaMassLaw.massNum_dvd_cuspDet aut haut B N hrow hrec

end RH.NetworkTrees
