import Vendor.Whole.Jan01.NetworkTrees.MatrixTree
import Vendor.Whole.Dec14.Exchange167.Exchange167
import Vendor.Whole.Dec14.ShtukaMassLaw.ShtukaMassLaw

/-!
# The spanning trees of the supersingular network at 167: `1089` times the mass at every class, `90387 = 83 · 1089` in all

new-physics `fresh_start`, notes_fano_feynman 107–113 ("spanning trees of the network, by cofactors of its Laplacian"); the
second reading of those notes (`dag/plans/2027-01-01_fresh_start_second_reading.md`, item 3).

The network is the tree's `B₂(167)` (`RH.Thesis.Framework.Brandt.B167`): fifteen supersingular classes, `B167 i k` the
2-isogenies from class `i` into class `k`, three out of every class. By Kirchhoff (`RH.NetworkTrees.matrix_tree`) the
diagonal of `adj(3·I − B₂)` counts its spanning trees toward each class.

* **`trees_167`**: the trees toward class `j` number `1089 · m_j`, `m = mass167 = 6/|Aut|` (`3` at `j = 1728`, `2` at `j = 0`,
  `6` else). So every class, counted with its automorphisms, roots the same number of trees (`trees_times_weight`: `6534`).
  The proof: the tree's `RH.ShtukaMassLaw.cuspDet_eq_const_mul` says `adj(3·I − B₂) = c · 𝟏 · mᵀ` (detailed balance,
  `RH.Exchange167.photon_balance_two`), and one cofactor fixes `c`: the minor at class 11 has determinant `2178 = 2 · 1089`
  (`det_minor11`, a triangular certificate as in `RH.Exchange167.det_cusp_two`).
* **`all_trees`**: in all `90387 = 1089 · 83 = 3² · 11² · 83` trees, the cusp value `det(3 − T₂ | cusp)` of
  `RH.Exchange167.det_cusp_two`. **Mazur's 83 is a count of trees** (`mazur_counts_trees`, with
  `RH.Exchange167.eisenstein_dvd_two`): it is the sum of the masses, `Σ 6/|Aut_j| = 6 · (167 − 1)/12 = 83`, Eichler's mass.

**What it teaches.** The number of trees toward a class is proportional to its mass because the network is in detailed
balance with the masses: the stationary law of the walk is the mass, and Kirchhoff's trees toward `j` are the Markov chain
tree theorem's weight of `j`. The common factor `1089 = 33²` is the rest of the cusp value, the part the golden pair and the
matter orbit share (`90387 = 3² · 11² · 83`).
-/

set_option autoImplicit false

namespace RH.NetworkTrees.Level167

open Matrix Finset RH.NetworkTrees
open RH.Thesis.Framework.Brandt (B167)
open RH.Thesis.Ramanujan167 (mass167)

def E11 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 3, 6, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 3, 6, 2, 10, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0; 3, 6, 2, 10, 24, 62, 0, 0, 0, 0, 0, 0, 0, 0; 3, 6, 2, 10, 6, 8, 18, 0, 0, 0, 0, 0, 0, 0; 3, 6, 2, 10, 6, 8, 18, 36, 0, 0, 0, 0, 0, 0; 33, 66, 22, 110, 156, 88, 108, 126, 270, 0, 0, 0, 0, 0; 21, 42, 62, 22, 12, 8, 12, 6, 6, 144, 0, 0, 0, 0; 53, 106, 86, 126, 136, 214, 136, 68, 68, 152, 370, 0, 0, 0; 8, 16, 20, 12, 10, 13, 10, 5, 5, 44, 19, 93, 0, 0; 17, 34, 18, 50, 58, 46, 58, 78, 78, 20, 22, 20, 98, 0; 47, 94, 66, 122, 136, 138, 136, 148, 148, 104, 142, 104, 160, 184]

def R11 : Matrix (Fin 14) (Fin 14) ℤ :=
  !![2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 4, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 10, -2, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0; 0, 0, 0, 24, -10, 0, -10, 0, 0, -2, 0, 0, 0, 0; 0, 0, 0, 0, 62, -24, -10, 0, -24, -2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 162, -72, 0, -24, -2, -62, 0, 0, 0; 0, 0, 0, 0, 0, 0, 36, -18, -6, -2, -8, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 90, -42, -2, -8, 0, -36, 0; 0, 0, 0, 0, 0, 0, 0, 0, 528, -22, -88, 0, -396, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 370, -152, -144, -12, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 744, -152, -136, -370; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49, -10, -19; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, -120; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66]

/-- The Laplacian `3·I − B₂(167)` with the row and the column of class 11 (`j = 0`) removed. -/
abbrev minor11 : Matrix (Fin 14) (Fin 14) ℤ := (RH.ShtukaMassLaw.cuspOp 3 B167).submatrix (Fin.succAbove 11) (Fin.succAbove 11)

theorem cert11 : E11 * minor11 = R11 := by decide +kernel

/-- **The cofactor at class 11 is `2178`.** -/
theorem det_minor11 : minor11.det = 2178 := by
  have hE : ∏ i, E11 i i = 1860898782087217152000 := by decide +kernel
  have hR : ∏ i, R11 i i = 4053037547385958957056000 := by decide +kernel
  have h := RH.Exchange167.det_of_cert cert11 (by decide +kernel) (by decide +kernel)
  rw [hE, hR] at h
  exact mul_left_cancel₀ (by norm_num : (1860898782087217152000 : ℤ) ≠ 0) (h.trans (by norm_num))

theorem adj11 : (RH.ShtukaMassLaw.cuspOp 3 B167).adjugate 11 11 = 2178 := by
  rw [adjugate_fin_succ_eq_det_submatrix, det_minor11]
  norm_num

theorem mass_gcd : Finset.univ.gcd mass167 = 1 := by decide +kernel

theorem mass_sum : ∑ j, mass167 j = 83 := by decide +kernel

/-- **The trees toward each class number `1089` times its mass.** -/
theorem trees_167 : ∀ j, treeCount B167 j = 1089 * mass167 j := by
  obtain ⟨c, -, hadj⟩ := RH.ShtukaMassLaw.cuspDet_eq_const_mul B167 3 mass167 RH.Exchange167.rowsum_two
    (RH.ShtukaMassLaw.left_eigen_of_reciprocal RH.Exchange167.rowsum_two RH.Exchange167.photon_balance_two) mass_gcd
  have h11 := hadj 11 11
  rw [adj11] at h11
  have hm11 : mass167 11 = 2 := by decide
  rw [hm11] at h11
  have hc : c = 1089 := by omega
  intro j
  rw [← matrix_tree B167 3 RH.Exchange167.rowsum_two j]
  have := hadj j j
  rw [hc] at this
  exact this

/-- **Every class, counted with its automorphisms, roots `6534` trees.** -/
theorem trees_times_weight : ∀ j, treeCount B167 j * RH.Thesis.BrandtData.eichlerWeights j = 6534 := by
  intro j
  rw [trees_167 j]
  revert j
  decide +kernel

/-- **`90387` trees in all**: the cusp value of `RH.Exchange167.det_cusp_two`, `1089 · 83`. -/
theorem all_trees :
    ∑ j, treeCount B167 j = 90387 ∧ ∑ j, treeCount B167 j = (Matrix.scalar (Fin 14) (3 : ℤ) - RH.Exchange167.cuspMat B167).det ∧
      (90387 : ℤ) = 83 * 1089 := by
  have h : ∑ j, treeCount B167 j = 90387 := by
    rw [Finset.sum_congr rfl fun j _ => trees_167 j, ← Finset.mul_sum, mass_sum]
    norm_num
  exact ⟨h, by rw [h, RH.Exchange167.det_cusp_two], by norm_num⟩

/-- **Mazur's 83 counts trees**: it divides the number of spanning trees, and it is the sum of the masses. -/
theorem mazur_counts_trees :
    (83 : ℤ) ∣ ∑ j, treeCount B167 j ∧ ∑ j, mass167 j = 83 ∧
      (83 : ℤ) ∣ (RH.Exchange167.cuspMat B167).charpoly.eval 3 :=
  ⟨⟨1089, by rw [all_trees.1]; norm_num⟩, mass_sum, RH.Exchange167.eisenstein_dvd_two⟩

end RH.NetworkTrees.Level167
