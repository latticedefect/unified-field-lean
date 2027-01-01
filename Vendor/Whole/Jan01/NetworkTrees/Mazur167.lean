import Vendor.Whole.Jan01.NetworkTrees.Trees167
import Vendor.Whole.Jan01.NetworkTrees.MassTrees
import Vendor.Whole.Nov17.EisensteinIndex

/-!
# Mazur's index at 167 is the trees per `1089`

`RH.FillM8.BrandtCert.Eisenstein.mazur167`: the index of `ℤ·photon ⊕ (cusp lattice)` in the Brandt module at 167 is
`deg(photon) = numerator((167 − 1)/12) = 83` (Mazur's Eisenstein ideal; `index_photonLattice`). Here: the number of rooted
spanning trees of the network is `1089` times that index (**`trees_mazur_index`**), and the trees toward each class are the
mass law of `MassTrees` at `c = 1089` (**`trees_are_the_mass`**).
-/

set_option autoImplicit false

namespace RH.NetworkTrees.Level167

open RH.FillM8 RH.FillM8.BrandtCert.Eisenstein
open RH.Thesis.Framework.Brandt (B167)
open RH.Thesis.Ramanujan167 (mass167)

/-- **The trees are `1089` times Mazur's index** `numerator((167 − 1)/12)`, which is the index of the photon lattice. -/
theorem trees_mazur_index :
    ∑ j, treeCount B167 j = 1089 * ((((167 : ℕ) : ℚ) - 1) / 12).num ∧ deg (photon c167) = ((((167 : ℕ) : ℚ) - 1) / 12).num ∧
      (photonLattice (photon c167)).index = 83 := by
  have hdeg : deg (photon c167) = 83 := by decide +kernel
  have hm := mazur167
  rw [MazurDeg, hdeg] at hm
  refine ⟨by rw [all_trees.1, ← hm]; norm_num, by rw [hdeg, ← hm], ?_⟩
  rw [index_photonLattice, hdeg]; rfl

/-- **The trees are the mass** at 167: `MassTrees.trees_eq_const_mul` with `c = 1089`. -/
theorem trees_are_the_mass : ∃ c : ℤ, c = 1089 ∧ (∀ j, treeCount B167 j = c * mass167 j) ∧
    ∑ j, treeCount B167 j = c * ∑ j, mass167 j :=
  ⟨1089, rfl, trees_167, by rw [all_trees.1, mass_sum]; norm_num⟩

end RH.NetworkTrees.Level167
