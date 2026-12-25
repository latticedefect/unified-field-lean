-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/Niemeier/DualSelf.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
-- WITTN: dimension-generic copy of the `SP16/` file of the same name (`ℝ¹⁶ → EuclideanSpace ℝ (Fin n)`, `n` a variable, namespace `Dim16 → RankN`), for `Vendor/Whole/Dec24/WittSixteen/RankEight/`; the `PORT:` lines are the original port's.
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.DualCovolume  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.DualCovolume`
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.LatticeInvariants  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.Setup`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Self-duality from integrality and unimodularity

For a full `ℤ`-lattice `L` in `ℝⁿ`, integrality implies `L ≤ L*` (where `L*` is the dual lattice).
If moreover the covolume is `1`, then the discriminant group `L*/L` is trivial, hence `L = L*`.

This is one of the standard structural inputs in the theory of even unimodular lattices.

## Main statements
* `le_dualLattice_of_integral`
* `dualLattice_eq_of_integral_unimodular`
-/


namespace SpherePacking.RankN.Uniqueness.RigidityClassify

open scoped RealInnerProductSpace
open MeasureTheory

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
/-- An integral lattice is contained in its dual lattice. -/
theorem le_dualLattice_of_integral (L : Submodule ℤ ℝⁿ) (hInt : Integral L) :  -- PORT: dropped `public`
    L ≤ DualLattice L := by
  intro x hx
  -- `x ∈ DualLattice L` iff `∀ y ∈ L, ⟪x,y⟫` is an integer.
  refine (LinearMap.BilinForm.mem_dualSubmodule (B := (innerₗ ℝⁿ : LinearMap.BilinForm ℝ ℝⁿ))
      (N := L) (x := x)).2 ?_
  intro y hy
  rcases hInt x y hx hy with ⟨m, hm⟩
  refine (Submodule.mem_one).2 ⟨m, ?_⟩
  simpa [innerₗ_apply_apply] using hm.symm

/-- An integral unimodular lattice is self-dual. -/
theorem dualLattice_eq_of_integral_unimodular (L : Submodule ℤ ℝⁿ)  -- PORT: dropped `public`
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hInt : Integral L) (hUnimod : Unimodular L) :
    DualLattice L = L := by
  have hLdual : L ≤ DualLattice L := le_dualLattice_of_integral (L := L) hInt
  have hcov : ZLattice.covolume L volume = 1 := by
    simpa [Unimodular] using hUnimod
  have hcard :
      (Nat.card (DiscriminantGroup L) : ℝ) = (ZLattice.covolume L volume) ^ 2 :=
    card_discriminantGroup_eq_covolume_sq (L := L) hLdual
  have hcard1 : (Nat.card (DiscriminantGroup L) : ℝ) = (1 : ℝ) := by
    simpa [hcov] using hcard
  have hcardNat : Nat.card (DiscriminantGroup L) = 1 := by
    exact_mod_cast hcard1
  have hrel :
      L.toAddSubgroup.relIndex (DualLattice L).toAddSubgroup = 1 := by
    -- `relIndex` is the cardinality of the discriminant group.
    simpa [hcardNat] using (relIndex_eq_card_discriminantGroup (L := L))
  have hdual_le' :
      (DualLattice L).toAddSubgroup ≤ L.toAddSubgroup :=
    (AddSubgroup.relIndex_eq_one.mp hrel)
  have hdual_le : DualLattice L ≤ L := by
    assumption
  exact le_antisymm hdual_le hLdual

end SpherePacking.RankN.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
