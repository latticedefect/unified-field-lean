-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/FiniteShells.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
-- WITT8: rank-8 copy of the `SP16/` file of the same name (`ℝ¹⁶ → ℝ⁸`, namespace `Dim16 → Rank8`, weight `8 → 4`), for `Vendor/Whole/Dec24/WittSixteen/ThetaEight.lean`; the `PORT:` lines are the original port's.
import Vendor.Whole.Dec24.WittSixteen.SP8.Discrete  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.Discrete`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Finite shells in a discrete lattice

For a discrete subgroup of a proper metric space, the intersection with any bounded closed set is
finite. We record a few convenient corollaries specialized to `Submodule ℤ ℝ⁸`.

These lemmas will be used when defining and studying the lattice theta series and root counts.

## Main statements
* `finite_closedBall_inter`
* `finite_shell_norm_le`
* `finite_subtype_norm_le`
* `finite_subtype_norm_lt`
-/

namespace SpherePacking.Rank8.Uniqueness.RigidityClassify

open scoped RealInnerProductSpace
open Metric

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)
/-- Lattice points in a closed ball form a finite set. -/
theorem finite_closedBall_inter (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] (R : ℝ) :  -- PORT: dropped `public`
    (closedBall (0 : ℝ⁸) R ∩ (L : Set ℝ⁸)).Finite := by
  change (closedBall (0 : ℝ⁸) R ∩ (L.toAddSubgroup : Set ℝ⁸)).Finite
  haveI : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  exact finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
    inferInstance

/-- The set `{v ∈ L | ‖v‖ ≤ R}` is finite for a discrete lattice `L`. -/
theorem finite_shell_norm_le (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] (R : ℝ) :  -- PORT: dropped `public`
    {v : ℝ⁸ | v ∈ L ∧ ‖v‖ ≤ R}.Finite := by
  -- `‖v‖ ≤ R` means `v ∈ closedBall 0 R`.
  have : {v : ℝ⁸ | v ∈ L ∧ ‖v‖ ≤ R} = closedBall (0 : ℝ⁸) R ∩ (L : Set ℝ⁸) := by
    ext v; simp [Set.mem_inter_iff, and_comm]
  simpa [this] using finite_closedBall_inter (L := L) (R := R)

/-- The subset `{z : L | ‖z‖ ≤ R}` is finite when `L` is discrete. -/
theorem finite_subtype_norm_le (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] (R : ℝ) :  -- PORT: dropped `public`
    {z : L | ‖(z : ℝ⁸)‖ ≤ R}.Finite := by
  have hFinAmb : (Metric.closedBall (0 : ℝ⁸) R ∩ (L : Set ℝ⁸)).Finite :=
    finite_closedBall_inter (L := L) (R := R)
  let e : L ↪ ℝ⁸ := ⟨fun z : L => (z : ℝ⁸), Subtype.val_injective⟩
  have :
      e ⁻¹' (Metric.closedBall (0 : ℝ⁸) R ∩ (L : Set ℝ⁸)) =
        {z : L | ‖(z : ℝ⁸)‖ ≤ R} := by
    ext z
    constructor
    · intro hz
      have hz' : (e z : ℝ⁸) ∈ Metric.closedBall (0 : ℝ⁸) R := hz.1
      simpa [e, mem_closedBall_zero_iff] using hz'
    · intro hz
      refine ⟨?_, ?_⟩
      · simpa [e, mem_closedBall_zero_iff] using hz
      · simp [e]
  simpa [this] using (Set.Finite.preimage_embedding (f := e) hFinAmb)

/-- The subset `{z : L | ‖z‖ < R}` is finite when `L` is discrete. -/
theorem finite_subtype_norm_lt (L : Submodule ℤ ℝ⁸) [DiscreteTopology L] (R : ℝ) :  -- PORT: dropped `public`
    {z : L | ‖(z : ℝ⁸)‖ < R}.Finite := by
  refine (finite_subtype_norm_le (L := L) (R := R)).subset ?_
  intro z hz
  exact le_of_lt (by simpa using hz)

end SpherePacking.Rank8.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
