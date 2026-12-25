-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/FiniteShells.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
-- WITT16: rank-16 copy for `Vendor/Whole/Dec24/WittSixteen` (`ℝ²⁴ → ℝ¹⁶`, namespace `Dim24 → Dim16`, weight `12 → 8`); the `PORT:` lines are the original port's.
import Vendor.Whole.Dec24.WittSixteen.SP16.Discrete  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.Discrete`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Finite shells in a discrete lattice

For a discrete subgroup of a proper metric space, the intersection with any bounded closed set is
finite. We record a few convenient corollaries specialized to `Submodule ℤ ℝ¹⁶`.

These lemmas will be used when defining and studying the lattice theta series and root counts.

## Main statements
* `finite_closedBall_inter`
* `finite_shell_norm_le`
* `finite_subtype_norm_le`
* `finite_subtype_norm_lt`
-/

namespace SpherePacking.Dim16.Uniqueness.RigidityClassify

open scoped RealInnerProductSpace
open Metric

local notation "ℝ¹⁶" => EuclideanSpace ℝ (Fin 16)
/-- Lattice points in a closed ball form a finite set. -/
theorem finite_closedBall_inter (L : Submodule ℤ ℝ¹⁶) [DiscreteTopology L] (R : ℝ) :  -- PORT: dropped `public`
    (closedBall (0 : ℝ¹⁶) R ∩ (L : Set ℝ¹⁶)).Finite := by
  change (closedBall (0 : ℝ¹⁶) R ∩ (L.toAddSubgroup : Set ℝ¹⁶)).Finite
  haveI : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  exact finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
    inferInstance

/-- The set `{v ∈ L | ‖v‖ ≤ R}` is finite for a discrete lattice `L`. -/
theorem finite_shell_norm_le (L : Submodule ℤ ℝ¹⁶) [DiscreteTopology L] (R : ℝ) :  -- PORT: dropped `public`
    {v : ℝ¹⁶ | v ∈ L ∧ ‖v‖ ≤ R}.Finite := by
  -- `‖v‖ ≤ R` means `v ∈ closedBall 0 R`.
  have : {v : ℝ¹⁶ | v ∈ L ∧ ‖v‖ ≤ R} = closedBall (0 : ℝ¹⁶) R ∩ (L : Set ℝ¹⁶) := by
    ext v; simp [Set.mem_inter_iff, and_comm]
  simpa [this] using finite_closedBall_inter (L := L) (R := R)

/-- The subset `{z : L | ‖z‖ ≤ R}` is finite when `L` is discrete. -/
theorem finite_subtype_norm_le (L : Submodule ℤ ℝ¹⁶) [DiscreteTopology L] (R : ℝ) :  -- PORT: dropped `public`
    {z : L | ‖(z : ℝ¹⁶)‖ ≤ R}.Finite := by
  have hFinAmb : (Metric.closedBall (0 : ℝ¹⁶) R ∩ (L : Set ℝ¹⁶)).Finite :=
    finite_closedBall_inter (L := L) (R := R)
  let e : L ↪ ℝ¹⁶ := ⟨fun z : L => (z : ℝ¹⁶), Subtype.val_injective⟩
  have :
      e ⁻¹' (Metric.closedBall (0 : ℝ¹⁶) R ∩ (L : Set ℝ¹⁶)) =
        {z : L | ‖(z : ℝ¹⁶)‖ ≤ R} := by
    ext z
    constructor
    · intro hz
      have hz' : (e z : ℝ¹⁶) ∈ Metric.closedBall (0 : ℝ¹⁶) R := hz.1
      simpa [e, mem_closedBall_zero_iff] using hz'
    · intro hz
      refine ⟨?_, ?_⟩
      · simpa [e, mem_closedBall_zero_iff] using hz
      · simp [e]
  simpa [this] using (Set.Finite.preimage_embedding (f := e) hFinAmb)

/-- The subset `{z : L | ‖z‖ < R}` is finite when `L` is discrete. -/
theorem finite_subtype_norm_lt (L : Submodule ℤ ℝ¹⁶) [DiscreteTopology L] (R : ℝ) :  -- PORT: dropped `public`
    {z : L | ‖(z : ℝ¹⁶)‖ < R}.Finite := by
  refine (finite_subtype_norm_le (L := L) (R := R)).subset ?_
  intro z hz
  exact le_of_lt (by simpa using hz)

end SpherePacking.Dim16.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
