-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/Discriminant.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
-- WITT16: rank-16 copy for `Vendor/Whole/Dec24/WittSixteen` (`ℝ²⁴ → ℝ¹⁶`, namespace `Dim24 → Dim16`, weight `12 → 8`); the `PORT:` lines are the original port's.
import Mathlib.Analysis.InnerProductSpace.PiL2  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.PiL2`
import Mathlib.LinearAlgebra.BilinearForm.DualLattice  -- PORT: was `public import Mathlib.LinearAlgebra.BilinearForm.DualLattice`
import Mathlib.LinearAlgebra.Quotient.Defs  -- PORT: was `public import Mathlib.LinearAlgebra.Quotient.Defs`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# The discriminant group of a `ℤ`-lattice

This file sets up the basic objects needed for the dimension-24 rigidity step: the dual lattice
`L*` (with respect to the real inner product) and the discriminant group `L*/L`.

The eventual plan (paper: `dim_24.tex`, uniqueness clause) is to map the finite set of center
orbits into `L*/L` and use this to build a unimodular overlattice.

## Main definitions
* `Uniqueness.RigidityClassify.DualLattice`
* `Uniqueness.RigidityClassify.latticeInDual`
* `Uniqueness.RigidityClassify.DiscriminantGroup`

## Main lemmas
* `Uniqueness.RigidityClassify.mem_latticeInDual_iff`
* `Uniqueness.RigidityClassify.mk_eq_mk_iff_sub_mem`
-/


namespace SpherePacking.Dim16.Uniqueness.RigidityClassify

noncomputable section

open scoped RealInnerProductSpace

local notation "ℝ¹⁶" => EuclideanSpace ℝ (Fin 16)
/-- The dual lattice of a `ℤ`-submodule in `ℝ¹⁶`, with respect to the real inner product. -/
abbrev DualLattice (L : Submodule ℤ ℝ¹⁶) : Submodule ℤ ℝ¹⁶ :=  -- PORT: dropped `public`
  LinearMap.BilinForm.dualSubmodule (B := (innerₗ ℝ¹⁶ : LinearMap.BilinForm ℝ ℝ¹⁶)) L

/-- View `L` as a submodule of `L*` (by preimage along the inclusion `L* → ℝ¹⁶`). -/
  -- PORT: dropped `@[expose]`
def latticeInDual (L : Submodule ℤ ℝ¹⁶) : Submodule ℤ (DualLattice L) :=  -- PORT: dropped `public`
  Submodule.comap (Submodule.subtype (DualLattice L)) L

/-- The discriminant group `L*/L` (as a `ℤ`-module). -/
abbrev DiscriminantGroup (L : Submodule ℤ ℝ¹⁶) : Type :=  -- PORT: dropped `public`
  (DualLattice L) ⧸ (latticeInDual L)

/-- Membership in `latticeInDual L` is membership in `L` after coercion to `ℝ¹⁶`. -/
@[simp]
lemma mem_latticeInDual_iff (L : Submodule ℤ ℝ¹⁶) (x : DualLattice L) :  -- PORT: dropped `public`
    x ∈ latticeInDual L ↔ (x : ℝ¹⁶) ∈ L :=
  Iff.rfl

/-- Characterization of equality in `DiscriminantGroup L` via membership of the difference. -/
lemma mk_eq_mk_iff_sub_mem (L : Submodule ℤ ℝ¹⁶) (x y : DualLattice L) :  -- PORT: dropped `public`
    (Submodule.Quotient.mk x : DiscriminantGroup L) = Submodule.Quotient.mk y ↔
      x - y ∈ latticeInDual L := by
  simpa [DiscriminantGroup] using (Submodule.Quotient.eq (p := latticeInDual L) (x := x) (y := y))

end

end SpherePacking.Dim16.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
