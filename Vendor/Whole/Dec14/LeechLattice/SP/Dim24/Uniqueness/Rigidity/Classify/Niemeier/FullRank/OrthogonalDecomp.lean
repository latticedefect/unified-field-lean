-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/Niemeier/FullRank/OrthogonalDecomp.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.Niemeier.IsZLatticeOfUnimodular  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.IsZLatticeOfUnimodular`
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Orthogonal decomposition for `spanR L`

For a `ℤ`-submodule `L ⊆ ℝ²⁴`, let `W = spanR L` and `K = Wᗮ`. We record the basic orthogonal
decomposition `ℝ²⁴ ≃ₗ W × K`.

## Main definitions
* `IsZLatticeOfUnimodular.W`
* `IsZLatticeOfUnimodular.K`
* `IsZLatticeOfUnimodular.decomp`

## Main statements
* `IsZLatticeOfUnimodular.isCompl_W_K`
-/


namespace SpherePacking.Dim24.Uniqueness.RigidityClassify

noncomputable section

open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace IsZLatticeOfUnimodular

variable (L : Submodule ℤ ℝ²⁴)

/-- The real span `W = spanR L`, as an `ℝ`-subspace of `ℝ²⁴`. -/
abbrev W : Submodule ℝ ℝ²⁴ := spanR (L := L)  -- PORT: dropped `@[expose]`, dropped `public`
/-- The orthogonal complement `K = Wᗮ`. -/
abbrev K : Submodule ℝ ℝ²⁴ := (W (L := L))ᗮ  -- PORT: dropped `@[expose]`, dropped `public`

/-- Any element of `L` lies in the real span `W = spanR L`. -/
lemma mem_W_of_mem_L {x : ℝ²⁴} (hx : x ∈ L) : x ∈ W (L := L) :=  -- PORT: dropped `public`
  Submodule.subset_span hx

instance : (W (L := L)).HasOrthogonalProjection := by infer_instance

/-- The span `W` and its orthogonal complement `K` are complementary subspaces. -/
lemma isCompl_W_K : IsCompl (W (L := L)) (K (L := L)) := by  -- PORT: dropped `public`
  simpa [IsZLatticeOfUnimodular.K] using
    (Submodule.isCompl_orthogonal_of_hasOrthogonalProjection (K := (W (L := L))))

/-- The (linear) orthogonal decomposition `ℝ²⁴ ≃ₗ W × K`. -/
  -- PORT: dropped `@[expose]`
noncomputable def decomp : (W (L := L) × K (L := L)) ≃ₗ[ℝ] ℝ²⁴ :=  -- PORT: dropped `public`
  Submodule.prodEquivOfIsCompl (W (L := L)) (K (L := L)) (isCompl_W_K (L := L))

@[simp] lemma decomp_apply (x : W (L := L) × (W (L := L))ᗮ) :
    decomp (L := L) x = x.1 + x.2 := by
  rfl

end IsZLatticeOfUnimodular

end

end SpherePacking.Dim24.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
