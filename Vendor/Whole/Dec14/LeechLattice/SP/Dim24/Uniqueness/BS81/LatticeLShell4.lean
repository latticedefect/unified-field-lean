-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/LatticeLShell4.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LatticeL  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LatticeL`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Elementary facts about `latticeShell4`

This file records elementary facts about `twoCodeVectors C` and the norm-`4` shell
`latticeShell4 C`. These are the easy direction of BS81 Lemma 17:
`twoCodeVectors C ⊆ latticeShell4 C`.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81

noncomputable section

open scoped RealInnerProductSpace Pointwise

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- If `C` is finite, then so is `twoCodeVectors C`. -/
lemma twoCodeVectors_finite {C : Set ℝ²⁴} (hfin : C.Finite) :  -- PORT: dropped `public`
    (twoCodeVectors C).Finite := by
  simpa [twoCodeVectors] using hfin.image (fun u : ℝ²⁴ => (2 : ℝ) • u)

/-- For a spherical code `C`, the scaled code `twoCodeVectors C` lies in `latticeShell4 C`. -/
lemma twoCodeVectors_subset_latticeShell4_of_code  -- PORT: dropped `public`
    (C : Set ℝ²⁴) (hC : IsSphericalCode 24 C (1 / 2 : ℝ)) :
    twoCodeVectors C ⊆ latticeShell4 C := by
  intro x hx
  rcases hx with ⟨u, hu, rfl⟩
  exact smul_mem_latticeShell4_of_norm_one (C := C) hu (hC.norm_one hu)

/-- Scaling by `2` preserves cardinality: `ncard (twoCodeVectors C) = ncard C`. -/
lemma ncard_twoCodeVectors_eq (C : Set ℝ²⁴) :  -- PORT: dropped `public`
    Set.ncard (twoCodeVectors C) = Set.ncard C := by
  have hinj : Function.Injective (fun u : ℝ²⁴ => (2 : ℝ) • u) := by
    intro u v huv
    have hu2 : IsUnit (2 : ℝ) := by
      have : (2 : ℝ) ≠ 0 := by simp
      exact isUnit_iff_ne_zero.2 this
    exact (IsUnit.smul_left_cancel (a := (2 : ℝ)) hu2).1 huv
  simpa [twoCodeVectors] using
    Set.ncard_image_of_injective (s := C) (f := fun u : ℝ²⁴ => (2 : ℝ) • u) hinj

end
end SpherePacking.Dim24.Uniqueness.BS81

end SPPort  -- PORT: see the namespace line
