-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/EqCase24Integral.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LatticeL  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LatticeL`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.EqCase24Support  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.EqCase24Support`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Integer-valued inner products after scaling

In the BS81 equality case, the inner products between code vectors lie in the support set
`{1, -1, ±1/2, ±1/4, 0}`. After scaling the code by `2`, all such inner products become integers.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

open scoped RealInnerProductSpace Pointwise

/-- Inner products between vectors in `twoCodeVectors C` are integer-valued in the equality case. -/
theorem inner_twoCodeVectors_int  -- PORT: dropped `public`
    (C : Set ℝ²⁴) (hEq : EqCase24 C) {x y : ℝ²⁴}
    (hx : x ∈ twoCodeVectors C) (hy : y ∈ twoCodeVectors C) :
    ∃ m : ℤ, ⟪x, y⟫ = (m : ℝ) := by
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  have hscale :
      (⟪(2 : ℝ) • u, (2 : ℝ) • v⟫ : ℝ) = (4 : ℝ) * (⟪u, v⟫ : ℝ) := by
    simp [real_inner_smul_left, real_inner_smul_right]
    ring
  have hinner :=
    inner_eq_one_or_eq_neg_one_or_eq_half_or_eq_neg_half_or_eq_quarter_or_eq_neg_quarter_or_eq_zero
      (C := C) hEq (hu := hu) (hv := hv)
  rcases hinner with
    h | h | h | h | h | h | h
  · refine ⟨4, ?_⟩
    simp [hscale, h]
  · refine ⟨-4, ?_⟩
    simp [hscale, h]
  · refine ⟨2, ?_⟩
    simpa [hscale, h] using (by norm_num : (4 : ℝ) * (1 / 2 : ℝ) = (2 : ℝ))
  · refine ⟨-2, ?_⟩
    simpa [hscale, h] using (by norm_num : (4 : ℝ) * (-1 / 2 : ℝ) = (-2 : ℝ))
  · refine ⟨1, ?_⟩
    simp [hscale, h]
  · refine ⟨-1, ?_⟩
    simpa [hscale, h] using (by norm_num : (4 : ℝ) * (-1 / 4 : ℝ) = (-1 : ℝ))
  · refine ⟨0, ?_⟩
    simp [hscale, h]

end SpherePacking.Dim24.Uniqueness.BS81

end SPPort  -- PORT: see the namespace line
