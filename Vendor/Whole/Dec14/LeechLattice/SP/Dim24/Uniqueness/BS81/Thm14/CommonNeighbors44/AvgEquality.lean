-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/AvgEquality.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44.AuxLemmas  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44.Aux`  -- PORT: file renamed (`Aux` is a reserved module name at Lean 4.33)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44.Moments.Core  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44.Moments.Core`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44.Moments.IndPoly  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44.Moments.IndPoly`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.AvgLemmas24  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.AvgLemmas24`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Design reduction for the indicator sum

The function `x ↦ indPoly (⟪x,u⟫) * indPoly (⟪x,v⟫)` has total degree at most `10` after expansion.
Using the design axiom `EqCase24Pkg.design11`, its finite average over `C` equals the spherical
average over `S23`.

## Main statements
* `CommonNeighbors44Steps.finsetAvg_indPoly_mul_indPoly_eq_sphereAvg`
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44Steps

noncomputable section

open scoped RealInnerProductSpace BigOperators

open MeasureTheory Set _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open Uniqueness.BS81.Thm14
open CommonNeighbors44Aux

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- Design reduction for the common-neighbor indicator product: `finsetAvg = sphereAvg24`. -/
theorem finsetAvg_indPoly_mul_indPoly_eq_sphereAvg  -- PORT: dropped `public`
    (C : Set ℝ²⁴) (h : EqCase24Pkg C)
    {u v : ℝ²⁴} (hu : u ∈ C) (hv : v ∈ C) :
    finsetAvg h.code.finite.toFinset
        (fun x : ℝ²⁴ => indPoly (⟪x, u⟫ : ℝ) * indPoly (⟪x, v⟫ : ℝ)) =
      sphereAvg24 (fun x : ℝ²⁴ => indPoly (⟪x, u⟫ : ℝ) * indPoly (⟪x, v⟫ : ℝ)) := by
  simpa using
    (CommonNeighbors44Aux.finsetAvg_indPoly_mul_indPoly_eq_sphereAvg_of_pkg (h := h) hu hv)

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44Steps

end SPPort  -- PORT: see the namespace line
