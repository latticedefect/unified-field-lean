-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/MeanZeroHarmonics24/Basic.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.DoubleSumsToHarmonics24  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.DoubleSumsToHarmonics24`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.AvgLemmas24  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.AvgLemmas24`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.MeanZeroHarmonics24.AtZero  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.MeanZeroHarmonics24.AtZero`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.MeanZeroHarmonics24.MeanValue  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.MeanZeroHarmonics24.MeanValue`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Mean-zero for harmonic polynomials

This file proves the analytic input for the BS81 design bridge in dimension `24`: a nonconstant
harmonic homogeneous polynomial has mean `0` on the unit sphere.

The proof uses the mean-value property for harmonic functions on `ℝ²⁴` at the origin, together
with the fact that a homogeneous polynomial of positive degree vanishes at `0`.

## Main statements
* `AdditionTheorem.Bridge24.sphereAvg24_harmonic_degree_pos_eq_zero`
-/


namespace SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.Bridge24

noncomputable section

open scoped BigOperators RealInnerProductSpace

open Uniqueness.BS81.LP

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-!
### Step 1: evaluation at `0` vanishes for positive degrees
-/

/-!
### Step 2: mean value property at the origin (harmonic ⇒ average over sphere = value at `0`)

The key statement we ultimately need is phrased directly in terms of `sphereAvg24` and `evalPk24`.
-/

/-!
### Consequence: mean-zero for `k ≥ 1`

This is the exact lemma the main bridge file needs.
-/

/-- Nonconstant harmonic homogeneous polynomials have mean `0` on the unit sphere (`n = 24`). -/
theorem sphereAvg24_harmonic_degree_pos_eq_zero  -- PORT: dropped `public`
    (k : ℕ) (hk : 1 ≤ k)
    (h : Uniqueness.BS81.LP.Gegenbauer24.PSD.Harmonic.Harm k) :
    sphereAvg24 (fun x : ℝ²⁴ => evalPk24 (k := k) (y := x)
      (h : Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer.Pk k)) = 0 := by
  calc
    sphereAvg24 (fun x : ℝ²⁴ => evalPk24 (k := k) (y := x)
        (h : Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer.Pk k))
        =
        evalPk24 (k := k) (y := (0 : ℝ²⁴))
          (h : Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer.Pk k) := by
          simpa using
            (MeanZeroHarmonics24Steps.sphereAvg24_eq_evalPk24_at_zero_of_harmonic_step (k := k) h)
    _ = 0 := by
          simpa using
            MeanZeroHarmonics24Steps.evalPk24_at_zero_eq_zero_of_degree_pos_step (k := k) hk (h : _)

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.Bridge24

end SPPort  -- PORT: see the namespace line
