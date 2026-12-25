-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/Eigen/Eigenfunction.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Defs`
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier  -- PORT: was `public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.PermI56FourierPermutation  -- PORT: was `import SpherePacking.Dim24.MagicFunction.A.Eigen.PermI56FourierPermutation`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Fourier eigenfunction in dimension 24

This file packages the permutation identities into the statement that the dimension-24
magic function `a` is a Fourier eigenfunction.

## Main statement
* `eig_a`
-/

section
namespace SpherePacking.Dim24

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)

/-- The Fourier transform of the magic function `a` is `a`. -/
theorem eig_a : FT a = a := by  -- PORT: dropped `public`
  -- Expand `a` and use the permutation identities term-by-term.
  have ha :
      a =
        (AFourier.I₁ + AFourier.I₂) + (AFourier.I₃ + AFourier.I₄) + AFourier.I₅ + AFourier.I₆ := by
    refine (AFourier.a_eq_sum_integrals.trans ?_)
    abel
  rw [ha]
  have hperm :
      FT ((AFourier.I₁ + AFourier.I₂) + (AFourier.I₃ + AFourier.I₄) + AFourier.I₅ + AFourier.I₆) =
        (AFourier.I₃ + AFourier.I₄) + (AFourier.I₁ + AFourier.I₂) + AFourier.I₆ + AFourier.I₅ := by
    rw [map_add, map_add, map_add, AFourier.perm_I₁_I₂, AFourier.perm_I₃_I₄,
      AFourier.PermI56.perm_I₅, AFourier.PermI56.perm_I₆]
  simpa [ha] using hperm.trans (by abel)
end SpherePacking.Dim24
end

end SPPort  -- PORT: see the namespace line
