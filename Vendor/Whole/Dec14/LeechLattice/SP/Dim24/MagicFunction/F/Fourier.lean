-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Fourier.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.Eigenfunction  -- PORT: was `import SpherePacking.Dim24.MagicFunction.A.Eigen.Eigenfunction`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Eigen.PermJ5  -- PORT: was `import SpherePacking.Dim24.MagicFunction.B.Eigen.PermJ5`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Fourier transform of `f`

We compute the Fourier transform of the auxiliary function `f` using the eigenfunction relations
`𝓕 a = a` and `𝓕 b = -b`.

## Main statement
* `fourier_f`
-/

open scoped FourierTransform

namespace SpherePacking.Dim24

noncomputable section

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)

/--
Fourier transform of `f`, obtained by linearity and the eigenfunction identities
`𝓕 a = a` and `𝓕 b = -b`.
-/
theorem fourier_f :  -- PORT: dropped `public`
    FT f =
      (-((Real.pi : ℂ) * Complex.I) / (113218560 : ℂ)) • a +
        (Complex.I / ((262080 : ℂ) * (Real.pi : ℂ))) • b := by
  -- `𝓕 a = a` and `𝓕 b = -b`, so the `b` coefficient flips sign.
  simp [-FourierTransform.fourierCLE_apply, Dim24.f, eig_a, eig_b]

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
