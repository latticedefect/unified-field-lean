-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/AvaluesRemainderIntegralDefs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.VarphiNeg.LeOne.Transform  -- PORT: was `public import SpherePacking.Dim24.Inequalities.VarphiNeg.LeOne.Transform`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.SpecialValues.Final.DerivTwoLaurent.Ptilde  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.SpecialValues.Final.DerivTwoLaurent.Ptilde`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Definitions for the `eq:avalues` remainder integral

This file introduces the explicit function `pPaper`, its Laplace transform `pTildeIntegral`,
the full remainder integrand `avaluesRemainderIntegrandFull`, and the remainder integral
`avaluesRemainderIntegral` from the paper's equation `eq:avalues`.

## Main definitions
* `pPaper`
* `pTildeIntegral`
* `avaluesRemainderIntegrandFull`
* `avaluesRemainderIntegral`

## Implementation notes
This file is split out so that auxiliary files can import these definitions without creating
`public import` cycles.
-/


namespace SpherePacking.Dim24

noncomputable section

namespace SpecialValuesDerivTwoLaurent

open scoped Real Topology
open Filter Complex MeasureTheory Set _root_.Filter _root_.Complex _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- The explicit function `p(t)` from `dim_24.tex` (equation `eq:phip`). -/
def pPaper (t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (-(864 : ℂ) / ((π : ℂ) ^ (2 : ℕ))) * (Real.exp (4 * Real.pi * t) : ℂ) +
    ((725760 : ℂ) / (π : ℂ)) * (t : ℂ) * (Real.exp (2 * Real.pi * t) : ℂ) +
      (-(2218752 : ℂ) / ((π : ℂ) ^ (2 : ℕ))) * (Real.exp (2 * Real.pi * t) : ℂ) +
        ((113218560 : ℂ) / (π : ℂ)) * (t : ℂ) +
          (-(223140096 : ℂ) / ((π : ℂ) ^ (2 : ℕ)))

/-- Laplace transform of `pPaper` (paper: `\tilde p(r)`), as a function of `u = r^2`. -/
def pTildeIntegral (u : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if 4 < u then
    ∫ t : ℝ in Set.Ioi (0 : ℝ), pPaper t * (Real.exp (-Real.pi * u * t) : ℂ)
  else 0

/-- Remainder integrand for the `eq:avalues` remainder, as a function on all `ℝ`. -/
def avaluesRemainderIntegrandFull (u t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  if ht : 0 < t then
    ((t : ℂ) ^ (10 : ℕ) * varphi (iOverT t ht) - pPaper t) * (Real.exp (-Real.pi * u * t) : ℂ)
  else 0

/-- The analytic remainder integral from `eq:avalues`, as a function of `u = r^2`. -/
def avaluesRemainderIntegral (u : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∫ t : ℝ in Set.Ioi (0 : ℝ), avaluesRemainderIntegrandFull u t

end SpecialValuesDerivTwoLaurent

end
end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
