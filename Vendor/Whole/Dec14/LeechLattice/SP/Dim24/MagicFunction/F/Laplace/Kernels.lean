-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Laplace/Kernels.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Defs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Psi.Defs  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Psi.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Varphi  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Varphi`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Laplace kernels

This file defines the kernels used in the Laplace representation of the magic function, along
with totalized versions for use as integrands on `ℝ`.

## Main definitions
* `AKernel`, `AKernel0`
* `BKernel0`
* `BleadingCorrection`
-/

namespace SpherePacking.Dim24

noncomputable section

open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- The kernel `A(t)` in the Laplace representation of `f` (paper (4.2)). -/
  -- PORT: dropped `@[expose]`
def AKernel (t : ℝ) (ht : 0 < t) : ℂ :=  -- PORT: dropped `public`
  ((Real.pi : ℂ) / (28304640 : ℂ)) * (t : ℂ) ^ (10 : ℕ) * varphi (iOverT t ht)
    - (1 / ((65520 : ℂ) * (Real.pi : ℂ))) * ψI (it t ht)

/-- Totalized version of `AKernel` for use as an integrand on `ℝ`. -/
  -- PORT: dropped `@[expose]`
def AKernel0 (t : ℝ) : ℂ :=  -- PORT: dropped `public`
  if ht : 0 < t then AKernel t ht else 0

/-- Totalized version of `BKernel` for use as an integrand on `ℝ`. -/
  -- PORT: dropped `@[expose]`
def BKernel0 (t : ℝ) : ℂ :=  -- PORT: dropped `public`
  if ht : 0 < t then BKernel t ht else 0

/-- Closed form of the leading-term contribution
`∫₁^∞ ((1/39) t e^{2πt} - (10/(117π)) e^{2πt}) e^{-π r² t} dt`
appearing in `dim_24.tex` (around lines 694-705), written as a function of `r²`. -/
  -- PORT: dropped `@[expose]`
def BleadingCorrection (r2 : ℝ) : ℂ :=  -- PORT: dropped `public`
  Complex.ofReal
    ((((10 : ℝ) - 3 * Real.pi) * (2 - r2) + 3) /
          (117 * (Real.pi ^ (2 : ℕ)) * (r2 - 2) ^ (2 : ℕ)) *
        Real.exp (-Real.pi * (r2 - 2)))

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
