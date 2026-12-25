-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Core.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.Defs  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.g.CohnElkies.Defs`
import Mathlib.MeasureTheory.Integral.Bochner.Basic  -- PORT: was `public import Mathlib.MeasureTheory.Integral.Bochner.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Core definitions for `AnotherIntegral.A`

This file defines the integrand and integral used in the "another integral" representation of
`a'`. It is kept small to avoid import cycles: analytic-continuation files can depend on these
definitions without importing the full representation proof.

## Main definitions
* `aAnotherIntegrand`
* `aAnotherIntegral`

## Main statement
* `aAnotherIntegral_eq`
-/

namespace MagicFunction.g.CohnElkies.IntegralReps

open MeasureTheory Real Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

/-- The integrand used in the "another integral" representation of `a'`. -/
def aAnotherIntegrand (u t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ((((t ^ (2 : ℕ) : ℝ) : ℂ) * φ₀'' ((Complex.I : ℂ) / (t : ℂ)) -
          ((36 / (π ^ (2 : ℕ)) : ℝ) : ℂ) * Real.exp (2 * π * t) +
          ((8640 / π : ℝ) : ℂ) * t -
          ((18144 / (π ^ (2 : ℕ)) : ℝ) : ℂ)) *
      Real.exp (-π * u * t))

/-- The "another integral" associated to `a'`, defined as `∫_{t>0} aAnotherIntegrand u t`. -/
def aAnotherIntegral (u : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∫ t in Set.Ioi (0 : ℝ), aAnotherIntegrand u t

end

end MagicFunction.g.CohnElkies.IntegralReps

end SPPort  -- PORT: see the namespace line
