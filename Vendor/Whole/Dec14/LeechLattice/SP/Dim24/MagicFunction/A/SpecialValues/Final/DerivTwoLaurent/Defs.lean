-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.SpecialValues.Final.DerivTwoLaurent.CoeffExp  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.SpecialValues.Final.DerivTwoLaurent.CoeffExp`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Definitions for the Laurent bridge at `u = 2`

This file is intentionally small: it only defines the main constants and the renormalized profile
that appears in the Laurent expansion near `u = 2` for the paper's equation `eq:avalues`
(`dim_24.tex`).

## Main definitions
* `constA2_av`
* `fProfile`
* `remTwo`
-/

namespace SpherePacking.Dim24

noncomputable section

namespace SpecialValuesDerivTwoLaurent

open scoped Real Topology
open Filter Complex _root_.Filter _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- The constant term `aProfile(2) = 725760 i / π` from the paper.

Named `constA2_av` to avoid clashes with the file-constant in
`DerivTwoLaurent/ExistsLaurent.lean`.
-/
def constA2_av : ℂ := ((725760 : ℂ) * Complex.I / (π : ℂ))  -- PORT: dropped `@[expose]`, dropped `public`

/-- Renormalized profile: `(aProfile u - constA2) / (I * coeffExp u)`. -/
def fProfile (u : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (aProfile u - constA2_av) / ((Complex.I : ℂ) * SpecialValuesDeriv.coeffExp u)

/--
The remainder term after extracting the pole `B/(u-2)`. This is the function whose limit at `2⁺`
drives the Laurent expansion.
-/
def remTwo (u : ℝ) : ℂ := fProfile u - (B / ((u - 2 : ℝ) : ℂ))  -- PORT: dropped `@[expose]`, dropped `public`

end SpecialValuesDerivTwoLaurent

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
