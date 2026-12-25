-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/Basic.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.SpecialValues.Final.DerivDefs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.SpecialValues.Final.DerivDefs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.SpecialValues.Varphi2  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.SpecialValues.Varphi2`
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Constants for the Laurent expansion at `u = 2`

This file records the coefficient `l` of `q^{-1}` in `varphi₂` (as in `dim_24.tex`) and the
corresponding residue `B = l / π` that appears as the residue of the simple pole at `u = 2`.

## Main definitions
* `l`
* `B`

## Main statements
* `B_eq_l_div_pi`
-/

namespace SpherePacking.Dim24

noncomputable section

namespace SpecialValuesDerivTwoLaurent

open scoped Real Topology
open Filter Complex MeasureTheory Set _root_.Filter _root_.Complex _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open RealIntegrals

/-- The `q^{-1}` coefficient in `varphi₂` (paper after (2.16)): `2218752 / π^2`. -/
def l : ℂ := (2218752 : ℂ) / ((π : ℂ) ^ (2 : ℕ))  -- PORT: dropped `@[expose]`, dropped `public`

/-- The residue constant for the `u = 2` pole: `B = l / π = 2218752 / π^3`. -/
def B : ℂ := (2218752 : ℂ) / ((π : ℂ) ^ (3 : ℕ))  -- PORT: dropped `@[expose]`, dropped `public`

/-- Relation between the two residue constants: `B = l / π`. -/
lemma B_eq_l_div_pi : B = l / (π : ℂ) := by  -- PORT: dropped `public`
  simp [B, l, div_eq_mul_inv, pow_succ, mul_assoc]

end SpecialValuesDerivTwoLaurent

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
