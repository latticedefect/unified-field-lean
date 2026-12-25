-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/CoeffBoundConstants.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Numeric constants for coefficient/tail bounds used throughout Appendix A.

These are kept in a standalone module to avoid duplicating the same constants across developments
and to keep import dependencies minimal.
-/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Data.Real.Basic  -- PORT: was `public import Mathlib.Data.Real.Basic`
import Mathlib.Tactic.NormNum

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
Coefficient majorant constants used in Appendix A.

These explicit real numbers appear in `appendix.txt` as coarse bounds for coefficients of the
`phi1`/`phi2` core terms and for the numerator tail estimate of `psi_I`. The accompanying lemmas
record their numeric expansions and simple comparisons needed by later bounds.
-/

open scoped Real

namespace SpherePacking.Dim24.AppendixA

noncomputable section


/-- Coarse global coefficient majorant constant used in the `varphi` bounds in Appendix A. -/
def Cvarphi : ℝ := 513200655360  -- PORT: dropped `@[expose]`, dropped `public`

/-- Coefficient majorant constant for the `phi2` core term (built from `E₄` and `E₆`). -/
def Cphi2Core : ℝ := 683726400  -- PORT: dropped `@[expose]`, dropped `public`

/-- Coefficient majorant constant for the `phi1` core term (involving `E₂` and `phi2Core`). -/
def Cphi1Core : ℝ := 34212326400  -- PORT: dropped `@[expose]`, dropped `public`

/-- Numeric expansion of `Cphi2Core`, matching the bound used in `appendix.txt`. -/
lemma Cphi2Core_eq :  -- PORT: dropped `public`
    Cphi2Core =
      (49 : ℝ) * ((240 * 240 : ℝ) * (240 : ℝ)) + (25 : ℝ) * (504 * 504 : ℝ) := by
  norm_num [Cphi2Core]

/-- Numeric expansion of `Cphi1Core`, matching the bound used in `appendix.txt`. -/
lemma Cphi1Core_eq :  -- PORT: dropped `public`
    Cphi1Core = (48 : ℝ) * ((504 : ℝ) * (240 * 240 : ℝ)) + (2 : ℝ) * ((24 : ℝ) * Cphi2Core) := by
  norm_num [Cphi1Core, Cphi2Core]

/-- `Cphi1Core` is dominated by the global majorant constant `Cvarphi`. -/
lemma Cphi1Core_le_Cvarphi : Cphi1Core ≤ Cvarphi := by  -- PORT: dropped `public`
  norm_num [Cphi1Core, Cvarphi]

/-- `Cphi2Core` is dominated by the global majorant constant `Cvarphi`. -/
lemma Cphi2Core_le_Cvarphi : Cphi2Core ≤ Cvarphi := by  -- PORT: dropped `public`
  norm_num [Cphi2Core, Cvarphi]

/-!
### Tail-majorant constant for `ψ_I` (`appendix.txt`)
-/

/-- Coarse coefficient bound constant for the `ψ_I` numerator tail estimate in Appendix A. -/
def Cpsi : ℝ := 44 * 16 * (24 : ℝ) ^ (7 : ℕ)  -- PORT: dropped `@[expose]`, dropped `public`

end

end SpherePacking.Dim24.AppendixA

end SPPort  -- PORT: see the namespace line
