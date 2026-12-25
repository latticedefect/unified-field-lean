-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/SincAux.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.SpecialValues.Final.DerivTwoLaurent.CoeffExp  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.SpecialValues.Final.DerivTwoLaurent.CoeffExp`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Continuity of the `sinc` factors near `u = 2`

This file defines the `sinc` factors appearing in the normal form for `coeffExp` near `u = 2`,
and records the continuity lemmas used in the cancellation of the double pole.

## Main definitions
* `sincArg`
* `sincSq`
* `sincSqC`
-/

namespace SpherePacking.Dim24

noncomputable section

namespace SpecialValuesDerivTwoLaurent

open scoped Real Topology
open Filter Complex _root_.Filter _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- The `sinc` argument `π (u - 2) / 2` used in the normal form for `coeffExp`. -/
def sincArg (u : ℝ) : ℝ := Real.pi * (u - 2) / 2  -- PORT: dropped `@[expose]`, dropped `public`

/-- The squared `sinc` factor appearing in the normal form for `coeffExp`. -/
def sincSq (u : ℝ) : ℝ := (Real.sinc (sincArg u)) ^ (2 : ℕ)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Continuity of `sincArg` at the expansion point `u = 2`. -/
lemma continuousAt_sincArg_two : ContinuousAt sincArg (2 : ℝ) := by
  simpa [sincArg] using!  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
    (by
      fun_prop : ContinuousAt (fun u : ℝ => Real.pi * (u - 2) / 2) (2 : ℝ))

/-- Continuity of `sincSq` at `u = 2`. -/
lemma continuousAt_sincSq_two : ContinuousAt sincSq (2 : ℝ) := by
  unfold sincSq
  have hsinc : ContinuousAt (fun u : ℝ => Real.sinc (sincArg u)) (2 : ℝ) := by
    unfold sincArg
    fun_prop
  simpa using! hsinc.pow 2  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)

/-- Continuity of the inverse of `sincSq` at `u = 2`. -/
lemma continuousAt_inv_sincSq_two : ContinuousAt (fun u : ℝ => (sincSq u)⁻¹) (2 : ℝ) := by
  have h0 : sincSq (2 : ℝ) ≠ 0 := by
    simp [sincSq, sincArg]
  exact (continuousAt_sincSq_two.inv₀ h0)

/-- Complex cast of `sincSq`. -/
def sincSqC (u : ℝ) : ℂ := ((sincSq u : ℝ) : ℂ)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Continuity of `sincSqC` at `u = 2`. -/
lemma continuousAt_sincSqC_two : ContinuousAt sincSqC (2 : ℝ) := by
  unfold sincSqC sincSq sincArg
  fun_prop

/-- Continuity of the inverse of `sincSqC` at `u = 2`. -/
lemma continuousAt_inv_sincSqC_two : ContinuousAt (fun u : ℝ => (sincSqC u)⁻¹) (2 : ℝ) := by
  have h0 : sincSqC (2 : ℝ) ≠ 0 := by
    simp [sincSqC, sincSq, sincArg]
  exact (continuousAt_sincSqC_two.inv₀ h0)

end SpecialValuesDerivTwoLaurent

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
