-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/MkRadial.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.RadialSchwartz.OneSided  -- PORT: was `public import SpherePacking.ForMathlib.RadialSchwartz.OneSided`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Radial Schwartz-map constructor (dimension 24)

This is shared by both the `a`- and `b`-eigenfunction developments.
-/

namespace SpherePacking.Dim24

open scoped SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

noncomputable section

/-- Build a radial Schwartz map on `ℝ²⁴` from a one-variable function.

The hypotheses ensure smoothness after multiplying by the cutoff function and provide
one-sided Schwartz decay on `x ≥ 0`. -/
def mkRadial (f : ℝ → ℂ)  -- PORT: dropped `@[expose]`, dropped `public`
    (hg : ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ RadialSchwartz.cutoffC r * f r))
    (hdec : ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    𝓢(ℝ²⁴, ℂ) :=
  RadialSchwartz.Bridge.schwartzMap_norm_sq_of_cutoffMul_contDiff_decay_nonneg
    (F := ℝ²⁴) f hg hdec

@[simp] lemma mkRadial_apply (f : ℝ → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ RadialSchwartz.cutoffC r * f r))
    (hdec : ∀ (k n : ℕ), ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (x : ℝ²⁴) :
    mkRadial f hg hdec x = f (‖x‖ ^ 2) := by
  simp [mkRadial]

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
