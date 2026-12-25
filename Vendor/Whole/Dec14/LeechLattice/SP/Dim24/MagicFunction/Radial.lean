-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/Radial.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.InnerProductSpace.PiL2  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.PiL2`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Radialization helpers

These definitions are only meant to provide a convenient bridge between the paper's
one-variable notation `r ↦ g(r)` (with `r = ‖x‖`) and the Lean functions `g : ℝ²⁴ → ℂ`.

We model the one-variable profile by restricting to the first coordinate axis:
`r ↦ g(axisVec r)`.

## Main definitions
* `axisVec`
* `radialProfile`
-/

namespace SpherePacking.Dim24

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-
We work in a `noncomputable` section: this file is purely analytic and not intended
for computation.
-/
noncomputable section

/-- The first axis vector `(r, 0, 0, ..., 0) ∈ ℝ²⁴`. -/
  -- PORT: dropped `@[expose]`
noncomputable def axisVec (r : ℝ) : ℝ²⁴ :=  -- PORT: dropped `public`
  EuclideanSpace.single (𝕜 := ℝ) (ι := Fin 24) 0 r

/-- The axis vector at `0` is `0`. -/
@[simp] lemma axisVec_zero : axisVec (0 : ℝ) = 0 := by  -- PORT: dropped `public`
  simp [axisVec]

/-- The squared norm of `axisVec r` is `r ^ 2` (as a natural power). -/
lemma norm_axisVec_sq (r : ℝ) : ‖axisVec r‖ ^ (2 : ℕ) = r ^ (2 : ℕ) := by  -- PORT: dropped `public`
  -- `axisVec r = (r,0,...,0)`, so its Euclidean norm is `‖r‖`.
  simp [axisVec]

/-- Restrict a function on `ℝ²⁴` to the first axis, to obtain a one-variable radial profile. -/
  -- PORT: dropped `@[expose]`
noncomputable def radialProfile {α : Type*} (g : ℝ²⁴ → α) (r : ℝ) : α :=  -- PORT: dropped `public`
  g (axisVec r)

/-- Unfolding lemma for `radialProfile`. -/
@[simp] lemma radialProfile_apply {α : Type*} (g : ℝ²⁴ → α) (r : ℝ) :  -- PORT: dropped `public`
    radialProfile g r = g (axisVec r) := rfl

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
