-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/Defs.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.g.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Cohn-Elkies auxiliary definitions for `g`

Blueprint reference: `blueprint/src/subsections/modform-ineq.tex`.

This file introduces the auxiliary real-valued functions `A` and `B` and a radial profile
`gRadial` satisfying `g x = gRadial (‖x‖ ^ 2)`.

## Main definitions
* `gRadial`
* `A`
* `B`

## Main statement
* `g_apply_eq_gRadial_norm_sq`
-/

namespace MagicFunction.g.CohnElkies

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open Real Complex SchwartzMap _root_.Complex _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open MagicFunction.FourierEigenfunctions

noncomputable section

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-- Radial profile of `g` in the variable `‖x‖^2`. -/
def gRadial : 𝓢(ℝ, ℂ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  ((π * I) / 8640) • a' - (I / (240 * π)) • b'

/-- The function `g` is radial, with profile `gRadial` in the variable `‖x‖ ^ 2`. -/
theorem g_apply_eq_gRadial_norm_sq (x : ℝ⁸) : g x = gRadial (‖x‖ ^ 2) := by  -- PORT: dropped `public`
  simp [g, gRadial, a, b, schwartzMap_multidimensional_of_schwartzMap_real, compCLM_apply]

/--
Auxiliary function `A(t)` from the blueprint, defined as the real part of
`-t^2 * φ₀(i/t) - (36/π^2) * ψI(i t)`.

We only use `A(t)` for `t > 0`, but define it on all `ℝ`.
-/
def A (t : ℝ) : ℝ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (-(t ^ 2)) * (φ₀'' ((Complex.I : ℂ) / (t : ℂ))).re -
    (36 / (π ^ (2 : ℕ)) : ℝ) * (ψI' ((Complex.I : ℂ) * (t : ℂ))).re

/--
Auxiliary function `B(t)` from the blueprint, defined as the real part of
`-t^2 * φ₀(i/t) + (36/π^2) * ψI(i t)`.

We only use `B(t)` for `t > 0`, but define it on all `ℝ`.
-/
def B (t : ℝ) : ℝ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (-(t ^ 2)) * (φ₀'' ((Complex.I : ℂ) / (t : ℂ))).re +
    (36 / (π ^ (2 : ℕ)) : ℝ) * (ψI' ((Complex.I : ℂ) * (t : ℂ))).re

end

end MagicFunction.g.CohnElkies

end SPPort  -- PORT: see the namespace line
