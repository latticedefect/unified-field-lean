-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/RadialSchwartz/Multidimensional.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/

-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.InnerProductSpace.Calculus  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.Calculus`
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv  -- PORT: was `public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Multidimensional

This file defines `schwartzMap_multidimensional_of_schwartzMap_real` and proves results such as
`hasFDerivAt_norm_sq`, `differentiableAt_norm_sq`, and `differentiable_norm_sq`.
-/

section SchwartzMap_multidimensional_of_schwartzMap_real

open SchwartzMap Function RCLike _root_.SchwartzMap _root_.Function  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

-- Credit to Heather for helping me golf these

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Fréchet derivative of `x ↦ ‖x‖ ^ 2` is `2 • innerSL ℝ x`. -/
lemma hasFDerivAt_norm_sq {x : F} :  -- PORT: dropped `public`
    HasFDerivAt (fun x ↦ ‖x‖ ^ 2) (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt

/-- The function `x ↦ ‖x‖ ^ 2` is differentiable at every point. -/
lemma differentiableAt_norm_sq {x : F} :  -- PORT: dropped `public`
    DifferentiableAt ℝ (fun x ↦ ‖x‖ ^ 2) x := hasFDerivAt_norm_sq.differentiableAt

/-- The function `x ↦ ‖x‖ ^ 2` is differentiable. -/
lemma differentiable_norm_sq :  -- PORT: dropped `public`
    Differentiable ℝ (fun (x : F) ↦ ‖x‖ ^ 2) := fun _ => differentiableAt_norm_sq

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : 𝓢(ℝ, ℂ))

/-- Lift a Schwartz function on `ℝ` to a Schwartz function on `F` by composing with `‖x‖ ^ 2`. -/
@[simps!]  -- PORT: dropped `@[expose]`
noncomputable def schwartzMap_multidimensional_of_schwartzMap_real : 𝓢(F, ℂ) :=  -- PORT: dropped `public`
    f.compCLM ℝ (Function.hasTemperateGrowth_norm_sq F) <| by
  use 1, 1
  intro _
  simp only [norm_pow, norm_norm]
  nlinarith

@[simp] lemma schwartzMap_multidimensional_of_schwartzMap_real_apply (x : F) :
    schwartzMap_multidimensional_of_schwartzMap_real (F := F) f x = f (‖x‖ ^ 2) := by
  simp [schwartzMap_multidimensional_of_schwartzMap_real]

end SchwartzMap_multidimensional_of_schwartzMap_real

end SPPort  -- PORT: see the namespace line
