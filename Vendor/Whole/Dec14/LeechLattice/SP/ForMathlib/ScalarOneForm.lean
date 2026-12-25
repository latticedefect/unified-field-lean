-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/ScalarOneForm.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Complex.Basic  -- PORT: was `public import Mathlib.Analysis.Complex.Basic`
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps  -- PORT: was `public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Scalar one-form utilities

This file is meant to be independent of the rest of the project so it can be upstreamed to Mathlib.
-/

namespace MagicFunction

/-- Interpret a scalar function `F : ℂ → ℂ` as the `ℂ`-linear one-form `v ↦ v * F z`. -/
noncomputable def scalarOneForm (F : ℂ → ℂ) : ℂ → ℂ →L[ℂ] ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  fun z ↦ (ContinuousLinearMap.id ℂ ℂ).smulRight (F z)

/-- Evaluate `scalarOneForm` as multiplication by `F z`. -/
@[simp] lemma scalarOneForm_apply (F : ℂ → ℂ) (z v : ℂ) :  -- PORT: dropped `public`
    scalarOneForm F z v = v * F z := by simp [scalarOneForm]

end MagicFunction

end SPPort  -- PORT: see the namespace line
