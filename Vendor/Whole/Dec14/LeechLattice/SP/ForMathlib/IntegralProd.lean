-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/IntegralProd.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.MeasureTheory.Integral.Prod  -- PORT: was `public import Mathlib.MeasureTheory.Integral.Prod`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Small helpers for integrals on product measures

This file contains small wrapper lemmas around `MeasureTheory` facts about integrals on product
measures, extracted to reduce proof duplication across the project.
-/

namespace SpherePacking.ForMathlib

open MeasureTheory

/--
If `f` is ae-strongly measurable on `ν.prod μ`, then `b ↦ ∫ a, ‖f (a, b)‖ ∂ν` is
ae-strongly measurable.

The prime indicates this is a small wrapper around Mathlib's `integral_prod_right'`, obtained by
swapping the product coordinates.
-/
lemma aestronglyMeasurable_integral_norm_prod_right'  -- PORT: dropped `public`
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure β} {ν : Measure α} [SFinite μ] [SFinite ν] {f : α × β → E}
    (hf : AEStronglyMeasurable f (ν.prod μ)) :
    AEStronglyMeasurable (fun b : β => ∫ a : α, ‖f (a, b)‖ ∂ν) μ := by
  simpa using (hf.norm.prod_swap).integral_prod_right'

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
