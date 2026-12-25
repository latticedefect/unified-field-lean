-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/IntervalIntegral.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic  -- PORT: was `public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Helpers for `intervalIntegral`

This file contains small reusable rewrite/substitution lemmas for interval integrals that occur in
multiple special-value computations across dimensions.
-/

namespace SpherePacking.ForMathlib

open scoped Interval
open MeasureTheory intervalIntegral

/-- Change of variables `t ↦ 1 - t` for `∫_0^1`, giving `∫ f (1 - t) = ∫ f t`. -/
lemma intervalIntegral_comp_one_sub_eq {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]  -- PORT: dropped `public`
    [CompleteSpace β] (f : ℝ → β) :
    (∫ t : ℝ in (0 : ℝ)..1, f (1 - t)) = ∫ t : ℝ in (0 : ℝ)..1, f t := by
  simp

/-- A variant of `intervalIntegral_comp_one_sub_eq` with a prefactor `(-1 : ℂ)`. -/
lemma intervalIntegral_neg_one_mul_comp_one_sub_eq_neg (f : ℝ → ℂ) :  -- PORT: dropped `public`
    (∫ t : ℝ in (0 : ℝ)..1, (-1 : ℂ) * f (1 - t)) = -∫ t : ℝ in (0 : ℝ)..1, f t := by
  rw [neg_eq_neg_one_mul]
  simp [intervalIntegral_comp_one_sub_eq (f := f)]

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
