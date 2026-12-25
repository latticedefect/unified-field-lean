-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/IntegrablePowMulExp.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Integrability of `t ^ n * exp (-b * t)`

This file provides reusable integrability lemmas for functions of the form
`t ↦ t ^ n * exp (-b * t)` on `Ioi 0` and on `Ici 1`.
-/

namespace SpherePacking.ForMathlib

open MeasureTheory Set _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- `t ↦ t ^ n * exp (-b * t)` is integrable on `(0, ∞)` when `0 < b`. -/
lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {b : ℝ} (hb : 0 < b) :  -- PORT: dropped `public`
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-b * t)) (Set.Ioi (0 : ℝ)) volume := by
  simpa [Real.rpow_one, Real.rpow_natCast, one_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (n : ℝ)) (b := b)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) (by simp) hb)

/-- `t ↦ t ^ n * exp (-b * t)` is integrable on `[1, ∞)` when `0 < b`. -/
lemma integrableOn_pow_mul_exp_neg_mul_Ici (n : ℕ) {b : ℝ} (hb : 0 < b) :  -- PORT: dropped `public`
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-b * t)) (Set.Ici (1 : ℝ)) volume := by
  refine (integrableOn_pow_mul_exp_neg_mul_Ioi (n := n) (b := b) hb).mono_set fun _ ht =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ht

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
