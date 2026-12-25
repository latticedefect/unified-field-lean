-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/GaussianRexpIntegral.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Gaussian `rexp` integrals

This file evaluates the integral of the real Gaussian `x ↦ exp (-π * ‖x‖^2 / s)` over `ℝ^(2k)`,
and records the specialization to `ℝ⁸` used in the dimension-8 development.
-/

namespace SpherePacking.ForMathlib

open Real MeasureTheory

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-- Gaussian `rexp` integral with a scale parameter in even dimension.

For `s > 0`, the integral of `x ↦ exp (-π * ‖x‖^2 / s)` over `ℝ^(2k)` equals `s ^ k`.
-/
lemma integral_gaussian_rexp_even (k : ℕ) (s : ℝ) (hs : 0 < s) :  -- PORT: dropped `public`
    (∫ x : EuclideanSpace ℝ (Fin (2 * k)), rexp (-π * (‖x‖ ^ 2) / s)) = s ^ k := by
  have hb : 0 < (π / s) := div_pos Real.pi_pos hs
  calc
    (∫ x : EuclideanSpace ℝ (Fin (2 * k)), rexp (-π * (‖x‖ ^ 2) / s)) =
        ∫ x : EuclideanSpace ℝ (Fin (2 * k)), rexp (-(π / s) * ‖x‖ ^ 2) := by
          refine integral_congr_ae (ae_of_all _ fun x => by
            have : -π * (‖x‖ ^ 2) / s = -(π / s) * ‖x‖ ^ 2 := by ring_nf
            simpa [this])
    _ = (π / (π / s)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k))) / 2 : ℝ) :=
        GaussianFourier.integral_rexp_neg_mul_sq_norm hb
    _ = s ^ k := by
        have hbase : (π / (π / s)) = s := by
          field_simp [Real.pi_ne_zero, hs.ne']
        simp [hbase]

/-- Gaussian `rexp` integral over `ℝ⁸` with a scale parameter. -/
lemma integral_gaussian_rexp (s : ℝ) (hs : 0 < s) :  -- PORT: dropped `public`
    (∫ x : ℝ⁸, rexp (-π * (‖x‖ ^ 2) / s)) = s ^ 4 := by
  simpa using integral_gaussian_rexp_even (k := 4) s hs

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
