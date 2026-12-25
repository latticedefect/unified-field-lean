-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/GaussianRexpIntegrable.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`

import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.GaussianRexpIntegral  -- PORT: was `import SpherePacking.ForMathlib.GaussianRexpIntegral`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Integrability of Gaussian `rexp`

This file proves integrability of the real Gaussian `x ↦ exp (-π * ‖x‖^2 / s)` on `ℝ^(2k)` for
`s > 0`, and records the specialization to `ℝ⁸` used in the dimension-8 development.
-/

namespace SpherePacking.ForMathlib

open Real MeasureTheory

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

/-- The real Gaussian `x ↦ exp (-π * ‖x‖^2 / s)` is integrable on `ℝ^(2k)` for `s > 0`. -/
lemma integrable_gaussian_rexp_even (k : ℕ) (s : ℝ) (hs : 0 < s) :  -- PORT: dropped `public`
    Integrable (fun x : EuclideanSpace ℝ (Fin (2 * k)) ↦ rexp (-π * (‖x‖ ^ 2) / s))
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * k)))) := by
  refine MeasureTheory.Integrable.of_integral_ne_zero (μ := volume) ?_
  rw [integral_gaussian_rexp_even (k := k) (s := s) hs]
  exact pow_ne_zero k hs.ne'

/-- The real Gaussian `x ↦ exp (-π * ‖x‖^2 / s)` is integrable on `ℝ⁸` for `s > 0`. -/
lemma integrable_gaussian_rexp (s : ℝ) (hs : 0 < s) :  -- PORT: dropped `public`
    Integrable (fun x : ℝ⁸ ↦ rexp (-π * (‖x‖ ^ 2) / s)) (volume : Measure ℝ⁸) := by
  simpa using integrable_gaussian_rexp_even (k := 4) s hs

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
