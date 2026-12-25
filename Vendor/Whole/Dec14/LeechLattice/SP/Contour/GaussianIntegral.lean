-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Contour/GaussianIntegral.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`
import Mathlib.Analysis.SpecialFunctions.Exp  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Exp`

import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.GaussianFourierCommon  -- PORT: was `import SpherePacking.ForMathlib.GaussianFourierCommon`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.GaussianRexpIntegral  -- PORT: was `import SpherePacking.ForMathlib.GaussianRexpIntegral`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
Shared Gaussian integral wrappers used across the contour/Fourier developments.

This module consolidates two small "inner integral evaluation" lemmas that were previously split
across several tiny files.
-/

open scoped FourierTransform RealInnerProductSpace

namespace SpherePacking.Contour

noncomputable section

/--
Evaluate a Fourier-type Gaussian integral in even real dimension.

This is a thin wrapper around `SpherePacking.ForMathlib.integral_phase_gaussian_pi_mul_I_mul_even`,
pulling out the constant factor `c`.
-/
lemma integral_const_mul_phase_gaussian_pi_mul_I_mul_even (k : ℕ)  -- PORT: dropped `public`
    (w : EuclideanSpace ℝ (Fin (2 * k))) (z : ℂ) (hz : 0 < z.im) (c : ℂ) :
    (∫ x : EuclideanSpace ℝ (Fin (2 * k)),
        c *
          (Complex.exp (↑(-2 * (Real.pi * ⟪x, w⟫)) * Complex.I) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ) * z))) =
      c * ((((Complex.I : ℂ) / z) ^ k) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (‖w‖ ^ 2 : ℝ) * (-1 / z))) := by
  simpa [MeasureTheory.integral_const_mul] using congrArg (fun I : ℂ => c * I)
    (ForMathlib.integral_phase_gaussian_pi_mul_I_mul_even (k := k) (w := w) (z := z) hz)

/--
Evaluate the real Gaussian integral `∫ exp (-pi * t * ‖x‖^2)` in even dimension.

The result is the expected scaling law `(1 / t) ^ k`.
-/
lemma integral_rexp_neg_pi_mul_sq_norm_even (k : ℕ) (t : ℝ) (ht : 0 < t) :  -- PORT: dropped `public`
    (∫ x : EuclideanSpace ℝ (Fin (2 * k)),
        Real.exp (-Real.pi * t * (‖x‖ ^ 2))) = (1 / t) ^ k := by
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (ForMathlib.integral_gaussian_rexp_even (k := k) (s := (1 / t)) (one_div_pos.2 ht))

end

end SpherePacking.Contour

end SPPort  -- PORT: see the namespace line
