-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/SigmaSummability.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.SigmaBounds  -- PORT: was `public import SpherePacking.ForMathlib.SigmaBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.SpecificLimits  -- PORT: was `public import SpherePacking.ForMathlib.SpecificLimits`
import Mathlib.Data.Complex.Basic  -- PORT: was `public import Mathlib.Data.Complex.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Summability bounds for divisor sums

This file provides small wrappers turning polynomial bounds on divisor sums `σ k` into
summability statements for `q`-series coefficients of the form `‖σ k (n+s)‖ * exp(-2π n)` and
`‖(n+s) * σ k (n+s)‖ * exp(-2π n)`.
-/

namespace SpherePacking.ForMathlib

open scoped ArithmeticFunction.sigma

/-- Summability of `‖σ k (n+s)‖ * exp (-2π n)` from a polynomial bound on `σ k (n+s)`. -/
lemma summable_norm_sigma_shift_mul_exp {k m s : ℕ}  -- PORT: dropped `public`
    (hsigma : ∀ n : ℕ, (σ k (n + s) : ℝ) ≤ (n + s : ℝ) ^ m) :
    Summable (fun n : ℕ => ‖(σ k (n + s) : ℂ)‖ * Real.exp (-2 * Real.pi * n)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => by simpa using mul_le_mul_of_nonneg_right (hsigma n) (by positivity))
    (by simpa using summable_pow_shift_mul_exp m s)

/-- Summability of `‖(n+s) * σ k (n+s)‖ * exp (-2π n)` from a polynomial bound on `σ k (n+s)`. -/
lemma summable_norm_mul_sigma_shift_mul_exp {k m s : ℕ}  -- PORT: dropped `public`
    (hsigma : ∀ n : ℕ, (σ k (n + s) : ℝ) ≤ (n + s : ℝ) ^ m) :
    Summable (fun n : ℕ =>
      ‖(((n + s : ℕ) : ℂ) * (σ k (n + s) : ℂ))‖ * Real.exp (-2 * Real.pi * n)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (by simpa using summable_pow_shift_mul_exp (m + 1) s)
  have hnorm : ‖(((n + s : ℕ) : ℂ) * (σ k (n + s) : ℂ))‖ ≤ (n + s : ℝ) ^ (m + 1) := by
    calc
      ‖(((n + s : ℕ) : ℂ) * (σ k (n + s) : ℂ))‖
          = (n + s : ℝ) * (σ k (n + s) : ℝ) := by
            simp only [Complex.norm_mul, Complex.norm_natCast]
            simp [Nat.cast_add]
      _ ≤ (n + s : ℝ) * (n + s : ℝ) ^ m := by
            gcongr
            exact hsigma n
      _ = (n + s : ℝ) ^ (m + 1) := by
            simp [pow_succ, mul_comm]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (mul_le_mul_of_nonneg_right hnorm (by positivity : (0 : ℝ) ≤ Real.exp (-2 * Real.pi * n)))

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
