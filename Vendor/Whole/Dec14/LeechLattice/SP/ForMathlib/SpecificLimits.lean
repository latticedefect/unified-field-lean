-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/SpecificLimits.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2024 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan

-/

-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.SpecificLimits.Normed  -- PORT: was `public import Mathlib.Analysis.SpecificLimits.Normed`
import Mathlib.Analysis.Complex.Basic  -- PORT: was `public import Mathlib.Analysis.Complex.Basic`
import Mathlib.Analysis.SpecialFunctions.Exp  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Exp`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`
import Mathlib.Topology.Algebra.InfiniteSum.Real  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Real`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Specific limits

This file collects auxiliary limit results not available in Mathlib.
It proves results such as `summable_real_norm_mul_geometric_of_norm_lt_one`.
-/

open Filter _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- If `‖r‖ < 1` and `u n` grows at most polynomially, then `‖u n * r ^ n‖` is summable. -/
theorem summable_real_norm_mul_geometric_of_norm_lt_one {k : ℕ} {r : ℂ}  -- PORT: dropped `public`
    (hr : ‖r‖ < 1) {u : ℕ → ℂ} (hu : u =O[atTop] (fun n ↦ (↑(n ^ k) : ℝ))) :
    Summable fun n : ℕ ↦ ‖u n * r ^ n‖ := by
  refine summable_of_isBigO_nat (g := fun n ↦ ‖(↑(n ^ k) : ℂ) * r ^ n‖) ?_ ?_
  · simpa [Nat.cast_pow] using summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℂ) k (r := r) hr
  · simpa [norm_mul, Real.norm_eq_abs, Complex.norm_real, Nat.cast_pow] using
      (hu.norm_left.mul (Asymptotics.isBigO_refl (fun n : ℕ ↦ ‖r ^ n‖) atTop))

/-- Summability of `(n+s)^k * exp(-2π n)` on `ℕ`, used to justify `q`-series limits. -/
theorem summable_pow_shift_mul_exp (k s : ℕ) :  -- PORT: dropped `public`
    Summable (fun n : ℕ => ((n + s : ℝ) ^ k) * Real.exp (-2 * Real.pi * n)) := by
  have hs :
      Summable (fun n : ℕ => ((n + s : ℝ) ^ k) * Real.exp (-2 * Real.pi * (n + s : ℝ))) := by
    simpa [Nat.cast_add] using
      (summable_nat_add_iff s (f := fun n : ℕ =>
        ((n : ℝ) ^ k) * Real.exp (-2 * Real.pi * (n : ℝ)))).2 (by
          simpa [mul_assoc] using
            Real.summable_pow_mul_exp_neg_nat_mul k (r := 2 * Real.pi) (by positivity))
  refine (hs.mul_left (Real.exp (2 * Real.pi * (s : ℝ)))).congr fun n => ?_
  have hexp :
      Real.exp (2 * Real.pi * (s : ℝ)) * Real.exp (-2 * Real.pi * (n + s : ℝ)) =
        Real.exp (-2 * Real.pi * (n : ℝ)) := by
    calc
      _ = Real.exp ((2 * Real.pi * (s : ℝ)) + (-2 * Real.pi * (n + s : ℝ))) := by
            simpa using (Real.exp_add _ _).symm
      _ = _ := by congr 1; ring
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun x : ℝ => ((n + s : ℝ) ^ k) * x) hexp

end SPPort  -- PORT: see the namespace line
