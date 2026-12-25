-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/SigmaBounds.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.NumberTheory.ArithmeticFunction.Misc  -- PORT: was `public import Mathlib.NumberTheory.ArithmeticFunction.Misc`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Divisor sum bounds

This file provides elementary bounds on divisor sums `σ k n` used in `q`-expansion estimates.
-/

namespace SpherePacking.ForMathlib

open scoped ArithmeticFunction.sigma

private lemma sigma_le_pow_succ (k n : ℕ) : σ k n ≤ n ^ (k + 1) := by
  by_cases hn : n = 0
  · simp [hn]
  calc
    σ k n ≤ (Nat.divisors n).card * n ^ k := by
      simpa [ArithmeticFunction.sigma_apply, nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul (Nat.divisors n) (fun d => d ^ k) (n ^ k) fun d hd =>
          Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.mem_divisors.mp hd).1) k)
    _ ≤ n * n ^ k :=
      Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
    _ = n ^ (k + 1) := by simp [pow_succ, Nat.mul_comm]

/-- A crude bound `σ 3 n ≤ n ^ 4`. -/
lemma sigma_three_le_pow_four (n : ℕ) : σ 3 n ≤ n ^ 4 := by  -- PORT: dropped `public`
  simpa using (sigma_le_pow_succ 3 n)

/-- A crude bound `σ 5 n ≤ n ^ 6`. -/
lemma sigma_five_le_pow_six (n : ℕ) : σ 5 n ≤ n ^ 6 := by  -- PORT: dropped `public`
  simpa using (sigma_le_pow_succ 5 n)

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
