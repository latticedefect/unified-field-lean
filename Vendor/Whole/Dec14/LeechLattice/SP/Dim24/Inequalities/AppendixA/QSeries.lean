-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/QSeries.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Defs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.Constants  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.Constants`
import Mathlib.Topology.Algebra.InfiniteSum.Basic  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.Basic`
import Mathlib.Data.Finset.NatAntidiagonal  -- PORT: was `public import Mathlib.Data.Finset.NatAntidiagonal`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
Basic `q`-series infrastructure used in Appendix A truncation arguments.

This file provides small reusable definitions/lemmas (`qterm`, `qseries`, convolution via
`Finset.antidiagonal`, and evaluation on the positive imaginary axis).

It is intentionally lightweight: more specialized truncation estimates live in dedicated files.
-/


open scoped BigOperators
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

namespace SpherePacking.Dim24.AppendixA

noncomputable section

/-- The basic term `q^n = exp(2π i n z)` in `q`-series. -/
  -- PORT: dropped `@[expose]`
def qterm (z : ℍ) (n : ℕ) : ℂ :=  -- PORT: dropped `public`
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ))

/-- The `q`-series `∑ aₙ q^n` at `z`. -/
  -- PORT: dropped `@[expose]`
def qseries (a : ℕ → ℂ) (z : ℍ) : ℂ :=  -- PORT: dropped `public`
  ∑' n : ℕ, a n * qterm z n

/-- Convolution of coefficient functions (Cauchy product coefficients). -/
  -- PORT: dropped `@[expose]`
def conv (a b : ℕ → ℚ) (n : ℕ) : ℚ :=  -- PORT: dropped `public`
  ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2

/-- Multiplicativity of `qterm`: `qterm z m * qterm z n = qterm z (m + n)`. -/
lemma qterm_mul (z : ℍ) (m n : ℕ) : qterm z m * qterm z n = qterm z (m + n) := by  -- PORT: dropped `public`
  simpa [qterm, Nat.cast_add, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using
    (Complex.exp_add
      (2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ))
      (2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ))).symm

/-- Evaluate `qterm` at `z = it t`: `qterm (it t) n = (q t)^n` with `q t = exp(-2πt)`. -/
lemma qterm_it (t : ℝ) (ht : 0 < t) (n : ℕ) :  -- PORT: dropped `public`
    qterm (it t ht) n = (q t : ℂ) ^ n := by
  have hq : Complex.exp (-(2 * Real.pi * t : ℝ) : ℂ) = (q t : ℂ) := by simp [q]
  have harg :
      2 * Real.pi * Complex.I * (n : ℂ) * ((it t ht : ℍ) : ℂ) =
        n * (-(2 * Real.pi * t : ℝ) : ℂ) := by
    simp [it, mul_assoc, mul_left_comm, mul_comm, I_mul_I_mul]
  calc
    qterm (it t ht) n = Complex.exp (n * (-(2 * Real.pi * t : ℝ) : ℂ)) := by
      simp [qterm, harg]
    _ = Complex.exp (-(2 * Real.pi * t : ℝ) : ℂ) ^ n := by
      simpa using (Complex.exp_nat_mul (-(2 * Real.pi * t : ℝ) : ℂ) n)
    _ = (q t : ℂ) ^ n := by simpa using congrArg (fun z : ℂ => z ^ n) hq

/-- Norm computation on the imaginary axis: `‖qterm (it t) n‖ = (q t)^n`. -/
lemma norm_qterm_it (t : ℝ) (ht : 0 < t) (n : ℕ) :  -- PORT: dropped `public`
    ‖qterm (it t ht) n‖ = (q t) ^ n := by
  have hq0 : 0 ≤ q t := (Real.exp_pos _).le
  simp [qterm_it (t := t) (ht := ht) (n := n), norm_pow, abs_of_nonneg hq0]

end

end SpherePacking.Dim24.AppendixA

end SPPort  -- PORT: see the namespace line
