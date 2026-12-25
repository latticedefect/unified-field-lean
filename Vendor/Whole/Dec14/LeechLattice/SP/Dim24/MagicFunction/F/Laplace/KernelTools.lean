-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Laplace/KernelTools.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Complex.Exponential  -- PORT: was `public import Mathlib.Analysis.Complex.Exponential`
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic  -- PORT: was `public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic`
import Mathlib.MeasureTheory.Integral.IntegrableOn  -- PORT: was `public import Mathlib.MeasureTheory.Integral.IntegrableOn`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.IntegrablePowMulExp  -- PORT: was `import SpherePacking.ForMathlib.IntegrablePowMulExp`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Laplace Kernel Tools

This file collects elementary estimates used in the Laplace-analysis part of the proof.

## Main statements
* `norm_kernelExp`
* `abs_re_sub_le_norm`
* `re_ge_of_mem_ball`
* `integrableOn_pow_mul_exp_neg_mul_Ioi_one`
-/

namespace SpherePacking.Dim24.LaplaceTmp.LaplaceFourierCont.LaplaceBKernelAnalytic

noncomputable section

open scoped Topology

open Complex Filter MeasureTheory Real Set _root_.Complex _root_.Filter _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Compute the norm of the exponential kernel in terms of `u.re`. -/
lemma norm_kernelExp (u : ℂ) (t : ℝ) :  -- PORT: dropped `public`
    ‖Complex.exp (-(Real.pi : ℂ) * u * (t : ℂ))‖ = Real.exp (-Real.pi * u.re * t) := by
  simp [Complex.norm_exp, mul_assoc]

/-- The real-part distance is bounded by the complex norm distance. -/
lemma abs_re_sub_le_norm (u u0 : ℂ) : |u.re - u0.re| ≤ ‖u - u0‖ := by  -- PORT: dropped `public`
  simpa [sub_re] using (Complex.abs_re_le_norm (u - u0))

/-- If `u` lies in a complex ball around `u0`, then `u.re` is bounded below by `u0.re - r`. -/
lemma re_ge_of_mem_ball {u u0 : ℂ} {r : ℝ} (hu : u ∈ Metric.ball u0 r) :  -- PORT: dropped `public`
    u0.re - r ≤ u.re := by
  have hnorm_lt : ‖u - u0‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using hu
  have hre_lt : |u.re - u0.re| < r := lt_of_le_of_lt (abs_re_sub_le_norm u u0) hnorm_lt
  have : -(r : ℝ) < u.re - u0.re := (abs_lt.1 hre_lt).1
  linarith

/-- Integrability of `t ↦ t ^ n * exp (-b * t)` on the tail `t > 1` for `0 < b`. -/
lemma integrableOn_pow_mul_exp_neg_mul_Ioi_one (n : ℕ) {b : ℝ} (hb : 0 < b) :  -- PORT: dropped `public`
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-b * t)) (Set.Ioi (1 : ℝ)) volume := by
  simpa using
    (SpherePacking.ForMathlib.integrableOn_pow_mul_exp_neg_mul_Ici (n := n) (b := b) hb).mono_set
      Set.Ioi_subset_Ici_self

end

end SpherePacking.Dim24.LaplaceTmp.LaplaceFourierCont.LaplaceBKernelAnalytic

end SPPort  -- PORT: see the namespace line
