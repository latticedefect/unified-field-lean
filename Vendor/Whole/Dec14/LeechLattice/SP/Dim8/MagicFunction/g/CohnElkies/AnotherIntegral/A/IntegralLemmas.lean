-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/IntegralLemmas.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.MeasureTheory.Integral.Bochner.Basic  -- PORT: was `public import Mathlib.MeasureTheory.Integral.Bochner.Basic`
import Mathlib.MeasureTheory.Integral.IntegrableOn  -- PORT: was `public import Mathlib.MeasureTheory.Integral.IntegrableOn`
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic  -- PORT: was `public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic`
import Mathlib.Analysis.SpecialFunctions.Exponential  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Exponential`
import Mathlib.Data.Complex.Basic  -- PORT: was `public import Mathlib.Data.Complex.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Integration.Measure  -- PORT: was `import SpherePacking.Integration.Measure`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Core  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Core`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Continuation  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.AnotherIntegral.A.Continuation`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.g.CohnElkies.LaplaceA.LaplaceRepresentation  -- PORT: was `import SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceA.LaplaceRepresentation`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Laplace-type integrals for `AnotherIntegral.A`

This file collects explicit evaluations and integrability facts for basic Laplace-type integrals
on `t > 0`, in the complex-valued form used by the "another integral" representation of `a'`.

## Main statements
* `integral_exp_neg_pi_mul_Ioi_complex`
* `integral_mul_exp_neg_pi_mul_Ioi_complex`
* `integral_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex`
* `integrableOn_exp_neg_pi_mul_Ioi_complex`
* `integrableOn_mul_exp_neg_pi_mul_Ioi_complex`
* `integrableOn_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex`
-/

namespace MagicFunction.g.CohnElkies.IntegralReps

open MeasureTheory Real Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open SpherePacking.Integration (μIoi0)

noncomputable section

/-- Integral of a triple sum is the sum of the integrals, under integrability assumptions. -/
lemma integral_add_add {α : Type*} [MeasurableSpace α] {μ : Measure α}  -- PORT: dropped `public`
    {f g h : α → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, ((f x + g x) + h x) ∂ μ) =
      (∫ x, f x ∂ μ) + (∫ x, g x ∂ μ) + (∫ x, h x ∂ μ) := by
  calc
    (∫ x, ((f x + g x) + h x) ∂ μ) = (∫ x, (f x + g x) ∂ μ) + ∫ x, h x ∂ μ := by
      simpa [add_assoc] using MeasureTheory.integral_add (μ := μ) (hf.add hg) hh
    _ = (∫ x, f x ∂ μ) + (∫ x, g x ∂ μ) + ∫ x, h x ∂ μ := by
      rw [MeasureTheory.integral_add (μ := μ) hf hg]

/-- `∫_{t > 0} exp (-π u t) dt = 1 / (π u)` as a complex-valued integral, for `u > 0`. -/
lemma integral_exp_neg_pi_mul_Ioi_complex {u : ℝ} (hu : 0 < u) :  -- PORT: dropped `public`
    (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-π * u * t) : ℂ)) =
      ((1 / (π * u) : ℝ) : ℂ) := by
  change (∫ t : ℝ, (Real.exp (-π * u * t) : ℂ) ∂μIoi0) = ((1 / (π * u) : ℝ) : ℂ)
  have hR : (∫ t : ℝ, Real.exp (-π * u * t) ∂μIoi0) = 1 / (π * u) := by
    simpa [μIoi0] using MagicFunction.g.CohnElkies.integral_exp_neg_pi_mul_Ioi (u := u) hu
  calc
    (∫ t : ℝ, (Real.exp (-π * u * t) : ℂ) ∂μIoi0) =
        (↑(∫ t : ℝ, Real.exp (-π * u * t) ∂μIoi0) : ℂ) := by
          simpa using
            (integral_ofReal (μ := μIoi0) (𝕜 := ℂ) (f := fun t : ℝ => Real.exp (-π * u * t)))
    _ = ((1 / (π * u) : ℝ) : ℂ) := by simpa using congrArg (fun r : ℝ => (r : ℂ)) hR

/-- `∫_{t > 0} t * exp (-π u t) dt = 1 / (π u)^2` as a complex-valued integral, for `u > 0`. -/
lemma integral_mul_exp_neg_pi_mul_Ioi_complex {u : ℝ} (hu : 0 < u) :  -- PORT: dropped `public`
    (∫ t in Set.Ioi (0 : ℝ), (t * Real.exp (-π * u * t) : ℂ)) =
      ((1 / (π * u) ^ (2 : ℕ) : ℝ) : ℂ) := by
  change (∫ t : ℝ, (t * Real.exp (-π * u * t) : ℂ) ∂μIoi0) =
      ((1 / (π * u) ^ (2 : ℕ) : ℝ) : ℂ)
  have hR :
      (∫ t : ℝ, t * Real.exp (-π * u * t) ∂μIoi0) = 1 / (π * u) ^ (2 : ℕ) := by
    simpa [μIoi0] using MagicFunction.g.CohnElkies.integral_mul_exp_neg_pi_mul_Ioi (u := u) hu
  calc
    (∫ t : ℝ, (t * Real.exp (-π * u * t) : ℂ) ∂μIoi0) =
        (↑(∫ t : ℝ, t * Real.exp (-π * u * t) ∂μIoi0) : ℂ) := by
          simpa [Complex.ofReal_mul] using
            (integral_ofReal (μ := μIoi0) (𝕜 := ℂ) (f := fun t : ℝ => t * Real.exp (-π * u * t)))
    _ = ((1 / (π * u) ^ (2 : ℕ) : ℝ) : ℂ) := by
          simpa using congrArg (fun r : ℝ => (r : ℂ)) hR

/--
`∫_{t > 0} exp (2π t) * exp (-π u t) dt = 1 / (π (u - 2))` as a complex-valued integral, for
`u > 2`.
-/
lemma integral_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex {u : ℝ} (hu : 2 < u) :  -- PORT: dropped `public`
    (∫ t in Set.Ioi (0 : ℝ), (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ)) =
      ((1 / (π * (u - 2)) : ℝ) : ℂ) := by
  have hR :
      (∫ t : ℝ, Real.exp (2 * π * t) * Real.exp (-π * u * t) ∂μIoi0) =
        1 / (π * (u - 2)) := by
    simpa [μIoi0] using
      MagicFunction.g.CohnElkies.integral_exp_two_pi_mul_exp_neg_pi_mul_Ioi (u := u) hu
  have hC :
      (∫ t : ℝ, (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ) ∂μIoi0) =
        (↑(∫ t : ℝ, Real.exp (2 * π * t) * Real.exp (-π * u * t) ∂μIoi0) : ℂ) := by
    simpa [Complex.ofReal_mul] using (integral_ofReal (μ := μIoi0) (𝕜 := ℂ)
      (f := fun t : ℝ => Real.exp (2 * π * t) * Real.exp (-π * u * t)))
  rw [hR] at hC
  simpa [μIoi0] using hC

/-- Integrability of `t ↦ exp (-π u t)` on `t > 0` as a complex-valued function, for `u > 0`. -/
lemma integrableOn_exp_neg_pi_mul_Ioi_complex {u : ℝ} (hu : 0 < u) :  -- PORT: dropped `public`
    IntegrableOn (fun t : ℝ => (Real.exp (-π * u * t) : ℂ)) (Set.Ioi (0 : ℝ)) := by
  have hI :
      (∫ t : ℝ, (Real.exp (-π * u * t) : ℂ) ∂μIoi0) = ((1 / (π * u) : ℝ) : ℂ) := by
    simpa [μIoi0] using integral_exp_neg_pi_mul_Ioi_complex (u := u) hu
  have hne : (∫ t : ℝ, (Real.exp (-π * u * t) : ℂ) ∂μIoi0) ≠ 0 := by
    rw [hI]
    exact_mod_cast (one_div_ne_zero (mul_ne_zero Real.pi_ne_zero (ne_of_gt hu)))
  simpa [MeasureTheory.IntegrableOn, μIoi0] using
    (MeasureTheory.Integrable.of_integral_ne_zero (μ := μIoi0)
      (f := fun t : ℝ => (Real.exp (-π * u * t) : ℂ)) hne)

/-- Integrability of `t ↦ t * exp (-π u t)` on `t > 0` as a complex-valued function, for
`u > 0`. -/
lemma integrableOn_mul_exp_neg_pi_mul_Ioi_complex {u : ℝ} (hu : 0 < u) :  -- PORT: dropped `public`
    IntegrableOn (fun t : ℝ => (t * Real.exp (-π * u * t) : ℂ)) (Set.Ioi (0 : ℝ)) := by
  have hI :
      (∫ t : ℝ, (t * Real.exp (-π * u * t) : ℂ) ∂μIoi0) =
        ((1 / (π * u) ^ (2 : ℕ) : ℝ) : ℂ) := by
    simpa [μIoi0] using integral_mul_exp_neg_pi_mul_Ioi_complex (u := u) hu
  have hne : (∫ t : ℝ, (t * Real.exp (-π * u * t) : ℂ) ∂μIoi0) ≠ 0 := by
    rw [hI]
    exact_mod_cast
      (one_div_ne_zero (pow_ne_zero (2 : ℕ) (mul_ne_zero Real.pi_ne_zero (ne_of_gt hu))))
  simpa [MeasureTheory.IntegrableOn, μIoi0] using
    (MeasureTheory.Integrable.of_integral_ne_zero (μ := μIoi0)
      (f := fun t : ℝ => (t * Real.exp (-π * u * t) : ℂ)) hne)

/--
Integrability of `t ↦ exp (2π t) * exp (-π u t)` on `t > 0` as a complex-valued function, for
`u > 2`.
-/
lemma integrableOn_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex {u : ℝ} (hu : 2 < u) :  -- PORT: dropped `public`
    IntegrableOn (fun t : ℝ => (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have hI :
      (∫ t : ℝ, (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ) ∂μIoi0) =
        ((1 / (π * (u - 2)) : ℝ) : ℂ) := by
    simpa [μIoi0] using integral_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex (u := u) hu
  have hne :
      (∫ t : ℝ, (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ) ∂μIoi0) ≠ 0 := by
    rw [hI]
    exact_mod_cast (one_div_ne_zero (mul_ne_zero Real.pi_ne_zero (ne_of_gt (sub_pos.2 hu))))
  simpa [MeasureTheory.IntegrableOn, μIoi0] using
    (MeasureTheory.Integrable.of_integral_ne_zero (μ := μIoi0)
      (f := fun t : ℝ => (Real.exp (2 * π * t) * Real.exp (-π * u * t) : ℂ)) hne)

end

end MagicFunction.g.CohnElkies.IntegralReps

end SPPort  -- PORT: see the namespace line
