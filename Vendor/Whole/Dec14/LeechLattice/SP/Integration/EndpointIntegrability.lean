-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Integration/EndpointIntegrability.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.MeasureTheory.Integral.IntegrableOn  -- PORT: was `public import Mathlib.MeasureTheory.Integral.IntegrableOn`
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic  -- PORT: was `public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic`

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.IntegrablePowMulExp  -- PORT: was `import SpherePacking.ForMathlib.IntegrablePowMulExp`
import Vendor.Whole.Dec14.LeechLattice.SP.Integration.InvChangeOfVariables  -- PORT: was `import SpherePacking.Integration.InvChangeOfVariables`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Endpoint integrability

This file provides endpoint integrability lemmas used in contour-change and permutation arguments.

The main lemma `integrableOn_one_div_sq_mul_exp_neg_div` proves integrability on `Ioc (0, 1]` of
the standard endpoint weight `(1 / t ^ 2) * exp (-c / t)`.
-/

namespace SpherePacking.Integration

noncomputable section

open scoped Interval
open Set MeasureTheory Real _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- Integrability of the endpoint weight `(1 / t ^ 2) * exp (-c / t)` on `Ioc (0, 1]` for `c > 0`.
-/
lemma integrableOn_one_div_sq_mul_exp_neg_div (c : ℝ) (hc : 0 < c) :  -- PORT: dropped `public`
    IntegrableOn (fun t : ℝ ↦ (1 / t ^ 2) * rexp (-c / t)) (Ioc (0 : ℝ) 1) volume := by
  let s : Set ℝ := Ioc (0 : ℝ) 1
  let f : ℝ → ℝ := fun t ↦ (1 : ℝ) / t
  let f' : ℝ → ℝ := fun t ↦ -(1 : ℝ) / t ^ 2
  have hs : MeasurableSet s := measurableSet_Ioc
  have hf' : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t := by
    intro t ht
    simpa [f, f', one_div, div_eq_mul_inv, pow_two, ne_of_gt ht.1] using
      (hasDerivAt_inv (ne_of_gt ht.1)).hasDerivWithinAt
  have hfinj : InjOn f s := by
    intro a ha b hb hab
    exact inv_injective (by simpa [f, one_div] using hab)
  have himage : f '' s = Ici (1 : ℝ) := by
    simpa [f, s] using (InvChangeOfVariables.Ici_one_eq_image_inv_Ioc).symm
  have hdecay :
      IntegrableOn (fun y : ℝ ↦ rexp (-(c * y))) (Ici (1 : ℝ)) volume := by
    simpa [pow_zero, one_mul] using
      (SpherePacking.ForMathlib.integrableOn_pow_mul_exp_neg_mul_Ici (n := 0) (b := c) hc)
  have hiff :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul (hs := hs) (hf' := hf')
      (hf := hfinj) (g := fun y : ℝ ↦ rexp (-(c * y))))
  have hmain :
      IntegrableOn (fun t : ℝ ↦ |f' t| • rexp (-(c * f t))) s volume := by
    have : IntegrableOn (fun y : ℝ ↦ rexp (-(c * y))) (f '' s) volume := by
      simpa [himage] using hdecay
    exact (hiff.1 this)
  have hmain' : IntegrableOn (fun t : ℝ ↦ |f' t| * rexp (-(c * f t))) s volume := by
    simpa [smul_eq_mul] using hmain
  refine hmain'.congr_fun (hs := hs) ?_
  intro t ht
  have habs : |f' t| = (1 : ℝ) / t ^ 2 := by simp [f', abs_div, abs_of_nonneg (pow_two_nonneg t)]
  have harg : (-(c * f t) : ℝ) = -c / t := by
    simp [f, div_eq_mul_inv]
  simp [habs, harg]

end

end SpherePacking.Integration

end SPPort  -- PORT: see the namespace line
