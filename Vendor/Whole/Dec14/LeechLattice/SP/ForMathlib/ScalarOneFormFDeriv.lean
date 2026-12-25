-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/ScalarOneFormFDeriv.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Calculus.Deriv.Basic  -- PORT: was `public import Mathlib.Analysis.Calculus.Deriv.Basic`
import Mathlib.Analysis.Calculus.Deriv.Mul  -- PORT: was `public import Mathlib.Analysis.Calculus.Deriv.Mul`
import Mathlib.Analysis.Calculus.FDeriv.Basic  -- PORT: was `public import Mathlib.Analysis.Calculus.FDeriv.Basic`
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars  -- PORT: was `public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneForm  -- PORT: was `public import SpherePacking.ForMathlib.ScalarOneForm`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Symmetry of `fderiv` for scalar one-forms

This file proves symmetry lemmas for `fderiv`/`fderivWithin` of `MagicFunction.scalarOneForm`.
They are used to discharge the `dω = 0` hypothesis in Poincaré-lemma based contour deformation
arguments.
-/

namespace SpherePacking.ForMathlib

open MagicFunction

noncomputable section

/-- The `fderiv` of `scalarOneForm f` is symmetric in its two tangent arguments. -/
lemma fderiv_scalarOneForm_symm {f : ℂ → ℂ} {x u v : ℂ}  -- PORT: dropped `public`
    (hfdiff : DifferentiableAt ℂ f x) :
    fderiv ℝ (scalarOneForm f) x u v = fderiv ℝ (scalarOneForm f) x v u := by
  let L : ℂ →L[ℂ] (ℂ →L[ℂ] ℂ) := (ContinuousLinearMap.mul ℂ ℂ).flip
  have hEq : scalarOneForm f = fun z => L (f z) := by
    rfl
  have hωF :
      HasFDerivAt (𝕜 := ℝ) (scalarOneForm f)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L (deriv f x))).restrictScalars ℝ) x := by
    simpa [hEq] using!
      ((hasDerivAt_const x L).clm_apply hfdiff.hasDerivAt).hasFDerivAt.restrictScalars ℝ
  rw [hωF.fderiv]
  simp [L, mul_left_comm, mul_comm]

/-- `fderivWithin`-version of `fderiv_scalarOneForm_symm` on an open set. -/
lemma fderivWithin_scalarOneForm_symm_of_isOpen  -- PORT: dropped `public`
    {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) {x : ℂ} (hx : x ∈ s)
    {u v : ℂ} (hfdiff : DifferentiableAt ℂ f x) :
    fderivWithin ℝ (scalarOneForm f) s x u v = fderivWithin ℝ (scalarOneForm f) s x v u := by
  simpa [fderivWithin_of_mem_nhds (f := scalarOneForm f) (hs.mem_nhds hx)] using
    (fderiv_scalarOneForm_symm (f := f) (x := x) (u := u) (v := v) hfdiff)

end

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
