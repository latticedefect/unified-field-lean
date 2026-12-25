-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/ScalarOneFormDiffContOnCl.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Complex.Basic  -- PORT: was `public import Mathlib.Analysis.Complex.Basic`
import Mathlib.Analysis.Calculus.DiffContOnCl  -- PORT: was `public import Mathlib.Analysis.Calculus.DiffContOnCl`
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps  -- PORT: was `public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.ScalarOneForm  -- PORT: was `public import SpherePacking.ForMathlib.ScalarOneForm`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# `DiffContOnCl` for scalar one-forms

This file packages a common step in contour deformation arguments: the construction
`F ↦ MagicFunction.scalarOneForm F` preserves `DiffContOnCl`.
-/

namespace SpherePacking.ForMathlib

noncomputable section

lemma diffContOnCl_smulRight_one {F : ℂ → ℂ} {s : Set ℂ} (hF : DiffContOnCl ℝ F s) :
    DiffContOnCl ℝ (fun z : ℂ => (ContinuousLinearMap.id ℂ ℂ).smulRight (F z)) s := by
  let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ
  simpa [L] using! (L.differentiable.comp_diffContOnCl (g := F) (t := s) hF)

/-- If `F` is `DiffContOnCl` on `s`, then the associated scalar one-form is `DiffContOnCl` on `s`.
-/
lemma diffContOnCl_scalarOneForm {F : ℂ → ℂ} {s : Set ℂ} (hF : DiffContOnCl ℝ F s) :  -- PORT: dropped `public`
    DiffContOnCl ℝ (MagicFunction.scalarOneForm F) s := by
  simpa [MagicFunction.scalarOneForm] using! diffContOnCl_smulRight_one hF

end

end SpherePacking.ForMathlib

end SPPort  -- PORT: see the namespace line
