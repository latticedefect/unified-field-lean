-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Contour/MobiusInv/LineMap.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Calculus.ContDiff.Operations  -- PORT: was `public import Mathlib.Analysis.Calculus.ContDiff.Operations`
import Mathlib.Order.LatticeIntervals  -- PORT: was `public import Mathlib.Order.LatticeIntervals`

import Mathlib.Tactic.FunProp

import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.Basic  -- PORT: was `public import SpherePacking.Contour.MobiusInv.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Smoothness of Mobius homotopies

This file proves a smoothness lemma for the affine homotopy map used in Poincare-lemma arguments.
We linearly interpolate between `mobiusInv (lineMap p0 p1 t)` and `lineMap q0 q1 t`,
assuming the inner segment avoids `0`.

This lemma is shared by the dim-8 and dim-24 contour deformation developments.
-/

namespace SpherePacking

noncomputable section

/--
`C^2` smoothness of the homotopy map
`(x,y) ↦ lineMap (mobiusInv (lineMap p0 p1 y)) (lineMap q0 q1 y) x`
on the unit square, assuming `lineMap p0 p1 y ≠ 0` throughout.
-/
lemma contDiffOn_lineMap_mobiusInv_lineMap (p0 p1 q0 q1 : ℂ)  -- PORT: dropped `public`
    (hne : ∀ xy ∈ Set.Icc (0 : ℝ × ℝ) 1, (AffineMap.lineMap p0 p1 xy.2) ≠ 0) :
    ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ =>
        (AffineMap.lineMap (k := ℝ)
            (mobiusInv (AffineMap.lineMap p0 p1 xy.2))
            (AffineMap.lineMap q0 q1 xy.2)) xy.1)
      (Set.Icc (0 : ℝ × ℝ) 1) := by
  have hline (a b : ℂ) :
      ContDiffOn ℝ 2 (fun xy => AffineMap.lineMap a b xy.2) (Set.Icc (0 : ℝ × ℝ) 1) := by
    simpa [AffineMap.lineMap_apply_module] using (by
      fun_prop :
        ContDiffOn ℝ 2 (fun xy => (1 - xy.2) • a + xy.2 • b) (Set.Icc (0 : ℝ × ℝ) 1))
  have hA :
      ContDiffOn ℝ 2
        (fun xy : ℝ × ℝ => mobiusInv (AffineMap.lineMap p0 p1 xy.2))
        (Set.Icc (0 : ℝ × ℝ) 1) := by simpa [mobiusInv] using ((hline p0 p1).inv hne).neg
  simpa [AffineMap.lineMap_apply_module] using
    ((by fun_prop : ContDiffOn ℝ 2 (fun xy => (1 : ℝ) - xy.1) (Set.Icc (0 : ℝ × ℝ) 1)).smul
        hA).add
      ((by fun_prop : ContDiffOn ℝ 2 (fun xy => xy.1) (Set.Icc (0 : ℝ × ℝ) 1)).smul
        (hline q0 q1))

end

end SpherePacking

end SPPort  -- PORT: see the namespace line
