-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Contour/MobiusInv/WedgeSet.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Vendor.Whole.Dec14.LeechLattice.SP.Basic.Domains.WedgeSet  -- PORT: was `public import SpherePacking.Basic.Domains.WedgeSet`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.Segments  -- PORT: was `import SpherePacking.Contour.Segments`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.Basic  -- PORT: was `public import SpherePacking.Contour.MobiusInv.Basic`

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Mobius inversion preserves `wedgeSet` on two segments

This file proves membership of `mobiusInv` along the two line segments
`-1 → -1 + I` and `-1 + I → I` in the wedge domain `wedgeSet`.

These lemmas are used in the dim-8 and dim-24 contour deformation developments (I12/J12 variants)
to keep affine homotopies inside `wedgeSet`.
-/

namespace SpherePacking

noncomputable section

private lemma mobiusInv_re_im (x y : ℝ) :
    (-( ((x : ℂ) + Complex.I * (y : ℂ)) )⁻¹ : ℂ).re = (-x) / (x ^ 2 + y ^ 2) ∧
      (-( ((x : ℂ) + Complex.I * (y : ℂ)) )⁻¹ : ℂ).im = y / (x ^ 2 + y ^ 2) := by
  constructor <;>
    simp [Complex.inv_re, Complex.inv_im, Complex.normSq, pow_two, neg_div]

/-- Along `-1 → -1 + I`, the Mobius inversion map lands in `wedgeSet`. -/
lemma mobiusInv_lineMap_z₁_mem_wedgeSet  -- PORT: dropped `public`
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    mobiusInv (AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) t) ∈ wedgeSet := by
  simpa [SpherePacking.Contour.lineMap_z₁line (t := t)] using
    (show mobiusInv (SpherePacking.Contour.z₁line t) ∈ wedgeSet from by
      have hdenom : 0 < (1 + t ^ 2 : ℝ) := by positivity
      have hre : (mobiusInv (SpherePacking.Contour.z₁line t)).re = 1 / (1 + t ^ 2) := by
        simpa [SpherePacking.Contour.z₁line, mobiusInv, pow_two, add_assoc, add_comm,
          add_left_comm] using (mobiusInv_re_im (-1) t).1
      have him : (mobiusInv (SpherePacking.Contour.z₁line t)).im = t / (1 + t ^ 2) := by
        simpa [SpherePacking.Contour.z₁line, mobiusInv, pow_two, add_assoc, add_comm,
          add_left_comm] using (mobiusInv_re_im (-1) t).2
      refine (wedgeSet_iff (z := mobiusInv (SpherePacking.Contour.z₁line t))).2 ?_
      refine ⟨?_, ?_⟩
      · rw [him]
        exact div_pos ht0 hdenom
      · constructor <;> (rw [hre, him]; field_simp [hdenom.ne']; nlinarith [ht0, ht1]))

/-- Along `-1 + I → I`, the Mobius inversion map lands in `wedgeSet`. -/
lemma mobiusInv_lineMap_z₂_mem_wedgeSet  -- PORT: dropped `public`
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    mobiusInv (AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I t) ∈ wedgeSet := by
  simpa [SpherePacking.Contour.lineMap_z₂line (t := t)] using
    (show mobiusInv (SpherePacking.Contour.z₂line t) ∈ wedgeSet from by
      set x : ℝ := t - 1
      have hdenom : 0 < (x ^ 2 + 1 : ℝ) := by positivity
      have hre : (mobiusInv (SpherePacking.Contour.z₂line t)).re = (1 - t) / (x ^ 2 + 1) := by
        simpa [SpherePacking.Contour.z₂line, x, sub_eq_add_neg, add_assoc, add_left_comm,
          add_comm, mobiusInv, pow_two] using (mobiusInv_re_im x 1).1
      have him : (mobiusInv (SpherePacking.Contour.z₂line t)).im = 1 / (x ^ 2 + 1) := by
        simpa [SpherePacking.Contour.z₂line, x, sub_eq_add_neg, add_assoc, add_left_comm,
          add_comm, mobiusInv, pow_two] using (mobiusInv_re_im x 1).2
      refine (wedgeSet_iff (z := mobiusInv (SpherePacking.Contour.z₂line t))).2 ?_
      refine ⟨?_, ?_⟩
      · rw [him]
        exact (one_div_pos.2 hdenom)
      · constructor <;> (rw [hre, him]; field_simp [hdenom.ne']; nlinarith [ht0, ht1, x]))

end

end SpherePacking

end SPPort  -- PORT: see the namespace line
