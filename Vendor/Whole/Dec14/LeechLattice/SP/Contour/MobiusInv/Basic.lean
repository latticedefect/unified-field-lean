-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Contour/MobiusInv/Basic.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Complex.Basic  -- PORT: was `public import Mathlib.Analysis.Complex.Basic`
import Mathlib.Analysis.Calculus.Deriv.Inv  -- PORT: was `public import Mathlib.Analysis.Calculus.Deriv.Inv`
import Mathlib.Analysis.Calculus.FDeriv.Mul  -- PORT: was `public import Mathlib.Analysis.Calculus.FDeriv.Mul`
import Mathlib.LinearAlgebra.AffineSpace.AffineMap  -- PORT: was `public import Mathlib.LinearAlgebra.AffineSpace.AffineMap`

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Mobius inversion

Basic API for the Mobius inversion map `z ↦ -z⁻¹` used throughout the project.

This module defines `SpherePacking.mobiusInv` and records elementary algebraic and derivative
facts, so downstream contour developments do not duplicate wrapper lemmas.
-/

namespace SpherePacking

noncomputable section

/-- The Mobius inversion map `z ↦ -z⁻¹`. -/
def mobiusInv (z : ℂ) : ℂ := -z⁻¹  -- PORT: dropped `@[expose]`, dropped `public`

/-- Algebraic simplification of `mobiusInv z - 1`. -/
lemma mobiusInv_sub_one (z : ℂ) (hz0 : z ≠ 0) :  -- PORT: dropped `public`
    mobiusInv z - 1 = -(z + 1) / z := by
  simp [mobiusInv, sub_eq_add_neg, div_eq_mul_inv, hz0, add_mul]

/-- Imaginary part of `mobiusInv z` in terms of `z.im` and `‖z‖^2`. -/
lemma mobiusInv_im (z : ℂ) : (mobiusInv z).im = z.im / Complex.normSq z := by  -- PORT: dropped `public`
  simp [mobiusInv, Complex.inv_im, div_eq_mul_inv]

/-- If `z` is in the upper half-plane, then so is `mobiusInv z`. -/
lemma mobiusInv_im_pos (z : ℂ) (hz : 0 < z.im) : 0 < (mobiusInv z).im := by  -- PORT: dropped `public`
  simpa [mobiusInv_im] using div_pos hz (Complex.normSq_pos.2 (fun hz0 => hz.ne' (by simp [hz0])))

/-- Complex derivative of `mobiusInv`. -/
lemma deriv_mobiusInv (z : ℂ) :  -- PORT: dropped `public`
    deriv mobiusInv z = (1 : ℂ) / z ^ (2 : ℕ) := by
  simp [show mobiusInv = (fun z : ℂ => -z⁻¹) from rfl, deriv_inv, div_eq_mul_inv]

/-- Real Fréchet derivative of `mobiusInv` at a nonzero point. -/
lemma hasFDerivAt_mobiusInv_real (z : ℂ) (hz : z ≠ 0) :  -- PORT: dropped `public`
    HasFDerivAt (𝕜 := ℝ) mobiusInv (ContinuousLinearMap.mulLeftRight ℝ ℂ z⁻¹ z⁻¹) z := by
  exact (hasFDerivAt_inv' (𝕜 := ℝ) (R := ℂ) hz).neg.congr_fderiv (by rw [neg_neg])

/-- Derivative of `mobiusInv` composed with a line segment `AffineMap.lineMap a b`. -/
lemma hasDerivAt_mobiusInv_comp_lineMap (a b : ℂ) (t : ℝ)  -- PORT: dropped `public`
    (h0 : AffineMap.lineMap a b t ≠ 0) :
    HasDerivAt (fun s : ℝ => mobiusInv (AffineMap.lineMap a b s))
      ((b - a) / (AffineMap.lineMap a b t) ^ (2 : ℕ)) t := by
  have h := (hasFDerivAt_mobiusInv_real (z := AffineMap.lineMap a b t) h0).comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := a) (b := b) (x := t))
  exact h.congr_deriv (by simp [div_eq_mul_inv, pow_two]; ring)

end

end SpherePacking

end SPPort  -- PORT: see the namespace line
