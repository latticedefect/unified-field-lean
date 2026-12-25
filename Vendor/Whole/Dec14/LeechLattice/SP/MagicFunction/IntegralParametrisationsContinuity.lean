-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/MagicFunction/IntegralParametrisationsContinuity.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Vendor.Whole.Dec14.LeechLattice.SP.MagicFunction.IntegralParametrisations  -- PORT: was `public import SpherePacking.MagicFunction.IntegralParametrisations`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Continuity of integral parametrisations

This file records continuity lemmas for the parametrisations `z₁`--`z₅` and their extensions
`z₁'`--`z₅'`.
-/

namespace MagicFunction.Parametrisations

noncomputable section

open scoped Topology
open Complex Real Set _root_.Complex _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

private lemma continuous_coe_Icc_toComplex :
    Continuous (fun t : Icc (0 : ℝ) 1 => (t : ℂ)) :=
  Complex.continuous_ofReal.comp continuous_subtype_val

/-- The parametrisation `z₁` is continuous on `Icc (0 : ℝ) 1`. -/
lemma continuous_z₁ : Continuous z₁ := by  -- PORT: dropped `public`
  simpa [z₁] using! continuous_const.add (continuous_const.mul continuous_coe_Icc_toComplex)

/-- The extension `z₁' : ℝ → ℂ` is continuous. -/
lemma continuous_z₁' : Continuous z₁' := by  -- PORT: dropped `public`
  change Continuous (IccExtend (zero_le_one) z₁)
  exact continuous_z₁.Icc_extend'

/-- An explicit rewrite of `((pi * I) * z₁' t)` for `t ∈ Icc (0 : ℝ) 1`. -/
lemma pi_I_mul_z₁'_eq_of_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :  -- PORT: dropped `public`
    ((Real.pi : ℂ) * (Complex.I : ℂ)) * z₁' t =
      (-((Real.pi : ℂ) * (Complex.I : ℂ))) - (Real.pi : ℂ) * (t : ℂ) := by
  have hmul :
      ((Real.pi : ℂ) * (Complex.I : ℂ)) * ((Complex.I : ℂ) * (t : ℂ)) =
        -(Real.pi : ℂ) * (t : ℂ) := by
    calc
      ((Real.pi : ℂ) * (Complex.I : ℂ)) * ((Complex.I : ℂ) * (t : ℂ)) =
          (Real.pi : ℂ) * ((Complex.I : ℂ) * (Complex.I : ℂ)) * (t : ℂ) := by ac_rfl
      _ = -(Real.pi : ℂ) * (t : ℂ) := by simp [Complex.I_mul_I]
  have hmain :
      ((Real.pi : ℂ) * (Complex.I : ℂ)) * z₁' t =
        (-((Real.pi : ℂ) * (Complex.I : ℂ))) + (-(Real.pi : ℂ) * (t : ℂ)) := by
    calc
      ((Real.pi : ℂ) * (Complex.I : ℂ)) * z₁' t =
          ((Real.pi : ℂ) * (Complex.I : ℂ)) * (-1 : ℂ) +
            ((Real.pi : ℂ) * (Complex.I : ℂ)) * ((Complex.I : ℂ) * (t : ℂ)) := by
              simp [z₁'_eq_of_mem (t := t) ht, mul_add, mul_assoc]
      _ = (-((Real.pi : ℂ) * (Complex.I : ℂ))) + (-(Real.pi : ℂ) * (t : ℂ)) := by simp [hmul]
  simpa [sub_eq_add_neg] using hmain

/-- The parametrisation `z₂` is continuous on `Icc (0 : ℝ) 1`. -/
lemma continuous_z₂ : Continuous z₂ := by  -- PORT: dropped `public`
  simpa [z₂] using! (continuous_const.add continuous_coe_Icc_toComplex).add continuous_const

/-- The extension `z₂' : ℝ → ℂ` is continuous. -/
lemma continuous_z₂' : Continuous z₂' := by  -- PORT: dropped `public`
  change Continuous (IccExtend (zero_le_one) z₂)
  exact continuous_z₂.Icc_extend'

/-- The parametrisation `z₃` is continuous on `Icc (0 : ℝ) 1`. -/
lemma continuous_z₃ : Continuous z₃ := by  -- PORT: dropped `public`
  simpa [z₃] using! continuous_const.add (continuous_const.mul continuous_coe_Icc_toComplex)

/-- The extension `z₃' : ℝ → ℂ` is continuous. -/
lemma continuous_z₃' : Continuous z₃' := by  -- PORT: dropped `public`
  change Continuous (IccExtend (zero_le_one) z₃)
  exact continuous_z₃.Icc_extend'

/-- The parametrisation `z₄` is continuous on `Icc (0 : ℝ) 1`. -/
lemma continuous_z₄ : Continuous z₄ := by  -- PORT: dropped `public`
  simpa [z₄, sub_eq_add_neg] using!
    (continuous_const.sub continuous_coe_Icc_toComplex).add continuous_const

/-- The extension `z₄' : ℝ → ℂ` is continuous. -/
lemma continuous_z₄' : Continuous z₄' := by  -- PORT: dropped `public`
  change Continuous (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) z₄)
  exact continuous_z₄.Icc_extend'

/-- The parametrisation `z₅` is continuous on `Icc (0 : ℝ) 1`. -/
lemma continuous_z₅ : Continuous z₅ := by  -- PORT: dropped `public`
  simpa [z₅] using! continuous_const.mul continuous_coe_Icc_toComplex

/-- The extension `z₅' : ℝ → ℂ` is continuous. -/
lemma continuous_z₅' : Continuous z₅' := by  -- PORT: dropped `public`
  change Continuous (IccExtend (zero_le_one : (0 : ℝ) ≤ 1) z₅)
  exact continuous_z₅.Icc_extend'

end

end MagicFunction.Parametrisations

end SPPort  -- PORT: see the namespace line
