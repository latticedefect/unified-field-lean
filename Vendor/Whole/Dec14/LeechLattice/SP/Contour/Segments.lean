-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Contour/Segments.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Shared segment parametrisations for the `J₁/J₂` permutation developments.

Both the dimension-8 and dimension-24 `b`-eigenfunction proofs use the same four vertical/horizontal
segments in the upper half plane:

* `z₁line`: `-1 → -1 + I`
* `z₂line`: `-1 + I → I`
* `z₃line`: `1 → 1 + I`
* `z₄line`: `1 + I → I`

We centralize their definitions and basic continuity/imag-part facts here to avoid duplicating
boilerplate across dimensions.
-/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Complex.Basic  -- PORT: was `public import Mathlib.Analysis.Complex.Basic`
import Mathlib.Topology.Basic  -- PORT: was `public import Mathlib.Topology.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.MagicFunction.IntegralParametrisations  -- PORT: was `public import SpherePacking.MagicFunction.IntegralParametrisations`

import Mathlib.LinearAlgebra.AffineSpace.AffineMap  -- PORT: was `public import Mathlib.LinearAlgebra.AffineSpace.AffineMap`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

open Set _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval Topology

namespace SpherePacking.Contour

noncomputable section

open MagicFunction.Parametrisations

/-- Parametrization of the segment `-1 → -1 + I` (for `t ∈ [0,1]`). -/
def z₁line (t : ℝ) : ℂ := (-1 : ℂ) + (Complex.I : ℂ) * (t : ℂ)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Parametrization of the segment `-1 + I → I` (for `t ∈ [0,1]`). -/
def z₂line (t : ℝ) : ℂ := (-1 : ℂ) + (t : ℂ) + Complex.I  -- PORT: dropped `@[expose]`, dropped `public`

/-- Parametrization of the segment `1 → 1 + I` (for `t ∈ [0,1]`). -/
def z₃line (t : ℝ) : ℂ := (1 : ℂ) + (Complex.I : ℂ) * (t : ℂ)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Parametrization of the segment `1 + I → I` (for `t ∈ [0,1]`). -/
def z₄line (t : ℝ) : ℂ := (1 : ℂ) - (t : ℂ) + Complex.I  -- PORT: dropped `@[expose]`, dropped `public`

@[simp] lemma z₁line_def (t : ℝ) :  -- PORT: dropped `public`
    z₁line t = (-1 : ℂ) + (Complex.I : ℂ) * (t : ℂ) := rfl

@[simp] lemma z₂line_def (t : ℝ) : z₂line t = (-1 : ℂ) + (t : ℂ) + Complex.I := rfl  -- PORT: dropped `public`

@[simp] lemma z₃line_def (t : ℝ) :  -- PORT: dropped `public`
    z₃line t = (1 : ℂ) + (Complex.I : ℂ) * (t : ℂ) := rfl

@[simp] lemma z₄line_def (t : ℝ) : z₄line t = (1 : ℂ) - (t : ℂ) + Complex.I := rfl  -- PORT: dropped `public`

lemma continuous_z₁line : Continuous z₁line := by  -- PORT: dropped `public`
  exact continuous_const.add (continuous_const.mul Complex.continuous_ofReal)

lemma continuous_z₂line : Continuous z₂line := by  -- PORT: dropped `public`
  exact (continuous_const.add Complex.continuous_ofReal).add continuous_const

lemma z₁line_im (t : ℝ) : (z₁line t).im = t := by simp [z₁line]  -- PORT: dropped `public`

@[simp] lemma z₂line_im (t : ℝ) : (z₂line t).im = 1 := by simp [z₂line, add_assoc]  -- PORT: dropped `public`

lemma z₃line_im (t : ℝ) : (z₃line t).im = t := by simp [z₃line]  -- PORT: dropped `public`

@[simp] lemma z₄line_im (t : ℝ) : (z₄line t).im = 1 := by  -- PORT: dropped `public`
  simp [z₄line, sub_eq_add_neg, add_assoc]

lemma z₁line_im_pos_Ioc {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < (z₁line t).im := by  -- PORT: dropped `public`
  simpa [z₁line_im (t := t)] using ht.1

/-! ### `AffineMap.lineMap` descriptions of the `zⱼline` segments -/

lemma lineMap_z₁line (t : ℝ) :  -- PORT: dropped `public`
    AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) t = z₁line t := by
  simp [AffineMap.lineMap_apply_module', Algebra.smul_def, z₁line, add_comm, mul_comm]

lemma dir_z₁line :  -- PORT: dropped `public`
    ((-1 : ℂ) + Complex.I) - (-1 : ℂ) = (Complex.I : ℂ) := by ring

lemma lineMap_z₂line (t : ℝ) :  -- PORT: dropped `public`
    AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I t = z₂line t := by
  simp [AffineMap.lineMap_apply_module', Algebra.smul_def, z₂line, add_left_comm, add_comm]

lemma dir_z₂line : Complex.I - ((-1 : ℂ) + Complex.I) = (1 : ℂ) := by ring  -- PORT: dropped `public`

lemma lineMap_z₃line (t : ℝ) :  -- PORT: dropped `public`
    AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) t = z₃line t := by
  simp [AffineMap.lineMap_apply_module', Algebra.smul_def, z₃line, add_comm, mul_comm]

lemma dir_z₃line :  -- PORT: dropped `public`
    ((1 : ℂ) + Complex.I) - (1 : ℂ) = (Complex.I : ℂ) := by ring

lemma lineMap_z₄line (t : ℝ) :  -- PORT: dropped `public`
    AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I t = z₄line t := by
  simp [AffineMap.lineMap_apply_module', Algebra.smul_def, z₄line, sub_eq_add_neg, add_left_comm,
    add_comm]

lemma dir_z₄line : Complex.I - ((1 : ℂ) + Complex.I) = (-1 : ℂ) := by ring  -- PORT: dropped `public`

/-! ### Matching `MagicFunction.Parametrisations.zⱼ'` with `zⱼline` on `[0,1]` -/

lemma z₁'_eq_z₁line (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z₁' t = z₁line t := by  -- PORT: dropped `public`
  simpa [z₁line, mul_assoc, mul_left_comm, mul_comm] using (z₁'_eq_of_mem (t := t) ht)

lemma z₂'_eq_z₂line (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z₂' t = z₂line t := by  -- PORT: dropped `public`
  simpa [z₂line, add_assoc] using (z₂'_eq_of_mem (t := t) ht)

lemma z₃'_eq_z₃line (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z₃' t = z₃line t := by  -- PORT: dropped `public`
  simpa [z₃line, mul_assoc, mul_left_comm, mul_comm] using (z₃'_eq_of_mem (t := t) ht)

lemma z₄'_eq_z₄line (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z₄' t = z₄line t := by  -- PORT: dropped `public`
  simpa [z₄line, sub_eq_add_neg, add_assoc] using (z₄'_eq_of_mem (t := t) ht)

/-! ### `AffineMap.lineMap` equals `zⱼ'` on `[0,1]` -/

lemma lineMap_z₁_eq_z₁' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :  -- PORT: dropped `public`
    AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) t = z₁' t := by
  simpa [lineMap_z₁line (t := t)] using (z₁'_eq_z₁line (t := t) ht).symm

lemma lineMap_z₂_eq_z₂' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :  -- PORT: dropped `public`
    AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I t = z₂' t := by
  simpa [lineMap_z₂line (t := t)] using (z₂'_eq_z₂line (t := t) ht).symm

lemma lineMap_z₃_eq_z₃' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :  -- PORT: dropped `public`
    AffineMap.lineMap (1 : ℂ) ((1 : ℂ) + Complex.I) t = z₃' t := by
  simpa [lineMap_z₃line (t := t)] using (z₃'_eq_z₃line (t := t) ht).symm

lemma lineMap_z₄_eq_z₄' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :  -- PORT: dropped `public`
    AffineMap.lineMap ((1 : ℂ) + Complex.I) Complex.I t = z₄' t := by
  simpa [lineMap_z₄line (t := t)] using (z₄'_eq_z₄line (t := t) ht).symm

/-! ### Convenience lemmas for the left-side segments -/

@[simp] lemma z₁line_add_one (t : ℝ) : z₁line t + 1 = (Complex.I : ℂ) * (t : ℂ) := by  -- PORT: dropped `public`
  simp [z₁line, add_left_comm, add_comm]

@[simp] lemma z₂line_add_one (t : ℝ) : z₂line t + 1 = (t : ℂ) + Complex.I := by  -- PORT: dropped `public`
  simp [z₂line, add_left_comm, add_comm]

end

end SpherePacking.Contour

/-!
### Non-vanishing facts for the left-side segments

Several contour-change arguments require that the two left-side segments avoid `0` so that
`mobiusInv z = -z⁻¹` is well-defined.
These lemmas used to live in `SpherePacking/Contour/Segments.lean`; we keep them here to reduce
file count.
-/

namespace SpherePacking

open Complex Real Set _root_.Complex _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval

noncomputable section

private lemma ne_zero_of_re_ne_zero {z : ℂ} (hre : z.re ≠ 0) : z ≠ 0 :=
  fun hz => hre (by simpa using congrArg Complex.re hz)

private lemma ne_zero_of_im_ne_zero {z : ℂ} (him : z.im ≠ 0) : z ≠ 0 :=
  fun hz => him (by simpa using congrArg Complex.im hz)

lemma segment_z₁_ne_zero (t : Set.Icc (0 : ℝ) 1) :  -- PORT: dropped `public`
    (AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + Complex.I) (t : ℝ)) ≠ 0 := by
  refine ne_zero_of_re_ne_zero (by simp [Contour.lineMap_z₁line, Contour.z₁line])

lemma segment_z₂_ne_zero (t : Set.Icc (0 : ℝ) 1) :  -- PORT: dropped `public`
    (AffineMap.lineMap ((-1 : ℂ) + Complex.I) Complex.I (t : ℝ)) ≠ 0 := by
  refine ne_zero_of_im_ne_zero (by simp [Contour.lineMap_z₂line, Contour.z₂line])

end

end SpherePacking

end SPPort  -- PORT: see the namespace line
