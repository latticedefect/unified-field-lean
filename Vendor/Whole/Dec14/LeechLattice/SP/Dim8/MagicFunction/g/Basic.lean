-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/g/Basic.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/

-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Schwartz.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Schwartz.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Schwartz.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.b.Schwartz.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.FourierPermutations  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.FourierPermutations`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.SpecialValues  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.SpecialValues`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.FourierPermutations  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.FourierPermutations`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.SpecialValues  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.SpecialValues`
import Vendor.Whole.Dec14.LeechLattice.SP.Tactic.NormNumI  -- PORT: was `import SpherePacking.Tactic.NormNumI`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Viazovska's Magic Function (`g`)

Defines Viazovska's magic function `g` and its normalization at `0`.
-/

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

open SchwartzMap Complex Real MagicFunction.FourierEigenfunctions MagicFunction.a.SpecialValues _root_.SchwartzMap _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
  MagicFunction.b.SpecialValues

noncomputable section

/-- The Magic Function, `g`. -/
def g : 𝓢(ℝ⁸, ℂ) := ((π * I) / 8640) • a - (I / (240 * π)) • b  -- PORT: dropped `@[expose]`, dropped `public`

/-- Normalization of `g` at the origin. -/
theorem g_zero : g 0 = 1 := by  -- PORT: dropped `public`
  simp [g, a_zero, b_zero, sub_eq_add_neg, smul_eq_mul, div_eq_mul_inv]
  field_simp [show (π : ℂ) ≠ 0 by exact_mod_cast pi_ne_zero]; ring_nf; norm_num1

/-- Normalization of the Fourier transform of `g` at the origin. -/
theorem fourier_g_zero : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g 0 = 1 := by  -- PORT: dropped `public`
  -- Use linearity + eigenfunction identities, then evaluate at `0`.
  simp only [g, map_sub, map_smul, MagicFunction.a.Fourier.eig_a, MagicFunction.b.Fourier.eig_b,
    sub_apply, smul_apply, smul_eq_mul]
  simp [a_zero, b_zero, sub_eq_add_neg, div_eq_mul_inv]
  field_simp [show (π : ℂ) ≠ 0 by exact_mod_cast pi_ne_zero]; ring_nf; norm_num1

/-- Port helper (not in Math Inc's source): the Fourier transform of `g` in terms of `a` and `b`
(moved here from `CohnElkies/IntegralB`, where instance synthesis for `fourierCLE` fails). -/
theorem fourier_g_eq :  -- PORT: dropped `public`
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g =
      ((↑π * I) / 8640) • a + (I / (240 * (↑π))) • b := by
  simp [g, map_sub, map_smul, MagicFunction.a.Fourier.eig_a, MagicFunction.b.Fourier.eig_b,
    -FourierTransform.fourierCLE_apply]

/-- The values `g 0` and `𝓕 g 0` agree. -/
theorem g_zero_eq_fourier_g_zero :  -- PORT: dropped `public`
    g 0 = FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g 0 := by
  rw [g_zero, fourier_g_zero]

end

end SPPort  -- PORT: see the namespace line
