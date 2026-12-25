-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/a/Eigenfunction/FourierPermutations.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Schwartz.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Schwartz.Basic`
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier  -- PORT: was `public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.PermI5Kernel  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI5Kernel`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.PermI12ContourMain  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12ContourMain`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.PermI12FourierMain  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12FourierMain`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Eigenfunction.PermI12Prelude  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.Eigenfunction.PermI12Prelude`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Fourier Permutations

We show that the Fourier transform permutes the integral pieces defining `a`, and deduce that `a`
is a Fourier eigenfunction.

## Main statements
* `eig_a`
-/

namespace MagicFunction.a.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology
open MagicFunction.a.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap Filter _root_.SchwartzMap _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

section Integral_Permutations

open MeasureTheory Set Complex Real _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

theorem perm_I₁_I₂ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) (I₁ + I₂ : SchwartzMap ℝ⁸ ℂ) =
      (I₃ + I₄ : SchwartzMap ℝ⁸ ℂ) := by
  ext w
  simp only
    [FourierTransform.fourierCLE_apply, FourierAdd.fourier_add, add_apply, I₃_apply, I₄_apply,
      fourier_coe]
  rw [fourier_I₁_eq_curveIntegral (w := w), fourier_I₂_eq_curveIntegral (w := w),
    I₃'_add_I₄'_eq_curveIntegral_segments (r := ‖w‖ ^ 2)]
  simpa using (perm_I12_contour (r := ‖w‖ ^ 2))

-- Should use results from `RadialSchwartz.Radial` to prove the reverse.

theorem perm_₃_I₄ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) (I₃ + I₄ : SchwartzMap ℝ⁸ ℂ) =
      (I₁ + I₂ : SchwartzMap ℝ⁸ ℂ) := by
  rw [← perm_I₁_I₂]
  simpa using radial_inversion (I₁ + I₂) (fun _ => by simp [I₁, I₂])

-- should use fourier_involution and the radial symmetry of I₅
theorem perm_I₆ : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) I₆ = I₅ := by
  simpa [← perm_I₅] using radial_inversion I₅ (fun _ => by
    simp [I₅, schwartzMap_multidimensional_of_schwartzMap_real, compCLM_apply])

end Integral_Permutations

section Eigenfunction

/-- The magic function `a` is invariant under the Fourier transform. -/
theorem eig_a : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) a = a := by  -- PORT: dropped `public`
  rw [a_eq_sum_integrals_SchwartzIntegrals,
    show I₁ + I₂ + I₃ + I₄ + I₅ + I₆ = (I₁ + I₂) + (I₃ + I₄) + I₅ + I₆ by ac_rfl,
    map_add, map_add, map_add, perm_I₁_I₂, perm_I₅, perm_₃_I₄, perm_I₆]
  ac_rfl

end Eigenfunction
end
end MagicFunction.a.Fourier

end SPPort  -- PORT: see the namespace line
