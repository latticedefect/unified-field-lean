-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/b/Eigenfunction/FourierPermutations.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ12ContourDeformation  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12ContourDeformation`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Schwartz.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.b.Schwartz.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ12CurveIntegrals  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12CurveIntegrals`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ12FourierJ1  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12FourierJ1`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ12FourierJ2  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ12FourierJ2`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.b.Eigenfunction.PermJ5  -- PORT: was `import SpherePacking.Dim8.MagicFunction.b.Eigenfunction.PermJ5`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.PermJ12Fourier  -- PORT: was `import SpherePacking.Contour.PermJ12Fourier`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.GaussianFourierCommon  -- PORT: was `import SpherePacking.ForMathlib.GaussianFourierCommon`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Fourier permutations for `b`

This file combines contour permutation identities for the integrals defining `b` to show that `b`
is a `(-1)`-eigenfunction of the Fourier transform on `EuclideanSpace ℝ (Fin 8)`.

## Main statement
* `eig_b`
-/

namespace MagicFunction.b.Fourier

noncomputable section

open scoped FourierTransform RealInnerProductSpace Topology

open MagicFunction.b.SchwartzIntegrals MagicFunction.FourierEigenfunctions SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

section Integral_Permutations

open scoped Real

open Set Complex Real MeasureTheory MagicFunction.Parametrisations intervalIntegral _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

theorem perm_J₁_J₂ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) ((J₁ : SchwartzMap ℝ⁸ ℂ) + J₂) =
      -((J₃ : SchwartzMap ℝ⁸ ℂ) + J₄) := by
  refine SpherePacking.Contour.perm_J₁_J₂_of
      (J₁ := (J₁ : SchwartzMap ℝ⁸ ℂ))
      (J₂ := J₂)
      (J₃ := (J₃ : SchwartzMap ℝ⁸ ℂ))
      (J₄ := J₄)
      (Ψ₁_fourier := Ψ₁_fourier)
      (Ψ₁' := Ψ₁')
      (h := by
        refine ⟨perm_J12_contour, ?_, ?_, ?_⟩
        · intro w
          simpa [SchwartzMap.fourier_coe] using (fourier_J₁_eq_curveIntegral (w := w))
        · intro w
          simpa [SchwartzMap.fourier_coe] using (fourier_J₂_eq_curveIntegral (w := w))
        · intro w
          simpa [J₃_apply, J₄_apply, add_assoc, add_left_comm, add_comm] using
            (J₃'_add_J₄'_eq_curveIntegral_segments (r := ‖w‖ ^ (2 : ℕ))).symm)

theorem perm_₃_J₄ :
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) ((J₃ : SchwartzMap ℝ⁸ ℂ) + J₄) =
      -((J₁ : SchwartzMap ℝ⁸ ℂ) + J₂) := by
  let FT := FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ)
  have hsymm : FT.symm ((J₃ : SchwartzMap ℝ⁸ ℂ) + J₄) = FT ((J₃ : SchwartzMap ℝ⁸ ℂ) + J₄) := by
    ext x
    simp only [FT, FourierTransform.fourierCLE_symm_apply, FourierTransform.fourierCLE_apply,
      fourier_coe, fourierInv_coe, fourierInv_eq_fourier_comp_neg]
    have h : (fun y : ℝ⁸ ↦ (J₃ + J₄) (-y)) = fun y ↦ (J₃ + J₄) y := by
      funext y
      simp [J₃, J₄, schwartzMap_multidimensional_of_schwartzMap_real, compCLM_apply]
    rw [h]
  simpa [FT] using
    SpherePacking.Contour.perm_J₃_J₄_of
      (J₁ := (J₁ : SchwartzMap ℝ⁸ ℂ))
      (J₂ := J₂)
      (J₃ := (J₃ : SchwartzMap ℝ⁸ ℂ))
      (J₄ := J₄)
      (hsymm := hsymm)
      (perm_J₁_J₂ := perm_J₁_J₂)

end Integral_Permutations

section Eigenfunction

/--
The Schwartz function `b` is a `(-1)`-eigenfunction of the Fourier transform on `ℝ⁸`.
-/
theorem eig_b : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) b = -b := by  -- PORT: dropped `public`
  rw [b_eq_sum_integrals_SchwartzIntegrals]
  have hrw : J₁ + J₂ + J₃ + J₄ + J₅ + J₆ = (J₁ + J₂) + (J₃ + J₄) + J₅ + J₆ := by ac_rfl
  rw [hrw, map_add, map_add, map_add, perm_J₁_J₂, perm_J₅, perm_₃_J₄, perm_J₆]
  abel

end Eigenfunction

end

end MagicFunction.b.Fourier

end SPPort  -- PORT: see the namespace line
