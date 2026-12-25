-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/Eigen/PermI12ContourDeformation.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.PermI12FourierCurveIntegrals  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Eigen.PermI12FourierCurveIntegrals`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.PermI12Regularity  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Eigen.PermI12Regularity`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.WedgeSetContour  -- PORT: was `import SpherePacking.Contour.MobiusInv.WedgeSetContour`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Contour deformation for the `I₁/I₂` permutation

This file proves the key contour-deformation identity `perm_I12_contour` and uses it to
derive the permutation identities `perm_I₁_I₂` and `perm_I₃_I₄`.
The geometric contour-deformation input is provided by
`SpherePacking/Contour/MobiusInv/WedgeSetContour.lean`.

## Main statements
* `perm_I₁_I₂`
* `perm_I₃_I₄`
-/

open scoped FourierTransform

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace SpherePacking.Dim24.AFourier
open MeasureTheory Set Complex Real Filter _root_.Set _root_.Complex _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval Topology RealInnerProductSpace UpperHalfPlane Manifold _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

open MagicFunction.Parametrisations
open MagicFunction
open scoped Interval

/-- Contour deformation relating the two segment integrals in the `I₁/I₂` permutation argument. -/
lemma perm_I12_contour (r : ℝ) :
    (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
          scalarOneForm (Φ₁_fourier r) z) +
        ∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Φ₁_fourier r) z =
      (∫ᶜ z in Path.segment (1 : ℂ) ((1 : ℂ) + Complex.I),
            scalarOneForm (Φ₃' r) z) +
          ∫ᶜ z in Path.segment ((1 : ℂ) + Complex.I) Complex.I,
            scalarOneForm (Φ₃' r) z := by
  simpa using
    (SpherePacking.perm_I12_contour_mobiusInv_wedgeSet
      (Ψ₁_fourier := Φ₁_fourier)
      (Ψ₁' := Φ₃')
      (Ψ₁_fourier_eq_deriv_mul := by
        intro r z hz
        simpa using (Φ₁_fourier_eq_deriv_mul (r := r) (z := z) hz))
      (closed_ω_wedgeSet := fun r =>
        ⟨diffContOnCl_ω_wedgeSet (r := r), fderivWithin_ω_wedgeSet_symm (r := r)⟩)
      (r := r))

/-- Fourier permutation identity: `𝓕 (I₁ + I₂) = I₃ + I₄`. -/
theorem perm_I₁_I₂ :  -- PORT: dropped `public`
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) (I₁ + I₂ : SchwartzMap ℝ²⁴ ℂ) =
      (I₃ + I₄ : SchwartzMap ℝ²⁴ ℂ) := by
  ext w
  simp only [FourierTransform.fourierCLE_apply, FourierAdd.fourier_add, SchwartzMap.add_apply]
  have hFI₁ :
      (𝓕 I₁) w =
        (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
          scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
    simpa [SchwartzMap.fourier_coe] using (fourier_I₁_eq_curveIntegral (w := w))
  have hFI₂ :
      (𝓕 I₂) w =
        (∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
          scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
    simpa [SchwartzMap.fourier_coe] using (fourier_I₂_eq_curveIntegral (w := w))
  rw [hFI₁, hFI₂]
  rw [perm_I12_contour (r := ‖w‖ ^ 2)]
  simpa [I₃_apply, I₄_apply] using
    (I₃'_add_I₄'_eq_curveIntegral_segments (r := ‖w‖ ^ 2)).symm

/-- Fourier permutation identity: `𝓕 (I₃ + I₄) = I₁ + I₂`. -/
theorem perm_I₃_I₄ :  -- PORT: dropped `public`
    FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) (I₃ + I₄ : SchwartzMap ℝ²⁴ ℂ) =
      (I₁ + I₂ : SchwartzMap ℝ²⁴ ℂ) := by
  have heven : (fun x : ℝ²⁴ ↦ (I₃ + I₄) (-x)) = fun x ↦ (I₃ + I₄) x := by
    funext x
    simp [I₃, I₄, mkRadial]
  have hsymm :
      (FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)).symm (I₃ + I₄) =
        FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) (I₃ + I₄) :=
    fourierTransformCLE_symm_eq_of_even (f := I₃ + I₄) heven
  have h := congrArg (FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)).symm perm_I₁_I₂
  simp_all

end

end SpherePacking.Dim24.AFourier

end SPPort  -- PORT: see the namespace line
