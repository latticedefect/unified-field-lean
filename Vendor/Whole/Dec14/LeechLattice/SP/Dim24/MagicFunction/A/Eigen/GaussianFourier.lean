-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/Eigen/GaussianFourier.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.Prelude  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Eigen.Prelude`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Gaussian Fourier lemmas

This file contains small Fourier-transform identities for Gaussians in dimension `24`
used in the permutation arguments.

## Main statements
* `fourierTransformCLE_symm_eq_of_even`
* `zpow_neg_twelve_mul_pow_twelve`
-/

open scoped SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace SpherePacking.Dim24.AFourier

noncomputable section


/-- For an even Schwartz function, the inverse Fourier transform equals the Fourier transform. -/
lemma fourierTransformCLE_symm_eq_of_even (f : 𝓢(ℝ²⁴, ℂ))  -- PORT: dropped `public`
    (heven : (fun x : ℝ²⁴ ↦ f (-x)) = fun x ↦ f x) :
    (FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)).symm f =
      FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) f := by
  ext x
  simp [FourierTransform.fourierCLE_symm_apply, FourierTransform.fourierCLE_apply,
    SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg, heven]

/-- A zpow/pow cancellation used when simplifying Gaussian prefactors. -/
lemma zpow_neg_twelve_mul_pow_twelve (s : ℝ) (hs : s ≠ 0) :  -- PORT: dropped `public`
    ((s ^ (-12 : ℤ)) : ℂ) * (s ^ 12 : ℂ) = 1 := by
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  simpa using (zpow_add₀ hsC (-12 : ℤ) (12 : ℤ)).symm

end

end SpherePacking.Dim24.AFourier

end SPPort  -- PORT: see the namespace line
