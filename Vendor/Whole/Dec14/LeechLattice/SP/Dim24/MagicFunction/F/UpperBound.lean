-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/UpperBound.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.RealValued  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.RealValued`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Scaled  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Scaled`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Constants  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Constants`
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.LPBound  -- PORT: was `public import SpherePacking.CohnElkies.LPBound`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Upper bound for `SpherePackingConstant 24`

This file proves an upper bound for `SpherePackingConstant 24` via the Cohn-Elkies linear
programming bound, using the scaled auxiliary function `scaledF`.

## Main statement
* `SpherePackingConstant_le_leech_density`
-/

namespace SpherePacking.Dim24

open scoped FourierTransform ENNReal SchwartzMap _root_.ENNReal _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open SchwartzMap Complex Real MeasureTheory Metric _root_.SchwartzMap _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)

/-- Upper bound for `SpherePackingConstant 24` obtained from the Cohn-Elkies LP bound
applied to `scaledF`. -/
theorem SpherePackingConstant_le_leech_density :  -- PORT: dropped `public`
    SpherePackingConstant 24 ≤ ENNReal.ofReal π ^ 12 / (Nat.factorial 12) := by
  /- Apply `LinearProgrammingBound` to `scaledF`, then evaluate the constants. -/
  have scaledF_real : ∀ x : ℝ²⁴, (↑(scaledF x).re : ℂ) = scaledF x := by
    intro x
    simpa [scaledF] using (f_real (x := (2 : ℝ) • x))
  have scaledF_real_fourier :
      ∀ x : ℝ²⁴, (↑((𝓕 scaledF x).re : ℂ)) = (𝓕 scaledF x) := by
    intro x
    have two_ne_zero : (2 : ℝ) ≠ 0 := by norm_num
    let A : ℝ²⁴ ≃ₗ[ℝ] ℝ²⁴ :=
      LinearEquiv.smulOfNeZero (K := ℝ) (M := ℝ²⁴) (2 : ℝ) two_ne_zero
    let y0 : ℝ²⁴ := (((A.symm : ℝ²⁴ ≃ₗ[ℝ] ℝ²⁴).toLinearMap).adjoint x)
    have hscaled : (⇑scaledF : ℝ²⁴ → ℂ) = fun y : ℝ²⁴ => f (A y) := by
      funext y
      simp [scaledF, A]
    have hfun :
        𝓕 (⇑scaledF) x =
          (abs (LinearMap.det (A : ℝ²⁴ →ₗ[ℝ] ℝ²⁴)))⁻¹ • 𝓕 (⇑f) y0 := by
      simpa [hscaled, y0] using
        (SpherePacking.ForMathlib.Fourier.fourier_comp_linearEquiv (A := A) (f := (⇑f)) (w := x))
    have hScaled :
        (𝓕 scaledF x) =
          (abs (LinearMap.det (A : ℝ²⁴ →ₗ[ℝ] ℝ²⁴)))⁻¹ • (𝓕 f y0) := by
      assumption
    have hImF : (𝓕 f y0).im = 0 := by
      have h := f_real_fourier (x := y0)
      have him : (FT f y0).im = 0 := by
        simpa using (congrArg Complex.im h).symm
      assumption
    have hImScaled : (𝓕 scaledF x).im = 0 := by
      have him := congrArg Complex.im hScaled
      simpa [Complex.smul_im, hImF] using him
    apply Complex.ext <;> simp [hImScaled]
  have hLP :
      SpherePackingConstant 24 ≤
        (scaledF 0).re.toNNReal / (𝓕 (⇑scaledF) 0).re.toNNReal *
          volume (ball (0 : ℝ²⁴) (1 / 2 : ℝ)) := by
    simpa using
      (LinearProgrammingBound (d := 24) (f := (scaledF : 𝓢(ℝ²⁴, ℂ)))
        scaledF_ne_zero scaledF_real scaledF_real_fourier
        scaledF_cohnElkies₁ scaledF_cohnElkies₂ (by decide))
  calc
    SpherePackingConstant 24
        ≤ ((2 : ℝ≥0∞) ^ (24 : ℕ)) * volume (ball (0 : ℝ²⁴) (1 / 2 : ℝ)) := by
            simpa [mul_assoc, scaledF_ratio_toNNReal] using hLP
    _ = ENNReal.ofReal π ^ 12 / (Nat.factorial 12) := by
          simpa using twoPow24_mul_volume_ball_half

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
