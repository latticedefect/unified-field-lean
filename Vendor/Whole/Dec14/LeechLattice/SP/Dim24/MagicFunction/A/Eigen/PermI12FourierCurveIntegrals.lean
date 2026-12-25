-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/Eigen/PermI12FourierCurveIntegrals.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.PermI12CurveIntegrals  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Eigen.PermI12CurveIntegrals`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.PermI12ProductIntegrability  -- PORT: was `import SpherePacking.Dim24.MagicFunction.A.Eigen.PermI12ProductIntegrability`
import Vendor.Whole.Dec14.LeechLattice.SP.Integration.Measure  -- PORT: was `import SpherePacking.Integration.Measure`
import Vendor.Whole.Dec14.LeechLattice.SP.Integration.FubiniIoc01  -- PORT: was `import SpherePacking.Integration.FubiniIoc01`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Fourier transforms of `I₁` and `I₂` as curve integrals

This file expresses the Fourier transforms of the Schwartz functions `I₁` and `I₂` as contour
integrals of `Φ₁_fourier` along the two segments forming the path from `-1` to `i`.

## Main statements
* `fourier_I₁_eq_curveIntegral`
* `fourier_I₂_eq_curveIntegral`
-/

open scoped FourierTransform
open Complex Real _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace SpherePacking.Dim24.AFourier
open MeasureTheory Set Complex Real Filter _root_.Set _root_.Complex _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open SpherePacking.Integration
open SpherePacking.Contour
open scoped Interval Topology RealInnerProductSpace UpperHalfPlane Manifold _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

open MagicFunction.Parametrisations
open MagicFunction
open scoped Interval


/-- The Fourier transform of `I₁` as a contour integral along the segment from `-1` to `-1 + i`. -/
lemma fourier_I₁_eq_curveIntegral (w : ℝ²⁴) :  -- PORT: dropped `public`
    𝓕 (I₁ : ℝ²⁴ → ℂ) w =
      (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + Complex.I),
        scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
  rw [fourier_eq' (I₁ : ℝ²⁴ → ℂ) w]
  simp only [smul_eq_mul, I₁_apply, mul_assoc]
  have hI₁' (x : ℝ²⁴) :
      RealIntegrals.I₁' (‖x‖ ^ 2) =
        ∫ t in Ioc (0 : ℝ) 1, (I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t) := by
    rw [I₁'_eq_curveIntegral_segment (r := ‖x‖ ^ 2)]
    rw [curveIntegral_segment (ω := scalarOneForm (Φ₁' (‖x‖ ^ 2))) (-1 : ℂ) ((-1 : ℂ) + I)]
    rw [intervalIntegral.integral_of_le
      (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := 1) (by norm_num)]
    have hdir : (((-1 : ℂ) + I) - (-1 : ℂ)) = (I : ℂ) :=
      SpherePacking.Contour.dir_z₁line
    simp [scalarOneForm_apply, z₁line, hdir,
      SpherePacking.Contour.lineMap_z₁line]
  have hmul :
      (fun x : ℝ²⁴ ↦
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
            (∫ t in Ioc (0 : ℝ) 1, (I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t))) =
        fun x : ℝ²⁴ ↦
          ∫ t in Ioc (0 : ℝ) 1,
            cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * ((I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t)) := by
    funext x
    simpa [μIoc01] using
      (MeasureTheory.integral_const_mul (μ := μIoc01)
        (r := cexp (↑(-2 * (π * ⟪x, w⟫)) * I))
        (f := fun t : ℝ ↦ (I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t))).symm
  let f : ℝ²⁴ → ℝ → ℂ := fun x t => permI1Kernel w (x, t)
  let g : ℝ → ℂ := fun t : ℝ => (I : ℂ) * Φ₁_fourier (‖w‖ ^ 2) (z₁line t)
  have hint : Integrable (Function.uncurry f) ((volume : Measure ℝ²⁴).prod μIoc01) := by
    have hint' : Integrable (permI1Kernel w) ((volume : Measure ℝ²⁴).prod μIoc01) :=
      integrable_permI1Kernel (w := w)
    simpa [f, Function.uncurry] using! hint'  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
  have hswapEq :
      (∫ x : ℝ²⁴, ∫ t : ℝ, f x t ∂μIoc01) = ∫ t : ℝ, g t ∂μIoc01 := by
    refine
      SpherePacking.Integration.integral_integral_swap_muIoc01 (V := ℝ²⁴) (f := f) (g := g) hint
        ?_
    intro t ht
    simpa [f, g] using (integral_permI1Kernel_x (w := w) (t := t) ht)
  have hcurve :
      (∫ t : ℝ, g t ∂μIoc01) =
        (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + I),
          scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
    have hzline :
        ∀ t : ℝ, AffineMap.lineMap (-1 : ℂ) ((-1 : ℂ) + I) t = z₁line t := by
      intro t
      simpa using (SpherePacking.Contour.lineMap_z₁line (t := t))
    simpa [g, SpherePacking.Contour.dir_z₁line] using
      (SpherePacking.Integration.integral_dir_mul_muIoc01_eq_curveIntegral_segment
        (F := Φ₁_fourier (‖w‖ ^ 2)) (a := (-1 : ℂ)) (b := (-1 : ℂ) + I) (zline := z₁line) hzline)
  calc
    (∫ x : ℝ²⁴,
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * RealIntegrals.I₁' (‖x‖ ^ 2)) =
        ∫ x : ℝ²⁴,
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
            (∫ t in Ioc (0 : ℝ) 1, (I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t)) := by
          refine MeasureTheory.integral_congr_ae ?_
          refine ae_of_all _ ?_
          intro x
          simp [hI₁' x, mul_assoc]
    _ =
        ∫ x : ℝ²⁴, ∫ t in Ioc (0 : ℝ) 1,
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * ((I : ℂ) * Φ₁' (‖x‖ ^ 2) (z₁line t)) := by
          exact congrArg (fun F : ℝ²⁴ → ℂ => ∫ x : ℝ²⁴, F x) hmul
    _ = ∫ x : ℝ²⁴, ∫ t : ℝ, f x t ∂μIoc01 := by
          simp [f, permI1Kernel, μIoc01, mul_assoc]
    _ = ∫ t : ℝ, g t ∂μIoc01 := hswapEq
    _ =
        (∫ᶜ z in Path.segment (-1 : ℂ) ((-1 : ℂ) + I),
          scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := hcurve

/-- The Fourier transform of `I₂` as a contour integral along the segment from `-1 + i` to `i`. -/
lemma fourier_I₂_eq_curveIntegral (w : ℝ²⁴) :  -- PORT: dropped `public`
    𝓕 (I₂ : ℝ²⁴ → ℂ) w =
      (∫ᶜ z in Path.segment ((-1 : ℂ) + Complex.I) Complex.I,
        scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
  rw [fourier_eq' (I₂ : ℝ²⁴ → ℂ) w]
  simp only [smul_eq_mul, I₂_apply, mul_assoc]
  have hI₂' (x : ℝ²⁴) :
      RealIntegrals.I₂' (‖x‖ ^ 2) =
        ∫ t in Ioc (0 : ℝ) 1, Φ₁' (‖x‖ ^ 2) (z₂line t) := by
    rw [I₂'_eq_curveIntegral_segment (r := ‖x‖ ^ 2)]
    rw [curveIntegral_segment (ω := scalarOneForm (Φ₁' (‖x‖ ^ 2))) ((-1 : ℂ) + I) I]
    rw [intervalIntegral.integral_of_le
      (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := 1) (by norm_num)]
    have hdir : (I - ((-1 : ℂ) + I)) = (1 : ℂ) := SpherePacking.Contour.dir_z₂line
    simp [scalarOneForm_apply, z₂line, hdir, SpherePacking.Contour.lineMap_z₂line]
  have hmul :
      (fun x : ℝ²⁴ ↦
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
            (∫ t in Ioc (0 : ℝ) 1, Φ₁' (‖x‖ ^ 2) (z₂line t))) =
        fun x : ℝ²⁴ ↦
          ∫ t in Ioc (0 : ℝ) 1,
            cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * (Φ₁' (‖x‖ ^ 2) (z₂line t)) := by
    funext x
    simpa [μIoc01] using
      (MeasureTheory.integral_const_mul (μ := μIoc01)
        (r := cexp (↑(-2 * (π * ⟪x, w⟫)) * I))
        (f := fun t : ℝ ↦ Φ₁' (‖x‖ ^ 2) (z₂line t))).symm
  let f : ℝ²⁴ → ℝ → ℂ := fun x t => permI2Kernel w (x, t)
  let g : ℝ → ℂ := fun t : ℝ => Φ₁_fourier (‖w‖ ^ 2) (z₂line t)
  have hint : Integrable (Function.uncurry f) ((volume : Measure ℝ²⁴).prod μIoc01) := by
    have hint' : Integrable (permI2Kernel w) ((volume : Measure ℝ²⁴).prod μIoc01) :=
      integrable_permI2Kernel (w := w)
    simpa [f, Function.uncurry] using! hint'  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
  have hswapEq :
      (∫ x : ℝ²⁴, ∫ t : ℝ, f x t ∂μIoc01) = ∫ t : ℝ, g t ∂μIoc01 := by
    refine
      SpherePacking.Integration.integral_integral_swap_muIoc01 (V := ℝ²⁴) (f := f) (g := g) hint
        ?_
    intro t ht
    simpa [f, g] using (integral_permI2Kernel_x (w := w) (t := t))
  have hcurve :
      (∫ t : ℝ, g t ∂μIoc01) =
        (∫ᶜ z in Path.segment ((-1 : ℂ) + I) I,
          scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := by
    have hzline :
        ∀ t : ℝ, AffineMap.lineMap ((-1 : ℂ) + I) I t = z₂line t := by
      intro t
      simpa using (SpherePacking.Contour.lineMap_z₂line (t := t))
    simpa [g, SpherePacking.Contour.dir_z₂line] using
      (SpherePacking.Integration.integral_dir_mul_muIoc01_eq_curveIntegral_segment
        (F := Φ₁_fourier (‖w‖ ^ 2)) (a := (-1 : ℂ) + I) (b := I) (zline := z₂line) hzline)
  calc
    (∫ x : ℝ²⁴,
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * RealIntegrals.I₂' (‖x‖ ^ 2)) =
        ∫ x : ℝ²⁴,
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) *
            (∫ t in Ioc (0 : ℝ) 1, Φ₁' (‖x‖ ^ 2) (z₂line t)) := by
          refine MeasureTheory.integral_congr_ae ?_
          refine ae_of_all _ ?_
          intro x
          simp [hI₂' x, mul_assoc]
    _ =
        ∫ x : ℝ²⁴, ∫ t in Ioc (0 : ℝ) 1,
          cexp (↑(-2 * (π * ⟪x, w⟫)) * I) * (Φ₁' (‖x‖ ^ 2) (z₂line t)) :=
          congrArg (fun F : ℝ²⁴ → ℂ => ∫ x : ℝ²⁴, F x) hmul
    _ = ∫ x : ℝ²⁴, ∫ t : ℝ, f x t ∂μIoc01 := by
          simp [f, permI2Kernel, μIoc01, mul_assoc]
    _ = ∫ t : ℝ, g t ∂μIoc01 := hswapEq
    _ =
        (∫ᶜ z in Path.segment ((-1 : ℂ) + I) I,
          scalarOneForm (Φ₁_fourier (‖w‖ ^ 2)) z) := hcurve


end

end SpherePacking.Dim24.AFourier

end SPPort  -- PORT: see the namespace line
