-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Laplace/Fourier/Basic.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Fourier  -- PORT: was `import SpherePacking.Dim24.MagicFunction.F.Fourier`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.LaplaceZerosTail.HolomorphyHelpers  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.LaplaceZerosTail.HolomorphyHelpers`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.LaplaceZerosTail.TailBounds  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.LaplaceZerosTail.TailBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.LaplaceZerosTail.TailDeform  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.LaplaceZerosTail.TailDeform`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.SpecialValues.EvenU.BProfileZeros  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.SpecialValues.EvenU.BProfileZeros`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.BKernelAsymptotics  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.BKernelAsymptotics`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.KernelTools  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.KernelTools`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.B.LeadingCorrection  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.B.LeadingCorrection`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.B.SubLeadingBounds.BKernelSubLeadingBound  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.B.SubLeadingBounds.BKernelSubLeadingBound`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.TopologyDomains  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.TopologyDomains`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Defs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Tactic.NormNumI  -- PORT: was `import SpherePacking.Tactic.NormNumI`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.CauchyGoursat.OpenRectangular  -- PORT: was `public import SpherePacking.ForMathlib.CauchyGoursat.OpenRectangular`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.Radial  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.Radial`
import Mathlib.Analysis.Analytic.IsolatedZeros  -- PORT: was `public import Mathlib.Analysis.Analytic.IsolatedZeros`
import Mathlib.Analysis.Complex.CauchyIntegral  -- PORT: was `public import Mathlib.Analysis.Complex.CauchyIntegral`
import Mathlib.Analysis.Complex.Exponential  -- PORT: was `public import Mathlib.Analysis.Complex.Exponential`
import Mathlib.Analysis.Complex.Trigonometric  -- PORT: was `public import Mathlib.Analysis.Complex.Trigonometric`
import Mathlib.Analysis.Calculus.ParametricIntegral  -- PORT: was `public import Mathlib.Analysis.Calculus.ParametricIntegral`
import Mathlib.Analysis.SpecialFunctions.ExpDeriv  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.ExpDeriv`
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap  -- PORT: was `public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.Equality.B  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.Equality.B`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.Apply  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.Apply`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.Eigenfunction  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Eigen.Eigenfunction`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Eigen.PermJ5  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.Eigen.PermJ5`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Fourier profile of `f`

We package the Fourier transform of `f` as a one-variable profile `fhatProfile` in the squared
radius `u = ‖y‖^2`. On the convergent range `u > 4` we express this profile via the Laplace
integral of `BKernel0`.

## Main definitions
* `fhatProfile`

## Main statements
* `fourier_f_apply`
* `fhatProfile_eq_laplace_B_of_four`

## References
`dim_24.tex`, around (4.3).
-/
namespace SpherePacking.Dim24.LaplaceTmp.LaplaceFourier

noncomputable section

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open Complex MeasureTheory Real SchwartzMap Set _root_.Complex _root_.SchwartzMap _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)

open LaplaceApply

/-- One-variable profile for `𝓕 f` in the parameter `u = ‖y‖^2`. -/
def fhatProfile (u : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (-(π * Complex.I) / (113218560 : ℂ)) * aProfile u +
    (Complex.I / ((262080 : ℂ) * π)) * bProfile u

/-- Rewrite `𝓕 f y` as `fhatProfile (‖y‖^2)`. -/
lemma fourier_f_apply (y : ℝ²⁴) :  -- PORT: dropped `public`
    FT f y = fhatProfile (‖y‖ ^ (2 : ℕ)) := by
  rw [fourier_f]
  simp [fhatProfile, a_apply, b_apply, smul_eq_mul]

/-- Laplace representation of `fhatProfile` in the convergent range `u > 4`. -/
lemma fhatProfile_eq_laplace_B_of_four (u : ℝ) (hu : 4 < u) :  -- PORT: dropped `public`
    fhatProfile u =
      (((Real.sin (Real.pi * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ) *
        (∫ t in Set.Ioi (0 : ℝ), BKernel0 t * Real.exp (-Real.pi * u * t)) := by
  have ha := LaplaceProfiles.aProfile_eq_laplace_varphi (u := u) hu
  have hb := LaplaceProfiles.LaplaceBProfile.bProfile_eq_laplace_psiI (u := u) hu
  set s : ℂ := (((Real.sin (Real.pi * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ)
  have ha' :
      aProfile u =
        (4 * (Complex.I : ℂ)) * s * (∫ t in Set.Ioi (0 : ℝ), LaplaceEqA.gV u t) := by
    have hsplit := LaplaceEqA.integral_gV_Ioi_eq_interval_add_Ioi_one (u := u) hu
    calc
      aProfile u =
          (4 * (Complex.I : ℂ)) * s *
            ((∫ t in (0 : ℝ)..1, LaplaceEqA.gV u t) + ∫ t in Set.Ioi (1 : ℝ), LaplaceEqA.gV u t)
              := by
              simpa [LaplaceEqA.gV, s, mul_assoc] using ha
      _ = (4 * (Complex.I : ℂ)) * s * (∫ t in Set.Ioi (0 : ℝ), LaplaceEqA.gV u t) := by
            simp [hsplit, mul_assoc]
  have hb' :
      bProfile u =
        (-4 * (Complex.I : ℂ)) * s * (∫ t in Set.Ioi (0 : ℝ), LaplaceEqA.gψ u t) := by
    simpa [LaplaceEqA.gψ, s, mul_assoc] using hb
  have hB := LaplaceEqB.integral_BKernel0_mul_exp_eq (u := u) hu
  -- Substitute the Laplace formulas for `aProfile` and `bProfile`, then match the kernel integral.
  calc
    fhatProfile u =
        (-(π * Complex.I) / (113218560 : ℂ)) * aProfile u +
          (Complex.I / ((262080 : ℂ) * π)) * bProfile u := by
            simp [fhatProfile]
    _ =
        s *
          (((π : ℂ) / (28304640 : ℂ)) * (∫ t in Set.Ioi (0 : ℝ), LaplaceEqA.gV u t) +
            (1 / ((65520 : ℂ) * π)) * (∫ t in Set.Ioi (0 : ℝ), LaplaceEqA.gψ u t)) := by
            rw [ha', hb']
            ring_nf
            simp [Complex.I_sq]
            ring_nf
    _ = s * (∫ t in Set.Ioi (0 : ℝ), BKernel0 t * Real.exp (-Real.pi * u * t)) := by
          rw [← hB]
    _ =
        (((Real.sin (Real.pi * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ) *
          (∫ t in Set.Ioi (0 : ℝ), BKernel0 t * Real.exp (-Real.pi * u * t)) := by
          simp [s, mul_assoc]

end

end SpherePacking.Dim24.LaplaceTmp.LaplaceFourier

end SPPort  -- PORT: see the namespace line
