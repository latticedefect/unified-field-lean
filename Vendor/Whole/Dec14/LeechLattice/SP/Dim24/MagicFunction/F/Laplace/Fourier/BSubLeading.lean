-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Laplace/Fourier/BSubLeading.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.LaplaceZerosTail.HolomorphyHelpers  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.LaplaceZerosTail.HolomorphyHelpers`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.LaplaceZerosTail.TailBounds  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.LaplaceZerosTail.TailBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.LaplaceZerosTail.TailDeform  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.LaplaceZerosTail.TailDeform`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.SpecialValues.EvenU.BProfileZeros  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.SpecialValues.EvenU.BProfileZeros`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.BKernelAsymptotics  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.BKernelAsymptotics`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.KernelTools  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.KernelTools`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.B.LeadingCorrection  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.B.LeadingCorrection`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.B.SubLeadingBounds.BKernelSubLeadingBound  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.B.SubLeadingBounds.BKernelSubLeadingBound`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.ProfileComplex.B  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.ProfileComplex.B`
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
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.B.SubLeadingContinuation.Agreement  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.B.SubLeadingContinuation.Agreement`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.Fourier.Basic  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.Fourier.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Subtract-leading continuation on `0 < ‖y‖ < √2`

This file applies the subtract-leading continuation `rhsBSubLeading` to rewrite `𝓕 f` as a
convergent Laplace expression on the range `0 < ‖y‖ < Real.sqrt 2`.

## Main statement
* `fourier_f_eq_laplace_B_subtract_leading`
-/
namespace SpherePacking.Dim24.LaplaceTmp

noncomputable section

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open Complex MeasureTheory Real SchwartzMap Set _root_.Complex _root_.SchwartzMap _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)

namespace LaplaceBSubLeadingCont.Private

open LaplaceFourierCont.PrivateDefs

/-- Specialize `rhsBSubLeading` to a real parameter and expand the definition. -/
lemma rhsBSubLeading_ofReal (u : ℝ) :  -- PORT: dropped `public`
    rhsBSubLeading (u : ℂ) =
      (((Real.sin (Real.pi * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ) *
        ((∫ t in Set.Ioc (0 : ℝ) 1, BKernel0 t * Real.exp (-Real.pi * u * t)) +
          (∫ t in Set.Ioi (1 : ℝ),
              (BKernel0 t - (BleadingTermR t : ℂ)) * Real.exp (-Real.pi * u * t)) +
          BleadingCorrection u) := by
  simp [rhsBSubLeading, LaplaceFourierCont.sinSqC_ofReal, laplaceBKernelSubLeading,
    BleadingCorrectionC_ofReal]

end LaplaceBSubLeadingCont.Private

/-- Analytically continued convergent integral expression for `𝓕 f` on `0 < ‖y‖ < Real.sqrt 2`.

Paper reference: `dim_24.tex`, around (4.4)-(4.6). -/
theorem fourier_f_eq_laplace_B_subtract_leading (y : ℝ²⁴)  -- PORT: dropped `public`
    (hy0 : 0 < ‖y‖) (hy : ‖y‖ < Real.sqrt 2) :
    FT f y =
      (((Real.sin (Real.pi * (‖y‖ ^ 2) / 2)) ^ (2 : ℕ) : ℝ) : ℂ) *
        ((∫ t in Set.Ioc (0 : ℝ) 1, BKernel0 t * Real.exp (-Real.pi * (‖y‖ ^ 2) * t)) +
          (∫ t in Set.Ioi (1 : ℝ),
              (BKernel0 t -
                  ((1 / 39 : ℝ) * t * Real.exp (2 * Real.pi * t)
                    - (10 / (117 * Real.pi) : ℝ) * Real.exp (2 * Real.pi * t) : ℝ)) *
                Real.exp (-Real.pi * (‖y‖ ^ 2) * t)) +
          BleadingCorrection (‖y‖ ^ 2)) := by
  -- Set `u = ‖y‖^2` and place it in the continuation domain.
  set u : ℝ := ‖y‖ ^ (2 : ℕ)
  have hu2 : u < 2 := by
    have hs0 : 0 ≤ ‖y‖ := norm_nonneg y
    exact (lt_sqrt hs0).mp hy
  have huDom : (u : ℂ) ∈ LaplaceDomains.domainPosNeTwo := by
    refine ⟨?_, ?_⟩
    · have : 0 < u := by simpa [u] using pow_pos hy0 2
      simpa using! this  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
    · have : (u : ℂ) ≠ (2 : ℂ) := by
        intro hEq
        have : u = (2 : ℝ) := by exact_mod_cast hEq
        exact (ne_of_lt hu2) this
      simpa [LaplaceDomains.domainPosNeTwo] using this
  have heq :
      LaplaceFourierCont.PrivateDefs.fhatProfileC (u : ℂ) =
        LaplaceBSubLeadingCont.Private.rhsBSubLeading (u : ℂ) :=
    LaplaceBSubLeadingCont.Private.eqOn_domainPosNeTwo_fhatProfileC_rhsBSubLeading (x := (u : ℂ))
      huDom
  -- Finish by rewriting `u = ‖y‖^2` and expanding the explicit leading term.
  calc
    FT f y = LaplaceFourier.fhatProfile u := by
      simpa [u] using LaplaceFourier.fourier_f_apply (y := y)
    _ = LaplaceFourierCont.PrivateDefs.fhatProfileC (u : ℂ) := by
      simpa using (LaplaceFourierCont.fhatProfileC_ofReal (u := u)).symm
    _ = LaplaceBSubLeadingCont.Private.rhsBSubLeading (u : ℂ) := heq
    _ =
        (((Real.sin (Real.pi * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ) *
          ((∫ t in Set.Ioc (0 : ℝ) 1, BKernel0 t * Real.exp (-Real.pi * u * t)) +
            (∫ t in Set.Ioi (1 : ℝ),
                (BKernel0 t - (BleadingTermR t : ℂ)) * Real.exp (-Real.pi * u * t)) +
            BleadingCorrection u) := by
      simpa using LaplaceBSubLeadingCont.Private.rhsBSubLeading_ofReal (u := u)
    _ =
        (((Real.sin (Real.pi * (‖y‖ ^ 2) / 2)) ^ (2 : ℕ) : ℝ) : ℂ) *
          ((∫ t in Set.Ioc (0 : ℝ) 1, BKernel0 t * Real.exp (-Real.pi * (‖y‖ ^ 2) * t)) +
            (∫ t in Set.Ioi (1 : ℝ),
                (BKernel0 t -
                    ((1 / 39 : ℝ) * t * Real.exp (2 * Real.pi * t) -
                        (10 / (117 * Real.pi) : ℝ) * Real.exp (2 * Real.pi * t) : ℝ)) *
                  Real.exp (-Real.pi * (‖y‖ ^ 2) * t)) +
            BleadingCorrection (‖y‖ ^ 2)) := by
          subst u
          simp [BleadingTermR, mul_assoc, add_assoc]


end

end SpherePacking.Dim24.LaplaceTmp

end SPPort  -- PORT: see the namespace line
