-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Laplace/Fourier/Continuation/Prelude.lean`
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
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.Fourier.Basic  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.Fourier.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Complexified Fourier profile and Laplace expression

This file defines complex-analytic versions of the real Fourier-profile pieces and Laplace
integrals that appear in the Fourier-Laplace representation of the magic function.

It is used to extend the identity `fhatProfile = sin^2 * Laplace(BKernel)` from the convergent
real range `u > 4` to the larger domain `2 < Re u` via the identity theorem.

## Main definitions
* `PrivateDefs.sinSqC`
* `PrivateDefs.fhatProfileC`
* `PrivateDefs.laplaceBKernelC`
* `PrivateDefs.rhsB`

## Main statements
* `fhatProfileC_ofReal`, `rhsB_ofReal`
* `rhsB_agrees_of_four`
* `analyticOnNhd_fhatProfileC`
-/

namespace SpherePacking.Dim24.LaplaceTmp.LaplaceFourierCont

noncomputable section

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Topology

open Complex Filter MeasureTheory Real SchwartzMap Set _root_.Complex _root_.Filter _root_.SchwartzMap _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace PrivateDefs

/-- The entire function `u ↦ (sin ((π/2) * u))^2` on `ℂ`. -/
def sinSqC (u : ℂ) : ℂ := (Complex.sin ((π : ℂ) * u / 2)) ^ (2 : ℕ)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Complexified version of `LaplaceFourier.fhatProfile` built from the analytic profiles
`aPrimeC` and `bPrimeC`. -/
def fhatProfileC (u : ℂ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (-(π * Complex.I) / (113218560 : ℂ)) * ProfileComplex.A.aPrimeC u +
    (Complex.I / ((262080 : ℂ) * π)) * ProfileComplex.B.bPrimeC u

/-- The complex Laplace integral of `BKernel0` (initially defined on `2 < Re u`). -/
def laplaceBKernelC (u : ℂ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∫ t in Set.Ioi (0 : ℝ), BKernel0 t * Complex.exp (-(π : ℂ) * u * (t : ℂ))

/-- The product `sinSqC u * laplaceBKernelC u` appearing in the Fourier-Laplace identity. -/
def rhsB (u : ℂ) : ℂ := sinSqC u * laplaceBKernelC u  -- PORT: dropped `@[expose]`, dropped `public`

end PrivateDefs

open PrivateDefs

/-- `LaplaceDomains.domainTwo` is contained in the right half-plane `0 < Re u`. -/
lemma domainTwo_subset_rightHalfPlane :  -- PORT: dropped `public`
    LaplaceDomains.domainTwo ⊆ SpherePacking.rightHalfPlane :=
  fun u hu => by
    have h0 : (0 : ℝ) < 2 := by norm_num
    exact lt_trans h0 hu

/-- `fhatProfileC` restricts to the real Fourier profile `LaplaceFourier.fhatProfile`. -/
lemma fhatProfileC_ofReal (u : ℝ) :  -- PORT: dropped `public`
    fhatProfileC (u : ℂ) = LaplaceFourier.fhatProfile u := by
  simp [fhatProfileC, LaplaceFourier.fhatProfile, ProfileComplex.A.aPrimeC_ofReal,
    ProfileComplex.B.bPrimeC_ofReal]

/-- On real parameters, `sinSqC` is `sin(πu/2)^2`. -/
lemma sinSqC_ofReal (u : ℝ) :  -- PORT: dropped `public`
    sinSqC (u : ℂ) = (((Real.sin (Real.pi * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ) := by
  -- Use `ofReal_sin : (Real.sin x : ℂ) = sin x`.
  have hsin :
      Complex.sin ((π : ℂ) * (u : ℂ) / 2) = (Real.sin (Real.pi * u / 2) : ℂ) := by
    -- `sin ((Real.pi*u/2 : ℝ) : ℂ) = (Real.sin (Real.pi*u/2) : ℂ)`.
    simp [div_eq_mul_inv, mul_assoc]
  -- Rewrite `sinSqC` and apply the `sin` identification.
  unfold sinSqC
  -- `((Real.sin x)^2 : ℝ)` coerces to `(Real.sin x : ℂ)^2`.
  rw [hsin]
  simp [pow_two]

/-- For real `u` and `t`, the complex exponential in the Laplace kernel equals the real
exponential. -/
lemma laplaceBKernelC_ofReal (u t : ℝ) :  -- PORT: dropped `public`
    Complex.exp (-(π : ℂ) * (u : ℂ) * (t : ℂ)) = (Real.exp (-Real.pi * u * t) : ℂ) := by
  simp [mul_left_comm, mul_comm]

/-- Specialize `rhsB` to a real parameter and rewrite it as a real Laplace integral. -/
lemma rhsB_ofReal (u : ℝ) :  -- PORT: dropped `public`
    rhsB (u : ℂ) =
      (((Real.sin (Real.pi * u / 2)) ^ (2 : ℕ) : ℝ) : ℂ) *
        (∫ t in Set.Ioi (0 : ℝ), BKernel0 t * Real.exp (-Real.pi * u * t)) := by
  simp [rhsB, sinSqC_ofReal, laplaceBKernelC, mul_assoc]

/-- On the convergent range `u > 4`, the complexified profile identity agrees with the real one. -/
lemma rhsB_agrees_of_four (u : ℝ) (hu : 4 < u) :  -- PORT: dropped `public`
    fhatProfileC (u : ℂ) = rhsB (u : ℂ) := by
  -- Convert the established real identity `u > 4` into the complexified statement.
  simpa [
    fhatProfileC_ofReal,
    rhsB_ofReal
  ] using (LaplaceFourier.fhatProfile_eq_laplace_B_of_four u hu)

/-! #### Analyticity of the complexified Fourier profile -/

/-- Analyticity of `fhatProfileC` on the right half-plane `0 < Re u`. -/
lemma analyticOnNhd_fhatProfileC :  -- PORT: dropped `public`
    AnalyticOnNhd ℂ fhatProfileC SpherePacking.rightHalfPlane := by
  have ha : AnalyticOnNhd ℂ ProfileComplex.A.aPrimeC SpherePacking.rightHalfPlane :=
    ProfileComplex.A.analyticOnNhd_aPrimeC
  have hb : AnalyticOnNhd ℂ ProfileComplex.B.bPrimeC SpherePacking.rightHalfPlane :=
    ProfileComplex.B.analyticOnNhd_bPrimeC
  have hc1 :
      AnalyticOnNhd ℂ (fun u : ℂ => (-(π * Complex.I) / (113218560 : ℂ)))
        SpherePacking.rightHalfPlane :=
    analyticOnNhd_const
  have hc2 :
      AnalyticOnNhd ℂ (fun u : ℂ => (Complex.I / ((262080 : ℂ) * π)))
        SpherePacking.rightHalfPlane :=
    analyticOnNhd_const
  -- Multiply by constants and add.
  simpa [fhatProfileC, mul_assoc, add_assoc] using! (hc1.mul ha).add (hc2.mul hb)  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)

/-! #### Analyticity of the Laplace integral on `Re u > 2` -/


end

end SpherePacking.Dim24.LaplaceTmp.LaplaceFourierCont

end SPPort  -- PORT: see the namespace line
