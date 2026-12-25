-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Laplace/Fourier/Continuation/Continuation.lean`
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
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.Fourier.Continuation.Differentiable  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.Fourier.Continuation.Differentiable`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Analytic continuation on `Re u > 2`

This file completes the analytic continuation of the Laplace expression `laplaceBKernelC` and
packages the identity `fhatProfileC = rhsB` on the half-plane `LaplaceDomains.domainTwo`.

## Main statements
* `LaplaceBKernelAnalytic.analyticOnNhd_laplaceBKernelC_domainTwo`
* `eqOn_domainTwo_fhatProfileC_rhsB`
-/

namespace SpherePacking.Dim24.LaplaceTmp.LaplaceFourierCont

noncomputable section

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Topology

open Complex Filter MeasureTheory Real Set SchwartzMap _root_.Complex _root_.Filter _root_.Set _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open PrivateDefs

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace LaplaceBKernelAnalytic

open PrivateDefs

/-- `laplaceBKernelC` is analytic on `LaplaceDomains.domainTwo` (the half-plane `2 < Re u`). -/
lemma analyticOnNhd_laplaceBKernelC_domainTwo :  -- PORT: dropped `public`
    AnalyticOnNhd ℂ laplaceBKernelC LaplaceDomains.domainTwo := by
  have hd : DifferentiableOn ℂ laplaceBKernelC LaplaceDomains.domainTwo :=
    differentiableOn_laplaceBKernelC_domainTwo
  exact (analyticOnNhd_iff_differentiableOn LaplaceDomains.domainTwo_isOpen).2 hd

end LaplaceBKernelAnalytic

lemma analyticOnNhd_sinSqC_domainTwo :
    AnalyticOnNhd ℂ sinSqC LaplaceDomains.domainTwo := by
  intro z hz
  have hlin : AnalyticAt ℂ (fun u : ℂ => ((π : ℂ) / 2) * u) z :=
    analyticAt_const.mul analyticAt_id
  have hsin_outer : AnalyticAt ℂ (sin : ℂ → ℂ) (((π : ℂ) / 2) * z) := by
    simpa using (analyticAt_sin (x := ((π : ℂ) / 2) * z))
  have hsin : AnalyticAt ℂ (fun u : ℂ => (sin : ℂ → ℂ) (((π : ℂ) / 2) * u)) z :=
    hsin_outer.comp hlin
  have hpow :
      AnalyticAt ℂ (fun u : ℂ => ((sin : ℂ → ℂ) (((π : ℂ) / 2) * u)) ^ (2 : ℕ)) z :=
    hsin.pow 2
  have hEq : (fun u : ℂ => ((sin : ℂ → ℂ) (((π : ℂ) / 2) * u)) ^ (2 : ℕ)) = sinSqC := by
    funext u
    simp [sinSqC, div_eq_mul_inv, mul_assoc, mul_comm]
  simpa [hEq] using hpow

lemma analyticOnNhd_rhsB_domainTwo :
    AnalyticOnNhd ℂ rhsB LaplaceDomains.domainTwo := by
  -- product of analytic functions on `domainTwo`
  have hs : AnalyticOnNhd ℂ sinSqC LaplaceDomains.domainTwo := analyticOnNhd_sinSqC_domainTwo
  have hl : AnalyticOnNhd ℂ laplaceBKernelC LaplaceDomains.domainTwo := by
    simpa using LaplaceBKernelAnalytic.analyticOnNhd_laplaceBKernelC_domainTwo
  simpa [rhsB] using! hs.mul hl  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)

lemma analyticOnNhd_fhatProfileC_domainTwo :
    AnalyticOnNhd ℂ fhatProfileC LaplaceDomains.domainTwo := by
  intro z hz
  exact analyticOnNhd_fhatProfileC z (domainTwo_subset_rightHalfPlane hz)

/-- On `LaplaceDomains.domainTwo`, the complexified Fourier profile `fhatProfileC` agrees with
`rhsB`. -/
lemma eqOn_domainTwo_fhatProfileC_rhsB :  -- PORT: dropped `public`
    Set.EqOn fhatProfileC rhsB LaplaceDomains.domainTwo := by
  have hana_fhat : AnalyticOnNhd ℂ fhatProfileC LaplaceDomains.domainTwo :=
    analyticOnNhd_fhatProfileC_domainTwo
  have hana_rhs : AnalyticOnNhd ℂ rhsB LaplaceDomains.domainTwo :=
    analyticOnNhd_rhsB_domainTwo
  have hfreq :
      (∃ᶠ z in 𝓝[≠] (5 : ℂ), fhatProfileC z = rhsB z) :=
    LaplaceDomains.frequently_eq_near_five (f := fhatProfileC) (g := rhsB)
      (fun u hu => rhsB_agrees_of_four (u := u) hu)
  have h5 : (5 : ℂ) ∈ LaplaceDomains.domainTwo := by
    simpa [LaplaceDomains.domainTwo] using (show (2 : ℝ) < (5 : ℝ) by norm_num)
  simpa using
    (AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (𝕜 := ℂ)
      (f := fhatProfileC) (g := rhsB)
      hana_fhat hana_rhs LaplaceDomains.domainTwo_isPreconnected h5 hfreq)

end

end SpherePacking.Dim24.LaplaceTmp.LaplaceFourierCont

end SPPort  -- PORT: see the namespace line
