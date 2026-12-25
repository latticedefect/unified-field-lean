-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Laplace/Equality/A/GPsiIntegrability.lean`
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
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.Equality.A.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.Equality.A.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.Kernels  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.Kernels`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.Equality.A.GVIntegralDecomposition  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.Equality.A.GVIntegralDecomposition`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Integrability of `gψ`

This file proves integrability statements for the Laplace integrand `gψ u t` on the ranges
`t > 1` and `t > 0`, used to rewrite the `AKernel0` Laplace integral.

## Main statements
* `integrableOn_gψ_Ioi_one`
* `integrableOn_gψ_Ioi_zero`
-/
namespace SpherePacking.Dim24.LaplaceTmp.LaplaceEqA

noncomputable section

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped Interval

open Complex MeasureTheory Real SchwartzMap Set _root_.Complex _root_.SchwartzMap _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- Integrability of `gψ u` on the tail `t > 1` in the convergent range `u > 4`. -/
lemma integrableOn_gψ_Ioi_one (u : ℝ) (hu : 4 < u) :  -- PORT: dropped `public`
    IntegrableOn (gψ u) (Set.Ioi (1 : ℝ)) volume := by
  have hu0 : 0 ≤ u := le_trans (by linarith) (le_of_lt hu)
  have hIntS :
      IntegrableOn
          (fun t : ℝ =>
            ψS' ((t : ℂ) * Complex.I) * (Real.exp (-Real.pi * u * t) : ℂ))
          (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_ψS'_imag_mul_exp (u := u) hu0
  have hIntT :
      IntegrableOn
          (fun t : ℝ =>
            ψT' ((t : ℂ) * Complex.I) * (Real.exp (-Real.pi * u * t) : ℂ))
          (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_ψT'_imag_mul_exp (u := u) hu
  have hEq :
      (gψ u) =ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
        fun t : ℝ =>
          ψS' ((t : ℂ) * Complex.I) * (Real.exp (-Real.pi * u * t) : ℂ) +
            ψT' ((t : ℂ) * Complex.I) * (Real.exp (-Real.pi * u * t) : ℂ) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 1) ht
    let z : ℂ := (t : ℂ) * Complex.I
    have hz : 0 < z.im := by
      -- `z.im = t`
      simpa [z] using ht0
    let zH : ℍ := ⟨z, hz⟩
    have hsum0 : ψS zH + ψT zH = ψI zH :=
      congrFun ψS_add_ψT_eq_ψI zH
    have hsum' :
        ψI' z = ψS' z + ψT' z := by
      -- avoid `simp` rewriting the `if`-conditions to `0 < t`
      exact LaplaceProfiles.LaplaceBProfile.ψI'_eq_ψS'_add_ψT' t ht0
    -- distribute the exponential factor
    simp [gψ, z, hsum', add_mul, mul_assoc]
  have hIntSum :
      IntegrableOn
          (fun t : ℝ =>
            ψS' ((t : ℂ) * Complex.I) * (Real.exp (-Real.pi * u * t) : ℂ) +
              ψT' ((t : ℂ) * Complex.I) * (Real.exp (-Real.pi * u * t) : ℂ))
          (Set.Ioi (1 : ℝ)) volume := by
    simpa [MeasureTheory.IntegrableOn] using! (hIntS.add hIntT)  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
  exact (hIntSum.congr hEq.symm)

/-- Integrability of `gψ u` on `t > 0` in the convergent range `u > 4`. -/
lemma integrableOn_gψ_Ioi_zero (u : ℝ) (hu : 4 < u) :  -- PORT: dropped `public`
    IntegrableOn (gψ u) (Set.Ioi (0 : ℝ)) volume := by
  have hu0 : 0 ≤ u := le_trans (by linarith) (le_of_lt hu)
  have hIoc : IntegrableOn (gψ u) (Set.Ioc (0 : ℝ) 1) volume :=
    integrableOn_gψ_Ioc (u := u) hu0
  have hIoi : IntegrableOn (gψ u) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_gψ_Ioi_one (u := u) hu
  -- Combine the two parts using the decomposition `Ioi 0 = Ioc 0 1 ∪ Ioi 1`.
  rw [Ioi_eq_Ioc_union_Ioi_one]
  exact (MeasureTheory.integrableOn_union).2 ⟨hIoc, hIoi⟩


end

end SpherePacking.Dim24.LaplaceTmp.LaplaceEqA

end SPPort  -- PORT: see the namespace line
