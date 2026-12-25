-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Laplace/Profiles/BProfile/RectangleIdentity.lean`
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
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.A.Basic  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Laplace.A.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Defs.PsiSPrelims  -- PORT: was `import SpherePacking.Dim24.MagicFunction.B.Defs.PsiSPrelims`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Defs.PsiSRectIdentity  -- PORT: was `import SpherePacking.Dim24.MagicFunction.B.Defs.PsiSRectIdentity`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Psi.Relations  -- PORT: was `import SpherePacking.Dim24.ModularForms.Psi.Relations`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.SpecialValuesExpU  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.SpecialValuesExpU`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Rectangle identities for `ψS` and `ψT`

This file records basic identities relating the cusp forms `ψS`, `ψT`, and their sum `ψI`, and
proves a rectangle identity for the `ψS'` integrand against the exponential weight `expU`.

These lemmas are used in the convergent Laplace representation of `bProfile` for `u > 4`.

## Main statements
* `ψI'_eq_ψS'_add_ψT'`
* `ψS_rect_integral_eq_one_add_expU_one_mul_vertical`
-/

namespace SpherePacking.Dim24.LaplaceTmp.LaplaceProfiles.LaplaceBProfile

noncomputable section

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open scoped UpperHalfPlane Interval Topology _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open Complex Filter MeasureTheory Real SchwartzMap Set _root_.Complex _root_.Filter _root_.SchwartzMap _root_.Set  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open MagicFunction.Parametrisations RealIntegrals SpecialValuesAux

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

lemma ψS'_eq (z : ℂ) (hz : 0 < z.im) :
    ψS' z = ψS (UpperHalfPlane.mk z hz) := by
  simp [ψS', hz]

/-- On the upper half-plane, `ψT'` agrees with `ψT` viewed as a function on `ℍ`. -/
lemma ψT'_eq (z : ℂ) (hz : 0 < z.im) :  -- PORT: dropped `public`
    ψT' z = ψT (UpperHalfPlane.mk z hz) := by
  simp [ψT', hz]

/-- On the imaginary axis, the derivative `ψI'` splits as `ψS' + ψT'`. -/
lemma ψI'_eq_ψS'_add_ψT' (t : ℝ) (ht : 0 < t) :  -- PORT: dropped `public`
    ψI' ((t : ℂ) * Complex.I) = ψS' ((t : ℂ) * Complex.I) + ψT' ((t : ℂ) * Complex.I) := by
  set z : ℂ := (t : ℂ) * Complex.I
  have hz : 0 < z.im := by simpa [z] using ht
  let w : ℍ := UpperHalfPlane.mk z hz
  have hsum : ψS w + ψT w = ψI w := congrFun ψS_add_ψT_eq_ψI w
  have : ψS' z + ψT' z = ψI' z := by
    simpa [ψI', hz, w, (ψS'_eq z hz).symm, (ψT'_eq z hz).symm] using hsum
  simpa [z] using this.symm

/-- Rectangle identity for the `ψS'` integrand against `expU`, written as an integral on `t > 1`. -/
lemma ψS_rect_integral_eq_one_add_expU_one_mul_vertical (u : ℝ) (hu0 : 0 ≤ u) :  -- PORT: dropped `public`
    (∫ x in (0 : ℝ)..1, ψS' ((x : ℂ) + Complex.I) * expU u ((x : ℂ) + Complex.I)) =
      (1 + expU u 1) *
        (Complex.I • ∫ t in Set.Ioi (1 : ℝ), ψS' (t * Complex.I) * expU u (t * Complex.I)) := by
  simpa using (SpecialValuesAux.ψS_rect_integral_eq_one_add_expU_one_mul_vertical (u := u) hu0)


/-!
### Convergent Laplace representation for `bProfile` (range `u > 4`)

We combine:
- the already-proved segment identity `LaplaceB.J₁'_add_J₃'_add_J₅'_eq_imag_axis`, and
- a rectangle deformation for the `ψT'`-integrand (using `u > 4` to control the top edge),
- the `ψS`-rectangle identity `ψS_rect_integral_eq_one_add_expU_one_mul_vertical`,
to show that `bProfile u` is `-4i sin(πu/2)^2` times the Laplace transform of `ψI` on the
positive imaginary axis (paper equation (b2)).
-/

end

end SpherePacking.Dim24.LaplaceTmp.LaplaceProfiles.LaplaceBProfile

end SPPort  -- PORT: see the namespace line
