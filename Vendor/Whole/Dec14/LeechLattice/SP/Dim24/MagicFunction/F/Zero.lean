-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/Zero.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Fourier  -- PORT: was `import SpherePacking.Dim24.MagicFunction.F.Fourier`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.SpecialValues.Radial  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.SpecialValues.Radial`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.SpecialValues.Basic  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.SpecialValues.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.SpecialValues.Final  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.SpecialValues.Final`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.Eigen.Eigenfunction  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.Eigen.Eigenfunction`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.Eigen.PermJ5  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.Eigen.PermJ5`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Normalization at the origin

This file records the normalization `f 0 = 1` and the corresponding value of the Fourier
transform at the origin.

## Main statements
* `f_zero`
* `fourier_f_zero`
-/

namespace SpherePacking.Dim24

open scoped FourierTransform SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open SchwartzMap Complex Real _root_.SchwartzMap _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)

private lemma a_zero : a (0 : ℝ²⁴) = (113218560 : ℂ) * Complex.I / (π : ℂ) := by
  simpa [aRadial, axisVec_zero] using (aRadial_zero : aRadial (0 : ℝ) = _)

private lemma b_zero : b (0 : ℝ²⁴) = 0 := by
  simpa [bRadial, axisVec_zero] using (bRadial_zero : bRadial (0 : ℝ) = 0)

/-- Normalization of the auxiliary function `f` at the origin. -/
theorem f_zero : f 0 = 1 := by  -- PORT: dropped `public`
  /- Proof sketch:
  Use the explicit special values of `a(0)` and `b(0)` coming from the analytic continuation
  formulas in Sections 2-3, and simplify the scalar linear combination defining `f`. -/
  -- Evaluate the defining linear combination at `0`.
  simp [f, a_zero, b_zero, SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Normalization of the Fourier transform of `f` at the origin. -/
theorem fourier_f_zero : (FT f) 0 = 1 := by  -- PORT: dropped `public`
  /- Proof sketch:
  By linearity and `eig_a`/`eig_b`, compute `𝓕 f` from `f` and reduce to `f_zero`. -/
  have hF0 :
      (FT f) 0 =
        ((- (π * Complex.I) / (113218560 : ℂ)) • a +
            (Complex.I / ((262080 : ℂ) * π)) • b) 0 := by
    simpa using congrArg (fun g => g 0)
      (fourier_f :
        FT f =
          (- (π * Complex.I) / (113218560 : ℂ)) • a +
            (Complex.I / ((262080 : ℂ) * π)) • b)
  -- Evaluate at `0` and use the special values.
  simp [-FourierTransform.fourierCLE_apply, hF0, a_zero, b_zero, SchwartzMap.add_apply,
    SchwartzMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
