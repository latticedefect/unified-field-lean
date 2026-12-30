-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/F/SpecialValues.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-30: "Port the 4 unported files".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Defs  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Fourier  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Fourier`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Zero  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.F.Zero`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.SpecialValues.Radial  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.SpecialValues.Radial`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.B.SpecialValues.Final  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.B.SpecialValues.Final`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.Radial  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.Radial`
import Mathlib.Analysis.Calculus.Deriv.Basic  -- PORT: was `public import Mathlib.Analysis.Calculus.Deriv.Basic`
import Mathlib.Analysis.Calculus.Deriv.Mul  -- PORT: was `public import Mathlib.Analysis.Calculus.Deriv.Mul`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Special values of `f` and `𝓕 f`

This file records the special values (roots and derivatives) of the auxiliary function `f`
and its Fourier transform that are used in the dimension-24 argument.

## Main definitions
* `fRadial`
* `fhatRadial`

## Main statements
* `fRadial_zero`
* `fRadial_sqrtTwo`
* `fRadial_two`
* `fhatRadial_zero`
* `fhatRadial_sqrtTwo`

Paper reference: `dim_24.tex`, Section 4 (`sec:proof`), immediately after defining `f`.
-/

namespace SpherePacking.Dim24

/-
Noncomputable because `axisVec` is noncomputable (it uses `EuclideanSpace.single` on `ℝ`).
-/
noncomputable section

open scoped Real FourierTransform
open SchwartzMap Complex Real _root_.SchwartzMap _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)

/-- One-variable restriction of `f`, matching the paper's notation `f(r)` (with `r ≥ 0`). -/
def fRadial (r : ℝ) : ℂ := f (axisVec r)  -- PORT: dropped `public`

/--
One-variable restriction of `\hat f`, matching the paper's notation `\hat f(r)` (with `r ≥ 0`).
-/
def fhatRadial (r : ℝ) : ℂ := (FT f) (axisVec r)  -- PORT: dropped `public`

/-- The normalization `fRadial 0 = 1`. -/
theorem fRadial_zero : fRadial 0 = 1 := by  -- PORT: dropped `public`
  simpa [fRadial, axisVec_zero] using (f_zero)

/-- The normalization `fhatRadial 0 = 1`. -/
theorem fhatRadial_zero : fhatRadial 0 = 1 := by  -- PORT: dropped `public`
  simpa [fhatRadial, axisVec_zero] using (fourier_f_zero)

/-- Paper special value: `fRadial (Real.sqrt 2) = 1 / 156`. -/
theorem fRadial_sqrtTwo : fRadial (Real.sqrt 2) = ((1 : ℂ) / 156) := by  -- PORT: dropped `public`
  /- Paper: `f(√2) = 1/156`. -/
  have ha : a (axisVec (Real.sqrt 2)) = (725760 : ℂ) * Complex.I / (π : ℂ) := by
    simpa [aRadial] using (aRadial_sqrtTwo : aRadial (Real.sqrt 2) = _)
  have hb : b (axisVec (Real.sqrt 2)) = 0 := by
    simpa [bRadial] using (bRadial_sqrtTwo : bRadial (Real.sqrt 2) = _)
  have hpi : (π : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  -- Evaluate `f` using the special values for `a` and `b`.
  dsimp [fRadial]
  simp only [Dim24.f, sub_eq_add_neg, add_apply, neg_apply, smul_apply, smul_eq_mul]
  rw [ha, hb]
  field_simp [hpi]; ring_nf; simp

/-- Paper special derivative at `Real.sqrt 2` for `fRadial`. -/
theorem fRadial_hasDerivAt_sqrtTwo :  -- PORT: dropped `public`
    HasDerivAt fRadial (-(146 : ℝ) * Real.sqrt 2 / 4095 : ℂ) (Real.sqrt 2) := by
  /- Paper: `f'(√2) = -146 √2 / 4095`. -/
  have hpi : (π : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have ha' :
      HasDerivAt (fun r : ℝ => a (axisVec r))
        (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) (Real.sqrt 2) := by
    simpa [aRadial] using! (aRadial_hasDerivAt_sqrtTwo :  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
      HasDerivAt aRadial (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) (Real.sqrt 2))
  have hb' :
      HasDerivAt (fun r : ℝ => b (axisVec r))
        ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I) (Real.sqrt 2) := by
    simpa [bRadial] using! (bRadial_hasDerivAt_sqrtTwo :  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
      HasDerivAt bRadial ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I) (Real.sqrt 2))
  have hder0 :
      HasDerivAt
          (fun r : ℝ =>
            (-(π * Complex.I) / (113218560 : ℂ)) * a (axisVec r) -
              (Complex.I / ((262080 : ℂ) * π)) * b (axisVec r))
          ((-(π * Complex.I) / (113218560 : ℂ)) *
              (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) -
            (Complex.I / ((262080 : ℂ) * π)) *
              ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I))
          (Real.sqrt 2) :=
    (ha'.const_mul (-(π * Complex.I) / (113218560 : ℂ))).sub
      (hb'.const_mul (Complex.I / ((262080 : ℂ) * π)))
  have hder :
      HasDerivAt fRadial
          ((-(π * Complex.I) / (113218560 : ℂ)) *
              (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) -
            (Complex.I / ((262080 : ℂ) * π)) *
              ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I))
          (Real.sqrt 2) := by
    -- Unfold `fRadial` and then unfold `f`.
    assumption
  have hconst :
      (-(π * Complex.I) / (113218560 : ℂ)) *
          (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) -
        (Complex.I / ((262080 : ℂ) * π)) *
          ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I)
        =
        (-(146 : ℝ) * Real.sqrt 2 / 4095 : ℂ) := by
    field_simp [hpi]
    norm_num
  -- Replace the derivative constant by the simplified paper value.
  exact HasDerivAt.congr_deriv hder hconst

/-- Paper special value: `fRadial 2 = 0`. -/
theorem fRadial_two : fRadial 2 = 0 := by  -- PORT: dropped `public`
  /- Paper: `f(2)=0`. -/
  have ha : a (axisVec (2 : ℝ)) = 0 := by
    simpa [aRadial] using (aRadial_two : aRadial 2 = 0)
  have hb : b (axisVec (2 : ℝ)) = 0 := by
    simpa [bRadial] using (bRadial_two : bRadial 2 = 0)
  dsimp [fRadial]
  simp [Dim24.f, ha, hb]

/-- Paper special derivative at `2` for `fRadial`. -/
theorem fRadial_hasDerivAt_two : HasDerivAt fRadial (-(1 : ℝ) / 16380 : ℂ) 2 := by  -- PORT: dropped `public`
  /- Paper: `f'(2) = -1/16380` (and this is the unique simple root among the Leech radii ≥ 2). -/
  have hpi : (π : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have ha' :
      HasDerivAt (fun r : ℝ => a (axisVec r)) ((-3456 : ℂ) * Complex.I / (π : ℂ)) 2 := by
    simpa [aRadial] using! (aRadial_hasDerivAt_two :  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
      HasDerivAt aRadial ((-3456 : ℂ) * Complex.I / (π : ℂ)) 2)
  have hb' :
      HasDerivAt (fun r : ℝ => b (axisVec r)) ((-8 : ℝ) * (π : ℝ) * Complex.I) 2 := by
    simpa [bRadial] using! (bRadial_hasDerivAt_two :  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
      HasDerivAt bRadial ((-8 : ℝ) * (π : ℝ) * Complex.I) 2)
  have hder0 :
      HasDerivAt
          (fun r : ℝ =>
            (-(π * Complex.I) / (113218560 : ℂ)) * a (axisVec r) -
              (Complex.I / ((262080 : ℂ) * π)) * b (axisVec r))
          ((-(π * Complex.I) / (113218560 : ℂ)) * ((-3456 : ℂ) * Complex.I / (π : ℂ)) -
            (Complex.I / ((262080 : ℂ) * π)) * ((-8 : ℝ) * (π : ℝ) * Complex.I))
          2 :=
    (ha'.const_mul (-(π * Complex.I) / (113218560 : ℂ))).sub
      (hb'.const_mul (Complex.I / ((262080 : ℂ) * π)))
  have hder :
      HasDerivAt fRadial
          ((-(π * Complex.I) / (113218560 : ℂ)) * ((-3456 : ℂ) * Complex.I / (π : ℂ)) -
            (Complex.I / ((262080 : ℂ) * π)) * ((-8 : ℝ) * (π : ℝ) * Complex.I))
          2 := by
    assumption
  have hconst :
      (-(π * Complex.I) / (113218560 : ℂ)) * ((-3456 : ℂ) * Complex.I / (π : ℂ)) -
          (Complex.I / ((262080 : ℂ) * π)) * ((-8 : ℝ) * (π : ℝ) * Complex.I)
        =
        (-(1 : ℝ) / 16380 : ℂ) := by
    field_simp [hpi]
    norm_num
  exact HasDerivAt.congr_deriv hder hconst

/-- Paper special value: `fhatRadial (Real.sqrt 2) = 1 / 156`. -/
theorem fhatRadial_sqrtTwo : fhatRadial (Real.sqrt 2) = ((1 : ℂ) / 156) := by  -- PORT: dropped `public`
  /- Paper: `\hat f(√2) = 1/156`. -/
  have ha : a (axisVec (Real.sqrt 2)) = (725760 : ℂ) * Complex.I / (π : ℂ) := by
    simpa [aRadial] using (aRadial_sqrtTwo : aRadial (Real.sqrt 2) = _)
  have hb : b (axisVec (Real.sqrt 2)) = 0 := by
    simpa [bRadial] using (bRadial_sqrtTwo : bRadial (Real.sqrt 2) = _)
  have hpi : (π : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  change (FT f) (axisVec (Real.sqrt 2)) = (1 : ℂ) / 156
  rw [fourier_f]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [ha, hb]
  field_simp [hpi]; ring_nf; simp

/-- Paper special derivative at `Real.sqrt 2` for `fhatRadial`. -/
theorem fhatRadial_hasDerivAt_sqrtTwo :  -- PORT: dropped `public`
    HasDerivAt fhatRadial (-(5 : ℝ) * Real.sqrt 2 / 117 : ℂ) (Real.sqrt 2) := by
  /- Paper: `\hat f'(√2) = -5 √2 / 117`. -/
  have hpi : (π : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have ha' :
      HasDerivAt (fun r : ℝ => a (axisVec r))
        (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) (Real.sqrt 2) := by
    simpa [aRadial] using! (aRadial_hasDerivAt_sqrtTwo :  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
      HasDerivAt aRadial (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) (Real.sqrt 2))
  have hb' :
      HasDerivAt (fun r : ℝ => b (axisVec r))
        ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I) (Real.sqrt 2) := by
    simpa [bRadial] using! (bRadial_hasDerivAt_sqrtTwo :  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
      HasDerivAt bRadial ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I) (Real.sqrt 2))
  have hder0 :
      HasDerivAt
          (fun r : ℝ =>
            (-(π * Complex.I) / (113218560 : ℂ)) * a (axisVec r) +
              (Complex.I / ((262080 : ℂ) * π)) * b (axisVec r))
          ((-(π * Complex.I) / (113218560 : ℂ)) *
              (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) +
            (Complex.I / ((262080 : ℂ) * π)) *
              ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I))
          (Real.sqrt 2) :=
    (ha'.const_mul (-(π * Complex.I) / (113218560 : ℂ))).add
      (hb'.const_mul (Complex.I / ((262080 : ℂ) * π)))
  have hder :
      HasDerivAt fhatRadial
          ((-(π * Complex.I) / (113218560 : ℂ)) *
              (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) +
            (Complex.I / ((262080 : ℂ) * π)) *
              ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I))
          (Real.sqrt 2) := by
    change HasDerivAt (fun r : ℝ => (FT f) (axisVec r))
      ((-(π * Complex.I) / (113218560 : ℂ)) *
          (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) +
        (Complex.I / ((262080 : ℂ) * π)) * ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I))
      (Real.sqrt 2)
    rw [fourier_f]
    simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hder0
  have hconst :
      (-(π * Complex.I) / (113218560 : ℂ)) *
            (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (π : ℂ)) +
          (Complex.I / ((262080 : ℂ) * π)) * ((928 : ℝ) * (π : ℝ) * Real.sqrt 2 * Complex.I)
        =
        (-(5 : ℝ) * Real.sqrt 2 / 117 : ℂ) := by
    field_simp [hpi]
    norm_num
  exact HasDerivAt.congr_deriv hder hconst

/-- Paper special value: `fhatRadial 2 = 0`. -/
theorem fhatRadial_two : fhatRadial 2 = 0 := by  -- PORT: dropped `public`
  /- Paper: `\hat f(2)=0` (double root at `r=2`). -/
  have ha : a (axisVec (2 : ℝ)) = 0 := by
    simpa [aRadial] using (aRadial_two : aRadial 2 = 0)
  have hb : b (axisVec (2 : ℝ)) = 0 := by
    simpa [bRadial] using (bRadial_two : bRadial 2 = 0)
  change (FT f) (axisVec (2 : ℝ)) = (0 : ℂ)
  rw [fourier_f]
  simp [ha, hb]

/-- The root of `fhatRadial` at `2` is double, so the derivative vanishes. -/
theorem fhatRadial_hasDerivAt_two : HasDerivAt fhatRadial 0 2 := by  -- PORT: dropped `public`
  /- Paper: the root of `\hat f` at `r=2` is double, hence the derivative vanishes. -/
  have hpi : (π : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have ha' :
      HasDerivAt (fun r : ℝ => a (axisVec r)) ((-3456 : ℂ) * Complex.I / (π : ℂ)) 2 := by
    simpa [aRadial] using! (aRadial_hasDerivAt_two :  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
      HasDerivAt aRadial ((-3456 : ℂ) * Complex.I / (π : ℂ)) 2)
  have hb' :
      HasDerivAt (fun r : ℝ => b (axisVec r)) ((-8 : ℝ) * (π : ℝ) * Complex.I) 2 := by
    simpa [bRadial] using! (bRadial_hasDerivAt_two :  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
      HasDerivAt bRadial ((-8 : ℝ) * (π : ℝ) * Complex.I) 2)
  have hder0 :
      HasDerivAt
          (fun r : ℝ =>
            (-(π * Complex.I) / (113218560 : ℂ)) * a (axisVec r) +
              (Complex.I / ((262080 : ℂ) * π)) * b (axisVec r))
          ((-(π * Complex.I) / (113218560 : ℂ)) * ((-3456 : ℂ) * Complex.I / (π : ℂ)) +
            (Complex.I / ((262080 : ℂ) * π)) * ((-8 : ℝ) * (π : ℝ) * Complex.I))
          2 :=
    (ha'.const_mul (-(π * Complex.I) / (113218560 : ℂ))).add
      (hb'.const_mul (Complex.I / ((262080 : ℂ) * π)))
  have hder :
      HasDerivAt fhatRadial
          ((-(π * Complex.I) / (113218560 : ℂ)) * ((-3456 : ℂ) * Complex.I / (π : ℂ)) +
            (Complex.I / ((262080 : ℂ) * π)) * ((-8 : ℝ) * (π : ℝ) * Complex.I))
          2 := by
    change HasDerivAt (fun r : ℝ => (FT f) (axisVec r))
      ((-(π * Complex.I) / (113218560 : ℂ)) * ((-3456 : ℂ) * Complex.I / (π : ℂ)) +
        (Complex.I / ((262080 : ℂ) * π)) * ((-8 : ℝ) * (π : ℝ) * Complex.I))
      2
    rw [fourier_f]
    simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hder0
  have hconst :
      (-(π * Complex.I) / (113218560 : ℂ)) * ((-3456 : ℂ) * Complex.I / (π : ℂ)) +
          (Complex.I / ((262080 : ℂ) * π)) * ((-8 : ℝ) * (π : ℝ) * Complex.I)
        = (0 : ℂ) := by
    field_simp [hpi]
    norm_num
  exact HasDerivAt.congr_deriv hder hconst

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
