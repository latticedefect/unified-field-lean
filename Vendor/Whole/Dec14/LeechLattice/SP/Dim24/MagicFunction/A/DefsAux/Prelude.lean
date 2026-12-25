-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/DefsAux/Prelude.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Auxiliary definitions for the dimension-24 +1 Fourier eigenfunction `a` (profile and integrals).
-/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Varphi  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Varphi`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.A.VarphiBounds  -- PORT: was `public import SpherePacking.Dim24.MagicFunction.A.VarphiBounds`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.ResToImagAxis  -- PORT: was `public import SpherePacking.ModularForms.ResToImagAxis`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.RadialSchwartz.OneSided  -- PORT: was `public import SpherePacking.ForMathlib.RadialSchwartz.OneSided`
import Vendor.Whole.Dec14.LeechLattice.SP.MagicFunction.IntegralParametrisations  -- PORT: was `public import SpherePacking.MagicFunction.IntegralParametrisations`
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier  -- PORT: was `public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier`
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas  -- PORT: was `public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas`
import Mathlib.Analysis.Calculus.ParametricIntegral  -- PORT: was `public import Mathlib.Analysis.Calculus.ParametricIntegral`
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics  -- PORT: was `public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`
import Mathlib.MeasureTheory.Integral.Bochner.Basic  -- PORT: was `public import Mathlib.MeasureTheory.Integral.Bochner.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Prelude for `a`

Auxiliary definitions for the dimension-24 `+1` Fourier eigenfunction `a` (profile and integrals).

## Main definitions
* `varphi'`
* `RealIntegrals.I₁'`, `RealIntegrals.I₂'`, `RealIntegrals.I₃'`
* `RealIntegrals.I₄'`, `RealIntegrals.I₅'`, `RealIntegrals.I₆'`
* `aProfile`

## Total extension of `varphi` to `ℂ`

We use a total extension `varphi' : ℂ → ℂ` which agrees with `varphi : ℍ → ℂ` on the upper half
plane and is `0` otherwise, matching the approach in the existing dimension-8 and dim-24 `b`
developments.
-/

open scoped UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open Complex _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open MagicFunction.Parametrisations intervalIntegral

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace SpherePacking.Dim24

noncomputable section


/-- Total extension of `varphi` to a function on `ℂ`, equal to `0` outside the upper half-plane. -/
def varphi' (z : ℂ) : ℂ := if hz : 0 < z.im then varphi ⟨z, hz⟩ else 0  -- PORT: dropped `@[expose]`, dropped `public`

/-- On points `z` with `0 < im z`, the extension `varphi'` agrees with `varphi`. -/
@[simp] lemma varphi'_def {z : ℂ} (hz : 0 < z.im) : varphi' z = varphi ⟨z, hz⟩ := by  -- PORT: dropped `public`
  simp [varphi', hz]

/-- On `ℍ`, the extension `varphi'` agrees with `varphi`. -/
@[simp] lemma varphi'_coe_upperHalfPlane (z : ℍ) : varphi' (z : ℂ) = varphi z := by  -- PORT: dropped `public`
  simp [varphi', UpperHalfPlane.im_pos z]

/-- The extension `varphi'` is a measurable function on `ℂ`. -/
lemma measurable_varphi' : Measurable (varphi' : ℂ → ℂ) := by  -- PORT: dropped `public`
  let s : Set ℂ := {z : ℂ | 0 < z.im}
  have hs : MeasurableSet s := by
    simpa [s] using
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ))
        Complex.continuous_im).measurableSet
  have hf : Measurable fun z : s => varphi (⟨(z : ℂ), z.property⟩ : ℍ) :=
    (varphi_holo'.continuous.comp (by
      fun_prop)).measurable
  simpa [varphi', s] using! (Measurable.dite (s := s) hf measurable_const hs)  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)

/-!
## Real-integral decomposition of the one-variable profile

We follow the contour integral decomposition in `dim_24.tex`, eq. (2.7) / (2.8) (`eq:conta`),
rewritten as a sum of integrals over the standard parametrizations `z₁', ..., z₆'`.

Here `u` corresponds to the paper's `r^2` in the exponential `exp(π i r^2 z)`.
-/

namespace RealIntegrals

/-! ### Complex integrands -/

namespace ComplexIntegrands

variable (u : ℝ)

/-- Complex integrand for the contour piece parametrized by `z₁'`. -/
def Φ₁' : ℂ → ℂ := fun z =>  -- PORT: dropped `@[expose]`, dropped `public`
  varphi' (-1 / (z + 1)) * (z + 1) ^ (10 : ℕ) * cexp (Real.pi * Complex.I * (u : ℂ) * z)

/-- Alias of `Φ₁'` used for the contour piece parametrized by `z₂'`. -/
def Φ₂' : ℂ → ℂ := Φ₁' u  -- PORT: dropped `@[expose]`, dropped `public`

/-- Complex integrand for the contour piece parametrized by `z₃'`. -/
def Φ₃' : ℂ → ℂ := fun z =>  -- PORT: dropped `@[expose]`, dropped `public`
  varphi' (-1 / (z - 1)) * (z - 1) ^ (10 : ℕ) * cexp (Real.pi * Complex.I * (u : ℂ) * z)

/-- Alias of `Φ₃'` used for the contour piece parametrized by `z₄'`. -/
def Φ₄' : ℂ → ℂ := Φ₃' u  -- PORT: dropped `@[expose]`, dropped `public`

/-- Complex integrand for the contour piece parametrized by `z₅'`. -/
def Φ₅' : ℂ → ℂ := fun z =>  -- PORT: dropped `@[expose]`, dropped `public`
  varphi' (-1 / z) * z ^ (10 : ℕ) * cexp (Real.pi * Complex.I * (u : ℂ) * z)

/-- Complex integrand for the contour piece parametrized by `z₆'`. -/
def Φ₆' : ℂ → ℂ := fun z =>  -- PORT: dropped `@[expose]`, dropped `public`
  varphi' z * cexp (Real.pi * Complex.I * (u : ℂ) * z)

end ComplexIntegrands

/-! ### Real integrands (parametrized along `z₁', ..., z₆'`) -/

namespace RealIntegrands

open ComplexIntegrands

variable (u : ℝ)

/-- Real integrand along `z₁'` for the profile decomposition. -/
def Φ₁ : ℝ → ℂ := fun t => (Complex.I : ℂ) * Φ₁' u (z₁' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Real integrand along `z₂'` for the profile decomposition. -/
def Φ₂ : ℝ → ℂ := fun t => Φ₂' u (z₂' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Real integrand along `z₃'` for the profile decomposition. -/
def Φ₃ : ℝ → ℂ := fun t => (Complex.I : ℂ) * Φ₃' u (z₃' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Real integrand along `z₄'` for the profile decomposition. -/
def Φ₄ : ℝ → ℂ := fun t => (-1 : ℂ) * Φ₄' u (z₄' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Real integrand along `z₅'` for the profile decomposition. -/
def Φ₅ : ℝ → ℂ := fun t => (Complex.I : ℂ) * Φ₅' u (z₅' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- Real integrand along `z₆'` for the profile decomposition. -/
def Φ₆ : ℝ → ℂ := fun t => (Complex.I : ℂ) * Φ₆' u (z₆' t)  -- PORT: dropped `@[expose]`, dropped `public`

end RealIntegrands

open RealIntegrands

/-! ### Real integrals -/

/-- The first contour integral `I₁'` in the profile decomposition. -/
def I₁' (u : ℝ) : ℂ := ∫ t in (0 : ℝ)..1, Φ₁ u t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The second contour integral `I₂'` in the profile decomposition. -/
def I₂' (u : ℝ) : ℂ := ∫ t in (0 : ℝ)..1, Φ₂ u t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The third contour integral `I₃'` in the profile decomposition. -/
def I₃' (u : ℝ) : ℂ := ∫ t in (0 : ℝ)..1, Φ₃ u t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The fourth contour integral `I₄'` in the profile decomposition. -/
def I₄' (u : ℝ) : ℂ := ∫ t in (0 : ℝ)..1, Φ₄ u t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The fifth contour integral `I₅'` in the profile decomposition. -/
def I₅' (u : ℝ) : ℂ := (-2 : ℂ) * ∫ t in (0 : ℝ)..1, Φ₅ u t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The sixth contour integral `I₆'` in the profile decomposition. -/
def I₆' (u : ℝ) : ℂ := (2 : ℂ) * ∫ t in Set.Ici (1 : ℝ), Φ₆ u t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The profile function defined as the sum `I₁' + I₂' + I₃' + I₄' + I₅' + I₆'`. -/
def a' (u : ℝ) : ℂ := I₁' u + I₂' u + I₃' u + I₄' u + I₅' u + I₆' u  -- PORT: dropped `@[expose]`, dropped `public`

end RealIntegrals

/-- One-variable profile used for the radial Schwartz function: `u ↦ a'(u)`. -/
def aProfile (u : ℝ) : ℂ := RealIntegrals.a' u  -- PORT: dropped `@[expose]`, dropped `public`

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
