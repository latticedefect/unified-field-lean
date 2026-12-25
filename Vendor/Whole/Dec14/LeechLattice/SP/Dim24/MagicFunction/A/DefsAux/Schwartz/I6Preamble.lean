-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/MagicFunction/A/DefsAux/Schwartz/I6Preamble.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.ModularForms.Varphi  -- PORT: was `public import SpherePacking.Dim24.ModularForms.Varphi`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.ResToImagAxis  -- PORT: was `public import SpherePacking.ModularForms.ResToImagAxis`
import Mathlib.Analysis.Complex.Exponential  -- PORT: was `public import Mathlib.Analysis.Complex.Exponential`
import Vendor.Whole.Dec14.LeechLattice.SP.Integration.Measure  -- PORT: was `public import SpherePacking.Integration.Measure`
import Vendor.Whole.Dec14.LeechLattice.SP.Integration.SmoothIntegralIciOne  -- PORT: was `public import SpherePacking.Integration.SmoothIntegralIciOne`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Preamble for the `I₆'` tail integral

This file introduces the basic integrands and elementary bounds used to control and
differentiate the tail integral `I₆'` (the only integral over `t ∈ Set.Ici 1`).

## Main definitions
* `s` - the open set `(-1, ∞)` in the `x` variable
* `coeff`, `g`, `gN` - the building blocks of the integrand

## Main statements
* `coeff_norm`
* `g_norm_bound`
-/

namespace SpherePacking.Dim24

noncomputable section

namespace Schwartz

open MeasureTheory Filter Topology _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

namespace I6Smooth

/-!
## Differentiating under the `I₆'` integral
-/

/-- The open set `s = (-1, ∞)` where we differentiate the tail integral in `x`. -/
def s : Set ℝ := Set.Ioi (-1 : ℝ)  -- PORT: dropped `@[expose]`, dropped `public`

/-- `s` is open. -/
lemma isOpen_s : IsOpen s := isOpen_Ioi  -- PORT: dropped `public`

/-- The complex coefficient appearing in the exponential factor of the tail integrand. -/
def coeff (t : ℝ) : ℂ := Integration.SmoothIntegralIciOne.coeff t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The basic tail integrand built from `varphi(it)` and the exponential factor. -/
def g (x t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  Integration.SmoothIntegralIciOne.g (hf := varphi.resToImagAxis) x t

/-- The integrand `gN n x t = (coeff t) ^ n * g x t` used for iterated differentiation in `x`. -/
def gN (n : ℕ) (x t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  Integration.SmoothIntegralIciOne.gN (hf := varphi.resToImagAxis) n x t

/-- For `t ≥ 1`, the coefficient has norm `π t`. -/
lemma coeff_norm (t : ℝ) (ht : t ∈ Set.Ici (1 : ℝ)) : ‖coeff t‖ = Real.pi * t := by  -- PORT: dropped `public`
  simpa [coeff] using (Integration.SmoothIntegralIciOne.coeff_norm (t := t) ht)

/-- A basic norm bound for the integrand `g x t`. -/
lemma g_norm_bound (x : ℝ) (t : ℝ) :  -- PORT: dropped `public`
    ‖g x t‖ ≤ ‖varphi.resToImagAxis t‖ * Real.exp (-Real.pi * x * t) := by
  simpa [g] using
    (Integration.SmoothIntegralIciOne.g_norm_bound (hf := varphi.resToImagAxis) (x := x) (t := t))

end Schwartz.I6Smooth
end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
