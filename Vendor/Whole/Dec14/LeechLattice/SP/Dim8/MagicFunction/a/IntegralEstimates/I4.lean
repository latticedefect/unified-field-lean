-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/a/IntegralEstimates/I4.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan

M4R File
-/

-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.MagicFunction.PolyFourierCoeffBound  -- PORT: was `public import SpherePacking.MagicFunction.PolyFourierCoeffBound`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Integrability.RealIntegrands  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Integrability.RealIntegrands`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.IntegralEstimates.PowExpBounds  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.PowExpBounds`
import Mathlib.Analysis.Calculus.ParametricIntegral  -- PORT: was `public import Mathlib.Analysis.Calculus.ParametricIntegral`
import Mathlib.Analysis.Complex.RealDeriv  -- PORT: was `public import Mathlib.Analysis.Complex.RealDeriv`
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.DerivHelpers  -- PORT: was `import SpherePacking.ForMathlib.DerivHelpers`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.IntegralEstimates.BoundingAux  -- PORT: was `import SpherePacking.Dim8.MagicFunction.a.IntegralEstimates.BoundingAux`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Bounds for `I₄'`

This file proves the analytic estimates needed for the auxiliary integral `I₄'`: a representation
as an integral over `Ioo (0, 1)`, uniform exponential bounds, and Schwartz decay for iterated
derivatives in the parameter `r`.

## Main definitions
* `g`
* `coeff`, `gN`

## Main statements
* `I₄'_eq_integral_g_Ioo`
* `g_norm_bound_uniform`
* `decay'`
-/

namespace MagicFunction.a.IntegralEstimates.I₄

open scoped Function UpperHalfPlane Topology Real Complex _root_.Function _root_.UpperHalfPlane _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals MagicFunction.a.RadialFunctions
  MagicFunction.PolyFourierCoeffBound
open Complex Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral _root_.Complex _root_.Set _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

variable (r : ℝ)

section Setup

/-- The integrand on `Ioo (0, 1)` whose set integral is `I₄'`. -/
noncomputable def g : ℝ → ℝ → ℂ := fun r t ↦ -1  -- PORT: dropped `@[expose]`, dropped `public`
    * φ₀'' (-1 / (-t + I))
    * (-t + I) ^ 2
    * cexp (π * I * r)
    * cexp (-π * I * r * t)
    * cexp (-π * r)

/-- Rewrite `I₄' r` as a set integral of `g r` over `Ioo (0, 1)`. -/
lemma I₄'_eq_integral_g_Ioo (r : ℝ) : I₄' r = ∫ t in Ioo (0 : ℝ) 1, g r t := by  -- PORT: dropped `public`
  simp [I₄'_eq, intervalIntegral_eq_integral_uIoc, zero_le_one, g, integral_Ioc_eq_integral_Ioo]

end Setup

----------------------------------------------------------------

section Bounding

section Bounding_Integrand

lemma I₄'_bounding_aux_1 (r : ℝ) : ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤
    ‖φ₀'' (-1 / (-t + I))‖ * 2 * rexp (-π * r) := by
  intro t ht
  rw [g, norm_mul, norm_mul, norm_mul, mul_assoc, mul_assoc, norm_mul,
    norm_mul, norm_neg, norm_one, one_mul]
  gcongr
  · rw [norm_pow, ← normSq_eq_norm_sq, normSq_apply, add_re, neg_re, ofReal_re, I_re,
      add_zero, mul_neg, neg_mul, neg_neg, add_im, neg_im, ofReal_im, neg_zero, I_im, zero_add,
      mul_one]
    nlinarith [ht.1, ht.2]
  · conv_rhs => rw [← one_mul (rexp _), ← one_mul (rexp _)]
    gcongr <;> apply le_of_eq
    · simpa [mul_assoc, mul_left_comm, mul_comm] using norm_exp_ofReal_mul_I (π * r)
    · simpa [mul_assoc, mul_left_comm, mul_comm] using norm_exp_ofReal_mul_I (-π * r * t)
    · simp [norm_exp]

lemma im_parametrisation_eq : ∀ t ∈ Ioo (0 : ℝ) 1, (-1 / (-↑t + I)).im = 1 / (t ^ 2 + 1) :=
  fun t _ => by simpa using SpherePacking.Integration.im_neg_one_div_neg_ofReal_add_I (t := t)

/-- A uniform lower bound on the imaginary part of the parametrisation `t ↦ -1 / (-t + I)`. -/
lemma im_parametrisation_lower : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 < (-1 / (-↑t + I)).im := by  -- PORT: dropped `public`
  intro t ht
  simpa [im_parametrisation_eq t ht] using
    (SpherePacking.Integration.one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ht)

end Bounding_Integrand

section Bounding_Integral

/-- A uniform-in-`r` bound on the integrand `g r t` on `Ioo (0, 1)`. -/
lemma g_norm_bound_uniform :  -- PORT: dropped `public`
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_φ₀_le
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro r t ht
  have h0 := I₄'_bounding_aux_1 r t ht
  refine h0.trans ?_
  gcongr
  have him : 1 / 2 < (-1 / (-↑t + I)).im := im_parametrisation_lower t ht
  have hpos : 0 < (-1 / (-↑t + I)).im := one_half_pos.trans him
  have hz_half : 1 / 2 < (⟨-1 / (-t + I), hpos⟩ : ℍ).im := by simpa using him
  simpa [φ₀'', hpos] using
    (norm_φ₀''_le_mul_exp_neg_pi_of_one_half_lt_im (C₀ := C₀) (hC₀_pos := hC₀_pos) (hC₀ := hC₀)
      (z := ⟨-1 / (-t + I), hpos⟩) hz_half)

end Bounding.Bounding_Integral
----------------------------------------------------------------

noncomputable section Schwartz_Decay

open SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

section Higher_iteratedFDerivs

open scoped Topology

/--
The coefficient appearing in the exponent when rewriting `g r t` as
`A t * cexp ((r : ℂ) * coeff t)`.
-/
def coeff (t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (-π : ℂ) + (π * I) * (1 - (t : ℂ))

/-- Continuity of `coeff`. -/
lemma continuous_coeff : Continuous coeff := by  -- PORT: dropped `public`
  simpa [coeff] using!
    (continuous_const.add (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal)))

/-- A convenient expansion of `coeff t` as a sum. -/
lemma coeff_eq_sum (t : ℝ) :  -- PORT: dropped `public`
    coeff t = (π * I : ℂ) + (-π * I * (t : ℂ)) + (-π : ℂ) := by
  simp [coeff, sub_eq_add_neg, mul_add, mul_assoc, add_left_comm, add_comm]

/-- The integrand for the `n`-th derivative, obtained by multiplying `g` by `(coeff t) ^ n`. -/
def gN (n : ℕ) (r t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (coeff t) ^ n * g r t

/-- Uniform bound `‖coeff t‖ ≤ 2 * π` for `t ∈ Ioo (0, 1)`. -/
lemma coeff_norm_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :  -- PORT: dropped `public`
    ‖coeff t‖ ≤ 2 * π := by
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have ht1 : t ≤ 1 := le_of_lt ht.2
  have habs : |1 - t| ≤ 1 := by
    grind only [= mem_Ioo, = abs.eq_1, = max_def]
  have hsub : ‖(1 : ℂ) - (t : ℂ)‖ ≤ 1 := by
    have hnorm_sub : ‖(1 : ℂ) - (t : ℂ)‖ = |1 - t| := by
      simpa [Real.norm_eq_abs] using (Complex.norm_real (1 - t))
    simpa [hnorm_sub] using habs
  have hpi0 : (0 : ℝ) ≤ π := Real.pi_pos.le
  calc
    ‖coeff t‖ = ‖(-π : ℂ) + (π * I) * ((1 : ℂ) - (t : ℂ))‖ := by
      simp [coeff, sub_eq_add_neg, mul_add, mul_assoc]
    _ ≤ ‖(-π : ℂ)‖ + ‖(π * I) * ((1 : ℂ) - (t : ℂ))‖ := norm_add_le _ _
    _ ≤ π + π := by
      have hleft : ‖(-π : ℂ)‖ = π := by
        simp [Real.norm_eq_abs, abs_of_nonneg hpi0]
      have hleft' : ‖(-π : ℂ)‖ ≤ π := by simp [hleft]
      have hmul' : ‖(π * I) * ((1 : ℂ) - (t : ℂ))‖ ≤ π := by
        calc
          ‖(π * I) * ((1 : ℂ) - (t : ℂ))‖ = ‖(π * I : ℂ)‖ * ‖(1 : ℂ) - (t : ℂ)‖ := by simp
          _ ≤ ‖(π * I : ℂ)‖ * 1 := by
            exact mul_le_mul_of_nonneg_left hsub (norm_nonneg (π * I : ℂ))
          _ = π := by simp [hpi0]
      exact add_le_add hleft' hmul'
    _ = 2 * π := by ring

/-- Expand `cexp ((r : ℂ) * coeff t)` into the product of exponentials used in `g`. -/
lemma exp_r_mul_coeff (r t : ℝ) :  -- PORT: dropped `public`
    cexp ((r : ℂ) * coeff t) =
      cexp (π * I * r) * cexp (-π * I * r * t) * cexp (-π * r : ℂ) := by
  simp [coeff_eq_sum, Complex.exp_add, add_assoc, mul_add, mul_left_comm, mul_comm]

lemma iteratedDeriv_I₄'_eq_integral_gN (n : ℕ) :
    iteratedDeriv n I₄' = fun r : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, gN n r t := by
  have hg_cont (r : ℝ) : ContinuousOn (g r) (Ioo (0 : ℝ) 1) := by
    have hΦ : ContinuousOn (MagicFunction.a.RealIntegrands.Φ₄ (r := r)) (Ioo (0 : ℝ) 1) := by
      have h := (MagicFunction.a.RealIntegrands.Φ₄_contDiffOn (r := r)).continuousOn
      exact h.mono (by intro x hx; exact mem_Icc_of_Ioo hx)
    have hgEq : EqOn (g r) (MagicFunction.a.RealIntegrands.Φ₄ (r := r)) (Ioo (0 : ℝ) 1) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := mem_Icc_of_Ioo ht
      have hz : z₄' t = (1 : ℂ) - t + I := z₄'_eq_of_mem ht'
      have hz_sub : z₄' t - 1 = (-t : ℂ) + I := by
        simp [hz, sub_eq_add_neg, add_assoc, add_comm]
      have hz_coeff : (π * I : ℂ) * (z₄' t : ℂ) = coeff t := by
        simp [coeff, hz, sub_eq_add_neg, mul_add, mul_assoc, add_left_comm, add_comm]
      have hexp' :
          cexp (π * I * r * (z₄' t : ℂ)) =
            cexp (π * I * r) * cexp (-π * I * r * t) * cexp (-π * r : ℂ) := by
        have harg : (r : ℂ) * coeff t = (π * I * r : ℂ) * (z₄' t : ℂ) := by
          rw [← hz_coeff]
          ring
        simpa [mul_assoc, harg] using (exp_r_mul_coeff (r := r) (t := t))
      -- Avoid rewriting `z₄' t` itself; only rewrite `z₄' t - 1` and the exponential.
      simp [MagicFunction.a.RealIntegrands.Φ₄, MagicFunction.a.ComplexIntegrands.Φ₄',
        MagicFunction.a.ComplexIntegrands.Φ₃', g, hz_sub, hexp']
      ac_rfl
    exact hΦ.congr hgEq
  let A : ℝ → ℂ := fun t : ℝ => (-1 : ℂ) * φ₀'' (-1 / (-t + I)) * (-t + I) ^ 2
  have hg_repr : ∀ r t, g r t = A t * cexp ((r : ℂ) * coeff t) := by
    intro r t
    have hexp := (exp_r_mul_coeff (r := r) (t := t)).symm
    simpa [A, g, mul_assoc, mul_left_comm, mul_comm] using congrArg (fun z ↦ A t * z) hexp
  simpa [gN] using
    (iteratedDeriv_eq_setIntegral_pow_mul_of_uniform_bound_ball_one
      (I := I₄') (coeff := coeff) (g := g) (A := A) (hI := I₄'_eq_integral_g_Ioo)
      (hcoeff_cont := continuous_coeff) (hg_cont := hg_cont) (hg_bound := g_norm_bound_uniform)
      (hcoeff := coeff_norm_le) (hg_repr := hg_repr) n)

lemma iteratedDeriv_bound (n : ℕ) :
    ∃ C₁ > 0, ∀ r : ℝ, ‖iteratedDeriv n I₄' r‖ ≤ C₁ * rexp (-π * r) := by
  simpa using iteratedDeriv_bound_of_iteratedDeriv_eq_integral_pow_mul (I := I₄') (coeff := coeff)
    (g := g) (n := n) g_norm_bound_uniform coeff_norm_le
    (by simpa [gN] using (iteratedDeriv_I₄'_eq_integral_gN (n := n)))

/--
Schwartz-style decay estimate for `I₄'`: all iterated derivatives decay faster than any power.

The prime in the name indicates that this result is about the auxiliary integral `I₄'`.
-/
theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →  -- PORT: dropped `public`
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₄' x‖ ≤ C := by
  intro k n
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := iteratedDeriv_bound (n := n)
  simpa using
    (MagicFunction.a.IntegralEstimates.decay_of_bounding_uniform_norm_iteratedDeriv
      (I := I₄') (n := n) ⟨C₁, hC₁_pos, fun x _ => by simpa using hC₁ x⟩ k)

end Schwartz_Decay.Higher_iteratedFDerivs
end MagicFunction.a.IntegralEstimates.I₄

end SPPort  -- PORT: see the namespace line
