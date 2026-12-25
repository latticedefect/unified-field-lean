-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/a/IntegralEstimates/I2.lean`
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
# Bounds for `I₂'`

This file proves the analytic estimates needed for the auxiliary integral `I₂'`: a representation
as an integral over `Ioo (0, 1)`, uniform exponential bounds, and Schwartz decay for iterated
derivatives in the parameter `r`.

## Main definitions
* `g`
* `coeff`, `gN`

## Main statements
* `I₂'_eq_integral_g_Ioo`
* `g_norm_bound_uniform`
* `decay'`
-/

namespace MagicFunction.a.IntegralEstimates.I₂

open scoped Function UpperHalfPlane Topology Real Complex _root_.Function _root_.UpperHalfPlane _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals MagicFunction.a.RadialFunctions
  MagicFunction.PolyFourierCoeffBound
open Complex Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral _root_.Complex _root_.Set _root_.Filter  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

variable (r : ℝ)

section Setup

/-- The integrand on `Ioo (0, 1)` whose set integral is `I₂'`. -/
noncomputable def g : ℝ → ℝ → ℂ := fun r t ↦  -- PORT: dropped `@[expose]`, dropped `public`
  φ₀'' (-1 / (t + I))
    * (t + I) ^ 2
    * cexp (-π * I * r)
    * cexp (π * I * r * t)
    * cexp (-π * r)

/-- Rewrite `I₂' r` as a set integral of `g r` over `Ioo (0, 1)`. -/
lemma I₂'_eq_integral_g_Ioo (r : ℝ) : I₂' r = ∫ t in Ioo (0 : ℝ) 1, g r t := by  -- PORT: dropped `public`
  simp [I₂'_eq, intervalIntegral_eq_integral_uIoc, zero_le_one, g, integral_Ioc_eq_integral_Ioo]

end Setup

----------------------------------------------------------------

section Bounding

section Bounding_Integrand

lemma I₂'_bounding_aux_1 (r : ℝ) : ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤
    ‖φ₀'' (-1 / (t + I))‖ * 2 * rexp (-π * r) := by
  intro t ht
  rw [g, norm_mul, norm_mul, norm_mul, mul_assoc, mul_assoc, norm_mul]
  gcongr
  · rw [norm_pow, ← normSq_eq_norm_sq, normSq_apply, add_re, ofReal_re, I_re, add_zero, add_im,
      ofReal_im, I_im, zero_add, mul_one]
    nlinarith [ht.1, ht.2]
  · conv_rhs => rw [← one_mul (rexp _), ← one_mul (rexp _)]
    gcongr <;> apply le_of_eq
    · calc
      _ = ‖cexp (((-π * r : ℝ) : ℂ) * I)‖ := by congr 2; push_cast; ac_rfl
      _ = 1 := norm_exp_ofReal_mul_I (-π * r)
    · calc
      _ = ‖cexp (((π * r * t : ℝ) : ℂ) * I)‖ := by congr 2; push_cast; ac_rfl
      _ = 1 := norm_exp_ofReal_mul_I (π * r * t)
    · rw [norm_exp]
      simp

lemma im_parametrisation_eq : ∀ t ∈ Ioo (0 : ℝ) 1, (-1 / (↑t + I)).im = 1 / (t ^ 2 + 1) :=
  fun t _ => by simpa using SpherePacking.Integration.im_neg_one_div_ofReal_add_I (t := t)

/-- A uniform lower bound on the imaginary part of the parametrisation `t ↦ -1 / (t + I)`. -/
lemma im_parametrisation_lower : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 < (-1 / (↑t + I)).im := by  -- PORT: dropped `public`
  intro t ht
  simpa [im_parametrisation_eq t ht] using
    (SpherePacking.Integration.one_half_lt_one_div_sq_add_one_of_mem_Ioo01 ht)

lemma im_parametrisation_upper : ∀ t ∈ Ioo (0 : ℝ) 1, (-1 / (↑t + I)).im < 1 := by
  intro t ht
  have h : (1 : ℝ) < t ^ 2 + 1 := by nlinarith [sq_pos_of_pos ht.1]
  simpa [im_parametrisation_eq t ht] using (one_div_lt_one_div_of_lt one_pos h)

end Bounding_Integrand

section Bounding_Integral

/-- A uniform-in-`r` bound on the integrand `g r t` on `Ioo (0, 1)`. -/
lemma g_norm_bound_uniform :  -- PORT: dropped `public`
    ∃ C₀ > 0, ∀ r : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, ‖g r t‖ ≤ C₀ * rexp (-π) * 2 * rexp (-π * r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_φ₀_le
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro r t ht
  have h0 := I₂'_bounding_aux_1 r t ht
  refine h0.trans ?_
  gcongr
  have him : 1 / 2 < (-1 / (↑t + I)).im := im_parametrisation_lower t ht
  have hpos : 0 < (-1 / (↑t + I)).im := one_half_pos.trans him
  have hz_half : 1 / 2 < (⟨-1 / (t + I), hpos⟩ : ℍ).im := by simpa using him
  simpa [φ₀'', hpos] using
    (norm_φ₀''_le_mul_exp_neg_pi_of_one_half_lt_im (C₀ := C₀) (hC₀_pos := hC₀_pos) (hC₀ := hC₀)
      (z := ⟨-1 / (t + I), hpos⟩) hz_half)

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
  (-π : ℂ) + (π * I) * ((t : ℂ) - 1)

/-- Continuity of `coeff`. -/
lemma continuous_coeff : Continuous coeff := by  -- PORT: dropped `public`
  simpa [coeff] using!
    (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)))

/-- A convenient expansion of `coeff t` as a sum. -/
lemma coeff_eq_sum (t : ℝ) :  -- PORT: dropped `public`
    coeff t = (-π * I : ℂ) + (π * I * (t : ℂ)) + (-π : ℂ) := by
  simp [coeff, sub_eq_add_neg, mul_add, mul_assoc, add_left_comm, add_comm]

/-- The integrand for the `n`-th derivative, obtained by multiplying `g` by `(coeff t) ^ n`. -/
def gN (n : ℕ) (r t : ℝ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  (coeff t) ^ n * g r t

/-- Uniform bound `‖coeff t‖ ≤ 2 * π` for `t ∈ Ioo (0, 1)`. -/
lemma coeff_norm_le (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :  -- PORT: dropped `public`
    ‖coeff t‖ ≤ 2 * π := by
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have ht1 : t ≤ 1 := le_of_lt ht.2
  have hsub : ‖(t : ℂ) - 1‖ ≤ 1 := by
    have habs : |t - 1| ≤ 1 := by
      grind only [= mem_Ioo, = abs.eq_1, = max_def]
    have hnorm : ‖(t : ℂ) - 1‖ = |t - 1| := by
      simpa [Real.norm_eq_abs] using (Complex.norm_real (t - 1))
    simpa [hnorm] using habs
  have hmul : ‖(π * I) * ((t : ℂ) - 1)‖ ≤ π := by
    calc
      ‖(π * I) * ((t : ℂ) - 1)‖ = ‖(π * I : ℂ)‖ * ‖(t : ℂ) - 1‖ := by simp
      _ ≤ ‖(π * I : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
      _ = π := by simp [Real.pi_pos.le]
  calc
    ‖coeff t‖ = ‖(-π : ℂ) + (π * I) * ((t : ℂ) - 1)‖ := rfl
    _ ≤ ‖(-π : ℂ)‖ + ‖(π * I) * ((t : ℂ) - 1)‖ := norm_add_le _ _
    _ ≤ π + π := by
      have hleft : ‖(-π : ℂ)‖ ≤ π :=
        le_of_eq (by simp [Real.pi_pos.le])
      exact add_le_add hleft hmul
    _ = 2 * π := by ring

/-- Expand `cexp ((r : ℂ) * coeff t)` into the product of exponentials used in `g`. -/
lemma exp_r_mul_coeff (r t : ℝ) :  -- PORT: dropped `public`
    cexp ((r : ℂ) * coeff t) =
      cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r : ℂ) := by
  simp [coeff_eq_sum, Complex.exp_add, add_assoc, mul_assoc, mul_add, mul_left_comm, mul_comm]

lemma iteratedDeriv_I₂'_eq_integral_gN (n : ℕ) :
    iteratedDeriv n I₂' = fun r : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, gN n r t := by
  have hg_cont (r : ℝ) : ContinuousOn (g r) (Ioo (0 : ℝ) 1) := by
    have hΦ : ContinuousOn (MagicFunction.a.RealIntegrands.Φ₂ (r := r)) (Ioo (0 : ℝ) 1) := by
      have h := (MagicFunction.a.RealIntegrands.Φ₂_contDiffOn (r := r)).continuousOn
      exact h.mono (by intro x hx; exact mem_Icc_of_Ioo hx)
    have hgEq : EqOn (g r) (MagicFunction.a.RealIntegrands.Φ₂ (r := r)) (Ioo (0 : ℝ) 1) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := mem_Icc_of_Ioo ht
      have hz : z₂' t = (-1 : ℂ) + t + I := z₂'_eq_of_mem ht'
      have hz_add : z₂' t + 1 = t + I := by simp [hz, add_left_comm, add_comm]
      have hexparg :
          (π : ℂ) * I * (r : ℂ) * (z₂' t : ℂ) =
            (-π * I * r : ℂ) + (π * I * r * t : ℂ) + (-π * r : ℂ) := by
        simp [hz, mul_add, mul_left_comm, mul_comm]
        ring_nf
        simp [I_sq]
      have hexp :
          cexp ((π : ℂ) * I * (r : ℂ) * (z₂' t : ℂ)) =
            cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r : ℂ) := by
        calc
          cexp ((π : ℂ) * I * (r : ℂ) * (z₂' t : ℂ))
              = cexp ((-π * I * r : ℂ) + (π * I * r * t : ℂ) + (-π * r : ℂ)) := by
                simp [hexparg]
          _ = cexp ((-π * I * r : ℂ) + (π * I * r * t : ℂ)) * cexp (-π * r : ℂ) := by
                simpa [add_assoc] using
                  (Complex.exp_add ((-π * I * r : ℂ) + (π * I * r * t : ℂ)) (-π * r : ℂ))
          _ = (cexp (-π * I * r) * cexp (π * I * r * t)) * cexp (-π * r : ℂ) := by
                simp [Complex.exp_add]
          _ = cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r : ℂ) := by
                ac_rfl
      have hexp' :
          cexp (π * I * r * (z₂' t : ℂ)) =
            cexp (-π * I * r) * cexp (π * I * r * t) * cexp (-π * r : ℂ) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hexp
      -- Avoid rewriting `z₂' t` itself; only rewrite `z₂' t + 1` and the exponential.
      simp [MagicFunction.a.RealIntegrands.Φ₂, MagicFunction.a.ComplexIntegrands.Φ₂',
        MagicFunction.a.ComplexIntegrands.Φ₁', g, hz_add, hexp']
      ac_rfl
    exact hΦ.congr hgEq
  let A : ℝ → ℂ := fun t : ℝ => φ₀'' (-1 / (t + I)) * (t + I) ^ 2
  have hg_repr : ∀ r t, g r t = A t * cexp ((r : ℂ) * coeff t) := by
    intro r t
    have hexp := (exp_r_mul_coeff (r := r) (t := t)).symm
    simpa [A, g, mul_assoc, mul_left_comm, mul_comm] using congrArg (fun z ↦ A t * z) hexp
  simpa [gN] using
    (iteratedDeriv_eq_setIntegral_pow_mul_of_uniform_bound_ball_one
      (I := I₂') (coeff := coeff) (g := g) (A := A) (hI := I₂'_eq_integral_g_Ioo)
      (hcoeff_cont := continuous_coeff) (hg_cont := hg_cont)
      (hg_bound := g_norm_bound_uniform) (hcoeff := coeff_norm_le) (hg_repr := hg_repr) n)

lemma iteratedDeriv_bound (n : ℕ) :
    ∃ C₁ > 0, ∀ r : ℝ, ‖iteratedDeriv n I₂' r‖ ≤ C₁ * rexp (-π * r) := by
  simpa using iteratedDeriv_bound_of_iteratedDeriv_eq_integral_pow_mul (n := n) g_norm_bound_uniform
    coeff_norm_le (by simpa [gN] using iteratedDeriv_I₂'_eq_integral_gN (n := n))

/--
Schwartz-style decay estimate for `I₂'`: all iterated derivatives decay faster than any power.

The prime in the name indicates that this result is about the auxiliary integral `I₂'`.
-/
theorem decay' : ∀ (k n : ℕ), ∃ C, ∀ (x : ℝ), 0 ≤ x →  -- PORT: dropped `public`
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂' x‖ ≤ C := by
  intro k n; rcases iteratedDeriv_bound (n := n) with ⟨C₁, hC₁_pos, hC₁⟩; simpa using
    (MagicFunction.a.IntegralEstimates.decay_of_bounding_uniform_norm_iteratedDeriv (I := I₂')
      (n := n) ⟨C₁, hC₁_pos, fun x _ => hC₁ x⟩ k)

end Schwartz_Decay.Higher_iteratedFDerivs
end I₂

end MagicFunction.a.IntegralEstimates

end SPPort  -- PORT: see the namespace line
