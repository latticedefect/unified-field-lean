# Injective.lean: what was found before writing Lean

path:line | name | statement | how it is used
---|---|---|---
Vendor/Whole/Nov18/GroundStateExists.lean:168 | `RH.GroundExists.integrable_of_memLp_support` | `MemLp θ 2` and `θ = 0` off `[−a, a]` ⟹ `Integrable θ` | θ is integrable (copied inline as a helper: importing the module would pull its cone)
.lake/packages/mathlib/Mathlib/Analysis/Fourier/FourierTransform.lean:242 | `VectorFourier.integral_fourierIntegral_smul_eq_flip` | `∫ 𝓕f • g = ∫ f • 𝓕g` for `f, g` integrable | with `f = θ` (as ℂ), `g = 𝓕⁻ψ`, ψ Schwartz: `∫ θ ψ = ∫ 𝓕θ · 𝓕⁻ψ = 0`
.lake/packages/mathlib/Mathlib/Analysis/Fourier/FourierTransform.lean:480 | `Real.fourier_real_eq_integral_exp_smul` | `𝓕 f w = ∫ exp(−2πi v w) • f v` | the transform of θ is cos part − i·sin part
.lake/packages/mathlib/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean:555 | `HasCompactSupport.toSchwartzMap` | smooth, compact support ⟹ Schwartz | the test function as a Schwartz map
.lake/packages/mathlib/Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean:98,118,135 | `SchwartzMap.fourier_coe`, `fourierInv_coe`, `instFourierInvPair` | `𝓕 (𝓕⁻ ψ) = ψ` on Schwartz maps | the test function is the transform of a Schwartz map
.lake/packages/mathlib/Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean:186 | `ae_eq_zero_of_integral_contDiff_smul_eq_zero` | `∫ g • f = 0` for all smooth compactly supported `g` ⟹ `f = 0` a.e. | θ = 0 a.e., so `∫ θ² = 0`
.lake/packages/mathlib/Mathlib/Analysis/Fourier/LpSpace.lean:87 | `MeasureTheory.Lp.norm_fourier_eq` (Plancherel on L²) | `‖𝓕 f‖ = ‖f‖` on `Lp 2` | not used: no bridge from the L² transform to the integral transform of an L¹ ∩ L² function was found
Theorems/Thm_RH_FreeItems_cosTransform_eq_fourier.lean | `RH.FreeItems.cosTransform_eq_fourier` | cosTransform = Fourier for continuous compactly supported g | not used: θ is not continuous

## Lemmas written here, with the searches that found nothing
- `fourier_eq_zero_of_cosTransform` (𝓕θ = 0 for even θ with vanishing cosine transform): grep Mathlib/Vendor for `fourier.*even`, `sinTransform`, `fourier_eq_cos`, `cosTransform_eq` (only the continuous compact-support version above).
- injectivity of the Fourier transform on L¹: grep `fourier.*[Ii]njective`, `fourierIntegral_inj`, `fourier_eq_zero` in Mathlib/Analysis/Fourier and Distribution: nothing for L¹ functions.
