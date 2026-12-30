import Vendor.Whole.Dec30.WaveSystem.TrackA.RemainderDomination

/-!
# Track A, 3: the remainder theta averages to zero over a period

**Tree hits used by name.** `RH.Paths.Scattering.latExp` (`EisensteinTheta.lean`); `rTheta_eq`, `hasSum_rSeries`, `pt`
(`TrackA/ThetaSplit.lean`); `rTermR`, `norm_rTerm_le`, `summable_rTermR` (`TrackA/RemainderDomination.lean`). Mathlib:
`integral_exp_mul_complex`, `Complex.exp_int_mul_two_pi_mul_I`, `intervalIntegral.hasSum_integral_of_dominated_convergence`
(the tree's `hasSum_integral_eisSummandS_vendored` swaps a lattice sum and `∫₀¹` the same way).

**Here.** The mode `(m, k)` of the Poisson-summed theta carries the phase `e^{2πi x m k}`; for `m k ≠ 0` its integral over a
period is zero (`integral_mode`). The sizes of the modes do not depend on `x`, so the sum and the integral swap:
* **`integral_rSeries`**, **`integral_rTheta`**: `∫₀¹ rTheta (x + iy) t dx = 0` for `t > 0`;
* `integral_latTheta`: so `∫₀¹ Θ_{x+iy}(t) dx = ctTheta y t`: the constant term of the lattice theta is the constant-term theta.

**What is not here.** The Mellin transform of these identities (`ThetaPairs`, `ConstantTerm`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackA

open Complex Real Filter Topology MeasureTheory Set RH.Paths.Scattering
open UpperHalfPlane hiding I

/-- The mode `(m, k)` at `x + iy`: `e^{−πtym² − π(y/t)k²} · e^{2πi(mk)x}`. -/
theorem cexp_latExp_pt {y : ℝ} (hy : 0 < y) (x t : ℝ) (m k : ℤ) :
    cexp (latExp (pt hy x) t m k) =
      cexp ((-(π * t * y) * (m : ℝ) ^ 2 - π * (y / t) * (k : ℝ) ^ 2 : ℝ) : ℂ) *
        cexp (2 * π * I * ((m * k : ℤ) : ℂ) * x) := by
  rw [← Complex.exp_add]
  unfold latExp
  simp only [pt_re, pt_im]
  congr 1
  push_cast
  ring

/-- **A mode with `m k ≠ 0` averages to zero over a period.** -/
theorem integral_mode {y : ℝ} (hy : 0 < y) (t : ℝ) {m k : ℤ} (h : m * k ≠ 0) :
    ∫ x in (0 : ℝ)..1, cexp (latExp (pt hy x) t m k) = 0 := by
  simp_rw [cexp_latExp_pt hy]
  rw [intervalIntegral.integral_const_mul]
  have hc : (2 * π * I * ((m * k : ℤ) : ℂ)) ≠ 0 := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hmk : ((m * k : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero) hmk
  rw [integral_exp_mul_complex hc]
  have h1 : cexp (2 * π * I * ((m * k : ℤ) : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_one, mul_one, show 2 * (π : ℂ) * I * ((m * k : ℤ) : ℂ) = ((m * k : ℤ) : ℂ) * (2 * π * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I (m * k)
  rw [h1]
  simp

theorem integral_rTerm {y : ℝ} (hy : 0 < y) (t : ℝ) (p : ℤ × ℤ) :
    ∫ x in (0 : ℝ)..1, (if p.1 * p.2 = 0 then (0 : ℂ) else cexp (latExp (pt hy x) t p.1 p.2)) = 0 := by
  by_cases h : p.1 * p.2 = 0
  · simp [h]
  · simp only [h, if_false]
    exact integral_mode hy t h

theorem continuous_mode {y : ℝ} (hy : 0 < y) (t : ℝ) (m k : ℤ) :
    Continuous fun x : ℝ => cexp (latExp (pt hy x) t m k) := by
  simp_rw [cexp_latExp_pt hy]
  fun_prop

/-- **The off-axis modes average to zero**: `∫₀¹ rSeries (x + iy) t dx = 0`. -/
theorem integral_rSeries {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, rSeries (pt hy x) t = 0 := by
  have hb := summable_rTermR hy ht
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
    (F := fun (p : ℤ × ℤ) (x : ℝ) => if p.1 * p.2 = 0 then (0 : ℂ) else cexp (latExp (pt hy x) t p.1 p.2))
    (f := fun x => rSeries (pt hy x) t) (fun p _ => rTermR y t p)
    (fun p => by
      by_cases h : p.1 * p.2 = 0
      · simp only [h, if_true]; exact aestronglyMeasurable_const
      · simp only [h, if_false]; exact (continuous_mode hy t p.1 p.2).aestronglyMeasurable)
    (fun p => Filter.Eventually.of_forall fun x _ => by
      have := norm_rTerm_le (pt hy x) t p
      rwa [pt_im] at this)
    (Filter.Eventually.of_forall fun _ _ => hb)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ => hasSum_rSeries (pt hy x) ht)
  have h0 : HasSum (fun p : ℤ × ℤ => ∫ x in (0 : ℝ)..1,
      (if p.1 * p.2 = 0 then (0 : ℂ) else cexp (latExp (pt hy x) t p.1 p.2))) 0 := by
    simp_rw [integral_rTerm hy t]
    exact hasSum_zero
  exact hsum.unique h0

/-- **The remainder averages to zero**: `∫₀¹ rTheta (x + iy) t dx = 0` for `t > 0`. -/
theorem integral_rTheta {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, rTheta (pt hy x) t = 0 := by
  have e : ∀ x : ℝ, rTheta (pt hy x) t = ((Real.sqrt (t / y))⁻¹ : ℝ) * rSeries (pt hy x) t := by
    intro x
    rw [rTheta_eq _ ht, pt_im]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_rSeries hy ht, mul_zero]

/-- The off-axis series is continuous in `x` (its modes have sizes independent of `x`). -/
theorem continuous_rSeries_pt {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    Continuous fun x : ℝ => rSeries (pt hy x) t := by
  refine continuous_tsum (fun p => ?_) (summable_rTermR hy ht) (fun p x => ?_)
  · by_cases h : p.1 * p.2 = 0
    · simp only [h, if_true]; exact continuous_const
    · simp only [h, if_false]; exact continuous_mode hy t p.1 p.2
  · have := norm_rTerm_le (pt hy x) t p
    rwa [pt_im] at this

theorem continuous_rTheta_pt {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    Continuous fun x : ℝ => rTheta (pt hy x) t := by
  have e : (fun x => rTheta (pt hy x) t) = fun x => ((Real.sqrt (t / y))⁻¹ : ℝ) * rSeries (pt hy x) t := by
    funext x
    rw [rTheta_eq _ ht, pt_im]
  rw [e]
  exact continuous_const.mul (continuous_rSeries_pt hy ht)

/-- **The constant term of the lattice theta is the constant-term theta**: `∫₀¹ Θ_{x+iy}(t) dx = ctTheta y t`. -/
theorem integral_latTheta {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, latTheta (pt hy x) t = ctTheta y t := by
  have e : ∀ x : ℝ, latTheta (pt hy x) t = ctTheta y t + rTheta (pt hy x) t := by
    intro x
    rw [rTheta, pt_im]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuous_rTheta_pt hy ht).intervalIntegrable 0 1), integral_rTheta hy ht]
  simp

end RH.WaveSystem.TrackA
