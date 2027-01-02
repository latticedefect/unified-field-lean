import Vendor.Whole.Jan01.AlmostEveryGap.Defs

/-!
# Prime pairs at almost every gap, part A1: the fringes of the prime wave

Tom, 2027-01-01: "Almost-every-gap pairs", "I think you're not seeing the heck waves and interference".

The prime wave `S(α) = Σ_{n ≤ x} Λ(n) e(nα)` (`primeWave`) interferes with itself: `|S|² = Σ_{m,n} Λ(m)Λ(n) e((m − n)α)`, and the
waves `e(kα)` are orthogonal on `[0, 1]` (`Fringes.integral_ee_int`: `∫₀¹ e(kα) dα = [k = 0]`). So the `h`-th harmonic of the
intensity keeps exactly the pairs `m = n + h`:

* **`harmonic_eq`**: `∫₀¹ |S(α)|² e(−hα) dα = Σ_{n ≤ x − h} Λ(n) Λ(n + h)`, the pair count at gap `h` (`pairCount`).
* **`energy_eq`**: the case `h = 0`, `∫₀¹ |S|² = Σ_{n ≤ x} Λ(n)²`, the total energy of the wave.
* **`bessel`**: Bessel's inequality for the orthonormal waves `e(hα)` in `L²(0, 1]`: the harmonics of any square-integrable `f`
  carry at most its energy. It is Mathlib's Parseval on `(0, 1]` (`hasSum_sq_fourierCoeffOn`), the finite sum bounded by the full
  sum; `∫₀¹ f(α) e(−hα) dα` is `fourierCoeffOn _ f h`, the signs agreeing (`Fringes.integral_eq_fourierCoeffOn`).

Fed with `f = |S|² − (bright part)`, `bessel` spreads what is left off the bright fringes over all gaps (part A5).

**Triviality check.** These are identities of finite Fourier series and Parseval: the content of the route is in A2–A5. The
statements are the ones fixed in `dag/plans/2027-01-01_almost_every_gap.md`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlmostEveryGap

open Complex

namespace Fringes

open scoped ComplexConjugate

/-- `e(s + t) = e(s) e(t)`. -/
theorem ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  simp only [ee, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `conj e(t) = e(−t)`. -/
theorem conj_ee (t : ℝ) : conj (ee t) = ee (-t) := by
  simp only [ee, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  congr 1
  push_cast
  ring

theorem continuous_ee_mul (c : ℝ) : Continuous fun α : ℝ => ee (c * α) := by
  unfold ee
  fun_prop

/-- **Orthogonality of the waves on `[0, 1]`**: `∫₀¹ e(kα) dα = [k = 0]` for every integer `k`. -/
theorem integral_ee_int (k : ℤ) :
    ∫ α in (0:ℝ)..1, ee (k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp [ee]
  · have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hk'
    have e : ∀ α : ℝ, ee (k * α) = Complex.exp (2 * Real.pi * Complex.I * k * α) := fun α => by
      simp only [ee]
      congr 1
      push_cast
      ring
    simp only [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * k * ((1:ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one,
        show 2 * (Real.pi : ℂ) * Complex.I * k = k * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

/-- **The intensity of the prime wave, expanded**: `|S(α)|² e(−hα) = Σ_{m,n} Λ(m)Λ(n) e((m − n − h)α)`. -/
theorem sq_norm_primeWave_mul (x h : ℕ) (α : ℝ) :
    ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α)) =
      ∑ m ∈ Finset.Icc 1 x, ∑ n ∈ Finset.Icc 1 x,
        ((ArithmeticFunction.vonMangoldt m : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
          ee ((((m : ℤ) - n - h : ℤ) : ℝ) * α) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', primeWave, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_ee]
  have e : ee ((((m : ℤ) - n - h : ℤ) : ℝ) * α) = ee (m * α) * ee (-(n * α)) * ee (-(h * α)) := by
    rw [← ee_add, ← ee_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- `harmonic_eq` at every gap `h`, `h = 0` included. -/
theorem harmonic_eq_nat (x h : ℕ) :
    ∫ α in (0:ℝ)..1, ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α)) = (pairCount x h : ℂ) := by
  have hterm : ∀ (c : ℂ) (k : ℤ), Continuous fun α : ℝ => c * ee (k * α) :=
    fun c k => continuous_const.mul (continuous_ee_mul _)
  simp_rw [sq_norm_primeWave_mul]
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    (continuous_finsetSum _ fun n _ => hterm _ _).intervalIntegrable 0 1]
  have inner : ∀ m : ℕ,
      ∫ α in (0:ℝ)..1, ∑ n ∈ Finset.Icc 1 x,
          ((ArithmeticFunction.vonMangoldt m : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
            ee ((((m : ℤ) - n - h : ℤ) : ℝ) * α)
        = ∑ n ∈ Finset.Icc 1 x, if m = n + h then
            (ArithmeticFunction.vonMangoldt m : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0 := by
    intro m
    rw [intervalIntegral.integral_finsetSum fun n _ => (hterm _ _).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_ee_int]
    by_cases hmn : m = n + h
    · simp [hmn]
    · have h0 : ((m : ℤ) - n - h) ≠ 0 := by omega
      simp [h0, hmn]
  simp_rw [inner]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq']
  have hfilter : (Finset.Icc 1 x).filter (fun n => n + h ∈ Finset.Icc 1 x) = Finset.Icc 1 (x - h) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hfilter, pairCount]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- `∫₀¹ f(α) e(−hα) dα` is Mathlib's Fourier coefficient of `f` on `(0, 1]` at `h`. -/
theorem integral_eq_fourierCoeffOn (f : ℝ → ℂ) (h : ℤ) :
    ∫ α in (0:ℝ)..1, f α * ee (-(h * α)) = fourierCoeffOn (zero_lt_one' ℝ) f h := by
  rw [fourierCoeffOn_eq_integral]
  simp only [fourier_coe_apply]
  rw [sub_zero, div_one, one_smul]
  refine intervalIntegral.integral_congr fun α _ => ?_
  simp only [smul_eq_mul]
  rw [mul_comm (f α)]
  congr 1
  simp only [ee]
  congr 1
  push_cast
  ring

end Fringes

open Fringes

set_option linter.unusedVariables false in
/-- **The `h`-th harmonic of the primes' intensity is the pair count at gap `h`**:
`∫₀¹ |S(α)|² e(−hα) dα = Σ_{n ≤ x − h} Λ(n) Λ(n + h)`. The hypothesis `1 ≤ h` is not used: at `h = 0` it is `energy_eq`. -/
theorem harmonic_eq (x h : ℕ) (hh : 1 ≤ h) :
    ∫ α in (0:ℝ)..1, ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α)) = (pairCount x h : ℂ) :=
  harmonic_eq_nat x h

/-- **Bessel's inequality for the waves `e(hα)` on `(0, 1]`**: the harmonics of a square-integrable `f` carry at most its energy. -/
theorem bessel (f : ℝ → ℂ) (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)))
    (H : Finset ℤ) :
    ∑ h ∈ H, ‖∫ α in (0:ℝ)..1, f α * ee (-(h * α))‖ ^ 2 ≤ ∫ α in (0:ℝ)..1, ‖f α‖ ^ 2 := by
  have hP := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) hf
  simp_rw [integral_eq_fourierCoeffOn]
  calc ∑ h ∈ H, ‖fourierCoeffOn (zero_lt_one' ℝ) f h‖ ^ 2
      ≤ ∑' i, ‖fourierCoeffOn (zero_lt_one' ℝ) f i‖ ^ 2 :=
        hP.summable.sum_le_tsum H fun i _ => sq_nonneg _
    _ = ∫ α in (0:ℝ)..1, ‖f α‖ ^ 2 := by
        rw [hP.tsum_eq]
        simp

/-- **The energy of the prime wave**: `∫₀¹ |S|² = Σ_{n ≤ x} Λ(n)²`, the harmonic at `h = 0`. -/
theorem energy_eq (x : ℕ) :
    ∫ α in (0:ℝ)..1, ‖primeWave x α‖ ^ 2 = ∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
  have h0 := harmonic_eq_nat x 0
  simp only [Nat.cast_zero, zero_mul, neg_zero] at h0
  have hee0 : ee 0 = 1 := by simp [ee]
  simp only [hee0, mul_one, intervalIntegral.integral_ofReal] at h0
  rw [Complex.ofReal_injective h0, pairCount]
  simp [sq]

end RH.AlmostEveryGap

#print axioms RH.AlmostEveryGap.harmonic_eq
#print axioms RH.AlmostEveryGap.bessel
#print axioms RH.AlmostEveryGap.energy_eq
