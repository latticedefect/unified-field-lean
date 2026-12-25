import Vendor.Whole.Dec25.SymSqEntire.Shimura.Interface
import Theorems.Thm_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma
import Theorems.Thm_RH_Bessel_Complex_integrableOn_and_integral_Ioi_cpow_mul_one_add_cpow_neg_eq_Gamma_mul_Gamma_div

/-!
# The archimedean integral of Shimura's method: `∫₀^∞ 2K_ν(x) e^{−x} x^{u−1} dx`

`archInt_eq`: for `|Re ν| < Re u`,
`archInt ν u = √π 2^{1−u} Γ(u+ν) Γ(u−ν) / Γ(u+½)`.
The first clause of `LocalFactors` (`Interface.lean`) is the case `Re ν = 0`, `Re u > 0`.

**Used by name.**
* `MellinK.F`, `MellinK.integrable_F`, `MellinK.F_eq`: the kernel `x^{u−1} e^{−x(t+1/t)/2} t^{ν−1}` and its integrability on
  the quadrant (`Solutions/S_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma.lean`).
* `RH.Bessel.Complex.integrableOn_and_integral_Ioi_cpow_mul_one_add_cpow_neg_eq_Gamma_mul_Gamma_div`: the Beta integral on
  `(0, ∞)` (`Theorems/Thm_RH_Bessel_Complex_integrableOn_and_integral_Ioi_cpow_mul_one_add_cpow_neg_eq_Gamma_mul_Gamma_div.lean`).
* Mathlib: `Complex.integral_cpow_mul_exp_neg_mul_Ioi`, `Complex.Gamma_mul_Gamma_add_half`.

**New.** The factor `e^{−x}`: it keeps the kernel integrable, and it completes `(t + 1/t)/2` to `(1+t)²/(2t)`, so the inner
integral is `Γ(u) (2t)^u (1+t)^{−2u}` and the outer one is a Beta integral.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex MeasureTheory Set RH.Bessel.ArchBessel
open P2MW.S_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma.RH.Bessel.ArchBessel

/-- The kernel `F ν u (x, t) = x^{u−1} e^{−x(t+1/t)/2} t^{ν−1}` stays integrable on the quadrant after `e^{−x}`. -/
theorem integrable_F_mul_exp (ν u : ℂ) (hu : |ν.re| < u.re) :
    Integrable (fun p : ℝ × ℝ => ((Real.exp (-p.1) : ℝ) : ℂ) * MellinK.F ν u p)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine (MellinK.integrable_F ν u hu).bdd_mul (c := 1) ?_ ?_
  · exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_fst.neg)).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun p hp => ?_
    have hx : 0 < p.1 := hp.1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)

/-- The inner integral: `∫₀^∞ e^{−x} x^{u−1} e^{−x(t+1/t)/2} t^{ν−1} dx = 2^u Γ(u) t^{u+ν−1} (1+t)^{−2u}`. -/
theorem integral_F_mul_exp (ν u : ℂ) (hu : 0 < u.re) {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * MellinK.F ν u (x, t) =
      (2 : ℂ) ^ u * Complex.Gamma u *
        ((t : ℂ) ^ (u + ν - 1) * (((1 + t : ℝ)) : ℂ) ^ (-((u + ν) + (u - ν)))) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h1t : 0 < 1 + t := by positivity
  have h1t0 : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1t.ne'
  have hc : 0 < (t + t⁻¹) / 2 + 1 := by positivity
  have hpt : ∀ x : ℝ, ((Real.exp (-x) : ℝ) : ℂ) * MellinK.F ν u (x, t) = (t : ℂ) ^ (ν - 1) *
      ((x : ℂ) ^ (u - 1) * Complex.exp (-((((t + t⁻¹) / 2 + 1 : ℝ) : ℂ) * (x : ℂ)))) := by
    intro x
    have e : Complex.exp (-((((t + t⁻¹) / 2 + 1 : ℝ) : ℂ) * (x : ℂ))) =
        Complex.exp (-(x : ℂ)) * Complex.exp (-((((t + t⁻¹) / 2 : ℝ) : ℂ) * (x : ℂ))) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [MellinK.F_eq, e, Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi hu hc]
  have e1 : (1 : ℂ) / ((((t + t⁻¹) / 2 + 1 : ℝ)) : ℂ) =
      ((2 : ℝ) : ℂ) * ((t * (1 + t) ^ (-2 : ℝ) : ℝ) : ℂ) := by
    have h : (1 : ℝ) / ((t + t⁻¹) / 2 + 1) = 2 * (t * (1 + t) ^ (-2 : ℝ)) := by
      rw [Real.rpow_neg h1t.le, Real.rpow_two]
      field_simp
      ring
    rw [← Complex.ofReal_mul, ← h]
    push_cast
    ring
  have e2 : ((((1 + t) ^ (-2 : ℝ) : ℝ)) : ℂ) ^ u = ((1 + t : ℝ) : ℂ) ^ (-((u + ν) + (u - ν))) := by
    rw [← Complex.cpow_mul_ofReal_nonneg h1t.le]
    congr 1
    push_cast
    ring
  have e3 : (t : ℂ) ^ (u + ν - 1) = (t : ℂ) ^ (ν - 1) * (t : ℂ) ^ u := by
    rw [← Complex.cpow_add _ _ ht0]
    congr 1
    ring
  rw [e1, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ht.le (by positivity), e2, e3, Complex.ofReal_ofNat]
  ring

/-- `archInt ν u = 2^u Γ(u) Γ(u+ν) Γ(u−ν) / Γ(2u)` for `|Re ν| < Re u`. -/
theorem archInt_eq_beta (ν u : ℂ) (hu : |ν.re| < u.re) :
    archInt ν u = (2 : ℂ) ^ u * Complex.Gamma u *
      (Complex.Gamma (u + ν) * Complex.Gamma (u - ν) / Complex.Gamma (2 * u)) := by
  have hσ : 0 < u.re := lt_of_le_of_lt (abs_nonneg _) hu
  have ha : 0 < (u + ν).re := by
    rw [Complex.add_re]
    linarith [neg_abs_le ν.re]
  have hb : 0 < (u - ν).re := by
    rw [Complex.sub_re]
    linarith [le_abs_self ν.re]
  have hpt : ∀ x : ℝ, besselKernel ν x * ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (u - 1) =
      ∫ t in Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * MellinK.F ν u (x, t) := by
    intro x
    simp only [MellinK.F]
    rw [integral_const_mul, integral_const_mul, ← besselKernel_def]
    ring
  unfold archInt
  simp_rw [hpt]
  rw [integral_integral_swap (f := fun x t => ((Real.exp (-x) : ℝ) : ℂ) * MellinK.F ν u (x, t))
      (integrable_F_mul_exp ν u hu),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => integral_F_mul_exp ν u hσ ht), integral_const_mul,
    (RH.Bessel.Complex.integrableOn_and_integral_Ioi_cpow_mul_one_add_cpow_neg_eq_Gamma_mul_Gamma_div
      (u + ν) (u - ν) ha hb).2, show u + ν + (u - ν) = 2 * u by ring]

/-- **The archimedean integral**, for `|Re ν| < Re u`:
`∫₀^∞ besselKernel ν x e^{−x} x^{u−1} dx = √π 2^{1−u} Γ(u+ν) Γ(u−ν) / Γ(u+½)`. -/
theorem archInt_eq (ν u : ℂ) (hu : |ν.re| < u.re) :
    archInt ν u = (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ (1 - u) * Complex.Gamma (u + ν) * Complex.Gamma (u - ν) /
      Complex.Gamma (u + 1 / 2) := by
  have hσ : 0 < u.re := lt_of_le_of_lt (abs_nonneg _) hu
  have h2 : Complex.Gamma (2 * u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hσ)
  have h3 : Complex.Gamma (u + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.add_re]
    norm_num
    linarith)
  have hdup := Complex.Gamma_mul_Gamma_add_half u
  have hpow : (2 : ℂ) ^ (1 - u) = (2 : ℂ) ^ u * (2 : ℂ) ^ (1 - 2 * u) := by
    rw [← Complex.cpow_add _ _ two_ne_zero]
    congr 1
    ring
  rw [archInt_eq_beta ν u hu, hpow, mul_div_assoc', div_eq_div_iff h2 h3]
  linear_combination ((2 : ℂ) ^ u * Complex.Gamma (u + ν) * Complex.Gamma (u - ν)) * hdup

end RH.GravityLaw.SymSqEntireProof.Shimura

end

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.archInt_eq_beta
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.archInt_eq
