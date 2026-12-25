import Vendor.Whole.Dec25.SymSqEntire.Shimura.Interface
import Theorems.Thm_RH_Bessel_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma
import Theorems.Thm_RH_Bessel_ArchBessel_hasDerivAt_besselKernel

/-!
# Shimura's integral, piece 3: the integrals in `y`

`yTerm ν u a c y = besselKernel ν (a y) e^{−cy} y^{u−1}` is the `y`-part of one term of the double series of `ψ(4z) θ̄(z)`
(`a = 8π|n|`, `c = 2πm²`). For `|Re ν| < Re u`, `a > 0`, `c ≥ 0`:

* `integrableOn_yTerm`: it is integrable on `y > 0`;
* `integral_norm_yTerm_le`: `∫ ‖yTerm‖ ≤ a^{−σ} absMellin ν σ`, `σ = Re u`;
* `integral_norm_yTerm_le'`: `∫ ‖yTerm‖ ≤ c⁻¹ a^{−(σ−1)} absMellin ν (σ−1)` when `c > 0` and `|Re ν| < σ − 1` (`e^{−x} ≤ 1/x`);
* `integral_yTerm_diag`: at `c = a`, `∫ yTerm = a^{−u} archInt ν u`.

**Used by name.** `mellin_besselKernel_eq_mul_Gamma_mul_Gamma`, `hasDerivAt_besselKernel`
(`Theorems/Thm_RH_Bessel_ArchBessel_*`), `archInt` (`Interface.lean`); Mathlib's `mellin_comp_mul_left`,
`integral_comp_mul_left_Ioi`. **New**: the four statements. They hold for every `ν`; no wave enters.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex RH.Bessel.ArchBessel MeasureTheory Set

/-- `besselKernel ν (a y) e^{−cy} y^{u−1}`. -/
def yTerm (ν u : ℂ) (a c y : ℝ) : ℂ :=
  besselKernel ν (a * y) * ((Real.exp (-(c * y)) : ℝ) : ℂ) * (y : ℂ) ^ (u - 1)

/-- `∫₀^∞ |besselKernel ν t| t^{σ−1} dt`. -/
def absMellin (ν : ℂ) (σ : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), ‖besselKernel ν t‖ * t ^ (σ - 1)

theorem absMellin_nonneg (ν : ℂ) (σ : ℝ) : 0 ≤ absMellin ν σ :=
  setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => by positivity

theorem continuousOn_besselKernel (ν : ℂ) : ContinuousOn (fun t : ℝ => besselKernel ν t) (Ioi 0) :=
  fun t ht => (hasDerivAt_besselKernel ν t ht).continuousAt.continuousWithinAt

theorem integrableOn_absMellin {ν : ℂ} {σ : ℝ} (h : |ν.re| < σ) :
    IntegrableOn (fun t : ℝ => ‖besselKernel ν t‖ * t ^ (σ - 1)) (Ioi 0) := by
  have h1 := (mellin_besselKernel_eq_mul_Gamma_mul_Gamma ν (σ : ℂ) (by simpa using h)).1.norm
  refine h1.congr ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_))
  have ht' : 0 < t := ht
  simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht']
  simp [mul_comm]

theorem absMellin_scale (ν : ℂ) (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    EqOn (fun y : ℝ => ‖besselKernel ν (a * y)‖ * y ^ (σ - 1))
      (fun y : ℝ => a ^ (1 - σ) * (‖besselKernel ν (a * y)‖ * (a * y) ^ (σ - 1))) (Ioi 0) := by
  intro y hy
  have hy' : 0 < y := hy
  have e : a ^ (1 - σ) * a ^ (σ - 1) = 1 := by rw [← Real.rpow_add ha]; simp
  simp only
  rw [Real.mul_rpow ha.le hy'.le]
  linear_combination (-(‖besselKernel ν (a * y)‖ * y ^ (σ - 1))) * e

theorem integrableOn_scale {ν : ℂ} {σ : ℝ} (h : |ν.re| < σ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => ‖besselKernel ν (a * y)‖ * y ^ (σ - 1)) (Ioi 0) := by
  have h1 := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => ‖besselKernel ν t‖ * t ^ (σ - 1)) 0 ha).2
    (by simpa using integrableOn_absMellin h)
  exact (integrableOn_congr_fun (absMellin_scale ν σ ha) measurableSet_Ioi).2 (h1.const_mul _)

theorem integral_scale (ν : ℂ) (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), ‖besselKernel ν (a * y)‖ * y ^ (σ - 1) = a ^ (-σ) * absMellin ν σ := by
  rw [setIntegral_congr_fun measurableSet_Ioi (absMellin_scale ν σ ha), integral_const_mul,
    integral_comp_mul_left_Ioi (fun t : ℝ => ‖besselKernel ν t‖ * t ^ (σ - 1)) 0 ha, mul_zero, smul_eq_mul, ← mul_assoc,
    absMellin]
  congr 1
  rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]
  congr 1
  ring

theorem norm_yTerm (ν u : ℂ) (a c : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖yTerm ν u a c y‖ = ‖besselKernel ν (a * y)‖ * Real.exp (-(c * y)) * y ^ (u.re - 1) := by
  rw [yTerm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

theorem aestronglyMeasurable_yTerm (ν u : ℂ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    AEStronglyMeasurable (yTerm ν u a c) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact (continuousOn_besselKernel ν).comp (by fun_prop : Continuous fun y : ℝ => a * y).continuousOn
      fun y hy => mul_pos ha hy
  · exact (by fun_prop : Continuous fun y : ℝ => ((Real.exp (-(c * y)) : ℝ) : ℂ)).continuousOn
  · exact fun y hy => (Complex.continuousAt_ofReal_cpow_const y (u - 1)
      (Or.inr (ne_of_gt hy))).continuousWithinAt

theorem norm_yTerm_le (ν u : ℂ) (a : ℝ) {c : ℝ} (hc : 0 ≤ c) {y : ℝ} (hy : 0 < y) :
    ‖yTerm ν u a c y‖ ≤ ‖besselKernel ν (a * y)‖ * y ^ (u.re - 1) := by
  rw [norm_yTerm ν u a c hy]
  have h1 : Real.exp (-(c * y)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hc hy.le; linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) h1) (by positivity)

theorem norm_yTerm_le' (ν u : ℂ) (a : ℝ) {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    ‖yTerm ν u a c y‖ ≤ c⁻¹ * (‖besselKernel ν (a * y)‖ * y ^ (u.re - 1 - 1)) := by
  rw [norm_yTerm ν u a c hy]
  have hcy : 0 < c * y := mul_pos hc hy
  have h1 : Real.exp (-(c * y)) ≤ (c * y)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hcy (by have := Real.add_one_le_exp (c * y); linarith)
  calc ‖besselKernel ν (a * y)‖ * Real.exp (-(c * y)) * y ^ (u.re - 1)
      ≤ ‖besselKernel ν (a * y)‖ * (c * y)⁻¹ * y ^ (u.re - 1) := by gcongr
    _ = _ := by rw [Real.rpow_sub_one hy.ne' (u.re - 1), mul_inv]; ring

/-- One term is integrable in `y`. -/
theorem integrableOn_yTerm {ν u : ℂ} (h : |ν.re| < u.re) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn (yTerm ν u a c) (Ioi 0) :=
  (integrableOn_scale h ha).mono' (aestronglyMeasurable_yTerm ν u ha c)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun _ hy => norm_yTerm_le ν u a hc hy))

theorem integral_norm_yTerm_le {ν u : ℂ} (h : |ν.re| < u.re) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    ∫ y in Ioi (0 : ℝ), ‖yTerm ν u a c y‖ ≤ a ^ (-u.re) * absMellin ν u.re := by
  rw [← integral_scale ν u.re ha]
  exact setIntegral_mono_on (integrableOn_yTerm h ha hc).norm (integrableOn_scale h ha) measurableSet_Ioi
    fun _ hy => norm_yTerm_le ν u a hc hy

theorem integral_norm_yTerm_le' {ν u : ℂ} (h : |ν.re| < u.re - 1) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ y in Ioi (0 : ℝ), ‖yTerm ν u a c y‖ ≤ c⁻¹ * (a ^ (-(u.re - 1)) * absMellin ν (u.re - 1)) := by
  rw [← integral_scale ν (u.re - 1) ha, ← integral_const_mul]
  exact setIntegral_mono_on (integrableOn_yTerm (by linarith) ha hc.le).norm ((integrableOn_scale h ha).const_mul _)
    measurableSet_Ioi fun _ hy => norm_yTerm_le' ν u a hc hy

/-- **The diagonal term**: `∫₀^∞ besselKernel ν (a y) e^{−ay} y^{u−1} dy = a^{−u} archInt ν u`. -/
theorem integral_yTerm_diag (ν u : ℂ) {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), yTerm ν u a a y = (a : ℂ) ^ (-u) * archInt ν u := by
  have h := mellin_comp_mul_left (fun t : ℝ => besselKernel ν t * ((Real.exp (-t) : ℝ) : ℂ)) u ha
  have e1 : mellin (fun t : ℝ => besselKernel ν (a * t) * ((Real.exp (-(a * t)) : ℝ) : ℂ)) u =
      ∫ y in Ioi (0 : ℝ), yTerm ν u a a y := by
    unfold mellin yTerm
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [smul_eq_mul]; ring)
  have e2 : mellin (fun t : ℝ => besselKernel ν t * ((Real.exp (-t) : ℝ) : ℂ)) u = archInt ν u := by
    unfold mellin archInt
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [smul_eq_mul]; ring)
  rw [← e1, h, e2, smul_eq_mul]

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.integrableOn_yTerm
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.integral_norm_yTerm_le
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.integral_norm_yTerm_le'
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.integral_yTerm_diag
