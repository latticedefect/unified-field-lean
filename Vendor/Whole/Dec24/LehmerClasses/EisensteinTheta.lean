import Vendor.Whole.Dec18.TurokCmHartnollMp.RamanujanBlock
import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan
import Vendor.FLT.Theorems.Thm_ModularCurve_coe_qExpansion_normalizedDerivOfComplex
import Vendor.FLT.Theorems.Thm_ModularCurve_theta_coeff
import Vendor.Whole.Dec24.LehmerClasses.Theta

/-!
# Ramanujan's three differential equations as identities in `ℤ[[q]]`

OpenAI's `diff_E2`, `diff_E4`, `diff_E6` (`OAI.NumberTheory.Transcendence.Exponential.ME.Modular`) are Ramanujan's
equations for Mathlib's `E₂`, `E₄`, `E₆` as functions on `ℍ`; the FLT tree's
`ModularCurve.coe_qExpansion_normalizedDerivOfComplex` says that `D = (2πi)⁻¹ d/dz` acts on `q`-expansions as `θ = q d/dq`.
With Mathlib's `q`-expansion of `E₂` (`hasSum_qExpansion_E2`) and the tree's integer expansions `e4Z`, `e6Z`
(`RH.RamanujanBlock`), the three equations hold in `ℤ[[q]]`:

* `12 θE₂ = E₂² − E₄` (`theta_e2Z`),
* `3 θE₄ = E₂E₄ − E₆` (`theta_e4Z`),
* `2 θE₆ = E₂E₆ − E₄²` (`theta_e6Z`),

with `E₂ = 1 − 24 Σ σ₁(n) qⁿ` (`e2Z`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.LehmerClasses

open UpperHalfPlane ModularForm EisensteinSeries Derivative
open scoped ArithmeticFunction.sigma Manifold MatrixGroups
open RH.RamanujanBlock (e4Z e6Z sZ)

/-! ## 1. `E₂` over `ℤ` -/

/-- `1 − 24 Σ σ₁(n) qⁿ` over `ℤ`. -/
def e2Z : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 1 else -24 * (σ 1 n : ℤ)

theorem e2Z_eq : e2Z = 1 - PowerSeries.C 24 * sZ 1 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [e2Z, sZ]
  · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg hn.ne']
    simp [e2Z, sZ, hn.ne']

set_option backward.isDefEq.respectTransparency.types false in
/-- `E₂(z + 1) = E₂(z)`. -/
theorem E2_vadd (z : ℍ) : E2 ((1 : ℝ) +ᵥ z) = E2 z := by
  have h := congrFun (E2_slash_action ModularGroup.T) z
  rw [D2_T, smul_zero, sub_zero, SL_slash_apply, denom, modular_T_smul, ModularGroup.T] at h
  simpa using h

theorem E2_periodic' : Function.Periodic (E2 ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    rw [← E2_vadd ⟨w, hw⟩]
    congr 1
    ext
    simp [coe_vadd, add_comm]
  · have hw' : w.im ≤ 0 := le_of_not_gt hw
    have hw1 : (w + 1).im ≤ 0 := by simpa using hw'
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw1, ofComplex_apply_of_im_nonpos hw']

theorem E2_periodic : Function.Periodic (E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by
  simpa using E2_periodic'

theorem analyticAt_E2 : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
  analyticAt_cuspFunction_zero one_pos E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2

theorem analyticAt_E4 : AnalyticAt ℂ (cuspFunction 1 ⇑E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

theorem analyticAt_E6 : AnalyticAt ℂ (cuspFunction 1 ⇑E₆) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL

theorem analyticAt_mul {f g : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) : AnalyticAt ℂ (cuspFunction 1 (f * g)) 0 := by
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

theorem analyticAt_sub {f g : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) : AnalyticAt ℂ (cuspFunction 1 (f - g)) 0 := by
  rw [cuspFunction_sub hf.continuousAt hg.continuousAt]
  exact hf.sub hg

/-- Uniqueness of `q`-expansion coefficients for a function `ℍ → ℂ` (the FLT tree proves it as a private lemma in
`P2MW.S_ModularCurve_coe_qExpansion_normalizedDerivOfComplex`; Mathlib's `UpperHalfPlane.qExpansion_coeff_unique` is stated
for a `FunLike` type). -/
theorem qExpansion_coeff_unique_fun {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hana : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hs : ∀ τ : ℍ, HasSum (fun m : ℕ => c m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ))
    (m : ℕ) : c m = (qExpansion 1 f).coeff m := by
  have h1 : HasFPowerSeriesAt (cuspFunction 1 f) (FormalMultilinearSeries.ofScalars ℂ c) 0 :=
    (hasFPowerSeriesOnBall_cuspFunction one_pos hana hs).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 f)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (qExpansion 1 f).coeff n)) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using hana.hasFPowerSeriesAt
  have h3 := h1.eq_formalMultilinearSeries h2
  have h4 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => FormalMultilinearSeries.coeff p m) h3
  simpa [FormalMultilinearSeries.coeff_ofScalars] using h4

theorem hasSum_E2 (τ : ℍ) :
    HasSum (fun m : ℕ => (if m = 0 then 1 else -24 * σ 1 m : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (E2 τ) := by
  simpa only [Function.Periodic.qParam, Complex.ofReal_one, div_one] using hasSum_qExpansion_E2 (z := τ)

/-- **The `q`-expansion of `E₂`** (Mathlib's `hasSum_qExpansion_E2`, read as `qExpansion`). -/
theorem qExp_E2 : qExpansion 1 E2 = PowerSeries.map (Int.castRingHom ℂ) e2Z := by
  ext m
  rw [PowerSeries.coeff_map, ← qExpansion_coeff_unique_fun analyticAt_E2 hasSum_E2 m]
  simp only [e2Z, PowerSeries.coeff_mk]
  split_ifs <;> simp

/-! ## 2. `D` is `θ` on `q`-expansions -/

/-- **`D` acts on `q`-expansions as `θ`**: the FLT tree's `ModularCurve.coe_qExpansion_normalizedDerivOfComplex`, read on
coefficients. -/
theorem qExp_D (F : ℍ → ℂ) (hper : Function.Periodic (F ∘ ofComplex) 1)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hbdd : IsBoundedAtImInfty F) :
    qExpansion 1 (D F) = theta (qExpansion 1 F) := by
  ext m
  have h := congrArg (fun f : LaurentSeries ℂ => f.coeff (m : ℤ))
    (ModularCurve.coe_qExpansion_normalizedDerivOfComplex F hper hhol hbdd)
  simp only [ModularCurve.thetaL_apply, ModularCurve.theta_coeff, LaurentSeries.coeff_coe_powerSeries] at h
  rw [h, coeff_theta, zsmul_eq_mul]
  push_cast
  rfl

theorem E4_periodic : Function.Periodic (⇑E₄ ∘ ofComplex) 1 := by
  simpa using SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL

theorem E6_periodic : Function.Periodic (⇑E₆ ∘ ofComplex) 1 := by
  simpa using SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL

theorem qExp_D_E2 : qExpansion 1 (D E2) = theta (qExpansion 1 E2) :=
  qExp_D E2 E2_periodic' E2_mdifferentiable isBoundedAtImInfty_E2

theorem qExp_D_E4 : qExpansion 1 (D ⇑E₄) = theta (qExpansion 1 ⇑E₄) :=
  qExp_D _ E4_periodic (ModularFormClass.holo E₄) (ModularFormClass.bdd_at_infty E₄)

theorem qExp_D_E6 : qExpansion 1 (D ⇑E₆) = theta (qExpansion 1 ⇑E₆) :=
  qExp_D _ E6_periodic (ModularFormClass.holo E₆) (ModularFormClass.bdd_at_infty E₆)

/-! ## 3. Ramanujan's equations on `q`-expansions over `ℂ` -/

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular in
theorem D_E2_eq : D E2 = (12 : ℂ)⁻¹ • (E2 * E2 - ⇑E₄) := by
  funext z
  rw [diff_E2]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular in
theorem D_E4_eq : D ⇑E₄ = (3 : ℂ)⁻¹ • (E2 * ⇑E₄ - ⇑E₆) := by
  funext z
  rw [diff_E4]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular in
theorem D_E6_eq : D ⇑E₆ = (2 : ℂ)⁻¹ • (E2 * ⇑E₆ - ⇑E₄ * ⇑E₄) := by
  funext z
  rw [diff_E6]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

theorem theta_qExp_E2 : theta (qExpansion 1 E2) =
    (12 : ℂ)⁻¹ • (qExpansion 1 E2 * qExpansion 1 E2 - qExpansion 1 ⇑E₄) := by
  rw [← qExp_D_E2, D_E2_eq,
    UpperHalfPlane.qExpansion_smul (analyticAt_sub (analyticAt_mul analyticAt_E2 analyticAt_E2) analyticAt_E4),
    UpperHalfPlane.qExpansion_sub (analyticAt_mul analyticAt_E2 analyticAt_E2) analyticAt_E4,
    UpperHalfPlane.qExpansion_mul analyticAt_E2 analyticAt_E2]

theorem theta_qExp_E4 : theta (qExpansion 1 ⇑E₄) =
    (3 : ℂ)⁻¹ • (qExpansion 1 E2 * qExpansion 1 ⇑E₄ - qExpansion 1 ⇑E₆) := by
  rw [← qExp_D_E4, D_E4_eq,
    UpperHalfPlane.qExpansion_smul (analyticAt_sub (analyticAt_mul analyticAt_E2 analyticAt_E4) analyticAt_E6),
    UpperHalfPlane.qExpansion_sub (analyticAt_mul analyticAt_E2 analyticAt_E4) analyticAt_E6,
    UpperHalfPlane.qExpansion_mul analyticAt_E2 analyticAt_E4]

theorem theta_qExp_E6 : theta (qExpansion 1 ⇑E₆) =
    (2 : ℂ)⁻¹ • (qExpansion 1 E2 * qExpansion 1 ⇑E₆ - qExpansion 1 ⇑E₄ * qExpansion 1 ⇑E₄) := by
  rw [← qExp_D_E6, D_E6_eq,
    UpperHalfPlane.qExpansion_smul (analyticAt_sub (analyticAt_mul analyticAt_E2 analyticAt_E6)
      (analyticAt_mul analyticAt_E4 analyticAt_E4)),
    UpperHalfPlane.qExpansion_sub (analyticAt_mul analyticAt_E2 analyticAt_E6) (analyticAt_mul analyticAt_E4 analyticAt_E4),
    UpperHalfPlane.qExpansion_mul analyticAt_E2 analyticAt_E6, UpperHalfPlane.qExpansion_mul analyticAt_E4 analyticAt_E4]

/-! ## 4. Ramanujan's equations in `ℤ[[q]]` -/

theorem map_intCast_injective : Function.Injective (PowerSeries.map (Int.castRingHom ℂ)) := by
  intro f g h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  simp only [PowerSeries.coeff_map, eq_intCast] at this
  exact_mod_cast this

theorem smul_inv_cancel_pow {c : ℂ} (hc : c ≠ 0) (f g : PowerSeries ℂ) (h : f = c⁻¹ • g) :
    PowerSeries.C c * f = g := by
  rw [h, ← PowerSeries.smul_eq_C_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **Ramanujan's equation for `E₂` in `ℤ[[q]]`**: `12 θE₂ = E₂² − E₄`. -/
theorem theta_e2Z : 12 * theta e2Z = e2Z ^ 2 - e4Z := by
  apply map_intCast_injective
  have h := smul_inv_cancel_pow (by norm_num) _ _ theta_qExp_E2
  rw [qExp_E2, RH.RamanujanBlock.qExp_E4, ← map_theta] at h
  rw [map_mul, map_sub, map_pow, sq, ← h, map_ofNat, ← map_ofNat PowerSeries.C 12]

/-- **Ramanujan's equation for `E₄` in `ℤ[[q]]`**: `3 θE₄ = E₂E₄ − E₆`. -/
theorem theta_e4Z : 3 * theta e4Z = e2Z * e4Z - e6Z := by
  apply map_intCast_injective
  have h := smul_inv_cancel_pow (by norm_num) _ _ theta_qExp_E4
  rw [qExp_E2, RH.RamanujanBlock.qExp_E4, RH.RamanujanBlock.qExp_E6] at h
  rw [map_mul, map_sub, map_mul, ← h, map_ofNat, ← map_ofNat PowerSeries.C 3, map_theta]

/-- **Ramanujan's equation for `E₆` in `ℤ[[q]]`**: `2 θE₆ = E₂E₆ − E₄²`. -/
theorem theta_e6Z : 2 * theta e6Z = e2Z * e6Z - e4Z ^ 2 := by
  apply map_intCast_injective
  have h := smul_inv_cancel_pow (by norm_num) _ _ theta_qExp_E6
  rw [qExp_E2, RH.RamanujanBlock.qExp_E4, RH.RamanujanBlock.qExp_E6] at h
  rw [map_mul, map_sub, map_mul, map_pow, sq, ← h, map_ofNat, ← map_ofNat PowerSeries.C 2, map_theta]

end RH.LehmerClasses
