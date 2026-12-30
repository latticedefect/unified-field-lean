import Vendor.Whole.Dec30.WaveSystem.TrackD2.PhiStrip
import Vendor.P2M.Sol.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction

/-!
# Wave system, layer L5, Track G1, module 2: `φ` is bounded on `Re s ≥ 3/2`

**Tree hits used by name** (found-table in module 1).
* `P2MW.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.Zeta23.RvM.norm_riemannZeta_le_of_two_le_re`,
  `…norm_riemannZeta_ge_of_two_le_re` (`Vendor/P2M/Sol/S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.lean:147,170`):
  `2 − π²/6 ≤ ‖ζ(w)‖ ≤ π²/6` for `Re w ≥ 2`.
* `completedRiemannZeta_eq_mul_Gammaℝ` (`Vendor/FLT/Definitions/Def_AutomorphicForm_EisensteinScattering.lean`):
  `Λ(w) = ζ(w) Γℝ(w)`.
* `RH.Paths.Scattering.phi` (`φ(s) = Λ(2s − 1)/Λ(2s)`); `TrackD2.phiT`, `phiT_of_ne`.
* Mathlib: `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `betaIntegral_convergent`, `Gamma_one_half_eq`, `Gammaℝ_def`,
  `Gammaℝ_ne_zero_of_re_pos`, `Gamma_ne_zero_of_re_pos`, `norm_cpow_eq_rpow_re_of_pos`.
* Read, not imported: `.lake/ym_gap/RHClose/GammaHalfStep.lean` (`Bh_eq_Gamma`: the same Beta route, sharper, in another
  Lake project).

**Here.**
* `betaC = ∫₀¹ ‖(1 − x)^{−½}‖ dx` and **`norm_betaIntegral_le`**: `‖B(u, ½)‖ ≤ betaC` for `Re u ≥ 1`.
* **`norm_Gamma_sub_half_le`**: `‖Γ(s − ½)‖ √π ≤ ‖Γ(s)‖ betaC` for `Re s ≥ 3/2` (from `Γ(s − ½)Γ(½) = Γ(s) B(s − ½, ½)`).
* **`norm_phi_le_far`**: `‖φ(s)‖ ≤ Cfar = betaC · (π²/6)/(2 − π²/6)` for `Re s ≥ 3/2`, uniformly in `Im s`;
  `norm_phiT_le_far` for `phiT`.

Writing `φ(s) = π^{½} · Γ(s − ½)/Γ(s) · ζ(2s − 1)/ζ(2s)`: the powers of `π` give `√π`, which the Beta integral returns
through `Γ(½) = √π`.

**What is not here.** Anything on `½ ≤ Re s < 3/2`, where D2's `norm_phiT_le` (`|Im s| ≥ 1`) and continuity are used.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG1

open Complex MeasureTheory Set
open scoped Real

/-- The Beta majorant `∫₀¹ ‖(1 − x)^{−½}‖ dx` (it is `2`; only finiteness is used). -/
def betaC : ℝ := ∫ x in (0 : ℝ)..1, ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖

theorem betaC_nonneg : 0 ≤ betaC :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

/-- **`‖B(u, ½)‖ ≤ betaC` for `Re u ≥ 1`.** -/
theorem norm_betaIntegral_le {u : ℂ} (hu : 1 ≤ u.re) : ‖betaIntegral u (1 / 2)‖ ≤ betaC := by
  have hint := (betaIntegral_convergent (u := 1) (v := 1 / 2) (by norm_num) (by norm_num)).norm
  have e : (fun x : ℝ => ‖(x : ℂ) ^ ((1 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖) =
      fun x : ℝ => ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ := by
    funext x
    rw [sub_self, cpow_zero, one_mul]
  rw [e] at hint
  unfold betaIntegral betaC
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint
  refine Filter.Eventually.of_forall fun x hx => ?_
  rw [norm_mul]
  have hx0 : 0 < x := hx.1
  have h1 : ‖(x : ℂ) ^ (u - 1)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos hx0]
    exact Real.rpow_le_one hx0.le hx.2 (by simp; linarith)
  calc ‖(x : ℂ) ^ (u - 1)‖ * ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖
      ≤ 1 * ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ := one_mul _

theorem norm_Gamma_half : ‖Complex.Gamma (1 / 2)‖ = Real.sqrt π := by
  rw [Complex.Gamma_one_half_eq, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.sqrt_eq_rpow]
  congr 1
  norm_num

/-- **The Gamma ratio**: `‖Γ(s − ½)‖ √π ≤ ‖Γ(s)‖ betaC` for `Re s ≥ 3/2`. -/
theorem norm_Gamma_sub_half_le {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖Complex.Gamma (s - 1 / 2)‖ * Real.sqrt π ≤ ‖Complex.Gamma s‖ * betaC := by
  have h1 : 0 < (s - 1 / 2).re := by simp; linarith
  have h2 : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral h1 h2
  rw [sub_add_cancel] at hG
  have hn := congrArg norm hG
  rw [norm_mul, norm_mul, norm_Gamma_half] at hn
  rw [hn]
  exact mul_le_mul_of_nonneg_left (norm_betaIntegral_le (by simp; linarith)) (norm_nonneg _)

/-- The norm of `Γℝ(w) = π^{−w/2} Γ(w/2)`. -/
theorem norm_Gammaℝ (w : ℂ) : ‖Complex.Gammaℝ w‖ = π ^ (-w.re / 2) * ‖Complex.Gamma (w / 2)‖ := by
  rw [Complex.Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  congr 2
  simp

/-- The constant of the bound far right. -/
def Cfar : ℝ := betaC * ((π ^ 2 / 6) / (2 - π ^ 2 / 6))

theorem two_sub_pos : (0 : ℝ) < 2 - π ^ 2 / 6 := by
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

theorem Cfar_nonneg : 0 ≤ Cfar :=
  mul_nonneg betaC_nonneg (div_nonneg (by positivity) two_sub_pos.le)

/-- The estimate with the two arguments of `Λ` named. -/
theorem norm_div_completed_le {s w1 w2 : ℂ} (hs : 3 / 2 ≤ s.re) (hw1 : w1 = 2 * s - 1) (hw2 : w2 = 2 * s) :
    ‖completedRiemannZeta w1 / completedRiemannZeta w2‖ ≤ Cfar := by
  have hre1 : w1.re = 2 * s.re - 1 := by rw [hw1]; simp
  have hre2 : w2.re = 2 * s.re := by rw [hw2]; simp
  have h1ne : w1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hre1, Complex.zero_re] at this
    linarith
  have h2ne : w2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hre2, Complex.zero_re] at this
    linarith
  have hG1 : Complex.Gammaℝ w1 ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hre1]; linarith)
  have hG2 : Complex.Gammaℝ w2 ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hre2]; linarith)
  have hΛ1 := completedRiemannZeta_eq_mul_Gammaℝ h1ne hG1
  have hΛ2 := completedRiemannZeta_eq_mul_Gammaℝ h2ne hG2
  -- the zeta factors
  have hz1 : ‖riemannZeta w1‖ ≤ π ^ 2 / 6 :=
    P2MW.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.Zeta23.RvM.norm_riemannZeta_le_of_two_le_re
      (by rw [hre1]; linarith)
  have hz2 : 2 - π ^ 2 / 6 ≤ ‖riemannZeta w2‖ :=
    P2MW.S_Zeta23_WeilEF_zeta_logDeriv_partial_fraction.Zeta23.RvM.norm_riemannZeta_ge_of_two_le_re
      (by rw [hre2]; linarith)
  -- the Gamma factors
  have e1 : w1 / 2 = s - 1 / 2 := by rw [hw1]; ring
  have e2 : w2 / 2 = s := by rw [hw2]; ring
  have hΓs : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hΓr := norm_Gamma_sub_half_le hs
  have hpow : π ^ (-w1.re / 2) = π ^ (-w2.re / 2) * Real.sqrt π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, hre1, hre2]
    congr 1
    ring
  set P : ℝ := π ^ (-w2.re / 2) with hPdef
  set G : ℝ := ‖Complex.Gamma s‖ with hGdef
  have hP : 0 < P := Real.rpow_pos_of_pos Real.pi_pos _
  have hzpos : 0 < ‖riemannZeta w2‖ := lt_of_lt_of_le two_sub_pos hz2
  have hden : ‖completedRiemannZeta w2‖ = ‖riemannZeta w2‖ * (P * G) := by
    rw [hΛ2, norm_mul, norm_Gammaℝ, e2]
  have hnum : ‖completedRiemannZeta w1‖ ≤ ‖riemannZeta w1‖ * (P * (G * betaC)) := by
    rw [hΛ1, norm_mul, norm_Gammaℝ, e1, hpow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    linarith [hΓr, mul_comm (Real.sqrt π) ‖Complex.Gamma (s - 1 / 2)‖]
  have hb := betaC_nonneg
  rw [norm_div, div_le_iff₀ (by rw [hden]; positivity), hden]
  calc ‖completedRiemannZeta w1‖ ≤ ‖riemannZeta w1‖ * (P * (G * betaC)) := hnum
    _ ≤ (π ^ 2 / 6) * (P * (G * betaC)) := mul_le_mul_of_nonneg_right hz1 (by positivity)
    _ = Cfar * ((2 - π ^ 2 / 6) * (P * G)) := by
        unfold Cfar
        rw [show betaC * ((π ^ 2 / 6) / (2 - π ^ 2 / 6)) * ((2 - π ^ 2 / 6) * (P * G)) =
          betaC * ((π ^ 2 / 6) / (2 - π ^ 2 / 6) * (2 - π ^ 2 / 6)) * (P * G) by ring,
          div_mul_cancel₀ _ two_sub_pos.ne']
        ring
    _ ≤ Cfar * (‖riemannZeta w2‖ * (P * G)) := by
        refine mul_le_mul_of_nonneg_left ?_ Cfar_nonneg
        exact mul_le_mul_of_nonneg_right hz2 (by positivity)

/-- **`φ` is bounded on `Re s ≥ 3/2`, uniformly in `Im s`**: `‖φ(s)‖ ≤ Cfar`. -/
theorem norm_phi_le_far {s : ℂ} (hs : 3 / 2 ≤ s.re) : ‖RH.Paths.Scattering.phi s‖ ≤ Cfar :=
  norm_div_completed_le hs rfl rfl

/-- The same bound for `phiT`. -/
theorem norm_phiT_le_far {s : ℂ} (hs : 3 / 2 ≤ s.re) : ‖TrackD2.phiT s‖ ≤ Cfar := by
  have hne : s ≠ 1 / 2 := by
    intro h
    rw [h] at hs
    norm_num at hs
  rw [TrackD2.phiT_of_ne hne]
  exact norm_phi_le_far hs

end RH.WaveSystem.TrackG1
