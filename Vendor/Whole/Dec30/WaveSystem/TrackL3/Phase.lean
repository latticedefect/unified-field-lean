import Vendor.Whole.Dec30.WaveSystem.TrackL3.MSLine
import Vendor.Whole.Dec30.WaveSystem.TrackL3.ZetaArg
import Theorems.Thm_RH_TriangleGeometric_Scattering_logDeriv_Lam_eq
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_norm_logDeriv_GammaR_le
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_continuous_logDeriv_GammaR_line

/-!
# Track L3, module 4: the winding of the scattering phase `φ(½ + it)`

Wave plan, section "L6: Selberg's even count", step 3 (L6c). Found-table: `Uniform.lean`.

**Tree hits used by name here.** `RH.TriangleGeometric.Scattering.logDeriv_phi_half_eq_re` (`φ′/φ(½ + it) =
−4 Re Λ′/Λ(1 + 2it)`), `RH.TriangleGeometric.Scattering.logDeriv_Lam_eq` (`Λ′/Λ = Γℝ′/Γℝ + ζ′/ζ` on `Re ≥ 1`),
`Zeta23.WeilEF.norm_logDeriv_GammaR_le` (`‖Γℝ′/Γℝ(σ + it)‖ ≤ C log(2 + |t|)`, the digamma growth),
`Zeta23.WeilEF.continuous_logDeriv_GammaR_line`; module 3: `zeta_winding`, `intervalIntegrable_re_logDeriv_zeta_one`,
`log_le_two_log`; module 1: `RH.WaveSystem.completedZeta_ne_zero_of_one_le_re`.

**Here.**
* **`phase_eq`**, `phase_im`, `phase_re`: for `t ≠ 0`, `−φ′/φ(½ + it) = 4 Re Λ′/Λ(1 + 2it)`, a real number.
* `continuousAt_logDeriv_Lam`, `continuousAt_phase`: the winding rate is continuous in `t ≠ 0`.
* `gamma_part`: `Re Γℝ′/Γℝ(1 + iu) ≤ C log(2 + |u|)`.
* **`phase_integral`**: there is `C` with, for every `T ≥ 8`, `t ↦ −φ′/φ(½ + it)` integrable on `[1, T]` and
  `∫_1^T −φ′/φ(½ + it) dt ≤ C T log T`.

`∫_1^T −φ′/φ = 2 ∫_2^{2T} Re Λ′/Λ(1 + iu) du`, the Gamma part is `≤ C T log T` (digamma growth, Stirling's `log t`), and the zeta
part is `O(log T)` (module 3). The interval `[0, 1]` is in module 7 (`PhaseZero.lean`, `phase_integral_zero`); module 5
bounds `‖Λ^a E(·, ½ + it)‖²` there directly.

**What it teaches.** The scattering phase `φ(½ + it) = Λ(1 − 2it)/Λ(1 + 2it)` winds at rate `4 Re Λ′/Λ(1 + 2it)`; its total
winding up to `T` is `2T log T + O(T)`, all of it from the Gamma factor (the archimedean place), with the primes (`ζ` on
`Re s = 1`) contributing only `O(log T)`. That is the size `T log T` against which the `T²` modes of the box bracketing are set.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL3

open Complex Set Filter MeasureTheory
open scoped Topology Real ComplexConjugate Interval
open RH.TriangleGeometric.Scattering (Lam phi)

attribute [-instance] LieAlgebra.ofAssociativeAlgebra

/-! ## 1. The winding rate is real -/

/-- **The winding rate of the scattering phase**: `−φ′/φ(½ + it) = 4 Re Λ′/Λ(1 + 2it)`, real, for `t ≠ 0`. -/
theorem phase_eq {t : ℝ} (ht : t ≠ 0) :
    -logDeriv phi ((1 / 2 : ℂ) + t * I) = ((4 * (logDeriv Lam (1 + 2 * t * I)).re : ℝ) : ℂ) := by
  rw [RH.TriangleGeometric.Scattering.logDeriv_phi_half_eq_re ht]
  push_cast
  ring

theorem phase_im {t : ℝ} (ht : t ≠ 0) : (logDeriv phi ((1 / 2 : ℂ) + t * I)).im = 0 := by
  rw [RH.TriangleGeometric.Scattering.logDeriv_phi_half_eq_re ht]
  simp

theorem phase_re {t : ℝ} (ht : t ≠ 0) :
    (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re = 4 * (logDeriv Lam (1 + 2 * t * I)).re := by
  rw [phase_eq ht, Complex.ofReal_re]

/-! ## 2. Continuity -/

theorem continuousAt_logDeriv_Lam {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hne : Lam s ≠ 0) :
    ContinuousAt (logDeriv Lam) s := by
  have hU : IsOpen (({0, 1} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
  have hd : DifferentiableOn ℂ Lam (({0, 1} : Set ℂ)ᶜ) := fun w hw => by
    have hw0 : w ≠ 0 := fun h => hw (by simp [h])
    have hw1 : w ≠ 1 := fun h => hw (by simp [h])
    exact (differentiableAt_completedZeta hw0 hw1).differentiableWithinAt
  have han : AnalyticAt ℂ Lam s := (hd.analyticOnNhd hU) s (by simp [h0, h1])
  show ContinuousAt (fun w => deriv Lam w / Lam w) s
  exact han.deriv.continuousAt.div han.continuousAt hne

theorem one_add_ne {u : ℝ} (hu : u ≠ 0) : (1 + u * I : ℂ) ≠ 0 ∧ (1 + u * I : ℂ) ≠ 1 := by
  refine ⟨fun h => ?_, fun h => hu ?_⟩
  · have := congrArg Complex.re h
    simp at this
  · have := congrArg Complex.im h
    simpa using this

theorem Lam_one_add_ne_zero (u : ℝ) : Lam (1 + u * I) ≠ 0 :=
  RH.WaveSystem.completedZeta_ne_zero_of_one_le_re (by simp)

/-- The winding rate `t ↦ Re Λ′/Λ(1 + 2it)` is continuous at every `t ≠ 0`. -/
theorem continuousAt_phase {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (fun t : ℝ => (logDeriv Lam (1 + 2 * t * I)).re) t := by
  have h2t : ((2 * t : ℝ) : ℝ) ≠ 0 := mul_ne_zero two_ne_zero ht
  have e : (1 + 2 * (t : ℂ) * I) = 1 + ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
  have hc := continuousAt_logDeriv_Lam (one_add_ne h2t).1 (one_add_ne h2t).2 (Lam_one_add_ne_zero (2 * t))
  rw [← e] at hc
  have hf : ContinuousAt (fun t : ℝ => (1 + 2 * (t : ℂ) * I)) t := by fun_prop
  exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun t : ℝ => (1 + 2 * (t : ℂ) * I)) hc hf)

/-! ## 3. The Gamma part -/

theorem gamma_part : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, (logDeriv Gammaℝ (1 + u * I)).re ≤ C * Real.log (2 + |u|) := by
  obtain ⟨C, hC, h⟩ := Zeta23.WeilEF.norm_logDeriv_GammaR_le
  refine ⟨C, hC, fun u => ?_⟩
  have := h 1 u (by norm_num) (by norm_num)
  rw [Complex.ofReal_one] at this
  exact (Complex.re_le_norm _).trans this

theorem continuous_gamma_part : Continuous fun u : ℝ => (logDeriv Gammaℝ (1 + u * I)).re := by
  have h := Zeta23.WeilEF.continuous_logDeriv_GammaR_line (σ := 1) one_pos (by norm_num)
  simp only [Complex.ofReal_one] at h
  exact Complex.continuous_re.comp h

/-! ## 4. The winding of `φ` up to `T` -/

/-- **The winding of the scattering phase along the critical line**: for every `T ≥ 8`, `t ↦ −φ′/φ(½ + it)` is integrable on
`[1, T]` and `∫_1^T −φ′/φ(½ + it) dt ≤ C T log T`. -/
theorem phase_integral : ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T →
    IntervalIntegrable (fun t : ℝ => (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re) volume 1 T ∧
      ∫ t in (1 : ℝ)..T, (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re ≤ C * T * Real.log T := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := gamma_part
  obtain ⟨Cζ, hζ⟩ := zeta_winding
  refine ⟨8 * CΓ + 4 * |Cζ|, fun T hT => ?_⟩
  set hL : ℝ → ℝ := fun u => (logDeriv Lam (1 + u * I)).re with hLdef
  set gΓ : ℝ → ℝ := fun u => (logDeriv Gammaℝ (1 + u * I)).re with hgΓ
  set gζ : ℝ → ℝ := fun u => (logDeriv riemannZeta (1 + u * I)).re with hgζ
  have hsplit : ∀ u : ℝ, u ≠ 0 → hL u = gΓ u + gζ u := by
    intro u hu
    simp only [hLdef, hgΓ, hgζ]
    rw [RH.TriangleGeometric.Scattering.logDeriv_Lam_eq (by simp) (one_add_ne hu).2, Complex.add_re]
  -- `ψ(t) = 4 hL(2t)` on `[1, T]`
  have hψ : ∀ t : ℝ, t ≠ 0 → (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re = 4 * hL (2 * t) := by
    intro t ht
    rw [phase_re ht]
    simp only [hLdef]
    congr 3
    push_cast
    ring
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hcont : ContinuousOn (fun t : ℝ => 4 * hL (2 * t)) (Icc 1 T) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hc := continuousAt_phase ht0
    have e : (fun t : ℝ => 4 * hL (2 * t)) = fun t : ℝ => 4 * (logDeriv Lam (1 + 2 * t * I)).re := by
      funext t
      simp only [hLdef]
      congr 3
      push_cast
      ring
    rw [e]
    exact (continuousAt_const.mul hc).continuousWithinAt
  have hint4 : IntervalIntegrable (fun t : ℝ => 4 * hL (2 * t)) volume 1 T := hcont.intervalIntegrable_of_Icc hT1
  have heqOn : EqOn (fun t : ℝ => (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re) (fun t : ℝ => 4 * hL (2 * t)) [[1, T]] := by
    intro t ht
    rw [uIcc_of_le hT1] at ht
    exact hψ t (by linarith [ht.1])
  refine ⟨hint4.congr (heqOn.symm.mono Set.uIoc_subset_uIcc), ?_⟩
  rw [intervalIntegral.integral_congr heqOn, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := hL) two_ne_zero, smul_eq_mul, mul_one]
  -- `∫_2^{2T} hL = ∫ gΓ + ∫ gζ`
  have h2T : (2 : ℝ) ≤ 2 * T := by linarith
  have hiΓ : IntervalIntegrable gΓ volume 2 (2 * T) := continuous_gamma_part.intervalIntegrable _ _
  have hiζ : IntervalIntegrable gζ volume 2 (2 * T) :=
    intervalIntegrable_re_logDeriv_zeta_one (by norm_num) h2T
  have heq2 : EqOn hL (fun u => gΓ u + gζ u) [[2, 2 * T]] := by
    intro u hu
    rw [uIcc_of_le h2T] at hu
    exact hsplit u (by linarith [hu.1])
  rw [intervalIntegral.integral_congr heq2, intervalIntegral.integral_add hiΓ hiζ]
  -- the Gamma part
  have hlog2T : Real.log (2 + 2 * T) ≤ 2 * Real.log T := by
    have h1 : Real.log (2 + 2 * T) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hgam : ∫ u in (2 : ℝ)..(2 * T), gΓ u ≤ (2 * T - 2) * (CΓ * Real.log (2 + 2 * T)) := by
    have hm : ∫ u in (2 : ℝ)..(2 * T), gΓ u ≤ ∫ u in (2 : ℝ)..(2 * T), CΓ * Real.log (2 + 2 * T) := by
      refine intervalIntegral.integral_mono_on h2T hiΓ intervalIntegrable_const fun u hu => ?_
      refine (hΓ u).trans ?_
      have hu0 : 0 ≤ u := by linarith [hu.1]
      rw [abs_of_nonneg hu0]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith [hu.2])) hCΓ.le
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  -- the zeta part
  have hzet := hζ (2 * T) (by linarith)
  have hlog2T' : Real.log (2 * T) ≤ 2 * Real.log T := log_le_two_log (by linarith) (by linarith) le_rfl
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlogT1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hz' : Cζ * Real.log (2 * T) ≤ |Cζ| * (2 * Real.log T) := by
    calc Cζ * Real.log (2 * T) ≤ |Cζ| * Real.log (2 * T) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))
      _ ≤ |Cζ| * (2 * Real.log T) := mul_le_mul_of_nonneg_left hlog2T' (abs_nonneg _)
  have hg' : (2 * T - 2) * (CΓ * Real.log (2 + 2 * T)) ≤ (2 * T) * (CΓ * (2 * Real.log T)) := by
    have h0 : 0 ≤ CΓ * Real.log (2 + 2 * T) := mul_nonneg hCΓ.le (Real.log_nonneg (by linarith))
    calc (2 * T - 2) * (CΓ * Real.log (2 + 2 * T)) ≤ (2 * T) * (CΓ * Real.log (2 + 2 * T)) :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ ≤ (2 * T) * (CΓ * (2 * Real.log T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2T hCΓ.le) (by linarith)
  have hTlog : Real.log T ≤ T * Real.log T := le_mul_of_one_le_left hlogT hT1
  have habs : 0 ≤ |Cζ| := abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hTlog habs]

end RH.WaveSystem.TrackL3
