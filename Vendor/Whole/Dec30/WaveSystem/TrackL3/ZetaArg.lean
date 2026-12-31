import Vendor.P2M.Theorems.Thm_Zeta23_RvM_im_integral_logDeriv_le_aux
import Vendor.P2M.Theorems.Thm_Zeta23_RvM_reZeroSet_card_le_of_growth
import Vendor.P2M.Theorems.Thm_Zeta23_RvM_zeta_growth_right_at
import Vendor.P2M.Theorems.Thm_Zeta23_RvM_vertical_two
import Vendor.P2M.Theorems.Thm_Zeta23_RvM_exists_goodHeight
import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_zeta_logDeriv_partial_fraction

/-!
# Track L3, module 3: the winding of `ζ` along `Re s = 1`

Wave plan, section "L6: Selberg's even count", step 3 (L6c). Found-table: `Uniform.lean`.

**Tree hits used by name here** (all from `Vendor/P2M/Theorems/`, the Riemann–von Mangoldt and Weil explicit-formula pieces):
`Zeta23.RvM.im_integral_logDeriv_le_aux` (Backlund: the change of `arg ζ` along a horizontal segment is at most
`2π(#zeros of Re ζ + 1)`), `Zeta23.RvM.reZeroSet_card_le_of_growth` with `Zeta23.RvM.zeta_growth_right_at` (Jensen: that count
is `≪ log T`), `Zeta23.RvM.vertical_two` (`arg ζ` moves by at most `π` along `Re s = 2`), `Zeta23.RvM.exists_goodHeight`
(a height in every `[a, a + 1]` with no nontrivial zero), `Zeta23.WeilEF.zeta_logDeriv_partial_fraction` (the local partial
fraction of `ζ′/ζ` near `2 + it`). Mathlib: `integral_boundary_rect_eq_zero_of_differentiableOn`, `intervalIntegral_re`,
`riemannZeta_ne_zero_of_one_le_re`, `differentiableAt_riemannZeta`.

**Here.**
* `differentiableAt_logDeriv_zeta`: `ζ′/ζ` is holomorphic at every point of `Re s ≥ 1` other than `1`.
* `rect_zeta`: Cauchy on the rectangle `[1, 2] × [b, U]`: `∫_b^U Re ζ′/ζ(1 + iu) du` is the bottom edge minus the top edge plus
  the right edge (imaginary parts).
* `top_edge_bound`: at a good height `U ≥ 4`, `|Im ∫_1^2 ζ′/ζ(x + iU) dx| ≤ 2π(C log U + 1)`.
* `re_logDeriv_zeta_one_ge`: **`Re ζ′/ζ(1 + iu) ≥ −C log(u + 3)`** for `u ≥ 6`: in the partial fraction every zero `ρ` contributes
  `m_ρ (1 − Re ρ)/|1 + iu − ρ|² ≥ 0`, since `ζ` has no zero on `Re s ≥ 1`.
* **`zeta_winding`**: `∫_2^U Re ζ′/ζ(1 + iu) du ≤ C log U` for every `U ≥ 9`. At a good height this is the rectangle; at any other
  height `U`, go up to a good height `U' ∈ [U, U + 1]` and pay `∫_U^{U'} ≥ −C log(U + 4)` by the lower bound.

**What it teaches.** Along the edge `Re s = 1` of the critical strip the phase of `ζ` turns by only `O(log U)` up to height
`U`: Backlund's horizontal count does it, and it needs no zero-free region, only that every zero sits left of the line, so each
zero pushes the phase forward (the lower bound) and never back.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL3

open Complex Set Filter MeasureTheory
open scoped Topology Real Interval

attribute [-instance] LieAlgebra.ofAssociativeAlgebra

/-! ## 1. `ζ′/ζ` on `Re s ≥ 1` -/

theorem differentiableAt_logDeriv_zeta {s : ℂ} (hre : 1 ≤ s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (logDeriv riemannZeta) s := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have han : AnalyticAt ℂ riemannZeta s := (hd.analyticOnNhd isOpen_compl_singleton) s h1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre
  show DifferentiableAt ℂ (fun w => deriv riemannZeta w / riemannZeta w) s
  exact han.deriv.differentiableAt.div han.differentiableAt hζ

theorem ne_one_of_im_pos {s : ℂ} (h : 0 < s.im) : s ≠ 1 := by
  intro e; rw [e, Complex.one_im] at h; exact lt_irrefl 0 h

theorem continuousOn_logDeriv_zeta_line (c : ℝ) (hc : 1 ≤ c) {b U : ℝ} (hb : 0 < b) :
    ContinuousOn (fun u : ℝ => logDeriv riemannZeta (c + u * I)) (Icc b U) := by
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le hb hu.1
  refine ContinuousAt.continuousWithinAt ?_
  refine (differentiableAt_logDeriv_zeta (by simpa using hc) (ne_one_of_im_pos (by simpa using hu0))).continuousAt.comp
    (f := fun u : ℝ => (c : ℂ) + u * I) ?_
  fun_prop

theorem intervalIntegrable_logDeriv_zeta_line (c : ℝ) (hc : 1 ≤ c) {b U : ℝ} (hb : 0 < b) (hbU : b ≤ U) :
    IntervalIntegrable (fun u : ℝ => logDeriv riemannZeta (c + u * I)) volume b U :=
  (continuousOn_logDeriv_zeta_line c hc hb).intervalIntegrable_of_Icc hbU

theorem intervalIntegrable_re_logDeriv_zeta_one {b U : ℝ} (hb : 0 < b) (hbU : b ≤ U) :
    IntervalIntegrable (fun u : ℝ => (logDeriv riemannZeta (1 + u * I)).re) volume b U := by
  simpa [Function.comp_def] using (Complex.continuous_re.comp_continuousOn (continuousOn_logDeriv_zeta_line 1 le_rfl hb (U := U))
    |>.intervalIntegrable_of_Icc hbU)

/-! ## 2. Cauchy on the rectangle `[1, 2] × [b, U]` -/

theorem rect_zeta {b U : ℝ} (hb : 0 < b) (hbU : b ≤ U) :
    ∫ u in b..U, (logDeriv riemannZeta (1 + u * I)).re =
      (∫ x in (1 : ℝ)..2, logDeriv riemannZeta (x + b * I)).im -
        (∫ x in (1 : ℝ)..2, logDeriv riemannZeta (x + U * I)).im +
          (∫ y in b..U, logDeriv riemannZeta (2 + y * I) * I).im := by
  set f := logDeriv riemannZeta with hf
  have H : DifferentiableOn ℂ f ([[(⟨1, b⟩ : ℂ).re, (⟨2, U⟩ : ℂ).re]] ×ℂ [[(⟨1, b⟩ : ℂ).im, (⟨2, U⟩ : ℂ).im]]) := by
    intro s hs
    have h1 : s.re ∈ [[(1 : ℝ), 2]] := hs.1
    have h2 : s.im ∈ [[b, U]] := hs.2
    rw [uIcc_of_le (by norm_num)] at h1
    rw [uIcc_of_le hbU] at h2
    exact (differentiableAt_logDeriv_zeta h1.1 (ne_one_of_im_pos (lt_of_lt_of_le hb h2.1))).differentiableWithinAt
  have hR := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨1, b⟩ ⟨2, U⟩ H
  have e1 : ∀ y : ℝ, f (((⟨2, U⟩ : ℂ).re : ℝ) + y * I) = f (2 + y * I) := fun y => by norm_num
  have e2 : ∀ y : ℝ, f (((⟨1, b⟩ : ℂ).re : ℝ) + y * I) = f (1 + y * I) := fun y => by norm_num
  simp only [e1, e2] at hR
  have hint : IntervalIntegrable (fun y : ℝ => f (1 + y * I)) volume b U := by
    have := intervalIntegrable_logDeriv_zeta_line 1 le_rfl hb hbU
    simpa using this
  have hre : ∫ u in b..U, (f (1 + u * I)).re = (I • ∫ y in b..U, f (1 + y * I)).im := by
    rw [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    simpa using intervalIntegral.intervalIntegral_re hint
  have hR' : I • ∫ y in b..U, f (1 + y * I) = (∫ x in (1 : ℝ)..2, f (x + b * I)) -
      (∫ x in (1 : ℝ)..2, f (x + U * I)) + I • ∫ y in b..U, f (2 + y * I) := by
    linear_combination -hR
  rw [hre, hR', Complex.add_im, Complex.sub_im, smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_mul_const, mul_comm]

/-! ## 3. The top edge at a good height (Backlund and Jensen) -/

theorem top_edge_bound : ∃ C : ℝ, ∀ U : ℝ, 4 ≤ U → Zeta23.RvM.GoodHeight U →
    |(∫ x in (1 : ℝ)..2, logDeriv riemannZeta (x + U * I)).im| ≤ 2 * π * (C * Real.log U + 1) := by
  have h := Zeta23.RvM.reZeroSet_card_le_of_growth (A := 1) (C := 20 / 3) (by norm_num)
    (fun s h1 h2 => Zeta23.RvM.zeta_growth_right_at s h1 h2)
  refine ⟨1 / Real.log (0.9 / 0.8) * (|Real.log (6 * (20 / 3))| + 2 * max 1 0), fun U hU hg => ?_⟩
  obtain ⟨hfin, hcard⟩ := h U hU
  have hT : U ≠ 0 := by linarith
  have hnz : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, riemannZeta (σ + U * I) ≠ 0 := by
    intro σ hσ hz
    rcases lt_or_ge σ 1 with h1 | h1
    · exact hg (σ + U * I) ⟨hz, by simp; linarith [hσ.1], by simpa using h1⟩ (by simp)
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h1) hz
  set P := hfin.toFinset with hPdef
  have hP : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, (riemannZeta (σ + U * I)).re = 0 → σ ∈ P :=
    fun σ hσ h => hfin.mem_toFinset.2 ⟨hσ, h⟩
  have hb := Zeta23.RvM.im_integral_logDeriv_le_aux hT hnz P hP P.card 1 2 (by norm_num) (by norm_num) le_rfl
    (Finset.card_filter_le _ _)
  have hc : ((P.filter (fun x => 1 < x ∧ x < 2)).card : ℝ) ≤
      1 / Real.log (0.9 / 0.8) * (|Real.log (6 * (20 / 3))| + 2 * max 1 0) * Real.log U := by
    calc ((P.filter (fun x => 1 < x ∧ x < 2)).card : ℝ) ≤ (P.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
      _ = (Zeta23.RvM.reZeroSet U).ncard := by rw [Set.ncard_eq_toFinset_card _ hfin]
      _ ≤ _ := hcard
  calc _ ≤ 2 * π * (((P.filter (fun x => 1 < x ∧ x < 2)).card : ℝ) + 1) := hb
    _ ≤ _ := by gcongr

/-! ## 4. Every zero pushes the phase forward: `Re ζ′/ζ(1 + iu) ≥ −C log(u + 3)` -/

theorem re_logDeriv_zeta_one_ge : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 6 ≤ u →
    -(C * Real.log (u + 3)) ≤ (logDeriv riemannZeta (1 + u * I)).re := by
  obtain ⟨C, hC, h⟩ := Zeta23.WeilEF.zeta_logDeriv_partial_fraction
  refine ⟨C, hC.le, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hu' : 6 ≤ |u| := by rw [abs_of_pos hu0]; exact hu
  obtain ⟨Z, hZ, -, hb⟩ := h u hu'
  set s : ℂ := 1 + u * I with hs
  have hsm : s ∈ Metric.closedBall (2 + u * I) (3 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have e : s - (2 + u * I) = -1 := by rw [hs]; ring
    rw [e]
    norm_num
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [hs])
  have hbound := hb s hsm hζ
  have hsum : 0 ≤ (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun ρ hρ => ?_
    have hρ' : ρ ∈ (Z : Set ℂ) := hρ
    rw [hZ] at hρ'
    have hz : riemannZeta ρ = 0 := hρ'.2
    have hre : ρ.re < 1 := by
      by_contra hcon
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hcon) hz
    rw [Complex.div_re]
    have e : (s - ρ).re = 1 - ρ.re := by simp [hs]
    rw [e, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Complex.normSq_nonneg _)
  have habs := Complex.abs_re_le_norm
    (logDeriv riemannZeta s - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ))
  rw [Complex.sub_re] at habs
  have hlog : Real.log (|u| + 3) = Real.log (u + 3) := by rw [abs_of_pos hu0]
  rw [hlog] at hbound
  have := (abs_le.mp (habs.trans hbound)).1
  linarith

/-! ## 5. The winding along `Re s = 1` -/

theorem log_le_two_log {x y : ℝ} (hy : 2 ≤ y) (hx : 0 < x) (hxy : x ≤ 2 * y) : Real.log x ≤ 2 * Real.log y := by
  have h2 : Real.log x ≤ Real.log (2 * y) := Real.log_le_log hx hxy
  have h3 : Real.log (2 * y) = Real.log 2 + Real.log y := Real.log_mul (by norm_num) (by linarith)
  have h4 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  linarith

/-- **The winding of `ζ` along `Re s = 1`**: `∫_2^U Re ζ′/ζ(1 + iu) du ≤ C log U` for every `U ≥ 9`. -/
theorem zeta_winding : ∃ C : ℝ, ∀ U : ℝ, 9 ≤ U → ∫ u in (2 : ℝ)..U, (logDeriv riemannZeta (1 + u * I)).re ≤ C * Real.log U := by
  obtain ⟨Ct, hCt⟩ := top_edge_bound
  obtain ⟨Cl, hCl0, hCl⟩ := re_logDeriv_zeta_one_ge
  set A₀ : ℝ := (∫ x in (1 : ℝ)..2, logDeriv riemannZeta (x + (2 : ℝ) * I)).im with hA₀
  refine ⟨|A₀| + 2 * π * (2 * |Ct| + 1) + π + 2 * Cl, fun U hU => ?_⟩
  obtain ⟨U', ⟨hU'1, hU'2⟩, hg⟩ := Zeta23.RvM.exists_goodHeight U
  have hU0 : (0 : ℝ) < 2 := by norm_num
  have hlogU : 1 ≤ Real.log U := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  -- the rectangle up to the good height `U'`
  have hrect := rect_zeta (b := 2) (U := U') hU0 (by linarith)
  have htop := hCt U' (by linarith) hg
  have hright := Zeta23.RvM.vertical_two 2 U'
  have hlogU' : Real.log U' ≤ 2 * Real.log U := log_le_two_log (by linarith) (by linarith) (by linarith)
  have hup : ∫ u in (2 : ℝ)..U', (logDeriv riemannZeta (1 + u * I)).re ≤
      |A₀| + 2 * π * (Ct * Real.log U' + 1) + π := by
    rw [hrect]
    have h1 := le_abs_self A₀
    have h2 := neg_le_of_abs_le htop
    have h3 := (abs_le.mp hright).2
    have e : ((2 : ℝ) : ℂ) = 2 := by norm_num
    simp only [e] at *
    linarith
  -- the piece from `U` to `U'`
  have hint1 := intervalIntegrable_re_logDeriv_zeta_one (b := 2) (U := U) hU0 (by linarith)
  have hint2 := intervalIntegrable_re_logDeriv_zeta_one (b := U) (U := U') (by linarith) hU'1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hlow : -(Cl * Real.log (U' + 3)) ≤ ∫ u in U..U', (logDeriv riemannZeta (1 + u * I)).re := by
    have hmono : ∫ u in U..U', (-(Cl * Real.log (U' + 3))) ≤ ∫ u in U..U', (logDeriv riemannZeta (1 + u * I)).re := by
      refine intervalIntegral.integral_mono_on hU'1 intervalIntegrable_const hint2 fun u hu => ?_
      have h6 : 6 ≤ u := by linarith [hu.1]
      refine le_trans ?_ (hCl u h6)
      have : Real.log (u + 3) ≤ Real.log (U' + 3) := Real.log_le_log (by linarith) (by linarith [hu.2])
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlog3 : 0 ≤ Real.log (U' + 3) := Real.log_nonneg (by linarith)
    have : -(Cl * Real.log (U' + 3)) ≤ (U' - U) * -(Cl * Real.log (U' + 3)) := by
      have h01 : U' - U ≤ 1 := by linarith
      have h00 : 0 ≤ U' - U := by linarith
      nlinarith [mul_nonneg hCl0 hlog3]
    linarith
  have hlog4 : Real.log (U' + 3) ≤ 2 * Real.log U := log_le_two_log (by linarith) (by linarith) (by linarith)
  rw [← hsplit] at hup
  have hCt' : Ct * Real.log U' ≤ |Ct| * (2 * Real.log U) := by
    calc Ct * Real.log U' ≤ |Ct| * Real.log U' :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg (by linarith))
      _ ≤ |Ct| * (2 * Real.log U) := mul_le_mul_of_nonneg_left hlogU' (abs_nonneg _)
  have hpi := Real.pi_pos
  have hA : |A₀| ≤ |A₀| * Real.log U := le_mul_of_one_le_right (abs_nonneg _) hlogU
  have hP : π ≤ π * Real.log U := le_mul_of_one_le_right hpi.le hlogU
  have h2P : 2 * π ≤ 2 * π * Real.log U := le_mul_of_one_le_right (by positivity) hlogU
  nlinarith [mul_le_mul_of_nonneg_left hlog4 hCl0]

end RH.WaveSystem.TrackL3
