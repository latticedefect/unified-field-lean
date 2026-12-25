import Vendor.Whole.Dec25.PatchGap.SlabSU2
import Vendor.Whole.Dec25.FixedBox.OneStepSmall
import Vendor.Whole.Dec25.SpectralWeight.PlaquetteDecay

/-!
# The last doubling up to `β = 2/5`

`Doubles ω ω' f N` (`Dec25/WeakCoupling/OneStep.lean`): a ratio `e^{-δ}` of the coarse theory `ω'` on the side `⌊L/2⌋` gives the ratio `e^{-fδ/2}` of the
fine theory `ω` on the side `L ≥ N`. By `RH.FixedBox.doubles_iff_gap` one doubling with some `f > 0` is the same as the gap of the fine theory.

* **`last_doubling`**: with one `f > 0` for all `1/14 ≤ β ≤ 2/5`, `Doubles (wilson 2 β) (mkStep (wilson 2 β)) f 4`. Before this the range was
  `β ≤ 1/8` (`RH.FixedBox.doubles_eighth`).
* `plaquette_decay_two_fifths`: the plaquettes of two slices decorrelate exponentially in the time between them, on the same range.

**What this is not.** The gap of the fine theory is the input, from `two_fifths_hasRatio`. For larger `β` the weight before the last doubling is
not Wilson's; the criterion `uniformGapW_of_slabLoss` holds for it, its losses are not bounded here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling RH.SpectralWeight RH.FixedBox YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

/-- The coefficient of Wilson's weight at spin `1/2` for `2/7 ≤ K ≤ 8/5` (the proof of `RH.FixedBox.cf_wilson_ge`, on a longer range). -/
theorem cf_wilson_ge' {K : ℝ} (hK : 2 / 7 ≤ K) (hK1 : K ≤ 8 / 5) : 1 / 200 ≤ cf (wilson 2 (by linarith : 0 ≤ K)).w 1 := by
  have hK0 : 0 ≤ K := by linarith
  have h1 : cf (wilson 2 hK0).w 1 = Real.exp (-K) * ∫ Z, Real.exp (K * halfReTr Z) * halfReTr Z ∂sunHaar 2 := by
    unfold cf
    rw [← integral_div, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp only
    rw [RH.FixedBox.wilson_w, halfReTr_eq_chi]; unfold plaqWeight; push_cast; ring
  have cx := continuous_halfReTr
  have i1 : Integrable (fun Z : SUN 2 => halfReTr Z) (sunHaar 2) := RH.WeakCoupling.int_c cx
  have i2 : Integrable (fun Z : SUN 2 => (K - K ^ 2 / 2) * halfReTr Z ^ 2) (sunHaar 2) := RH.WeakCoupling.int_c (continuous_const.mul (cx.pow 2))
  have h2 : ∫ Z, (halfReTr Z + (K - K ^ 2 / 2) * halfReTr Z ^ 2) ∂sunHaar 2 ≤ ∫ Z, Real.exp (K * halfReTr Z) * halfReTr Z ∂sunHaar 2 := by
    refine integral_mono (i1.add i2) (RH.WeakCoupling.int_c ((Real.continuous_exp.comp (continuous_const.mul cx)).mul cx)) fun Z => ?_
    set x := halfReTr Z
    have hx := abs_le.1 (abs_halfReTr_le Z)
    simp only
    have h3 : 0 ≤ K ^ 2 / 2 * (x ^ 2 * (1 + x)) := mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (by linarith [hx.1]))
    rcases le_total 0 x with h0 | h0
    · have h4 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hK0 h0)
      have h5 := mul_le_mul_of_nonneg_right h4 h0
      nlinarith
    · have h4 := exp_le_quad (mul_nonpos_of_nonneg_of_nonpos hK0 h0)
      have h5 := mul_le_mul_of_nonpos_right h4 h0
      nlinarith
  rw [integral_add i1 i2, integral_const_mul, integral_halfReTr, second_moment] at h2
  have h5 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have h6 : (1 / 9 : ℝ) ≤ Real.exp (-K) := by
    calc (1 / 9 : ℝ) = (1 / 3) ^ 2 := by norm_num
      _ ≤ Real.exp (-1) ^ 2 := pow_le_pow_left₀ (by norm_num) h5 2
      _ = Real.exp (-2) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h7 : 6 / 100 ≤ ∫ Z, Real.exp (K * halfReTr Z) * halfReTr Z ∂sunHaar 2 := by
    have : 24 / 100 ≤ K - K ^ 2 / 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hK) (sub_nonneg.2 hK1)]
    linarith
  rw [h1]
  calc (1 / 200 : ℝ) ≤ 1 / 9 * (6 / 100) := by norm_num
    _ ≤ _ := mul_le_mul h6 h7 (by norm_num) (Real.exp_pos _).le

/-- A lower bound of `rhoLow` of the blocked weight for `1/14 ≤ β ≤ 2/5`. -/
theorem rhoLow_mk_ge' {β : ℝ} (hβ : 0 ≤ β) (h0 : 1 / 14 ≤ β) (h : β ≤ 2 / 5) :
    (Real.exp (-13) ^ 48) ^ 2 * ((1 / 200) ^ 4) ^ 4 ≤ rhoLow (mkStep (wilson 2 hβ)) 1 := by
  set ω := mkStep (wilson 2 hβ) with hω
  have hc : Real.exp (-13) ≤ ω.c := by
    show Real.exp (-13) ≤ ((Real.exp (-(2 * β)) ^ 4) ^ 2) ^ 2
    rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h1 : (1 / 200 : ℝ) ^ 4 ≤ cf ω.w 1 := by
    rw [hω, cf_mkStep_wilson]
    exact pow_le_pow_left₀ (by norm_num) (cf_wilson_ge' (by linarith) (by linarith)) 4
  have h2 : (1 / 200 : ℝ) ^ 4 ≤ cf ω.w 0 := by
    have h3 : ω.c ≤ cf ω.w 0 := by
      have h4 := integral_mono (μ := sunHaar 2) (integrable_const ω.c) (RH.WeakCoupling.int_c ω.cont) ω.lo
      simpa [cf, chiK_zero] using h4
    refine le_trans ?_ (hc.trans h3)
    have h5 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
    calc (1 / 200 : ℝ) ^ 4 ≤ (1 / 3) ^ 13 := by norm_num
      _ ≤ Real.exp (-1) ^ 13 := pow_le_pow_left₀ (by norm_num) h5 13
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  unfold rhoLow
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hc 48) 2)
    (le_min (pow_le_pow_left₀ (by positivity) h2 4) (pow_le_pow_left₀ (by positivity) h1 4)) (by positivity) (by positivity)

/-- **The last doubling, with one factor for `1/14 ≤ β ≤ 2/5`.** -/
theorem last_doubling : ∃ f : ℝ, 0 < f ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), 1 / 14 ≤ β → β ≤ 2 / 5 → Doubles (wilson 2 hβ) (mkStep (wilson 2 hβ)) f 4 := by
  have hr1 : patchR (1395 / 10000) (18 / 100) < 1 := patchR_lt_one (by norm_num)
  have hr0 : 0 < patchR (1395 / 10000) (18 / 100) := patchR_pos (by norm_num)
  set r := patchR (1395 / 10000) (18 / 100) with hr
  have hlog : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0 hr1)
  set ρ : ℝ := (Real.exp (-13) ^ 48) ^ 2 * ((1 / 200) ^ 4) ^ 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set M := max (-Real.log ρ) 1 with hM
  have hM0 : 0 < M := one_pos.trans_le (le_max_right _ _)
  refine ⟨2 * -Real.log r / M, by positivity, fun β hβ h0 h => ?_⟩
  refine doubles_of_ratio _ _ le_rfl (cf_mkStep_wilson_pos (by linarith : 0 < β) 1).ne' hr0 le_rfl
    (fun L _ hL => two_fifths_hasRatio hβ h L (by omega)) (by positivity) ?_
  have h2 := Real.log_le_log hρ0 (rhoLow_mk_ge' hβ h0 h)
  have h3 : -Real.log (rhoLow (mkStep (wilson 2 hβ)) 1) ≤ M := le_trans (by linarith) (le_max_left _ _)
  calc _ ≤ 2 * -Real.log r / M * M / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by norm_num)
    _ = _ := by field_simp

/-- **The plaquettes decorrelate exponentially in time**, uniformly in the volume, for `0 ≤ β ≤ 2/5`. -/
theorem plaquette_decay_two_fifths {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 2 / 5) : PlaquetteDecay 2 β :=
  plaquetteDecay_of_uniformGap (uniformGap_two_fifths hβ h)

end RH.PatchGap

#print axioms RH.PatchGap.last_doubling
#print axioms RH.PatchGap.plaquette_decay_two_fifths
