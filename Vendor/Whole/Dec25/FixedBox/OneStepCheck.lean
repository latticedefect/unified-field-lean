import Vendor.Whole.Dec25.FixedBox.OneStepSmall

/-!
# `oneStep_upto_eighth` is not vacuous

`blockSteps_eq_one`: for `1/9 ≤ β ≤ 1/8` there is exactly one step before the entry, so the one-step statement asks for one `Doubles` there.
(`oneStep_vacuous`: for `β ≤ 1/14` there is none.)
-/

set_option autoImplicit false

noncomputable section

namespace RH.FixedBox

open StatementsV3 RH.HurwitzGauge RH.WeakCoupling YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

/-- Wilson's weight at `β ≥ 1/9` is not in the region of the gap criterion. -/
theorem not_entered_wilson {β : ℝ} (hβ : 0 ≤ β) (h : 1 / 9 ≤ β) : ¬ Entered (wilson 2 hβ) := by
  intro hE
  set ω := wilson 2 hβ with hω
  have h1 : ω.w (exists_min ω).choose ≤ Real.exp (-(2 * β)) := by
    refine ((exists_min ω).choose_spec YMIRBasin.ConcreteHaar.negOne).trans (le_of_eq ?_)
    have h2 : halfReTr YMIRBasin.ConcreteHaar.negOne = -1 := by simp [halfReTr]
    rw [hω, wilson_w, plaqWeight, h2, ← Real.exp_add]; congr 1; ring
  have h3 : 1 ≤ ω.w (exists_max ω).choose := by
    refine le_trans (le_of_eq ?_) ((exists_max ω).choose_spec 1)
    have h4 : halfReTr (1 : SUN 2) = 1 := by simp [halfReTr]
    rw [hω, wilson_w, plaqWeight, h4, ← Real.exp_add]; simp
  have hc : (renorm ω).c ≤ 13 / 15 := by
    show ω.w _ / ω.w _ ≤ 13 / 15
    refine (div_le_of_le_mul₀ (ω.w_pos _).le (by norm_num) ?_)
    have h5 : Real.exp (-(2 * β)) ≤ 13 / 15 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 * β)
      norm_num; linarith
    calc _ ≤ 13 / 15 * 1 := by rw [mul_one]; exact h1.trans h5
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hc0 := (renorm ω).c_pos
  unfold Entered at hE
  rw [← mul_div_assoc, div_lt_one (by linarith)] at hE
  linarith

open Classical in
/-- **Exactly one step before the entry for `1/9 ≤ β ≤ 1/8`.** -/
theorem blockSteps_eq_one {β : ℝ} (hβ : 0 ≤ β) (h : 1 / 9 ≤ β) (h' : β ≤ 1 / 8) : blockSteps hβ = 1 := by
  have h1 := blockSteps_le_one hβ h'
  have h2 : blockSteps hβ ≠ 0 := fun h0 => by
    have h3 := entered_blockSteps hβ
    rw [h0] at h3
    exact not_entered_wilson hβ h h3
  omega

end RH.FixedBox

#print axioms RH.FixedBox.blockSteps_eq_one
