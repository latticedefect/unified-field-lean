import Vendor.Whole.Dec29.YMLight.EndLossWilson

/-!
# One length for the box of `SU(2)` at every `β ≤ 2/5`

Tom, 2026-12-29: "First real case. Try to prove the step just above β = 1/8, where its premise is known to hold".

`RH.YMLight.endLoss_wilson` has the patch losses of Wilson's weight with both ends of the slab held, for `β ≤ 2/5`, and `RH.YMLight.smallBox_two_fifths` one small box at each of these couplings. The step at a falling coupling
(`TwistedTorus/FirstStep.lean`) compares two couplings, so it needs the length and the constants to be the same for all of them. Read off `endForget_of_endLoss` and `defB_le_of_forget`:

* **`defect_two_fifths`**: `boxDefect 2 β (n + 1) ≤ C (n + 1)⁶ r^{n − 1}` for all `0 ≤ β ≤ 2/5`, with one `C = 13824 e²⁰` and one `r < 1`.
* **`uniform_two_fifths`**: for each `η > 0` one length from which every box has the defect `≤ η`, for all these `β` at once.

`r` is `√(576/576.001)`, so the lengths this gives are of the order of `10⁸`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchBox

open StatementsV3 Filter Topology RH.SpectralWeight RH.HurwitzGauge RH.PatchGap RH.YMLight

/-- The rate. -/
def rt5 : ℝ := patchR (1395 / 10000) (18 / 100)

theorem rt5_pos : 0 < rt5 := patchR_pos (by norm_num)
theorem rt5_lt : rt5 < 1 := patchR_lt_one (by norm_num)

/-- **The defect of the box up to `β = 2/5`**, with constants that do not depend on `β`. -/
theorem defect_two_fifths {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) {n : ℕ} (hn : 1 ≤ n) : RH.OneBox.boxDefect 2 β (n + 1) ≤ 13824 * ((n + 1 : ℕ) : ℝ) ^ 6 * (Real.exp 20 * rt5 ^ (n - 1)) := by
  have : NeZero (2 * (n + 1)) := ⟨by omega⟩
  have hr := rt5_pos
  have hc := (wilson 2 hβ).c_pos
  have hf := endForget_of_endLoss (L := 2 * (n + 1)) (n := n + 1) (wilson 2 hβ) (by omega) (by omega) (δt := 1395 / 10000) (δs := 18 / 100) (by norm_num) (by norm_num) (by norm_num) (endLoss_wilson hβ hβ2 _ (by omega))
  rw [nLinks_double] at hf
  have hr' : 0 < patchR (1395 / 10000) (18 / 100) := hr
  have hd := defB_le_of_forget (wilson 2 hβ) (n := n) (by positivity) hf
  rw [RH.SameTable.defB_wilson] at hd
  refine hd.trans ?_
  have h1 : ((wilson 2 hβ).c⁻¹) ^ 24 ≤ Real.exp 20 := by
    show ((Real.exp (-(2 * β)))⁻¹) ^ 24 ≤ _
    rw [← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h2 : 0 ≤ rt5 ^ (n - 1) := pow_nonneg hr.le _
  rw [show n + 1 - 2 = n - 1 by omega]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) (by positivity : (0 : ℝ) ≤ 13824 * ((n + 1 : ℕ) : ℝ) ^ 6))
  unfold rt5; ring

/-- **One length for every coupling up to `2/5`**, for each size of the defect. -/
theorem uniform_two_fifths {η : ℝ} (hη : 0 < η) : ∃ A : ℕ, 2 ≤ A ∧ ∀ β, 0 ≤ β → β ≤ 2 / 5 → ∀ a, A ≤ a → RH.OneBox.boxDefect 2 β a ≤ η := by
  have hr1 : 1 < rt5⁻¹ := (one_lt_inv₀ rt5_pos).2 rt5_lt
  have ht : Tendsto (fun m : ℕ => 13824 * Real.exp 20 * (rt5⁻¹) ^ 2 * ((m : ℝ) ^ 6 / (rt5⁻¹) ^ m)) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_div_const_pow_of_one_lt 6 hr1).const_mul (13824 * Real.exp 20 * (rt5⁻¹) ^ 2)
    rwa [mul_zero] at h
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hη))
  refine ⟨max M 2, le_max_right _ _, fun β h0 h1 a ha => ?_⟩
  have ha2 : 2 ≤ a := (le_max_right _ _).trans ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
  refine (defect_two_fifths h0 h1 (show 1 ≤ n by omega)).trans ((le_of_eq ?_).trans (hM (n + 1) ((le_max_left _ _).trans ha)).le)
  have hr := rt5_pos.ne'
  have e : rt5 ^ (n - 1) = (rt5⁻¹) ^ 2 / (rt5⁻¹) ^ (n + 1) := by
    rw [eq_div_iff (pow_ne_zero _ (inv_ne_zero hr)), show n + 1 = (n - 1) + 2 by omega, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, one_mul]
  rw [e]; ring

end RH.PatchBox

end

#print axioms RH.PatchBox.defect_two_fifths
#print axioms RH.PatchBox.uniform_two_fifths
