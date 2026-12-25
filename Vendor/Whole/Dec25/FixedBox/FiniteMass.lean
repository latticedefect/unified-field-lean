import Vendor.Whole.Dec25.FixedBox.CutTheory
import Vendor.Whole.Dec25.WeakCoupling.OneStep

/-!
# Wilson's theory has a finite mass at every coupling

* `cf_wilson_pos`: the coefficients of Wilson's weight are positive for `β > 0` (Seth Schultz's `aW_pos`).
* **`finiteMass`**: `RH.WeakCoupling.FiniteMass β` for every `β > 0`: the second eigenvalue of the 4D transfer operator stays a fixed share
  of the first at every side `L ≥ 2`. `wilson_ratio_ge`: the share is at least `rhoLow (wilson 2 β) n`.
* **`not_oneStepAll`**: so the one-step statement without the stop at the entry is false at every `β > 0`, with no hypothesis.
* `cf_convW`, `cf_mkStep_wilson`: a convolution squares a coefficient, so one blocking step from `β` has the coefficients
  `cf(wilson 4β, n)⁴ > 0`; `finiteMassW_mkStep`: the blocked theory has a finite mass too.

Used by name: `finiteMassW`, `ratio_ge` (`CutTheory.lean`), `aW_pos`, `conv_chiK`, `not_oneStepAll_of_finiteMass`, `transferW_wilson`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

theorem wilson_w {β : ℝ} (hβ : 0 ≤ β) (g : SUN 2) : (wilson 2 hβ).w g = Real.exp (-β) * plaqWeight β g := by
  show Real.exp (-(β * RH.TransferOperator.plaq 2 g)) = _
  have h : RH.TransferOperator.plaq 2 g = 1 - halfReTr g := by unfold RH.TransferOperator.plaq halfReTr; norm_num
  rw [h, plaqWeight, ← Real.exp_add]; congr 1; ring

theorem cf_wilson {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : cf (wilson 2 hβ).w n = Real.exp (-β) * aW β n / ((n : ℝ) + 1) := by
  unfold cf aW
  rw [← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  simp only
  rw [wilson_w]; ring

/-- **The coefficients of Wilson's weight are positive.** -/
theorem cf_wilson_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < cf (wilson 2 hβ.le).w n := by
  rw [cf_wilson]
  exact div_pos (mul_pos (Real.exp_pos _) (aW_pos hβ n)) (by positivity)

/-- The lower bound for Wilson's transfer operator, at every side `L ≥ 2` and every `n ≥ 1`. -/
theorem wilson_ratio_ge {β : ℝ} (hβ : 0 < β) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (h : HasRatio (transfer 2 L β) r) : rhoLow (wilson 2 hβ.le) n ≤ r := by
  rw [← transferW_wilson hβ.le] at h
  exact ratio_ge _ hL hn (cf_wilson_pos hβ n).ne' h

/-- **Wilson's theory of `SU(2)` on `ℤ⁴` has a finite mass at every coupling `β > 0`.** -/
theorem finiteMass {β : ℝ} (hβ : 0 < β) : FiniteMass β := by
  obtain ⟨ρ, hρ, h⟩ := finiteMassW (wilson 2 hβ.le) le_rfl (cf_wilson_pos hβ 1).ne'
  refine ⟨ρ, hρ, fun L₀ => ?_⟩
  obtain ⟨L, hL0, hL, hno⟩ := h L₀
  exact ⟨L, hL0, hL, by rwa [transferW_wilson] at hno⟩

/-- **Without the stop at the entry the one-step statement is false at every `β > 0`.** -/
theorem not_oneStepAll {β : ℝ} (hβ : 0 < β) : ¬ OneStepAll hβ.le := not_oneStepAll_of_finiteMass hβ.le (finiteMass hβ)

/-! ## The blocked weight -/

/-- **A convolution squares a coefficient.** -/
theorem cf_convW (ω : PlaqWeight 2) (n : ℕ) : cf (convW ω).w n = cf ω.w n ^ 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hF : Continuous fun p : SUN 2 × SUN 2 => ω.w p.2 * ω.w (p.2⁻¹ * p.1) * chiK n p.1 :=
    (cont_pair ω).mul ((continuous_chiK n).comp continuous_fst)
  have h1 : ∫ Z, (convW ω).w Z * chiK n Z ∂sunHaar 2 = ∫ g, ∫ Z, ω.w g * ω.w (g⁻¹ * Z) * chiK n Z ∂sunHaar 2 ∂sunHaar 2 := by
    rw [← integral_integral_swap (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun Z => (integral_mul_const _ _).symm)
  have h2 : ∀ g : SUN 2, ∫ Z, ω.w g * ω.w (g⁻¹ * Z) * chiK n Z ∂sunHaar 2 = cf ω.w n * (ω.w g * chiK n g) := fun g => by
    rw [← integral_mul_left_eq_self (μ := sunHaar 2) (fun Z => ω.w g * ω.w (g⁻¹ * Z) * chiK n Z) g]
    have e : ∀ Z, ω.w g * ω.w (g⁻¹ * (g * Z)) * chiK n (g * Z) = ω.w g * (ω.w Z * chiK n (Z * g)) := fun Z => by
      rw [inv_mul_cancel_left, chiK_mul_comm]; ring
    simp only [e]
    rw [integral_const_mul, conv_chiK ω.cont ω.conj]
    unfold cf; ring
  unfold cf at h2 ⊢
  rw [h1]
  simp only [h2]
  rw [integral_const_mul]
  field_simp

theorem powW_wilson {β : ℝ} (hβ : 0 ≤ β) : (powW (wilson 2 hβ)).w = (wilson 2 (by linarith : 0 ≤ 4 * β)).w := by
  funext g
  show Real.exp (-(β * RH.TransferOperator.plaq 2 g)) ^ 4 = Real.exp (-(4 * β * RH.TransferOperator.plaq 2 g))
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- **One blocking step from Wilson's weight at `β` has the coefficients `cf(wilson 4β, n)⁴`.** -/
theorem cf_mkStep_wilson {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    cf (mkStep (wilson 2 hβ)).w n = cf (wilson 2 (by linarith : 0 ≤ 4 * β)).w n ^ 4 := by
  unfold mkStep
  rw [cf_convW, cf_convW, powW_wilson]; ring

theorem cf_mkStep_wilson_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < cf (mkStep (wilson 2 hβ.le)).w n := by
  rw [cf_mkStep_wilson]
  exact pow_pos (cf_wilson_pos (by linarith : 0 < 4 * β) n) 4

/-- The blocked theory has a finite mass. -/
theorem finiteMassW_mkStep {β : ℝ} (hβ : 0 < β) : FiniteMassW (mkStep (wilson 2 hβ.le)) :=
  finiteMassW _ le_rfl (cf_mkStep_wilson_pos hβ 1).ne'

end RH.FixedBox

#print axioms RH.FixedBox.wilson_ratio_ge
#print axioms RH.FixedBox.finiteMass
#print axioms RH.FixedBox.not_oneStepAll
#print axioms RH.FixedBox.cf_mkStep_wilson
#print axioms RH.FixedBox.finiteMassW_mkStep
