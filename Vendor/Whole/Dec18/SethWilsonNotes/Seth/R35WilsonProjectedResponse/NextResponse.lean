import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextSecant
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.HaarJunction

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Next

local notation "G" => SUN 2
local notation "H" => sunHaar 2

def mass (w : G → ℝ) : ℝ := ∫ g, w g ∂H

def moment (V : G) (w : G → ℝ) : ℝ := ∫ g, halfReTr (g * V) * w g ∂H

def mean (V : G) (w : G → ℝ) : ℝ := moment V w / mass w

theorem mass_pos {w : G → ℝ} (hw : Continuous w) (hp : ∀ g, 0 < w g) : 0 < mass w :=
  hw.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun g => (hp g).le) (x := 1) (hp 1).ne'

theorem mean_mul_mass (V : G) {w : G → ℝ} (hw : Continuous w) (hp : ∀ g, 0 < w g) :
    mean V w * mass w = moment V w :=
  div_mul_cancel₀ _ (mass_pos hw hp).ne'

private theorem trace_cont (V : G) : Continuous (fun g => halfReTr (g * V)) :=
  continuous_halfReTr.comp (continuous_id.mul continuous_const)

theorem mean_lower (V : G) {w : G → ℝ} (hw : Continuous w) (hp : ∀ g, 0 < w g) :
    -1 ≤ mean V w := by
  unfold mean
  rw [le_div_iff₀ (mass_pos hw hp), neg_one_mul]
  unfold mass moment
  rw [← integral_neg]
  refine integral_mono (integrable_sunHaar hw).neg
    (integrable_sunHaar ((trace_cont V).mul hw)) fun g => ?_
  simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right
    (abs_le.mp (abs_halfReTr_le (g * V))).1 (hp g).le

theorem centered_moment (V : G) (c : ℝ) {w : G → ℝ} (hw : Continuous w) :
    (∫ g, (halfReTr (g * V) - c) * w g ∂H) = moment V w - c * mass w := by
  have hi : Integrable (fun g => halfReTr (g * V) * w g) H :=
    integrable_sunHaar ((trace_cont V).mul hw)
  have hc : Integrable (fun g => c * w g) H := (integrable_sunHaar hw).const_mul _
  simp only [sub_mul, integral_sub hi hc, integral_const_mul, moment, mass]

/-- The second moment at the new weight is taken about the old mean.
Centering cancels the comparison weight exactly, preserving the sign. -/
theorem mean_response (V : G) (w₀ w₁ : G → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h₀ : Continuous w₀) (h₁ : Continuous w₁) (hp₀ : ∀ g, 0 < w₀ g) (hp₁ : ∀ g, 0 < w₁ g)
    (h : ∀ g, w₁ g = w₀ g * Real.exp (d * halfReTr (g * V))) :
    d * (∫ g, (halfReTr (g * V) - mean V w₀)^2 * w₁ g ∂H) ≤
      (1 + 2*d) * (mean V w₁ - mean V w₀) * mass w₁ := by
  let m := mean V w₀
  let e := Real.exp (d * m)
  let a := fun g => halfReTr (g * V) - m
  have ha : Continuous a := (trace_cont V).sub continuous_const
  have hpt (g : G) :
      d * (a g ^ 2 * w₁ g) ≤
        (1 + 2*d) * (a g * w₁ g - e * (a g * w₀ g)) := by
    have hm : -1 ≤ m := mean_lower V h₀ hp₀
    have ht : halfReTr (g * V) - m ≤ 2 := by
      linarith only [hm, (abs_le.mp (abs_halfReTr_le (g * V))).2]
    rw [h g]
    unfold a e
    linear_combination mul_le_mul_of_nonneg_right
      (exponential_increment d _ _ hd ht) (hp₀ g).le
  have i1 : Integrable (fun g => a g * w₁ g) H := integrable_sunHaar (ha.mul h₁)
  have i0 : Integrable (fun g => a g * w₀ g) H := integrable_sunHaar (ha.mul h₀)
  have ie : Integrable (fun g => e * (a g * w₀ g)) H := i0.const_mul _
  have iL : Integrable (fun g => d * (a g ^ 2 * w₁ g)) H :=
    (integrable_sunHaar ((ha.pow 2).mul h₁)).const_mul _
  have iR : Integrable (fun g => (1 + 2*d) * (a g * w₁ g - e * (a g * w₀ g))) H :=
    (i1.sub ie).const_mul _
  have he := integral_mono iL iR hpt
  rw [integral_const_mul, integral_const_mul, integral_sub i1 ie, integral_const_mul] at he
  unfold a m at he
  rw [centered_moment V _ h₁, centered_moment V _ h₀, mean_mul_mass V h₀ hp₀,
    sub_self, mul_zero, sub_zero] at he
  rw [mul_assoc, sub_mul, mean_mul_mass V h₁ hp₁]
  exact he

theorem response (V : G) (w₀ w₁ : G → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h₀ : Continuous w₀) (h₁ : Continuous w₁) (hp₀ : ∀ g, 0 < w₀ g) (hp₁ : ∀ g, 0 < w₁ g)
    (h : ∀ g, w₁ g = w₀ g * Real.exp (d * halfReTr (g * V))) :
    d * mass w₀ * (∫ g, (halfReTr (g * V) - mean V w₀)^2 * w₁ g ∂H) ≤
      (1 + 2*d) * (moment V w₁ * mass w₀ - moment V w₀ * mass w₁) := by
  have hmul := mul_le_mul_of_nonneg_right (mean_response V w₀ w₁ hd h₀ h₁ hp₀ hp₁ h)
    (mass_pos h₀ hp₀).le
  rw [← mean_mul_mass V h₀ hp₀, ← mean_mul_mass V h₁ hp₁]
  linear_combination hmul

end R35.Next
