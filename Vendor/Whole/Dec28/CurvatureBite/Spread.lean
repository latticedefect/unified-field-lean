import Vendor.Whole.Dec28.CurvatureBite.Sideways

/-!
# The glued weight spreads to the side by at least the size `1/K`

When two plaquettes with the weight `ω` are glued along a link `g`, the link has the weight `ω(g) ω(g⁻¹x)`. If `ω` has `Peak K` this cannot sit on the turns about one axis.

* `aside g`: the part of `g` off the turns about the first axis, squared.
* `aside_shift`: a turn by `κ` about another axis, and its inverse, move that part so that the product of the two is at least `(sin² κ - aside g)²`.
* **`spread`**: so the mean of `aside` under the glued weight is at least `sin² κ · e/(1 + e)`, `e = e^{-Kκ²}`, for every `κ`. At `κ = 1/√K` it is of the size `1/K`, for every `x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureBite

open Real Set StatementsV3 RH.HurwitzGauge RH.WeakCoupling RH.SharedLink MeasureTheory
open YMCentre.Compactified (halfReTr classAngle)

/-- The part of `g` off the turns about the first axis, squared. -/
def aside (g : SUN 2) : ℝ := c2 g ^ 2 + c3 g ^ 2

lemma continuous_aside : Continuous aside := (continuous_c2.pow 2).add (continuous_c3.pow 2)

lemma aside_nonneg (g : SUN 2) : 0 ≤ aside g := by unfold aside; positivity

lemma aside_shift (κ : ℝ) (g : SUN 2) : (sin κ ^ 2 - aside g) ^ 2 ≤ aside (rot ax2 κ * g) * aside ((rot ax2 κ)⁻¹ * g) := by
  have h := sum_sq g
  have hs := sin_sq_add_cos_sq κ
  have e1 : aside (rot ax2 κ * g) = (sin κ * c0 g + cos κ * c2 g) ^ 2 + (sin κ * c1 g + cos κ * c3 g) ^ 2 := by
    simp only [aside, c2_mul, c3_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax2]; ring
  have e2 : aside ((rot ax2 κ)⁻¹ * g) = (-(sin κ * c0 g) + cos κ * c2 g) ^ 2 + (-(sin κ * c1 g) + cos κ * c3 g) ^ 2 := by
    simp only [aside, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, c0_rot, c1_rot, c2_rot, c3_rot, ax2]; ring
  have e3 : sin κ ^ 2 - aside g = sin κ ^ 2 * (c0 g ^ 2 + c1 g ^ 2) - cos κ ^ 2 * (c2 g ^ 2 + c3 g ^ 2) := by
    unfold aside; linear_combination (-(sin κ ^ 2)) * h + (c2 g ^ 2 + c3 g ^ 2) * hs
  rw [e1, e2, e3]
  nlinarith [sq_nonneg (sin κ * cos κ * (c0 g * c3 g - c1 g * c2 g))]

/-- The weight of the shared link. -/
def glued (ω : PlaqWeight 2) (x g : SUN 2) : ℝ := ω.w g * ω.w (g⁻¹ * x)

lemma continuous_glued (ω : PlaqWeight 2) (x : SUN 2) : Continuous (glued ω x) := ω.cont.mul (ω.cont.comp (by fun_prop))

lemma glued_pos (ω : PlaqWeight 2) (x g : SUN 2) : 0 < glued ω x g := mul_pos (ω.w_pos _) (ω.w_pos _)

lemma glued_shift {K : ℝ} {ω : PlaqWeight 2} (hP : Peak K ω) (x k g : SUN 2) :
    (exp (-(K * classAngle k ^ 2)) * glued ω x g) ^ 2 ≤ glued ω x (k * g) * glued ω x (k⁻¹ * g) := by
  have h1 := hP g (g⁻¹ * k * g)
  have a1 : classAngle (g⁻¹ * k * g) = classAngle k := by
    have := angle_conj g⁻¹ k; rwa [inv_inv] at this
  rw [a1, show g * (g⁻¹ * k * g) = k * g by group, show g * (g⁻¹ * k * g)⁻¹ = k⁻¹ * g by group] at h1
  have h2 := hP (g⁻¹ * x) (x⁻¹ * k * x)
  have a2 : classAngle (x⁻¹ * k * x) = classAngle k := by
    have := angle_conj x⁻¹ k; rwa [inv_inv] at this
  rw [a2, show g⁻¹ * x * (x⁻¹ * k * x) = (k⁻¹ * g)⁻¹ * x by group, show g⁻¹ * x * (x⁻¹ * k * x)⁻¹ = (k * g)⁻¹ * x by group] at h2
  have h3 := mul_le_mul h1 h2 (by positivity) (mul_nonneg (ω.w_pos _).le (ω.w_pos _).le)
  unfold glued
  calc _ = exp (-(K * classAngle k ^ 2)) * ω.w g ^ 2 * (exp (-(K * classAngle k ^ 2)) * ω.w (g⁻¹ * x) ^ 2) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-- **The glued weight spreads to the side.** -/
theorem spread {K : ℝ} {ω : PlaqWeight 2} (hP : Peak K ω) (x : SUN 2) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ π) :
    sin κ ^ 2 * exp (-(K * κ ^ 2)) * ∫ g, glued ω x g ∂sunHaar 2 ≤ (1 + exp (-(K * κ ^ 2))) * ∫ g, aside g * glued ω x g ∂sunHaar 2 := by
  set k := rot ax2 κ with hk
  set e := exp (-(K * κ ^ 2)) with he
  have e0 : 0 < e := exp_pos _
  have ak : classAngle k = κ := by
    show arccos (halfReTr k) = κ
    rw [RH.SharedLink.halfReTr_eq, hk, c0_rot, arccos_cos h0 h1]
  have cρ := continuous_glued ω x
  have cA : Continuous fun g => aside g * glued ω x g := continuous_aside.mul cρ
  have pt : ∀ g, 2 * e * ((sin κ ^ 2 - aside g) * glued ω x g) ≤ aside (k * g) * glued ω x (k * g) + aside (k⁻¹ * g) * glued ω x (k⁻¹ * g) := fun g => by
    have a1 := aside_shift κ g
    have a2 := glued_shift hP x k g
    rw [ak] at a2
    have p1 := mul_nonneg (aside_nonneg (k * g)) (glued_pos ω x (k * g)).le
    have p2 := mul_nonneg (aside_nonneg (k⁻¹ * g)) (glued_pos ω x (k⁻¹ * g)).le
    refine le_of_sq_le_sq ?_ (add_nonneg p1 p2)
    have a3 := mul_le_mul a1 a2 (sq_nonneg _) (mul_nonneg (aside_nonneg _) (aside_nonneg _))
    calc (2 * e * ((sin κ ^ 2 - aside g) * glued ω x g)) ^ 2 = 4 * ((sin κ ^ 2 - aside g) ^ 2 * (e * glued ω x g) ^ 2) := by ring
      _ ≤ 4 * (aside (k * g) * aside (k⁻¹ * g) * (glued ω x (k * g) * glued ω x (k⁻¹ * g))) := by linarith
      _ ≤ _ := by nlinarith [sq_nonneg (aside (k * g) * glued ω x (k * g) - aside (k⁻¹ * g) * glued ω x (k⁻¹ * g))]
  have i1 : Integrable (fun g => aside (k * g) * glued ω x (k * g)) (sunHaar 2) := int_c (cA.comp (continuous_const.mul continuous_id))
  have i2 : Integrable (fun g => aside (k⁻¹ * g) * glued ω x (k⁻¹ * g)) (sunHaar 2) := int_c (cA.comp (continuous_const.mul continuous_id))
  have i3 : Integrable (fun g => sin κ ^ 2 * glued ω x g) (sunHaar 2) := int_c (continuous_const.mul cρ)
  have i4 : Integrable (fun g => aside g * glued ω x g) (sunHaar 2) := int_c cA
  have i5 : Integrable (fun g => 2 * e * ((sin κ ^ 2 - aside g) * glued ω x g)) (sunHaar 2) := int_c (continuous_const.mul ((continuous_const.sub continuous_aside).mul cρ))
  have hI := integral_mono i5 (i1.add i2) pt
  have hR : ∫ g, ((fun g => aside (k * g) * glued ω x (k * g)) + fun g => aside (k⁻¹ * g) * glued ω x (k⁻¹ * g)) g ∂sunHaar 2 = 2 * ∫ g, aside g * glued ω x g ∂sunHaar 2 := by
    simp only [Pi.add_apply]
    rw [integral_add i1 i2, integral_mul_left_eq_self (fun g => aside g * glued ω x g) k, integral_mul_left_eq_self (fun g => aside g * glued ω x g) k⁻¹]; ring
  have hL : ∫ g, 2 * e * ((sin κ ^ 2 - aside g) * glued ω x g) ∂sunHaar 2 = 2 * e * (sin κ ^ 2 * ∫ g, glued ω x g ∂sunHaar 2 - ∫ g, aside g * glued ω x g ∂sunHaar 2) := by
    rw [integral_const_mul]
    congr 1
    rw [← integral_const_mul, ← integral_sub i3 i4]
    congr 1; ext g; ring
  rw [hR, hL] at hI
  linarith

end RH.CurvatureBite

end
