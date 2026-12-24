import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextPhysical

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

namespace R35.Next

local notation "G" => SUN 2
local notation "H" => sunHaar 2

private theorem tilt_compare (β : ℝ) (T : Fin 6 → G) (g h : G) :
    Real.exp (-12 * |β|) * tilt β T g ≤ tilt β T h := by
  have hb (u : G) : |β * ∑ i, halfReTr (u * T i)| ≤ 6 * |β| := by
    have hs : |∑ i, halfReTr (u * T i)| ≤ ∑ _ : Fin 6, (1 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => abs_halfReTr_le _)
    norm_num at hs
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg β)
  unfold tilt
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [(abs_le.mp (hb g)).2, (abs_le.mp (hb h)).1]

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

theorem link_average_lower (hL : 2 ≤ L) (β : ℝ) (U : Ω) (x : LatticeSite L)
    (ρ : Fin 4) {F : G → ℝ} (hf : Continuous F) (hp : ∀ h, 0 ≤ F h) :
    let w := fun h => Real.exp (-wilsonAction 2 L β (updateLink U x ρ h))
    Real.exp (-12 * |β|) * (∫ h, w h ∂H) * (∫ h, F h ∂H) ≤ ∫ h, F h * w h ∂H := by
  intro w
  have hu : Continuous (fun h => updateLink U x ρ h) :=
    continuous_const.update x (continuous_const.update ρ continuous_id)
  have hw : Continuous w := Real.continuous_exp.comp ((wilsonAction_continuous 2 L β).comp hu).neg
  have he (g h : G) : Real.exp (-12 * |β|) * w g ≤ w h := by
    unfold w
    rw [physical_weight hL, physical_weight hL, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tilt_compare β _ g h) (Real.exp_pos _).le
  let c := Real.exp (-12 * |β|) * (∫ g, w g ∂H)
  have hc (h : G) : c ≤ w h := by
    have hi : Integrable (fun g => Real.exp (-12 * |β|) * w g) H :=
      (integrable_sunHaar hw).const_mul _
    have hm := integral_mono hi (integrable_const (w h)) (fun g => he g h)
    simpa only [integral_const_mul, integral_const, probReal_univ, one_smul] using hm
  change c * _ ≤ _
  rw [← integral_const_mul]
  refine integral_mono ((integrable_sunHaar hf).const_mul c)
    (integrable_sunHaar (hf.mul hw)) fun h => ?_
  change c * F h ≤ F h * w h
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc h) (hp h)

end R35.Next
