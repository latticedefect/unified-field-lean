import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextCompare
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextAverage

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling

namespace R35.Next

variable {L : ℕ} [NeZero L]
local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "Ω" => LatticeConfig 2 L

/-- The second updated link carries its own Wilson density. The first
link inside the observable has already been integrated with its own density. -/
theorem collar_error (hL : 2 ≤ L) (β c : ℝ) (U : Ω) (x : LatticeSite L)
    (ρ : Fin 4) (i : Fin 3) (V : G) :
    let σ := otherDir ρ i
    let m := fun h => physicalMean β (updateLink U x σ h) x ρ V
    let w := fun h => Real.exp (-wilsonAction 2 L β (updateLink U x σ h))
    9 * β^2 * Real.exp (-12 * |β|) * (∫ h, w h ∂H) ≤
      4 * (factor β)^2 * (∫ h, (m h - c)^2 * w h ∂H) := by
  intro σ m w
  have hu : Continuous (fun h => updateLink U x σ h) :=
    continuous_const.update x (continuous_const.update σ continuous_id)
  have hm : Continuous m := (physicalMean_continuous hL β x ρ V).comp hu
  let F := fun h => (m h - c)^2
  have hf : Continuous F := (hm.sub continuous_const).pow 2
  have hc := link_average_lower hL β U x σ hf (fun h => sq_nonneg _)
  have he := average_error hL β c U x ρ i V
  let a := Real.exp (-12 * |β|) * (∫ h, w h ∂H)
  have hp : 0 ≤ a := mul_nonneg (Real.exp_pos _).le (R35.Loss.normalizer_pos hL β U x σ).le
  change a * (∫ h, F h ∂H) ≤ (∫ h, F h * w h ∂H) at hc
  change 9 * β^2 ≤ 4 * (factor β)^2 * (∫ h, F h ∂H) at he
  rw [mul_assoc (9 * β^2)]
  change 9 * β^2 * a ≤ 4 * (factor β)^2 * (∫ h, F h * w h ∂H)
  linear_combination a * he + (4 * (factor β)^2) * hc

theorem collar_scaled (hL : 2 ≤ L) (β a c : ℝ) (U : Ω) (x : LatticeSite L)
    (ρ : Fin 4) (i : Fin 3) (V : G) :
    let σ := otherDir ρ i
    let m := fun h => physicalMean β (updateLink U x σ h) x ρ V
    let w := fun h => Real.exp (-wilsonAction 2 L β (updateLink U x σ h))
    9 * β^2 * Real.exp (-12 * |β|) * a^2 * (∫ h, w h ∂H) ≤
      4 * (factor β)^2 * (∫ h, (a * m h - c)^2 * w h ∂H) := by
  intro σ m w
  by_cases ha : a = 0
  · rw [ha, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun h => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have he (h : G) : (a * m h - c)^2 * w h = a^2 * ((m h - c/a)^2 * w h) := by
    field_simp
  simp_rw [he]
  rw [integral_const_mul]
  have hs := collar_error hL β (c/a) U x ρ i V
  change 9 * β^2 * Real.exp (-12 * |β|) * (∫ h, w h ∂H) ≤
    4 * (factor β)^2 * (∫ h, (m h - c/a)^2 * w h ∂H) at hs
  linear_combination a^2 * hs

end R35.Next
