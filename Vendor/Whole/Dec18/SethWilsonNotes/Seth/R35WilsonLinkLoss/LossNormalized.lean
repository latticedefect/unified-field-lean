import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossLink

set_option autoImplicit false

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

namespace R35.Loss

variable {L : ℕ} [NeZero L]

theorem normalizer_pos (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) :
    0 < ∫ g, Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) ∂sunHaar 2 := by
  obtain ⟨r, W, _, _, _, _, hw⟩ := fourD_link_boltzmann_collapse hL β U x ρ
  simp_rw [hw]
  rw [integral_const_mul, integral_mul_right_eq_self (μ := sunHaar 2) (plaqWeight (β*r)) W]
  exact mul_pos (Real.exp_pos _) (Zβ_pos _)

/-- Normalized conditional error on the original four-dimensional Wilson law.
The amplitude, trace direction and prediction are arbitrary at every exterior. -/
theorem normalized (hL : 2 ≤ L) (β a c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    let κ := 6 * |β|
    let Z := ∫ g, w g ∂sunHaar 2
    let error := (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) / Z
    3 * a^2 / ((4 + κ) * (3 + 2 * κ)) ≤ error ∧
    3 / ((1 + κ) * (3 + 2 * κ)) *
      ((∫ g, (a * halfReTr (g * V))^2 * w g ∂sunHaar 2) / Z) ≤ error := by
  intro w κ Z error
  have hZ : 0 < Z := normalizer_pos hL β U x ρ
  have hk : 0 ≤ κ := mul_nonneg (by norm_num) (abs_nonneg _)
  have hA : 0 < (4 + κ) * (3 + 2 * κ) := by positivity
  have hB : 0 < (1 + κ) * (3 + 2 * κ) := by positivity
  obtain ⟨h1, h2⟩ := one_link_linear hL β a c U x ρ V
  unfold error
  constructor
  · rw [div_le_div_iff₀ hA hZ, mul_comm _ ((4 + κ) * (3 + 2 * κ))]
    exact h1
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hZ, div_mul_eq_mul_div,
      div_le_iff₀ hB, mul_comm _ ((1 + κ) * (3 + 2 * κ))]
    exact h2

theorem unit_trace (hL : 2 ≤ L) (β c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    let κ := 6 * |β|
    3 / ((4 + κ) * (3 + 2 * κ)) ≤
      (∫ g, (halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) / (∫ g, w g ∂sunHaar 2) := by
  simpa only [one_mul, one_pow, mul_one] using (normalized hL β 1 c U x ρ V).1

end R35.Loss
