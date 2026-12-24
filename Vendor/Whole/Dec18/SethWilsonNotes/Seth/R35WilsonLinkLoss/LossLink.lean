import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossDirection
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.FourDStapleCollapse

/-! The arbitrary-direction bounds in the actual lattice single-link integral. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace R35.Loss

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

private theorem transport_square (r d a c : ℝ) (W V : SUN 2) :
    (∫ g, (a * halfReTr (g * V) - c)^2 * (d * plaqWeight r (g * W)) ∂sunHaar 2) =
      d * ∫ U, (a * halfReTr (U * (W⁻¹ * V)) - c)^2 * plaqWeight r U ∂sunHaar 2 := by
  rw [← integral_mul_right_eq_self (μ := sunHaar 2)
    (fun U => (a * halfReTr (U * (W⁻¹ * V)) - c)^2 * plaqWeight r U) W,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [mul_assoc g W, mul_inv_cancel_left]
  ring

/-- Keep the actual six-staple radius. In particular one may take κ = |β| * r. -/
theorem one_link_local {L : ℕ} [NeZero L] (hL : 2 ≤ L) (β a c : ℝ)
    (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    ∃ (r : ℝ) (W : SUN 2), 0 ≤ r ∧ r ≤ 6 ∧
      (∑ i : Fin 6, (staple U x ρ i : Matrix (Fin 2) (Fin 2) ℂ)) =
        (r : ℂ) • (W : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∀ κ : ℝ, |β| * r ≤ κ →
        3 * a^2 * (∫ g, w g ∂sunHaar 2) ≤
          (4+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) ∧
        3 * (∫ g, (a * halfReTr (g * V))^2 * w g ∂sunHaar 2) ≤
          (1+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) := by
  intro w
  obtain ⟨r, W, hr, hr6, hs, _, hw⟩ := fourD_link_boltzmann_collapse hL β U x ρ
  refine ⟨r, W, hr, hr6, hs, ?_⟩
  intro κ hk
  let d := Real.exp (-linkRestAction L β U x ρ - 6 * β)
  have hd : 0 ≤ d := (Real.exp_pos _).le
  have hb : |β*r| ≤ κ := by
    rwa [abs_mul, abs_of_nonneg hr]
  have hwt (g) : w g = d * plaqWeight (β*r) (g * W) := hw g
  have hz : (∫ g, w g ∂sunHaar 2) = d * Zβ (β*r) := by
    simp_rw [hwt]
    rw [integral_const_mul]
    exact congrArg (d * ·) (integral_mul_right_eq_self (μ := sunHaar 2) (plaqWeight (β*r)) W)
  have ht (b : ℝ) : (∫ g, (a * halfReTr (g * V) - b)^2 * w g ∂sunHaar 2) =
      d * ∫ g, (a * halfReTr (g * (W⁻¹ * V)) - b)^2 * plaqWeight (β*r) g ∂sunHaar 2 := by
    simp_rw [hwt]
    exact transport_square (β*r) d a b W V
  have h0 := ht 0
  simp only [sub_zero] at h0
  obtain ⟨h1, h2⟩ := direction (β*r) a c κ hb (W⁻¹ * V)
  rw [hz, ht c, h0]
  constructor
  · rw [mul_left_comm (3 * a^2) d, mul_left_comm ((4+κ)*(3+2*κ)) d]
    exact mul_le_mul_of_nonneg_left h1 hd
  · rw [mul_left_comm (3 : ℝ) d, mul_left_comm ((1+κ)*(3+2*κ)) d]
    exact mul_le_mul_of_nonneg_left h2 hd

/-- A bound for every exterior, direction, amplitude and exterior prediction.
The same Wilson weight occurs in all three unnormalized integrals. -/
theorem one_link_linear {L : ℕ} [NeZero L] (hL : 2 ≤ L) (β a c : ℝ)
    (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    let κ := 6 * |β|
    3 * a^2 * (∫ g, w g ∂sunHaar 2) ≤
      (4+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) ∧
    3 * (∫ g, (a * halfReTr (g * V))^2 * w g ∂sunHaar 2) ≤
      (1+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) := by
  obtain ⟨r, _, _, hr6, _, h⟩ := one_link_local hL β a c U x ρ V
  exact h (6 * |β|) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr6 (abs_nonneg β))

end R35.Loss
