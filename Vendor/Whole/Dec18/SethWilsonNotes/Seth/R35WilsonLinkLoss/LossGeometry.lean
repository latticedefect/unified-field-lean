import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossLink

/-!
The six-staple mismatch determines the exact local tilt.
The trace calculation adapts Antigravity's D39C sum_staple_halfReTr_eq and
stapleNormSq_eq_sq in scratch/antigravity/stage_d39c_su2_turan_equipartition_4d/
SU2TuranEquipartition4D.lean, lines 105–116. Only LossLink is imported here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace R35.Loss

open StatementsV3 MeasureTheory YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

variable {L : ℕ}

/-- All ordered pairs of incident staples, including the vanishing diagonal. -/
def stapleDeficit (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, (1 - halfReTr (staple U x ρ i * (staple U x ρ j)⁻¹))

/-- The squared polar radius and the total mismatch sum to 36. -/
theorem staple_deficit (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4)
    {r : ℝ} {W : SUN 2} (hs : (∑ i : Fin 6, (staple U x ρ i : Matrix (Fin 2) (Fin 2) ℂ)) =
      (r : ℂ) • (W : Matrix (Fin 2) (Fin 2) ℂ)) :
    r^2 + stapleDeficit U x ρ = 36 := by
  have ht (g : SUN 2) : (∑ j : Fin 6, halfReTr (g * staple U x ρ j)) =
      r * halfReTr (g * W) := by
    unfold halfReTr
    simp_rw [coe_mul_SUN]
    rw [← Finset.sum_div, sum_re_trace_mul_eq Finset.univ (staple U x ρ) r W hs g,
      ← coe_mul_SUN, mul_div_assoc]
  have hi (g : SUN 2) : (∑ j : Fin 6, halfReTr (g * (staple U x ρ j)⁻¹)) =
      r * halfReTr (W⁻¹ * g) := by
    have he (P : SUN 2) : halfReTr (g * P⁻¹) = halfReTr (g⁻¹ * P) := by
      rw [← halfReTr_inv (g * P⁻¹), mul_inv_rev, inv_inv, halfReTr, halfReTr,
        coe_mul_SUN, coe_mul_SUN, Matrix.trace_mul_comm]
    simp_rw [he]
    rw [ht, ← halfReTr_inv (g⁻¹ * W), mul_inv_rev, inv_inv]
  have hone : halfReTr (1 : SUN 2) = 1 := by
    rw [halfReTr, coe_one_SUN, Matrix.trace_fin_two]
    norm_num
  unfold stapleDeficit
  simp_rw [Finset.sum_sub_distrib, hi]
  rw [← Finset.mul_sum, ht, inv_mul_cancel, hone]
  norm_num
  ring

/-- The direction estimates at the actual tilt, expressed by relative staple traces. -/
theorem one_link_geometry [NeZero L] (hL : 2 ≤ L) (β a c : ℝ)
    (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    let D := stapleDeficit U x ρ
    let κ := |β| * Real.sqrt (36-D)
    0 ≤ D ∧ D ≤ 36 ∧
    3 * a^2 * (∫ g, w g ∂sunHaar 2) ≤
      (4+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) ∧
    3 * (∫ g, (a * halfReTr (g * V))^2 * w g ∂sunHaar 2) ≤
      (1+κ) * (3+2*κ) * (∫ g, (a * halfReTr (g * V) - c)^2 * w g ∂sunHaar 2) := by
  intro w D κ
  obtain ⟨r, W, hr, hr6, hs, h⟩ := one_link_local hL β a c U x ρ V
  have hd : r^2 + D = 36 := staple_deficit U x ρ hs
  refine ⟨by nlinarith [sq_nonneg (6-r)], by linarith [sq_nonneg r], h κ ?_⟩
  unfold κ
  rw [show 36-D = r^2 by linarith, Real.sqrt_sq hr]

end R35.Loss
