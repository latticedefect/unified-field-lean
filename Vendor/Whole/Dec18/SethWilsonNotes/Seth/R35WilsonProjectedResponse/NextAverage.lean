import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextAdjacent

/-! A nonzero prediction error for the projected trace on a second link. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open StatementsV3 MeasureTheory YMCentre.StrongCoupling YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

namespace R35.Next

private theorem coord_sq (A V : SUN 2) :
    (∫ h, halfReTr (A * h⁻¹ * V⁻¹)^2 ∂sunHaar 2) = 1/4 := by
  rw [integral_coord A (fun S => halfReTr (S * V⁻¹)^2),
    integral_mul_right_eq_self (μ := sunHaar 2) (fun S => halfReTr S ^ 2) V⁻¹]
  rw [show (fun U : SUN 2 => halfReTr U ^ 2) = fun U : SUN 2 =>
      (1/4 : ℝ) * (Matrix.trace U.1).re ^ 2 by
        funext U
        unfold halfReTr
        ring,
    integral_const_mul, YMIRBasin.ConcreteHaar.integral_re_trace_sq, mul_one]

/-- The source link is already averaged in physicalMean. The outer integral
runs over the adjacent transverse link with Haar probability. -/
theorem average_error {L : ℕ} [NeZero L] (hL : 2 ≤ L) (β c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (i : Fin 3) (V : SUN 2) :
    9 * β^2 ≤ 4 * (factor β)^2 *
      (∫ h, (physicalMean β (updateLink U x (otherDir ρ i) h) x ρ V - c)^2 ∂sunHaar 2) := by
  let σ := otherDir ρ i
  let A := front U x ρ σ
  let m := fun h => physicalMean β (updateLink U x σ h) x ρ V
  let err := fun h => (m h - c)^2
  let f := fun h : SUN 2 => halfReTr (A * h⁻¹ * V⁻¹)^2
  have hc : Continuous m := (physicalMean_continuous hL β x ρ V).comp
    (continuous_const.update x (continuous_const.update σ continuous_id))
  have he : Continuous err := (hc.sub continuous_const).pow 2
  have hr : Continuous (fun h => err (neighbor A V h)) := he.comp (continuous_neighbor A V)
  have hf : Continuous f := (continuous_halfReTr.comp
    ((continuous_const.mul continuous_id.inv).mul continuous_const)).pow 2
  have hb (h : SUN 2) : (6*β)^2 * f h ≤
      (2 * (factor β)^2) * (err h + err (neighbor A V h)) := by
    refine (adjacent_square hL β U x ρ i V h).trans ?_
    change (factor β)^2 * (m h - m (neighbor A V h))^2 ≤ _
    unfold err
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (m h + m (neighbor A V h) - 2*c)]) (sq_nonneg _)
  have he' : Integrable (fun h => err h + err (neighbor A V h)) (sunHaar 2) :=
    integrable_sunHaar (he.add hr)
  have h := integral_mono ((integrable_sunHaar hf).const_mul ((6*β)^2))
    (he'.const_mul (2 * (factor β)^2)) hb
  have hf' : (∫ y, f y ∂sunHaar 2) = 1/4 := coord_sq A V
  rw [integral_const_mul, hf', integral_const_mul,
    integral_add (integrable_sunHaar he) (integrable_sunHaar hr),
    integral_neighbor A V err] at h
  change 9 * β^2 ≤ 4 * (factor β)^2 * (∫ y, err y ∂sunHaar 2)
  linear_combination h

end R35.Next
