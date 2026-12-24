import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TrianglePythagoras
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCharacter

set_option autoImplicit false
set_option maxHeartbeats 140000

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2

private theorem sample_reproduce (β : ℝ) (k : ℕ) (W x y : G) :
    (∫ t, phi β k (x * t * y⁻¹) * chiK k (W⁻¹ * t) ∂H) =
      phi β k (x * W * y⁻¹) / ((k : ℝ) + 1) := by
  rw [← integral_mul_left_eq_self (μ := H)
    (fun t => phi β k (x * t * y⁻¹) * chiK k (W⁻¹ * t)) W]
  have he (t : G) :
      phi β k (x * (W * t) * y⁻¹) * chiK k (W⁻¹ * (W * t)) =
      wilsonMode β k * (chiK k t * chiK k (t * (y⁻¹ * (x * W)))) := by
    rw [inv_mul_cancel_left, phi, ← mul_assoc x W, mul_assoc (x * W),
      chi_mul_comm k (x * W), mul_assoc t]
    ring
  simp_rw [he, integral_const_mul, chi_corr]
  rw [phi, chi_mul_comm k y⁻¹, mul_div_assoc]

theorem projected_repro (β : ℝ) (k : ℕ) (i o : Bool) (W I O : G) :
    (∫ t, projected β k i o t I O * chiK k (W⁻¹ * t) ∂H) =
      projected β k i o W I O / ((k : ℝ) + 1) := by
  unfold projected coeff
  simp_rw [← integral_mul_const, ← integral_div]
  rw [swap_H]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [swap_H]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have he (t : G) :
          D β x * D β y * phi β k (x * t * y⁻¹) * wing β i (I * y⁻¹) * wing β o (O * x⁻¹) *
            chiK k (W⁻¹ * t) =
          (D β x * D β y * wing β i (I * y⁻¹) * wing β o (O * x⁻¹)) *
            (phi β k (x * t * y⁻¹) * chiK k (W⁻¹ * t)) := by ring
      simp only [he, integral_const_mul, sample_reproduce]
      ring
    · exact (continuous_sample β (continuous_phi β k) i o continuous_const continuous_snd
        continuous_fst continuous_const continuous_const).mul
        ((continuous_chiK k).comp (continuous_const.mul continuous_fst))
  · apply continuous_H
    exact (continuous_sample β (continuous_phi β k) i o continuous_fst.snd continuous_snd
      continuous_fst.fst continuous_const continuous_const).mul
      ((continuous_chiK k).comp (continuous_const.mul continuous_fst.fst))

def offField (β : ℝ) (k : ℕ) (W I O : G) : ℝ :=
  F β k W I O - projected β k false false W I O

theorem continuous_offField (β : ℝ) (k : ℕ) :
    Continuous (fun z : G × G × G => offField β k z.1 z.2.1 z.2.2) :=
  (continuous_projected β k true true).sub (continuous_projected β k false false)

theorem continuous_off_at (β : ℝ) (k : ℕ) (I O : G) :
    Continuous (fun t => offField β k t I O) := by
  have h : Continuous (fun t : G => (t, I, O)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using (continuous_offField β k).comp h

theorem off_repro (β : ℝ) (k : ℕ) (W I O : G) :
    (∫ t, offField β k t I O * chiK k (W⁻¹ * t) ∂H) =
      offField β k W I O / ((k : ℝ) + 1) := by
  have hi (i o : Bool) : Integrable (fun t => projected β k i o t I O * chiK k (W⁻¹ * t)) H := by
    have h : Continuous (fun t : G => (t, I, O)) := continuous_id.prodMk continuous_const
    apply integrable_sunHaar
    apply Continuous.mul
    · simpa only [Function.comp_def] using (continuous_projected β k i o).comp h
    · exact (continuous_chiK k).comp (continuous_const.mul continuous_id)
  simp only [offField, F, sub_mul, integral_sub (hi true true) (hi false false), projected_repro,
    sub_div]

end

end R35.Triangle
