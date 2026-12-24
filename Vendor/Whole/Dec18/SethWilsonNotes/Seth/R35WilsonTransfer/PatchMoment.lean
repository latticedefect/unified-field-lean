import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.Patch

set_option autoImplicit false
set_option maxHeartbeats 320000

open MeasureTheory StatementsV3 YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

noncomputable section
namespace R35.Cross.Patch

local notation "G" => SUN 2
local notation "H" => sunHaar 2

theorem trace_sq : (∫ U, halfReTr U ^ 2 ∂H) = 1/4 := by
  have he (U : G) : chiK 1 U * chiK 1 U = 4 * halfReTr U ^ 2 := by
    rw [← two_halfReTr_mul_chiK_zero, chiK_zero]
    ring
  have hχ := char_orthonormal openSU2CharacterStatements 1 1
  simp only [he, integral_const_mul, if_true] at hχ
  linarith

variable {β : ℝ}

private theorem trace_envelope (hβ : 0 ≤ β) (h : β ≤ 3/50)
    {c : ℝ} (hc : |c| ≤ 50/41) (U : G) :
    |c * (Triangle.D β U - 1) + c * (1 - 1 / Zβ β)| ≤ 7/90 * |halfReTr U| := by
  have hz := (Z_bounds hβ (h.trans (by norm_num))).1
  let t := β * halfReTr U
  have ht : |t| ≤ β := by
    unfold t
    rw [abs_mul, abs_of_nonneg hβ]
    exact mul_le_of_le_one_right hβ (abs_halfReTr_le U)
  have hr := Real.abs_exp_sub_one_sub_id_le (ht.trans (h.trans (by norm_num)))
  have hu : |Real.exp t - 1| ≤ (1 + β) * |t| := by
    have hq := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
    have ha : |Real.exp t - 1| ≤ |Real.exp t - 1 - t| + |t| :=
      by simpa only [sub_add_cancel] using abs_add_le (Real.exp t - 1 - t) t
    nlinarith only [hr, hq, ha, sq_abs t]
  have he : c * (Triangle.D β U - 1) + c * (1 - 1 / Zβ β) =
      c * ((Real.exp t - 1) / Zβ β) := by
    change c * (Real.exp t / Zβ β - 1) + _ = _
    ring
  rw [he, abs_mul, abs_div, abs_of_pos (Zβ_pos β)]
  apply (mul_le_mul hc ((div_le_self (abs_nonneg _) hz).trans hu)
    (by positivity) (by norm_num)).trans
  rw [show |t| = β * |halfReTr U| by unfold t; rw [abs_mul, abs_of_nonneg hβ],
    ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply le_trans _ (show (50:ℝ)/41 * (1+3/50) * (3/50) ≤ 7/90 by norm_num)
  gcongr

/-- Centering only lowers the second moment. The SU(2) half-trace supplies the quarter. -/
theorem centered_sq (hβ : 0 ≤ β) (h : β ≤ 3/50) {c : ℝ} (hc : |c| ≤ 50/41) :
    (∫ U, (c * (Triangle.D β U - 1)) ^ 2 ∂H) ≤ (7/90 : ℝ)^2 / 4 := by
  let f := fun U => c * (Triangle.D β U - 1)
  let m := c * (1 - 1 / Zβ β)
  have h0 : (∫ U, f U ∂H) = 0 := by
    unfold f
    rw [integral_const_mul, integral_sub (integrable_sunHaar (Triangle.continuous_D β))
      (integrable_const _), Triangle.normalized_D, integral_const, probReal_univ,
      one_smul, sub_self, mul_zero]
  have hp (U : G) : f U ^ 2 + (2*m) * f U ≤ (7/90 : ℝ)^2 * halfReTr U ^ 2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (trace_envelope hβ h hc U) 2
    rw [sq_abs, mul_pow, sq_abs] at ht
    change (f U + m) ^ 2 ≤ _ at ht
    nlinarith only [ht, sq_nonneg m]
  have hf : Continuous f := continuous_const.mul ((Triangle.continuous_D β).sub continuous_const)
  have hi := integrable_sunHaar (hf.pow 2)
  have hj := (integrable_sunHaar hf).const_mul (2*m)
  have hk := (integrable_sunHaar (continuous_halfReTr.pow 2)).const_mul ((7/90 : ℝ)^2)
  have hh := integral_mono (hi.add hj) hk hp
  erw [integral_add hi hj, integral_const_mul, h0, mul_zero, add_zero,
    integral_const_mul, trace_sq, ← mul_div_assoc, mul_one] at hh
  exact hh

variable (P : Patch)

theorem edge_bound (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G) (g : V → G) (e : E) :
    |P.edge β z g e| ≤ 7/90 := by
  unfold edge
  rw [abs_mul]
  apply (mul_le_mul (P.bound e) (density_error hβ (h.trans (by norm_num)) _)
    (abs_nonneg _) (by norm_num)).trans
  apply le_trans _ (show (50:ℝ)/41 * (3/50 + (3/50)^2) ≤ 7/90 by norm_num)
  gcongr

theorem edge_sq (hβ : 0 ≤ β) (h : β ≤ 3/50) (z : E → G) {e : E} (he : e ∈ oct) :
    (∫ g, P.edge β z g e ^ 2 ∂vertexHaar) ≤ (7/90 : ℝ)^2 / 4 := by
  have hc : Continuous (fun g : V → G => (z,g)) := continuous_const.prodMk continuous_id
  have hf : Continuous (fun g => P.edge β z g e) := by
    simpa only [Function.comp_def] using (P.continuous_edge β e).comp hc
  rw [average_vertex (fun g => P.edge β z g e ^ 2) (hf.pow 2) (left e)]
  have hx (g : V → G) :
      (∫ t, P.edge β z (Pi.mulSingle (left e) t * g) e ^ 2 ∂H) =
        ∫ U, (P.coeff e * (Triangle.D β U - 1)) ^ 2 ∂H := by
    simp only [edge, Pi.mul_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (distinct_ends he).symm, one_mul, mul_assoc]
    exact integral_mul_right_eq_self (μ := H) (fun U =>
      (P.coeff e * (Triangle.D β U - 1)) ^ 2) (g (left e) * (z e * (g (right e))⁻¹))
  simp_rw [hx, integral_const, probReal_univ, one_smul]
  exact centered_sq hβ h (P.bound e)

end R35.Cross.Patch
