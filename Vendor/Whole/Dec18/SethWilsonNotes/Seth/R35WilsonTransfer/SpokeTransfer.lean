import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeAdjust

set_option autoImplicit false
set_option maxHeartbeats 220000

open MeasureTheory StatementsV3 R35.Cross
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "μ" => latticeHaar 2 L

theorem response_sub (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    {F : Ω → ℝ} (hc : Continuous F) (he : Exterior x F) :
    reference β x (fun U => F U * response hL β x U) =
      wilsonExpectation 2 L β F - reference β x F := by
  let a := fun U => weight β (outside x) U * (F U * central β x U)
  let b := fun U => weight β (outside x) U * (F U * temporal β x U)
  have ha : Integrable a μ := YMIRBasin.ConcreteLink.integrable_config_of_continuous
    ((continuous_weight β _).mul (hc.mul (continuous_central hL β x)))
  have hb : Integrable b μ := YMIRBasin.ConcreteLink.integrable_config_of_continuous
    ((continuous_weight β _).mul (hc.mul (continuous_temporal β x)))
  have hab (U : Ω) : weight β (outside x) U * (F U * response hL β x U * temporal β x U) =
      a U - b U := by
    simp only [a, b, response, ContinuousMap.coe_mk, mul_assoc, sub_mul,
      div_mul_cancel₀ _ (temporal_pos β x U).ne', one_mul]
    ring
  rw [reference_ext hL β (F := fun U => F U * response hL β x U)
    (hc.mul (response hL β x).continuous) (he.mul (response_ext hL β x)),
    wilsonExpectation, numerator_ext hL β hc he, reference_ext hL β hc he]
  simp_rw [hab]
  rw [integral_sub ha hb, mul_sub, sub_div]

theorem entry_bound (β : ℝ) (F J : C(Ω, ℝ)) (T : Space L →L[ℝ] Space L)
    {c : ℝ} (ht : ‖T‖ ≤ c) :
    |⟪state β F, T (state β J)⟫| ≤
      c * Real.sqrt (wilsonExpectation 2 L β (fun U => F U ^ 2)) *
        Real.sqrt (wilsonExpectation 2 L β (fun U => J U ^ 2)) := by
  rw [← state_norm, ← state_norm, mul_comm c, mul_assoc]
  apply (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
  exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _)

variable (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) (x : LatticeSite L)
include hL hβ h

theorem site_entry (F J : C(Ω, ℝ)) (hF : Exterior x F) (hJ : Exterior x J) :
    ⟪state β F, siteOp hL hβ h x (state β J)⟫ =
      wilsonExpectation 2 L β (fun U => F U * J U) -
        reference β x (fun U => F U * J U) := by
  rw [siteOp, adjusted_entry hL hβ h x _ F J (response_ext hL β x) hF hJ]
  exact response_sub hL β x (F := fun U => F U * J U)
    (F.continuous.mul J.continuous) (hF.mul hJ)

theorem site_bound (F J : C(Ω, ℝ)) (hF : Exterior x F) (hJ : Exterior x J) :
    |wilsonExpectation 2 L β (fun U => F U * J U) -
      reference β x (fun U => F U * J U)| ≤
      1/39 * Real.sqrt (wilsonExpectation 2 L β (fun U => F U ^ 2)) *
        Real.sqrt (wilsonExpectation 2 L β (fun U => J U ^ 2)) := by
  rw [← site_entry hL hβ h x F J hF hJ]
  exact entry_bound β F J _ (siteOp_norm hL hβ h x)

theorem site_ratio {d : ℕ} (hd : 6 ≤ d) :
    ‖siteOp hL hβ h x‖ / dst d ≤ 16/39 := by
  rw [div_le_iff₀ (dst_pos hd)]
  linarith only [siteOp_norm hL hβ h x, dst_lower hd]

end R35.Spokes
