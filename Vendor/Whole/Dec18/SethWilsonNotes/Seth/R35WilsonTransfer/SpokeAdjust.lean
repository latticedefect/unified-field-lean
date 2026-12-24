import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeExterior
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeRatio

set_option autoImplicit false
set_option maxHeartbeats 220000

open MeasureTheory StatementsV3 R35.Cross
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "μ" => latticeHaar 2 L

def response (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) : C(Ω, ℝ) :=
  ⟨fun U => central β x U / temporal β x U - 1,
    ((continuous_central hL β x).div (continuous_temporal β x) fun U =>
      (temporal_pos β x U).ne').sub continuous_const⟩

theorem response_ext (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) :
    Exterior x (response hL β x) := by
  intro U g
  simp only [response, ContinuousMap.coe_mk, central_ext hL β x U g, temporal_ext β x U g]

variable (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50) (x : LatticeSite L)

include hL hβ h

omit [NeZero L] in
theorem central_lower (U : Ω) : 39/40 * temporal β x U ≤ central β x U := by
  have hr := (abs_le.mp (relative hL hβ h x U)).1
  unfold central
  linarith

omit [NeZero L] in
theorem central_pos (U : Ω) : 0 < central β x U :=
  lt_of_lt_of_le (mul_pos (by norm_num) (temporal_pos β x U)) (central_lower hL hβ h x U)

/-- Convert a correction relative to the mixed-only weight to a coefficient
in the fully normalized Wilson state. -/
def adjusted (A : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun U => A U * temporal β x U / central β x U,
    (A.continuous.mul (continuous_temporal β x)).div (continuous_central hL β x)
      fun U => (central_pos hL hβ h x U).ne'⟩

theorem adjusted_ext {A : C(Ω, ℝ)} (hA : Exterior x A) :
    Exterior x (adjusted hL hβ h x A) := by
  intro U g
  simp only [adjusted, ContinuousMap.coe_mk, hA U g,
    central_ext hL β x U g, temporal_ext β x U g]

theorem adjusted_le (A : C(Ω, ℝ)) {c : ℝ} (hc : 0 ≤ c) (hA : ∀ U, |A U| ≤ c) :
    ‖multiplier (adjusted hL hβ h x A)‖ ≤ 40/39 * c := by
  apply (multiplier_le _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro U
  change |A U * temporal β x U / central β x U| ≤ _
  have ht := temporal_pos β x U
  have hp := central_pos hL hβ h x U
  rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos ht, div_le_iff₀ hp]
  calc
    _ ≤ c * temporal β x U := mul_le_mul_of_nonneg_right (hA U) ht.le
    _ = 40/39 * c * (39/40 * temporal β x U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (central_lower hL hβ h x U) (by positivity)

theorem adjusted_small (A : C(Ω, ℝ)) (hA : ∀ U, |A U| ≤ 1/40) :
    ‖multiplier (adjusted hL hβ h x A)‖ ≤ 1/39 :=
  (adjusted_le hL hβ h x A (by norm_num) hA).trans (by norm_num)

/-- Residual of the full site in the physical L² realization. -/
def siteOp : Space L →L[ℝ] Space L := multiplier (adjusted hL hβ h x (response hL β x))

theorem siteOp_norm : ‖siteOp hL hβ h x‖ ≤ 1/39 :=
  adjusted_small hL hβ h x (response hL β x) (ratio hL hβ h x)

theorem adjusted_entry (A F J : C(Ω, ℝ)) (hA : Exterior x A)
    (hF : Exterior x F) (hJ : Exterior x J) :
    ⟪state β F, multiplier (adjusted hL hβ h x A) (state β J)⟫ =
      reference β x (fun U => F U * J U * A U) := by
  have hf : Continuous (fun U => F U * J U) := F.continuous.mul J.continuous
  have he := hF.mul hJ
  rw [multiplier_entry, wilsonExpectation, numerator_ext hL β (F := fun U => F U * J U * adjusted hL hβ h x A U)
    (hf.mul (adjusted hL hβ h x A).continuous) (he.mul (adjusted_ext hL hβ h x hA)),
    reference_ext hL β (F := fun U => F U * J U * A U) (hf.mul A.continuous) (he.mul hA)]
  congr 2
  apply integral_congr_ae
  refine ae_of_all _ fun U => ?_
  simp only [adjusted, ContinuousMap.coe_mk]
  rw [mul_assoc (F U * J U), div_mul_cancel₀ _ (central_pos hL hβ h x U).ne', mul_assoc (F U * J U)]

end R35.Spokes
