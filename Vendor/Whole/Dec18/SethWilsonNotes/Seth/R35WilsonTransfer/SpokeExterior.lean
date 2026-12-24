import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeHilbert
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeTilt

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3 R35.Cross YMCentre.StrongCoupling

noncomputable section
namespace R35.Spokes

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L
local notation "μ" => latticeHaar 2 L

/-- No dependence on the six selected links. -/
def Exterior (x : LatticeSite L) (F : Ω → ℝ) : Prop :=
  ∀ U g, F (refill U x g) = F U

theorem Exterior.mul {x : LatticeSite L} {F J : Ω → ℝ} (hF : Exterior x F)
    (hJ : Exterior x J) : Exterior x (fun U => F U * J U) := by
  intro U g
  simp only [hF U g, hJ U g]

def central (β : ℝ) (x : LatticeSite L) := inner β x (fun _ => 1)

theorem central_ext (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) : Exterior x (central β x) := by
  intro U g
  simp only [central, inner, source, refill_refill, z_refill_eq hL]

theorem temporal_ext (β : ℝ) (x : LatticeSite L) : Exterior x (temporal β x) := by
  intro U g
  simp only [temporal, refill_refill]

theorem inner_pull (β : ℝ) {x : LatticeSite L} {F : Ω → ℝ} (he : Exterior x F) (U : Ω) :
    inner β x F U = F U * central β x U := by
  simp only [inner, source, he U, central, one_mul, mul_assoc, integral_const_mul]

variable [NeZero L]

theorem continuous_central (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) :
    Continuous (central β x) := by
  have h (U : Ω) : central β x U = (weight β (outside x) U * inner β x (fun _ => 1) U) /
      weight β (outside x) U := (mul_div_cancel_left₀ _ (weight_pos _ _ _).ne').symm
  rw [funext h]
  exact (continuous_reduced hL β x continuous_const).div (continuous_weight β _) fun U =>
    (weight_pos _ _ U).ne'

theorem numerator_ext (hL : 2 ≤ L) (β : ℝ) {x : LatticeSite L} {F : Ω → ℝ}
    (hc : Continuous F) (he : Exterior x F) :
    (∫ U, F U * Real.exp (-wilsonAction 2 L β U) ∂μ) =
      prefactor β * ∫ U, weight β (outside x) U * (F U * central β x U) ∂μ := by
  rw [numerator hL β x hc, reduced]
  simp_rw [inner_pull β he]

/-- Drop only the twelve spatial densities at x. Keep their scalar
prefactor, all remaining Wilson plaquettes and the original partition function. -/
def reference (β : ℝ) (x : LatticeSite L) (F : Ω → ℝ) : ℝ :=
  (prefactor β * ∫ U, F U * weight β (bulk x) U ∂μ) / wilsonPartitionFunction 2 L β

theorem reference_ext (hL : 2 ≤ L) (β : ℝ) {x : LatticeSite L} {F : Ω → ℝ}
    (hc : Continuous F) (he : Exterior x F) :
    reference β x F = (prefactor β *
      ∫ U, weight β (outside x) U * (F U * temporal β x U) ∂μ) /
        wilsonPartitionFunction 2 L β := by
  have h (U : Ω) (g : V → SUN 2) :
      F (refill U x g) * weight β (bulk x) (refill U x g) =
        weight β (outside x) U * (F U * weight β (mixed x) (refill U x g)) := by
    rw [he U g, split_weight β _ (mixed_subset x)]
    change F U * (weight β (outside x) (refill U x g) * _) = _
    rw [outside_weight, mul_left_comm]
  rw [reference, integral_refill hL x (F := fun U => F U * weight β (bulk x) U) (hc.mul (continuous_weight β (bulk x)))]
  simp_rw [h, integral_const_mul]
  rfl

end R35.Spokes
