import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardBalance

set_option autoImplicit false

open MeasureTheory StatementsV3

namespace R35.Ward

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

/-- The backward translation in K is exactly the Haar change of variables
for the forward contribution. No smoothness of either trial is needed. -/
theorem ward (β : ℝ) (g : Ω) {F u : Ω → ℝ} (hf : Continuous F) (hu : Continuous u) :
    E β (fun U => F U * K β g u U) =
      E β (fun U => rate β g U * delta g F U * delta g u U) := by
  let hLeft : (Measure.pi fun _ : Fin 4 => sunHaar 2).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant _
  let hLeftU : (latticeHaar 2 L).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant (fun _ : LatticeSite L => Measure.pi (fun _ : Fin 4 => sunHaar 2))
  unfold wilsonExpectation
  refine congrArg (· / wilsonPartitionFunction 2 L β) ?_
  exact ward_balance (latticeHaar 2 L) (fun U => g * U) (fun U => g⁻¹ * U)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id)
    (fun U => inv_mul_cancel_left g U) (fun f _ => integral_mul_left_eq_self f g)
    (fun U => Real.exp (-wilsonAction 2 L β U)) F u
    (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg)
    (fun _ => Real.exp_pos _) hf hu

theorem ward_zero (β : ℝ) (g : Ω) {F u : Ω → ℝ} (hf : Continuous F) (hu : Continuous u)
    (hi : ∀ U, F (g * U) = F U) : E β (fun U => F U * K β g u U) = 0 := by
  rw [ward β g hf hu]
  simp only [delta, hi, sub_self, mul_zero, zero_mul, wilsonExpectation_const]

end R35.Ward
