import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardIdentity

set_option autoImplicit false
set_option maxHeartbeats 240000

open StatementsV3 MeasureTheory

noncomputable section
namespace R35.Ward

variable {L n : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

theorem expect_sum (f : Fin n → Ω → ℝ) (hf : ∀ i, Continuous (f i)) :
    E β (fun U => ∑ i, f i U) = ∑ i, E β (f i) := by
  have hc := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun U => f i U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) :=
    YMIRBasin.ConcreteLink.integrable_config_of_continuous ((hf i).mul hc)
  simp only [wilsonExpectation, Finset.sum_mul, integral_finsetSum _ hi, Finset.sum_div]

variable (g : Fin n → LatticeConfig 2 L) (u : Fin n → C(LatticeConfig 2 L, ℝ))

/-- Each test function can use the complete configuration. -/
def current (U : Ω) : ℝ := ∑ i, K β (g i) (u i) U

def response (F : Ω → ℝ) : ℝ :=
  ∑ i, E β (fun U => rate β (g i) U * delta (g i) F U * delta (g i) (u i) U)

/-- The full signed cost, including both orders of every off-diagonal pair. -/
def gram : ℝ := ∑ i, ∑ j,
  E β (fun U => K β (g i) (u i) U * K β (g j) (u j) U)

def gain (F : Ω → ℝ) : ℝ := 2 * response β g u F - gram β g u

theorem current_cont : Continuous (current β g u) :=
  continuous_finsetSum _ fun i _ => K_cont β (g i) (u i).continuous

theorem current_entry {F : Ω → ℝ} (hf : Continuous F) :
    E β (fun U => F U * current β g u U) = response β g u F := by
  simp only [current, Finset.mul_sum]
  rw [expect_sum β (fun i U => F U * K β (g i) (u i) U)
    (fun i => hf.mul (K_cont β (g i) (u i).continuous))]
  exact Finset.sum_congr rfl (fun i _ => ward β (g i) hf (u i).continuous)

theorem current_square :
    E β (fun U => current β g u U * current β g u U) = gram β g u := by
  have hc (i : Fin n) := K_cont β (g i) (u i).continuous
  have he (U : Ω) : current β g u U * current β g u U =
      ∑ i, K β (g i) (u i) U * current β g u U := Finset.sum_mul _ _ _
  simp_rw [he]
  rw [expect_sum β (fun i U => K β (g i) (u i) U * current β g u U)
    (fun i => (hc i).mul (current_cont β g u))]
  unfold gram
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [current, Finset.mul_sum]
  exact expect_sum β (fun j U => K β (g i) (u i) U * K β (g j) (u j) U)
    (fun j => (hc i).mul (hc j))

theorem gram_nonneg : 0 ≤ gram β g u := by
  rw [← current_square, wilsonExpectation]
  exact div_nonneg (integral_nonneg fun U => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
    (wilsonPartitionFunction_pos 2 L β).le

/-- The signed pairing vanishes if all the chosen translations preserve J. -/
theorem current_zero {J : Ω → ℝ} (hj : Continuous J)
    (hJ : ∀ i U, J (g i * U) = J U) :
    E β (fun U => J U * current β g u U) = 0 := by
  rw [current_entry β g u hj]
  have hz (i : Fin n) (U : Ω) : delta (g i) J U = 0 := sub_eq_zero.mpr (hJ i U).symm
  simp [response, hz, wilsonExpectation]

end R35.Ward
