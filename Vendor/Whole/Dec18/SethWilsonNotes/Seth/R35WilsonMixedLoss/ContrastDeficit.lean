import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleRow

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false

open StatementsV3 YMIRBasin.ConcreteLink

namespace R35.Cut

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

theorem source_square_nonneg (β : ℝ) (F : Ω → ℝ) :
    0 ≤ E β (fun U => F U ^ 2) := by
  rw [wilsonExpectation]
  exact div_nonneg (MeasureTheory.integral_nonneg fun U =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (wilsonPartitionFunction_pos 2 L β).le

/-- Simultaneous constraint on the ordered loss for every admissible list.
The result also applies when either mark has zero variance. -/
theorem paid_witness (β : ℝ) (l : List (Finset (Link L))) {F J : Ω → ℝ}
    (hf : Continuous F) (hj : Continuous J)
    (hJ : ∀ A ∈ l, Supports Aᶜ J) (hzF : E β F = 0) (hzJ : E β J = 0) :
    E β (fun U => F U * J U) ^ 2 + paid β l (diff F) * E β (fun U => J U ^ 2) ≤
      E β (fun U => F U ^ 2) * E β (fun U => J U ^ 2) := by
  have he := pass_energy β l (diff_cont hf)
  rw [diff_square β hf hzF] at he
  have hp : 0 ≤ E β (fun U => F U ^ 2) - paid β l (diff F) := by
    rw [← eq_sub_of_add_eq he, average]
    exact div_nonneg (MeasureTheory.integral_nonneg fun p =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (by positivity)
  have hb := pow_le_pow_left₀ (abs_nonneg _) (pass_bound β l hf hj hJ hzF hzJ) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt (source_square_nonneg β J),
    sub_mul] at hb
  exact (le_sub_iff_add_le.mp hb)

end R35.Cut
