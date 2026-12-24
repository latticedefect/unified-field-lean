import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.OneCycle

set_option autoImplicit false

namespace R35

noncomputable section

/-- Index n denotes twice-spin n+3. The coefficient b n pays for evaluation
in dimension n+4 from one unit of the weighted squared norm. -/
structure SpinWeights (w : ℕ → ℝ) (c : ℝ) where
  nonneg : ∀ n, 0 ≤ w n
  b : ℕ → ℝ
  b_nonneg : ∀ n, 0 ≤ b n
  cost : ∀ n : ℕ, ((n : ℝ) + 4) ^ 2 ≤ b n * w n
  total : HasSum b c

/-- A distinct polynomial alternative to the exponential energy of Experiment 46B. -/
def polyTailWeight (n : ℕ) : ℝ :=
  ((n : ℝ) + 4) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)

private theorem telescope :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
  have he (n : ℕ) :
      ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, add_assoc, one_add_one_eq_two]
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
  simp_rw [he]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

/-- The squared evaluation constant for this alternative is one. -/
def polyTailWeights : SpinWeights polyTailWeight 1 where
  nonneg := fun _ => by unfold polyTailWeight; positivity
  b := fun n => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  b_nonneg := fun _ => by positivity
  cost := by
    intro n
    unfold polyTailWeight
    exact le_of_eq (by field_simp)
  total := telescope

end

end R35
