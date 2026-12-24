import Mathlib

set_option autoImplicit false

namespace R35.Cut

def expTanhBalance : Prop := ∀ (a b : ℝ),
    Real.exp a * (1 - Real.tanh ((a-b)/2)) =
      2 * Real.exp a * Real.exp b / (Real.exp a + Real.exp b)

/-- The continuous weighting of the sign contrast gives the harmonic
mean of the two positive densities. -/
theorem exp_tanh_balance : expTanhBalance := by
  intro a b
  have hx : Real.exp a * Real.exp (-((a-b)/2)) = Real.exp b * Real.exp ((a-b)/2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h : (Real.exp a + Real.exp b) * Real.tanh ((a-b)/2) =
      Real.exp a - Real.exp b := by
    rw [Real.tanh_eq, ← mul_div_assoc, div_eq_iff (by positivity)]
    linarith only [hx]
  rw [eq_div_iff (by positivity)]
  linear_combination -(Real.exp a) * h

end R35.Cut
