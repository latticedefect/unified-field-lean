import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Concavity.Inner
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Concavity.Lift

set_option autoImplicit false

namespace R35

/-- The scalar function in Experiment 46B, including the closed endpoint. -/
theorem concaveOn_exp46b (m b p : ℝ) (hp : 2 ≤ p) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ =>
      (m ^ 2 + (x ^ (2 / p) / 2 +
        Real.sqrt ((x ^ (2 / p)) ^ 2 / 4 + b ^ 2 * x ^ (2 / p)))) ^ (p / 2)) := by
  have h := concaveOn_powerLift (profile m b) (p / 2) (by linarith)
    (concaveOn_profile m b) (monotoneOn_profile m b) (profile_pos m b)
    (continuousOn_profile m b) (differentiableOn_profile m b)
    (profile_nonneg m b 0 le_rfl)
  rw [div_div_eq_mul_div, one_mul] at h
  exact h

/-- Taking the p-th power of the square-root envelope at the p-th root of x
gives precisely the scalar function above, even at x = 0. -/
theorem profile_rpow_eq (m b p x : ℝ) (hx : 0 ≤ x) :
    profile m b (x ^ (2 / p)) ^ (p / 2) =
      Real.sqrt (profile m b ((x ^ (1 / p)) ^ 2)) ^ p := by
  have hs : (x ^ (1 / p)) ^ 2 = x ^ (2 / p) := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
    congr 1
    ring
  rw [hs, Real.rpow_div_two_eq_sqrt p (profile_nonneg m b _ (Real.rpow_nonneg hx _))]

theorem concaveOn_sqrtProfile (m b p : ℝ) (hp : 2 ≤ p) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun x : ℝ => Real.sqrt (profile m b ((x ^ (1 / p)) ^ 2)) ^ p) := by
  exact (concaveOn_exp46b m b p hp).congr (fun x hx => profile_rpow_eq m b p x hx)

end R35
