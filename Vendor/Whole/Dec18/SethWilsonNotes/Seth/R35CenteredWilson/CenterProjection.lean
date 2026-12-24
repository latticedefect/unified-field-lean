import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterPair

set_option autoImplicit false
set_option maxHeartbeats 200000

open StatementsV3 R35.Cut

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

def remainder (f : Pair L → ℝ) (p : Pair L) : ℝ :=
  f p - diff (marginal β f) p

def loss (f : Pair L → ℝ) : ℝ := average β (fun p => remainder β f p ^ 2)

theorem loss_nonneg (f : Pair L → ℝ) : 0 ≤ loss β f := by
  unfold loss average
  exact div_nonneg (MeasureTheory.integral_nonneg fun _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (by positivity)

variable {f : Pair L → ℝ} (hf : Continuous f) (ho : ∀ p : Pair L, f p.swap = -f p)

include hf

theorem remainder_cont : Continuous (remainder β f) :=
  hf.sub (diff_cont (expect_cont β hf))

include ho

/-- Differences of any one-copy mark miss this residual. -/
theorem remainder_orthogonal {J : Ω → ℝ} (hj : Continuous J) :
    average β (fun p => remainder β f p * diff J p) = 0 := by
  have hi : Continuous (fun p => f p * diff J p) := hf.mul (diff_cont hj)
  have hk : Continuous (fun p => diff (marginal β f) p * diff J p) :=
    (diff_cont (expect_cont β hf)).mul (diff_cont hj)
  simp only [remainder, sub_mul]
  rw [average_sub β hi hk, signed_projection β hf ho hj,
    replica_covariance β (expect_cont β hf) hj, marginal_zero β hf ho, zero_mul, sub_zero,
    sub_self]

theorem loss_cross : average β (fun p => f p * remainder β f p) = loss β f := by
  have hr := remainder_cont β hf
  have he (p) : f p * remainder β f p =
      remainder β f p ^ 2 + remainder β f p * diff (marginal β f) p := by
    unfold remainder
    ring
  have hi : Continuous (fun p => remainder β f p ^ 2) := hr.pow 2
  have hj : Continuous (fun p => remainder β f p * diff (marginal β f) p) :=
    hr.mul (diff_cont (expect_cont β hf))
  simp_rw [he]
  rw [average_add β hi hj, remainder_orthogonal β hf ho (expect_cont β hf), add_zero]
  rfl

theorem projection_square :
    average β (fun p => f p ^ 2) = E β (fun U => marginal β f U ^ 2) + loss β f := by
  have he (p) : f p ^ 2 = f p * diff (marginal β f) p + f p * remainder β f p := by
    unfold remainder
    ring
  have hi : Continuous (fun p => f p * diff (marginal β f) p) :=
    hf.mul (diff_cont (expect_cont β hf))
  have hj : Continuous (fun p => f p * remainder β f p) := hf.mul (remainder_cont β hf)
  simp_rw [he]
  rw [average_add β hi hj, loss_cross β hf ho, signed_projection β hf ho (expect_cont β hf)]
  simp only [sq]

theorem projected_cs {J : Ω → ℝ} (hj : Continuous J) (hz : E β J = 0) :
    |average β (fun p => f p * diff J p)| ≤
      Real.sqrt (E β (fun U => marginal β f U ^ 2)) * Real.sqrt (E β (fun U => J U ^ 2)) := by
  have hm := expect_cont β hf
  have hm₀ := marginal_zero β hf ho
  have h := average_cs β (diff_cont hm) (diff_cont hj)
  rw [diff_square β hm hm₀, diff_square β hj hz, replica_covariance β hm hj,
    hm₀, zero_mul, sub_zero] at h
  rw [signed_projection β hf ho hj]
  exact h

end R35.Spokes
