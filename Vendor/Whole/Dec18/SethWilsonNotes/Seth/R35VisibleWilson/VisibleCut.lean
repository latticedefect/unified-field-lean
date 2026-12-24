import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutCovariance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSign
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleBalance

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))

/-- Weighted average over the current configuration pair and its exchange.
The weights use the actual two-copy Wilson action. -/
def visible (X : Pair L → ℝ) (p : Pair L) : ℝ :=
  ((1 + contrast β A p) * X p + (1 - contrast β A p) * X (exchange A p)) / 2

/-- One eighth of the two-copy expectation since average includes a half. -/
def patchLoss (X : Pair L → ℝ) : ℝ :=
  average β (fun p => (1 - contrast β A p ^ 2) * (X p - X (exchange A p)) ^ 2) / 4

theorem visible_invariant (X : Pair L → ℝ) (p : Pair L) :
    visible β A X (exchange A p) = visible β A X p := by
  rw [visible, visible, contrast_odd, exchange_inv A p]
  ring

theorem visible_cont {X : Pair L → ℝ} (hx : Continuous X) :
    Continuous (visible β A X) := by
  have hr := continuous_contrast β A
  exact (((continuous_const.add hr).mul hx).add
    ((continuous_const.sub hr).mul (hx.comp (exchange_cont A)))).div_const _

theorem visible_average {X : Pair L → ℝ} (hx : Continuous X) :
    average β (visible β A X) = average β X := by
  let h := fun p => (X p - X (exchange A p)) / 2
  have hh : Continuous h := (hx.sub (hx.comp (exchange_cont A))).div_const _
  have ho (p) : h (exchange A p) = -h p := by
    simp only [h, exchange_inv A p]
    ring
  have hc := hh.mul (continuous_contrast β A)
  have he (p) : visible β A X p = X p - (h p - h p * contrast β A p) := by
    unfold visible h
    ring
  erw [funext he, average_sub β hx (hh.sub hc), average_sub β hh hc,
    ← exchange_factor β A hh ho, sub_self, sub_zero]

/-- Equivalently the residual pairs to zero with every continuous
exchange-invariant test. -/
theorem visible_pairing {X Y : Pair L → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (hi : ∀ p, Y (exchange A p) = Y p) :
    average β (fun p => visible β A X p * Y p) = average β (fun p => X p * Y p) := by
  refine Eq.trans ?_ (visible_average β A (hx.mul hy))
  refine congrArg (average β) (funext fun p => ?_)
  simp only [visible, hi]
  ring

theorem visible_pair {X : Pair L → ℝ} {J : LatticeConfig 2 L → ℝ}
    (hx : Continuous X) (hj : Continuous J) (hJ : Supports Aᶜ J) :
    average β (fun p => visible β A X p * diff J p) =
      average β (fun p => X p * diff J p) :=
  visible_pairing β A hx (diff_cont hj) (diff_even hJ)

private theorem quarter_average (f : Pair L → ℝ) :
    average β f / 4 = average β (fun p => f p / 4) := by
  simp only [average, ← mul_div_assoc, integral_div]
  ring

/-- Pythagoras for the normalized two-copy Wilson average. -/
theorem visible_square {X : Pair L → ℝ} (hx : Continuous X) :
    average β (fun p => visible β A X p ^ 2) + patchLoss β A X =
      average β (fun p => X p ^ 2) := by
  have hc : Continuous (fun p =>
      (1 - contrast β A p ^ 2) * (X p - X (exchange A p)) ^ 2 / 4) :=
    ((continuous_const.sub ((continuous_contrast β A).pow 2)).mul
      ((hx.sub (hx.comp (exchange_cont A))).pow 2)).div_const _
  erw [patchLoss, quarter_average, ← average_add β ((visible_cont β A hx).pow 2) hc]
  refine Eq.trans ?_ (visible_average β A (hx.pow 2))
  exact congrArg (average β) (funext fun p =>
    orbit_second_moment (contrast β A p) (X p) (X (exchange A p)))

theorem patchLoss_square {X : Pair L → ℝ} (hx : Continuous X) :
    patchLoss β A X = average β (fun p => (X p - visible β A X p) ^ 2) := by
  rw [patchLoss, quarter_average]
  refine Eq.trans ?_ (visible_average β A ((hx.sub (visible_cont β A hx)).pow 2))
  refine congrArg (average β) (funext fun p => ?_)
  simp only [visible, contrast_odd, exchange_inv A p]
  ring

theorem patchLoss_nonneg {X : Pair L → ℝ} (hx : Continuous X) :
    0 ≤ patchLoss β A X := by
  rw [patchLoss_square β A hx, average]
  exact div_nonneg (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (by positivity)

end R35.Cut
