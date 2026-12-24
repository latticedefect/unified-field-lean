import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutProduct

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L n : ℕ} [NeZero L]

local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

theorem average_integrable (β : ℝ) {f : Pair L → ℝ} (hf : Continuous f) :
    Integrable (fun p => Real.exp (exponent β p) * f p) (pairHaar L) :=
  ((Real.continuous_exp.comp (continuous_exponent β)).mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem average_add (β : ℝ) {f g : Pair L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average β (fun p => f p + g p) = average β f + average β g := by
  simp only [average, mul_add, integral_add (average_integrable β hf)
    (average_integrable β hg), add_div]

theorem average_sub (β : ℝ) {f g : Pair L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average β (fun p => f p - g p) = average β f - average β g := by
  simp only [average, mul_sub, integral_sub (average_integrable β hf)
    (average_integrable β hg), sub_div]

theorem average_factor (β : ℝ) (F J : Ω → ℝ) :
    average β (fun p => F p.1 * J p.2) = E β F * E β J / 2 := by
  have he (p : Pair L) : Real.exp (exponent β p) * (F p.1 * J p.2) =
      (F p.1 * Real.exp (-wilsonAction 2 L β p.1)) *
        (J p.2 * Real.exp (-wilsonAction 2 L β p.2)) := by
    rw [exponent, Real.exp_add]
    ring
  simp_rw [average, he]
  rw [pairHaar, integral_prod_mul (fun x => F x * Real.exp (-wilsonAction 2 L β x))
    (fun x => J x * Real.exp (-wilsonAction 2 L β x)), wilsonExpectation, wilsonExpectation]
  ring

theorem replica_covariance (β : ℝ) {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J) :
    average β (fun p => diff F p * diff J p) =
      E β (fun U => F U * J U) - E β F * E β J := by
  have he : E β (fun _ => 1) = 1 := by
    simp only [wilsonExpectation, one_mul]
    exact div_self (wilsonPartitionFunction_pos 2 L β).ne'
  let H := fun U => F U * J U
  have hc : Continuous H := hf.mul hj
  have hid (p : Pair L) : diff F p * diff J p =
      (H p.1 * 1 + 1 * H p.2) - (F p.1 * J p.2 + J p.1 * F p.2) := by
    unfold diff H
    ring
  have ha : Continuous (fun p : Pair L => H p.1 * 1) :=
    (hc.comp continuous_fst).mul continuous_const
  have hb : Continuous (fun p : Pair L => 1 * H p.2) :=
    continuous_const.mul (hc.comp continuous_snd)
  have hd : Continuous (fun p : Pair L => F p.1 * J p.2) :=
    (hf.comp continuous_fst).mul (hj.comp continuous_snd)
  have hk : Continuous (fun p : Pair L => J p.1 * F p.2) :=
    (hj.comp continuous_fst).mul (hf.comp continuous_snd)
  simp_rw [hid]
  erw [average_sub β (ha.add hb) (hd.add hk), average_add β ha hb, average_add β hd hk,
    average_factor β H (fun _ => 1), average_factor β (fun _ => 1) H,
    average_factor β F J, average_factor β J F, he]
  unfold H
  ring

theorem diff_square (β : ℝ) {F : Ω → ℝ} (hf : Continuous F) (hz : E β F = 0) :
    average β (fun p => diff F p ^ 2) = E β (fun U => F U ^ 2) := by
  simp only [sq, replica_covariance β hf hf, hz, mul_zero, sub_zero]

/-- The signed correlation equals the two-copy integral with its actual
product of contrasts. Both vacuum means are subtracted without a sign bound. -/
theorem signed_product (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (boundary (A i)) (boundary (A j)))
    {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hF : ∀ i, Supports (A i) F) (hJ : ∀ i, Supports (A i)ᶜ J) :
    E β (fun U => F U * J U) - E β F * E β J =
      average β (fun p => product β A p * diff F p * diff J p) :=
  (replica_covariance β hf hj).symm.trans (weighted_difference β A hd hf hj hF hJ)

end R35.Cut
