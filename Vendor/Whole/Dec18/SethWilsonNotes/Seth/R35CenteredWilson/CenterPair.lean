import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutAnti
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutWeighted

set_option autoImplicit false
set_option maxHeartbeats 230000

open StatementsV3 MeasureTheory R35.Cut

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L
local notation "H" => latticeHaar 2 L

def marginal (f : Pair L → ℝ) (U : Ω) : ℝ := E β (fun V => f (U,V))

theorem expect_cont {f : Pair L → ℝ} (hf : Continuous f) : Continuous (marginal β f) := by
  have hc : Continuous (Function.uncurry (fun U V =>
      f (U,V) * Real.exp (-wilsonAction 2 L β V))) :=
    hf.mul ((Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg).comp continuous_snd)
  unfold marginal wilsonExpectation
  apply Continuous.div_const
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := H) hc isCompact_univ)

theorem expect_const_mul (c : ℝ) (F : Ω → ℝ) :
    E β (fun U => c * F U) = c * E β F := by
  simp only [wilsonExpectation, mul_assoc, integral_const_mul, mul_div_assoc]

theorem expect_neg (F : Ω → ℝ) : E β (fun U => -F U) = -E β F := by
  simp only [wilsonExpectation, neg_mul, integral_neg, neg_div]

theorem expect_sub {F J : Ω → ℝ} (hF : Continuous F) (hJ : Continuous J) :
    E β (fun U => F U - J U) = E β F - E β J := by
  have hw := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hf : Integrable (fun U => F U * Real.exp (-wilsonAction 2 L β U)) H :=
    YMIRBasin.ConcreteLink.integrable_config_of_continuous (hF.mul hw)
  have hj : Integrable (fun U => J U * Real.exp (-wilsonAction 2 L β U)) H :=
    YMIRBasin.ConcreteLink.integrable_config_of_continuous (hJ.mul hw)
  simp only [wilsonExpectation, sub_mul, integral_sub hf hj, sub_div]

theorem expect_add {F J : Ω → ℝ} (hF : Continuous F) (hJ : Continuous J) :
    E β (fun U => F U + J U) = E β F + E β J := by
  simpa only [sub_neg_eq_add, expect_neg] using
    expect_sub β (J := fun U => -J U) hF hJ.neg

theorem average_iter {f : Pair L → ℝ} (hf : Continuous f) :
    Cut.average β f = E β (marginal β f) / 2 := by
  have hx (U V : Ω) : Real.exp (exponent β (U,V)) * f (U,V) =
      f (U,V) * Real.exp (-wilsonAction 2 L β V) * Real.exp (-wilsonAction 2 L β U) := by
    rw [exponent, Real.exp_add]
    ring
  rw [Cut.average, integral_prod _ (average_integrable β hf)]
  simp only [hx, integral_mul_const, wilsonExpectation, marginal, div_mul_eq_mul_div, integral_div]
  ring

theorem average_swap (f : Pair L → ℝ) :
    Cut.average β (fun p => f p.swap) = Cut.average β f := by
  have he := integral_prod_swap (μ := H) (ν := H)
    (fun p : Pair L => Real.exp (exponent β p) * f p)
  simp only [exponent_swap] at he
  exact congrArg (· / (2 * wilsonPartitionFunction 2 L β ^ 2)) he

private theorem average_first {f : Pair L → ℝ} {J : Ω → ℝ}
    (hf : Continuous f) (hj : Continuous J) :
    Cut.average β (fun p => f p * J p.1) = E β (fun U => marginal β f U * J U) / 2 := by
  have hc : Continuous (fun p : Pair L => f p * J p.1) := hf.mul (hj.comp continuous_fst)
  rw [average_iter β hc]
  congr 2
  funext U
  unfold marginal
  simp only [wilsonExpectation, mul_right_comm _ (J U) (Real.exp _), integral_mul_const,
    div_mul_eq_mul_div]

theorem signed_projection {f : Pair L → ℝ} {J : Ω → ℝ}
    (hf : Continuous f) (ho : ∀ p : Pair L, f p.swap = -f p) (hj : Continuous J) :
    Cut.average β (fun p => f p * diff J p) = E β (fun U => marginal β f U * J U) := by
  have hs : Continuous (fun p : Pair L => f p * J p.2) := hf.mul (hj.comp continuous_snd)
  have ht : Continuous (fun p : Pair L => f p * J p.1) := hf.mul (hj.comp continuous_fst)
  have he : Cut.average β (fun p => f p * J p.2) = -Cut.average β (fun p => f p * J p.1) := by
    rw [← average_swap β (fun p => f p * J p.2)]
    simp only [ho, Prod.snd_swap, neg_mul, Cut.average, mul_neg, integral_neg, neg_div]
  simp only [diff, mul_sub]
  rw [average_sub β ht hs, he, average_first β hf hj]
  ring

theorem marginal_zero {f : Pair L → ℝ} (hf : Continuous f) (ho : ∀ p : Pair L, f p.swap = -f p) :
    E β (marginal β f) = 0 := by
  have h := signed_projection β hf ho (J := fun _ => 1) continuous_const
  simpa [diff, Cut.average] using h.symm

end R35.Spokes
