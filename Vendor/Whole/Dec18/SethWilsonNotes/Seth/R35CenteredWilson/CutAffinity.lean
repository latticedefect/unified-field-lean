import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSign
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutCovariance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLoss

set_option autoImplicit false
set_option maxHeartbeats 240000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L n : ℕ} [NeZero L]

def density (β : ℝ) (p : Pair L) : ℝ :=
  Real.exp (exponent β p) / wilsonPartitionFunction 2 L β ^ 2

def affinity (β : ℝ) (A : Finset (Link L)) : ℝ :=
  ∫ p, Real.sqrt (density β p * density β (exchange A p)) ∂pairHaar L

theorem density_cont (β : ℝ) : Continuous (density (L := L) β) :=
  (Real.continuous_exp.comp (continuous_exponent β)).div_const _

theorem twice_average (β : ℝ) (f : Pair L → ℝ) :
    2 * average β f = ∫ p, density β p * f p ∂pairHaar L := by
  simp only [density, average, div_mul_eq_mul_div, integral_div]
  ring

theorem density_integral (β : ℝ) :
    (∫ p, density β p ∂pairHaar L) = 1 := by
  have h := twice_average β (fun _ : Pair L => 1 * 1)
  rw [average_factor β (fun _ => 1) (fun _ => 1)] at h
  have he : wilsonExpectation 2 L β (fun _ => 1) = 1 := by
    simp only [wilsonExpectation, one_mul]
    exact div_self (wilsonPartitionFunction_pos 2 L β).ne'
  simp only [he, mul_one] at h
  linarith

theorem affinity_integrand (β : ℝ) (A : Finset (Link L)) (p : Pair L) :
    Real.sqrt (density β p * density β (exchange A p)) =
      density β p * Real.exp (-field β A p) := by
  unfold density
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  have he : Real.exp (exponent β (exchange A p)) =
      Real.exp (exponent β p) * Real.exp (-field β A p)^2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, field]
    congr 1
    ring
  rw [he]
  ring

private theorem hi {f : Pair L → ℝ} (hf : Continuous f) : Integrable f (pairHaar L) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- All cuts may be used here, even if some crossing plaquettes coincide. -/
theorem affinity_product (β : ℝ) (A : Fin n → Finset (Link L)) :
    2 * average β (fun p => 1 - product β A p) ≤ ∑ i, affinity β (A i) := by
  let u := fun i p => Real.sqrt (density β p * density β (exchange (A i) p))
  have hu (i : Fin n) : Continuous (u i) :=
    ((density_cont β).mul ((density_cont β).comp (exchange_cont _))).sqrt
  have hv : Continuous (fun p => density β p * (1 - product β A p)) :=
    (density_cont β).mul (continuous_const.sub (continuous_product β A))
  have hs : Continuous (fun p => ∑ i, u i p) := continuous_finsetSum _ fun i _ => hu i
  rw [twice_average]
  apply le_trans _ (le_of_eq (integral_finsetSum Finset.univ (f := u) (μ := pairHaar L)
    (fun i _ => hi (hu i))))
  refine integral_mono (hi hv) (hi hs) (fun p => ?_)
  have hh := (overlap_loss (fun i => field β (A i) p)).2
  apply (mul_le_mul_of_nonneg_left (hh.1.trans hh.2)
    (show 0 ≤ density β p by unfold density; positivity)).trans_eq
  simp only [u, affinity_integrand, Finset.mul_sum]

theorem affinity_single (β : ℝ) (A : Finset (Link L)) :
    2 * average β (fun p => 1 - contrast β A p) ≤ affinity β A := by
  simpa [product] using affinity_product β (fun _ : Fin 1 => A)

theorem affinity_square (β : ℝ) (A : Fin n → Finset (Link L)) :
    average β (fun p => (1 - product β A p)^2) ≤ ∑ i, affinity β (A i) := by
  have hc : Continuous (fun p => 1 - product β A p) :=
    continuous_const.sub (continuous_product β A)
  have hd : Continuous (fun p => (1 - product β A p)^2) := hc.pow 2
  apply le_trans _ (affinity_product β A)
  rw [average, average, ← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine integral_mono (average_integrable β hd) ((average_integrable β hc).const_mul 2)
    (fun p => ?_)
  change _ ≤ 2 * (Real.exp _ * _)
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (overlap_loss (fun i => field β (A i) p)).1
    (Real.exp_pos _).le

/-- For disjoint boundaries each contrast product has equal first and
second moments, by applying the swaps to the product itself. -/
theorem affinity_square_sharp (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (boundary (A i)) (boundary (A j))) :
    2 * average β (fun p => (1 - product β A p)^2) ≤ ∑ i, affinity β (A i) := by
  have hp := insert_factors β A hd (continuous_product β A) (product_odd β A hd) Finset.univ
  change average β (product β A) = average β (fun p => product β A p * product β A p) at hp
  have hc : Continuous (fun p => 1 - product β A p) :=
    continuous_const.sub (continuous_product β A)
  have hu : Continuous (fun p => product β A p * product β A p) :=
    (continuous_product β A).mul (continuous_product β A)
  have he (p) : (1 - product β A p)^2 =
      (1 - product β A p) - (product β A p - product β A p * product β A p) := by ring
  simp_rw [he]
  erw [average_sub β hc ((continuous_product β A).sub hu),
    average_sub β (continuous_product β A) hu, hp, sub_self, sub_zero]
  exact affinity_product β A

end R35.Cut
