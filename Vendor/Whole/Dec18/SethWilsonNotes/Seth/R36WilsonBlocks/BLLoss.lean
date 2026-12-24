import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BLMedian

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter
noncomputable section
namespace R35.Twist.Binary

variable {α : Type*} [MeasurableSpace α]

/-- Two exact nonnegative square remainders give a tunable comparison. -/
theorem scaled_square (x y t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * |x^2 - (1-t^2)*y^2| ≤ t^2*x^2 + (1-t^2)*(x-y)^2 := by
  have he (a : ℝ) : t * |a| = |t*a| := by rw [abs_mul,abs_of_nonneg ht]
  rw [he, abs_le]
  constructor
  · linarith only [mul_nonneg (show 0 ≤ 1+t by linarith) (sq_nonneg (x-(1-t)*y))]
  · linarith only [mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg (x-(1+t)*y))]

theorem wing_sum (m x : ℝ) : wing m x + wing (-m) (-x) = (x-m)^2 := by
  unfold wing
  rcases le_total x m with h | h
  · rw [max_eq_right (by linarith : x-m ≤ 0),max_eq_left (by linarith : 0 ≤ -x - -m)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ x-m),max_eq_right (by linarith : -x - -m ≤ 0)]
    ring

theorem wing_loss (m x y t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (|wing m x - (1-t^2)*wing m y| + |wing (-m) (-x) - (1-t^2)*wing (-m) (-y)|) ≤
      t^2*(x-m)^2 + (1-t^2)*(x-y)^2 := by
  have h : (max (x-m) 0 - max (y-m) 0)^2 +
      (max (-x - -m) 0 - max (-y - -m) 0)^2 ≤ (x-y)^2 := by
    rcases le_total x m with hx | hx <;> rcases le_total y m with hy | hy
    · rw [max_eq_right (by linarith : x-m ≤ 0),max_eq_right (by linarith : y-m ≤ 0),
        max_eq_left (by linarith : 0 ≤ -x - -m),max_eq_left (by linarith : 0 ≤ -y - -m)]
      exact le_of_eq (by ring)
    · rw [max_eq_right (by linarith : x-m ≤ 0),max_eq_left (by linarith : 0 ≤ y-m),
        max_eq_left (by linarith : 0 ≤ -x - -m),max_eq_right (by linarith : -y - -m ≤ 0)]
      linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    · rw [max_eq_left (by linarith : 0 ≤ x-m),max_eq_right (by linarith : y-m ≤ 0),
        max_eq_right (by linarith : -x - -m ≤ 0),max_eq_left (by linarith : 0 ≤ -y - -m)]
      linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    · rw [max_eq_left (by linarith : 0 ≤ x-m),max_eq_left (by linarith : 0 ≤ y-m),
        max_eq_right (by linarith : -x - -m ≤ 0),max_eq_right (by linarith : -y - -m ≤ 0)]
      exact le_of_eq (by ring)
  have hw := wing_sum m x
  unfold wing at hw ⊢
  have hp : 0 ≤ 1-t^2 := by nlinarith
  linarith only [scaled_square (max (x-m) 0) (max (y-m) 0) t ht ht',
    scaled_square (max (-x - -m) 0) (max (-y - -m) 0) t ht ht',
    mul_le_mul_of_nonneg_left h hp, congrArg (fun a => t^2*a) hw]

variable [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α]

theorem centered_square (μ : Measure α) [IsFiniteMeasure μ] {u : α → ℝ}
    (hu : Continuous u) (hz : ∫ z, u z ∂μ = 0) (m : ℝ) :
    (∫ z, u z ^ 2 ∂μ) ≤ ∫ z, (u z - m)^2 ∂μ := by
  have h : (fun z => (u z - m)^2) = (fun z => u z ^ 2 - (2*m)*u z + m^2) := by
    funext z
    ring
  rw [h,integral_add (cInt μ (by fun_prop)) (integrable_const _),
    integral_sub (cInt μ (by fun_prop)) ((cInt μ hu).const_mul _),
    integral_const_mul, hz, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

/-- A lower bound for threshold disagreement forces loss even for an
arbitrary later real predictor. No density or independence assumption. -/
theorem cuts_loss (μ : Measure α) [IsFiniteMeasure μ] {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hz : ∫ z, u z ∂μ = 0)
    {δ t r : ℝ} (hc : Cuts μ u v δ) (ht : 0 ≤ t) (ht' : t < 1) (hr : 0 ≤ r)
    (hprice : r*(1-t^2) ≤ t*(δ-t)) :
    r * (∫ z, u z ^ 2 ∂μ) ≤ ∫ z, (u z - v z)^2 ∂μ := by
  obtain ⟨m,hm,hneg⟩ := centre μ hu
  have hq : 0 < 1-t^2 := by nlinarith
  let f := fun z => |wing m (u z) - (1-t^2)*wing m (v z)|
  let g := fun z => |wing (-m) (-u z) - (1-t^2)*wing (-m) (-v z)|
  have hf : Continuous f := by unfold f wing; fun_prop
  have hg : Continuous g := by unfold g wing; fun_prop
  have h1 := wing_sweep μ hu hv hc.1 hm hq
  have h2 := wing_sweep μ hu.neg hv.neg hc.2 hneg hq
  have h3 : δ * (∫ z, (u z - m)^2 ∂μ) ≤ ∫ z, f z + g z ∂μ := by
    have he : (fun z => (u z - m)^2) =
        fun z => wing m (u z) + wing (-m) (-u z) := funext fun z => (wing_sum m (u z)).symm
    rw [he, integral_add (cInt μ (by unfold wing; fun_prop)) (cInt μ (by unfold wing; fun_prop)),
      integral_add (cInt μ hf) (cInt μ hg), mul_add]
    exact add_le_add h1 h2
  have h4 : t * (δ * (∫ z, (u z - m)^2 ∂μ)) ≤
      t^2 * (∫ z, (u z - m)^2 ∂μ) + (1-t^2) * ∫ z, (u z - v z)^2 ∂μ := by
    refine (mul_le_mul_of_nonneg_left h3 ht).trans ?_
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (cInt μ (by fun_prop)) (cInt μ (by fun_prop))]
    exact integral_mono (cInt μ (by fun_prop)) (cInt μ (by fun_prop))
      (fun z => wing_loss m (u z) (v z) t ht ht'.le)
  refine (mul_le_mul_of_nonneg_left (centered_square μ hu hz m) hr).trans ?_
  apply le_of_mul_le_mul_left _ hq
  have hpos : 0 ≤ ∫ z, (u z - m)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  linarith only [h4, mul_le_mul_of_nonneg_right hprice hpos]

end R35.Twist.Binary
