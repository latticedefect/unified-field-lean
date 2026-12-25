import Vendor.Whole.Dec21.BilliardBound.ReflectionGroup
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Mul

/-!
# The coupling of neighbouring tables is not reflection positive through a link

Reflecting a nearest-neighbour chain through the middle of a link asks that the weight `e^{-s d(z, w)²}` of the link be a positive form,
for the small steps `s` of time. In a flat target it is. On the hyperbolic plane, and already on the table, it is not.

* `cosh_mul_lt`, `pythagoras_lt`: if `cosh h = cosh a · cosh r` with `a, r > 0` then `a² + r² < h²`: the square on the hypotenuse
  is longer than in the flat plane.
* `coupling_not_negative_type`: there are four points of the table and real weights of sum `0` with `0 < ∑ c_i c_j d(z_i, z_j)²`.
* `link_weight_not_positive`: with the same points and weights `∑ c_i c_j e^{-s d(z_i, z_j)²} < 0` for all small `s > 0`.

So the reflection through a pair of opposite **links** is not available for the circle of tables. The reflection through a pair of opposite
**points** needs no sign of the coupling, only its symmetry; it gives the doubling at an even number of points, which is what
`RH.GravityLaw.CircleBox.TwoWay` uses.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.GravityLaw.CircleBox

open UpperHalfPlane RH.BilliardBound Filter

open scoped Topology

/-- `cosh √(a² + r²) < cosh a · cosh r`, in the form with `h² = a² + r²`. -/
theorem cosh_mul_lt {a r h : ℝ} (ha : 0 < a) (hr : 0 < r) (hh : h ^ 2 = a ^ 2 + r ^ 2) :
    Real.cosh h < Real.cosh a * Real.cosh r := by
  have e : Real.cosh a * Real.cosh r = (Real.cosh (a + r) + Real.cosh (a - r)) / 2 := by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  rw [e]
  have h1 := ((Real.hasSum_cosh (a + r)).add (Real.hasSum_cosh (a - r))).div_const 2
  have key : ∀ n : ℕ, h ^ (2 * n) / ((2 * n).factorial : ℝ) ≤
      ((a + r) ^ (2 * n) / ((2 * n).factorial : ℝ) + (a - r) ^ (2 * n) / ((2 * n).factorial : ℝ)) / 2 := fun n => by
    have h2 := (convexOn_pow n).2 (Set.mem_Ici.2 (sq_nonneg (a + r))) (Set.mem_Ici.2 (sq_nonneg (a - r)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h2
    have h3 : 1 / 2 * (a + r) ^ 2 + 1 / 2 * (a - r) ^ 2 = h ^ 2 := by rw [hh]; ring
    rw [h3] at h2
    simp only [pow_mul]
    rw [← add_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
    nlinarith
  refine hasSum_lt (i := 2) key ?_ (Real.hasSum_cosh h) h1
  have h4 : h ^ (2 * 2) = (a ^ 2 + r ^ 2) ^ 2 := by rw [pow_mul, hh]
  have h5 : 0 < a ^ 2 * r ^ 2 := by positivity
  simp only [h4]
  rw [← add_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) < ((2 * 2).factorial : ℝ) := by positivity
  have h6 : (a ^ 2 + r ^ 2) ^ 2 * 2 < (a + r) ^ (2 * 2) + (a - r) ^ (2 * 2) := by
    have e1 : (a + r) ^ (2 * 2) + (a - r) ^ (2 * 2) = (a ^ 2 + r ^ 2) ^ 2 * 2 + 8 * (a ^ 2 * r ^ 2) := by ring
    rw [e1]
    linarith
  have h7 := mul_lt_mul_of_pos_right h6 this
  linarith

/-- **The hypotenuse in the hyperbolic plane.** -/
theorem pythagoras_lt {a r h : ℝ} (ha : 0 < a) (hr : 0 < r) (hh : 0 ≤ h) (e : Real.cosh h = Real.cosh a * Real.cosh r) :
    a ^ 2 + r ^ 2 < h ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h1 := cosh_mul_lt ha hr (Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + r ^ 2))
  have h2 : h ≤ √(a ^ 2 + r ^ 2) := Real.le_sqrt_of_sq_le hcon
  have h3 : Real.cosh h ≤ Real.cosh √(a ^ 2 + r ^ 2) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hh, abs_of_nonneg (Real.sqrt_nonneg _)]; exact h2
  linarith

/-- The four points: `z₀` off the vertical line, `z₁, z₂, z₃` at heights `4, 2, 8` on it. -/
def fourPts : Fin 4 → ℍ :=
  ![⟨⟨1 / 4 + 320 / 1601, 6396 / 1601⟩, by norm_num⟩, ⟨⟨1 / 4, 4⟩, by norm_num⟩, ⟨⟨1 / 4, 2⟩, by norm_num⟩,
    ⟨⟨1 / 4, 8⟩, by norm_num⟩]

theorem fourPts_mem (i : Fin 4) : fourPts i ∈ tile := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [fourPts, UpperHalfPlane.re, UpperHalfPlane.coe, Complex.normSq_apply]

theorem re0 : (fourPts 0).re = 1 / 4 + 320 / 1601 := rfl
theorem re1 : (fourPts 1).re = 1 / 4 := rfl
theorem re2 : (fourPts 2).re = 1 / 4 := rfl
theorem re3 : (fourPts 3).re = 1 / 4 := rfl
theorem im0 : (fourPts 0).im = 6396 / 1601 := rfl
theorem im1 : (fourPts 1).im = 4 := rfl
theorem im2 : (fourPts 2).im = 2 := rfl
theorem im3 : (fourPts 3).im = 8 := rfl

theorem cosh_pts (z w : ℍ) :
    Real.cosh (dist z w) = 1 + ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * z.im * w.im) := by
  rw [UpperHalfPlane.cosh_dist, dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

theorem dist_pos_of_cosh {z w : ℍ} (h : 1 < Real.cosh (dist z w)) : 0 < dist z w := by
  refine lt_of_le_of_ne dist_nonneg fun h0 => ?_
  rw [← h0, Real.cosh_zero] at h
  exact lt_irrefl _ h

theorem dist_of_cosh {z w : ℍ} {x : ℝ} (hx : 0 ≤ x) (h : Real.cosh (dist z w) = Real.cosh x) : dist z w = x := by
  have h1 := le_antisymm (Real.cosh_le_cosh.1 h.le) (Real.cosh_le_cosh.1 h.ge)
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hx] at h1

/-- The distances of the four points: `a`, `r`, `h` with `a² + r² < h²`. -/
theorem fourPts_dist : ∃ a r h : ℝ, 0 < a ∧ 0 < r ∧ a ^ 2 + r ^ 2 < h ^ 2 ∧ dist (fourPts 1) (fourPts 2) = a ∧
    dist (fourPts 1) (fourPts 3) = a ∧ dist (fourPts 2) (fourPts 3) = 2 * a ∧ dist (fourPts 0) (fourPts 1) = r ∧
    dist (fourPts 0) (fourPts 2) = h ∧ dist (fourPts 0) (fourPts 3) = h := by
  have c12 : Real.cosh (dist (fourPts 1) (fourPts 2)) = 5 / 4 := by
    rw [cosh_pts]; simp only [re0, re1, re2, re3, im0, im1, im2, im3]; norm_num
  have c13 : Real.cosh (dist (fourPts 1) (fourPts 3)) = 5 / 4 := by
    rw [cosh_pts]; simp only [re0, re1, re2, re3, im0, im1, im2, im3]; norm_num
  have c23 : Real.cosh (dist (fourPts 2) (fourPts 3)) = 17 / 8 := by
    rw [cosh_pts]; simp only [re0, re1, re2, re3, im0, im1, im2, im3]; norm_num
  have c01 : Real.cosh (dist (fourPts 0) (fourPts 1)) = 1601 / 1599 := by
    rw [cosh_pts]; simp only [re0, re1, re2, re3, im0, im1, im2, im3]; norm_num
  have c02 : Real.cosh (dist (fourPts 0) (fourPts 2)) = 5 / 4 * (1601 / 1599) := by
    rw [cosh_pts]; simp only [re0, re1, re2, re3, im0, im1, im2, im3]; norm_num
  have c03 : Real.cosh (dist (fourPts 0) (fourPts 3)) = 5 / 4 * (1601 / 1599) := by
    rw [cosh_pts]; simp only [re0, re1, re2, re3, im0, im1, im2, im3]; norm_num
  have ha := dist_pos_of_cosh (z := fourPts 1) (w := fourPts 2) (by rw [c12]; norm_num)
  have hr := dist_pos_of_cosh (z := fourPts 0) (w := fourPts 1) (by rw [c01]; norm_num)
  refine ⟨_, _, dist (fourPts 0) (fourPts 2), ha, hr, pythagoras_lt ha hr dist_nonneg (by rw [c02, c12, c01]), rfl,
    dist_of_cosh ha.le (by rw [c13, c12]), dist_of_cosh (by positivity) ?_, rfl, rfl, dist_of_cosh dist_nonneg (by rw [c03, c02])⟩
  rw [Real.cosh_two_mul, Real.sinh_sq, c12, c23]
  norm_num

/-- **The square of the distance is not of negative type on the table.** -/
theorem coupling_not_negative_type : ∃ c : Fin 4 → ℝ, ∑ i, c i = 0 ∧
    0 < ∑ i, ∑ j, c i * c j * dist (fourPts i) (fourPts j) ^ 2 := by
  obtain ⟨a, r, h, ha, hr, hlt, d12, d13, d23, d01, d02, d03⟩ := fourPts_dist
  set k := h ^ 2 - a ^ 2 - r ^ 2 with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  set η := k / r ^ 2 with hη
  have hη0 : 0 < η := by positivity
  have hηr : η * r ^ 2 = k := by rw [hη]; field_simp
  refine ⟨![-η, 2 + η, -1, -1], by simp [Fin.sum_univ_four]; ring, ?_⟩
  have e : ∑ i, ∑ j, (![-η, 2 + η, -1, -1] : Fin 4 → ℝ) i * (![-η, 2 + η, -1, -1] : Fin 4 → ℝ) j *
      dist (fourPts i) (fourPts j) ^ 2 = 2 * η * (2 * k - η * r ^ 2) := by
    simp only [Fin.sum_univ_four, dist_self, dist_comm (fourPts 1) (fourPts 0), dist_comm (fourPts 2) (fourPts 0),
      dist_comm (fourPts 3) (fourPts 0), dist_comm (fourPts 2) (fourPts 1), dist_comm (fourPts 3) (fourPts 1),
      dist_comm (fourPts 3) (fourPts 2), d12, d13, d23, d01, d02, d03, hk]
    simp
    ring
  rw [e, hηr]
  exact mul_pos (by linarith) (by linarith)

/-- **The weight of a link is not a positive form**, for all small steps `s > 0`. -/
theorem link_weight_not_positive : ∃ c : Fin 4 → ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
    ∑ i, ∑ j, c i * c j * Real.exp (-(s * dist (fourPts i) (fourPts j) ^ 2)) < 0 := by
  obtain ⟨c, h0, h1⟩ := coupling_not_negative_type
  refine ⟨c, ?_⟩
  let F : ℝ → ℝ := fun s => ∑ i, ∑ j, c i * c j * Real.exp (-(s * dist (fourPts i) (fourPts j) ^ 2))
  have hF0 : F 0 = 0 := by
    simp only [F, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [← Finset.sum_mul_sum, h0, zero_mul]
  have hd : HasDerivAt F (-∑ i, ∑ j, c i * c j * dist (fourPts i) (fourPts j) ^ 2) 0 := by
    have : HasDerivAt F (∑ i, ∑ j, c i * c j * (Real.exp (-(0 * dist (fourPts i) (fourPts j) ^ 2)) *
        -(1 * dist (fourPts i) (fourPts j) ^ 2))) 0 :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        ((((hasDerivAt_id (0 : ℝ)).mul_const _).neg).exp).const_mul _
    convert this using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hs := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono 0 fun s (hs : 0 < s) => ne_of_gt hs)
  filter_upwards [hs.eventually (gt_mem_nhds (neg_neg_of_pos h1)), self_mem_nhdsWithin] with s h2 h3
  rw [slope_def_field, hF0, sub_zero, sub_zero] at h2
  have h3' : 0 < s := h3
  have := (div_neg_iff.1 h2)
  rcases this with h | h
  · exact absurd h.2 (not_lt.2 h3'.le)
  · exact h.1

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.pythagoras_lt
#print axioms RH.GravityLaw.CircleBox.coupling_not_negative_type
#print axioms RH.GravityLaw.CircleBox.link_weight_not_positive
