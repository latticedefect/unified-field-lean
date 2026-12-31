import Vendor.Whole.Dec30.ShannonGravity.LadderCount
import Vendor.Whole.Dec25.HoleComplexTime.TwoHorizons
import Vendor.Whole.Dec24.PenroseProcess.MyersPerryProcess
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupling

/-!
# The stiffness of the gravity lattice, in shear and in squeeze

Tom, 2026-12-30: "just keep it simple lattice stiffness".

Take a ring of points of space, all with the same shape `z`, and move one of them. The springs are the lattice's own, `RH.GravityLaw.ManyPoints.coupling = Σ d(z_i, z_{i+1})²`. There are two ways to
move it: **shear**, a twist by `t` (`z ↦ z + t`), and **squeeze**, the height times `eᵗ`. The stiffness is the energy over `t²` for small `t`.

* `ring_energy`: moving one point stretches two springs.
* **`squeeze_stiffness`**: in squeeze the stiffness is `2`, at every shape. **`shear_stiffness`**: in shear it is `2/y²` at the height `y`.
* **`outer_stiffness`**, **`inner_stiffness`**: at the outer horizon (`y = r₊/a`) shear over squeeze is `A₋/A₊`, the inner area over the outer; at the inner horizon it is `A₊/A₋`.
* **`shear_share`**: at the outer horizon the share of shear in the two stiffnesses is `1 − M_irr²/M²`, what the Penrose process can mine.
* `golden_stiffness`: at the golden hole of rung `n` shear over squeeze is `φ^(−2n)`.
* `proper_shear`: a shear by `t y` has the stiffness `2`, the same as squeeze.

**What it teaches.** At the shape of the outer horizon the spin sets how soft the lattice is to a twist. At full spin the two horizons meet and the lattice is equally stiff both ways; with less spin the areas move apart and the twist
gets softer by exactly their ratio.

**Used by name.** `coupling` (the lattice), `outer_sq`, `area_ratio` (the horizons on the axis), `area_ladder`, `golden_rap` (the rungs), `mined_eq_stiffness` (what can be mined is `pairStiff r₊ r₋`, the
stiffness of the pair of horizons; its odds, `pairStiff_odds`, are the ratio here).

**Triviality check.** The shear stiffness is the metric `(dx² + dy²)/y²` of the shapes read through the distance, and `(r₊/a)² = A₊/A₋` was in the tree. New is that the two are one number. The
ratio comes from the unit of shear, one whole twist of the circle being `t = 1`; measured in proper length the lattice is equally stiff both ways (`proper_shear`).

What is not here: any value of a constant of nature, and a reason for a particular rung. The inner horizon is under the table of shapes, and is its outer point seen through the flip
(`flip_swaps_horizons`). This is the energy of the springs, without the quantum motion of the points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LatticeStiffness

open Filter Topology UpperHalfPlane RH.FabricEntropy RH.KerrComplexTime RH.HalphenFlow RH.GravityLaw.ManyPoints RH.StateCount RH.KerrPhase

/-! ## 1. The two moves -/

/-- The energy `E t` has the stiffness `k`: it is `k t²` for small `t`. -/
def Stiff (E : ℝ → ℝ) (k : ℝ) : Prop := Tendsto (fun t => E t / t ^ 2) (𝓝[≠] 0) (𝓝 k)

/-- An energy has one stiffness. -/
theorem Stiff.unique {E : ℝ → ℝ} {k l : ℝ} (h : Stiff E k) (h' : Stiff E l) : k = l := tendsto_nhds_unique h h'

/-- **Squeeze**: the height times `eᵗ`. -/
def squeeze (t : ℝ) (z : ℍ) : ℍ := ⟨⟨z.re, Real.exp t * z.im⟩, mul_pos (Real.exp_pos t) z.im_pos⟩

/-- The uniform ring at the shape `z`, with the point `i` moved to `w`. -/
def ring {N : ℕ} (i : Fin N) (z w : ℍ) : Fin N → ℍ := Function.update (fun _ => z) i w

/-- **Moving one point stretches two springs.** -/
theorem ring_energy {n : ℕ} (i : Fin (n + 2)) (z w : ℍ) : coupling (ring i z w) = 2 * dist z w ^ 2 := by
  have hrot : ∀ j : Fin (n + 2), finRotate (n + 2) j ≠ j := fun j h => by
    rw [finRotate_apply] at h
    exact absurd (add_eq_left.1 h) (by simp)
  set k := (finRotate (n + 2)).symm i with hk
  have hki : finRotate (n + 2) k = i := by simp [hk]
  have hne : k ≠ i := fun h => hrot k (by rw [hki, h])
  have e : ∀ j, gap j (ring i z w) ^ 2 = (if j = i then dist z w ^ 2 else 0) + (if j = k then dist z w ^ 2 else 0) := by
    intro j
    unfold gap ring
    by_cases h1 : j = i
    · subst h1
      rw [Function.update_self, Function.update_of_ne (hrot j), if_pos rfl, if_neg hne.symm, add_zero, dist_comm]
    · by_cases h2 : j = k
      · subst h2
        simp [hki, h1]
      · have h3 : finRotate (n + 2) j ≠ i := fun h => h2 (by rw [hk, ← h]; simp)
        rw [Function.update_of_ne h1, Function.update_of_ne h3, if_neg h1, if_neg h2, dist_self]
        norm_num
  unfold coupling
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring_nf

/-! ## 2. The two stiffnesses -/

theorem dist_squeeze (z : ℍ) (t : ℝ) : dist z (squeeze t z) ^ 2 = t ^ 2 := by
  have hz := z.im_pos
  have e : (squeeze t z).im = Real.exp t * z.im := rfl
  rw [UpperHalfPlane.dist_of_re_eq (show z.re = (squeeze t z).re from rfl), e, Real.log_mul (Real.exp_pos t).ne' hz.ne', Real.log_exp, Real.dist_eq, sq_abs]
  ring

theorem dist_shear (z : ℍ) (s : ℝ) : dist z (s +ᵥ z) ^ 2 = (2 * Real.arsinh (s / (2 * z.im))) ^ 2 := by
  have hz := z.im_pos
  have e : dist (z : ℂ) ((s +ᵥ z : ℍ) : ℂ) = |s| := by
    rw [UpperHalfPlane.coe_vadd, dist_comm, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
  rw [UpperHalfPlane.dist_eq, e, UpperHalfPlane.vadd_im, Real.sqrt_mul_self hz.le]
  rcases abs_choice s with h | h <;> rw [h]
  rw [neg_div, Real.arsinh_neg]
  ring

/-- **In squeeze the lattice has the stiffness `2`, at every shape.** -/
theorem squeeze_stiffness {n : ℕ} (i : Fin (n + 2)) (z : ℍ) : Stiff (fun t => coupling (ring i z (squeeze t z))) 2 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [ring_energy, dist_squeeze, mul_div_assoc, div_self (pow_ne_zero 2 ht'), mul_one]

/-- A twist by `c t`. -/
theorem shear_scaled {n : ℕ} (i : Fin (n + 2)) (z : ℍ) (c : ℝ) : Stiff (fun t => coupling (ring i z ((c * t) +ᵥ z))) (2 * (c / z.im) ^ 2) := by
  have hz := z.im_pos
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.arsinh (c * t / (2 * z.im))) (c / z.im) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => c * t / (2 * z.im)) (c / (2 * z.im)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).div_const (2 * z.im)
    refine (h2.arsinh.const_mul 2).congr_deriv ?_
    simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one, inv_one, smul_eq_mul, one_mul]
    field_simp
  have h3 := ((hasDerivAt_iff_tendsto_slope_zero.1 h1).pow 2).const_mul 2
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [ring_energy, dist_shear]
  simp only [zero_add, mul_zero, zero_div, Real.arsinh_zero, sub_zero, smul_eq_mul]
  field_simp

/-- **In shear the lattice has the stiffness `2/y²` at the height `y`.** -/
theorem shear_stiffness {n : ℕ} (i : Fin (n + 2)) (z : ℍ) : Stiff (fun t => coupling (ring i z (t +ᵥ z))) (2 / z.im ^ 2) := by
  have h := shear_scaled i z 1
  simp only [one_mul] at h
  rwa [div_pow, one_pow, mul_one_div] at h

/-- **Measured in proper length the lattice is equally stiff both ways.** -/
theorem proper_shear {n : ℕ} (i : Fin (n + 2)) (z : ℍ) : Stiff (fun t => coupling (ring i z ((z.im * t) +ᵥ z))) 2 := by
  have h := shear_scaled i z z.im
  rwa [div_self z.im_pos.ne', one_pow, mul_one] at h

/-! ## 3. At the horizons -/

theorem iy_im {y : ℝ} (hy : 0 < y) : (iy y hy).im = y := by
  show (Complex.I * y : ℂ).im = y
  simp

variable {M a : ℝ}

theorem inner_sq (h : a < M) (ha : 0 < a) : (rm M a / a) ^ 2 = rm M a / rp M a := by
  have hp := RH.HoleComplexTime.rp_pos'' h ha
  have hm := rm_pos h ha
  have e := RH.HoleComplexTime.points_mul h.le ha
  have o := RH.HoleComplexTime.outer_sq h ha
  have e2 : (rp M a / a) ^ 2 * (rm M a / a) ^ 2 = 1 := by rw [← mul_pow, e, one_pow]
  rw [o] at e2
  field_simp at e2 ⊢
  linarith

theorem ratio_inv (h : a < M) (ha : 0 < a) : innerArea M a / area M a = rm M a / rp M a := by
  rw [← inv_div, RH.HoleComplexTime.area_ratio h ha, inv_div]

/-- **At the outer horizon shear over squeeze is the inner area over the outer.** -/
theorem outer_stiffness {n : ℕ} (i : Fin (n + 2)) (h : a < M) (ha : 0 < a) {k l : ℝ}
    (hk : Stiff (fun t => coupling (ring i (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)) (t +ᵥ iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)))) k)
    (hl : Stiff (fun t => coupling (ring i (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)) (squeeze t (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha))))) l) :
    k / l = innerArea M a / area M a := by
  rw [hk.unique (shear_stiffness i _), hl.unique (squeeze_stiffness i _), iy_im, RH.HoleComplexTime.outer_sq h ha, ratio_inv h ha]
  have hp := RH.HoleComplexTime.rp_pos'' h ha
  have hm := rm_pos h ha
  field_simp

/-- **At the inner horizon it is the outer area over the inner.** -/
theorem inner_stiffness {n : ℕ} (i : Fin (n + 2)) (h : a < M) (ha : 0 < a) {k l : ℝ}
    (hk : Stiff (fun t => coupling (ring i (iy (rm M a / a) (div_pos (rm_pos h ha) ha)) (t +ᵥ iy (rm M a / a) (div_pos (rm_pos h ha) ha)))) k)
    (hl : Stiff (fun t => coupling (ring i (iy (rm M a / a) (div_pos (rm_pos h ha) ha)) (squeeze t (iy (rm M a / a) (div_pos (rm_pos h ha) ha))))) l) :
    k / l = area M a / innerArea M a := by
  rw [hk.unique (shear_stiffness i _), hl.unique (squeeze_stiffness i _), iy_im, inner_sq h ha, RH.HoleComplexTime.area_ratio h ha]
  have hp := RH.HoleComplexTime.rp_pos'' h ha
  have hm := rm_pos h ha
  field_simp

/-- **The share of shear in the two stiffnesses is what the Penrose process can mine.** -/
theorem shear_share {n : ℕ} (i : Fin (n + 2)) (h : a < M) (ha : 0 < a) {k l : ℝ}
    (hk : Stiff (fun t => coupling (ring i (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)) (t +ᵥ iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)))) k)
    (hl : Stiff (fun t => coupling (ring i (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)) (squeeze t (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha))))) l) :
    k / (k + l) = 1 - RH.PenroseProcess.irrShare M a := by
  rw [RH.PenroseProcess.mined_eq_stiffness ha.le h.le (ha.trans h), YangMills.ErgoStiffness.pairStiff, hk.unique (shear_stiffness i _), hl.unique (squeeze_stiffness i _), iy_im,
    RH.HoleComplexTime.outer_sq h ha]
  have hp := RH.HoleComplexTime.rp_pos'' h ha
  have hm := rm_pos h ha
  field_simp
  try ring

/-- **At the golden hole of rung `n` the ratio of the areas, so shear over squeeze, is `φ^(−2n)`.** -/
theorem golden_stiffness {m n : ℕ} (hn : 1 ≤ n) (i : Fin (m + 2)) {k l : ℝ}
    (hk : Stiff (fun t => coupling (ring i (iy (rp (goldM n) (goldA n) / goldA n) (div_pos (RH.HoleComplexTime.rp_pos'' (gold_sub hn).1 (gold_sub hn).2) (gold_sub hn).2))
      (t +ᵥ iy (rp (goldM n) (goldA n) / goldA n) (div_pos (RH.HoleComplexTime.rp_pos'' (gold_sub hn).1 (gold_sub hn).2) (gold_sub hn).2)))) k)
    (hl : Stiff (fun t => coupling (ring i (iy (rp (goldM n) (goldA n) / goldA n) (div_pos (RH.HoleComplexTime.rp_pos'' (gold_sub hn).1 (gold_sub hn).2) (gold_sub hn).2))
      (squeeze t (iy (rp (goldM n) (goldA n) / goldA n) (div_pos (RH.HoleComplexTime.rp_pos'' (gold_sub hn).1 (gold_sub hn).2) (gold_sub hn).2))))) l) :
    k / l = (Real.goldenRatio⁻¹) ^ (2 * n) := by
  obtain ⟨h, ha⟩ := gold_sub hn
  rw [outer_stiffness i h ha hk hl]
  have hJ := angMom_pos h ha
  have hpi := Real.pi_pos
  obtain ⟨e1, e2⟩ := area_ladder h ha
  have e3 : innerArea (goldM n) (goldA n) / area (goldM n) (goldA n) = Real.exp (-rap (goldM n) (goldA n)) / Real.exp (rap (goldM n) (goldA n)) := by
    rw [← div_div_div_cancel_right₀ (four_ne_zero' ℝ), e1, e2, mul_div_mul_left _ _ (by positivity)]
  rw [e3, ← Real.exp_sub, (golden_rap hn).2, inv_pow, ← Real.exp_log (pow_pos Real.goldenRatio_pos (2 * n)), ← Real.exp_neg, Real.log_pow]
  congr 1
  push_cast
  ring

end RH.LatticeStiffness
