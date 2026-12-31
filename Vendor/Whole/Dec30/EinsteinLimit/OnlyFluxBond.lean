import Vendor.Whole.Dec30.EinsteinLimit.OnlyDefs

/-!
# The derivative of one bond along a motion of the half plane, and sums on the circle

The lemmas for `OnlyFlux.lean`.

* `fderiv_sqd_motion`: the motions `z ↦ z + s` and `z ↦ e^s z` keep the distance, so the derivatives of `d(z, z')²` in its two points along `motF α β = α + β z` add up to `0`. So a bond gives the difference of its two weights times one derivative
  (`fderiv_cpl_vf`), and that derivative is `−2` times the product of the field with the force of the neighbour (`fderiv_sqd_fst`).
* `norm_sq_step_le`, `sum_le_dens`: the steps and their squares, summed, are bounded by the coupling. `lf_sub_le`: the force of a neighbour is the step up to the square of the step, with no condition that the step is small.
* `covF`: the field as a covector, `cur α β z v = Re (covF α β z · v)`, bounded and Lipschitz above the height `1/2`.
* `parts_le`: summation by parts on the circle. `riemann_le`: the sum over the steps of a path is the integral of its derivative, up to the spacing; one derivative of the path is used.
* `Path.exists_bounds`: bounds for a path, and a neighbourhood of it in `U`, the same at all times.

Used by name: `fderiv_sqd`, `fderiv_cc_fst`, `fderiv_cc_snd`, `fderiv_sqd_snd` (`RootIILimit/ConeGrad.lean`), `gxy_le` (`RootIILimit/ConeClassic.lean`), `sB`, `fderiv_sB`, `differentiableAt_up` (`RootIILimit/ConeBond.lean`), `rho_lip`,
`cosh_sinh_bounds` (`Dist.lean`), `lf`, `grad_lf`, `inv_im_near` (`ClassicalForce.lean`), `hasDerivAt_dθ`, `contDiffAt_dθ` (`ClassicalTaylor.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff ComplexConjugate

/-- Half the density of the points. -/
def dens₀ (L : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) / (2 * L)

/-! ## 1. One bond -/

/-- The field `α + β z` of the motions. -/
def motF (α β : ℝ) (z : ℂ) : ℂ := (α : ℂ) + β * z

theorem motF_re (α β : ℝ) (z : ℂ) : (motF α β z).re = α + β * z.re := by simp [motF]

theorem motF_im (α β : ℝ) (z : ℂ) : (motF α β z).im = β * z.im := by simp [motF]

theorem norm_motF_le {α β R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) : ‖motF α β z‖ ≤ |α| + |β| * R := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr

/-- **The motions keep the distance.** -/
theorem fderiv_sqd_motion (α β : ℝ) {p : ℂ × ℂ} (hp : p ∈ upp) : fderiv ℝ sqd p (motF α β p.1, 0) + fderiv ℝ sqd p (0, motF α β p.2) = 0 := by
  have h1 := hp.1
  have h2 := hp.2
  have hs : p.swap ∈ upp := ⟨hp.2, hp.1⟩
  rw [fderiv_sqd hp, fderiv_sqd hp, fderiv_cc_snd hp, fderiv_cc_fst hp, fderiv_cc_fst hs, cc_swap, ← mul_add]
  refine mul_eq_zero_of_right _ ?_
  simp only [Prod.fst_swap, Prod.snd_swap, motF_re, motF_im, cc]
  field_simp
  ring

/-- The derivative of a bond in its first point, by the components. -/
theorem fderiv_sqd_comp (z w : ℍ) (v : ℂ) : z.im * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (v, 0) = gx z w * v.re + gy z w * v.im := by
  have e : ((v, 0) : ℂ × ℂ) = v.re • ((1, 0) : ℂ × ℂ) + v.im • ((Complex.I, 0) : ℂ × ℂ) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, gx, gy, smul_eq_mul, smul_eq_mul]
  ring

/-- **The derivative of a bond along a motion of its first point** is `−2` times the product of the field with the force of the neighbour. -/
theorem fderiv_sqd_fst (α β : ℝ) (z w : ℍ) : fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (motF α β z, 0) = -2 * cur α β z (lf z ((w : ℂ) - z)) := by
  have hz : (z : ℂ).im ≠ 0 := z.im_pos.ne'
  have h1 := congrArg (fun x : ℂ => (conj (motF α β z) * x).re) (grad_lf z w)
  have h2 := fderiv_sqd_comp z w (motF α β z)
  have h2 : (z : ℂ).im * _ = _ := h2
  have e1 : (conj (motF α β z) * (((gx z w : ℂ) + Complex.I * (gy z w : ℂ)) * (z.im : ℂ))).re = (z : ℂ).im * (gx z w * (motF α β z).re + gy z w * (motF α β z).im) := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have e2 : (conj (motF α β z) * (-2 * lf z ((w : ℂ) - z))).re = -2 * (conj (motF α β z) * lf z ((w : ℂ) - z)).re := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have h1 : (conj (motF α β z) * _).re = (conj (motF α β z) * _).re := h1
  rw [e1, e2, ← h2] at h1
  rw [cur, show (α : ℂ) + β * z = motF α β z from rfl, ← mul_div_assoc, ← h1]
  field_simp

theorem abs_fderiv_fst_le (z w : ℍ) (v : ℂ) : |fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (v, 0)| ≤ 2 * dist z w * (‖v‖ / z.im) := by
  have hz := z.im_pos
  have h1 := gxy_le z w (v.re / z.im) (v.im / z.im)
  have e1 : fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (v, 0) = gx z w * (v.re / z.im) + gy z w * (v.im / z.im) := by
    have := fderiv_sqd_comp z w v
    field_simp
    linarith
  have e2 : √((v.re / z.im) ^ 2 + (v.im / z.im) ^ 2) = ‖v‖ / z.im := by
    rw [show (v.re / z.im) ^ 2 + (v.im / z.im) ^ 2 = (‖v‖ / z.im) ^ 2 by rw [div_pow, div_pow, div_pow, ← add_div, Complex.sq_norm, Complex.normSq_apply]; ring, Real.sqrt_sq (by positivity)]
  rwa [← e1, e2] at h1

theorem abs_fderiv_snd_le (z w : ℍ) (v : ℂ) : |fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (0, v)| ≤ 2 * dist z w * (‖v‖ / w.im) := by
  rw [fderiv_sqd_snd (coe_mem_upp z w), dist_comm]
  exact abs_fderiv_fst_le w z v

/-- **A bond gives the difference of its two weights.** -/
theorem fderiv_sqd_weights (α β p q : ℝ) (z w : ℍ) : fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (p • motF α β z, q • motF α β w) = (p - q) * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (motF α β z, 0) := by
  have h1 : fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (motF α β z, 0) + fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (0, motF α β w) = 0 := fderiv_sqd_motion α β (coe_mem_upp z w)
  have e : ((p • motF α β z, q • motF α β w) : ℂ × ℂ) = p • ((motF α β z, 0) : ℂ × ℂ) + q • ((0, motF α β w) : ℂ × ℂ) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linear_combination q * h1

theorem fderiv_cpl_bonds {N : ℕ} (z : Fin N → ℍ) (v : Fin N → ℂ) : fderiv ℝ cpl (cz z) v = ∑ l, fderiv ℝ sqd ((z l : ℂ), (z (finRotate N l) : ℂ)) (v l, v (finRotate N l)) := by
  have h : HasFDerivAt (cpl (N := N)) (∑ l, fderiv ℝ (sB l) (cz z)) (cz z) := HasFDerivAt.fun_sum fun l _ => differentiableAt_up (contDiffOn_sB l) z
  rw [h.fderiv, sum_apply]
  exact Finset.sum_congr rfl fun l _ => fderiv_sB l z v

theorem fderiv_cpl_vf {N : ℕ} (χ : ℂ → ℝ) (α β : ℝ) (z : Fin N → ℍ) (H : Fin N → ℝ) : fderiv ℝ cpl (cz z) (fun j => H j • vf χ α β (z j)) =
    ∑ l, (H l * χ (z l) - H (finRotate N l) * χ (z (finRotate N l))) * fderiv ℝ sqd ((z l : ℂ), (z (finRotate N l) : ℂ)) (motF α β (z l), 0) := by
  rw [fderiv_cpl_bonds]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← fderiv_sqd_weights, mul_smul, mul_smul]
  rfl

/-! ## 2. Lengths of the steps -/

theorem dens₀_nonneg {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 ≤ dens₀ L n := by unfold dens₀; positivity

theorem coupling_nonneg {N : ℕ} (z : Fin N → ℍ) : 0 ≤ coupling z := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The sum of the steps, by the sum of their squares. -/
theorem sum_le_dens {L : ℝ} (hL : 0 < L) (n : ℕ) (u : Fin (n + 1) → ℝ) : ∑ l, u l ≤ L / 2 + dens₀ L n * ∑ l, u l ^ 2 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : ∀ l, u l ≤ L / (2 * ((n : ℝ) + 1)) + dens₀ L n * u l ^ 2 := fun l => by
    have h1 : L / (2 * ((n : ℝ) + 1)) + dens₀ L n * u l ^ 2 - u l = (L - ((n : ℝ) + 1) * u l) ^ 2 / (2 * L * ((n : ℝ) + 1)) := by
      rw [dens₀]; field_simp; ring
    have h2 : 0 ≤ (L - ((n : ℝ) + 1) * u l) ^ 2 / (2 * L * ((n : ℝ) + 1)) := by positivity
    linarith
  calc _ ≤ ∑ l, (L / (2 * ((n : ℝ) + 1)) + dens₀ L n * u l ^ 2) := Finset.sum_le_sum fun l _ => h l
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp

/-- The Euclidean step is bounded by the distance. -/
theorem norm_sq_le_dist (z w : ℍ) : ‖(w : ℂ) - z‖ ^ 2 ≤ (z.im * w.im + ‖(w : ℂ) - z‖ ^ 2 / 4) * dist z w ^ 2 := by
  have hz := z.im_pos
  have hw := w.im_pos
  obtain ⟨d, hd⟩ : ∃ d, d = dist z w := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ‖(w : ℂ) - z‖ ^ 2 := ⟨_, rfl⟩
  have hd0 : 0 ≤ d / 2 := by rw [hd]; positivity
  have h1 : Real.cosh d = 1 + q / (2 * z.im * w.im) := by rw [hd, hq, cosh_dist, dist_comm (z : ℂ) w, dist_eq_norm]
  have h2 : Real.cosh d = 1 + 2 * Real.sinh (d / 2) ^ 2 := by
    have := Real.cosh_two_mul (d / 2)
    rw [mul_div_cancel₀ d two_ne_zero] at this
    rw [this, Real.cosh_sq]; ring
  have h3 := (cosh_sinh_bounds hd0).1
  have h4 : Real.sinh (d / 2) ^ 2 ≤ (d / 2 * Real.cosh (d / 2)) ^ 2 := pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 hd0) (by linarith) 2
  rw [mul_pow, Real.cosh_sq] at h4
  have h5 : q = 4 * (z.im * w.im) * Real.sinh (d / 2) ^ 2 := by
    have : q / (2 * z.im * w.im) = 2 * Real.sinh (d / 2) ^ 2 := by linarith
    rw [div_eq_iff (by positivity)] at this
    linarith
  rw [← hd, ← hq]
  have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * (z.im * w.im) by positivity)
  calc q ≤ _ := h5.le.trans h6
    _ = z.im * w.im * d ^ 2 + 4 * (z.im * w.im) * Real.sinh (d / 2) ^ 2 * (d ^ 2 / 4) := by ring
    _ = _ := by rw [← h5]; ring

theorem norm_sq_step_le {z w : ℍ} {R : ℝ} (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) : ‖(w : ℂ) - z‖ ^ 2 ≤ 2 * R ^ 2 * dist z w ^ 2 := by
  refine (norm_sq_le_dist z w).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have h1 : z.im ≤ R := ((le_abs_self _).trans (Complex.abs_im_le_norm (z : ℂ))).trans hz
  have h2 : w.im ≤ R := ((le_abs_self _).trans (Complex.abs_im_le_norm (w : ℂ))).trans hw
  have h3 : ‖(w : ℂ) - z‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h5 := mul_le_mul h1 h2 w.im_pos.le ((norm_nonneg _).trans hz)
  nlinarith

/-- The force of a neighbour is the step, up to the square of the step. -/
theorem lf_sub_le {z w : ℂ} {R : ℝ} (hz : 1 / 2 ≤ z.im) (hw : 1 / 2 ≤ w.im) (h : ‖w - z‖ ≤ R) : ‖lf z (w - z) - (w - z)‖ ≤ (2 * R + 1 + 2 * R ^ 2) * ‖w - z‖ ^ 2 := by
  have p1 : 0 < z.im := by linarith
  have p2 : 0 < w.im := by linarith
  have e1 := cc_add z (w - z)
  have e0 : z + (w - z) = w := by ring
  rw [e0] at e1
  have hcc : (1 : ℝ) ≤ cc (z, w) := one_le_cc ⟨p1, p2⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ‖w - z‖ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact norm_nonneg _
  have h1 : |rho (cc (z, w)) - 1| ≤ 2 * x ^ 2 := by
    have h3 := rho_lip hcc le_rfl
    rw [rho_one, e1, add_sub_cancel_left, ← hx, abs_of_nonneg (show 0 ≤ x ^ 2 / (2 * z.im * w.im) by positivity)] at h3
    rw [e1, ← hx]
    refine h3.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 4 ≤ z.im * w.im := by nlinarith
    nlinarith [sq_nonneg x]
  have h2 : ‖Complex.I * (w - z) ^ 2 / (2 * (w.im : ℂ))‖ ≤ x ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg p2.le, Complex.norm_ofNat, ← hx, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x]
  have e : lf z (w - z) - (w - z) = ((rho (cc (z, w)) - 1 : ℝ) : ℂ) * (w - z) + ((rho (cc (z, w)) - 1 : ℝ) : ℂ) * (Complex.I * (w - z) ^ 2 / (2 * (w.im : ℂ))) + Complex.I * (w - z) ^ 2 / (2 * (w.im : ℂ)) := by
    rw [lf, e0]; push_cast; ring
  rw [e, ← hx]
  rw [← hx] at h
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hx]
  have t1 := mul_le_mul_of_nonneg_right h1 hx0
  have t2 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have t3 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * x ^ 2 by positivity)
  have t4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 h 2) (show 0 ≤ 2 * x ^ 2 by positivity)
  linarith

/-! ## 3. The field as a covector -/

/-- The field `α + β z` in the metric of the half plane, as a covector: `cur α β z v = Re (covF α β z · v)`. -/
def covF (α β : ℝ) (z : ℂ) : ℂ := conj (motF α β z) * (((z.im : ℝ) : ℂ)⁻¹) ^ 2

theorem cur_eq (α β : ℝ) (z v : ℂ) : cur α β z v = (covF α β z * v).re := by
  have e : covF α β z * v = conj (motF α β z) * v * ((z.im⁻¹ ^ 2 : ℝ) : ℂ) := by rw [covF]; push_cast; ring
  rw [e, Complex.re_mul_ofReal, cur, div_eq_mul_inv, inv_pow]
  rfl

theorem norm_inv_im_le {z : ℂ} (hz : 1 / 2 ≤ z.im) : ‖((z.im : ℝ) : ℂ)⁻¹‖ ≤ 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact (inv_anti₀ (by norm_num) hz).trans (by norm_num)

theorem norm_covF_le {α β R : ℝ} {z : ℂ} (hi : 1 / 2 ≤ z.im) (hz : ‖z‖ ≤ R) : ‖covF α β z‖ ≤ 4 * (|α| + |β| * R) := by
  rw [covF, norm_mul, norm_pow, Complex.norm_conj]
  have h1 := norm_motF_le (α := α) (β := β) hz
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inv_im_le hi) 2
  have h3 := mul_le_mul h1 h2 (by positivity) ((norm_nonneg _).trans h1)
  linarith

theorem covF_lip {α β R : ℝ} {z w : ℂ} (hi : 1 / 2 ≤ z.im) (hi' : 1 / 2 ≤ w.im) (hw : ‖w‖ ≤ R) : ‖covF α β z - covF α β w‖ ≤ (4 * |β| + 16 * (|α| + |β| * R)) * ‖z - w‖ := by
  have h1 := norm_motF_le (α := α) (β := β) hw
  have h2 := norm_inv_im_le hi
  have h3 := norm_inv_im_le hi'
  have h4 := inv_im_near (ε := 1 / 2) (by norm_num) hi hi'
  have h5 : ‖motF α β z - motF α β w‖ = |β| * ‖z - w‖ := by
    rw [show motF α β z - motF α β w = (β : ℂ) * (z - w) by rw [motF, motF]; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨p, hp⟩ : ∃ p, p = ((z.im : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ((w.im : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  rw [← hp] at h2
  rw [← hq] at h3
  rw [← hp, ← hq] at h4
  have e : covF α β z - covF α β w = conj (motF α β z - motF α β w) * p ^ 2 + conj (motF α β w) * ((p - q) * (p + q)) := by
    rw [covF, covF, ← hp, ← hq, map_sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_conj, h5]
  have h6 : ‖p + q‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
  have h7 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h8 : ‖p - q‖ * ‖p + q‖ ≤ ‖z - w‖ / (1 / 2) ^ 2 * 4 := mul_le_mul h4 h6 (norm_nonneg _) (by positivity)
  have h9 := mul_le_mul h1 h8 (by positivity) ((norm_nonneg _).trans h1)
  have h10 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ |β| * ‖z - w‖ by positivity)
  exact (add_le_add h10 h9).trans (le_of_eq (by ring))

/-! ## 4. Sums on the circle -/

/-- A periodic function at the next point. -/
theorem per_next {α : Type*} {f : ℝ → α} {L : ℝ} (hf : Function.Periodic f L) {n : ℕ} (j : Fin (n + 1)) :
    f ((finRotate (n + 1) j : ℕ) * (L / ((n : ℝ) + 1))) = f ((j : ℕ) * (L / ((n : ℝ) + 1)) + L / ((n : ℝ) + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases eq_or_ne j (Fin.last n) with h | h
  · rw [h, finRotate_last, show ((Fin.last n : Fin (n + 1)) : ℕ) = n from rfl, show (n : ℝ) * (L / (n + 1)) + L / (n + 1) = 0 + L by field_simp; ring, hf 0]
    simp
  · rw [coe_finRotate_of_ne_last h]
    congr 1
    push_cast
    ring

/-- **Summation by parts on the circle.** -/
theorem parts_le {n : ℕ} (G δ : Fin (n + 1) → ℂ) {K ρ : ℝ} (hG : ∀ l, ‖G l - G (finRotate (n + 1) l)‖ ≤ K) (hδ : ∀ l, ‖δ l‖ ≤ ρ) :
    ‖∑ l, G l * (δ (finRotate (n + 1) l) - δ l)‖ ≤ ((n : ℝ) + 1) * (K * ρ) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hG 0)
  have e : ∑ l, G l * (δ (finRotate (n + 1) l) - δ l) = ∑ l, (G l - G (finRotate (n + 1) l)) * δ (finRotate (n + 1) l) := by
    have h := Equiv.sum_comp (finRotate (n + 1)) (fun l => G l * δ l)
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h]
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => (?_ : _ ≤ K * ρ)).trans (le_of_eq ?_))
  · rw [norm_mul]
    exact mul_le_mul (hG l) (hδ _) (norm_nonneg _) hK
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **The sum over the steps of `u` is the integral**, with one derivative of `u` and a Lipschitz weight. -/
theorem riemann_le {L K M : ℝ} (hL : 0 < L) (hK : 0 ≤ K) {G u u' : ℝ → ℂ} (hG : ∀ x y, ‖G x - G y‖ ≤ K * |x - y|) (hu : ∀ x, HasDerivAt u (u' x) x) (hc : Continuous u')
    (hM : ∀ x, ‖u' x‖ ≤ M) (n : ℕ) :
    ‖∑ l : Fin (n + 1), G ((l : ℕ) * (L / ((n : ℝ) + 1))) * (u ((l : ℕ) * (L / ((n : ℝ) + 1)) + L / ((n : ℝ) + 1)) - u ((l : ℕ) * (L / ((n : ℝ) + 1)))) - ∫ θ in (0 : ℝ)..L, G θ * u' θ‖ ≤
      L * K * M * (L / ((n : ℝ) + 1)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hna : ((n + 1 : ℕ) : ℝ) * a = L := by rw [ha]; push_cast; field_simp
  rw [← ha]
  have hGc : Continuous G := (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun x y => by rw [dist_eq_norm, Real.dist_eq]; exact hG x y).continuous
  have hi : ∀ x y, IntervalIntegrable (fun θ => G θ * u' θ) volume x y := fun x y => (hGc.mul hc).intervalIntegrable _ _
  have key : ∀ k : ℕ, ‖G (k * a) * (u (k * a + a) - u (k * a)) - ∫ θ in (k * a)..(((k + 1 : ℕ) : ℝ) * a), G θ * u' θ‖ ≤ K * a * M * a := fun k => by
    have e1 : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [e1, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x) (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hc.intervalIntegrable _ _).const_mul _) (hi _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * a * M) fun θ hθ => ?_).trans (le_of_eq ?_)
    · rw [uIoc_of_le (by linarith)] at hθ
      rw [← sub_mul, norm_mul]
      refine mul_le_mul ((hG _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)) (hM θ) (norm_nonneg _) (by positivity)
      rw [abs_le]
      constructor <;> linarith [hθ.1, hθ.2]
    · rw [add_sub_cancel_left, abs_of_pos ha0]
  have s := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * a) (n := n + 1) (f := fun θ => G θ * u' θ) (μ := volume) fun k _ => hi _ _
  beta_reduce at s
  rw [Nat.cast_zero, zero_mul, hna] at s
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => G (k * a) * (u (k * a + a) - u (k * a))) (n + 1), ← s, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => key k).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination (K * a * M) * hna

/-! ## 5. The test function and the path -/

theorem test_lip {L K : ℝ} (h : Test L) (hb : ∀ x, |(Test.D h).1 x| ≤ K) (x y : ℝ) : |h.1 y - h.1 x| ≤ K * |y - x| :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h.1) (fun x _ => (Test.hasDerivAt h x).hasDerivWithinAt) (fun x _ => hb x) (mem_univ x) (mem_univ y)

/-- The difference quotient of a test function. -/
theorem test_step {L K a : ℝ} (h : Test L) (hb : ∀ x, |(Test.D (Test.D h)).1 x| ≤ K) (ha : 0 < a) (x : ℝ) : |(h.1 (x + a) - h.1 x) / a - (Test.D h).1 x| ≤ K * a := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb 0)
  have h1 := (convex_Icc x (x + a)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => h.1 s - s * (Test.D h).1 x) (f' := fun s => (Test.D h).1 s - (Test.D h).1 x) (C := K * a)
    (fun s _ => ((Test.hasDerivAt h s).sub ((hasDerivAt_id s).mul_const _)).hasDerivWithinAt.congr_deriv (by simp)) (fun s hs => (test_lip (Test.D h) hb x s).trans (mul_le_mul_of_nonneg_left (by
      rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]) hK)) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha] at h1
  rw [show (h.1 (x + a) - h.1 x) / a - (Test.D h).1 x = (h.1 (x + a) - (x + a) * (Test.D h).1 x - (h.1 x - x * (Test.D h).1 x)) / a by field_simp; ring, abs_div, abs_of_pos ha,
    div_le_iff₀ ha]
  exact h1

/-- **Bounds for the path and a neighbourhood of it in `U`**, the same at all times. -/
theorem Path.exists_bounds {L σ τ : ℝ} (hL : 0 < L) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {U : Set ℂ} (ho : IsOpen U) (hU : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U) :
    ∃ R M ρ₀ : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ 0 < ρ₀ ∧ ∀ t ∈ Icc σ τ, ∀ θ, ‖w (t, θ)‖ ≤ R ∧ ‖dθ w (t, θ)‖ ≤ M ∧ ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₀ → z ∈ U := by
  have hKc : IsCompact (Icc σ τ ×ˢ Icc 0 L) := isCompact_Icc.prod isCompact_Icc
  have c1 : ContinuousOn w (Icc σ τ ×ˢ Icc 0 L) := fun r hr => (hw.smooth r hr.1).continuousAt.continuousWithinAt
  have c2 : ContinuousOn (dθ w) (Icc σ τ ×ˢ Icc 0 L) := fun r hr => (contDiffAt_dθ (m := 1) (hw.smooth r hr.1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn c1
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn c2
  obtain ⟨ρ₀, hρ, hsub⟩ := (hKc.image_of_continuousOn c1).exists_cthickening_subset_open ho (by rintro _ ⟨r, hr, rfl⟩; exact hU r.1 hr.1 r.2)
  refine ⟨max R 0, max M 0, ρ₀, le_max_right _ _, le_max_right _ _, hρ, fun t ht θ => ?_⟩
  have hp : Function.Periodic (fun x => (w (t, x), dθ w (t, x))) L := fun x => by
    have s : ∀ θ s, ContDiffAt ℝ 1 w (t, θ + s) := fun θ s => (hw.smooth (t, θ + s) ht).of_le (by norm_num)
    have a := hasDerivAt_dθ (s (x + L) 0)
    have b := hasDerivAt_dθ (s x 0)
    rw [show (fun s => w (t, x + L + s)) = fun s => w (t, x + s) from funext fun s => by rw [show x + L + s = x + s + L by ring]; exact hw.periodic t ht _] at a
    have e := a.unique b
    rw [add_zero, add_zero] at e
    exact Prod.ext (hw.periodic t ht x) e
  obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ hL θ
  have hr : (t, y) ∈ Icc σ τ ×ˢ Icc 0 L := ⟨ht, hy.1, hy.2.le⟩
  have e1 : w (t, θ) = w (t, y) := congrArg Prod.fst e
  have e2 : dθ w (t, θ) = dθ w (t, y) := congrArg Prod.snd e
  rw [e1, e2]
  exact ⟨(hR _ hr).trans (le_max_left _ _), (hM _ hr).trans (le_max_left _ _), fun z hz => hsub (Metric.mem_cthickening_of_dist_le z _ _ _ (mem_image_of_mem w hr) (by rwa [dist_eq_norm]))⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.fderiv_sqd_motion
#print axioms RH.GravityLaw.EinsteinLimit.riemann_le
