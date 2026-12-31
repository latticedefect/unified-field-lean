import Vendor.Whole.Dec30.EinsteinLimit.Dist

/-!
# The force of the classical lattice, and its defect at a Gowdy wave

* `lf z δ = ρ (δ + i δ²/(2 Im (z + δ)))`, `ρ = rho (cosh d(z, z + δ))`: the pull of a neighbour at `z + δ`. `grad_lf`: it is `−½ y` times the gradient `gx + i gy` of `d²`.
* **`lf_near`**: `‖lf z δ − δ − i δ²/(2 Im z)‖ ≤ (4/μ²) ‖δ‖³` for `Im z ≥ μ`, `‖δ‖ ≤ μ/2`.
* `sq_div_near`: `ζ²/Im z` is Lipschitz in `ζ` and `z` for `Im z ≥ μ`, `‖ζ‖ ≤ M`.
* **`defect_le`**: at one point of the lattice, with `N = 1/a` points per length, let `P`, `V`, `A`, `Q`, `S` stand for `Z`, `Z_t`, `Z_tt`, `Z_θ`, `Z_θθ`, related by the Gowdy
  equation, and `D⁺`, `D⁻` for the slopes of `Z` to the two sides. For the errors `e`, `ν`, `d`, `d₋` of the position, the velocity and the two slopes, the force on the lattice
  point `P + e`, minus `A` and minus the linear term `c N (d − d₋)`, is at most `C (‖e‖ + ‖ν‖ + ‖d‖ + ‖d₋‖ + 1/N)`, with an explicit `C` that depends only on the bounds for the
  wave.

Used by name: `rho_lip`, `grad_log` (`Dist.lean`), `rho_one`, `cc`, `one_le_cc` (`RootIILimit/ConeGrad.lean`), `gx`, `gy` (`RootIILimit/ConeClassic.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set UpperHalfPlane RH.GravityLaw.RootIILimit

/-! ## 1. The force of a neighbour -/

/-- The pull at `z` of a neighbour at `z + δ`. -/
def lf (z δ : ℂ) : ℂ := (rho (cc (z, z + δ)) : ℂ) * (δ + Complex.I * δ ^ 2 / (2 * ((z + δ).im : ℂ)))

theorem grad_lf (z w : ℍ) : ((gx z w : ℂ) + Complex.I * (gy z w : ℂ)) * (z.im : ℂ) = -2 * lf z ((w : ℂ) - z) := by
  rw [grad_log, lf, add_sub_cancel, coe_im]
  ring

theorem cc_add (z δ : ℂ) : cc (z, z + δ) = 1 + ‖δ‖ ^ 2 / (2 * z.im * (z + δ).im) := by
  rw [cc, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im]
  congr 2
  ring

theorem im_ge {z δ : ℂ} {μ : ℝ} (hz : μ ≤ z.im) (hδ : ‖δ‖ ≤ μ / 2) : μ / 2 ≤ (z + δ).im := by
  have := (abs_le.1 ((Complex.abs_im_le_norm δ).trans hδ)).1
  rw [Complex.add_im]
  linarith

theorem inv_im_near {z w : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : ε ≤ z.im) (hw : ε ≤ w.im) : ‖((z.im : ℝ) : ℂ)⁻¹ - ((w.im : ℝ) : ℂ)⁻¹‖ ≤ ‖z - w‖ / ε ^ 2 := by
  have p1 := hε.trans_le hz
  have p2 := hε.trans_le hw
  rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show z.im⁻¹ - w.im⁻¹ = -(z - w).im / (z.im * w.im) by rw [Complex.sub_im]; field_simp; ring, abs_div, abs_neg, abs_of_pos (mul_pos p1 p2)]
  have h1 : ε ^ 2 ≤ z.im * w.im := by rw [pow_two]; exact mul_le_mul hz hw hε.le p1.le
  exact div_le_div₀ (norm_nonneg _) (Complex.abs_im_le_norm _) (by positivity) h1

/-- **The force is `δ + i δ²/(2 Im z)` up to the third order.** -/
theorem lf_near {z δ : ℂ} {μ : ℝ} (hμ : 0 < μ) (hz : μ ≤ z.im) (hδ : ‖δ‖ ≤ μ / 2) :
    ‖lf z δ - δ - Complex.I * δ ^ 2 / (2 * (z.im : ℂ))‖ ≤ 4 / μ ^ 2 * ‖δ‖ ^ 3 := by
  have h1 := im_ge hz hδ
  have p1 : 0 < z.im := hμ.trans_le hz
  have p2 : 0 < (z + δ).im := lt_of_lt_of_le (by positivity) h1
  set y' := (z + δ).im with hy'
  have hcc : (1 : ℝ) ≤ cc (z, z + δ) := one_le_cc ⟨p1, p2⟩
  have h2 : |rho (cc (z, z + δ)) - 1| ≤ ‖δ‖ ^ 2 / μ ^ 2 := by
    have h3 := rho_lip hcc le_rfl
    have h0 : 0 ≤ ‖δ‖ ^ 2 / (2 * z.im * y') := by positivity
    have h5 : μ * (μ / 2) ≤ z.im * y' := mul_le_mul hz h1 (by positivity) p1.le
    have h6 : μ ^ 2 ≤ 2 * z.im * y' := by linarith
    rw [rho_one, cc_add, add_sub_cancel_left, abs_of_nonneg h0] at h3
    rw [cc_add]
    exact h3.trans (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hμ 2) h6)
  have h4 : ‖δ + Complex.I * δ ^ 2 / (2 * (y' : ℂ))‖ ≤ 2 * ‖δ‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg p2.le, Complex.norm_ofNat]
    have h5 : ‖δ‖ ^ 2 / (2 * y') ≤ ‖δ‖ := by
      rw [div_le_iff₀ (by positivity), pow_two]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    linarith
  have h6 := inv_im_near (z := z + δ) (w := z) (ε := μ / 2) (by positivity) h1 (by linarith)
  rw [add_sub_cancel_left] at h6
  have e : lf z δ - δ - Complex.I * δ ^ 2 / (2 * (z.im : ℂ)) = ((rho (cc (z, z + δ)) - 1 : ℝ) : ℂ) * (δ + Complex.I * δ ^ 2 / (2 * (y' : ℂ))) +
      Complex.I * δ ^ 2 / 2 * ((y' : ℂ)⁻¹ - ((z.im : ℝ) : ℂ)⁻¹) := by
    rw [lf, ← hy']; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  have h7 := mul_le_mul h2 h4 (norm_nonneg _) (by positivity)
  have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ ‖δ‖ ^ 2 / 2 by positivity)
  refine (add_le_add h7 h8).trans (le_of_eq ?_)
  field_simp
  ring

/-- `ζ²/Im z` near a point. -/
theorem sq_div_near {z z₀ ζ ζ₀ : ℂ} {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) (hz : μ ≤ z.im) (hz₀ : μ ≤ z₀.im) (h₀ : ‖ζ₀‖ ≤ M) (h : ‖ζ‖ ≤ M) :
    ‖ζ ^ 2 / (z.im : ℂ) - ζ₀ ^ 2 / (z₀.im : ℂ)‖ ≤ 2 * M / μ * ‖ζ - ζ₀‖ + M ^ 2 / μ ^ 2 * ‖z - z₀‖ := by
  have e : ζ ^ 2 / (z.im : ℂ) - ζ₀ ^ 2 / (z₀.im : ℂ) = (ζ + ζ₀) * (ζ - ζ₀) * ((z.im : ℝ) : ℂ)⁻¹ + ζ₀ ^ 2 * (((z.im : ℝ) : ℂ)⁻¹ - ((z₀.im : ℝ) : ℂ)⁻¹) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hμ.le.trans hz)]
    have h1 : ‖ζ + ζ₀‖ ≤ 2 * M := (norm_add_le _ _).trans (by linarith)
    have h2 := inv_anti₀ hμ hz
    have h3 : 0 ≤ z.im⁻¹ := inv_nonneg.2 (hμ.le.trans hz)
    calc _ ≤ 2 * M * ‖ζ - ζ₀‖ * μ⁻¹ := by gcongr
      _ = _ := by ring
  · rw [norm_mul, norm_pow]
    have h1 := inv_im_near hμ hz hz₀
    calc _ ≤ M ^ 2 * (‖z - z₀‖ / μ ^ 2) := by gcongr
      _ = _ := by ring

/-! ## 2. The defect -/

/-- The constant of `defect_le`. -/
def defC (μ M c : ℝ) : ℝ := (2 * (M + 2) / μ + (M + 2) ^ 2 / μ ^ 2) * (1 + c) + 2 * c * (M + 1) + 8 * c / μ ^ 2 * (M + 2) ^ 3 + 2 * c * M * (2 * (M + 2) / μ)

/-- The square of a slope, after division by the height, at one side. -/
theorem slope_near {z z₀ D Q d : ℂ} {μ M N : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) (hz : μ ≤ z.im) (hz₀ : μ ≤ z₀.im) (hQ : ‖Q‖ ≤ M) (hD : ‖D - Q‖ ≤ M / N) (hDM : ‖D‖ ≤ M + 1)
    (hd : ‖d‖ ≤ 1) : ‖(D + d) ^ 2 / (z.im : ℂ) - Q ^ 2 / (z₀.im : ℂ)‖ ≤ 2 * (M + 2) / μ * (‖d‖ + M / N) + (M + 2) ^ 2 / μ ^ 2 * ‖z - z₀‖ := by
  have h1 := sq_div_near (ζ := D + d) (ζ₀ := Q) hμ (by linarith : 0 ≤ M + 2) hz hz₀ (by linarith) ((norm_add_le _ _).trans (by linarith))
  have h2 : ‖D + d - Q‖ ≤ ‖d‖ + M / N := by
    rw [show D + d - Q = d + (D - Q) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have h3 : 0 ≤ 2 * (M + 2) / μ := by positivity
  linarith [mul_le_mul_of_nonneg_left h2 h3]

/-- The remainder of the force at one side. -/
theorem side_near {z ζ : ℂ} {μ M N : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) (hN : 1 ≤ N) (hNμ : (M + 2) / N ≤ μ / 2) (hz : μ ≤ z.im) (hζ : ‖ζ‖ ≤ M + 2) :
    ‖(N : ℂ) ^ 2 * lf z (ζ / N) - N * ζ - Complex.I / 2 * (ζ ^ 2 / (z.im : ℂ))‖ ≤ 4 / μ ^ 2 * (M + 2) ^ 3 * (1 / N) := by
  have hN0 : 0 < N := by linarith
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN0.ne'
  have n1 : ‖ζ / (N : ℂ)‖ = ‖ζ‖ / N := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]
  have h1 := lf_near (δ := ζ / N) hμ hz (by rw [n1]; exact (div_le_div_of_nonneg_right hζ hN0.le).trans hNμ)
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hμ.trans_le hz).ne'
  have e : (N : ℂ) ^ 2 * lf z (ζ / N) - N * ζ - Complex.I / 2 * (ζ ^ 2 / (z.im : ℂ)) = (N : ℂ) ^ 2 * (lf z (ζ / N) - ζ / N - Complex.I * (ζ / N) ^ 2 / (2 * (z.im : ℂ))) := by
    field_simp
  rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hN0.le]
  calc _ ≤ N ^ 2 * (4 / μ ^ 2 * (‖ζ‖ / N) ^ 3) := by rw [← n1]; gcongr
    _ ≤ N ^ 2 * (4 / μ ^ 2 * ((M + 2) / N) ^ 3) := by gcongr
    _ = _ := by field_simp

/-- **The lattice force at an approximate point, minus the acceleration of the Gowdy wave and the linear term.** -/
theorem defect_le {P V A Q S Dp Dm e ν d dm : ℂ} {μ M N c : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) (hN : 1 ≤ N) (hNμ : (M + 2) / N ≤ μ / 2) (hc : 0 ≤ c)
    (hP : μ ≤ P.im) (hPe : μ ≤ (P + e).im) (hV : ‖V‖ ≤ M) (hQ : ‖Q‖ ≤ M) (hDp : ‖Dp - Q‖ ≤ M / N) (hDm : ‖Dm - Q‖ ≤ M / N) (hDpM : ‖Dp‖ ≤ M + 1) (hDmM : ‖Dm‖ ≤ M + 1)
    (hS : ‖(N : ℂ) * (Dp - Dm) - S‖ ≤ 2 * M / N) (hA : A = c * S - Complex.I / (P.im : ℂ) * (V ^ 2 - c * Q ^ 2)) (hν : ‖ν‖ ≤ 1) (hd : ‖d‖ ≤ 1) (hdm : ‖dm‖ ≤ 1) :
    ‖-(Complex.I / ((P + e).im : ℂ)) * (V + ν) ^ 2 + c * (N : ℂ) ^ 2 * (lf (P + e) ((Dp + d) / N) + lf (P + e) (-(Dm + dm) / N)) - A - c * N * (d - dm)‖ ≤
      defC μ M c * (‖e‖ + ‖ν‖ + ‖d‖ + ‖dm‖ + 1 / N) := by
  have hN0 : 0 < N := by linarith
  have s1 := side_near (ζ := Dp + d) hμ hM hN hNμ hPe ((norm_add_le _ _).trans (by linarith))
  have s2 := side_near (ζ := -(Dm + dm)) hμ hM hN hNμ hPe (by rw [norm_neg]; exact (norm_add_le _ _).trans (by linarith))
  have t1 := slope_near (d := d) hμ hM hPe hP hQ hDp hDpM hd
  have t2 := slope_near (d := dm) hμ hM hPe hP hQ hDm hDmM hdm
  have v1 := sq_div_near (ζ := V + ν) (ζ₀ := V) hμ (by linarith : 0 ≤ M + 2) hPe hP (by linarith) ((norm_add_le _ _).trans (by linarith))
  rw [add_sub_cancel_left, add_sub_cancel_left] at v1
  rw [add_sub_cancel_left] at t1 t2
  set y : ℂ := ((P + e).im : ℂ) with hy
  set Y : ℂ := (P.im : ℂ) with hY
  set r1 := (N : ℂ) ^ 2 * lf (P + e) ((Dp + d) / N) - N * (Dp + d) - Complex.I / 2 * ((Dp + d) ^ 2 / y) with hr1
  set r2 := (N : ℂ) ^ 2 * lf (P + e) (-(Dm + dm) / N) - N * -(Dm + dm) - Complex.I / 2 * ((-(Dm + dm)) ^ 2 / y) with hr2
  set q1 := (Dp + d) ^ 2 / y - Q ^ 2 / Y with hq1
  set q2 := (Dm + dm) ^ 2 / y - Q ^ 2 / Y with hq2
  set w1 := (V + ν) ^ 2 / y - V ^ 2 / Y with hw1
  have key : -(Complex.I / y) * (V + ν) ^ 2 + c * (N : ℂ) ^ 2 * (lf (P + e) ((Dp + d) / N) + lf (P + e) (-(Dm + dm) / N)) - A - c * N * (d - dm) =
      -Complex.I * w1 + c * ((N : ℂ) * (Dp - Dm) - S) + c * (r1 + r2) + c * (Complex.I / 2 * (q1 + q2)) := by
    rw [hA, hr1, hr2, hq1, hq2, hw1]
    ring
  rw [key]
  have nc : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc]
  have b1 : ‖-Complex.I * w1‖ = ‖w1‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have b2 : ‖(c : ℂ) * ((N : ℂ) * (Dp - Dm) - S)‖ ≤ c * (2 * M / N) := by rw [norm_mul, nc]; gcongr
  have b3 : ‖(c : ℂ) * (r1 + r2)‖ ≤ c * (4 / μ ^ 2 * (M + 2) ^ 3 * (1 / N) + 4 / μ ^ 2 * (M + 2) ^ 3 * (1 / N)) := by
    rw [norm_mul, nc]; exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add s1 s2)) hc
  have b4 : ‖(c : ℂ) * (Complex.I / 2 * (q1 + q2))‖ ≤ c * (1 / 2 * (‖q1‖ + ‖q2‖)) := by
    rw [norm_mul, nc, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)) hc
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1.le b2)) b3)) b4).trans ?_)
  have b5 := mul_le_mul_of_nonneg_left (add_le_add t1 t2) (show 0 ≤ c * (1 / 2) by positivity)
  set α := 2 * (M + 2) / μ with hα
  set β := (M + 2) ^ 2 / μ ^ 2 with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hγ0 : 0 ≤ 8 * c / μ ^ 2 * (M + 2) ^ 3 := by positivity
  have n0 := norm_nonneg e
  have n1 := norm_nonneg ν
  have n2 := norm_nonneg d
  have n3 := norm_nonneg dm
  have n4 : 0 ≤ 1 / N := by positivity
  set γ := 8 * c / μ ^ 2 * (M + 2) ^ 3 with hγ
  have e1 : c * (4 / μ ^ 2 * (M + 2) ^ 3 * (1 / N) + 4 / μ ^ 2 * (M + 2) ^ 3 * (1 / N)) = γ * (1 / N) := by rw [hγ]; ring
  have e2 : c * (2 * M / N) = 2 * c * M * (1 / N) := by ring
  have e3 : M / N = M * (1 / N) := by ring
  rw [e1, e2]
  rw [e3] at b5
  rw [defC, ← hα, ← hβ, ← hγ]
  set h := 1 / N with hh
  have m1 : 0 ≤ c * α := by positivity
  have m2 : 0 ≤ c * β := by positivity
  have m3 : 0 ≤ c * M := by positivity
  have m4 : 0 ≤ c * M * α := by positivity
  -- the difference of the two sides is a sum of products of nonnegative numbers
  have big : 0 ≤ (α * (‖e‖ + ‖d‖ + ‖dm‖ + h) + β * (‖ν‖ + ‖d‖ + ‖dm‖ + h) + c * α * (‖e‖ + ‖ν‖ + ‖d‖ / 2 + ‖dm‖ / 2 + h) + c * β * (‖ν‖ + ‖d‖ + ‖dm‖ + h) +
      2 * c * M * (‖e‖ + ‖ν‖ + ‖d‖ + ‖dm‖) + 2 * c * (‖e‖ + ‖ν‖ + ‖d‖ + ‖dm‖ + h) + γ * (‖e‖ + ‖ν‖ + ‖d‖ + ‖dm‖) + 2 * (c * M * α) *
      (‖e‖ + ‖ν‖ + ‖d‖ + ‖dm‖) + c * M * α * h) := by positivity
  linarith

end RH.GravityLaw.EinsteinLimit
