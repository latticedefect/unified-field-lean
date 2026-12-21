import Vendor.Whole.Dec21.BilliardBound.Kernel
import Vendor.Whole.Dec21.BilliardBound.Smoothing

/-!
# The derivatives of the point-pair kernel

`Phi0 (z, w) = hb(uu z w)`.

* `good_Phi0`: it is a smooth kernel of local compact support.
* `lapE_Phi0`, `lapE_Phi0'`: `−y²(∂²/∂x² + ∂²/∂y²)` of it, in either variable, is `b2(uu z w)`, a function of the point pair.
* `px_Phi0_le`, `py_Phi0_le`: `y |∂Phi0/∂x|` and `y |∂Phi0/∂y|` are at most `b1(uu z w)`.

On the proof path: the Laplacian commutes with the operator of this kernel, and the operator has finite energy; used in
`RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Topology Filter

open scoped ContDiff

/-- The smoothing kernel `hb(uu z w)`. -/
noncomputable def Phi0 (p : ℂ × ℂ) : ℂ := ((hb (uu p.1 p.2) : ℝ) : ℂ)

theorem Phi0_symm (z w : ℂ) : Phi0 (z, w) = Phi0 (w, z) := by simp only [Phi0, uu_symm z w]

theorem uu_contDiffOn : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => uu p.1 p.2) (upper ×ˢ upper) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => Complex.normSq (p.1 - p.2) := by
    simp only [Complex.normSq_apply]
    have a := hre.comp (contDiff_fst.sub contDiff_snd : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 - p.2)
    have b := him.comp (contDiff_fst.sub contDiff_snd : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 - p.2)
    exact (a.mul a).add (b.mul b)
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im * p.2.im := (him.comp contDiff_fst).mul (him.comp contDiff_snd)
  exact h1.contDiffOn.div h2.contDiffOn fun p hp => (mul_pos hp.1 hp.2).ne'

theorem good_Phi0 : Good Phi0 := by
  refine ⟨?_, fun z₀ hz₀ => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hb_contDiff.comp_contDiffOn uu_contDiffOn)
  · let ζ : ℍ := ⟨z₀, hz₀⟩
    refine ⟨UpperHalfPlane.coe '' Metric.ball ζ 1, ?_, Metric.closedBall ζ 2, isCompact_closedBall _ _, ?_⟩
    · exact (isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨ζ, Metric.mem_ball_self one_pos, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ w hw
      simp only [Phi0]
      rw [kernel_support hb_cut hz hw, Complex.ofReal_zero]

section

variable {a b : ℝ}

theorem uu_xy (x y : ℝ) (w : ℍ) :
    uu (x + y * Complex.I) w = ((x - w.re) ^ 2 + (y - w.im) ^ 2) / (y * w.im) := by
  unfold uu
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im,
    zero_add, coe_re, coe_im]
  ring

theorem uu_dx (w : ℍ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun x : ℝ => uu (x + y * Complex.I) w) (2 * (x - w.re) / (y * w.im)) x := by
  simp only [uu_xy]
  have h := ((((hasDerivAt_id x).sub_const w.re).pow 2).add_const ((y - w.im) ^ 2)).div_const (y * w.im)
  refine h.congr_deriv ?_
  simp

theorem uu_dy (w : ℍ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun y : ℝ => uu (x + y * Complex.I) w)
      ((y ^ 2 - (x - w.re) ^ 2 - w.im ^ 2) / (y ^ 2 * w.im)) y := by
  simp only [uu_xy]
  have hwp := w.im_pos
  have h := (((((hasDerivAt_id y).sub_const w.im).pow 2).const_add ((x - w.re) ^ 2))).div
    ((hasDerivAt_id y).mul_const w.im) (mul_pos hy hwp).ne'
  refine h.congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, one_mul, Pi.pow_apply]
  field_simp
  ring

theorem uu_dyy (w : ℍ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y ^ 2 - (x - w.re) ^ 2 - w.im ^ 2) / (y ^ 2 * w.im))
      (2 * ((x - w.re) ^ 2 + w.im ^ 2) / (y ^ 3 * w.im)) y := by
  have hwp := w.im_pos
  have h := (((hasDerivAt_pow 2 y).sub_const ((x - w.re) ^ 2)).sub_const (w.im ^ 2)).div
    ((hasDerivAt_pow 2 y).mul_const w.im) (by positivity)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

theorem hb_deriv (u : ℝ) : HasDerivAt hb (deriv hb u) u :=
  (hb_contDiff.differentiable (by simp) u).hasDerivAt

theorem hb_deriv2 (u : ℝ) : HasDerivAt (deriv hb) (deriv (deriv hb) u) u :=
  ((contDiff_infty_iff_deriv.1 hb_contDiff).2.differentiable (by simp) u).hasDerivAt

theorem px_Phi0 (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    px (fun z => Phi0 (z, w)) p =
      ((deriv hb (uu (p.1 + p.2 * Complex.I) w) * (2 * (p.1 - w.re) / (p.2 * w.im)) : ℝ) : ℂ) :=
  ((hb_deriv _).comp p.1 (uu_dx w hp p.1)).ofReal_comp.deriv

theorem py_Phi0 (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    py (fun z => Phi0 (z, w)) p =
      ((deriv hb (uu (p.1 + p.2 * Complex.I) w) *
        ((p.2 ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (p.2 ^ 2 * w.im)) : ℝ) : ℂ) :=
  ((hb_deriv _).comp p.2 (uu_dy w hp p.1)).ofReal_comp.deriv

theorem pxx_Phi0 (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pxx (fun z => Phi0 (z, w)) p =
      ((deriv (deriv hb) (uu (p.1 + p.2 * Complex.I) w) * (2 * (p.1 - w.re) / (p.2 * w.im)) ^ 2 +
        deriv hb (uu (p.1 + p.2 * Complex.I) w) * (2 / (p.2 * w.im)) : ℝ) : ℂ) := by
  have e : (fun x : ℝ => px (fun z => Phi0 (z, w)) (x, p.2)) = fun x : ℝ =>
      ((deriv hb (uu (x + p.2 * Complex.I) w) * (2 * (x - w.re) / (p.2 * w.im)) : ℝ) : ℂ) :=
    funext fun x => px_Phi0 w (p := (x, p.2)) hp
  unfold pxx
  rw [e]
  have h1 := (hb_deriv2 _).comp p.1 (uu_dx w hp p.1)
  have h2 : HasDerivAt (fun x : ℝ => 2 * (x - w.re) / (p.2 * w.im)) (2 / (p.2 * w.im)) p.1 := by
    have := (((hasDerivAt_id p.1).sub_const w.re).const_mul 2).div_const (p.2 * w.im)
    simpa using this
  refine ((h1.mul h2).congr_deriv ?_).ofReal_comp.deriv
  simp only [Function.comp_apply]
  ring

theorem pyy_Phi0 (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pyy (fun z => Phi0 (z, w)) p =
      ((deriv (deriv hb) (uu (p.1 + p.2 * Complex.I) w) *
          ((p.2 ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (p.2 ^ 2 * w.im)) ^ 2 +
        deriv hb (uu (p.1 + p.2 * Complex.I) w) *
          (2 * ((p.1 - w.re) ^ 2 + w.im ^ 2) / (p.2 ^ 3 * w.im)) : ℝ) : ℂ) := by
  have e : (fun y : ℝ => py (fun z => Phi0 (z, w)) (p.1, y)) =ᶠ[𝓝 p.2] fun y : ℝ =>
      ((deriv hb (uu (p.1 + y * Complex.I) w) *
        ((y ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (y ^ 2 * w.im)) : ℝ) : ℂ) := by
    filter_upwards [lt_mem_nhds hp] with y hy using py_Phi0 w (p := (p.1, y)) hy
  unfold pyy
  rw [e.deriv_eq]
  have h1 := (hb_deriv2 _).comp p.2 (uu_dy w hp p.1)
  refine ((h1.mul (uu_dyy w hp p.1)).congr_deriv ?_).ofReal_comp.deriv
  simp only [Function.comp_apply]
  ring

/-- **The Laplacian of the kernel is a point-pair kernel.** -/
theorem lapE_Phi0 (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    (p.2 : ℂ) ^ 2 * lapE (fun z => Phi0 (z, w)) p = -((b2 (uu (p.1 + p.2 * Complex.I) w) : ℝ) : ℂ) := by
  rw [lapE, pxx_Phi0 w hp, pyy_Phi0 w hp, b2]
  have hwp := w.im_pos
  norm_cast
  set A := deriv (deriv hb) (uu (p.1 + p.2 * Complex.I) w)
  set B := deriv hb (uu (p.1 + p.2 * Complex.I) w)
  rw [uu_xy]
  field_simp
  ring

theorem sq_px (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    |p.2 * (2 * (p.1 - w.re) / (p.2 * w.im))| ≤
      √(uu (p.1 + p.2 * Complex.I) w ^ 2 + 4 * uu (p.1 + p.2 * Complex.I) w) := by
  have hwp := w.im_pos
  apply Real.abs_le_sqrt
  have e : uu (p.1 + p.2 * Complex.I) w ^ 2 + 4 * uu (p.1 + p.2 * Complex.I) w =
      (p.2 * (2 * (p.1 - w.re) / (p.2 * w.im))) ^ 2 +
        (p.2 * ((p.2 ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (p.2 ^ 2 * w.im))) ^ 2 := by
    rw [uu_xy]; field_simp; ring
  rw [e]
  linarith [sq_nonneg (p.2 * ((p.2 ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (p.2 ^ 2 * w.im)))]

theorem sq_py (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    |p.2 * ((p.2 ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (p.2 ^ 2 * w.im))| ≤
      √(uu (p.1 + p.2 * Complex.I) w ^ 2 + 4 * uu (p.1 + p.2 * Complex.I) w) := by
  have hwp := w.im_pos
  apply Real.abs_le_sqrt
  have e : uu (p.1 + p.2 * Complex.I) w ^ 2 + 4 * uu (p.1 + p.2 * Complex.I) w =
      (p.2 * (2 * (p.1 - w.re) / (p.2 * w.im))) ^ 2 +
        (p.2 * ((p.2 ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (p.2 ^ 2 * w.im))) ^ 2 := by
    rw [uu_xy]; field_simp; ring
  rw [e]
  linarith [sq_nonneg (p.2 * (2 * (p.1 - w.re) / (p.2 * w.im)))]

/-- `y |∂Phi0/∂x| ≤ b1(uu z w)`. -/
theorem px_Phi0_le (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    p.2 * ‖px (fun z => Phi0 (z, w)) p‖ ≤ b1 (uu (p.1 + p.2 * Complex.I) w) := by
  rw [px_Phi0 w hp, Complex.norm_real, Real.norm_eq_abs, abs_mul, b1]
  have := mul_le_mul_of_nonneg_left (sq_px w hp) (abs_nonneg (deriv hb (uu (p.1 + p.2 * Complex.I) w)))
  rw [abs_mul, abs_of_pos hp] at this
  linarith

/-- `y |∂Phi0/∂y| ≤ b1(uu z w)`. -/
theorem py_Phi0_le (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    p.2 * ‖py (fun z => Phi0 (z, w)) p‖ ≤ b1 (uu (p.1 + p.2 * Complex.I) w) := by
  rw [py_Phi0 w hp, Complex.norm_real, Real.norm_eq_abs, abs_mul, b1]
  have := mul_le_mul_of_nonneg_left (sq_py w hp) (abs_nonneg (deriv hb (uu (p.1 + p.2 * Complex.I) w)))
  rw [abs_mul, abs_of_pos hp] at this
  linarith

end

end RH.BilliardBound
