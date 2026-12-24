import Vendor.Whole.Dec22.HartnollAdelic.WaveCount

/-!
# Point-pair kernels with any smooth profile

`Prof` is a smooth `k : ℝ → ℝ` with `k(u) = 0` for `u ≥ 1/100`; `Phi k (z, w) = k(uu z w)`, with
`uu z w = |z − w|²/(Im z · Im w)`.

* `D k`: the profile `(u² + 4u) k″ + (2u + 4) k′`, which is `−b2` when `k = hb`.
* `good_Phi`: `Phi k` is a smooth kernel of local compact support.
* `lapE_Phi`: `y² (∂²/∂x² + ∂²/∂y²)` of `Phi k (·, w)` is `D k (uu z w)`.
* `px_Phi_le`, `py_Phi_le`: the bounds on its gradient.

On the proof path: `RH.BilliardBound` works with the one profile `hb`. Completeness of the waves needs a family of
profiles that shrinks to the identity, so its kernel calculus is stated here for every profile; used in
`RH.GravityLaw.WaveBasis.Kop`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveBasis

open MeasureTheory Set UpperHalfPlane Topology Filter RH.BilliardBound

open scoped ContDiff

/-- A smooth cut-off profile: smooth on `ℝ`, zero from `1/100` on. -/
structure Prof where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  cut : Cut f

/-- The profile of the Laplacian of a point-pair kernel: `(u² + 4u) k″ + (2u + 4) k′`. -/
noncomputable def D (k : Prof) : Prof where
  f := fun u => (u ^ 2 + 4 * u) * deriv (deriv k.f) u + (2 * u + 4) * deriv k.f u
  smooth := by
    obtain ⟨h1, h2⟩ := cut_deriv k.smooth k.cut
    obtain ⟨h3, h4⟩ := cut_deriv h1 h2
    fun_prop
  cut := by
    obtain ⟨h1, h2⟩ := cut_deriv k.smooth k.cut
    obtain ⟨h3, h4⟩ := cut_deriv h1 h2
    refine ⟨?_, fun u hu => by simp [h2.2 u hu, h4.2 u hu]⟩
    have := h2.1
    have := h4.1
    fun_prop

/-- The profile of the gradient, `|k′(u)| √(u² + 4u)`. -/
noncomputable def b1 (k : Prof) (u : ℝ) : ℝ := |deriv k.f u| * √(u ^ 2 + 4 * u)

theorem b1_cut (k : Prof) : Cut (b1 k) := by
  obtain ⟨h1, h2⟩ := cut_deriv k.smooth k.cut
  refine ⟨?_, fun u hu => by rw [b1, h2.2 u hu]; simp⟩
  unfold b1
  have := h2.1
  fun_prop

/-- The point-pair kernel `k(uu z w)`. -/
noncomputable def Phi (k : Prof) (p : ℂ × ℂ) : ℂ := ((k.f (uu p.1 p.2) : ℝ) : ℂ)

variable (k : Prof)

theorem Phi_symm (z w : ℂ) : Phi k (z, w) = Phi k (w, z) := by simp only [Phi, uu_symm z w]

theorem good_Phi : Good (Phi k) := by
  refine ⟨?_, fun z₀ hz₀ => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (k.smooth.comp_contDiffOn uu_contDiffOn)
  · let ζ : ℍ := ⟨z₀, hz₀⟩
    refine ⟨UpperHalfPlane.coe '' Metric.ball ζ 1, ?_, Metric.closedBall ζ 2, isCompact_closedBall _ _, ?_⟩
    · exact (isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨ζ, Metric.mem_ball_self one_pos, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ w hw
      simp only [Phi]
      rw [kernel_support k.cut hz hw, Complex.ofReal_zero]

theorem continuous_Phi : Continuous fun p : ℍ × ℍ => Phi k (p.1, p.2) :=
  Complex.continuous_ofReal.comp (k.cut.1.comp continuous_uu)

theorem hb_deriv (u : ℝ) : HasDerivAt k.f (deriv k.f u) u :=
  (k.smooth.differentiable (by simp) u).hasDerivAt

theorem hb_deriv2 (u : ℝ) : HasDerivAt (deriv k.f) (deriv (deriv k.f) u) u :=
  ((contDiff_infty_iff_deriv.1 k.smooth).2.differentiable (by simp) u).hasDerivAt

theorem px_Phi (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    px (fun z => Phi k (z, w)) p =
      ((deriv k.f (uu (p.1 + p.2 * Complex.I) w) * (2 * (p.1 - w.re) / (p.2 * w.im)) : ℝ) : ℂ) :=
  ((hb_deriv k _).comp p.1 (uu_dx w hp p.1)).ofReal_comp.deriv

theorem py_Phi (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    py (fun z => Phi k (z, w)) p =
      ((deriv k.f (uu (p.1 + p.2 * Complex.I) w) *
        ((p.2 ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (p.2 ^ 2 * w.im)) : ℝ) : ℂ) :=
  ((hb_deriv k _).comp p.2 (uu_dy w hp p.1)).ofReal_comp.deriv

theorem pxx_Phi (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pxx (fun z => Phi k (z, w)) p =
      ((deriv (deriv k.f) (uu (p.1 + p.2 * Complex.I) w) * (2 * (p.1 - w.re) / (p.2 * w.im)) ^ 2 +
        deriv k.f (uu (p.1 + p.2 * Complex.I) w) * (2 / (p.2 * w.im)) : ℝ) : ℂ) := by
  have e : (fun x : ℝ => px (fun z => Phi k (z, w)) (x, p.2)) = fun x : ℝ =>
      ((deriv k.f (uu (x + p.2 * Complex.I) w) * (2 * (x - w.re) / (p.2 * w.im)) : ℝ) : ℂ) :=
    funext fun x => px_Phi k w (p := (x, p.2)) hp
  unfold pxx
  rw [e]
  have h1 := (hb_deriv2 k _).comp p.1 (uu_dx w hp p.1)
  have h2 : HasDerivAt (fun x : ℝ => 2 * (x - w.re) / (p.2 * w.im)) (2 / (p.2 * w.im)) p.1 := by
    have := (((hasDerivAt_id p.1).sub_const w.re).const_mul 2).div_const (p.2 * w.im)
    simpa using this
  refine ((h1.mul h2).congr_deriv ?_).ofReal_comp.deriv
  simp only [Function.comp_apply]
  ring

theorem pyy_Phi (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pyy (fun z => Phi k (z, w)) p =
      ((deriv (deriv k.f) (uu (p.1 + p.2 * Complex.I) w) *
          ((p.2 ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (p.2 ^ 2 * w.im)) ^ 2 +
        deriv k.f (uu (p.1 + p.2 * Complex.I) w) *
          (2 * ((p.1 - w.re) ^ 2 + w.im ^ 2) / (p.2 ^ 3 * w.im)) : ℝ) : ℂ) := by
  have e : (fun y : ℝ => py (fun z => Phi k (z, w)) (p.1, y)) =ᶠ[𝓝 p.2] fun y : ℝ =>
      ((deriv k.f (uu (p.1 + y * Complex.I) w) *
        ((y ^ 2 - (p.1 - w.re) ^ 2 - w.im ^ 2) / (y ^ 2 * w.im)) : ℝ) : ℂ) := by
    filter_upwards [lt_mem_nhds hp] with y hy using py_Phi k w (p := (p.1, y)) hy
  unfold pyy
  rw [e.deriv_eq]
  have h1 := (hb_deriv2 k _).comp p.2 (uu_dy w hp p.1)
  refine ((h1.mul (uu_dyy w hp p.1)).congr_deriv ?_).ofReal_comp.deriv
  simp only [Function.comp_apply]
  ring

/-- **The Laplacian of the kernel is a point-pair kernel.** -/
theorem lapE_Phi (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    (p.2 : ℂ) ^ 2 * lapE (fun z => Phi k (z, w)) p = (((D k).f (uu (p.1 + p.2 * Complex.I) w) : ℝ) : ℂ) := by
  rw [lapE, pxx_Phi k w hp, pyy_Phi k w hp]
  simp only [D]
  have hwp := w.im_pos
  norm_cast
  set A := deriv (deriv k.f) (uu (p.1 + p.2 * Complex.I) w)
  set B := deriv k.f (uu (p.1 + p.2 * Complex.I) w)
  rw [uu_xy]
  field_simp
  ring

/-- `y |∂Phi/∂x| ≤ b1(uu z w)`. -/
theorem px_Phi_le (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    p.2 * ‖px (fun z => Phi k (z, w)) p‖ ≤ b1 k (uu (p.1 + p.2 * Complex.I) w) := by
  rw [px_Phi k w hp, Complex.norm_real, Real.norm_eq_abs, abs_mul, b1]
  have := mul_le_mul_of_nonneg_left (sq_px w hp) (abs_nonneg (deriv k.f (uu (p.1 + p.2 * Complex.I) w)))
  rw [abs_mul, abs_of_pos hp] at this
  linarith

/-- `y |∂Phi/∂y| ≤ b1(uu z w)`. -/
theorem py_Phi_le (w : ℍ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    p.2 * ‖py (fun z => Phi k (z, w)) p‖ ≤ b1 k (uu (p.1 + p.2 * Complex.I) w) := by
  rw [py_Phi k w hp, Complex.norm_real, Real.norm_eq_abs, abs_mul, b1]
  have := mul_le_mul_of_nonneg_left (sq_py w hp) (abs_nonneg (deriv k.f (uu (p.1 + p.2 * Complex.I) w)))
  rw [abs_mul, abs_of_pos hp] at this
  linarith

end RH.GravityLaw.WaveBasis
