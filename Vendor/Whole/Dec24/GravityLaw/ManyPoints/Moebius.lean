import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Geometry

/-!
# The hyperbolic Laplacian commutes with isometries

* `hypLap_comp`: for `ψ` of class `C²` on the upper half plane and `f` holomorphic from it to itself, with
  `Im f(z) = Im z · |f′(z)|`, `−y²Δ(ψ ∘ f) = (−y²Δψ) ∘ f`.
* `hypLap_neg_conj`: the same for `z ↦ −z̄`.
* `lap1 φ`: the hyperbolic Laplacian of a function on `ℍ`; `lap1_GL`, `lap1_W`: it commutes with the matrices of positive
  determinant and with the reflection group `W` of the table.

On the proof path: the symmetries of the Hamiltonian of `N` coupled points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ComplexConjugate MatrixGroups

/-! ## 1. Composition with a holomorphic map -/

theorem hypLap_congr {F G : ℂ → ℂ} (h : EqOn F G upper) (z : ℍ) :
    RH.Paths.Scattering.hypLap F z = RH.Paths.Scattering.hypLap G z := by
  have hy := z.im_pos
  have ex : ∀ {y : ℝ}, 0 < y → ∀ x : ℝ, F (x + y * Complex.I) = G (x + y * Complex.I) := fun hy x => h (mem_upper hy)
  have e1 : (fun x : ℝ => F (x + ((z : ℂ).im : ℂ) * Complex.I)) = fun x : ℝ => G (x + ((z : ℂ).im : ℂ) * Complex.I) :=
    funext (ex hy)
  have e2 : (fun y : ℝ => F (((z : ℂ).re : ℂ) + y * Complex.I)) =ᶠ[𝓝 (z : ℂ).im]
      fun y : ℝ => G (((z : ℂ).re : ℂ) + y * Complex.I) := by
    filter_upwards [lt_mem_nhds hy] with y hy
    exact ex hy _
  unfold RH.Paths.Scattering.hypLap
  rw [e1, e2.deriv.deriv_eq]

section comp

variable {ψ f : ℂ → ℂ} (hψ : ContDiffOn ℝ 2 ψ upper) (hf : DifferentiableOn ℂ f upper) (hm : MapsTo f upper upper)
include hψ hf hm

/-- The first derivative of `ψ ∘ f` in the direction `v`. -/
theorem fderiv_comp_hol {z : ℂ} (hz : z ∈ upper) (v : ℂ) :
    fderiv ℝ (fun w => ψ (f w)) z v = fderiv ℝ ψ (f z) (deriv f z * v) := by
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ (f z)) (f z) :=
    ((hψ.differentiableOn two_ne_zero).differentiableAt (isOpen_upper.mem_nhds (hm hz))).hasFDerivAt
  have h2 : HasFDerivAt f ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) z :=
    (hf.differentiableAt (isOpen_upper.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [show (fun w => ψ (f w)) = ψ ∘ f from rfl, (h1.comp z h2).fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  simp [mul_comm]

/-- The derivative of `w ↦ dψ(f w)(f′(w) v)` in the direction `v`, for `v` a complex number. -/
theorem second_comp {z : ℂ} (hz : z ∈ upper) (v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ ψ (f w) (deriv f w * v)) z v =
      fderiv ℝ (fderiv ℝ ψ) (f z) (deriv f z * v) (deriv f z * v) + fderiv ℝ ψ (f z) (deriv (deriv f) z * v * v) := by
  have h1 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) (f z)) (f z) :=
    (((hψ.fderiv_of_isOpen isOpen_upper (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_upper.mem_nhds (hm hz))).hasFDerivAt
  have h2 : HasFDerivAt f ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) z :=
    (hf.differentiableAt (isOpen_upper.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h3 : HasFDerivAt (fun w => deriv f w * v)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv f) z * v)).restrictScalars ℝ) z :=
    (((hf.deriv isOpen_upper).differentiableAt (isOpen_upper.mem_nhds hz)).hasDerivAt.mul_const
      v).hasFDerivAt.restrictScalars ℝ
  have h4 := (h1.comp z h2).clm_apply h3
  have h5 : HasFDerivAt (fun w => fderiv ℝ ψ (f w) (deriv f w * v)) _ z := h4
  rw [h5.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [add_comm]
  congr 1
  · rw [mul_comm v]
  · congr 1; ring

theorem comp_c2 : ContDiffOn ℝ 2 (fun w => ψ (f w)) upper :=
  hψ.comp ((hf.contDiffOn isOpen_upper).restrict_scalars ℝ) hm

end comp

/-- The second derivatives along the axes as values of the second derivative. -/
theorem pxx_eq_second {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 2 ψ upper) (z : ℍ) :
    pxx ψ (z.re, z.im) = fderiv ℝ (fun w => fderiv ℝ ψ w 1) z 1 := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  have e : (fun x : ℝ => px ψ (x, z.im)) = fun x : ℝ => (fun w => fderiv ℝ ψ w 1) (x + z.im * Complex.I) :=
    funext fun x => px_eq h1 (p := (x, z.im)) z.im_pos
  have h2 := px_eq (contDiffOn_fderiv h 1) (p := (z.re, z.im)) z.im_pos
  simp only [coe_xy] at h2
  rw [← h2]
  show deriv (fun x : ℝ => px ψ (x, z.im)) z.re = _
  rw [e]
  rfl

theorem pyy_eq_second {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 2 ψ upper) (z : ℍ) :
    pyy ψ (z.re, z.im) = fderiv ℝ (fun w => fderiv ℝ ψ w Complex.I) z Complex.I := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  have e : (fun y : ℝ => py ψ (z.re, y)) =ᶠ[𝓝 z.im]
      fun y : ℝ => (fun w => fderiv ℝ ψ w Complex.I) (z.re + y * Complex.I) := by
    filter_upwards [lt_mem_nhds z.im_pos] with t ht
    exact py_eq h1 (p := (z.re, t)) ht
  have h2 := py_eq (contDiffOn_fderiv h Complex.I) (p := (z.re, z.im)) z.im_pos
  simp only [coe_xy] at h2
  rw [← h2]
  exact e.deriv_eq

/-- `ψ_xx + ψ_yy` in terms of the second derivative as a bilinear form. -/
theorem lap_eq_second {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 2 ψ upper) (z : ℍ) :
    pxx ψ (z.re, z.im) + pyy ψ (z.re, z.im) = fderiv ℝ (fderiv ℝ ψ) z 1 1 +
      fderiv ℝ (fderiv ℝ ψ) z Complex.I Complex.I := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    ((h.fderiv_of_isOpen isOpen_upper (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_upper.mem_nhds z.im_pos)
  rw [pxx_eq_second h, pyy_eq_second h, fderiv_clm_apply hd (by fun_prop), fderiv_clm_apply hd (by fun_prop)]
  simp

/-- **The hyperbolic Laplacian commutes with a holomorphic map of the upper half plane that preserves the hyperbolic
length**, `Im f(z) = Im z · |f′(z)|`. -/
theorem hypLap_comp {ψ f : ℂ → ℂ} (hψ : ContDiffOn ℝ 2 ψ upper) (hf : DifferentiableOn ℂ f upper)
    (hm : MapsTo f upper upper) (z w : ℍ) (hw : (w : ℂ) = f z) (him : w.im = z.im * ‖deriv f z‖) :
    RH.Paths.Scattering.hypLap (fun u => ψ (f u)) z = RH.Paths.Scattering.hypLap ψ w := by
  have hc := comp_c2 hψ hf hm
  have key : ∀ v : ℂ, fderiv ℝ (fun u => fderiv ℝ (fun u => ψ (f u)) u v) z v =
      fderiv ℝ (fderiv ℝ ψ) (f z) (deriv f z * v) (deriv f z * v) +
        fderiv ℝ ψ (f z) (deriv (deriv f) z * v * v) := fun v => by
    rw [← second_comp hψ hf hm z.im_pos v]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_upper.mem_nhds (show (z : ℂ) ∈ upper from z.im_pos)] with u hu
    exact fderiv_comp_hol hψ hf hm hu v
  have h1 : pxx (fun u => ψ (f u)) (z.re, z.im) + pyy (fun u => ψ (f u)) (z.re, z.im) =
      (‖deriv f z‖ ^ 2 : ℝ) * (pxx ψ (w.re, w.im) + pyy ψ (w.re, w.im)) := by
    rw [pxx_eq_second hc, pyy_eq_second hc, key, key, lap_eq_second hψ w, hw]
    set A := fderiv ℝ (fderiv ℝ ψ) (f z) with hA
    set d := deriv f z with hd
    have e1 : d * 1 = d.re • (1 : ℂ) + d.im • Complex.I := by
      rw [mul_one, Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    have e2 : d * Complex.I = d.re • Complex.I - d.im • (1 : ℂ) := by
      rw [Complex.real_smul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im d]
      linear_combination (d.im : ℂ) * Complex.I_mul_I
    have e3 : deriv (deriv f) z * Complex.I * Complex.I = -(deriv (deriv f) z * 1 * 1) := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    rw [e1, e2, e3, map_neg]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.real_smul]
    push_cast
    ring
  have h2 := hypLap_eq (fun u => ψ (f u)) (z.re, z.im)
  have h3 := hypLap_eq ψ (w.re, w.im)
  simp only [coe_xy] at h2 h3
  rw [h2, h3, h1, him]
  push_cast
  ring

/-- **The hyperbolic Laplacian commutes with `z ↦ −z̄`.** -/
theorem hypLap_neg_conj (ψ : ℂ → ℂ) (z w : ℍ) (hw : (w : ℂ) = -conj (z : ℂ)) :
    RH.Paths.Scattering.hypLap (fun u => ψ (-conj u)) z = RH.Paths.Scattering.hypLap ψ w := by
  have hre : (w : ℂ).re = -(z : ℂ).re := by rw [hw]; simp
  have him : (w : ℂ).im = (z : ℂ).im := by rw [hw]; simp
  unfold RH.Paths.Scattering.hypLap
  rw [hre, him]
  have e : ∀ x y : ℝ, -conj ((x : ℂ) + (y : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) + (y : ℂ) * Complex.I := fun x y => by
    simp [add_comm]
  simp only [e]
  congr 2
  · set g : ℝ → ℂ := fun x' : ℝ => ψ (x' + ((z : ℂ).im : ℂ) * Complex.I) with hg
    have h1 : (fun x : ℝ => deriv (fun x' : ℝ => g (-x')) x) = fun x => -deriv g (-x) :=
      funext fun x => deriv_comp_neg g x
    show deriv (fun x : ℝ => deriv (fun x' : ℝ => g (-x')) x) (z : ℂ).re = deriv (fun x => deriv g x) (-(z : ℂ).re)
    rw [h1, deriv.fun_neg, deriv_comp_neg (deriv g), neg_neg]

/-! ## 2. Functions on `ℍ` -/

/-- A function on `ℍ` of class `C²`. -/
def C2 (φ : ℍ → ℂ) : Prop := ContDiffOn ℝ 2 (fun w : ℂ => φ (ofComplex w)) upper

/-- The hyperbolic Laplacian `−y²Δ` of a function on `ℍ`. -/
def lap1 (φ : ℍ → ℂ) (z : ℍ) : ℂ := RH.Paths.Scattering.hypLap (fun w : ℂ => φ (ofComplex w)) z

/-- **The Laplacian commutes with a matrix of positive determinant.** -/
theorem lap1_GL {φ : ℍ → ℂ} (h : C2 φ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z : ℍ) :
    lap1 (fun w => φ (g • w)) z = lap1 φ (g • z) := by
  let f : ℂ → ℂ := fun w => num g w / denom g w
  have hd : ∀ w ∈ upper, denom g w ≠ 0 := fun w hw => denom_ne_zero_of_im g (ne_of_gt hw)
  have hc : ∀ w : ℍ, ((g • w : ℍ) : ℂ) = f w := fun w => coe_smul_of_det_pos hg w
  have hm : MapsTo f upper upper := fun w hw => by
    have := hc ⟨w, hw⟩
    show 0 < (f w).im
    rw [show f w = ((g • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) from this.symm]
    exact (g • (⟨w, hw⟩ : ℍ)).im_pos
  have hder : ∀ w ∈ upper, HasDerivAt f ((g.det.val : ℂ) / denom g w ^ 2) w := fun w hw => by
    have h1 : HasDerivAt (fun w : ℂ => num g w) (g 0 0 : ℂ) w := by
      simpa [num] using ((hasDerivAt_id w).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => denom g w) (g 1 0 : ℂ) w := by
      simpa [denom] using ((hasDerivAt_id w).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
    refine (h1.div h2 (hd w hw)).congr_deriv ?_
    congr 1
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    simp only [num, denom]
    push_cast
    ring
  have hf : DifferentiableOn ℂ f upper := fun w hw => (hder w hw).differentiableAt.differentiableWithinAt
  have e : EqOn (fun w : ℂ => φ (g • ofComplex w)) (fun w => φ (ofComplex (f w))) upper := fun w hw => by
    show φ _ = φ _
    congr 1
    rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos (hm hw)]
    exact UpperHalfPlane.ext (hc ⟨w, hw⟩)
  rw [lap1, hypLap_congr e z, lap1]
  refine hypLap_comp h hf hm z (g • z) (hc z) ?_
  rw [(hder z z.im_pos).deriv, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hg.le,
    im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, abs_of_pos hg]
  ring

theorem C2_GL {φ : ℍ → ℂ} (h : C2 φ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) : C2 fun w => φ (g • w) := by
  have hd : ∀ w ∈ upper, denom g w ≠ 0 := fun w hw => denom_ne_zero_of_im g (ne_of_gt hw)
  have hc : ∀ w : ℍ, ((g • w : ℍ) : ℂ) = num g w / denom g w := fun w => coe_smul_of_det_pos hg w
  have hm : MapsTo (fun w : ℂ => num g w / denom g w) upper upper := fun w hw => by
    show 0 < (num g w / denom g w).im
    rw [show num g w / denom g w = ((g • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) from (hc ⟨w, hw⟩).symm]
    exact (g • (⟨w, hw⟩ : ℍ)).im_pos
  have hf : ContDiffOn ℝ 2 (fun w : ℂ => num g w / denom g w) upper := by
    refine ContDiffOn.restrict_scalars (𝕜' := ℂ) ℝ (ContDiffOn.div ?_ ?_ hd)
    · exact ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    · exact ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  refine (ContDiffOn.comp h hf hm).congr fun w hw => ?_
  show φ _ = φ _
  congr 1
  rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos (hm hw)]
  exact UpperHalfPlane.ext (hc ⟨w, hw⟩)

theorem lap1_J (φ : ℍ → ℂ) (z : ℍ) : lap1 (fun w => φ (J • w)) z = lap1 φ (J • z) := by
  have e : EqOn (fun w : ℂ => φ (J • ofComplex w)) (fun w => (fun u : ℂ => φ (ofComplex u)) (-conj w)) upper :=
    fun w hw => by
      show φ _ = φ _
      congr 1
      have hw' : 0 < (-conj w).im := by simpa [upper] using hw
      rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw']
      exact UpperHalfPlane.ext (coe_J_smul ⟨w, hw⟩)
  rw [lap1, hypLap_congr e z, lap1]
  exact hypLap_neg_conj (fun u : ℂ => φ (ofComplex u)) z (J • z) (coe_J_smul z)

theorem C2_J {φ : ℍ → ℂ} (h : C2 φ) : C2 fun w => φ (J • w) := by
  have hm : MapsTo (fun w : ℂ => -conj w) upper upper := fun w hw => by
    show 0 < (-conj w).im
    simpa [upper] using hw
  have hf : ContDiffOn ℝ 2 (fun w : ℂ => -conj w) upper := (Complex.conjCLE.contDiff.neg).contDiffOn
  refine (ContDiffOn.comp h hf hm).congr fun w hw => ?_
  show φ _ = φ _
  congr 1
  rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos (hm hw)]
  exact UpperHalfPlane.ext (coe_J_smul ⟨w, hw⟩)

theorem det_SL_pos (s : SL(2, ℤ)) : 0 < ((Matrix.SpecialLinearGroup.toGL
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) s)) : GL (Fin 2) ℝ).det.val := by simp

/-- **The Laplacian commutes with the reflection group of the table.** -/
theorem lap1_W {φ : ℍ → ℂ} (h : C2 φ) (g : W) (z : ℍ) : lap1 (fun w => φ (g • w)) z = lap1 φ (g • z) := by
  obtain ⟨s, hs | hs⟩ := W_cases g
  · simp only [hs.2]
    exact lap1_GL h (det_SL_pos s) z
  · simp only [hs.2]
    have h1 := lap1_GL (C2_J h) (det_SL_pos s) z
    exact h1.trans (lap1_J φ _)

theorem C2_W {φ : ℍ → ℂ} (h : C2 φ) (g : W) : C2 fun w => φ (g • w) := by
  obtain ⟨s, hs | hs⟩ := W_cases g
  · simp only [hs.2]
    exact C2_GL h (det_SL_pos s)
  · simp only [hs.2]
    exact C2_GL (C2_J h) (det_SL_pos s)

end RH.GravityLaw.ManyPoints
