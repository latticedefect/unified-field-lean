import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The gradient of the squared hyperbolic distance has length exactly twice the distance

The bond of the lattice wave map of the Gowdy metrics is `d(z, w)²`, `d` the distance of the upper half plane.

* `sqd (z, w) = arcosh(1 + |z − w|²/(2 Im z Im w))²`, a function of two complex numbers; `sqd_coe`: on `ℍ × ℍ` it is `d(z, w)²`.
* `hasFDerivAt_sqd`, `contDiffOn_sqd`: it is of class `C¹` on the product of the two half planes, **also at `z = w`**: the derivative of `arcosh²` from the right at `1` is `2`.
* `grad_fst_x`, `grad_fst_y`: the components `Im z ∂_x`, `Im z ∂_y` of its hyperbolic gradient in `z`.
* **`eikonal`**, `eikonal_snd`: the square of the hyperbolic length of the gradient in `z`, and in `w`, is `(2 d(z, w))²`, for all `z`, `w` of `ℍ`; at `z = w` both sides are `0`
  (`grad_diag`). There is no condition on `z`, `w`, so it holds on the walls of the table as well; the walls enter only where one integrates by parts, and there the functions vanish.
* `pairing_le`: the derivative of the bond along any vector is at most `2 d` times the hyperbolic length of the vector. This is the bound of the energy current.

Used by name: `Real.arcosh` and its derivative, `UpperHalfPlane.cosh_dist` (Mathlib). New: the statements above. This is the first-variation formula of any Riemannian distance (with the
injectivity radius infinite); nothing arithmetic is in it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter UpperHalfPlane

open scoped Topology

/-! ## 1. The square of `arcosh` -/

/-- `x / sinh x` at `x = arcosh c`, and `1` at `c = 1`. -/
def rho (c : ℝ) : ℝ := (dslope Real.sinh 0 (Real.arcosh c))⁻¹

theorem rho_mul {c : ℝ} (hc : 1 ≤ c) : rho c * √(c ^ 2 - 1) = Real.arcosh c := by
  rw [← Real.sinh_arcosh hc, rho]
  rcases eq_or_ne (Real.arcosh c) 0 with h | h
  · rw [h]; simp
  · have h1 : Real.sinh (Real.arcosh c) ≠ 0 := by rwa [Ne, Real.sinh_eq_zero]
    rw [dslope_of_ne _ h, slope_def_field, Real.sinh_zero, sub_zero, sub_zero]
    field_simp

theorem continuous_dslope_sinh : Continuous (dslope Real.sinh 0) := continuous_iff_continuousAt.2 fun x => by
  rcases eq_or_ne x 0 with h | h
  · subst h; exact continuousAt_dslope_same.2 (Real.differentiable_sinh 0)
  · exact (continuousAt_dslope_of_ne h).2 Real.continuous_sinh.continuousAt

theorem dslope_sinh_ne (x : ℝ) : dslope Real.sinh 0 x ≠ 0 := by
  rcases eq_or_ne x 0 with h | h
  · subst h; rw [dslope_same, Real.deriv_sinh, Real.cosh_zero]; exact one_ne_zero
  · rw [dslope_of_ne _ h, slope_def_field, Real.sinh_zero, sub_zero, sub_zero]
    exact div_ne_zero (by rwa [Ne, Real.sinh_eq_zero]) h

theorem continuousOn_rho : ContinuousOn rho (Ici 1) :=
  (continuous_dslope_sinh.comp_continuousOn Real.continuousOn_arcosh).inv₀ fun _ _ => dslope_sinh_ne _

theorem rho_one : rho 1 = 1 := by rw [rho, Real.arcosh_zero, dslope_same, Real.deriv_sinh, Real.cosh_zero, inv_one]

theorem hasDerivAt_sq_arcosh {c : ℝ} (hc : 1 < c) : HasDerivAt (fun c => Real.arcosh c ^ 2) (2 * rho c) c := by
  refine ((Real.hasDerivAt_arcosh hc).pow 2).congr_deriv ?_
  have h : 0 < √(c ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  rw [← rho_mul hc.le]
  push_cast
  field_simp

/-- **The square of `arcosh` has the derivative `2x/sinh x` on `[1, ∞)`, the end included.** -/
theorem hasDerivWithinAt_sq_arcosh {c : ℝ} (hc : 1 ≤ c) : HasDerivWithinAt (fun c => Real.arcosh c ^ 2) (2 * rho c) (Ici 1) c := by
  rcases hc.eq_or_lt with h | h
  · subst h
    have hs : Ioi (1 : ℝ) ⊆ Ici 1 := Ioi_subset_Ici_self
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 1) (fun x hx => (hasDerivAt_sq_arcosh hx).differentiableAt.differentiableWithinAt)
      (((Real.continuousOn_arcosh 1 self_mem_Ici).pow 2).mono hs) self_mem_nhdsWithin ?_
    have h1 : Tendsto (fun x => 2 * rho x) (𝓝[>] 1) (𝓝 (2 * rho 1)) := ((continuousOn_rho 1 self_mem_Ici).mono hs).const_mul 2
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hasDerivAt_sq_arcosh hx).deriv.symm
  · exact (hasDerivAt_sq_arcosh h).hasDerivWithinAt

/-! ## 2. The squared distance as a function of two complex numbers -/

/-- `cosh d(z, w)`. -/
def cc (p : ℂ × ℂ) : ℝ := 1 + ((p.1.re - p.2.re) ^ 2 + (p.1.im - p.2.im) ^ 2) / (2 * p.1.im * p.2.im)

/-- **The squared distance.** -/
def sqd (p : ℂ × ℂ) : ℝ := Real.arcosh (cc p) ^ 2

/-- The pairs of points of the open half plane. -/
def upp : Set (ℂ × ℂ) := {p | 0 < p.1.im ∧ 0 < p.2.im}

theorem isOpen_upp : IsOpen upp :=
  (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))

theorem coe_mem_upp (z w : ℍ) : ((z : ℂ), (w : ℂ)) ∈ upp := ⟨z.im_pos, w.im_pos⟩

theorem one_le_cc {p : ℂ × ℂ} (hp : p ∈ upp) : 1 ≤ cc p := by
  have := hp.1
  have := hp.2
  exact le_add_of_nonneg_right (by positivity)

theorem cc_coe (z w : ℍ) : cc ((z : ℂ), (w : ℂ)) = Real.cosh (dist z w) := by
  rw [cosh_dist', cc]
  have := z.im_pos
  have := w.im_pos
  simp only [coe_re, coe_im]
  field_simp
  ring

theorem arcosh_cc (z w : ℍ) : Real.arcosh (cc ((z : ℂ), (w : ℂ))) = dist z w := by rw [cc_coe, Real.arcosh_cosh dist_nonneg]

theorem sqd_coe (z w : ℍ) : sqd ((z : ℂ), (w : ℂ)) = dist z w ^ 2 := by rw [sqd, arcosh_cc]

theorem cc_swap (p : ℂ × ℂ) : cc p.swap = cc p := by
  simp only [cc, Prod.fst_swap, Prod.snd_swap]
  ring

theorem sqd_swap (p : ℂ × ℂ) : sqd p.swap = sqd p := by rw [sqd, cc_swap, sqd]

theorem contDiffOn_cc : ContDiffOn ℝ 1 cc upp := by
  have r1 : ContDiff ℝ 1 fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have r2 : ContDiff ℝ 1 fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have i1 : ContDiff ℝ 1 fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have i2 : ContDiff ℝ 1 fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine contDiffOn_const.add (ContDiffOn.div (((r1.sub r2).pow 2).add ((i1.sub i2).pow 2)).contDiffOn ((contDiff_const.mul i1).mul i2).contDiffOn fun p hp => ?_)
  have := hp.1
  have := hp.2
  positivity

theorem differentiableAt_cc {p : ℂ × ℂ} (hp : p ∈ upp) : DifferentiableAt ℝ cc p :=
  (contDiffOn_cc.differentiableOn one_ne_zero).differentiableAt (isOpen_upp.mem_nhds hp)

/-- **The squared distance is differentiable, also on the diagonal.** -/
theorem hasFDerivAt_sqd {p : ℂ × ℂ} (hp : p ∈ upp) : HasFDerivAt sqd ((2 * rho (cc p)) • fderiv ℝ cc p) p :=
  (hasDerivWithinAt_sq_arcosh (one_le_cc hp)).comp_hasFDerivAt p (differentiableAt_cc hp).hasFDerivAt (by
    filter_upwards [isOpen_upp.mem_nhds hp] with q hq using one_le_cc hq)

theorem contDiffOn_sqd : ContDiffOn ℝ 1 sqd upp := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_upp]
  refine ⟨fun p hp => (hasFDerivAt_sqd hp).differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
  have h1 : ContinuousOn (fun p => (2 * rho (cc p)) • fderiv ℝ cc p) upp :=
    (continuousOn_const.mul (continuousOn_rho.comp contDiffOn_cc.continuousOn fun p hp => one_le_cc hp)).smul
      (contDiffOn_cc.continuousOn_fderiv_of_isOpen isOpen_upp le_rfl)
  exact h1.congr fun p hp => (hasFDerivAt_sqd hp).fderiv

/-! ## 3. The gradient -/

/-- The derivative of `cosh d` in the first point along `v`. -/
theorem fderiv_cc_fst {p : ℂ × ℂ} (hp : p ∈ upp) (v : ℂ) : fderiv ℝ cc p (v, 0) =
    ((p.1.re - p.2.re) * v.re + (p.1.im - p.2.im) * v.im) / (p.1.im * p.2.im) - (cc p - 1) * v.im / p.1.im := by
  have h1 := hp.1
  have h2 := hp.2
  have a : HasDerivAt (fun t : ℝ => p + t • ((v, 0) : ℂ × ℂ)) (v, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((v, 0) : ℂ × ℂ)).const_add p
  have b : HasDerivAt (fun t : ℝ => cc (p + t • ((v, 0) : ℂ × ℂ))) (fderiv ℝ cc p (v, 0)) 0 := by
    have h3 : HasFDerivAt cc (fderiv ℝ cc p) (p + (0 : ℝ) • ((v, 0) : ℂ × ℂ)) := by simpa using (differentiableAt_cc hp).hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) a
  have e : (fun t : ℝ => cc (p + t • ((v, 0) : ℂ × ℂ))) = fun t =>
      1 + ((p.1.re + t * v.re - p.2.re) ^ 2 + (p.1.im + t * v.im - p.2.im) ^ 2) / (2 * (p.1.im + t * v.im) * p.2.im) := by
    funext t; simp [cc]
  have l : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => x + t * y) y 0 := fun x y => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have c := ((((((l p.1.re v.re).sub_const p.2.re).pow 2).add (((l p.1.im v.im).sub_const p.2.im).pow 2)).div
    (((l p.1.im v.im).const_mul 2).mul_const p.2.im) (by simp; exact ⟨h1.ne', h2.ne'⟩)).const_add 1)
  rw [e] at b
  rw [b.unique c, cc]
  simp
  field_simp

theorem fderiv_cc_snd {p : ℂ × ℂ} (hp : p ∈ upp) (v : ℂ) : fderiv ℝ cc p (0, v) = fderiv ℝ cc p.swap (v, 0) := by
  have hs : p.swap ∈ upp := ⟨hp.2, hp.1⟩
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.swap) (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ : ℂ × ℂ →L[ℝ] ℂ × ℂ) p :=
    (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ : ℂ × ℂ →L[ℝ] ℂ × ℂ).hasFDerivAt
  have h2 : HasFDerivAt cc (fderiv ℝ cc p.swap) ((fun q : ℂ × ℂ => q.swap) p) := (differentiableAt_cc hs).hasFDerivAt
  have h3 := h2.comp p h1
  rw [show cc ∘ (fun q : ℂ × ℂ => q.swap) = cc from funext cc_swap] at h3
  rw [h3.fderiv]
  rfl

theorem fderiv_sqd {p : ℂ × ℂ} (hp : p ∈ upp) (v : ℂ × ℂ) : fderiv ℝ sqd p v = 2 * rho (cc p) * fderiv ℝ cc p v := by
  rw [(hasFDerivAt_sqd hp).fderiv]; rfl

theorem fderiv_sqd_snd {p : ℂ × ℂ} (hp : p ∈ upp) (v : ℂ) : fderiv ℝ sqd p (0, v) = fderiv ℝ sqd p.swap (v, 0) := by
  rw [fderiv_sqd hp, fderiv_sqd (p := p.swap) ⟨hp.2, hp.1⟩, cc_swap, fderiv_cc_snd hp]

/-- The component `Im z ∂_x` of the hyperbolic gradient. -/
theorem grad_fst_x {p : ℂ × ℂ} (hp : p ∈ upp) : p.1.im * fderiv ℝ sqd p (1, 0) = 2 * rho (cc p) * ((p.1.re - p.2.re) / p.2.im) := by
  have h1 := hp.1
  have h2 := hp.2
  rw [fderiv_sqd hp, fderiv_cc_fst hp]
  simp only [Complex.one_re, Complex.one_im]
  field_simp
  ring

/-- The component `Im z ∂_y` of the hyperbolic gradient. -/
theorem grad_fst_y {p : ℂ × ℂ} (hp : p ∈ upp) : p.1.im * fderiv ℝ sqd p (Complex.I, 0) = 2 * rho (cc p) * (p.1.im / p.2.im - cc p) := by
  have h1 := hp.1
  have h2 := hp.2
  rw [fderiv_sqd hp, fderiv_cc_fst hp]
  simp only [Complex.I_re, Complex.I_im]
  field_simp
  ring

/-- **The gradient of the squared distance has length twice the distance**, in the coordinates. -/
theorem eikonal' {p : ℂ × ℂ} (hp : p ∈ upp) :
    (p.1.im * fderiv ℝ sqd p (1, 0)) ^ 2 + (p.1.im * fderiv ℝ sqd p (Complex.I, 0)) ^ 2 = (2 * Real.arcosh (cc p)) ^ 2 := by
  have h1 := hp.1
  have h2 := hp.2
  have h3 := one_le_cc hp
  have e : ((p.1.re - p.2.re) / p.2.im) ^ 2 + (p.1.im / p.2.im - cc p) ^ 2 = cc p ^ 2 - 1 := by
    rw [cc]; field_simp; ring
  have h4 : √(cc p ^ 2 - 1) ^ 2 = cc p ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  rw [grad_fst_x hp, grad_fst_y hp, ← rho_mul h3]
  linear_combination (4 * rho (cc p) ^ 2) * e - (4 * rho (cc p) ^ 2) * h4

/-- **On the half plane the hyperbolic gradient of `z ↦ d(z, w)²` has length exactly `2 d(z, w)`**, for all `z`, `w`: also at `z = w`, and on the walls of the table. -/
theorem eikonal (z w : ℍ) :
    (z.im * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (1, 0)) ^ 2 + (z.im * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (Complex.I, 0)) ^ 2 = (2 * dist z w) ^ 2 := by
  have h := eikonal' (coe_mem_upp z w)
  rwa [arcosh_cc] at h

/-- The same in the second point. -/
theorem eikonal_snd (z w : ℍ) :
    (w.im * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (0, 1)) ^ 2 + (w.im * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (0, Complex.I)) ^ 2 = (2 * dist z w) ^ 2 := by
  rw [fderiv_sqd_snd (coe_mem_upp z w), fderiv_sqd_snd (coe_mem_upp z w), dist_comm]
  exact eikonal w z

/-- **At `z = w` the squared distance has the derivative `0`.** -/
theorem grad_diag (z : ℍ) : fderiv ℝ sqd ((z : ℂ), (z : ℂ)) = 0 := by
  have hp := coe_mem_upp z z
  have h : ∀ v : ℂ, fderiv ℝ sqd ((z : ℂ), (z : ℂ)) (v, 0) = 0 := fun v => by
    rw [fderiv_sqd hp, fderiv_cc_fst hp, cc_coe, dist_self, Real.cosh_zero]; simp
  refine ContinuousLinearMap.ext fun v => ?_
  have e : v = (v.1, 0) + (0, v.2) := by simp
  rw [e, map_add, h, fderiv_sqd_snd hp]
  simpa using h v.2

/-- Two squares: `|a b + c d| ≤ r s` when `a² + c² = r²`, `b² + d² ≤ s²`. -/
theorem two_cs {a b c d r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h1 : a ^ 2 + c ^ 2 = r ^ 2) (h2 : b ^ 2 + d ^ 2 ≤ s ^ 2) : |a * b + c * d| ≤ r * s := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hr hs)
  have h3 : (a * b + c * d) ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by nlinarith [sq_nonneg (a * d - c * b)]
  calc _ ≤ _ := h3
    _ ≤ r ^ 2 * s ^ 2 := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    _ = _ := by ring

/-- **The derivative of the bond along a vector `y (a + b i)` is at most `2 d` times its hyperbolic length `√(a² + b²)`**, whatever the size of `d`. -/
theorem pairing_le (z w : ℍ) (a b : ℝ) :
    |(z.im * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (1, 0)) * a + (z.im * fderiv ℝ sqd ((z : ℂ), (w : ℂ)) (Complex.I, 0)) * b| ≤ 2 * dist z w * √(a ^ 2 + b ^ 2) :=
  two_cs (by positivity) (Real.sqrt_nonneg _) (eikonal z w) (le_of_eq (Real.sq_sqrt (by positivity)).symm)

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.contDiffOn_sqd
#print axioms RH.GravityLaw.RootIILimit.eikonal
#print axioms RH.GravityLaw.RootIILimit.eikonal_snd
#print axioms RH.GravityLaw.RootIILimit.grad_diag
#print axioms RH.GravityLaw.RootIILimit.pairing_le
