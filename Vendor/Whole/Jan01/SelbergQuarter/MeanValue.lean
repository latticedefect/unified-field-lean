/-!
# Selberg's ¼, part Q1b: the mean value property of the hyperbolic Laplacian

Tom, 2027-01-01: "Do Selberg's ¼". Plan: `dag/plans/2027-01-01_selberg_quarter_plan.md`, part Q1.

Let `φ : ℍ → ℂ` be of class `C²` (`RH.GravityLaw.ManyPoints.C2`) with `−y²Δφ = s(1 − s) φ`, that is `lap1 φ = s(1 − s) φ`, or
`Lh φ = −s(1 − s) φ` in the sign of `RH.BilliardBound.Lh` (`lap1_eq_neg_Lh`). With `k_θ = krot θ` the rotation
`[[cos θ, −sin θ], [sin θ, cos θ]]` (the matrix `rotMat θ`, the same as `rot θ` of `GL2R.lean`) and `a_r = arad r =
diag(e^{r/2}, e^{−r/2})`, the points `g k_θ a_r · i`, `0 ≤ θ ≤ 2π`, are the hyperbolic circle of radius `r` about `g · i`.

* `meanValue` (main): for every `g ∈ GL₂(ℝ)` with `0 < det g` and every `r ≥ 0`,
  `circleMean φ g r = (1/2π) ∫₀^{2π} φ(g k_θ a_r · i) dθ = ω_s(r) φ(g · i)`, with `ω_s = RH.SelbergQuarter.omega s`,
  Harish-Chandra's integral (`Radial.lean`).
* `meanValue_Lh`: the same with the hypothesis `Lh φ = −s(1 − s) φ`. `meanValue_laplacian`: the same with the hypotheses of
  constantterm/gln's `IsMaassForm` (`smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im}`,
  `laplace : −y² Δ(f ∘ ofComplex) = μ f`, Mathlib's Laplacian) at `μ = s(1 − s)`.
* `krot_mem_SO`: `krot θ` is orthogonal of determinant one; `so2_eq_krot`: every `o ∈ GL₂(ℝ)` with `o oᵀ = 1`, `det o = 1`
  is some `krot θ`, so `θ ↦ krot θ` parametrises the `SO(2)` of `IsSpecialOrthogonalInvariant`; `krot_add`,
  `krot_periodic`: it is a homomorphism of period `2π`, so `dθ/2π` on `[0, 2π]` is the Haar probability measure.
* `radialSol_mean`: `F(r) = ∫₀^{2π} φ(g k_θ a_r · i) dθ` solves the radial equation `RadialSol (s(1 − s))`.

Proof. `Ψ(r, θ) = φ(g k_θ a_r · i)` is `C²` on `ℝ²` (`contDiff_Psi`). For fixed `θ`, `u(w) = φ(g k_θ · w)` is an eigenfunction
(`lap1_GL`, the tree's invariance of the Laplacian under `GL₂⁺(ℝ)`). At `w = e^r i`, the second derivatives of `u` along the
geodesic `t ↦ e^t i` and along the rotation `ε ↦ k_ε · w`, of velocity `−1 − w²` (`hasDerivAt_krot_smul`) and acceleration
`2w(1 + w²)` (`curve2`), with the eigen-equation, give `2y(1 − y²)(sinh r ∂_r²Ψ + cosh r ∂_rΨ + λ sinh r Ψ) = y² ∂_θ²Ψ`,
`y = e^r` (`pointwise`, `algebra_core`). The `θ`-integral of `∂_θ²Ψ` vanishes by periodicity, so `F` solves the radial
equation off `r = 0`, and at `r = 0` by continuity. `F(0) = 2π φ(g · i)`; `radial_unique` gives `F = 2π φ(g · i) ω_s`.

Reuses: `RH.GravityLaw.ManyPoints.lap1_GL`, `C2_GL`, `lap_eq_second`, `coe_xy`; `RH.BilliardBound.hypLap_eq`, `Lh`, `upper`;
Mathlib's `UpperHalfPlane.coe_smul_of_det_pos`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane`; from
`Radial.lean`, `radial_unique`, `omega_radialSol`, `hasDerivAt_integral_of_continuous`, `integral_comb3`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SelbergQuarter

open Real Set Filter Topology UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints
open scoped Matrix

/-! ## 1. Rotations and the geodesic -/

/-- The matrix of the rotation by `θ`. -/
def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]

theorem det_rotMat (θ : ℝ) : (rotMat θ).det = 1 := by
  rw [rotMat, Matrix.det_fin_two_of]
  nlinarith [sin_sq_add_cos_sq θ]

/-- `k_θ`, the rotation by `θ`, in `GL₂(ℝ)`. -/
def krot (θ : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (rotMat θ) (by rw [det_rotMat]; exact one_ne_zero)

theorem krot_val (θ : ℝ) : ((krot θ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = rotMat θ := rfl

theorem krot_det (θ : ℝ) : 0 < (krot θ).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, krot_val, det_rotMat]; exact one_pos

theorem krot_add (θ ε : ℝ) : krot θ * krot ε = krot (θ + ε) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [Matrix.GeneralLinearGroup.coe_mul, krot_val, krot_val, krot_val]
  fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring

theorem krot_zero : krot 0 = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [krot_val]
  fin_cases i <;> fin_cases j <;> simp [rotMat]

theorem krot_periodic (θ : ℝ) : krot (θ + 2 * π) = krot θ := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [krot_val, krot_val]
  fin_cases i <;> fin_cases j <;> simp [rotMat]

/-- `krot θ` lies in `SO(2)`. -/
theorem krot_mem_SO (θ : ℝ) : (krot θ).val * (krot θ).valᵀ = 1 ∧ (krot θ).val.det = 1 := by
  refine ⟨?_, by rw [show (krot θ).val = rotMat θ from rfl, det_rotMat]⟩
  show rotMat θ * (rotMat θ)ᵀ = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [sin_sq_add_cos_sq θ]

/-- Every orthogonal matrix of determinant one is a rotation. -/
theorem so2_eq_krot (o : GL (Fin 2) ℝ) (h1 : o.val * o.valᵀ = 1) (h2 : o.val.det = 1) : ∃ θ : ℝ, o = krot θ := by
  set a := o.val 0 0
  set b := o.val 0 1
  set c := o.val 1 0
  set d := o.val 1 1
  have e00 := congrFun (congrFun h1 0) 0
  have e01 := congrFun (congrFun h1 0) 1
  have e11 := congrFun (congrFun h1 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  rw [Matrix.det_fin_two] at h2
  -- `a² + b² = 1`, `ac + bd = 0`, `c² + d² = 1`, `ad − bc = 1` give `d = a`, `c = −b`.
  have hd : d = a := by nlinarith [sq_nonneg (d - a), sq_nonneg (c + b)]
  have hc : c = -b := by nlinarith [sq_nonneg (d - a), sq_nonneg (c + b)]
  have hab : a ^ 2 + (-b) ^ 2 = 1 := by nlinarith
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : ℝ, cos θ = a ∧ sin θ = -b := by
    have hz : ‖(⟨a, -b⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; nlinarith
    refine ⟨Complex.arg ⟨a, -b⟩, ?_, ?_⟩
    · have := Complex.cos_arg (x := ⟨a, -b⟩) (by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz)
      rw [this, hz, div_one]
    · have := Complex.sin_arg (⟨a, -b⟩ : ℂ)
      rw [this, hz, div_one]
  refine ⟨θ, Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  rw [krot_val]
  fin_cases i <;> fin_cases j <;> simp [rotMat, hθ1, hθ2] <;> first | rfl | exact hc | exact hd

/-- `a_r = diag(e^{r/2}, e^{−r/2})`. -/
def aradM (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![exp (r / 2), 0; 0, exp (-(r / 2))]

theorem det_aradM (r : ℝ) : (aradM r).det = 1 := by
  rw [aradM, Matrix.det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- `a_r` in `GL₂(ℝ)`. -/
def arad (r : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (aradM r) (by rw [det_aradM]; exact one_ne_zero)

theorem arad_val (r : ℝ) : ((arad r : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = aradM r := rfl

theorem arad_det (r : ℝ) : 0 < (arad r).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, arad_val, det_aradM]; exact one_pos

theorem arad_zero : arad 0 = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [arad_val]
  fin_cases i <;> fin_cases j <;> simp [aradM]

theorem coe_krot_smul (θ : ℝ) (w : ℍ) :
    ((krot θ • w : ℍ) : ℂ) = ((cos θ : ℂ) * w - sin θ) / ((sin θ : ℂ) * w + cos θ) := by
  rw [coe_smul_of_det_pos (krot_det θ)]
  simp [num, denom, krot_val, rotMat, sub_eq_add_neg]

theorem krot_smul_I (θ : ℝ) : krot θ • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [coe_krot_smul, UpperHalfPlane.coe_I]
  have hd : (sin θ : ℂ) * Complex.I + cos θ ≠ 0 := by
    have := denom_ne_zero_of_im (krot θ) (z := Complex.I) (by simp)
    simpa [denom, krot_val, rotMat] using this
  rw [div_eq_iff hd]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem coe_arad_smul_I (r : ℝ) : ((arad r • UpperHalfPlane.I : ℍ) : ℂ) = (exp r : ℂ) * Complex.I := by
  rw [coe_smul_of_det_pos (arad_det r)]
  simp only [num, denom, arad_val, aradM, UpperHalfPlane.coe_I]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  have h : (exp (-(r / 2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [div_eq_iff h, mul_assoc, mul_comm Complex.I, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

/-- The velocity of the rotation about `i`: `d/dε (k_ε · w) = −1 − (k_ε · w)²`. -/
theorem hasDerivAt_krot_smul (w : ℍ) (ε : ℝ) :
    HasDerivAt (fun ε : ℝ => ((krot ε • w : ℍ) : ℂ)) (-1 - ((krot ε • w : ℍ) : ℂ) ^ 2) ε := by
  have e : (fun ε : ℝ => ((krot ε • w : ℍ) : ℂ)) =
      fun ε : ℝ => ((cos ε : ℂ) * w - sin ε) / ((sin ε : ℂ) * w + cos ε) := funext fun ε => coe_krot_smul ε w
  have hd : (sin ε : ℂ) * w + cos ε ≠ 0 := by
    have := denom_ne_zero_of_im (krot ε) (z := (w : ℂ)) w.im_ne_zero
    simpa [denom, krot_val, rotMat] using this
  rw [e, coe_krot_smul]
  have hc := (Real.hasDerivAt_cos ε).ofReal_comp
  have hs := (Real.hasDerivAt_sin ε).ofReal_comp
  refine ((hc.mul_const (w : ℂ)).sub hs |>.div ((hs.mul_const (w : ℂ)).add hc) hd).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  push_cast at hd ⊢
  field_simp
  ring

/-! ## 2. Second derivatives along curves -/

/-- The second derivative of `ψ ∘ γ` for `ψ` of class `C²` on the upper half plane and a curve `γ` in it. -/
theorem curve2 {ψ : ℂ → ℂ} (hψ : ContDiffOn ℝ 2 ψ RH.BilliardBound.upper) {γ γ1 : ℝ → ℂ} {v2 : ℂ} {t : ℝ}
    (hγ : ∀ u, HasDerivAt γ (γ1 u) u) (hγ1 : HasDerivAt γ1 v2 t) (hup : ∀ u, γ u ∈ RH.BilliardBound.upper) :
    (∀ u, HasDerivAt (fun u => ψ (γ u)) (fderiv ℝ ψ (γ u) (γ1 u)) u) ∧
    HasDerivAt (fun u => fderiv ℝ ψ (γ u) (γ1 u))
      (fderiv ℝ (fderiv ℝ ψ) (γ t) (γ1 t) (γ1 t) + fderiv ℝ ψ (γ t) v2) t := by
  refine ⟨fun u => ?_, ?_⟩
  · have h1 : HasFDerivAt ψ (fderiv ℝ ψ (γ u)) (γ u) :=
      ((hψ.differentiableOn two_ne_zero).differentiableAt (isOpen_upper.mem_nhds (hup u))).hasFDerivAt
    exact h1.comp_hasDerivAt u (hγ u)
  · have h1 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) (γ t)) (γ t) :=
      (((hψ.fderiv_of_isOpen isOpen_upper (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (isOpen_upper.mem_nhds (hup t))).hasFDerivAt
    exact (h1.comp_hasDerivAt t (hγ t)).clm_apply hγ1

/-- Partial derivatives of a `C²` function of two real variables along a direction `e`. -/
theorem partials {Ψ : ℝ × ℝ → ℂ} (h : ContDiff ℝ 2 Ψ) (e : ℝ × ℝ) :
    Continuous (fun p => fderiv ℝ Ψ p e) ∧ Continuous (fun p => fderiv ℝ (fun q => fderiv ℝ Ψ q e) p e) ∧
    ∀ p : ℝ × ℝ, ∀ t : ℝ, HasDerivAt (fun t : ℝ => Ψ (p + t • e)) (fderiv ℝ Ψ (p + t • e) e) t ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ Ψ (p + t • e) e) (fderiv ℝ (fun q => fderiv ℝ Ψ q e) (p + t • e) e) t := by
  have h1 : ContDiff ℝ 1 (fun p => fderiv ℝ Ψ p e) :=
    (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hl : ∀ p : ℝ × ℝ, ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • e) e t := fun p t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add p
  refine ⟨h1.continuous, (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const, fun p t => ⟨?_, ?_⟩⟩
  · exact ((h.differentiable two_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hl p t)
  · exact ((h1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hl p t)

/-! ## 3. The function `Ψ(r, θ) = φ(g k_θ a_r · i)` -/

/-- The mean of `φ` over the hyperbolic circle of radius `r` about `g · i`: `(1/2π) ∫₀^{2π} φ(g k_θ a_r · i) dθ`. -/
def circleMean (φ : ℍ → ℂ) (g : GL (Fin 2) ℝ) (r : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, φ ((g * krot θ * arad r) • UpperHalfPlane.I)

/-- `Ψ(r, θ) = φ(g k_θ a_r · i)`. -/
def Psi (φ : ℍ → ℂ) (g : GL (Fin 2) ℝ) (p : ℝ × ℝ) : ℂ := φ ((g * krot p.2 * arad p.1) • UpperHalfPlane.I)

/-- `w ↦ φ(h · w)` on `ℂ`. -/
def liftG (φ : ℍ → ℂ) (h : GL (Fin 2) ℝ) : ℂ → ℂ := fun w => φ (h • ofComplex w)

theorem liftG_coe (φ : ℍ → ℂ) (h : GL (Fin 2) ℝ) (w : ℍ) : liftG φ h (w : ℂ) = φ (h • w) := by
  simp [liftG, ofComplex_apply]

theorem Psi_eq (φ : ℍ → ℂ) (g : GL (Fin 2) ℝ) (r θ : ℝ) :
    Psi φ g (r, θ) = φ ((g * krot θ) • (arad r • UpperHalfPlane.I)) := by
  rw [Psi, mul_smul]

theorem ofReal_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 fun p => (f p : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf

theorem contDiff_Psi {φ : ℍ → ℂ} (hφ : C2 φ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    ContDiff ℝ 2 (Psi φ g) := by
  set N : ℝ × ℝ → ℂ := fun p => (cos p.2 : ℂ) * ((exp p.1 : ℂ) * Complex.I) - sin p.2 with hN
  set D : ℝ × ℝ → ℂ := fun p => (sin p.2 : ℂ) * ((exp p.1 : ℂ) * Complex.I) + cos p.2 with hD
  have hPe : ∀ p : ℝ × ℝ, N p * (D p)⁻¹ = ((krot p.2 • (arad p.1 • UpperHalfPlane.I) : ℍ) : ℂ) := fun p => by
    rw [coe_krot_smul, coe_arad_smul_I, div_eq_mul_inv]
  have hd : ∀ p : ℝ × ℝ, D p ≠ 0 := fun p => by
    have := denom_ne_zero_of_im (krot p.2) (z := ((arad p.1 • UpperHalfPlane.I : ℍ) : ℂ))
      (UpperHalfPlane.im_ne_zero _)
    simpa [denom, krot_val, rotMat, coe_arad_smul_I, hD] using this
  have hcos : ContDiff ℝ 2 fun p : ℝ × ℝ => (cos p.2 : ℂ) := ofReal_contDiff (Real.contDiff_cos.comp contDiff_snd)
  have hsin : ContDiff ℝ 2 fun p : ℝ × ℝ => (sin p.2 : ℂ) := ofReal_contDiff (Real.contDiff_sin.comp contDiff_snd)
  have hexp : ContDiff ℝ 2 fun p : ℝ × ℝ => (exp p.1 : ℂ) := ofReal_contDiff (Real.contDiff_exp.comp contDiff_fst)
  have hNc : ContDiff ℝ 2 N := (hcos.mul (hexp.mul contDiff_const)).sub hsin
  have hDc : ContDiff ℝ 2 D := (hsin.mul (hexp.mul contDiff_const)).add hcos
  have hP : ContDiff ℝ 2 fun p => N p * (D p)⁻¹ := hNc.mul (hDc.inv hd)
  have hup : ∀ p, N p * (D p)⁻¹ ∈ RH.BilliardBound.upper := fun p => by rw [hPe]; exact coe_mem_upper _
  have h2 := (C2_GL hφ hg).comp_contDiff hP hup
  convert h2 using 1
  funext p
  show Psi φ g p = φ (g • ofComplex (N p * (D p)⁻¹))
  rw [hPe, ofComplex_apply, Psi, mul_smul, mul_smul]

/-- The hyperbolic Laplacian in terms of the second derivative. -/
theorem lap1_second {φ : ℍ → ℂ} (hφ : C2 φ) (z : ℍ) :
    lap1 φ z = -((z.im : ℂ) ^ 2) * (fderiv ℝ (fderiv ℝ (fun w : ℂ => φ (ofComplex w))) z 1 1 +
      fderiv ℝ (fderiv ℝ (fun w : ℂ => φ (ofComplex w))) z Complex.I Complex.I) := by
  have h := hypLap_eq (fun w : ℂ => φ (ofComplex w)) (z.re, z.im)
  simp only [coe_xy] at h
  rw [lap1, h, lap_eq_second hφ z]

/-! ## 4. The radial equation for the circle means -/

/-- The algebra of `pointwise`, for `A`, `B` the second and first derivatives at `y i`. -/
theorem algebra_core (A : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (B : ℂ →L[ℝ] ℂ) (P lam : ℂ) (y S C : ℝ) (hS : 2 * y * S = y ^ 2 - 1)
    (hC : 2 * y * C = y ^ 2 + 1) (hE : -((y : ℂ) ^ 2) * (A 1 1 + A Complex.I Complex.I) = lam * P) :
    2 * (y : ℂ) * (1 - (y : ℂ) ^ 2) * ((S : ℂ) * (A ((y : ℂ) * Complex.I) ((y : ℂ) * Complex.I) +
        B ((y : ℂ) * Complex.I)) + (C : ℂ) * B ((y : ℂ) * Complex.I) + lam * (S : ℂ) * P) =
      (y : ℂ) ^ 2 * (A (-1 - ((y : ℂ) * Complex.I) ^ 2) (-1 - ((y : ℂ) * Complex.I) ^ 2) +
        B (-(2 * ((y : ℂ) * Complex.I) * (-1 - ((y : ℂ) * Complex.I) ^ 2)))) := by
  have e3 : -(2 * ((y : ℂ) * Complex.I) * (-1 - ((y : ℂ) * Complex.I) ^ 2)) = (2 * y * (1 - y ^ 2)) • Complex.I := by
    rw [Complex.real_smul]; push_cast; linear_combination (2 * (y : ℂ) ^ 3 * Complex.I) * Complex.I_sq
  have e2 : -1 - ((y : ℂ) * Complex.I) ^ 2 = (y ^ 2 - 1) • (1 : ℂ) := by
    rw [Complex.real_smul]; push_cast; linear_combination (-(y : ℂ) ^ 2) * Complex.I_sq
  have e1 : (y : ℂ) * Complex.I = y • Complex.I := by rw [Complex.real_smul]
  have hS' : 2 * (y : ℂ) * (S : ℂ) = (y : ℂ) ^ 2 - 1 := by exact_mod_cast hS
  have hC' : 2 * (y : ℂ) * (C : ℂ) = (y : ℂ) ^ 2 + 1 := by exact_mod_cast hC
  rw [e3, e2, e1]
  simp only [map_smul, smul_apply]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (1 - (y : ℂ) ^ 2) * ((y : ℂ) ^ 2 * A Complex.I Complex.I + (y : ℂ) * B Complex.I + lam * P) * hS' +
    (1 - (y : ℂ) ^ 2) * (y : ℂ) * B Complex.I * hC' - (1 - (y : ℂ) ^ 2) * ((y : ℂ) ^ 2 - 1) * hE

theorem two_exp_sinh (r : ℝ) : 2 * exp r * sinh r = exp r ^ 2 - 1 := by
  have := Real.exp_add r (-r)
  rw [add_neg_cancel, Real.exp_zero] at this
  rw [Real.sinh_eq]
  nlinarith

theorem two_exp_cosh (r : ℝ) : 2 * exp r * cosh r = exp r ^ 2 + 1 := by
  have := Real.exp_add r (-r)
  rw [add_neg_cancel, Real.exp_zero] at this
  rw [Real.cosh_eq]
  nlinarith

/-- **The pointwise identity.** With `y = e^r`, `2y(1 − y²)(sinh r ∂_r²Ψ + cosh r ∂_rΨ + λ sinh r Ψ) = y² ∂_θ²Ψ`. -/
theorem pointwise {φ : ℍ → ℂ} (hφ : C2 φ) {s : ℂ} (heig : ∀ z, lap1 φ z = s * (1 - s) * φ z)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (r θ : ℝ) :
    2 * (exp r : ℂ) * (1 - (exp r : ℂ) ^ 2) * ((sinh r : ℂ) * fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (1, 0)) (r, θ) (1, 0) +
      (cosh r : ℂ) * fderiv ℝ (Psi φ g) (r, θ) (1, 0) + s * (1 - s) * (sinh r : ℂ) * Psi φ g (r, θ)) =
    (exp r : ℂ) ^ 2 * fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (0, 1)) (r, θ) (0, 1) := by
  have hΨ := contDiff_Psi hφ hg
  obtain ⟨-, -, hR⟩ := partials hΨ ((1 : ℝ), (0 : ℝ))
  obtain ⟨-, -, hT⟩ := partials hΨ ((0 : ℝ), (1 : ℝ))
  have hgθ : 0 < (g * krot θ).det.val := by
    rw [map_mul, Units.val_mul]; exact mul_pos hg (krot_det θ)
  have hψ : ContDiffOn ℝ 2 (liftG φ (g * krot θ)) RH.BilliardBound.upper := C2_GL hφ hgθ
  set w0 : ℍ := arad r • UpperHalfPlane.I with hw0def
  have hw0 : (w0 : ℂ) = (exp r : ℂ) * Complex.I := coe_arad_smul_I r
  -- the eigen-equation at `w0`
  have hE : -((exp r : ℂ) ^ 2) * (fderiv ℝ (fderiv ℝ (liftG φ (g * krot θ))) ((exp r : ℂ) * Complex.I) 1 1 +
      fderiv ℝ (fderiv ℝ (liftG φ (g * krot θ))) ((exp r : ℂ) * Complex.I) Complex.I Complex.I) =
      s * (1 - s) * liftG φ (g * krot θ) ((exp r : ℂ) * Complex.I) := by
    have h1 := lap1_second (C2_GL hφ hgθ) w0
    rw [lap1_GL hφ hgθ w0, heig] at h1
    have him : w0.im = exp r := by
      have := congrArg Complex.im hw0
      rwa [UpperHalfPlane.coe_im, Complex.mul_I_im, Complex.ofReal_re] at this
    rw [him, hw0] at h1
    rw [show liftG φ (g * krot θ) ((exp r : ℂ) * Complex.I) = φ ((g * krot θ) • w0) by rw [← hw0, liftG_coe]]
    exact h1.symm
  -- along the geodesic
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (exp t : ℂ) * Complex.I) ((exp t : ℂ) * Complex.I) t := fun t =>
    (Real.hasDerivAt_exp t).ofReal_comp.mul_const Complex.I
  have hup : ∀ t : ℝ, (exp t : ℂ) * Complex.I ∈ RH.BilliardBound.upper := fun t => by
    show 0 < ((exp t : ℂ) * Complex.I).im
    rw [Complex.mul_I_im, Complex.ofReal_re]
    exact Real.exp_pos t
  obtain ⟨hc1, hc2⟩ := curve2 hψ hγ (hγ r) hup
  have hfun : ∀ t : ℝ, Psi φ g (t, θ) = liftG φ (g * krot θ) ((exp t : ℂ) * Complex.I) := fun t => by
    rw [Psi_eq, ← coe_arad_smul_I, liftG_coe]
  have eR : ∀ t : ℝ, ((0 : ℝ), θ) + t • ((1 : ℝ), (0 : ℝ)) = (t, θ) := fun t => by ext <;> simp
  have hR1 : ∀ t : ℝ, fderiv ℝ (Psi φ g) (t, θ) (1, 0) =
      fderiv ℝ (liftG φ (g * krot θ)) ((exp t : ℂ) * Complex.I) ((exp t : ℂ) * Complex.I) := fun t => by
    have h1 := (hR (0, θ) t).1
    simp only [eR] at h1
    rw [show (fun t : ℝ => Psi φ g (t, θ)) = fun t => liftG φ (g * krot θ) ((exp t : ℂ) * Complex.I) from
      funext hfun] at h1
    exact h1.unique (hc1 t)
  have hR2 : fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (1, 0)) (r, θ) (1, 0) =
      fderiv ℝ (fderiv ℝ (liftG φ (g * krot θ))) ((exp r : ℂ) * Complex.I) ((exp r : ℂ) * Complex.I)
        ((exp r : ℂ) * Complex.I) +
      fderiv ℝ (liftG φ (g * krot θ)) ((exp r : ℂ) * Complex.I) ((exp r : ℂ) * Complex.I) := by
    have h1 := (hR (0, θ) r).2
    simp only [eR] at h1
    rw [show (fun t : ℝ => fderiv ℝ (Psi φ g) (t, θ) (1, 0)) = fun t =>
      fderiv ℝ (liftG φ (g * krot θ)) ((exp t : ℂ) * Complex.I) ((exp t : ℂ) * Complex.I) from funext hR1] at h1
    exact h1.unique hc2
  -- along the rotation about `w0`
  have hδ : ∀ ε : ℝ, HasDerivAt (fun ε : ℝ => ((krot ε • w0 : ℍ) : ℂ)) (-1 - ((krot ε • w0 : ℍ) : ℂ) ^ 2) ε :=
    hasDerivAt_krot_smul w0
  have hδ0 : ((krot 0 • w0 : ℍ) : ℂ) = (exp r : ℂ) * Complex.I := by rw [krot_zero, one_smul, hw0]
  have hδ1 : HasDerivAt (fun ε : ℝ => -1 - ((krot ε • w0 : ℍ) : ℂ) ^ 2)
      (-(2 * ((exp r : ℂ) * Complex.I) * (-1 - ((exp r : ℂ) * Complex.I) ^ 2))) 0 := by
    have := ((hδ 0).pow 2).const_sub (-1)
    rw [hδ0] at this
    exact this.congr_deriv (by push_cast; ring)
  obtain ⟨hd1, hd2⟩ := curve2 hψ hδ hδ1 (fun ε => coe_mem_upper _)
  have hfunθ : ∀ ε : ℝ, Psi φ g (r, ε + θ) = liftG φ (g * krot θ) ((krot ε • w0 : ℍ) : ℂ) := fun ε => by
    rw [liftG_coe, Psi, add_comm, ← krot_add]
    simp only [mul_smul, hw0def]
  have eT : ∀ t : ℝ, (r, θ) + t • ((0 : ℝ), (1 : ℝ)) = (r, t + θ) := fun t => by
    ext
    · simp
    · simp [add_comm]
  have hT1 : ∀ ε : ℝ, fderiv ℝ (Psi φ g) (r, ε + θ) (0, 1) =
      fderiv ℝ (liftG φ (g * krot θ)) ((krot ε • w0 : ℍ) : ℂ) (-1 - ((krot ε • w0 : ℍ) : ℂ) ^ 2) := fun ε => by
    have h1 := (hT (r, θ) ε).1
    simp only [eT] at h1
    rw [show (fun t : ℝ => Psi φ g (r, t + θ)) = fun t => liftG φ (g * krot θ) ((krot t • w0 : ℍ) : ℂ) from
      funext hfunθ] at h1
    exact h1.unique (hd1 ε)
  have hT2 : fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (0, 1)) (r, θ) (0, 1) =
      fderiv ℝ (fderiv ℝ (liftG φ (g * krot θ))) ((exp r : ℂ) * Complex.I) (-1 - ((exp r : ℂ) * Complex.I) ^ 2)
        (-1 - ((exp r : ℂ) * Complex.I) ^ 2) +
      fderiv ℝ (liftG φ (g * krot θ)) ((exp r : ℂ) * Complex.I)
        (-(2 * ((exp r : ℂ) * Complex.I) * (-1 - ((exp r : ℂ) * Complex.I) ^ 2))) := by
    have h1 := (hT (r, θ) 0).2
    simp only [eT] at h1
    rw [show (fun t : ℝ => fderiv ℝ (Psi φ g) (r, t + θ) (0, 1)) = fun t =>
      fderiv ℝ (liftG φ (g * krot θ)) ((krot t • w0 : ℍ) : ℂ) (-1 - ((krot t • w0 : ℍ) : ℂ) ^ 2) from
      funext hT1] at h1
    rw [zero_add] at h1
    have := h1.unique hd2
    rw [this, hδ0]
  rw [hR2, hR1 r, hT2, hfun r]
  exact algebra_core _ _ _ _ (exp r) (sinh r) (cosh r) (two_exp_sinh r) (two_exp_cosh r) hE

theorem continuous_pair {G : ℝ × ℝ → ℂ} (hG : Continuous G) : Continuous fun p : ℝ × ℝ => G (p.1, p.2) := by
  simpa using hG

/-- **The circle means solve the radial equation.** `F(r) = ∫₀^{2π} φ(g k_θ a_r · i) dθ`, with its two `r`-derivatives
under the integral. -/
theorem radialSol_mean {φ : ℍ → ℂ} (hφ : C2 φ) {s : ℂ} (heig : ∀ z, lap1 φ z = s * (1 - s) * φ z)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    RadialSol (s * (1 - s)) (fun r => ∫ θ in (0 : ℝ)..2 * π, Psi φ g (r, θ))
      (fun r => ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (Psi φ g) (r, θ) (1, 0))
      (fun r => ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (1, 0)) (r, θ) (1, 0)) := by
  have hΨ := contDiff_Psi hφ hg
  obtain ⟨c1, c2, hR⟩ := partials hΨ ((1 : ℝ), (0 : ℝ))
  obtain ⟨-, d2, hT⟩ := partials hΨ ((0 : ℝ), (1 : ℝ))
  have eR : ∀ θ t : ℝ, ((0 : ℝ), θ) + t • ((1 : ℝ), (0 : ℝ)) = (t, θ) := fun θ t => by ext <;> simp
  have eT : ∀ r t : ℝ, (r, (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) = (r, t) := fun r t => by ext <;> simp
  have hd1 : ∀ r θ : ℝ, HasDerivAt (fun r => Psi φ g (r, θ)) (fderiv ℝ (Psi φ g) (r, θ) (1, 0)) r := fun r θ => by
    simpa only [eR] using (hR (0, θ) r).1
  have hd2 : ∀ r θ : ℝ, HasDerivAt (fun r => fderiv ℝ (Psi φ g) (r, θ) (1, 0))
      (fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (1, 0)) (r, θ) (1, 0)) r := fun r θ => by
    simpa only [eR] using (hR (0, θ) r).2
  have hF : ∀ r, HasDerivAt (fun r => ∫ θ in (0 : ℝ)..2 * π, Psi φ g (r, θ))
      (∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (Psi φ g) (r, θ) (1, 0)) r := fun r =>
    hasDerivAt_integral_of_continuous (F := fun r θ => Psi φ g (r, θ)) (continuous_pair hΨ.continuous)
      (continuous_pair c1) hd1 0 (2 * π) r
  have hF1 : ∀ r, HasDerivAt (fun r => ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (Psi φ g) (r, θ) (1, 0))
      (∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (1, 0)) (r, θ) (1, 0)) r := fun r =>
    hasDerivAt_integral_of_continuous (F := fun r θ => fderiv ℝ (Psi φ g) (r, θ) (1, 0)) (continuous_pair c1)
      (continuous_pair c2) hd2 0 (2 * π) r
  have hF2c : Continuous fun r => ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (1, 0)) (r, θ) (1, 0) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r θ => fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (1, 0)) (r, θ) (1, 0)) (continuous_pair c2) 0 (2 * π)
  set E : ℝ → ℂ := fun r => (sinh r : ℂ) * (∫ θ in (0 : ℝ)..2 * π,
      fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (1, 0)) (r, θ) (1, 0)) +
    (cosh r : ℂ) * (∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (Psi φ g) (r, θ) (1, 0)) +
    s * (1 - s) * (sinh r : ℂ) * ∫ θ in (0 : ℝ)..2 * π, Psi φ g (r, θ) with hEdef
  have hode : ∀ r : ℝ, r ≠ 0 → E r = 0 := by
    intro r hr
    have hsl : ∀ {G : ℝ × ℝ → ℂ}, Continuous G → Continuous fun θ : ℝ => G (r, θ) := fun hG =>
      hG.comp (continuous_const.prodMk continuous_id)
    have hT1 : ∀ t : ℝ, HasDerivAt (fun t => Psi φ g (r, t)) (fderiv ℝ (Psi φ g) (r, t) (0, 1)) t := fun t => by
      simpa only [eT] using (hT (r, 0) t).1
    have hT2 : ∀ t : ℝ, HasDerivAt (fun t => fderiv ℝ (Psi φ g) (r, t) (0, 1))
        (fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (0, 1)) (r, t) (0, 1)) t := fun t => by
      simpa only [eT] using (hT (r, 0) t).2
    have hper : fderiv ℝ (Psi φ g) (r, 2 * π) (0, 1) = fderiv ℝ (Psi φ g) (r, 0) (0, 1) := by
      have h1 : HasDerivAt (fun x => Psi φ g (r, x + 2 * π)) (fderiv ℝ (Psi φ g) (r, 0 + 2 * π) (0, 1)) 0 :=
        (hT1 (0 + 2 * π)).comp_add_const 0 (2 * π)
      have e : (fun x => Psi φ g (r, x + 2 * π)) = fun x => Psi φ g (r, x) :=
        funext fun x => by simp only [Psi, krot_periodic]
      rw [e, zero_add] at h1
      exact h1.unique (hT1 0)
    have hθ : ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (0, 1)) (r, θ) (0, 1) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hT2 t) ((hsl d2).intervalIntegrable _ _), hper,
        sub_self]
    have hpt : ∫ θ in (0 : ℝ)..2 * π, 2 * (exp r : ℂ) * (1 - (exp r : ℂ) ^ 2) *
        ((sinh r : ℂ) * fderiv ℝ (fun q => fderiv ℝ (Psi φ g) q (1, 0)) (r, θ) (1, 0) +
          (cosh r : ℂ) * fderiv ℝ (Psi φ g) (r, θ) (1, 0) + s * (1 - s) * (sinh r : ℂ) * Psi φ g (r, θ)) = 0 := by
      rw [intervalIntegral.integral_congr (fun θ _ => pointwise hφ heig hg r θ), intervalIntegral.integral_const_mul,
        hθ, mul_zero]
    rw [intervalIntegral.integral_const_mul, ← integral_comb3 (hsl c2) (hsl c1) (hsl hΨ.continuous)] at hpt
    have hne : 2 * (exp r : ℂ) * (1 - (exp r : ℂ) ^ 2) ≠ 0 := by
      have h1 : exp r ≠ 1 := fun h => hr (Real.exp_eq_one_iff r |>.1 h)
      have h2 : (1 : ℝ) - exp r ^ 2 ≠ 0 := by
        intro h
        have : (exp r - 1) * (exp r + 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.1 this with h3 | h3
        · exact h1 (by linarith)
        · linarith [Real.exp_pos r]
      have : ((2 * exp r * (1 - exp r ^ 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero (Real.exp_pos r).ne') h2)
      exact_mod_cast this
    exact (mul_eq_zero.1 hpt).resolve_left hne
  have hEc : Continuous E := by
    have h0 : Continuous fun r => ∫ θ in (0 : ℝ)..2 * π, Psi φ g (r, θ) :=
      continuous_iff_continuousAt.2 fun r => (hF r).continuousAt
    have h1 : Continuous fun r => ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ (Psi φ g) (r, θ) (1, 0) :=
      continuous_iff_continuousAt.2 fun r => (hF1 r).continuousAt
    have hs : Continuous fun r : ℝ => (sinh r : ℂ) := Complex.continuous_ofReal.comp Real.continuous_sinh
    have hc : Continuous fun r : ℝ => (cosh r : ℂ) := Complex.continuous_ofReal.comp Real.continuous_cosh
    exact ((hs.mul hF2c).add (hc.mul h1)).add ((continuous_const.mul hs).mul h0)
  have hall : ∀ r, E r = 0 := by
    have hcl : IsClosed {r | E r = 0} := isClosed_eq hEc continuous_const
    have hsub : ({0}ᶜ : Set ℝ) ⊆ {r | E r = 0} := fun r hr => hode r hr
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_compl_singleton] at this
    exact fun r => this (mem_univ r)
  exact fun r => ⟨hF r, hF1 r, hall r⟩

/-- **The mean value property.** For `φ` of class `C²` on `ℍ` with `−y²Δφ = s(1 − s) φ`, every `g ∈ GL₂(ℝ)` of positive
determinant and `r ≥ 0`: `(1/2π) ∫₀^{2π} φ(g k_θ a_r · i) dθ = ω_s(r) φ(g · i)`. -/
theorem meanValue {φ : ℍ → ℂ} (hφ : C2 φ) {s : ℂ} (heig : ∀ z, lap1 φ z = s * (1 - s) * φ z)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {r : ℝ} (hr : 0 ≤ r) :
    circleMean φ g r = omega s r * φ (g • UpperHalfPlane.I) := by
  have hsol := (radialSol_mean hφ heig hg).const_mul (2 * π : ℂ)⁻¹
  have hom := (omega_radialSol s).const_mul (φ (g • UpperHalfPlane.I))
  have hc : ∀ θ : ℝ, Psi φ g (0, θ) = φ (g • UpperHalfPlane.I) := fun θ => by
    rw [Psi_eq, arad_zero, one_smul, mul_smul, krot_smul_I]
  have h0 : (2 * π : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, Psi φ g (0, θ)) - φ (g • UpperHalfPlane.I) * omega s 0 = 0 := by
    simp only [hc, intervalIntegral.integral_const, sub_zero, omega_zero, mul_one, Complex.real_smul]
    have : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    push_cast
    field_simp
    ring
  have := radial_unique (hsol.sub hom) h0 hr
  have e : circleMean φ g r = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Psi φ g (r, θ) := rfl
  rw [e]
  linear_combination this

/-- The hyperbolic Laplacian `lap1` is minus the tree's `Lh`. -/
theorem lap1_eq_neg_Lh (φ : ℍ → ℂ) (z : ℍ) : lap1 φ z = -Lh (fun w : ℂ => φ (ofComplex w)) z := by
  have h := hypLap_eq (fun w : ℂ => φ (ofComplex w)) (z.re, z.im)
  simp only [coe_xy] at h
  rw [lap1, h, Lh, lapE]
  ring

/-- **The mean value property**, with the eigen-equation `Lh φ = −s(1 − s) φ` of `RH.BilliardBound.Lh`. -/
theorem meanValue_Lh {φ : ℍ → ℂ} (hφ : C2 φ) {s : ℂ}
    (heig : ∀ z, Lh (fun w : ℂ => φ (ofComplex w)) z = -(s * (1 - s)) * φ z)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {r : ℝ} (hr : 0 ≤ r) :
    circleMean φ g r = omega s r * φ (g • UpperHalfPlane.I) :=
  meanValue hφ (fun z => by rw [lap1_eq_neg_Lh, heig]; ring) hg hr

open scoped ContDiff in
/-- **The mean value property**, with Mathlib's Laplacian, in the form of constantterm/gln's `IsMaassForm`
(`smooth`, `laplace`). -/
theorem meanValue_laplacian {φ : ℍ → ℂ} (hsm : ContDiffOn ℝ ∞ (φ ∘ ofComplex) {z : ℂ | 0 < z.im}) {s : ℂ}
    (heig : ∀ z : ℍ, -(z.im : ℂ) ^ 2 * Laplacian.laplacian (φ ∘ ofComplex) (z : ℂ) = s * (1 - s) * φ z)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {r : ℝ} (hr : 0 ≤ r) :
    circleMean φ g r = omega s r * φ (g • UpperHalfPlane.I) := by
  have hc : C2 φ := hsm.of_le (WithTop.coe_le_coe.2 le_top)
  refine meanValue hc (fun z => ?_) hg hr
  rw [← heig z, lap1_second hc z, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply, Function.comp_def]

end RH.SelbergQuarter

#print axioms RH.SelbergQuarter.radialSol_mean
#print axioms RH.SelbergQuarter.meanValue
#print axioms RH.SelbergQuarter.meanValue_Lh
#print axioms RH.SelbergQuarter.meanValue_laplacian
#print axioms RH.SelbergQuarter.so2_eq_krot
