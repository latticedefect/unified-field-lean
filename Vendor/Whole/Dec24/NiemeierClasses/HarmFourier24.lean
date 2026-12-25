import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.SP24.QExpansionCoeff
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.Niemeier.DualSelf

/-!
# The Fourier transform of a Gaussian times `⟨v, e⟩²` on `ℝ²⁴`

Tom, 2026-12-24 (the Niemeier job; the rank-24 copy of `RH.WittSixteen.Harm`). For the theta series with a harmonic quadratic coefficient, Poisson
summation needs the Fourier transform of `v ↦ ⟨v, e⟩² exp(π i τ' ‖v‖²)`, `τ' = −1/τ`. Mathlib's
`SchwartzMap.lineDerivOp_fourier_eq` (the line derivative of `𝓕 f` is `𝓕` of `−2πi ⟨·, e⟩ f`), used twice on the Gaussian
kernel of the Sphere-Packing corpus (`thetaKernel`, rank-24 copy), turns it into the second line derivative of
`(τ/i)^12 exp(π i τ ‖ξ‖²)`, computed here by hand (`hasLineDerivAt_gauss`, `hasLineDerivAt_gauss1`):

`𝓕(⟨·, e⟩² g)(ξ) = (τ/i)^12 (τ² ⟨ξ, e⟩² − i τ ‖e‖²/(2π)) exp(π i τ ‖ξ‖²)` (`fourier_hK`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NiemeierClasses.Harm

open SPPort.SpherePacking.Dim24 SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open scoped RealInnerProductSpace SchwartzMap FourierTransform
open Complex LineDeriv SchwartzMap

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- The Fourier transform of the Gaussian kernel at `−1/τ` (the computation inside the corpus' `thetaSeries_transform_S`,
stated at every point). -/
theorem fourier_kernel {τ : ℂ} (hτ : 0 < τ.im) (ξ : ℝ²⁴) :
    𝓕 (thetaKernel (-1 / τ) (neg_one_div_im_pos hτ)) ξ =
      (τ / Complex.I) ^ (12 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  have hτ₁ : 0 < (-1 / τ).im := neg_one_div_im_pos (τ := τ) hτ
  let f : 𝓢(ℝ²⁴, ℂ) := thetaKernel (-1 / τ) hτ₁
  show 𝓕 (fun x : ℝ²⁴ => f x) ξ = _
  let τ₁ : ℂ := -1 / τ
  let b : ℂ := (Real.pi : ℂ) * (-Complex.I * τ₁)
  have hτ0 : τ ≠ 0 := by
    intro hτ0
    have hτ' := hτ
    simp [hτ0] at hτ'
  have hb' : b = (Real.pi : ℂ) * (Complex.I / τ) := by
    simp [b, τ₁, div_eq_mul_inv, mul_left_comm, mul_comm]
  have hb : 0 < b.re := by
    have : b.re = Real.pi * τ₁.im := by
      simp [b, τ₁, mul_left_comm, mul_comm]
    nlinarith [this, Real.pi_pos, hτ₁]
  have hgauss :
      𝓕 (fun x : ℝ²⁴ => Complex.exp (-b * ‖x‖ ^ 2)) ξ =
        (Real.pi / b) ^ (Module.finrank ℝ ℝ²⁴ / 2 : ℂ) *
          Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := by
    simpa using (fourier_gaussian_innerProductSpace (V := ℝ²⁴) hb ξ)
  have hf :
      (fun x : ℝ²⁴ => f x) = fun x : ℝ²⁴ => Complex.exp (-b * ‖x‖ ^ 2) := by
    funext x
    simp [f, thetaKernel_apply, τ₁, b, mul_assoc, mul_left_comm, mul_comm]
  have hπb : (Real.pi : ℂ) / b = τ / Complex.I := by
    calc
      (Real.pi : ℂ) / b
          = (Real.pi : ℂ) / ((Real.pi : ℂ) * (Complex.I / τ)) := by simp [hb']
      _ = 1 / (Complex.I / τ) := by
            field_simp [Real.pi_ne_zero]
      _ = τ / Complex.I := by
            field_simp [hτ0, Complex.I_ne_zero]
  have hexp :
      (-((Real.pi : ℂ) ^ 2) / b) = (Real.pi : ℂ) * Complex.I * τ := by
    calc
      -((Real.pi : ℂ) ^ 2) / b
          = -((Real.pi : ℂ) ^ 2) / ((Real.pi : ℂ) * (Complex.I / τ)) := by simp [hb']
      _ = -((Real.pi : ℂ)) / (Complex.I / τ) := by
            field_simp [Real.pi_ne_zero]
      _ = (Real.pi : ℂ) * Complex.I * τ := by
            field_simp [hτ0, Complex.I_ne_zero]
            ring_nf
            simp [Complex.I_sq]
  calc
    (𝓕 (fun x : ℝ²⁴ => f x) ξ)
        = (Real.pi / b) ^ ((Module.finrank ℝ ℝ²⁴ : ℂ) / 2) *
            Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := by
              simpa [hf] using hgauss
    _ = (Real.pi / b) ^ (12 : ℂ) *
            Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := by
              have h24 : (24 / 2 : ℂ) = (12 : ℂ) := by norm_num
              simp [h24]
    _ = ((τ / Complex.I) ^ (12 : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
          rw [hπb]
          have harg :
              (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) =
                (Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
            set X : ℂ := ((‖ξ‖ ^ 2 : ℝ) : ℂ)
            calc
              (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) = (-((Real.pi : ℂ) ^ 2) / b) * X := by
                simp [X, div_eq_mul_inv, mul_assoc, mul_comm]
              _ = ((Real.pi : ℂ) * Complex.I * τ) * X := by
                simpa [mul_assoc] using congrArg (fun z : ℂ => z * X) hexp
              _ = (Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
                simp [X, mul_assoc]
          rw [harg]

/-! ## Line derivatives of the Gaussian -/

/-- `ξ ↦ c exp(π i s ‖ξ‖²)`. -/
def gauss (c s : ℂ) (ξ : ℝ²⁴) : ℂ := c * Complex.exp ((Real.pi : ℂ) * Complex.I * s * ((‖ξ‖ ^ 2 : ℝ) : ℂ))

/-- Its line derivative along `e`. -/
def gauss1 (c s : ℂ) (e ξ : ℝ²⁴) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * s * ((⟪ξ, e⟫ : ℝ) : ℂ) * gauss c s ξ

theorem norm_add_smul_sq (ξ e : ℝ²⁴) (t : ℝ) :
    ‖ξ + t • e‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * t * ⟪ξ, e⟫ + t ^ 2 * ‖e‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem inner_add_smul (ξ e : ℝ²⁴) (t : ℝ) : ⟪ξ + t • e, e⟫ = ⟪ξ, e⟫ + t * ‖e‖ ^ 2 := by
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp

/-- The real polynomial `t ↦ ‖ξ + t e‖²` and its derivative at `0`. -/
theorem hasDerivAt_normsq (ξ e : ℝ²⁴) :
    HasDerivAt (fun t : ℝ => (((‖ξ‖ ^ 2 + 2 * t * ⟪ξ, e⟫ + t ^ 2 * ‖e‖ ^ 2 : ℝ)) : ℂ))
      (((2 * ⟪ξ, e⟫ : ℝ)) : ℂ) 0 := by
  have h : HasDerivAt (fun t : ℝ => ‖ξ‖ ^ 2 + 2 * t * ⟪ξ, e⟫ + t ^ 2 * ‖e‖ ^ 2) (2 * ⟪ξ, e⟫) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t * ⟪ξ, e⟫) (2 * 1 * ⟪ξ, e⟫) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const _
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * ‖e‖ ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 * ‖e‖ ^ 2) 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _
    have h3 := ((hasDerivAt_const (0 : ℝ) (‖ξ‖ ^ 2)).add h1).add h2
    exact h3.congr_deriv (by simp)
  exact h.ofReal_comp

theorem gauss_line (c s : ℂ) (ξ e : ℝ²⁴) :
    (fun t : ℝ => gauss c s (ξ + t • e)) = fun t : ℝ =>
      c * Complex.exp ((Real.pi : ℂ) * Complex.I * s *
        (((‖ξ‖ ^ 2 + 2 * t * ⟪ξ, e⟫ + t ^ 2 * ‖e‖ ^ 2 : ℝ)) : ℂ)) := by
  funext t
  rw [gauss, norm_add_smul_sq]

theorem hasLineDerivAt_gauss (c s : ℂ) (ξ e : ℝ²⁴) :
    HasLineDerivAt ℝ (gauss c s) (gauss1 c s e ξ) ξ e := by
  unfold HasLineDerivAt
  rw [gauss_line]
  have h := (((hasDerivAt_normsq ξ e).const_mul ((Real.pi : ℂ) * Complex.I * s)).cexp).const_mul c
  have e0 : ‖ξ‖ ^ 2 + 2 * (0 : ℝ) * ⟪ξ, e⟫ + (0 : ℝ) ^ 2 * ‖e‖ ^ 2 = ‖ξ‖ ^ 2 := by ring
  rw [e0] at h
  refine h.congr_deriv ?_
  simp only [gauss1, gauss]
  push_cast
  ring

theorem gauss1_line (c s : ℂ) (ξ e : ℝ²⁴) :
    (fun t : ℝ => gauss1 c s e (ξ + t • e)) = fun t : ℝ =>
      2 * (Real.pi : ℂ) * Complex.I * s * (((⟪ξ, e⟫ + t * ‖e‖ ^ 2 : ℝ)) : ℂ) *
        (c * Complex.exp ((Real.pi : ℂ) * Complex.I * s *
          (((‖ξ‖ ^ 2 + 2 * t * ⟪ξ, e⟫ + t ^ 2 * ‖e‖ ^ 2 : ℝ)) : ℂ))) := by
  funext t
  rw [gauss1, gauss, norm_add_smul_sq, inner_add_smul]

theorem hasLineDerivAt_gauss1 (c s : ℂ) (ξ e : ℝ²⁴) :
    HasLineDerivAt ℝ (gauss1 c s e)
      ((2 * (Real.pi : ℂ) * Complex.I * s * ((‖e‖ ^ 2 : ℝ) : ℂ) +
        (2 * (Real.pi : ℂ) * Complex.I * s * ((⟪ξ, e⟫ : ℝ) : ℂ)) ^ 2) * gauss c s ξ) ξ e := by
  unfold HasLineDerivAt
  rw [gauss1_line]
  have hlin : HasDerivAt (fun t : ℝ => (((⟪ξ, e⟫ + t * ‖e‖ ^ 2 : ℝ)) : ℂ)) (((1 * ‖e‖ ^ 2 : ℝ)) : ℂ) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (‖e‖ ^ 2)).const_add ⟪ξ, e⟫
    exact this.ofReal_comp
  have hg := (((hasDerivAt_normsq ξ e).const_mul ((Real.pi : ℂ) * Complex.I * s)).cexp).const_mul c
  have h := (hlin.const_mul (2 * (Real.pi : ℂ) * Complex.I * s)).mul hg
  have e0 : ‖ξ‖ ^ 2 + 2 * (0 : ℝ) * ⟪ξ, e⟫ + (0 : ℝ) ^ 2 * ‖e‖ ^ 2 = ‖ξ‖ ^ 2 := by ring
  have e1 : ⟪ξ, e⟫ + (0 : ℝ) * ‖e‖ ^ 2 = ⟪ξ, e⟫ := by ring
  rw [e0, e1] at h
  refine h.congr_deriv ?_
  simp only [gauss]
  push_cast
  ring

/-! ## The weighted kernel and its Fourier transform -/

/-- `v ↦ ⟨v, e⟩²`. -/
def wt (e : ℝ²⁴) : ℝ²⁴ → ℝ := fun v => ⟪v, e⟫ ^ 2

theorem inner_temperate (e : ℝ²⁴) : (fun v : ℝ²⁴ => ⟪v, e⟫).HasTemperateGrowth :=
  ((innerSL ℝ).flip e).hasTemperateGrowth

theorem wt_temperate (e : ℝ²⁴) : (wt e).HasTemperateGrowth := by
  have h := (inner_temperate e).mul (inner_temperate e)
  have hw : wt e = (fun v : ℝ²⁴ => ⟪v, e⟫) * fun v : ℝ²⁴ => ⟪v, e⟫ := by
    funext v
    simp [wt, sq]
  rw [hw]
  exact h

/-- The Gaussian kernel at `−1/τ` times `⟨v, e⟩²`, as a Schwartz map. -/
def hK {τ : ℂ} (hτ : 0 < τ.im) (e : ℝ²⁴) : 𝓢(ℝ²⁴, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (wt e) (thetaKernel (-1 / τ) (neg_one_div_im_pos hτ))

theorem hK_apply {τ : ℂ} (hτ : 0 < τ.im) (e v : ℝ²⁴) :
    hK hτ e v = ((⟪v, e⟫ ^ 2 : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 / τ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) := by
  rw [hK, SchwartzMap.smulLeftCLM_apply_apply (wt_temperate e), thetaKernel_apply]
  simp [wt, Complex.real_smul]

/-- **`𝓕(⟨·, e⟩² g)(ξ) = (τ/i)^12 (τ² ⟨ξ, e⟩² − i τ ‖e‖²/(2π)) exp(π i τ ‖ξ‖²)`.** -/
theorem fourier_hK {τ : ℂ} (hτ : 0 < τ.im) (e ξ : ℝ²⁴) :
    𝓕 (hK hτ e) ξ = (τ / Complex.I) ^ (12 : ℂ) *
      ((τ ^ 2 * ((⟪ξ, e⟫ : ℝ) : ℂ) ^ 2 - Complex.I * τ * ((‖e‖ ^ 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) := by
  set g := thetaKernel (-1 / τ) (neg_one_div_im_pos hτ) with hg
  set cst : ℂ := (τ / Complex.I) ^ (12 : ℂ)
  have hF : ((𝓕 g : 𝓢(ℝ²⁴, ℂ)) : ℝ²⁴ → ℂ) = gauss cst τ := by
    funext η
    rw [fourier_kernel hτ η, gauss]
  have h1 : ∂_{e} (𝓕 g) = 𝓕 (-(2 * (Real.pi : ℂ) * Complex.I) • smulLeftCLM ℂ (inner ℝ · e) g) :=
    lineDerivOp_fourier_eq g e
  have hF1 : ((∂_{e} (𝓕 g : 𝓢(ℝ²⁴, ℂ)) : 𝓢(ℝ²⁴, ℂ)) : ℝ²⁴ → ℂ) = gauss1 cst τ e := by
    funext η
    rw [lineDerivOp_apply, hF, (hasLineDerivAt_gauss cst τ η e).lineDeriv]
  have h2 : ∂_{e} (∂_{e} (𝓕 g)) =
      𝓕 (-(2 * (Real.pi : ℂ) * Complex.I) • smulLeftCLM ℂ (inner ℝ · e)
        (-(2 * (Real.pi : ℂ) * Complex.I) • smulLeftCLM ℂ (inner ℝ · e) g)) := by
    rw [h1, lineDerivOp_fourier_eq]
  have h3 : (-(2 * (Real.pi : ℂ) * Complex.I) • smulLeftCLM ℂ (inner ℝ · e)
        (-(2 * (Real.pi : ℂ) * Complex.I) • smulLeftCLM ℂ (inner ℝ · e) g)) =
      (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 • hK hτ e := by
    ext v
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (inner_temperate e), hK, g,
      SchwartzMap.smulLeftCLM_apply_apply (wt_temperate e), wt, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have h4 : (∂_{e} (∂_{e} (𝓕 g))) ξ =
      (2 * (Real.pi : ℂ) * Complex.I * τ * ((‖e‖ ^ 2 : ℝ) : ℂ) +
        (2 * (Real.pi : ℂ) * Complex.I * τ * ((⟪ξ, e⟫ : ℝ) : ℂ)) ^ 2) * gauss cst τ ξ := by
    rw [lineDerivOp_apply, hF1, (hasLineDerivAt_gauss1 cst τ ξ e).lineDeriv]
  rw [h2, h3, FourierSMul.fourier_smul, smul_apply, smul_eq_mul] at h4
  have hne : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact pow_ne_zero _ (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero this) Complex.I_ne_zero))
  apply mul_left_cancel₀ hne
  rw [h4, gauss]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hu : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hpi
  set E := Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
  set n : ℂ := ((‖e‖ ^ 2 : ℝ) : ℂ)
  linear_combination (2 * (Real.pi : ℂ) * τ * n * E * cst * Complex.I) * Complex.I_sq +
    (2 * (Real.pi : ℂ) * τ * n * E * cst * Complex.I ^ 3) * hu

end RH.NiemeierClasses.Harm

#print axioms RH.NiemeierClasses.Harm.fourier_kernel
#print axioms RH.NiemeierClasses.Harm.hasLineDerivAt_gauss
#print axioms RH.NiemeierClasses.Harm.hasLineDerivAt_gauss1
#print axioms RH.NiemeierClasses.Harm.hK_apply
#print axioms RH.NiemeierClasses.Harm.fourier_hK
