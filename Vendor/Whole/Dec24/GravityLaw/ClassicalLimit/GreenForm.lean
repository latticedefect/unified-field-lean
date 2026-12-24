import Vendor.Whole.Dec22.HartnollAdelic.WaveLambda
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Green's form of two eigenfunctions on the upper half plane

For `U, R` on the upper half plane, `wform U R = R ⋆dU − U ⋆dR`. If `R ΔU = U ΔR` it is closed, so it has a primitive on the
half plane (`exists_primitive`), and it is natural under holomorphic maps (`pull`).

`Rk a s z = (Im z/|z − a|²)^s`, `a` real, has the eigenvalue `s(1 − s)` of the hyperbolic Laplacian (`lapl_Rk`), and so has an
odd Hecke wave (`lapl_wave`).

On the proof path: integrated over the ideal triangle `(−1, 0, ∞)` the form of a wave and `Rk` gives the three-term relation of
the wave's period function, which is the eigenvalue equation of Mayer's transfer operator.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology ContDiff
open Complex Set Filter RH.BilliardBound

/-- Multiplication by `−i`, real linear. -/
def rot : ℂ →L[ℝ] ℂ := (-I) • ContinuousLinearMap.id ℝ ℂ

@[simp] theorem rot_apply (v : ℂ) : rot v = -I * v := by simp [rot]

/-- **Green's form** `R ⋆dU − U ⋆dR`. -/
def wform (U R : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  R z • (fderiv ℝ U z).comp rot - U z • (fderiv ℝ R z).comp rot

theorem wform_apply (U R : ℂ → ℂ) (z v : ℂ) :
    wform U R z v = R z * fderiv ℝ U z (-I * v) - U z * fderiv ℝ R z (-I * v) := by
  simp [wform]

/-- The Laplacian `∂ₓ² + ∂ᵧ²`. -/
def lapl (U : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ (fderiv ℝ U) z 1 1 + fderiv ℝ (fderiv ℝ U) z I I

theorem convex_upper : Convex ℝ upper := convex_halfSpace_im_gt 0

section
variable {U R : ℂ → ℂ}

theorem c1_fderiv (hU : ContDiffOn ℝ 2 U upper) : ContDiffOn ℝ 1 (fderiv ℝ U) upper :=
  hU.fderiv_of_isOpen isOpen_upper (by norm_num)

theorem fderiv_diffAt (hU : ContDiffOn ℝ 2 U upper) {z : ℂ} (hz : z ∈ upper) : DifferentiableAt ℝ (fderiv ℝ U) z :=
  ((c1_fderiv hU).differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hz)

theorem diffAt_of_c2 (hU : ContDiffOn ℝ 2 U upper) {z : ℂ} (hz : z ∈ upper) : DifferentiableAt ℝ U z :=
  (hU.differentiableOn two_ne_zero).differentiableAt (isOpen_upper.mem_nhds hz)

theorem symm2 (hU : ContDiffOn ℝ 2 U upper) {z : ℂ} (hz : z ∈ upper) (u v : ℂ) :
    fderiv ℝ (fderiv ℝ U) z u v = fderiv ℝ (fderiv ℝ U) z v u :=
  ((hU.contDiffAt (isOpen_upper.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq u v

theorem hasFDerivAt_wform (hU : ContDiffOn ℝ 2 U upper) (hR : ContDiffOn ℝ 2 R upper) {z : ℂ} (hz : z ∈ upper) (v : ℂ) :
    HasFDerivAt (fun w => wform U R w v)
      (R z • (fderiv ℝ (fderiv ℝ U) z).flip (-I * v) + (fderiv ℝ U z (-I * v)) • fderiv ℝ R z -
        (U z • (fderiv ℝ (fderiv ℝ R) z).flip (-I * v) + (fderiv ℝ R z (-I * v)) • fderiv ℝ U z)) z := by
  have h1 : ∀ {V : ℂ → ℂ}, ContDiffOn ℝ 2 V upper →
      HasFDerivAt (fun w => fderiv ℝ V w (-I * v)) ((fderiv ℝ (fderiv ℝ V) z).flip (-I * v)) z := fun {V} hV => by
    have := (fderiv_diffAt hV hz).hasFDerivAt.clm_apply (hasFDerivAt_const (-I * v) z)
    convert! this using 1
    ext u; simp
  have h2 := ((diffAt_of_c2 hR hz).hasFDerivAt.mul (h1 hU)).sub ((diffAt_of_c2 hU hz).hasFDerivAt.mul (h1 hR))
  simp_rw [wform_apply]
  exact h2

theorem wform_differentiableOn (hU : ContDiffOn ℝ 2 U upper) (hR : ContDiffOn ℝ 2 R upper) :
    DifferentiableOn ℝ (wform U R) upper := by
  have hc : ∀ {V : ℂ → ℂ}, ContDiffOn ℝ 2 V upper → DifferentiableOn ℝ (fun z => (fderiv ℝ V z).comp rot) upper :=
    fun hV => ((c1_fderiv hV).differentiableOn one_ne_zero).clm_comp (differentiableOn_const _)
  exact ((hR.differentiableOn two_ne_zero).smul (hc hU)).sub ((hU.differentiableOn two_ne_zero).smul (hc hR))

/-- **The form is closed** when `R ΔU = U ΔR`, so it has a primitive on the half plane. -/
theorem exists_primitive (hU : ContDiffOn ℝ 2 U upper) (hR : ContDiffOn ℝ 2 R upper)
    (h : ∀ z ∈ upper, R z * lapl U z = U z * lapl R z) :
    ∃ F : ℂ → ℂ, ∀ z ∈ upper, HasFDerivAt F (wform U R z) z := by
  refine convex_upper.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_upper (wform_differentiableOn hU hR) ?_
  intro z hz x y
  have hω := ((wform_differentiableOn hU hR).differentiableAt (isOpen_upper.mem_nhds hz)).hasFDerivAt
  have e : ∀ u v, fderiv ℝ (wform U R) z u v =
      (R z * fderiv ℝ (fderiv ℝ U) z u (-I * v) + fderiv ℝ U z (-I * v) * fderiv ℝ R z u) -
        (U z * fderiv ℝ (fderiv ℝ R) z u (-I * v) + fderiv ℝ R z (-I * v) * fderiv ℝ U z u) := by
    intro u v
    have h1 := hω.clm_apply (hasFDerivAt_const v z)
    have h2 := h1.unique (hasFDerivAt_wform hU hR hz v)
    have h3 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h2
    simpa using h3
  -- expand in the basis `1, i`
  have hb : ∀ (L : ℂ →L[ℝ] ℂ) (v : ℂ), L v = v.re * L 1 + v.im * L I := by
    intro L v
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]; simp
  have hb2 : ∀ (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (u v : ℂ), B u v =
      u.re * (v.re * B 1 1 + v.im * B 1 I) + u.im * (v.re * B I 1 + v.im * B I I) := by
    intro B u v
    have h1 : B u = u.re • B 1 + u.im • B I := by
      conv_lhs => rw [show u = u.re • (1 : ℂ) + u.im • I by apply Complex.ext <;> simp]
      rw [map_add, map_smul, map_smul]
    rw [h1]
    simp only [add_apply, smul_apply]
    rw [hb (B 1) v, hb (B I) v]; simp; ring
  have hl := h z hz
  simp only [lapl] at hl
  have s1 := symm2 hU hz 1 I
  have s2 := symm2 hR hz 1 I
  rw [e, e, hb2 _ x, hb2 _ y, hb2 _ x, hb2 _ y, hb (fderiv ℝ U z) (-I * y), hb (fderiv ℝ U z) (-I * x),
    hb (fderiv ℝ R z) (-I * y), hb (fderiv ℝ R z) (-I * x), hb (fderiv ℝ U z) x, hb (fderiv ℝ U z) y,
    hb (fderiv ℝ R z) x, hb (fderiv ℝ R z) y, s1, s2]
  simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, zero_add, neg_neg, Complex.ofReal_neg]
  linear_combination ((x.re : ℂ) * y.im - x.im * y.re) * hl

/-- **Naturality**: a primitive of `wform U R` composed with a holomorphic self-map `γ` of the half plane is a primitive of
`wform (U ∘ γ) (R ∘ γ)`. -/
theorem pull (hU : ContDiffOn ℝ 2 U upper) (hR : ContDiffOn ℝ 2 R upper) {F : ℂ → ℂ}
    (hF : ∀ z ∈ upper, HasFDerivAt F (wform U R z) z) {γ : ℂ → ℂ} {z γ' : ℂ} (hγ : HasDerivAt γ γ' z) (hm : γ z ∈ upper)
    {U' R' : ℂ → ℂ} (hU' : U' =ᶠ[𝓝 z] U ∘ γ) (hR' : R' =ᶠ[𝓝 z] R ∘ γ) :
    HasFDerivAt (F ∘ γ) (wform U' R' z) z := by
  have hγr : HasFDerivAt γ ((ContinuousLinearMap.toSpanSingleton ℂ γ').restrictScalars ℝ) z :=
    hγ.hasFDerivAt.restrictScalars ℝ
  have h1 := (hF _ hm).comp z hγr
  have hd : ∀ {V V' : ℂ → ℂ}, ContDiffOn ℝ 2 V upper → V' =ᶠ[𝓝 z] V ∘ γ → ∀ v, fderiv ℝ V' z v = fderiv ℝ V (γ z) (v * γ') := by
    intro V V' hV he v
    rw [he.fderiv_eq, ((diffAt_of_c2 hV hm).hasFDerivAt.comp z hγr).fderiv]
    simp
  convert! h1 using 1
  ext v
  · rw [wform_apply, hd hU hU', hd hR hR', hU'.self_of_nhds, hR'.self_of_nhds]
    simp [wform_apply, mul_assoc]

end

/-! ## The kernel `(Im z/|z − a|²)^s` -/

/-- `Im z/|z − a|²`. -/
def hk (a : ℝ) (z : ℂ) : ℝ := z.im / ((z.re - a) ^ 2 + z.im ^ 2)

/-- **The kernel** `(Im z/|z − a|²)^s`. -/
def Rk (a : ℝ) (s : ℂ) (z : ℂ) : ℂ := (hk a z : ℂ) ^ s

theorem den_pos (a : ℝ) {z : ℂ} (hz : z ∈ upper) : 0 < (z.re - a) ^ 2 + z.im ^ 2 := by
  have : 0 < z.im := hz
  positivity

theorem hk_pos (a : ℝ) {z : ℂ} (hz : z ∈ upper) : 0 < hk a z := div_pos hz (den_pos a hz)

/-- The logarithm of `hk`. -/
def Lk (a : ℝ) (z : ℂ) : ℝ := Real.log z.im - Real.log ((z.re - a) ^ 2 + z.im ^ 2)

theorem Rk_eq (a : ℝ) (s : ℂ) {z : ℂ} (hz : z ∈ upper) : Rk a s z = cexp (s * (Lk a z : ℂ)) := by
  have h1 := hk_pos a hz
  rw [Rk, Complex.cpow_def_of_ne_zero (by exact_mod_cast h1.ne'), ← Complex.ofReal_log h1.le, hk,
    Real.log_div (ne_of_gt hz) (den_pos a hz).ne', mul_comm]
  rfl

theorem contDiffOn_Lk (a : ℝ) : ContDiffOn ℝ ∞ (Lk a) upper := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have h2 : ContDiff ℝ ∞ (fun z : ℂ => (z.re - a) ^ 2 + z.im ^ 2) :=
    ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add (h1.pow 2)
  exact (h1.contDiffOn.log fun z hz => ne_of_gt hz).sub (h2.contDiffOn.log fun z hz => (den_pos a hz).ne')

theorem contDiffOn_Rk (a : ℝ) (s : ℂ) : ContDiffOn ℝ ∞ (Rk a s) upper := by
  have h1 : ContDiffOn ℝ ∞ (fun z => cexp (s * (Lk a z : ℂ))) upper :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_Lk a))).cexp
  exact h1.congr fun z hz => Rk_eq a s hz

/-- The differential of the logarithm. -/
def dLk (a : ℝ) (z v : ℂ) : ℝ := v.im / z.im - 2 * ((z.re - a) * v.re + z.im * v.im) / ((z.re - a) ^ 2 + z.im ^ 2)

theorem hasFDerivAt_Lk (a : ℝ) {z : ℂ} (hz : z ∈ upper) (v : ℂ) : fderiv ℝ (Lk a) z v = dLk a z v := by
  have h1 : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have h3 := ((h2.sub_const a).pow 2).add (h1.pow 2)
  have h4 := (h1.log (ne_of_gt hz)).sub (h3.log (den_pos a hz).ne')
  have h5 : fderiv ℝ (Lk a) z = _ := h4.fderiv
  rw [h5, dLk]
  simp
  field_simp

theorem fderiv_Rk (a : ℝ) (s : ℂ) {z : ℂ} (hz : z ∈ upper) (v : ℂ) :
    fderiv ℝ (Rk a s) z v = s * (dLk a z v : ℂ) * Rk a s z := by
  have h1 : HasFDerivAt (Lk a) (fderiv ℝ (Lk a) z) z :=
    (((contDiffOn_Lk a).differentiableOn (by simp)).differentiableAt (isOpen_upper.mem_nhds hz)).hasFDerivAt
  have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp z h1).const_mul s).cexp
  have h3 : Rk a s =ᶠ[𝓝 z] fun z => cexp (s * (Lk a z : ℂ)) := by
    filter_upwards [isOpen_upper.mem_nhds hz] with w hw using Rk_eq a s hw
  rw [h3.fderiv_eq, show fderiv ℝ (fun z => cexp (s * (Lk a z : ℂ))) z = _ from h2.fderiv, Rk_eq a s hz]
  simp [hasFDerivAt_Lk a hz]
  ring

/-- A second derivative along a line. -/
theorem fderiv2_eq {V : ℂ → ℂ} (hV : ContDiffOn ℝ 2 V upper) {z : ℂ} (hz : z ∈ upper) (u v : ℂ) {g : ℂ → ℂ} {d : ℂ}
    (hg : ∀ w ∈ upper, fderiv ℝ V w v = g w) (hd : HasDerivAt (fun t : ℝ => g (z + t * u)) d 0) :
    fderiv ℝ (fderiv ℝ V) z u v = d := by
  have h1 := (fderiv_diffAt hV hz).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have h2 : HasFDerivAt g (fderiv ℝ (fun w => fderiv ℝ V w v) z) z := by
    rw [h1.fderiv]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upper.mem_nhds hz] with w hw using (hg w hw).symm
  have h3 : HasDerivAt (fun t : ℝ => z + t * u) u 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add z
  have h4 : HasFDerivAt g (fderiv ℝ (fun w => fderiv ℝ V w v) z) (z + ((0 : ℝ) : ℂ) * u) := by simpa using h2
  have h5 := (h4.comp_hasDerivAt (0 : ℝ) h3).unique hd
  rw [← h5, h1.fderiv]
  simp

/-- **The kernel is an eigenfunction**: `y² (∂ₓ² + ∂ᵧ²) R = s(s − 1) R`. -/
theorem lapl_Rk (a : ℝ) (s : ℂ) {z : ℂ} (hz : z ∈ upper) : lapl (Rk a s) z = s * (s - 1) / (z.im : ℂ) ^ 2 * Rk a s z := by
  have hC : ContDiffOn ℝ 2 (Rk a s) upper := (contDiffOn_Rk a s).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hy : 0 < z.im := hz
  have hy' : (z.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hN := den_pos a hz
  have hN' : ((z.re - a : ℂ) ^ 2 + (z.im : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hN.ne'
  have hRd : ∀ u : ℂ, HasDerivAt (fun t : ℝ => Rk a s (z + t * u)) (s * (dLk a z u : ℂ) * Rk a s z) 0 := by
    intro u
    have h3 : HasDerivAt (fun t : ℝ => z + t * u) u 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add z
    have h4 : HasFDerivAt (Rk a s) (fderiv ℝ (Rk a s) z) (z + ((0 : ℝ) : ℂ) * u) := by
      simpa using (diffAt_of_c2 hC hz).hasFDerivAt
    rw [← fderiv_Rk a s hz]
    exact h4.comp_hasDerivAt (0 : ℝ) h3
  -- the derivatives of the logarithmic differential
  have hx : HasDerivAt (fun t : ℝ => dLk a (z + t * (1 : ℂ)) 1)
      (-2 / ((z.re - a) ^ 2 + z.im ^ 2) + 4 * (z.re - a) ^ 2 / ((z.re - a) ^ 2 + z.im ^ 2) ^ 2) 0 := by
    have e : (fun t : ℝ => dLk a (z + t * (1 : ℂ)) 1) =
        fun t : ℝ => -(2 * (z.re + t - a)) / ((z.re + t - a) ^ 2 + z.im ^ 2) := by
      funext t; simp [dLk]; ring
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => z.re + t - a) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add z.re).sub_const a
    have h2 := (h1.const_mul 2).neg.div ((h1.pow 2).add_const (z.im ^ 2)) (by simpa using hN.ne')
    convert! h2 using 1
    simp
    field_simp
    ring
  have hyy : HasDerivAt (fun t : ℝ => dLk a (z + t * I) I)
      (-1 / z.im ^ 2 - 2 / ((z.re - a) ^ 2 + z.im ^ 2) + 4 * z.im ^ 2 / ((z.re - a) ^ 2 + z.im ^ 2) ^ 2) 0 := by
    have e : (fun t : ℝ => dLk a (z + t * I) I) =
        fun t : ℝ => 1 / (z.im + t) - 2 * (z.im + t) / ((z.re - a) ^ 2 + (z.im + t) ^ 2) := by
      funext t; simp [dLk]
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => z.im + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add z.im
    have h2 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 (by simpa using hy.ne')).sub
      ((h1.const_mul 2).div ((h1.pow 2).const_add ((z.re - a) ^ 2)) (by simpa using hN.ne'))
    convert! h2 using 1
    simp
    field_simp
    ring
  have hxx := fderiv2_eq hC hz 1 1 (g := fun w => s * (dLk a w 1 : ℂ) * Rk a s w) (fun w hw => fderiv_Rk a s hw 1)
    ((hx.ofReal_comp.const_mul s).mul (hRd 1))
  have hII := fderiv2_eq hC hz I I (g := fun w => s * (dLk a w I : ℂ) * Rk a s w) (fun w hw => fderiv_Rk a s hw I)
    ((hyy.ofReal_comp.const_mul s).mul (hRd I))
  rw [lapl, hxx, hII]
  simp [dLk]
  field_simp
  ring

/-- **The wave is an eigenfunction with the same eigenvalue.** -/
theorem lapl_wave {ψ : ℂ → ℂ} {s : ℂ} (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hlap : ∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) {z : ℂ} (hz : z ∈ upper) :
    lapl ψ z = s * (s - 1) / (z.im : ℂ) ^ 2 * ψ z := by
  have hC : ContDiffOn ℝ 2 ψ upper := by exact_mod_cast hsm 2
  have h1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast hsm 1
  have hy : 0 < z.im := hz
  have hy' : (z.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have ez : ((z.re : ℂ) + (z.im : ℂ) * I) = z := Complex.re_add_im z
  have hd2 : ∀ u v : ℂ, HasDerivAt (fun t : ℝ => fderiv ℝ ψ (z + t * u) v) (fderiv ℝ (fderiv ℝ ψ) z u v) 0 := by
    intro u v
    have h2 := (fderiv_diffAt hC hz).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    have h3 : HasDerivAt (fun t : ℝ => z + t * u) u 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add z
    have h4 := h2
    rw [show z = z + ((0 : ℝ) : ℂ) * u by simp] at h4
    have h5 := h4.comp_hasDerivAt (0 : ℝ) h3
    convert! h5 using 1
    simp
  have hx : pxx ψ (z.re, z.im) = fderiv ℝ (fderiv ℝ ψ) z 1 1 := by
    have h2 : HasDerivAt (fun x : ℝ => px ψ (x, z.im)) (fderiv ℝ (fderiv ℝ ψ) z 1 1) z.re := by
      have h3 := HasDerivAt.comp_sub_const z.re z.re (f := fun t : ℝ => fderiv ℝ ψ (z + t * (1 : ℂ)) 1)
        (by rw [sub_self]; exact hd2 1 1)
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      show px ψ (x, z.im) = fderiv ℝ ψ (z + ((x - z.re : ℝ) : ℂ) * 1) 1
      rw [px_eq h1 (p := (x, z.im)) hy,
        show (x : ℂ) + (z.im : ℂ) * I = z + ((x - z.re : ℝ) : ℂ) * 1 by push_cast; linear_combination ez]
    exact h2.deriv
  have hyy : pyy ψ (z.re, z.im) = fderiv ℝ (fderiv ℝ ψ) z I I := by
    have h2 : HasDerivAt (fun y : ℝ => py ψ (z.re, y)) (fderiv ℝ (fderiv ℝ ψ) z I I) z.im := by
      have h3 := HasDerivAt.comp_sub_const z.im z.im (f := fun t : ℝ => fderiv ℝ ψ (z + t * I) I)
        (by rw [sub_self]; exact hd2 I I)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hy] with y hy0
      show py ψ (z.re, y) = fderiv ℝ ψ (z + ((y - z.im : ℝ) : ℂ) * I) I
      rw [py_eq h1 (p := (z.re, y)) hy0,
        show (z.re : ℂ) + (y : ℂ) * I = z + ((y - z.im : ℝ) : ℂ) * I by push_cast; linear_combination ez]
    exact h2.deriv
  have h2 := hlap ⟨z, hz⟩
  have h3 := hypLap_eq ψ (z.re, z.im)
  simp only [ez] at h3
  change RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z at h2
  rw [h3, hx, hyy, RH.SelbergHalf.lap] at h2
  rw [lapl]
  push_cast at h2
  field_simp
  linear_combination -h2

end RH.GravityLaw.ClassicalLimit
