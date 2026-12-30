import Theorems.Thm_RH_Paths_Scattering_eisensteinE_constantTerm
import Theorems.Thm_RH_Paths_Scattering_isPole_phi_iff
import Theorems.Thm_RH_Paths_Scattering_rh_iff_resonances_quarter
import Vendor.Whole.Dec27.SyntheticRR.GenericHP
import Vendor.Whole.Dec29.RHPhysics.RHPhysics

/-!
# The generator from the lattices alone: the resonances of the space of lattices are the zeros of `ζ`

Tom, 2026-12-30: "now build the generator from the lattices alone".

`LatticeHP.lean` built the operator on the zeros of `L`-functions once they were known. Here the spectrum is **defined** from the
space of two-dimensional lattices alone and **proved** to be the zeros of `ζ`.

**The lattice side.** `RH.Paths.Scattering.eisensteinE s z = ½ Σ y^s/|cz + d|^{2s}` over the primitive vectors `(c, d)` of the
lattice `ℤ + zℤ`: a sum over lattice vectors, nothing else. Its constant term is `y^s + φ(s) y^{1−s}` (`eisensteinE_constantTerm`,
`Re s > 1`), so the scattering coefficient of the space of lattices can be read off the lattice sum: `latticeCoeff`, equal to
`φ(s) = ξ(2s − 1)/ξ(2s)` (**`latticeCoeff_eq`**), and any analytic continuation of it is `φ` wherever both are analytic
(**`continuation_unique`**, the identity theorem). Its resonances, the poles of `φ` in `0 < Re s < ½`, are `Res`.

**The spectrum is the zeros.**
* **`resEquiv`**: the resonances are the nontrivial zeros of `ζ`, halved: `s ↦ 2s` (`RH.Paths.Scattering.isPole_phi_iff`).
* `res_quarter`: every resonance has `Re s = ¼` (`rh_iff_resonances_quarter` with the tree's RH, `RH.Physics.rh`).
* **`lattice_generator`**: the self-adjoint generator on `ℓ²` over the resonances, the ordinate `2 Im s`, has exactly the
  eigenvalues `t` with `½ + it` a nontrivial zero of `ζ` (`RH.SyntheticRR.Generic.gGen`, `gGen_isSelfAdjoint`).
* **`lp_eigenmode`**, **`lp_decay`**: the Lax–Phillips-type semigroup `Z(t) = e^{−t/4} e^{itA'}` (`A'` the generator with the ordinate
  `Im s`) has each resonance `s` as an eigenmode with eigenvalue `e^{(s − ½)t}`, the eigenvalues that Lax and Phillips's generator
  for the modular surface has (`RH.Paths.Scattering.LaxPhillips.ModularSpectrum`), and every mode dies at the one rate `¼`.

**What it teaches.** The zeros of `ζ` are where the space of lattices fails to scatter freely: the poles of its scattering
coefficient, defined by summing over lattice vectors. Once they are defined that way, the generator is forced: a self-adjoint
operator with pure point spectrum is, up to unitary equivalence, multiplication by its eigenvalues on `ℓ²`, so its content is
where the spectrum comes from, and here it comes from the lattices.

**What is not here.** Lax and Phillips's own system: the space of automorphic wave data on the space of lattices, the wave group
and its outgoing and incoming subspaces, whose compression has these eigenvalues. The tree keeps that identification as the
named property `ModularSpectrum` (Lax–Phillips 1976, Pavlov–Faddeev). The operator here acts on `ℓ²` over the resonances, not on
functions on lattices.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LatticeGenerator

open Complex RH.Paths.Scattering RH.SyntheticRR.Generic Filter Topology

/-! ## The scattering coefficient, read off the lattice sum -/

/-- **The scattering coefficient of the space of lattices**: the constant term of the lattice sum, less `y^s`, over `y^{1−s}`. -/
def latticeCoeff (s : ℂ) (y : ℝ) : ℂ :=
  ((∫ x in (0 : ℝ)..1, eisensteinE s (x + y * I)) - (y : ℂ) ^ s) / (y : ℂ) ^ (1 - s)

theorem cpow_ne_zero_of_pos {y : ℝ} (hy : 0 < y) (w : ℂ) : (y : ℂ) ^ w ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, norm_zero] at this
  exact (Real.rpow_pos_of_pos hy _).ne' this

/-- **It is `φ`**: the lattice sum's coefficient is `ξ(2s − 1)/ξ(2s)`, for every height `y`. -/
theorem latticeCoeff_eq {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) : latticeCoeff s y = phi s := by
  rw [latticeCoeff, eisensteinE_constantTerm hs hy, add_sub_cancel_left, mul_div_assoc,
    div_self (cpow_ne_zero_of_pos hy _), mul_one]

/-- **Any continuation of the lattice coefficient is `φ`**, on every connected open set where both are analytic and that reaches
`Re s > 1`. -/
theorem continuation_unique {U : Set ℂ} (hc : IsPreconnected U) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F U)
    (hφ : AnalyticOnNhd ℂ phi U) {s₀ : ℂ} (hs₀ : s₀ ∈ U) (h1 : 1 < s₀.re)
    (hagree : ∀ s : ℂ, 1 < s.re → F s = latticeCoeff s 1) : Set.EqOn F phi U := by
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : F =ᶠ[𝓝 s₀] phi := by
    filter_upwards [hopen.mem_nhds h1] with s hs
    rw [hagree s hs, latticeCoeff_eq hs one_pos]
  exact hF.eqOn_of_preconnected_of_eventuallyEq hφ hc hs₀ heq

/-! ## The resonances are the zeros -/

theorem two_mul_re (z : ℂ) : (2 * z).re = 2 * z.re := by simp [Complex.mul_re]

theorem two_mul_im (z : ℂ) : (2 * z).im = 2 * z.im := by simp [Complex.mul_im]

/-- **The resonances of the space of lattices**: the poles of its scattering coefficient in `0 < Re s < ½`. -/
def Res : Type := {s : ℂ // 0 < s.re ∧ s.re < 1 / 2 ∧ IsPole phi s}

/-- **Every resonance is on `Re s = ¼`.** -/
theorem res_quarter (r : Res) : r.1.re = 1 / 4 :=
  rh_iff_resonances_quarter.1 RH.Physics.rh r.1 r.2.1 r.2.2.1 r.2.2.2

/-- **The resonances are the nontrivial zeros of `ζ`, halved.** -/
def resEquiv : Res ≃ {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} where
  toFun r := ⟨2 * r.1, (isPole_phi_iff r.2.1 r.2.2.1).1 r.2.2.2, by
    rw [two_mul_re]; linarith [r.2.1], by rw [two_mul_re]; linarith [r.2.2.1]⟩
  invFun ρ := ⟨ρ.1 / 2, by rw [Complex.div_ofNat_re]; linarith [ρ.2.2.1], by
    rw [Complex.div_ofNat_re]; linarith [ρ.2.2.2], by
    have h0 : 0 < (ρ.1 / 2).re := by rw [Complex.div_ofNat_re]; linarith [ρ.2.2.1]
    have h1 : (ρ.1 / 2).re < 1 / 2 := by rw [Complex.div_ofNat_re]; linarith [ρ.2.2.2]
    rw [isPole_phi_iff h0 h1, mul_div_cancel₀ _ two_ne_zero]
    exact ρ.2.1⟩
  left_inv r := Subtype.ext (by simp only; ring)
  right_inv ρ := Subtype.ext (by simp only; ring)

/-! ## The generator -/

/-- The ordinate `2 Im s` of the zero `2s` a resonance `s` stands for. -/
def ordRes (r : Res) : ℝ := 2 * r.1.im

/-- **The generator from the lattices**: self-adjoint on `ℓ²` over the resonances, its eigenvalues exactly the `t` with `½ + it`
a nontrivial zero of `ζ`. -/
theorem lattice_generator :
    IsSelfAdjoint (gGen ordRes) ∧
      ∀ t : ℝ, GIsEigenvalue ordRes t ↔
        ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ = 1 / 2 + t * Complex.I := by
  refine ⟨gGen_isSelfAdjoint ordRes, fun t => (gIsEigenvalue_iff (ord := ordRes) t).trans ⟨?_, ?_⟩⟩
  · rintro ⟨r, hr⟩
    obtain ⟨hz, h0, h1⟩ := (resEquiv r).2
    refine ⟨2 * r.1, hz, h0, h1, ?_⟩
    apply Complex.ext
    · rw [two_mul_re, res_quarter r]; norm_num
    · rw [two_mul_im]; simp [← hr, ordRes]
  · rintro ⟨ρ, hz, h0, h1, hρ⟩
    refine ⟨resEquiv.symm ⟨ρ, hz, h0, h1⟩, ?_⟩
    show 2 * (ρ / 2).im = t
    rw [Complex.div_ofNat_im, hρ]; simp; ring

/-! ## The Lax–Phillips-type semigroup -/

/-- **The semigroup on the resonances**: `Z(t) = e^{−t/4} e^{itA'}`, `A'` the generator with ordinate `Im s`. -/
def lpSemigroup (t : ℝ) (f : HI Res) : HI Res :=
  ((Real.exp (-t / 4) : ℝ) : ℂ) • gFlow (fun r : Res => r.1.im) t f

/-- **Each resonance is an eigenmode**, with eigenvalue `e^{(s − ½)t}`: the eigenvalues of Lax and Phillips's generator. -/
theorem lp_eigenmode (r : Res) (t : ℝ) :
    lpSemigroup t (lp.single 2 r 1) = Complex.exp ((r.1 - 1 / 2) * t) • lp.single 2 r 1 := by
  classical
  have hs : r.1 = ((1 / 4 : ℝ) : ℂ) + (r.1.im : ℂ) * I := by
    apply Complex.ext <;> simp [res_quarter r]
  have he : Complex.exp ((r.1 - 1 / 2) * t) =
      ((Real.exp (-t / 4) : ℝ) : ℂ) * Complex.exp (Complex.I * (t * r.1.im)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [hs]
    push_cast; ring
  apply lp.ext; funext w
  rw [lpSemigroup, lp.coeFn_smul, Pi.smul_apply, gFlow_apply, lp.coeFn_smul, Pi.smul_apply, he]
  by_cases h : w = r
  · subst h; simp [smul_eq_mul]
  · simp [lp.single_apply, h]

/-- **Every mode dies at the one rate `¼`**: `‖Z(t) f‖ = e^{−t/4} ‖f‖`. -/
theorem lp_decay (t : ℝ) (f : HI Res) : ‖lpSemigroup t f‖ = Real.exp (-t / 4) * ‖f‖ := by
  rw [lpSemigroup, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), LinearIsometry.norm_map]

end RH.LatticeGenerator
