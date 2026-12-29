import Vendor.Whole.Dec29.GLnWaves.Statement
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Door
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Moebius

/-!
# A Hecke wave of the billiard is a Maass eigenform of level one

Tom, 2026-12-29: `https://github.com/constantterm/gln`.

`HeckeWave ψ s λ` (`RH.BilliardBound`) is an odd wave of finite energy on Hartnoll–Yang's table. No hypothesis here: every one of them is
an eigenform in the sense of constantterm/gln at level `N = 1`, trivial character, eigenvalue `¼ + t²` with `t = Im s`, and Hecke
eigenvalues `a_p = λ_p/√p` (`isEigenform`). What their definition asks and the table does not state is proved from the tree: the bound
at the cusp is `HeckeWave.bounded`, the mean value zero is oddness (`wave_coeff_odd`), and the Laplacians are the same operator
(`laplacian_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnWaves

open RH.BilliardBound Complex Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I
open RH.GravityLaw.ManyPoints (lap_eq_second)
open scoped MatrixGroups ComplexConjugate Real ContDiff

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The wave as a function on `ℍ`. -/
def onH (ψ : ℂ → ℂ) : ℍ → ℂ := fun z => ψ z

/-- The wave's Hecke eigenvalues in the unitary normalisation, `λ_p/√p`. -/
def unit (lam : ℕ → ℂ) (p : ℕ) : ℂ := lam p / (√(p : ℝ) : ℂ)

theorem onH_ofComplex (ψ : ℂ → ℂ) {z : ℂ} (hz : 0 < z.im) : onH ψ (ofComplex z) = ψ z := by
  rw [onH, ofComplex_apply_of_im_pos hz]

theorem eqOn_upper (ψ : ℂ → ℂ) : Set.EqOn (onH ψ ∘ ofComplex) ψ {z : ℂ | 0 < z.im} := fun _ hz => onH_ofComplex ψ hz

/-- Mathlib's Laplacian times `−y²` is the tree's hyperbolic Laplacian. -/
theorem laplacian_eq (h : HeckeWave ψ s lam) (z : ℍ) :
    -(z.im : ℂ) ^ 2 * Laplacian.laplacian (onH ψ ∘ ofComplex) (z : ℂ) = RH.Paths.Scattering.hypLap ψ z := by
  have hev : (onH ψ ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] ψ :=
    (eqOn_upper ψ).eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos)
  have hl := hypLap_eq ψ (z.re, z.im)
  rw [show ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I = (z : ℂ) from Complex.re_add_im (z : ℂ)] at hl
  rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds, hl, lap_eq_second (by exact_mod_cast h.smooth 2) z,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

/-- `s(1 − s) = ¼ + t²` on the half line. -/
theorem eigenvalue_eq (h : HeckeWave ψ s lam) : RH.SelbergHalf.lap 2 s = 1 / 4 + ((s.im : ℝ) : ℂ) ^ 2 := by
  have hs : s = 1 / 2 + (s.im : ℂ) * I := by
    apply Complex.ext <;> simp [h.half]
  rw [RH.SelbergHalf.lap]
  conv_lhs => rw [hs]
  push_cast
  linear_combination -(s.im : ℂ) ^ 2 * I_sq

/-- An odd wave has mean value zero on every horizontal period. -/
theorem mean_zero (h : HeckeWave ψ s lam) (z : ℍ) : ∫ x in (0 : ℝ)..1, ψ ((x +ᵥ z : ℍ) : ℂ) = 0 := by
  have h0 : coeffLine ψ 0 z.im = 0 := by
    have := wave_coeff_odd h.smooth h.inv h.odd z.im_pos 0
    rw [neg_zero] at this
    linear_combination this / 2
  have hs : ∫ x in (0 : ℝ)..1, slice ψ z.im x = 0 := by
    rw [← h0, coeffLine]
    exact intervalIntegral.integral_congr fun x _ => by simp [slice]
  have hp := (slice_periodic h.inv z.im_pos).intervalIntegral_add_eq z.re 0
  rw [zero_add, hs] at hp
  have hsh := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (fun x => slice ψ z.im x) z.re
  rw [zero_add, add_comm 1 z.re, hp] at hsh
  rw [← hsh]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [slice, UpperHalfPlane.coe_vadd]
  congr 1
  apply Complex.ext <;> simp

/-- **A Hecke wave is a Maass form of level one in constantterm/gln's sense**, of eigenvalue `¼ + t²`. -/
theorem isMaassForm (h : HeckeWave ψ s lam) :
    IsMaassForm (1 : DirichletCharacter ℂ 1) (1 / 4 + ((s.im : ℝ) : ℂ) ^ 2) (onH ψ) where
  smooth := (contDiffOn_infty.2 h.smooth).congr (eqOn_upper ψ)
  laplace z := by rw [laplacian_eq h z, h.lap z, eigenvalue_eq h, onH]
  modular γ _ z := by
    rw [Subsingleton.elim (((γ 1 1 : ℤ)) : ZMod 1) 1, map_one, one_mul]
    exact h.inv γ z
  growth γ := by
    obtain ⟨B, -, hB⟩ := h.bounded
    exact ⟨0, Asymptotics.IsBigO.of_bound B (Eventually.of_forall fun z => by simpa [onH] using hB (γ • z))⟩
  cuspidal γ z := by
    simp only [onH, h.inv, Nat.cast_one]
    exact mean_zero h z

/-- Their Hecke operator on the wave is `T_p/√p`. -/
theorem hecke_eq (h : HeckeWave ψ s lam) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    hecke (.maass t) (1 : DirichletCharacter ℂ 1) (onH ψ) p = unit lam p • onH ψ := by
  funext z
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsq : ((√(p : ℝ) : ℝ) : ℂ) ^ 2 = p := by exact_mod_cast Real.sq_sqrt hp0.le
  have hs0 : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp0).ne'
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have e1 : onH ψ (ofComplex ((p : ℂ) * z)) = ψ (p * z) := onH_ofComplex ψ (by
    have := mul_pos hp0 z.im_pos
    simpa using this)
  have e2 : ∀ j : ℕ, onH ψ (ofComplex (((z : ℂ) + j) / p)) = ψ (((z : ℂ) + j) / p) := fun j => onH_ofComplex ψ (by
    have := div_pos z.im_pos hp0
    simpa [Complex.div_natCast_im] using this)
  have key := h.hecke p hp z
  rw [hecke, Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one, one_mul, e1]
  simp only [e2]
  simp only [Kind.k, Pi.smul_apply, smul_eq_mul, unit, onH, zero_sub, zpow_neg_one]
  have : (p : ℂ)⁻¹ * ψ (p * z) + (∑ j ∈ Finset.range p, ψ (((z : ℂ) + j) / p)) / p = (p : ℂ)⁻¹ * (lam p * ψ z) := by
    rw [← key]; ring
  rw [this, div_inv_eq_mul]
  field_simp
  linear_combination lam p * ψ z * hsq

/-- **Every Hecke wave is an eigenform of level one in constantterm/gln's sense**, with eigenvalues `λ_p/√p`. -/
theorem isEigenform (h : HeckeWave ψ s lam) :
    IsEigenform (.maass s.im) (1 : DirichletCharacter ℂ 1) (onH ψ) (unit lam) where
  pos := one_pos
  form := isMaassForm h
  ne h0 := by
    obtain ⟨z, hz⟩ := RH.GravityLaw.WaveRamanujan.exists_ne h
    exact hz (congrFun h0 z)
  eigen _ hp _ := hecke_eq h _ hp

end RH.GLnWaves
