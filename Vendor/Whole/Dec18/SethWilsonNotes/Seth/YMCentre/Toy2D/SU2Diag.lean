import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.HopfHaarGauss
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.Basic

/-!
# `SU(2)` Cartan conjugation kinematics (`YMCentre/Toy2D/SU2Diag.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B3. Kinematic input for the native proof of field (S) `schur_junction` of
`OpenSU2CharacterStatements` (`CharStatements.lean:43`), on the pinned `StatementsV3.SUN 2`
and `YMCentre.Compactified.cartan` (`Basic.lean:66`, `diag(e^{iθ}, e^{-iθ})`):
* `halfReTr_cartan`: `½ Re tr (cartan θ) = cos θ`.
* `halfReTr_conj_cartan_mul`:
  `½ Re tr (U · cartan α · U⁻¹ · cartan β) = |U₀₀|² cos(α+β) + |U₁₀|² cos(α−β)`.
* `exists_conj_cartan`: every `A ∈ SU(2)` is `P · cartan θ · P⁻¹` (explicit eigenvector
  `P = gaussSU (i(s+y), A₁₀)`, `θ = arccos (Re A₀₀)`, `s = sin θ`, `y = Im A₀₀`; checked on the
  first column with `sun2_ext_col`; the case `A₁₀ = 0` is `θ = arg A₀₀`, `P = 1`).
Scope: exact `2 × 2` matrix identities; no measure theory.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 ComplexConjugate
open YMCentre.Compactified (halfReTr cartan gaussSU gNorm unitVec unitVec_of_ne
  gaussSU_apply_zero_zero gaussSU_apply_one_zero sun2_ext_col)

lemma cartan_zero_zero (θ : ℝ) :
    (cartan θ).1 0 0 = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [← Complex.exp_ofReal_mul_I]; simp [cartan]

lemma cartan_one_one (θ : ℝ) :
    (cartan θ).1 1 1 = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have h : (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  rw [h]; simp [cartan]

lemma cartan_zero_one (θ : ℝ) : (cartan θ).1 0 1 = 0 := by simp [cartan]

lemma cartan_one_zero (θ : ℝ) : (cartan θ).1 1 0 = 0 := by simp [cartan]

lemma halfReTr_eq_re (X : SUN 2) : halfReTr X = (X.1 0 0).re := by
  rw [halfReTr, YMIRBasin.ConcreteHaar.re_trace]; ring

/-- `½ Re tr (cartan θ) = cos θ`. -/
theorem halfReTr_cartan (θ : ℝ) : halfReTr (cartan θ) = Real.cos θ := by
  rw [halfReTr_eq_re, cartan_zero_zero]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

/-- `½ Re tr (U · cartan α · U⁻¹ · cartan β) = |U₀₀|² cos(α+β) + |U₁₀|² cos(α−β)`. -/
theorem halfReTr_conj_cartan_mul (U : SUN 2) (α β : ℝ) :
    halfReTr (U * cartan α * U⁻¹ * cartan β) =
      Complex.normSq (U.1 0 0) * Real.cos (α + β) +
        Complex.normSq (U.1 1 0) * Real.cos (α - β) := by
  obtain ⟨u, v, hU, -⟩ := YMIRBasin.ConcreteHaar.exists_explicit_form U
  rw [halfReTr_eq_re]
  change ((U.1 * (cartan α).1 * star U.1 * (cartan β).1) 0 0).re = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, cartan_zero_zero,
    cartan_zero_one, cartan_one_zero, cartan_one_one, hU]
  simp [Complex.normSq_apply, Real.cos_add, Real.cos_sub, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]
  ring

/-- **Diagonalisation**: every `A ∈ SU(2)` is conjugate to a Cartan element. -/
theorem exists_conj_cartan (A : SUN 2) : ∃ (P : SUN 2) (θ : ℝ), A = P * cartan θ * P⁻¹ := by
  have hcol := YMIRBasin.ConcreteHaar.normSq_col A
  by_cases hq0 : A.1 1 0 = 0
  · have hnorm : ‖A.1 0 0‖ = 1 := by
      rw [hq0, Complex.normSq_zero, add_zero, Complex.normSq_eq_norm_sq] at hcol
      have h0 := norm_nonneg (A.1 0 0)
      nlinarith
    refine ⟨1, Complex.arg (A.1 0 0), ?_⟩
    rw [one_mul, inv_one, mul_one]
    apply sun2_ext_col
    · rw [cartan_zero_zero, ← Complex.exp_ofReal_mul_I]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (A.1 0 0)]
      rw [hnorm, Complex.ofReal_one, one_mul]
    · rw [cartan_one_zero, hq0]
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (A.1 0 0).re := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = (A.1 0 0).im := ⟨_, rfl⟩
  have hpc : A.1 0 0 = (x : ℂ) + (y : ℂ) * Complex.I := by
    rw [hxdef, hydef]; exact (Complex.re_add_im _).symm
  have hcp : conj (A.1 0 0) = (x : ℂ) - (y : ℂ) * Complex.I := by
    rw [hpc, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
  have hx : x ^ 2 + y ^ 2 + Complex.normSq (A.1 1 0) = 1 := by
    rw [hxdef, hydef]; nlinarith [Complex.normSq_apply (A.1 0 0)]
  have hN0 := Complex.normSq_nonneg (A.1 1 0)
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (1 - x ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 - x ^ 2 := by
    rw [hsdef]; exact Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have hR : (s : ℂ) ^ 2 - (y : ℂ) ^ 2 - (Complex.normSq (A.1 1 0) : ℂ) = 0 := by
    have h : s ^ 2 - y ^ 2 - Complex.normSq (A.1 1 0) = 0 := by linarith
    exact_mod_cast h
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx1 hx2
  have hsin : Real.sin (Real.arccos x) = s := by rw [Real.sin_arccos, hsdef]
  obtain ⟨z, hzdef⟩ : ∃ z : Fin 2 → ℂ, z = ![Complex.I * ((s : ℂ) + y), A.1 1 0] := ⟨_, rfl⟩
  have hz0 : z 0 = Complex.I * ((s : ℂ) + y) := by simp [hzdef]
  have hz1 : z 1 = A.1 1 0 := by simp [hzdef]
  have hz : z ≠ 0 := fun h => hq0 (by simpa [h] using hz1.symm)
  have hP0 : (gaussSU z).1 0 0 = (((Real.sqrt (gNorm z))⁻¹ : ℝ) : ℂ) * z 0 := by
    rw [gaussSU_apply_zero_zero, unitVec_of_ne hz, Pi.smul_apply, smul_eq_mul]
  have hP1 : (gaussSU z).1 1 0 = (((Real.sqrt (gNorm z))⁻¹ : ℝ) : ℂ) * z 1 := by
    rw [gaussSU_apply_one_zero, unitVec_of_ne hz, Pi.smul_apply, smul_eq_mul]
  have hN : conj (A.1 1 0) * A.1 1 0 = (Complex.normSq (A.1 1 0) : ℂ) :=
    Complex.normSq_eq_conj_mul_self.symm
  have core0 : A.1 0 0 * z 0 + -conj (A.1 1 0) * z 1 =
      z 0 * ((x : ℂ) + (s : ℂ) * Complex.I) := by
    rw [hz0, hz1, hpc, neg_mul, hN]
    linear_combination ((y : ℂ) ^ 2 - (s : ℂ) ^ 2) * Complex.I_mul_I + hR
  have core1 : A.1 1 0 * z 0 + conj (A.1 0 0) * z 1 =
      z 1 * ((x : ℂ) + (s : ℂ) * Complex.I) := by
    rw [hz0, hz1, hcp]; ring
  have hAP : A * gaussSU z = gaussSU z * cartan (Real.arccos x) := by
    apply sun2_ext_col
    · change (A.1 * (gaussSU z).1) 0 0 = ((gaussSU z).1 * (cartan (Real.arccos x)).1) 0 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hP0, hP1,
        cartan_zero_zero, cartan_one_zero, hcos, hsin, YMIRBasin.ConcreteHaar.entry_zero_one A]
      linear_combination (((Real.sqrt (gNorm z))⁻¹ : ℝ) : ℂ) * core0
    · change (A.1 * (gaussSU z).1) 1 0 = ((gaussSU z).1 * (cartan (Real.arccos x)).1) 1 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hP0, hP1,
        cartan_zero_zero, cartan_one_zero, hcos, hsin, YMIRBasin.ConcreteHaar.entry_one_one A]
      linear_combination (((Real.sqrt (gNorm z))⁻¹ : ℝ) : ℂ) * core1
  refine ⟨gaussSU z, Real.arccos x, ?_⟩
  rw [← hAP, mul_inv_cancel_right]

end YMCentre.Toy2D
