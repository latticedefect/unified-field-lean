import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Matrix.PosDef

/-!
# Two Gaussian integrals of one positive matrix

For a positive definite real symmetric `M` of size `n`, with `K = √(2π)`:

* `gauss_form`: `∫ e^{−½ xᵀMx} = Kⁿ/√det M`.
* `gauss_sq`: `∫ e^{−½ |Mx|²} = Kⁿ/det M`.
* **`gauss_ratio`**: four of the first over one of the second is `K³ⁿ/det M`.

Why it is here: `M` is the covariant Laplacian of the flat twisted field. The four directions of the links give the first integral each, the gauge group gives the second, so the box at weak coupling is one over
the determinant of `M`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory Real Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `∫ e^{−½ |x|²} = Kⁿ`. -/
theorem gauss_one : ∫ x : ι → ℝ, exp (-(1 / 2 * ∑ i, x i ^ 2)) = √(2 * π) ^ Fintype.card ι := by
  have h : ∀ x : ι → ℝ, exp (-(1 / 2 * ∑ i, x i ^ 2)) = ∏ i, exp (-(1 / 2) * x i ^ 2) := fun x => by
    rw [← exp_sum, ← Finset.mul_sum, neg_mul]
  simp only [h]
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : ι) (y : ℝ) => exp (-(1 / 2) * y ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ]
  congr 2
  ring

/-- A linear change of variables. -/
theorem gauss_comp (B : Matrix ι ι ℝ) (hB : B.det ≠ 0) :
    ∫ x : ι → ℝ, exp (-(1 / 2 * ∑ i, (B *ᵥ x) i ^ 2)) = √(2 * π) ^ Fintype.card ι / |B.det| := by
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hB
  have hm : Measurable (Matrix.toLin' B) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have h2 : ∫ x : ι → ℝ, exp (-(1 / 2 * ∑ i, x i ^ 2)) ∂(Measure.map (Matrix.toLin' B) volume) =
      ∫ x : ι → ℝ, exp (-(1 / 2 * ∑ i, (B *ᵥ x) i ^ 2)) := by
    rw [integral_map hm.aemeasurable (by
      have : Continuous fun x : ι → ℝ => exp (-(1 / 2 * ∑ i, x i ^ 2)) := by fun_prop
      exact this.aestronglyMeasurable)]
    simp only [Matrix.toLin'_apply]
  rw [← h2, h, integral_smul_measure, gauss_one, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]
  ring

/-- `∫ e^{−½ |Mx|²} = Kⁿ/det M`. -/
theorem gauss_sq {M : Matrix ι ι ℝ} (hM : 0 < M.det) :
    ∫ x : ι → ℝ, exp (-(1 / 2 * ∑ i, (M *ᵥ x) i ^ 2)) = √(2 * π) ^ Fintype.card ι / M.det := by
  rw [gauss_comp M hM.ne', abs_of_pos hM]

/-- A positive definite matrix is `Bᴴ B`. -/
theorem exists_root {M : Matrix ι ι ℝ} (hM : M.PosDef) : ∃ B : Matrix ι ι ℝ, M = Bᴴ * B := by
  have hH := hM.isHermitian
  have h0 : ∀ i, 0 ≤ hH.eigenvalues i := fun i => (hM.eigenvalues_pos i).le
  refine ⟨diagonal (fun i => √(hH.eigenvalues i)) * star (hH.eigenvectorUnitary : Matrix ι ι ℝ), ?_⟩
  have e : diagonal (fun i => √(hH.eigenvalues i)) * diagonal (fun i => √(hH.eigenvalues i)) = diagonal (hH.eigenvalues) := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => mul_self_sqrt (h0 i))
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  rw [conjTranspose_mul, diagonal_conjTranspose, ← star_eq_conjTranspose, star_star, star_trivial, mul_assoc, ← mul_assoc (diagonal _) (diagonal _), e, ← mul_assoc]
  exact h

/-- `∫ e^{−½ xᵀMx} = Kⁿ/√det M`. -/
theorem gauss_form {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∫ x : ι → ℝ, exp (-(1 / 2 * (x ⬝ᵥ M *ᵥ x))) = √(2 * π) ^ Fintype.card ι / √M.det := by
  obtain ⟨B, rfl⟩ := exists_root hM
  have hd : B.det ≠ 0 := fun h => hM.det_pos.ne' (by rw [Matrix.det_mul, h, mul_zero])
  have h1 : ∀ x : ι → ℝ, x ⬝ᵥ (Bᴴ * B) *ᵥ x = ∑ i, (B *ᵥ x) i ^ 2 := fun x => by
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  have h2 : (Bᴴ * B).det = B.det ^ 2 := by rw [Matrix.det_mul, conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose, sq]
  simp only [h1]
  rw [gauss_comp B hd, h2, sqrt_sq_eq_abs]

/-- **Four integrals of the form over one of the square: one over the determinant.** -/
theorem gauss_ratio {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (∫ x : ι → ℝ, exp (-(1 / 2 * (x ⬝ᵥ M *ᵥ x)))) ^ 4 / (∫ x : ι → ℝ, exp (-(1 / 2 * ∑ i, (M *ᵥ x) i ^ 2))) =
      (√(2 * π) ^ 3) ^ Fintype.card ι / M.det := by
  have h : 0 < M.det := hM.det_pos
  have hK : 0 < √(2 * π) ^ Fintype.card ι := pow_pos (sqrt_pos.2 (by positivity)) _
  have h2 : √M.det ^ 4 = M.det ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt h.le]
  rw [gauss_form hM, gauss_sq h, div_pow, h2, ← pow_mul, ← pow_mul, div_div_div_eq, div_eq_div_iff (by positivity) h.ne']
  ring

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.gauss_ratio
