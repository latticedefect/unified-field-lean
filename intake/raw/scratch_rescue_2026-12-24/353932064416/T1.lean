import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Real.Sqrt
open Matrix Quaternion
open scoped Quaternion Matrix
abbrev M2 := Matrix (Fin 2) (Fin 2) ℍ[ℝ]
example (S Y : M2) (c : ℝ) : S * (c • Y) * Sᴴ = c • (S * Y * Sᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
example (S Y : M2) (c : ℝ) : S * (c • Y) * Sᴴ = c • (S * Y * Sᴴ) := by
  simp [Matrix.mul_smul, Matrix.smul_mul]
example (S Y : M2) (c : ℝ) : S * (c • Y) = c • (S * Y) := Matrix.mul_smul S c Y
example (S : M2) (X : M2) : -S * X * (-S)ᴴ = S * X * Sᴴ := by simp
example (c : ℝ) (a b : ℍ[ℝ]) : (c • a * c • b).re = c ^ 2 * (a * b).re := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, re_smul, smul_eq_mul]; ring
example (S : M2) (X : M2) : -S * X * (-S)ᴴ = S * X * Sᴴ := by simp [Matrix.neg_mul, Matrix.mul_neg, conjTranspose_neg]
example (c : ℝ) (a b : ℍ[ℝ]) : (c • a * star (c • b)).re = c ^ 2 * (a * star b).re := by
  rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, re_smul, smul_eq_mul]; ring
