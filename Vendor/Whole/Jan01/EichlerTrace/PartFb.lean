import Mathlib
import Definitions.Def_QuaternionAlgebra_ReducedNorm

/-!
# Part F: the determinant of a splitting is the reduced norm

For a ring isomorphism `φ : ℍ[ℚ, a, b] ⊗ K ≃ M₂(K)` with `φ (1 ⊗ r) = r · 1`: `det φ (δ ⊗ 1) = nrd δ`. From
`δ + δ̄ = trd δ`, `δ δ̄ = nrd δ` and Cayley–Hamilton; when `X = φ (δ ⊗ 1)` has trace other than `trd δ` it is a
scalar `p`, so `δ ⊗ 1 = 1 ⊗ p`, and reading the real part (`reₗ ⊗ K`) gives `p = re δ`, `trd δ = 2p`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open QuaternionAlgebra

namespace RH.EichlerTrace.PartF

variable {a b : ℚ} {K : Type*} [Field K] [Algebra ℚ K]

theorem coe_tmul_one (q : ℚ) :
    ((q : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : K)) = (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ K q) := by
  rw [← QuaternionAlgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
    Algebra.algebraMap_eq_smul_one]

theorem re_of_tmul_eq (δ : ℍ[ℚ, a, b]) (p : K) (h : δ ⊗ₜ[ℚ] (1 : K) = (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] p) :
    p = algebraMap ℚ K δ.re := by
  have := congrArg ((TensorProduct.lid ℚ K).toLinearMap ∘ₗ
    (LinearMap.rTensor K (QuaternionAlgebra.reₗ (R := ℚ) (c₁ := a) (c₂ := 0) (c₃ := b)))) h
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, QuaternionAlgebra.reₗ_apply, QuaternionAlgebra.re_one, one_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

/-- **`det ∘ φ = nrd`** on `ℍ[ℚ, a, b]`. -/
theorem det_frame (φ : ℍ[ℚ, a, b] ⊗[ℚ] K ≃+* Matrix (Fin 2) (Fin 2) K)
    (hφ : ∀ r : K, φ ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] r) = r • (1 : Matrix (Fin 2) (Fin 2) K)) (δ : ℍ[ℚ, a, b]) :
    (φ (δ ⊗ₜ[ℚ] (1 : K))).det = algebraMap ℚ K (nrd δ) := by
  set X := φ (δ ⊗ₜ[ℚ] (1 : K)) with hX
  set t : K := algebraMap ℚ K (trd δ)
  set n : K := algebraMap ℚ K (nrd δ)
  have hY : φ (star δ ⊗ₜ[ℚ] (1 : K)) = t • 1 - X := by
    have h1 : φ (δ ⊗ₜ[ℚ] (1 : K)) + φ (star δ ⊗ₜ[ℚ] (1 : K)) = t • 1 := by
      rw [← map_add, ← TensorProduct.add_tmul, add_star_eq_coe_trd, coe_tmul_one, hφ]
    rw [← h1, hX]; abel
  have hXY : X * (t • 1 - X) = n • 1 := by
    rw [← hY, hX, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_star_eq_coe_nrd, coe_tmul_one, hφ]
  have e00 := congrFun (congrFun hXY 0) 0
  have e01 := congrFun (congrFun hXY 0) 1
  have e10 := congrFun (congrFun hXY 1) 0
  have e11 := congrFun (congrFun hXY 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    smul_eq_mul, mul_one, mul_zero] at e00 e01 e10 e11
  rw [Matrix.det_fin_two]
  by_cases ht : t = X 0 0 + X 1 1
  · rw [ht] at e00; linear_combination e00
  · exfalso
    have hsub : t - X 0 0 - X 1 1 ≠ 0 := by intro h; apply ht; linear_combination h
    have hq : X 0 1 = 0 := by
      have : X 0 1 * (t - X 0 0 - X 1 1) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right hsub
    have hr : X 1 0 = 0 := by
      have : X 1 0 * (t - X 0 0 - X 1 1) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right hsub
    have hps : X 0 0 = X 1 1 := by
      have : (X 0 0 - X 1 1) * (t - X 0 0 - X 1 1) = 0 := by
        rw [hq, hr] at e00 e11; linear_combination e00 - e11
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hsub)
    have hXs : X = X 0 0 • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hq, hr, hps]
    have htm : δ ⊗ₜ[ℚ] (1 : K) = (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] X 0 0 := by
      apply φ.injective; rw [hφ, ← hXs]
    have hre := re_of_tmul_eq δ _ htm
    apply ht
    rw [← hps, hre]
    simp only [t, trd, map_mul, map_ofNat]; ring

end RH.EichlerTrace.PartF
