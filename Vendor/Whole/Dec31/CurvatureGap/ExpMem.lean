import Vendor.Whole.Dec31.CurvatureGap.Basic

/-!
# The exponential of a traceless skew matrix is in `SU(N)`

* `det_exp_skew`: `det (exp X) = e^{tr X}` for a skew-Hermitian `N × N` matrix `X`. Mathlib has no `det_exp` at this pin. The proof is that of
  `YangMills.SU3Group.det_exp_skew` (`Vendor/Whole/Nov17/YmGapNewer/SU3Group.lean`, for `3 × 3`), through the spectral theorem for `−iX`,
  with `3` replaced by `N`.
* `exp_mem_unitary`: `exp X` is unitary for skew-Hermitian `X` (Mathlib's `NormedSpace.exp_mem_unitary_of_mem_skewAdjoint`).
* `exp_mem`: for `X` in `su N`, `exp X` is in the special unitary group.

Not here: that every element of the group is reached (`exists_path` in `Smoothing.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

/-- **`det (exp X) = e^{tr X}` for a skew-Hermitian `X`**, through the spectral theorem for `−iX`. -/
theorem det_exp_skew {N : ℕ} {X : Mat N} (hX : Xᴴ = -X) : (NormedSpace.exp X).det = Complex.exp X.trace := by
  set H : Mat N := (-Complex.I) • X with hH
  have hHerm : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hH, Matrix.conjTranspose_smul, hX]
    simp [smul_neg]
  have hXH : X = Complex.I • H := by
    rw [hH, smul_smul]; simp
  have hs := hHerm.spectral_theorem
  set U := hHerm.eigenvectorUnitary
  set D : Mat N := diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)
  have hU : (U : Mat N) * star (U : Mat N) = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU' : star (U : Mat N) * (U : Mat N) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hinv : (U : Mat N)⁻¹ = star (U : Mat N) := Matrix.inv_eq_right_inv hU
  have hHe : H = (U : Mat N) * D * (U : Mat N)⁻¹ := by
    rw [hinv]; exact hs
  have hunit : IsUnit (U : Mat N) := ⟨⟨(U : Mat N), star (U : Mat N), hU, hU'⟩, rfl⟩
  have hdu : IsUnit (U : Mat N).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hX2 : X = (U : Mat N) * (Complex.I • D) * (U : Mat N)⁻¹ := by
    rw [hXH, hHe]; simp
  rw [hX2, Matrix.exp_conj _ _ hunit, Matrix.det_mul, Matrix.det_mul]
  have hdet : (U : Mat N).det * ((U : Mat N)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hdu, Matrix.det_one]
  have hD : Complex.I • D = diagonal (fun i => Complex.I * (hHerm.eigenvalues i : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [D, diagonal, h]
  rw [hD, Matrix.exp_diagonal, Matrix.det_diagonal]
  have htr : ((U : Mat N) * diagonal (fun i => Complex.I * (hHerm.eigenvalues i : ℂ)) * (U : Mat N)⁻¹).trace
      = ∑ i, Complex.I * (hHerm.eigenvalues i : ℂ) := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hdu, one_mul, Matrix.trace_diagonal]
  rw [htr, Complex.exp_sum]
  have e : ∀ i, (NormedSpace.exp (fun i => Complex.I * (hHerm.eigenvalues i : ℂ))) i
      = Complex.exp (Complex.I * (hHerm.eigenvalues i : ℂ)) := by
    intro i
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  simp only [e]
  calc (U : Mat N).det * (∏ i, Complex.exp (Complex.I * (hHerm.eigenvalues i : ℂ))) * ((U : Mat N)⁻¹).det
      = ((U : Mat N).det * ((U : Mat N)⁻¹).det) * ∏ i, Complex.exp (Complex.I * (hHerm.eigenvalues i : ℂ)) := by ring
    _ = _ := by rw [hdet, one_mul]

/-- The exponential of a skew-Hermitian matrix is unitary. -/
theorem exp_mem_unitary {N : ℕ} {X : Mat N} (hX : Xᴴ = -X) : NormedSpace.exp X ∈ unitaryGroup (Fin N) ℂ :=
  exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hX)

/-- The exponential of a traceless skew matrix is in the group. -/
theorem exp_mem {N : ℕ} {X : Mat N} (hX : X ∈ su N) : NormedSpace.exp X ∈ specialUnitaryGroup (Fin N) ℂ := by
  obtain ⟨h1, h2⟩ := mem_su.1 hX
  exact mem_specialUnitaryGroup_iff.2 ⟨exp_mem_unitary h1, by rw [det_exp_skew h1, h2, Complex.exp_zero]⟩

#print axioms det_exp_skew
#print axioms exp_mem

end RH.CurvatureGap

end
