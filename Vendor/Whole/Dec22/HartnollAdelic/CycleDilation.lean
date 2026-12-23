import Vendor.Whole.Dec22.HartnollAdelic.CMEpochs
import Vendor.Nov02.BKModular

/-!
# A periodic BKL universe is a dilation

A cycle of `bkl` with `x² = a x + a` (`bkl_cycle`) has the matrix `cycleMatrix a = !![a + 1, a; 1, 1]` with eigenvector
`(x, 1)` and eigenvalue `μ = x + 1` (`cycleMatrix_eigen`). The other eigenvector is `(a − x, 1)`, with eigenvalue `1/μ`.

* `cycle_conj_diagMat`: with `P = !![x, a − x; 1, 1]` (determinant `2x − a > 0`), `M P = P · diagMat (2 log μ)`. Here
  `RH.BerryKeating.Modular.diagMat t = diag(e^{t/2}, e^{−t/2})` is the dilation `z ↦ eᵗ z` of `ℍ`, so the cycle is conjugate
  to the dilation by `μ²`.
* `cycle_dilation`: that dilation moves every point `iy` of the imaginary axis to `i μ² y`, at hyperbolic distance `2 log μ`
  (`dilation_is_geodesic_translation_vendored`). The cycle is a closed geodesic of length `2 log μ`.

Why it is here: it joins the periodic universes of the bounce map (`bkl_cycle`, the CM epochs of `epoch8_periodic` …) to the
dilation of `RH.BerryKeating.Modular`, the geodesic translation of the Berry–Keating reading. No route uses it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open RH.BerryKeating.Modular

/-- **The cycle is conjugate to a dilation**: for `x > 0` with `x² = a x + a`, `P = !![x, a − x; 1, 1]` has nonzero
determinant and `cycleMatrix a · P = P · diagMat (2 log (x + 1))`. -/
theorem cycle_conj_diagMat {a : ℕ} {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) :
    (!![x, a - x; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ∧
      (cycleMatrix a).map (Int.cast : ℤ → ℝ) * !![x, a - x; 1, 1] =
        !![x, a - x; 1, 1] * ((diagMat (2 * Real.log (x + 1)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hxa : (a : ℝ) < x := by
    rcases eq_or_lt_of_le ha0 with h0 | h0
    · rw [← h0]; exact hx
    · nlinarith
  have hμ : (0 : ℝ) < x + 1 := by linarith
  have hinv : (x + 1)⁻¹ = a + 1 - x :=
    (eq_inv_of_mul_eq_one_right (show (x + 1) * (a + 1 - x) = 1 by linear_combination -h)).symm
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    intro h0
    linarith
  · rw [cycleMatrix_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_neg, Real.exp_log hμ, hinv] <;>
      first | linear_combination -h | ring

/-- **The cycle is a closed geodesic of length `2 log μ`**: the dilation it is conjugate to sends `iy` to `i μ² y`, at
distance `2 log μ`, `μ = x + 1`. -/
theorem cycle_dilation {x : ℝ} (hx : 0 < x) (y : ℝ) (hy : 0 < y) :
    diagMat (2 * Real.log (x + 1)) • iy y hy = iy ((x + 1) ^ 2 * y) (by positivity) ∧
      dist (iy y hy) (diagMat (2 * Real.log (x + 1)) • iy y hy) = 2 * Real.log (x + 1) := by
  have hμ : (0 : ℝ) < x + 1 := by linarith
  have hlog : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  obtain ⟨h1, h2⟩ := dilation_is_geodesic_translation_vendored (2 * Real.log (x + 1)) y hy
  have e : Real.exp (2 * Real.log (x + 1)) = (x + 1) ^ 2 := by
    rw [mul_comm, Real.exp_mul, Real.rpow_two, Real.exp_log hμ]
  refine ⟨?_, ?_⟩
  · rw [h1]
    congr 1
    rw [e]
  · rw [h2, abs_of_nonneg (by positivity)]

end RH.BilliardBound
