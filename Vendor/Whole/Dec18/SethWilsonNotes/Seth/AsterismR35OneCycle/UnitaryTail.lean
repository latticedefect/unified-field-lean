import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.SpinTail

set_option autoImplicit false

namespace R35

noncomputable section

variable {d : ℕ}

private theorem row_square (U : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin d) :
    ∑ j, ‖U i j‖ ^ 2 = 1 := by
  have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i i) U.property.2
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_one]
  simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Matrix.one_apply_eq] using hh

/-- The Schur-normalized matrix entries have total squared norm d² at every
unitary matrix. No integral identity is needed for this pointwise fact. -/
theorem normalizedEntry_square (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (∑ a : Fin d × Fin d, ‖(Real.sqrt d : ℂ) * U a.1 a.2‖ ^ 2) = (d : ℝ) ^ 2 := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← Finset.mul_sum, Fintype.sum_prod_type,
    row_square U, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  rw [sq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Vector coefficients in the basis √d U_ij. -/
def unitaryMode (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d × Fin d → E) : E :=
  ∑ a, ((Real.sqrt d : ℂ) * U a.1 a.2) • x a

theorem unitaryMode_bound (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d × Fin d → E) :
    ‖unitaryMode U x‖ ≤ (d : ℝ) * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  unfold unitaryMode
  apply (norm_sum_le _ _).trans
  simp only [norm_smul]
  apply (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun a : Fin d × Fin d => ‖(Real.sqrt d : ℂ) * U a.1 a.2‖) (fun a => ‖x a‖)).trans
  rw [normalizedEntry_square, Real.sqrt_sq (Nat.cast_nonneg d)]

/-- Tail-ready form, allowing an independent upper budget for each mass. -/
theorem unitaryMode_tail {k : ℕ} (U : Matrix.unitaryGroup (Fin (k + 4)) ℂ)
    (x : Fin (k + 4) × Fin (k + 4) → E) {m : ℝ} (h : (∑ a, ‖x a‖ ^ 2) ≤ m) :
    ‖unitaryMode U x‖ ≤ ((k : ℝ) + 4) * Real.sqrt m := by
  apply (unitaryMode_bound U x).trans
  push_cast
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity)

end

end R35
