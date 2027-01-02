import Vendor.Whole.Dec30.MassRule.MassRule

/-!
# What a whole 2 by 2 matrix does to the crystal of light

Tom, 2027-01-02: the pattern "relativistic equations that are one equation". This is the common ground of `HeckeBoost.lean` and `FrobeniusTurns.lean`.

A displacement `x` of the crystal (`RH.ColourStack.Disp`) is read as a function on pairs of whole numbers, `worth x u v = x₁u² + (x₀ − x₁ − x₂)uv + x₂v²`, whose values at `(1, 1)`, `(1, 0)`, `(0, 1)` are its three numbers (`worth_values`).

* `lor M x`: the displacement with the values of `x` on the columns of `M`. `worth_lor`, **`lor_mul`**: two matrices one after the other are their product. `lor_smul`.
* **`interval_lor`**: every interval goes by `det²`, so every mass by `|det|`: up to a scale a motion of the crystal is a Lorentz map. `lor_fcc`: the crystal goes into itself.
* **`trace_lor`**: its trace is `tr² − det`.

**Triviality check.** It is the symmetric square of a 2 by 2 matrix, on binary quadratic forms; known, and in the tree as `RH.HurwitzP2.act` (joined by name in `FrobeniusTurns.lean`).
-/

set_option autoImplicit false

namespace RH.NightLight.CrystalMotion

open RH.ColourStack Matrix

/-- A displacement as a function on pairs of whole numbers. -/
def worth (x : Disp) (u v : ℤ) : ℤ := x 1 * u ^ 2 + (x 0 - x 1 - x 2) * u * v + x 2 * v ^ 2

theorem worth_values (x : Disp) : worth x 1 1 = x 0 ∧ worth x 1 0 = x 1 ∧ worth x 0 1 = x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [worth] <;> ring

/-- **What a whole matrix does to the crystal.** -/
def lor (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Disp) : Disp := ![worth x (M 0 0 + M 0 1) (M 1 0 + M 1 1), worth x (M 0 0) (M 1 0), worth x (M 0 1) (M 1 1)]

theorem worth_lor (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Disp) (u v : ℤ) : worth (lor M x) u v = worth x (M 0 0 * u + M 0 1 * v) (M 1 0 * u + M 1 1 * v) := by
  simp only [worth, lor, cons_val_zero, cons_val_one, cons_val]; ring

/-- **Two matrices one after the other are their product.** -/
theorem lor_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (x : Disp) : lor N (lor M x) = lor (M * N) x := by
  ext i
  fin_cases i
  · show worth (lor M x) (N 0 0 + N 0 1) (N 1 0 + N 1 1) = worth x ((M * N) 0 0 + (M * N) 0 1) ((M * N) 1 0 + (M * N) 1 1)
    rw [worth_lor]; simp only [mul_apply, Fin.sum_univ_two]; congr 1 <;> ring
  · show worth (lor M x) (N 0 0) (N 1 0) = worth x ((M * N) 0 0) ((M * N) 1 0)
    rw [worth_lor]; simp only [mul_apply, Fin.sum_univ_two]
  · show worth (lor M x) (N 0 1) (N 1 1) = worth x ((M * N) 0 1) ((M * N) 1 1)
    rw [worth_lor]; simp only [mul_apply, Fin.sum_univ_two]

theorem lor_smul (M : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ) (x : Disp) : lor M (c • x) = c • lor M x := by
  ext i
  fin_cases i <;> simp [lor, worth] <;> ring

/-- **Every interval goes by the square of the determinant.** -/
theorem interval_lor (M : Matrix (Fin 2) (Fin 2) ℤ) (x : Disp) : interval (lor M x) = M.det ^ 2 * interval x := by
  rw [det_fin_two]; simp only [interval, lor, worth, cons_val_zero, cons_val_one, cons_val]; ring

/-- The crystal goes into itself. -/
theorem lor_fcc (M : Matrix (Fin 2) (Fin 2) ℤ) {x : Disp} (h : Fcc x) : Fcc (lor M x) := by
  obtain ⟨k, hk⟩ : ∃ k, x 0 + x 1 + x 2 = 2 * k := ⟨(x 0 + x 1 + x 2) / 2, by unfold Fcc at h; omega⟩
  have h0 : x 0 = 2 * k - x 1 - x 2 := by linarith
  unfold Fcc
  refine Int.emod_eq_zero_of_dvd ⟨x 1 * (M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 0 * M 0 1) + x 2 * (M 1 0 ^ 2 + M 1 1 ^ 2 + M 1 0 * M 1 1) +
    (k - x 1 - x 2) * ((M 0 0 + M 0 1) * (M 1 0 + M 1 1) + M 0 0 * M 1 0 + M 0 1 * M 1 1), ?_⟩
  simp only [lor, worth, cons_val_zero, cons_val_one, cons_val, h0]; ring

/-- **The trace on the crystal** is `tr² − det`. -/
theorem trace_lor (M : Matrix (Fin 2) (Fin 2) ℤ) : ∑ i, lor M (Pi.single i 1) i = M.trace ^ 2 - M.det := by
  rw [Fin.sum_univ_three, trace_fin_two, det_fin_two]
  simp [lor, worth]; ring

end RH.NightLight.CrystalMotion

#print axioms RH.NightLight.CrystalMotion.lor_mul
#print axioms RH.NightLight.CrystalMotion.interval_lor
#print axioms RH.NightLight.CrystalMotion.lor_fcc
#print axioms RH.NightLight.CrystalMotion.trace_lor
