import Vendor.Whole.Dec25.RootIILimit.HeatLattice
import Vendor.Whole.Dec25.RootIILimit.CausalWave

/-!
# The modes are those of the linear Gowdy lattice

* **`mode_isLinearWave`**: a mode of frequency `latFreq L n k` (`HeatLattice.lean`), times `cos (2πkj/(n+1) + δ)` at the point `j`, solves the linear Gowdy lattice `IsLinearWave` of `CausalWave.lean`,
  for each of its two real components. So the frequencies of `flips_not_heat` are those of the lattice on which `linear_causal` is proved, and not chosen.

Used by name: `IsLinearWave` (`CausalWave.lean`), `latFreq`, `LatModes` (`HeatLattice.lean`). New: the statement above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Set RH.GravityLaw.RootIILimit RH.GravityLaw.RootIILimit.Free

/-- The next point of the circle has the number `j + 1` up to a multiple of `n + 1`. -/
theorem rot_coe (n : ℕ) (j : Fin (n + 1)) : ∃ m : ℕ, ((finRotate (n + 1) j : ℕ) : ℝ) = (j : ℝ) + 1 - m * ((n : ℝ) + 1) := by
  rcases eq_or_ne j (Fin.last n) with h | h
  · refine ⟨1, ?_⟩
    rw [h, finRotate_last]; simp
  · refine ⟨0, ?_⟩
    rw [coe_finRotate_of_ne_last h]; push_cast; ring

theorem cos_rot (n k : ℕ) (δ : ℝ) (j : Fin (n + 1)) :
    Real.cos (2 * Real.pi * k / (n + 1) * ((finRotate (n + 1) j : ℕ) : ℝ) + δ) = Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ + 2 * Real.pi * k / (n + 1)) := by
  obtain ⟨m, h⟩ := rot_coe n j
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [h, ← Real.cos_sub_nat_mul_two_pi _ (k * m)]
  conv_rhs => rw [← Real.cos_sub_nat_mul_two_pi _ (k * m)]
  rw [← Real.cos_add_nat_mul_two_pi _ (k * m)]
  congr 1
  push_cast
  field_simp
  ring

/-- The second difference of a wave on the circle. -/
theorem second_diff (n k : ℕ) (δ : ℝ) (j : Fin (n + 1)) :
    Real.cos (2 * Real.pi * k / (n + 1) * ((finRotate (n + 1) j : ℕ) : ℝ) + δ) - 2 * Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ) +
      Real.cos (2 * Real.pi * k / (n + 1) * (((finRotate (n + 1)).symm j : ℕ) : ℝ) + δ) = -(2 * Real.sin (Real.pi * k / (n + 1))) ^ 2 * Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ) := by
  have h1 := cos_rot n k δ j
  have h2 : Real.cos (2 * Real.pi * k / (n + 1) * (((finRotate (n + 1)).symm j : ℕ) : ℝ) + δ) = Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ - 2 * Real.pi * k / (n + 1)) := by
    obtain ⟨m, h⟩ := rot_coe n ((finRotate (n + 1)).symm j)
    rw [Equiv.apply_symm_apply] at h
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show (((finRotate (n + 1)).symm j : ℕ) : ℝ) = (j : ℝ) - 1 + m * ((n : ℝ) + 1) by linarith, ← Real.cos_add_nat_mul_two_pi (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ - 2 * Real.pi * k / (n + 1)) (k * m)]
    congr 1
    push_cast
    field_simp
    ring
  rw [h1, h2, Real.cos_add _ (2 * Real.pi * k / (n + 1)), Real.cos_sub _ (2 * Real.pi * k / (n + 1)),
    show 2 * Real.pi * k / (n + 1) = 2 * (Real.pi * k / (n + 1)) by ring, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * k / (n + 1))
  linear_combination (4 * Real.cos (2 * (Real.pi * k / (n + 1)) * (j : ℝ) + δ)) * this

/-- **A mode of the frequency `latFreq L n k`, times a wave of number `k` on the circle, solves the linear Gowdy lattice.** -/
theorem mode_isLinearWave (L : ℝ) (n k : ℕ) (δ σ τ : ℝ) {a b p q : ℝ → ℝ} (H : Mode (latFreq L n k) a b p q) :
    IsLinearWave L n σ τ (fun t j => a t * Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ)) (fun t j => p t * Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ)) ∧
    IsLinearWave L n σ τ (fun t j => b t * Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ)) (fun t j => q t * Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ)) := by
  have key : ∀ (f : ℝ → ℝ) (t : ℝ) (j : Fin (n + 1)), -(freq (latFreq L n k) t) ^ 2 * f t * Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ) =
      Real.exp (-t) ^ 2 * (((n : ℝ) + 1) / L) ^ 2 * (f t * Real.cos (2 * Real.pi * k / (n + 1) * ((finRotate (n + 1) j : ℕ) : ℝ) + δ) -
        2 * (f t * Real.cos (2 * Real.pi * k / (n + 1) * (j : ℝ) + δ)) + f t * Real.cos (2 * Real.pi * k / (n + 1) * (((finRotate (n + 1)).symm j : ℕ) : ℝ) + δ)) := fun f t j => by
    rw [freq, latFreq]
    linear_combination (-(Real.exp (-t) ^ 2 * (((n : ℝ) + 1) / L) ^ 2 * f t)) * second_diff n k δ j
  refine ⟨fun t _ j => ⟨((H.da t).mul_const _).hasDerivWithinAt, ?_⟩, fun t _ j => ⟨((H.db t).mul_const _).hasDerivWithinAt, ?_⟩⟩
  · exact (((H.dp t).mul_const _).congr_deriv (key a t j)).hasDerivWithinAt
  · exact (((H.dq t).mul_const _).congr_deriv (key b t j)).hasDerivWithinAt

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.mode_isLinearWave
