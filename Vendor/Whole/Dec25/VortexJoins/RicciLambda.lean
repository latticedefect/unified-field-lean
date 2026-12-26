import Vendor.Whole.Dec25.VortexJoins.RoundThree

/-!
# The equations for `λ` see the size of the target

`fieldEquations_iff_flowed_target` (`RicciHomothety.lean`) says that the two wave equations of the Gowdy model are the same
when the target metric is multiplied by a nonzero constant. The other Einstein equations of the model, those for `λ`, are
not: their sources are quadratic in the target metric and scale with it.

* **`kasner_lambda_scaled`**: Kasner's `P = vτ`, `Q = 0`, with `λ` driven by the target scaled by `1 + 2t`, that is
  `λ = (1 + 2t) v² τ`, is a vacuum metric only if `t = 0` or `v = 0`.

So in this model classical gravity does fix the size of its target: a target that has flowed for the time `t` is, for the
four-dimensional metric, a source of size `t v²` in the equation for `λ`. This lemma was written and compiled by the
independent checker of `RicciHomothety.lean` (2026-12-25, in its check file) and is brought into the tree with the proof
unchanged. It corrects a sentence of that module's first docstring, which said the expansion of the target could show only as
a coupling.

Used by name: `gowdy_isVacuum_iff`, `kasner_isVacuum`, `gowdy`, `IsVacuum`, `coordPartial` (`GravityLaw/Gowdy/`). New: the
statement above. It is one example, not a classification: nothing here ties the flow time to the lattice's `Z ħ n`.
-/

open RH.GravityLaw RH.GravityLaw.Gowdy

namespace RH.VortexJoins

/-- **The equations for `λ` are not blind to the size of the target**: the Kasner field `P = vτ` with `λ_τ` replaced by `1 + 2t`
times the density is a vacuum only when `t = 0` or `v = 0`. -/
theorem kasner_lambda_scaled (v t : ℝ) (h : IsVacuum (gowdy (fun r => v * r 0) (fun _ => 0) (fun r => (1 + 2 * t) * v ^ 2 * r 0)) Set.univ) :
    t = 0 ∨ v = 0 := by
  have h1 := (gowdy_isVacuum_iff (P := fun r => v * r 0) (Q := fun _ => 0) (lam := fun r => (1 + 2 * t) * v ^ 2 * r 0)
    (V := Set.univ) isOpen_univ (fun r _ => by fun_prop) (fun r _ => by fun_prop) (fun r _ => by fun_prop)).1 h
  have h0 := (gowdy_isVacuum_iff (P := fun r => v * r 0) (Q := fun _ => 0) (lam := fun r => v ^ 2 * r 0)
    (V := Set.univ) isOpen_univ (fun r _ => by fun_prop) (fun r _ => by fun_prop) (fun r _ => by fun_prop)).1 (kasner_isVacuum v)
  have a := (h1.2 0 trivial).1.trans (h0.2 0 trivial).1.symm
  have e : ∀ c : ℝ, coordPartial (0 : Fin 2) (fun r : Coord 2 => c * r 0) 0 = c := by
    intro c
    have hd : HasFDerivAt (fun r : Coord 2 => c * r 0) (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.const_mul c
    rw [coordPartial, hd.fderiv]; simp
  rw [e, e] at a
  have : t * v ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using h)

end RH.VortexJoins

#print axioms RH.VortexJoins.kasner_lambda_scaled
