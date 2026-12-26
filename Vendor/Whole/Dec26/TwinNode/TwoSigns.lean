import Vendor.Whole.Dec26.TwinNode.Shadows
import Vendor.Whole.Dec26.TwinNode.TrappedLight

/-!
# The sign flips are two signs

Tom, 2026-12-26: "we have sign flips", "Push, keep chasing".

`Shadows.lean` gathered the sign flips of the thread and called it a reading that they are one sign. This file tests the reading on the two that are signs of group elements, and it
fails: there are two.

* `coe_ST`, **`rot_is_ST`**: the turn of the hexagonal layer about one of its points, `rot (m, n) = (−n, m + n)`, is the element `ST = (0 −1; 1 1)` of the modular group, the one that fixes
  the corner `ρ` of the billiard table, where the layer is the lattice (`RH.EisensteinTorus.latQ_rho`).
* `ST_cube`: `(ST)³ = S²`. **`no_sign_on_ST`**: so every homomorphism from `SL(2, ℤ)` to `±1` takes the value `1` at `ST`.
* **`two_signs`**: the handedness of the universe is a sign of the modular group, `−1` at `S` and at `T` and `1` at `ST` (`RH.AbcStacking.hand_flips_S`, `hand_flips_T`, `hand_kept_ST`). The
  colour changes sign at `ST` (`RH.TwistedNode.tint_rot`), and with it the crystal's time round a five-fold node (`five_is_twin`): a sign of the turns about `ρ` that no sign of the whole
  modular group gives.

So the handedness flips under the moves of the table and is blind to the turn about the round corner, and the colour flips exactly at that turn. The two signs live on different parts of the group.

**Triviality check.** `no_sign_on_ST` is the relation `(ST)³ = S²` of the modular group, whose abelianisation is `ℤ/12`; the content is that it decides the reading. `rot_is_ST` is a matrix
computation.

What is not here: Penrose's sign at `d = φ` (`RH.PenroseTiles.loop_golden_period`) and his `d = −2`, which are properties of the recursion `Δ_{n+1} = d Δ_n − Δ_{n−1}`, not values of a
group element, and so are left out of the test.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open RH.ColourStack RH.EisensteinCount RH.TwistedNode ModularGroup Matrix
open scoped MatrixGroups

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq

/-- `ST`, the element of the modular group that fixes the corner `ρ`. -/
theorem coe_ST : ((S * T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The turn of the layer is `ST`**: `rot (m, n)` is `ST` applied to the column `(m, n)`. -/
theorem rot_is_ST (v : ℤ × ℤ) : rot v = (((S * T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![v.1, v.2] 0,
    ((S * T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![v.1, v.2] 1) := by
  rw [coe_ST]
  simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem ST_cube : (S * T : SL(2, ℤ)) ^ 3 = S ^ 2 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_pow, coe_ST, coe_S]
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **No sign of the whole modular group flips at `ST`**: every homomorphism from `SL(2, ℤ)` to `±1` is `1` on `ST`, because `(ST)³ = S²`. -/
theorem no_sign_on_ST (ψ : SL(2, ℤ) →* ℤˣ) : ψ (S * T) = 1 := by
  have h := congrArg ψ ST_cube
  rw [map_pow, map_pow, Int.units_sq] at h
  have h2 := Int.units_sq (ψ (S * T))
  calc ψ (S * T) = ψ (S * T) * ψ (S * T) ^ 2 := by rw [h2, mul_one]
    _ = ψ (S * T) ^ 3 := (pow_succ' _ 2).symm
    _ = 1 := h

/-- **The two signs.** The handedness of the universe changes sign under `S` and under `T` and is kept by `ST` (`RH.AbcStacking`): a sign of the whole
modular group, as every such sign must be, `1` on `ST`. The colour changes sign under `ST`, the turn of the layer about the corner `ρ`, and the crystal's time
with it round a five-fold node: a sign of the turns about `ρ` that is the value of no sign of the whole modular group. -/
theorem two_signs :
    (∀ ψ : SL(2, ℤ) →* ℤˣ, ψ (S * T) = 1) ∧
    type_of% RH.AbcStacking.hand_flips_S ∧ type_of% RH.AbcStacking.hand_flips_T ∧ type_of% RH.AbcStacking.hand_kept_ST ∧
    (∀ v : ℤ × ℤ, tint (rot v) = -tint v) ∧ tint ((1, 0) : ℤ × ℤ) ≠ 0 :=
  ⟨no_sign_on_ST, RH.AbcStacking.hand_flips_S, RH.AbcStacking.hand_flips_T, RH.AbcStacking.hand_kept_ST, tint_rot, by decide⟩

end RH.TwinNode

#print axioms RH.TwinNode.coe_ST
#print axioms RH.TwinNode.rot_is_ST
#print axioms RH.TwinNode.ST_cube
#print axioms RH.TwinNode.no_sign_on_ST
#print axioms RH.TwinNode.two_signs
