import Vendor.Whole.Dec31.ThesisCh8.DerOct

/-!
# The octonions single out no direction of time

**Tom's sentence** (thesis, chapter 8, §8.1.2): "the alignment `e_time ↔ [111]` is *forced* (proven, not chosen)". The list marks it (item 4, `[fix]`).

**Corrected.** The colour group is what leaves one imaginary unit alone, and that holds for whichever unit one takes. **`reach`**: the symmetries of the octonions move `e₇` towards every imaginary direction at a right angle to it: the vectors `D e₇`, `D` a derivation of `𝕆`, are exactly those with no part along `1` and along `e₇`.
So nothing in the octonions holds `e₇` in its place. What can select it is something beside them: in `RH.NightMatter.ColourActs.spin_is_e7` it is the rotation of the hole.

**What the tree had**, used by name: the derivations `der`, their basis `derB` and coordinates `coordF` (`RH.ThesisCh8.Sept`), `der_coord_injective`, `coordF_derB`. There `e7_images` has six basis derivations that move `e₇` independently, and `14 − 8 = 6`; here is which six directions.

**What it is not.** The statement for the group `G₂`, that it carries `e₇` to every imaginary unit: here are only the first steps, the tangent directions of that sphere.

**Triviality check.** Reading off one column of fourteen matrices. The content is the correction.
-/

set_option autoImplicit false

namespace RH.NightMatter.TimeDirections

open Matrix RH.ThesisCh8.Sept

/-- The last columns of the fourteen basis derivations. -/
theorem last_column : ∀ (l : Fin 14) (r : Fin 8), derBZ l r 7 = if 8 ≤ (l : ℕ) ∧ (coordIx l).1 = r then 1 else 0 := by decide +kernel

theorem last_column_rat (l : Fin 14) (r : Fin 8) : derB l r 7 = if 8 ≤ (l : ℕ) ∧ (coordIx l).1 = r then 1 else 0 := by
  rw [derB, Matrix.map_apply, last_column]; split_ifs <;> simp

/-- Every derivation is the combination of the basis with its coordinates. -/
theorem expand {D : Matrix (Fin 8) (Fin 8) ℚ} (hD : D ∈ der) : D = ∑ l, coordF l D • derB l := by
  rw [← sub_eq_zero]
  refine der_coord_injective _ (der.sub_mem hD (der.sum_mem fun l _ => der.smul_mem _ (derB_mem l))) fun m => ?_
  have e : coordF m (D - ∑ l, coordF l D • derB l) = coordF m D - ∑ l, coordF l D * coordF m (derB l) := by
    simp only [coordF, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  simp [coordF_derB]

/-- **The symmetries of the octonions move `e₇` in every direction at a right angle to it**, and in no other. -/
theorem reach (v : Fin 8 → ℚ) : (∃ D ∈ der, (fun r => D r 7) = v) ↔ v 0 = 0 ∧ v 7 = 0 := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    have e := expand hD
    have z : ∀ r : Fin 8, (∀ l : Fin 14, derB l r 7 = 0) → D r 7 = 0 := fun r h => by
      rw [e]
      simp only [Matrix.sum_apply, Matrix.smul_apply, h, smul_zero, Finset.sum_const_zero]
    have c : ∀ l : Fin 14, (coordIx l).1 ≠ 0 ∧ (coordIx l).1 ≠ 7 := by decide
    exact ⟨z 0 fun l => by rw [last_column_rat, if_neg fun h => (c l).1 h.2], z 7 fun l => by rw [last_column_rat, if_neg fun h => (c l).2 h.2]⟩
  · rintro ⟨h0, h7⟩
    refine ⟨∑ l : Fin 14, (if 8 ≤ (l : ℕ) then v (coordIx l).1 else 0) • derB l, der.sum_mem fun l _ => der.smul_mem _ (derB_mem l), ?_⟩
    funext r
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, last_column_rat]
    fin_cases r <;> simp [Fin.sum_univ_succ, coordIx, h0, h7]

end RH.NightMatter.TimeDirections

#print axioms RH.NightMatter.TimeDirections.expand
#print axioms RH.NightMatter.TimeDirections.reach
