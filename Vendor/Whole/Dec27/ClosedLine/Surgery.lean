import Vendor.Whole.Nov07.MonsterFlip

/-!
# The Ricci flow's surgery at 167, and what it does to the golden pair

Tom, 2026-12-27: "its going to be ricci flow until surgery"; "yes and they are special like 167" (of 23).

The thesis, chapter 4 §4.6.6 and §4.6.7, runs the normalised Ollivier–Ricci flow on the fifteen classes at 167. By its computation (Sage, not Lean) four edges pinch: the three that hold the classes `0, 11, 12`, and the triangle edge `7 – 8`. Cutting there leaves twelve classes and three single ones, `15 = 12 + 3`. The chapter states that the original matrix kept on the twelve has the golden eigenvalues still, because their vectors vanish on the three. Here that is a theorem, on the tree's `golden_flipOdd167`, with what happens at the fourth edge and at 23.

* `cut S B`: the matrix with the rows and columns of `S` set to zero. `cut_mulVec`: it acts as `B` on a vector if that vector and its image vanish on `S`.
* `golden_shed`: a vector odd under the flip vanishes on `0, 11, 12`: the flip fixes them.
* **`golden_survives`**: so the golden pair passes the cut: `B² v + B v = v` holds after it as before.
* **`golden_is_the_edge`**: take the edge `7 – 8` away as well, the one the flow pinches inside the core. On the same plane `B² v = v`: the eigenvalues are `1` and `-1`, and `φ` is gone. The golden ratio at 167 is that edge.
* **`golden_lost_23`**: at 23 there is no flip, the golden pair is spread over all three classes, and cutting any one of them destroys it.

**What is not here.** The flow, its curvature, and that these are the edges that pinch: computed in the thesis, receipts 121 to 131. That the gap survives a surgery in general: the thesis's Lean has it as an axiom with the type `True`, and the chapter withdraws the chain that was meant to give it. Nothing here is about a gauge field.
-/

set_option autoImplicit false

namespace RH.ClosedLine.Surgery

open Matrix RH.MonsterFlip RH.Thesis.Ramanujan167
open RH.Thesis.GoldenFive (gold1 gold2)

/-- The matrix with the rows and columns of `S` set to zero. -/
def cut {n : ℕ} (S : Finset (Fin n)) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if i ∈ S ∨ j ∈ S then 0 else B i j

/-- A cut does not see a vector that vanishes there, if its image does too. -/
theorem cut_mulVec {n : ℕ} {S : Finset (Fin n)} {B : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} (h : ∀ i ∈ S, v i = 0) (h' : ∀ i ∈ S, (B *ᵥ v) i = 0) : cut S B *ᵥ v = B *ᵥ v := by
  funext i
  by_cases hi : i ∈ S
  · rw [h' i hi]
    show ∑ j, cut S B i j * v j = 0
    exact Finset.sum_eq_zero fun j _ => by simp [cut, hi]
  · show ∑ j, cut S B i j * v j = ∑ j, B i j * v j
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · rw [h j hj, mul_zero, mul_zero]
    · simp [cut, hi, hj]

/-- The three classes that the surgery sheds. -/
def shed : Finset (Fin 15) := {0, 11, 12}

/-- **The golden plane is not on the shed classes**: the flip fixes them. -/
theorem golden_shed {v : Fin 15 → ℤ} (h : FlipOdd frob167 v) : ∀ i ∈ shed, v i = 0 := by
  obtain ⟨a, b, rfl⟩ := (flipOdd167_iff v).1 h
  intro i hi
  simp only [shed, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [gold1, gold2]

theorem flipOdd_brandt {v : Fin 15 → ℤ} (h : FlipOdd frob167 v) : FlipOdd frob167 (brandt167 *ᵥ v) := by
  obtain ⟨a, b, rfl⟩ := (flipOdd167_iff v).1 h
  rw [brandt167_flipOdd]
  exact (flipOdd167_iff _).2 ⟨_, _, rfl⟩

/-- The cut acts on the golden plane as the whole matrix does. -/
theorem cut_golden {v : Fin 15 → ℤ} (h : FlipOdd frob167 v) : cut shed brandt167 *ᵥ v = brandt167 *ᵥ v :=
  cut_mulVec (golden_shed h) (golden_shed (flipOdd_brandt h))

/-- **The golden pair passes the surgery.** -/
theorem golden_survives {v : Fin 15 → ℤ} (h : FlipOdd frob167 v) :
    cut shed brandt167 *ᵥ (cut shed brandt167 *ᵥ v) + cut shed brandt167 *ᵥ v - v = 0 := by
  rw [cut_golden h, cut_golden (flipOdd_brandt h)]
  exact golden_flipOdd167 v h

/-- The matrix with the edge `7 – 8` taken away as well. -/
def pinched : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j => if (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) then 0 else cut shed brandt167 i j

theorem pinched_gold1 : pinched *ᵥ gold1 = -gold2 := by decide +kernel

theorem pinched_gold2 : pinched *ᵥ gold2 = -gold1 := by decide +kernel

/-- **The golden ratio at 167 is the edge `7 – 8`**: without it the square of the step is the identity on the plane, and the eigenvalues are `1` and `-1`. -/
theorem golden_is_the_edge {v : Fin 15 → ℤ} (h : FlipOdd frob167 v) : pinched *ᵥ (pinched *ᵥ v) = v := by
  obtain ⟨a, b, rfl⟩ := (flipOdd167_iff v).1 h
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg, pinched_gold1, pinched_gold2, smul_neg, neg_neg]

/-- The two eigenvectors that are left: `e₄ - e₆ - e₇ + e₈` at `1`, `e₄ - e₆ + e₇ - e₈` at `-1`. -/
theorem pinched_light_and_mirror : pinched *ᵥ (gold1 - gold2) = gold1 - gold2 ∧ pinched *ᵥ (gold1 + gold2) = -(gold1 + gold2) := by
  constructor <;> decide +kernel

/-- **At 23 no class can be cut and leave the golden pair**: on the two classes that remain `B² + B` is never the identity. -/
theorem golden_lost_23 : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ (cut {i} brandt23 * cut {i} brandt23 + cut {i} brandt23) j k ≠ if j = k then 1 else 0 := by
  intro i
  fin_cases i
  · exact ⟨1, 1, by decide, by decide, by simp [cut, brandt23, Matrix.mul_apply, Fin.sum_univ_three]⟩
  · exact ⟨0, 0, by decide, by decide, by simp [cut, brandt23, Matrix.mul_apply, Fin.sum_univ_three]⟩
  · exact ⟨0, 0, by decide, by decide, by simp [cut, brandt23, Matrix.mul_apply, Fin.sum_univ_three]⟩

end RH.ClosedLine.Surgery
