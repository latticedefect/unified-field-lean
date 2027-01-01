import Vendor.Whole.Jan01.PlaneSeven.Seven
import Vendor.Whole.Dec28.CollatzTable.TwoThreeFive

/-!
# Six round one is flat: the wheel of the seventh colour

Take a cell of one colour and go round its neighbours. If every neighbour has another colour and each colour comes once, `k` colours
give `k − 1` neighbours. A dart is a cell with the direction of one neighbour; `turn` goes to the next neighbour, `cross` looks back
from the other cell.

**Proved here.** On the lattice of the seven colours (`RH.PlaneSeven.colour`), `turn⁶ = 1`, `cross² = 1`, `(turn ∘ cross)³ = 1`
(`flat_wheel`): the relations of the triangle group `(2, 3, 6)`, whose area is zero (`five_six`). From one dart the two moves reach
infinitely many (`orbit_infinite`).

**Next to it.** `Curvature.finite_orbit` (`Curvature.lean`, from OpenAI's proof of 2026-12-09) has the same two moves and the same last two
relations, with `turn¹⁰ = 1` and `turn⁵ = 1` at one end of every edge: then every orbit is finite. Their proof uses it against six colours, in
the case that some cell has five neighbours of five different colours. At five the triangle group is `(2, 3, 5)`, of negative `groupArea`
(`five_six`, from `RH.CollatzTable.two_three_signs`), the sphere's side. `Closing.lean` puts the two side by side.

**Not here.** Six colours with no such cell: their `no_five_wheel_obstruction`, an argument with winding numbers. So this file is not a
proof that six colours fail.
-/

set_option autoImplicit false

namespace RH.PlaneSeven

open RH.JitterbugStates.Hex RH.TriangleFamily

/-- The sixth root of unity `1 + ω`. -/
def ζ : EZ := ⟨1, 1⟩

/-- The next neighbour of the same cell. -/
def turn (d : EZ × EZ) : EZ × EZ := (d.1, ζ * d.2)

/-- The same edge, seen from its other cell. -/
def cross (d : EZ × EZ) : EZ × EZ := (d.1 + d.2, -d.2)

/-- **The wheel of seven colours is flat**: the relations of the triangle group `(2, 3, 6)`. -/
theorem flat_wheel : (∀ d, turn^[6] d = d) ∧ Function.Involutive cross ∧ ∀ d, (turn ∘ cross)^[3] d = d := by
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_⟩ <;>
    refine Prod.ext (EZ.ext ?_ ?_) (EZ.ext ?_ ?_) <;>
    simp [turn, cross, ζ, Function.iterate_succ] <;> ring

/-- One step along the lattice: cross, then turn by a half. -/
theorem step (d : EZ × EZ) : turn^[3] (cross d) = (d.1 + d.2, d.2) := by
  refine Prod.ext (EZ.ext ?_ ?_) (EZ.ext ?_ ?_) <;> simp [turn, cross, ζ, Function.iterate_succ]

/-- **The orbit does not close**: turning and crossing reach infinitely many darts. -/
theorem orbit_infinite : Set.Infinite {d | Relation.ReflTransGen (fun x y => y = turn x ∨ y = cross x) ((0, 1) : EZ × EZ) d} := by
  have reach : ∀ n : ℕ, Relation.ReflTransGen (fun x y => y = turn x ∨ y = cross x) ((0, 1) : EZ × EZ) ((n : EZ), 1) := by
    intro n
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      have h := (((ih.tail (Or.inr rfl)).tail (Or.inl rfl)).tail (Or.inl rfl)).tail (Or.inl rfl)
      have e : turn (turn (turn (cross ((n : EZ), 1)))) = (((n + 1 : ℕ) : EZ), 1) := by
        have := step ((n : EZ), 1)
        simpa [Function.iterate_succ] using this
      rwa [e] at h
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (((n : EZ), 1) : EZ × EZ)) (fun m n h => ?_) reach
  have h1 : (m : EZ) = (n : EZ) := congrArg Prod.fst h
  have h3 : (((m : ℤ) - (n : ℤ) : ℤ) : EZ) = 0 := by push_cast; rw [h1, sub_self]
  have h4 := EZ.norm_intCast ((m : ℤ) - (n : ℤ))
  rw [h3] at h4
  have h5 : ((m : ℤ) - (n : ℤ)) ^ 2 = 0 := by rw [← h4]; rfl
  have := pow_eq_zero_iff (two_ne_zero) |>.1 h5
  omega

/-- **Five round one is the sphere, six is the plane** (`RH.CollatzTable.two_three_signs`). -/
theorem five_six : groupArea 2 3 5 < 0 ∧ groupArea 2 3 6 = 0 := by
  refine ⟨?_, RH.CollatzTable.two_three_signs.2.1⟩
  rw [RH.CollatzTable.two_three_signs.1]
  have := Real.pi_pos
  linarith

end RH.PlaneSeven
