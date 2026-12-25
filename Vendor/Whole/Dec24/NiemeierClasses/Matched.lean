import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddClasses

/-!
# The classes of the rank-24 table matched by lattices so far

Tom, 2026-12-24 (the Niemeier job). The match of `RH.PlaneJoins.ten_classes` is by the number of roots `24 h`. Five
Coxeter numbers occur twice in the table (`h = 30`: classes 1, 2; `18`: 5, 6; `12`: 10, 11; `10`: 12, 13; `6`: 17, 18).

* `class_A7A7D5D5`, `class_A3_8` (`OddClasses.lean`): classes 15 and 20, by actual new lattices (2-neighbours of `D₁₀E₇²` and
  `D₆⁴`, whose root systems are `A₇²D₅²` and `A₃⁸` by Sage's reading of their root graphs).
* **`same_count_classes`**: classes 5 (`A₁₇E₇`), 12 (`A₉²D₆`), 17 (`A₅⁴D₄`) share their count with the code classes 6, 13, 18,
  so the code lattices meet the statement of `ten_classes` for them. This is a match of counts only; the lattices with the
  root systems `A₁₇E₇`, `A₉²D₆`, `A₅⁴D₄` are not built here.
* **`fifteen_classes`**: the classes `0, 1, 2, 4, 5, 6, 8, 12, 13, 15, 17, 18, 20, 22, 23` in the form of `ten_classes`.

Not yet matched: classes 3 (`A₂₄`), 7 (`A₁₅D₉`), 9 (`A₁₂²`), 10, 11 (`h = 12`), 14 (`A₈³`), 16 (`A₆⁴`), 19 (`A₄⁶`), 21 (`A₂¹²`).
Sage finds each as a 2-neighbour of a code lattice along a vector with 16 or 12 odd coordinates; there the other coset
holds roots (`2x = ±1` on the odd set, plus one `±2` when it has 12 elements), which `nbr_shell_one` does not count.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.PlaneJoins RH.D16Rung RH.AbsoluteShtuka

/-- The statement of `ten_classes` for class `i`. -/
def Matched (i : Fin 24) : Prop :=
  ∃ L : AddSubgroup (Fin 24 → ℚ), IsIntegral (halfDot 24) L ∧
    IsEven (halfDot 24) L ∧ rL L 1 = 24 * (RH.Rank24Ladder.niemeier.get i).coxeter ∧
    ∀ m < 12, RH.ShtukaThree.theta24 i m = rL L m

theorem coxeter_pairs :
    (RH.Rank24Ladder.niemeier.get (5 : Fin 24)).coxeter = (RH.Rank24Ladder.niemeier.get (6 : Fin 24)).coxeter ∧
    (RH.Rank24Ladder.niemeier.get (12 : Fin 24)).coxeter = (RH.Rank24Ladder.niemeier.get (13 : Fin 24)).coxeter ∧
    (RH.Rank24Ladder.niemeier.get (17 : Fin 24)).coxeter = (RH.Rank24Ladder.niemeier.get (18 : Fin 24)).coxeter := by decide

theorem matched_of_eq {i j : Fin 24} (h : (RH.Rank24Ladder.niemeier.get i).coxeter =
    (RH.Rank24Ladder.niemeier.get j).coxeter) (hj : Matched j) : Matched i := by
  obtain ⟨L, h1, h2, h3, h4⟩ := hj
  refine ⟨L, h1, h2, by rw [h]; exact h3, fun m hm => ?_⟩
  have e : RH.ShtukaThree.theta24 i m = RH.ShtukaThree.theta24 j m := by
    have hi := RH.ShtukaThree.theta24_int i (n := m) hm
    have hj' := RH.ShtukaThree.theta24_int j (n := m) hm
    have hr : RH.ShtukaThree.roots24 i = RH.ShtukaThree.roots24 j := by
      rw [← RH.ShtukaThree.theta24_one, ← RH.ShtukaThree.theta24_one, (theta24_first i).2, (theta24_first j).2, h]
    rw [hr] at hi
    exact_mod_cast hi.trans hj'.symm
  rw [e, h4 m hm]

/-- **Classes 5, 12, 17 by count**: the code lattices of classes 6, 13, 18 have their number of roots. -/
theorem same_count_classes : Matched 5 ∧ Matched 12 ∧ Matched 17 :=
  ⟨matched_of_eq coxeter_pairs.1 (ten_classes 6 (by decide)),
    matched_of_eq coxeter_pairs.2.1 (ten_classes 13 (by decide)),
    matched_of_eq coxeter_pairs.2.2 (ten_classes 18 (by decide))⟩

/-- **Fifteen classes of the table on lattices**, in the form of `ten_classes`. -/
theorem fifteen_classes (i : Fin 24)
    (hi : i ∈ ({0, 1, 2, 4, 5, 6, 8, 12, 13, 15, 17, 18, 20, 22, 23} : Finset (Fin 24))) : Matched i := by
  have h10 : ∀ j ∈ ({0, 1, 2, 4, 6, 8, 13, 18, 22, 23} : Finset (Fin 24)), Matched j := fun j hj => ten_classes j hj
  have hcases : i ∈ ({0, 1, 2, 4, 6, 8, 13, 18, 22, 23} : Finset (Fin 24)) ∨ i = 5 ∨ i = 12 ∨ i = 17 ∨ i = 15 ∨
      i = 20 := by
    revert i
    decide
  rcases hcases with h | rfl | rfl | rfl | rfl | rfl
  · exact h10 i h
  · exact same_count_classes.1
  · exact same_count_classes.2.1
  · exact same_count_classes.2.2
  · exact class_A7A7D5D5
  · exact class_A3_8

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.coxeter_pairs
#print axioms RH.NiemeierClasses.matched_of_eq
#print axioms RH.NiemeierClasses.same_count_classes
#print axioms RH.NiemeierClasses.fifteen_classes
