import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.Matched
import Vendor.Whole.Dec24.NiemeierClasses.ClassA24
import Vendor.Whole.Dec24.NiemeierClasses.ClassA17E7
import Vendor.Whole.Dec24.NiemeierClasses.ClassA15D9
import Vendor.Whole.Dec24.NiemeierClasses.ClassA12A12
import Vendor.Whole.Dec24.NiemeierClasses.ClassA11D7E6
import Vendor.Whole.Dec24.NiemeierClasses.ClassE6E6E6E6
import Vendor.Whole.Dec24.NiemeierClasses.ClassA9A9D6
import Vendor.Whole.Dec24.NiemeierClasses.ClassA8_3
import Vendor.Whole.Dec24.NiemeierClasses.ClassA6_4
import Vendor.Whole.Dec24.NiemeierClasses.ClassA5_4D4
import Vendor.Whole.Dec24.NiemeierClasses.ClassA4_6
import Vendor.Whole.Dec24.NiemeierClasses.ClassA2_12

/-!
# All 24 classes of the rank-24 table on lattices

Tom, 2026-12-24 (the Niemeier job). `RH.PlaneJoins.ten_classes` matches ten classes of `RH.Rank24Ladder.niemeier`,
`fifteen_classes` fifteen. The nine left (3, 7, 9, 10, 11, 14, 16, 19, 21) are 2-neighbours of the code lattices along vectors
with twelve odd coordinates (`Class*.lean`), so:

* **`all_classes`**: for every class `i` of the table there is an integral even lattice of `ℚ²⁴` with `24 hᵢ` roots whose
  shells below 12 are the table's theta series.
* `new_lattices`: the twelve new lattices are even unimodular. Classes 5, 12, 17 had been matched by the code lattices of
  classes 6, 13, 18, which have as many roots; `latA17E7`, `latA9A9D6`, `latA5_4D4` are 2-neighbours built for them.

The match is by the number of roots. Classes 10 and 11 (`h = 12`) have the same number, and the lattices `latA11D7E6` and
`latE6E6E6E6` are not told apart here; nor are the pairs 1/2, 5/6, 12/13, 17/18.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.PlaneJoins RH.D16Rung RH.AbsoluteShtuka

/-- **Every class of the rank-24 table is matched by a lattice.** -/
theorem all_classes (i : Fin 24) : Matched i := by
  have hcases : i ∈ ({0, 1, 2, 4, 5, 6, 8, 12, 13, 15, 17, 18, 20, 22, 23} : Finset (Fin 24)) ∨ i = 3 ∨ i = 7 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 14 ∨ i = 16 ∨ i = 19 ∨ i = 21 := by
    revert i
    decide
  rcases hcases with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fifteen_classes i h
  · exact ⟨_, classA24⟩
  · exact ⟨_, classA15D9⟩
  · exact ⟨_, classA12A12⟩
  · exact ⟨_, classA11D7E6⟩
  · exact ⟨_, classE6E6E6E6⟩
  · exact ⟨_, classA8_3⟩
  · exact ⟨_, classA6_4⟩
  · exact ⟨_, classA4_6⟩
  · exact ⟨_, classA2_12⟩

/-- **The twelve new lattices are even unimodular.** -/
theorem new_lattices : GoodLatN latA24 ∧ GoodLatN latA17E7 ∧ GoodLatN latA15D9 ∧ GoodLatN latA12A12 ∧
    GoodLatN latA11D7E6 ∧ GoodLatN latE6E6E6E6 ∧ GoodLatN latA9A9D6 ∧ GoodLatN latA8_3 ∧ GoodLatN latA6_4 ∧
    GoodLatN latA5_4D4 ∧ GoodLatN latA4_6 ∧ GoodLatN latA2_12 :=
  ⟨latA24_good, latA17E7_good, latA15D9_good, latA12A12_good, latA11D7E6_good, latE6E6E6E6_good, latA9A9D6_good,
    latA8_3_good, latA6_4_good, latA5_4D4_good, latA4_6_good, latA2_12_good⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.all_classes
#print axioms RH.NiemeierClasses.new_lattices
