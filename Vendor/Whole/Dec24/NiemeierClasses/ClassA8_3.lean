import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 14 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₈³` along a vector with twelve
odd coordinates has `168 + 48 = 216 = 24 · 9` roots, the count of class 14, `A₈³`: `168` of the code lattice's own, and
`2 · 24` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₈³` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA8_3 : Fin 24 → ℤ := ![0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 1, 1, 0, 0, 1]

theorem stepA8_3 : Step12 (codeM 5) vA8_3 2086 6657625 262144 := by decide +kernel

theorem mCountA8_3 : mCount (codeW 5) vA8_3 = 168 := by decide +kernel

theorem cCountA8_3 : cCount (codeM 5) 6657625 262144 = 24 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA8_3 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 5)) 2 (toQ 24 vA8_3)

theorem latA8_3_good : GoodLatN latA8_3 := stepA8_3.goodLat (typeII_codeG 5)

/-- **`216` roots.** -/
theorem latA8_3_roots : rL latA8_3 1 = 216 := by
  rw [latA8_3, code_step_roots 5 stepA8_3, mCountA8_3, cCountA8_3]

/-- **Class 14, `A₈³`, on a lattice**, in the form of `ten_classes`. -/
theorem classA8_3 : IsIntegral (halfDot 24) latA8_3 ∧ IsEven (halfDot 24) latA8_3 ∧
    rL latA8_3 1 = 24 * (RH.Rank24Ladder.niemeier.get (14 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 14 m = rL latA8_3 m :=
  matches_of_roots latA8_3_good 14 (by rw [latA8_3_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA8_3_plane : IsIsomU (halfDot 24) latA8_3 (latA (codeG 5)) := stepA8_3.plane (typeII_codeG 5)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA8_3
#print axioms RH.NiemeierClasses.mCountA8_3
#print axioms RH.NiemeierClasses.cCountA8_3
#print axioms RH.NiemeierClasses.latA8_3_good
#print axioms RH.NiemeierClasses.latA8_3_roots
#print axioms RH.NiemeierClasses.classA8_3
#print axioms RH.NiemeierClasses.latA8_3_plane
