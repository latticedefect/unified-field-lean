import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 19 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₄⁶` along a vector with twelve
odd coordinates has `72 + 48 = 120 = 24 · 5` roots, the count of class 19, `A₄⁶`: `72` of the code lattice's own, and
`2 · 24` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₄⁶` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA4_6 : Fin 24 → ℤ := ![0, 0, 1, 1, 2, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1]

theorem stepA4_6 : Step12 (codeM 7) vA4_6 3860 6996819 16 := by decide +kernel

theorem mCountA4_6 : mCount (codeW 7) vA4_6 = 72 := by decide +kernel

theorem cCountA4_6 : cCount (codeM 7) 6996819 16 = 24 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA4_6 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 7)) 2 (toQ 24 vA4_6)

theorem latA4_6_good : GoodLatN latA4_6 := stepA4_6.goodLat (typeII_codeG 7)

/-- **`120` roots.** -/
theorem latA4_6_roots : rL latA4_6 1 = 120 := by
  rw [latA4_6, code_step_roots 7 stepA4_6, mCountA4_6, cCountA4_6]

/-- **Class 19, `A₄⁶`, on a lattice**, in the form of `ten_classes`. -/
theorem classA4_6 : IsIntegral (halfDot 24) latA4_6 ∧ IsEven (halfDot 24) latA4_6 ∧
    rL latA4_6 1 = 24 * (RH.Rank24Ladder.niemeier.get (19 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 19 m = rL latA4_6 m :=
  matches_of_roots latA4_6_good 19 (by rw [latA4_6_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA4_6_plane : IsIsomU (halfDot 24) latA4_6 (latA (codeG 7)) := stepA4_6.plane (typeII_codeG 7)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA4_6
#print axioms RH.NiemeierClasses.mCountA4_6
#print axioms RH.NiemeierClasses.cCountA4_6
#print axioms RH.NiemeierClasses.latA4_6_good
#print axioms RH.NiemeierClasses.latA4_6_roots
#print axioms RH.NiemeierClasses.classA4_6
#print axioms RH.NiemeierClasses.latA4_6_plane
