import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 17 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₄⁶` along a vector with twelve
odd coordinates has `80 + 64 = 144 = 24 · 6` roots, the count of class 17, `A₅⁴D₄`: `80` of the code lattice's own, and
`2 · 32` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₅⁴D₄` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA5_4D4 : Fin 24 → ℤ := ![2, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0]

theorem stepA5_4D4 : Step12 (codeM 7) vA5_4D4 4036 10928371 1 := by decide +kernel

theorem mCountA5_4D4 : mCount (codeW 7) vA5_4D4 = 80 := by decide +kernel

theorem cCountA5_4D4 : cCount (codeM 7) 10928371 1 = 32 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA5_4D4 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 7)) 2 (toQ 24 vA5_4D4)

theorem latA5_4D4_good : GoodLatN latA5_4D4 := stepA5_4D4.goodLat (typeII_codeG 7)

/-- **`144` roots.** -/
theorem latA5_4D4_roots : rL latA5_4D4 1 = 144 := by
  rw [latA5_4D4, code_step_roots 7 stepA5_4D4, mCountA5_4D4, cCountA5_4D4]

/-- **Class 17, `A₅⁴D₄`, on a lattice**, in the form of `ten_classes`. -/
theorem classA5_4D4 : IsIntegral (halfDot 24) latA5_4D4 ∧ IsEven (halfDot 24) latA5_4D4 ∧
    rL latA5_4D4 1 = 24 * (RH.Rank24Ladder.niemeier.get (17 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 17 m = rL latA5_4D4 m :=
  matches_of_roots latA5_4D4_good 17 (by rw [latA5_4D4_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA5_4D4_plane : IsIsomU (halfDot 24) latA5_4D4 (latA (codeG 7)) := stepA5_4D4.plane (typeII_codeG 7)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA5_4D4
#print axioms RH.NiemeierClasses.mCountA5_4D4
#print axioms RH.NiemeierClasses.cCountA5_4D4
#print axioms RH.NiemeierClasses.latA5_4D4_good
#print axioms RH.NiemeierClasses.latA5_4D4_roots
#print axioms RH.NiemeierClasses.classA5_4D4
#print axioms RH.NiemeierClasses.latA5_4D4_plane
