import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 7 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₁₂²` along a vector with twelve
odd coordinates has `288 + 96 = 384 = 24 · 16` roots, the count of class 7, `A₁₅D₉`: `288` of the code lattice's own, and
`2 · 48` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₁₅D₉` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA15D9 : Fin 24 → ℤ := ![1, 0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0]

theorem stepA15D9 : Step12 (codeM 3) vA15D9 2721 13420118 64 := by decide +kernel

theorem mCountA15D9 : mCount (codeW 3) vA15D9 = 288 := by decide +kernel

theorem cCountA15D9 : cCount (codeM 3) 13420118 64 = 48 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA15D9 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 3)) 2 (toQ 24 vA15D9)

theorem latA15D9_good : GoodLatN latA15D9 := stepA15D9.goodLat (typeII_codeG 3)

/-- **`384` roots.** -/
theorem latA15D9_roots : rL latA15D9 1 = 384 := by
  rw [latA15D9, code_step_roots 3 stepA15D9, mCountA15D9, cCountA15D9]

/-- **Class 7, `A₁₅D₉`, on a lattice**, in the form of `ten_classes`. -/
theorem classA15D9 : IsIntegral (halfDot 24) latA15D9 ∧ IsEven (halfDot 24) latA15D9 ∧
    rL latA15D9 1 = 24 * (RH.Rank24Ladder.niemeier.get (7 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 7 m = rL latA15D9 m :=
  matches_of_roots latA15D9_good 7 (by rw [latA15D9_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA15D9_plane : IsIsomU (halfDot 24) latA15D9 (latA (codeG 3)) := stepA15D9.plane (typeII_codeG 3)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA15D9
#print axioms RH.NiemeierClasses.mCountA15D9
#print axioms RH.NiemeierClasses.cCountA15D9
#print axioms RH.NiemeierClasses.latA15D9_good
#print axioms RH.NiemeierClasses.latA15D9_roots
#print axioms RH.NiemeierClasses.classA15D9
#print axioms RH.NiemeierClasses.latA15D9_plane
