import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 9 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₁₂²` along a vector with twelve
odd coordinates has `264 + 48 = 312 = 24 · 13` roots, the count of class 9, `A₁₂²`: `264` of the code lattice's own, and
`2 · 24` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₁₂²` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA12A12 : Fin 24 → ℤ := ![0, 1, 0, 1, 0, 1, 1, 2, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1]

theorem stepA12A12 : Step12 (codeM 3) vA12A12 3218 6907285 128 := by decide +kernel

theorem mCountA12A12 : mCount (codeW 3) vA12A12 = 264 := by decide +kernel

theorem cCountA12A12 : cCount (codeM 3) 6907285 128 = 24 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA12A12 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 3)) 2 (toQ 24 vA12A12)

theorem latA12A12_good : GoodLatN latA12A12 := stepA12A12.goodLat (typeII_codeG 3)

/-- **`312` roots.** -/
theorem latA12A12_roots : rL latA12A12 1 = 312 := by
  rw [latA12A12, code_step_roots 3 stepA12A12, mCountA12A12, cCountA12A12]

/-- **Class 9, `A₁₂²`, on a lattice**, in the form of `ten_classes`. -/
theorem classA12A12 : IsIntegral (halfDot 24) latA12A12 ∧ IsEven (halfDot 24) latA12A12 ∧
    rL latA12A12 1 = 24 * (RH.Rank24Ladder.niemeier.get (9 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 9 m = rL latA12A12 m :=
  matches_of_roots latA12A12_good 9 (by rw [latA12A12_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA12A12_plane : IsIsomU (halfDot 24) latA12A12 (latA (codeG 3)) := stepA12A12.plane (typeII_codeG 3)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA12A12
#print axioms RH.NiemeierClasses.mCountA12A12
#print axioms RH.NiemeierClasses.cCountA12A12
#print axioms RH.NiemeierClasses.latA12A12_good
#print axioms RH.NiemeierClasses.latA12A12_roots
#print axioms RH.NiemeierClasses.classA12A12
#print axioms RH.NiemeierClasses.latA12A12_plane
