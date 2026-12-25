import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 5 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₁₆E₈` along a vector with twelve
odd coordinates has `368 + 64 = 432 = 24 · 18` roots, the count of class 5, `A₁₇E₇`: `368` of the code lattice's own, and
`2 · 32` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₁₇E₇` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA17E7 : Fin 24 → ℤ := ![0, 1, 1, 0, 0, 1, 0, 1, 1, 2, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0]

theorem stepA17E7 : Step12 (codeM 1) vA17E7 2726 10839641 512 := by decide +kernel

theorem mCountA17E7 : mCount (codeW 1) vA17E7 = 368 := by decide +kernel

theorem cCountA17E7 : cCount (codeM 1) 10839641 512 = 32 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA17E7 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 1)) 2 (toQ 24 vA17E7)

theorem latA17E7_good : GoodLatN latA17E7 := stepA17E7.goodLat (typeII_codeG 1)

/-- **`432` roots.** -/
theorem latA17E7_roots : rL latA17E7 1 = 432 := by
  rw [latA17E7, code_step_roots 1 stepA17E7, mCountA17E7, cCountA17E7]

/-- **Class 5, `A₁₇E₇`, on a lattice**, in the form of `ten_classes`. -/
theorem classA17E7 : IsIntegral (halfDot 24) latA17E7 ∧ IsEven (halfDot 24) latA17E7 ∧
    rL latA17E7 1 = 24 * (RH.Rank24Ladder.niemeier.get (5 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 5 m = rL latA17E7 m :=
  matches_of_roots latA17E7_good 5 (by rw [latA17E7_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA17E7_plane : IsIsomU (halfDot 24) latA17E7 (latA (codeG 1)) := stepA17E7.plane (typeII_codeG 1)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA17E7
#print axioms RH.NiemeierClasses.mCountA17E7
#print axioms RH.NiemeierClasses.cCountA17E7
#print axioms RH.NiemeierClasses.latA17E7_good
#print axioms RH.NiemeierClasses.latA17E7_roots
#print axioms RH.NiemeierClasses.classA17E7
#print axioms RH.NiemeierClasses.latA17E7_plane
