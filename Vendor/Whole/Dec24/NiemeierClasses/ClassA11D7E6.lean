import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 10 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₈³` along a vector with twelve
odd coordinates has `192 + 96 = 288 = 24 · 12` roots, the count of class 10, `A₁₁D₇E₆`: `192` of the code lattice's own, and
`2 · 48` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₁₁D₇E₆` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA11D7E6 : Fin 24 → ℤ := ![0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 0, 1, 1, 1, 1]

theorem stepA11D7E6 : Step12 (codeM 5) vA11D7E6 2600 825039 32768 := by decide +kernel

theorem mCountA11D7E6 : mCount (codeW 5) vA11D7E6 = 192 := by decide +kernel

theorem cCountA11D7E6 : cCount (codeM 5) 825039 32768 = 48 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA11D7E6 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 5)) 2 (toQ 24 vA11D7E6)

theorem latA11D7E6_good : GoodLatN latA11D7E6 := stepA11D7E6.goodLat (typeII_codeG 5)

/-- **`288` roots.** -/
theorem latA11D7E6_roots : rL latA11D7E6 1 = 288 := by
  rw [latA11D7E6, code_step_roots 5 stepA11D7E6, mCountA11D7E6, cCountA11D7E6]

/-- **Class 10, `A₁₁D₇E₆`, on a lattice**, in the form of `ten_classes`. -/
theorem classA11D7E6 : IsIntegral (halfDot 24) latA11D7E6 ∧ IsEven (halfDot 24) latA11D7E6 ∧
    rL latA11D7E6 1 = 24 * (RH.Rank24Ladder.niemeier.get (10 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 10 m = rL latA11D7E6 m :=
  matches_of_roots latA11D7E6_good 10 (by rw [latA11D7E6_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA11D7E6_plane : IsIsomU (halfDot 24) latA11D7E6 (latA (codeG 5)) := stepA11D7E6.plane (typeII_codeG 5)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA11D7E6
#print axioms RH.NiemeierClasses.mCountA11D7E6
#print axioms RH.NiemeierClasses.cCountA11D7E6
#print axioms RH.NiemeierClasses.latA11D7E6_good
#print axioms RH.NiemeierClasses.latA11D7E6_roots
#print axioms RH.NiemeierClasses.classA11D7E6
#print axioms RH.NiemeierClasses.latA11D7E6_plane
