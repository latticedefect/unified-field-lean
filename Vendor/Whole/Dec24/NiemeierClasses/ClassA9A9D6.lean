import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 12 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₁₀E₇²` along a vector with twelve
odd coordinates has `208 + 32 = 240 = 24 · 10` roots, the count of class 12, `A₉²D₆`: `208` of the code lattice's own, and
`2 · 16` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₉²D₆` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA9A9D6 : Fin 24 → ℤ := ![1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 2, 1, 1, 1, 0, 0, 1, 1, 0]

theorem stepA9A9D6 : Step12 (codeM 4) vA9A9D6 1841 10014358 32768 := by decide +kernel

theorem mCountA9A9D6 : mCount (codeW 4) vA9A9D6 = 208 := by decide +kernel

theorem cCountA9A9D6 : cCount (codeM 4) 10014358 32768 = 16 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA9A9D6 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 4)) 2 (toQ 24 vA9A9D6)

theorem latA9A9D6_good : GoodLatN latA9A9D6 := stepA9A9D6.goodLat (typeII_codeG 4)

/-- **`240` roots.** -/
theorem latA9A9D6_roots : rL latA9A9D6 1 = 240 := by
  rw [latA9A9D6, code_step_roots 4 stepA9A9D6, mCountA9A9D6, cCountA9A9D6]

/-- **Class 12, `A₉²D₆`, on a lattice**, in the form of `ten_classes`. -/
theorem classA9A9D6 : IsIntegral (halfDot 24) latA9A9D6 ∧ IsEven (halfDot 24) latA9A9D6 ∧
    rL latA9A9D6 1 = 24 * (RH.Rank24Ladder.niemeier.get (12 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 12 m = rL latA9A9D6 m :=
  matches_of_roots latA9A9D6_good 12 (by rw [latA9A9D6_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA9A9D6_plane : IsIsomU (halfDot 24) latA9A9D6 (latA (codeG 4)) := stepA9A9D6.plane (typeII_codeG 4)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA9A9D6
#print axioms RH.NiemeierClasses.mCountA9A9D6
#print axioms RH.NiemeierClasses.cCountA9A9D6
#print axioms RH.NiemeierClasses.latA9A9D6_good
#print axioms RH.NiemeierClasses.latA9A9D6_roots
#print axioms RH.NiemeierClasses.classA9A9D6
#print axioms RH.NiemeierClasses.latA9A9D6_plane
