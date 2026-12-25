import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 11 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₁₀E₇²` along a vector with twelve
odd coordinates has `224 + 64 = 288 = 24 · 12` roots, the count of class 11, `E₆⁴`: `224` of the code lattice's own, and
`2 · 32` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `E₆⁴` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vE6E6E6E6 : Fin 24 → ℤ := ![1, 1, 0, 2, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1]

theorem stepE6E6E6E6 : Step12 (codeM 4) vE6E6E6E6 2331 6737676 8 := by decide +kernel

theorem mCountE6E6E6E6 : mCount (codeW 4) vE6E6E6E6 = 224 := by decide +kernel

theorem cCountE6E6E6E6 : cCount (codeM 4) 6737676 8 = 32 := by decide +kernel

/-- The neighbour. -/
noncomputable def latE6E6E6E6 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 4)) 2 (toQ 24 vE6E6E6E6)

theorem latE6E6E6E6_good : GoodLatN latE6E6E6E6 := stepE6E6E6E6.goodLat (typeII_codeG 4)

/-- **`288` roots.** -/
theorem latE6E6E6E6_roots : rL latE6E6E6E6 1 = 288 := by
  rw [latE6E6E6E6, code_step_roots 4 stepE6E6E6E6, mCountE6E6E6E6, cCountE6E6E6E6]

/-- **Class 11, `E₆⁴`, on a lattice**, in the form of `ten_classes`. -/
theorem classE6E6E6E6 : IsIntegral (halfDot 24) latE6E6E6E6 ∧ IsEven (halfDot 24) latE6E6E6E6 ∧
    rL latE6E6E6E6 1 = 24 * (RH.Rank24Ladder.niemeier.get (11 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 11 m = rL latE6E6E6E6 m :=
  matches_of_roots latE6E6E6E6_good 11 (by rw [latE6E6E6E6_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latE6E6E6E6_plane : IsIsomU (halfDot 24) latE6E6E6E6 (latA (codeG 4)) := stepE6E6E6E6.plane (typeII_codeG 4)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepE6E6E6E6
#print axioms RH.NiemeierClasses.mCountE6E6E6E6
#print axioms RH.NiemeierClasses.cCountE6E6E6E6
#print axioms RH.NiemeierClasses.latE6E6E6E6_good
#print axioms RH.NiemeierClasses.latE6E6E6E6_roots
#print axioms RH.NiemeierClasses.classE6E6E6E6
#print axioms RH.NiemeierClasses.latE6E6E6E6_plane
