import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 16 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₆⁴` along a vector with twelve
odd coordinates has `120 + 48 = 168 = 24 · 7` roots, the count of class 16, `A₆⁴`: `120` of the code lattice's own, and
`2 · 24` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₆⁴` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA6_4 : Fin 24 → ℤ := ![0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 0, 1]

theorem stepA6_4 : Step12 (codeM 6) vA6_4 3990 6990233 2097152 := by decide +kernel

theorem mCountA6_4 : mCount (codeW 6) vA6_4 = 120 := by decide +kernel

theorem cCountA6_4 : cCount (codeM 6) 6990233 2097152 = 24 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA6_4 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 6)) 2 (toQ 24 vA6_4)

theorem latA6_4_good : GoodLatN latA6_4 := stepA6_4.goodLat (typeII_codeG 6)

/-- **`168` roots.** -/
theorem latA6_4_roots : rL latA6_4 1 = 168 := by
  rw [latA6_4, code_step_roots 6 stepA6_4, mCountA6_4, cCountA6_4]

/-- **Class 16, `A₆⁴`, on a lattice**, in the form of `ten_classes`. -/
theorem classA6_4 : IsIntegral (halfDot 24) latA6_4 ∧ IsEven (halfDot 24) latA6_4 ∧
    rL latA6_4 1 = 24 * (RH.Rank24Ladder.niemeier.get (16 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 16 m = rL latA6_4 m :=
  matches_of_roots latA6_4_good 16 (by rw [latA6_4_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA6_4_plane : IsIsomU (halfDot 24) latA6_4 (latA (codeG 6)) := stepA6_4.plane (typeII_codeG 6)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA6_4
#print axioms RH.NiemeierClasses.mCountA6_4
#print axioms RH.NiemeierClasses.cCountA6_4
#print axioms RH.NiemeierClasses.latA6_4_good
#print axioms RH.NiemeierClasses.latA6_4_roots
#print axioms RH.NiemeierClasses.classA6_4
#print axioms RH.NiemeierClasses.latA6_4_plane
