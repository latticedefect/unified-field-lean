import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 3 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `D₂₄` along a vector with twelve
odd coordinates has `552 + 48 = 600 = 24 · 25` roots, the count of class 3, `A₂₄`: `552` of the code lattice's own, and
`2 · 24` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₂₄` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA24 : Fin 24 → ℤ := ![1, 0, 2, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1]

theorem stepA24 : Step12 (codeM 0) vA24 3529 6924646 4 := by decide +kernel

theorem mCountA24 : mCount (codeW 0) vA24 = 552 := by decide +kernel

theorem cCountA24 : cCount (codeM 0) 6924646 4 = 24 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA24 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG 0)) 2 (toQ 24 vA24)

theorem latA24_good : GoodLatN latA24 := stepA24.goodLat (typeII_codeG 0)

/-- **`600` roots.** -/
theorem latA24_roots : rL latA24 1 = 600 := by
  rw [latA24, code_step_roots 0 stepA24, mCountA24, cCountA24]

/-- **Class 3, `A₂₄`, on a lattice**, in the form of `ten_classes`. -/
theorem classA24 : IsIntegral (halfDot 24) latA24 ∧ IsEven (halfDot 24) latA24 ∧
    rL latA24 1 = 24 * (RH.Rank24Ladder.niemeier.get (3 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 3 m = rL latA24 m :=
  matches_of_roots latA24_good 3 (by rw [latA24_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA24_plane : IsIsomU (halfDot 24) latA24 (latA (codeG 0)) := stepA24.plane (typeII_codeG 0)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA24
#print axioms RH.NiemeierClasses.mCountA24
#print axioms RH.NiemeierClasses.cCountA24
#print axioms RH.NiemeierClasses.latA24_good
#print axioms RH.NiemeierClasses.latA24_roots
#print axioms RH.NiemeierClasses.classA24
#print axioms RH.NiemeierClasses.latA24_plane
