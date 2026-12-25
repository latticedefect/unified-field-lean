import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.TwelveSteps

/-!
# Class 21 of the rank-24 table on a lattice

Tom, 2026-12-24 (the Niemeier job). The 2-neighbour of the code lattice with root system `A₁²⁴` along a vector with twelve
odd coordinates has `24 + 48 = 72 = 24 · 3` roots, the count of class 21, `A₂¹²`: `24` of the code lattice's own, and
`2 · 24` in the other coset (`RH.NiemeierClasses.Step12.roots`). That the root system is `A₂¹²` was read off its root graph
outside Lean; the match proved here is by the number of roots, as in `RH.PlaneJoins.ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open RH.D16Rung RH.AbsoluteShtuka RH.CodeLadder RH.PlaneJoins

def vA2_12 : Fin 24 → ℤ := ![0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0]

theorem stepA2_12 : Step12 golayL vA2_12 708 8460251 16 := by decide +kernel

theorem mCountA2_12 : mCount [] vA2_12 = 24 := by decide +kernel

theorem cCountA2_12 : cCount golayL 8460251 16 = 24 := by decide +kernel

/-- The neighbour. -/
noncomputable def latA2_12 : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (maskGen 24 golayL)) 2 (toQ 24 vA2_12)

theorem latA2_12_good : GoodLatN latA2_12 := stepA2_12.goodLat typeII_golayL

/-- **`72` roots.** -/
theorem latA2_12_roots : rL latA2_12 1 = 72 := by
  rw [latA2_12, golay_step_roots stepA2_12, mCountA2_12, cCountA2_12]

/-- **Class 21, `A₂¹²`, on a lattice**, in the form of `ten_classes`. -/
theorem classA2_12 : IsIntegral (halfDot 24) latA2_12 ∧ IsEven (halfDot 24) latA2_12 ∧
    rL latA2_12 1 = 24 * (RH.Rank24Ladder.niemeier.get (21 : Fin 24)).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 21 m = rL latA2_12 m :=
  matches_of_roots latA2_12_good 21 (by rw [latA2_12_roots]; decide)

/-- **One lattice with the code lattice at rank 26.** -/
theorem latA2_12_plane : IsIsomU (halfDot 24) latA2_12 (latA (maskGen 24 golayL)) := stepA2_12.plane typeII_golayL

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.stepA2_12
#print axioms RH.NiemeierClasses.mCountA2_12
#print axioms RH.NiemeierClasses.cCountA2_12
#print axioms RH.NiemeierClasses.latA2_12_good
#print axioms RH.NiemeierClasses.latA2_12_roots
#print axioms RH.NiemeierClasses.classA2_12
#print axioms RH.NiemeierClasses.latA2_12_plane
