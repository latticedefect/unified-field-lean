import Vendor.Whole.Dec30.ThesisCh8.F4
import Vendor.Whole.Nov17.YmGapNewer.QuaternionLadder

/-!
# Thesis chapter 8's Hurwitz units are ym_gap's

`RH.ThesisCh8` (Dec30) used no other folder of the work: its `F₄` is built on its own 24 Hurwitz units `hurw` (doubled
coordinates, `q8 ∪ spinE ∪ spinO`). ym_gap's quaternion ladder (`YangMills.QuaternionLadder.hurwitzUnits`, ported at
`Vendor/Whole/Nov17/YmGapNewer`) has the same 24 units, as the norm-4 points of `ℤ⁴` with all coordinates of one parity, with
their ladder values (`hurwitzUnits_ladder`: six at `0`, sixteen at `1`, two at `4`).

* `hurw_eq`: the two sets are one.
* `q8_eq`, `spin_eq`: the quaternion group `q8` is the units of ladder value `0` or `4`, the sixteen spin units `spinE ∪ spinO`
  are the units of ladder value `1`; chapter 8's split of the short roots of `F₄` is the ladder's.
-/

open Finset

namespace RH.TreeStitch.IslandJoins

/-- ym_gap's doubled quaternion as chapter 8's vector. -/
def toF (x : YangMills.HalfBlock.Q4) : Fin 4 → ℤ := ![x.1, x.2.1, x.2.2.1, x.2.2.2]

set_option maxRecDepth 100000 in
/-- **Chapter 8's Hurwitz units are ym_gap's.** -/
theorem hurw_eq : RH.ThesisCh8.hurw = (YangMills.QuaternionLadder.hurwitzUnits.map toF).toFinset := by decide

set_option maxRecDepth 100000 in
/-- **The quaternion group is the units of ladder value `0` or `4`.** -/
theorem q8_eq : RH.ThesisCh8.q8 =
    ((YangMills.QuaternionLadder.hurwitzUnits.filter fun x => x.1 ^ 2 = 0 ∨ x.1 ^ 2 = 4).map toF).toFinset := by decide

set_option maxRecDepth 100000 in
/-- **The sixteen spin units are the units of ladder value `1`.** -/
theorem spin_eq : RH.ThesisCh8.spinE ∪ RH.ThesisCh8.spinO =
    ((YangMills.QuaternionLadder.hurwitzUnits.filter fun x => x.1 ^ 2 = 1).map toF).toFinset := by decide

end RH.TreeStitch.IslandJoins

#print axioms RH.TreeStitch.IslandJoins.hurw_eq
#print axioms RH.TreeStitch.IslandJoins.q8_eq
#print axioms RH.TreeStitch.IslandJoins.spin_eq
