import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddSteps

/-! `192` roots `y` of `latA (codeG 4)` with `4 ∣ y · (−3, 1, …, 1)` (kernel check). -/

namespace RH.NiemeierClasses

theorem oddNbr_count_ldot_4 :
    ((rootList (codeW 4)).filter fun y => decide ((4 : ℤ) ∣ ldot y vOdd)).length = 192 := by
  decide +kernel

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.oddNbr_count_ldot_4
