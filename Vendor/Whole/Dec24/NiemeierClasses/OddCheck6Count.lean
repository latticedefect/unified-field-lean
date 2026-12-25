import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddSteps

/-! `96` roots `y` of `latA (codeG 6)` with `4 ∣ y · (−3, 1, …, 1)` (kernel check). -/

namespace RH.NiemeierClasses

theorem oddNbr_count_ldot_6 :
    ((rootList (codeW 6)).filter fun y => decide ((4 : ℤ) ∣ ldot y vOdd)).length = 96 := by
  decide +kernel

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.oddNbr_count_ldot_6
