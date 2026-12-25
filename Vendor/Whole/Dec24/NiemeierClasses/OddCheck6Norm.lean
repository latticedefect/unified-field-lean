import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddSteps

/-! The signed weight-4 words of `codeG 6` have norm 4 (kernel check on list dot products). -/

namespace RH.NiemeierClasses

theorem codeW_norm_6 : ∀ m ∈ codeW 6, ∀ s ∈ List.range 16, ldot (signVec m s) (signVec m s) = 4 := by
  decide +kernel

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.codeW_norm_6
