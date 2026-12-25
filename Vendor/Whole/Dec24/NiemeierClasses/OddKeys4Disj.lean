import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddKeys4

/-! One of the three kernel checks that the 432 numbers `keys4` are distinct, in a file of its own. -/

namespace RH.NiemeierClasses

theorem keys4_disjoint : ∀ a ∈ keys4.take 216, a ∉ keys4.drop 216 := by decide +kernel

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.keys4_disjoint
