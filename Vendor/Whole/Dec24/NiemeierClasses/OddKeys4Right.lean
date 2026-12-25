import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddKeys4

/-! One of the three kernel checks that the 432 numbers `keys4` are distinct, in a file of its own. -/

namespace RH.NiemeierClasses

theorem keys4_nodup_right : (keys4.drop 216).Nodup := by decide +kernel

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.keys4_nodup_right
