import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddKeys4Left
import Vendor.Whole.Dec24.NiemeierClasses.OddKeys4Right
import Vendor.Whole.Dec24.NiemeierClasses.OddKeys4Disj

/-! The 432 numbers of `keys4` are distinct: the first 216 among themselves (`OddKeys4Left`), the last 216 among themselves
(`OddKeys4Right`), and no number of the first half in the second (`OddKeys4Disj`); one kernel check per file. -/

namespace RH.NiemeierClasses

theorem keys4_nodup : keys4.Nodup := by
  rw [← List.take_append_drop 216 keys4]
  exact List.Nodup.append keys4_nodup_left keys4_nodup_right fun a h1 h2 => keys4_disjoint a h1 h2

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.keys4_nodup
