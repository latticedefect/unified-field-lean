import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddKeys4Nodup

/-! The root list of `codeG 4` has no repeats: its `rootKey` numbers are `keys4` (`OddKeys4.lean`), which are distinct
(`OddKeys4Nodup.lean`). The two kernel checks are in those files, each compiled on its own. -/

namespace RH.NiemeierClasses

theorem codeRoots_key_nodup_4 : ((rootList (codeW 4)).map rootKey).Nodup := by
  rw [keys4_eq]
  exact keys4_nodup

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.codeRoots_key_nodup_4
