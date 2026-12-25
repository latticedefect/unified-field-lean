import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddKey

/-! The root list of `codeG 6` has no repeats: the kernel checks that the numbers `rootKey` of its entries are
distinct (a check on a list of natural numbers; the same check on lists of integers held more than 8 GB). -/

namespace RH.NiemeierClasses

theorem codeRoots_key_nodup_6 : ((rootList (codeW 6)).map rootKey).Nodup := by
  decide +kernel

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.codeRoots_key_nodup_6
