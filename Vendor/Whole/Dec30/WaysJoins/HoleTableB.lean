import Vendor.Whole.Dec30.WaysJoins.Holes

/-!
# The tables of the short rule, of the fields that come from the holes, of their strain, and of the moves

Checked one after the other, to keep the memory small.
-/

set_option autoImplicit false
set_option Elab.async false

namespace RH.WaysJoins

theorem short_table : (wayL.all fun v => isNil (curvForm v ++ moveBy 24 0 (shortForm v))) = true := by decide +kernel

theorem pot_table : (wayL.all fun v => isNil (potForm v)) = true := by decide +kernel

theorem own_table (c k : Fin 3) : isNil (ownForm (spine c) k) = true := by revert c k; decide +kernel

theorem move_table (c : Fin 3) : isNil (moveForm (spine c) 0 1) = true ∧ isNil (moveForm (spine c) 1 2) = true := by revert c; decide +kernel

end RH.WaysJoins
