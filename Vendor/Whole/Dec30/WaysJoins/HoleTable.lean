import Vendor.Whole.Dec30.WaysJoins.Holes

/-!
# The table of the strain law

Six tables, for a hole of each class and two pairs of crosses, about 1900 entries each. They are checked one after the other, to keep the memory small.
-/

set_option autoImplicit false
set_option Elab.async false

namespace RH.WaysJoins

theorem law_a : isNil (lawForm (spine 0) 0 1) = true := by decide +kernel
theorem law_b : isNil (lawForm (spine 0) 1 2) = true := by decide +kernel
theorem law_c : isNil (lawForm (spine 1) 0 1) = true := by decide +kernel
theorem law_d : isNil (lawForm (spine 1) 1 2) = true := by decide +kernel
theorem law_e : isNil (lawForm (spine 2) 0 1) = true := by decide +kernel
theorem law_f : isNil (lawForm (spine 2) 1 2) = true := by decide +kernel

/-- **The table of the strain law**, for a hole of each class and two pairs of crosses. -/
theorem law_table (c : Fin 3) : isNil (lawForm (spine c) 0 1) = true ∧ isNil (lawForm (spine c) 1 2) = true := by
  fin_cases c; exacts [⟨law_a, law_b⟩, ⟨law_c, law_d⟩, ⟨law_e, law_f⟩]

end RH.WaysJoins
