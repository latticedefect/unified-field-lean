import Vendor.Whole.Nov01.E8Theta
set_option maxRecDepth 100000 in
theorem t10 : (RH.Thesis.PackingE8.e8RootsDbl.filter fun v => (2 * (v 0 + v 1 + v 2)) % 3 = 1 ∧ (2 * (v 3 + v 4 + v 5)) % 3 = 0).card = 27 := by decide +kernel
