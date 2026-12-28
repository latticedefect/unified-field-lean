import Vendor.Whole.Dec27.Collatz.Conjecture

/-! The axioms of the reduction of the Collatz conjecture: each prints `[propext, Classical.choice, Quot.sound]` or fewer. -/

#print axioms RH.Collatz.orbit_one_mem
#print axioms RH.Collatz.orbit_after_one
#print axioms RH.Collatz.collatz_iff
#print axioms RH.Collatz.collatz_of_halves
#print axioms RH.Collatz.cycle_half_known
