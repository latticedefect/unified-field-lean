import Vendor.Whole.Dec27.Collatz.CycleStaircase

/-! The axioms of the Collatz cycle as Penrose's staircase: each prints `[propext, Classical.choice, Quot.sound]` or fewer. -/

#print axioms RH.Collatz.card_oddSteps_succ
#print axioms RH.Collatz.orbit_affine
#print axioms RH.Collatz.cycle_linear
#print axioms RH.Collatz.stepFig_eq
#print axioms RH.Collatz.stepFig_class
#print axioms RH.Collatz.stepFig_possible
#print axioms RH.Collatz.naiveFig_class
#print axioms RH.Collatz.naiveFig_impossible
#print axioms RH.Collatz.heatFig_class
#print axioms RH.Collatz.cycle_hole
#print axioms RH.Collatz.collatz_staircase
#print axioms RH.Collatz.trivial_staircase
