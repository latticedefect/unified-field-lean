import Vendor.Whole.Dec25.CongruentNumbers.SixModEight
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied

/-! Prints the axioms of the headline theorems of `docs/notes`. Not a member of the build: run it from the repository
root with `sh scripts/lean_queue.sh docs/notes/check/FirstObject.lean`. Each line should print `[propext, Classical.choice, Quot.sound]`. -/

#print axioms RH.CongruentNumber.isCongruent_of_mod_eight
#print axioms RH.DensityFunctional.sign_eq_neg_one_pow_rank
