import Vendor.Whole.Dec25.NoEscape.Join
import Theorems.Thm_RH_Hardy_hardy_zeta
import Theorems.Thm_RH_DLadder_Four_jacobi_four_squares
import Vendor.Whole.Dec25.EichlerLink.Link
import Vendor.Whole.Dec25.EichlerNew.DimTwo

/-! Prints the axioms of the headline theorems of `docs/notes`. Not a member of the build: run it from the repository
root with `sh scripts/lean_queue.sh docs/notes/check/TableLineRungFour.lean`. Each line should print `[propext, Classical.choice, Quot.sound]`. -/

#print axioms RH.GravityLaw.NoEscapeProof.noEscape
#print axioms RH.Hardy.hardy_zeta
#print axioms RH.DLadder.Four.jacobi_four_squares
#print axioms RH.EichlerLink.eichler_link
#print axioms RH.EichlerNew.dimGammaZeroTwo
