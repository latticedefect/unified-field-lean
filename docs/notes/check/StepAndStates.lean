import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec24.D16Rung.Gap
import Vendor.Whole.Dec24.NiemeierClasses.NiemeierTheorem
import Vendor.Whole.Dec24.WittSixteen.Witt
import Vendor.Whole.Dec24.WittEight.Mordell
import Vendor.Whole.Dec24.WittRoots.Classify
import Vendor.Whole.Dec24.PackingJoins.NiemeierOptimal
import Vendor.Whole.Dec25.PictureJoins.LadderHecke

/-! Prints the axioms of the headline theorems of `docs/notes`. Not a member of the build: run it from the repository
root with `sh scripts/lean_queue.sh docs/notes/check/StepAndStates.lean`. Each line should print `[propext, Classical.choice, Quot.sound]`. -/

#print axioms RH.D16Rung.map_nbrIso
#print axioms RH.D16Rung.massGap16_of_ward
#print axioms RH.NiemeierClasses.niemeier
#print axioms RH.NiemeierClasses.niemeierR
#print axioms RH.WittSixteen.wittRank16
#print axioms RH.WittEight.mordellRank8
#print axioms RH.WittRoots.classifyConnected
#print axioms RH.PackingJoins.niemeier_optimal_iff
#print axioms RH.PictureJoins.ladder_hecke
