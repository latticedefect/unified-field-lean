import Vendor.Whole.Dec25.SpectralWeight.SlabRatio
import Vendor.Whole.Dec25.ToricCode.CentreArea

/-! Prints the axioms of the headline theorems of `docs/notes`. Not a member of the build: run it from the repository
root with `sh scripts/lean_queue.sh docs/notes/check/GaugeSide.lean`. Each line should print `[propext, Classical.choice, Quot.sound]`. -/

#print axioms RH.SpectralWeight.uniformGap_fourteenth
#print axioms RH.ToricCode.wilson_area_strong_su
