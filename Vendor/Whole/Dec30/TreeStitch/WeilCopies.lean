import Vendor.Whole.Dec30.TreeStitch.Supply
import Vendor.Whole.Dec28.WeilRoots.WeilRoots
import Vendor.Whole.Dec28.WeilDischarge.WeilDischarge

/-!
# WeilCopies

`RH.GLnPolarized.WeilRoots` (Dec28) states its six results with the Weil conjectures
(`RHIntake.WeilDeligne.WeilConjecturesStatement`) as a hypothesis. AxiomMath's proof is compiled here as
`RH.WeilDischarge.weilConjectures` (`Ports/AxiomWeil`, every dimension); each result is restated with it supplied.

Each `supply` line adds one theorem, checked by the kernel; the hypotheses not proved anywhere stay as their source states them.
-/

namespace RH.TreeStitch.WeilCopies

supply RH.GLnPolarized.WeilRoots.exists_weilBody using RH.WeilDischarge.weilConjectures as exists_weilBody
supply RH.GLnPolarized.WeilRoots.weil_roots using RH.WeilDischarge.weilConjectures as weil_roots
supply RH.GLnPolarized.WeilRoots.roots_of_inCohomology using RH.WeilDischarge.weilConjectures as roots_of_inCohomology
supply RH.GLnPolarized.WeilRoots.roots_of_eqCohomology using RH.WeilDischarge.weilConjectures as roots_of_eqCohomology
supply RH.GLnPolarized.WeilRoots.isPure_of_inCohomology using RH.WeilDischarge.weilConjectures as isPure_of_inCohomology
supply RH.GLnPolarized.WeilRoots.isPure_of_eqCohomology using RH.WeilDischarge.weilConjectures as isPure_of_eqCohomology

end RH.TreeStitch.WeilCopies

#print axioms RH.TreeStitch.WeilCopies.exists_weilBody
#print axioms RH.TreeStitch.WeilCopies.weil_roots
#print axioms RH.TreeStitch.WeilCopies.roots_of_inCohomology
#print axioms RH.TreeStitch.WeilCopies.roots_of_eqCohomology
#print axioms RH.TreeStitch.WeilCopies.isPure_of_inCohomology
#print axioms RH.TreeStitch.WeilCopies.isPure_of_eqCohomology
