import Vendor.Whole.Dec24.WittRoots.RootSide
import Vendor.Whole.Dec24.WittRoots.WittReal
import Vendor.Whole.Dec24.WittRoots.AutD16
import Vendor.Whole.Dec24.WittSixteen.ThetaRoots

/-! The axioms of the root side of Witt's classification in rank 16, and the check that the two halves compose into
`RH.D16Rung.WittRank16` (the named theorem `wittRank16` is written in `WittSixteen/Witt.lean`). -/

#print axioms RH.WittRoots.classifyConnected
#print axioms RH.WittRoots.rootBound
#print axioms RH.WittRoots.rootBound480
#print axioms RH.WittRoots.simpleRootsExist
#print axioms RH.WittRoots.identify_e8e8
#print axioms RH.WittRoots.identify_d16
#print axioms RH.WittRoots.witt_of_rootData_of
#print axioms RH.WittRoots.witt_of_rootData
#print axioms RH.WittRoots.wittR
#print axioms RH.WittRoots.autD16
#print axioms RH.WittRoots.notIsoR
#print axioms RH.WittRoots.autCard_eq_of_isometricD

example : RH.D16Rung.WittRank16 := fun _ hA =>
  RH.WittRoots.witt_of_rootData hA (RH.WittSixteen.rootData_of_goodLat hA)
