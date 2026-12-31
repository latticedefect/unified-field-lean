import Vendor.Whole.Dec30.TreeStitch.Supply
import Vendor.Whole.Dec24.SpectralShtuka.SpectralLattices
import Vendor.Whole.Dec24.WittSixteen.Witt
import Vendor.Whole.Dec24.WittRoots.Genus16
import Vendor.Whole.Dec24.WittRoots.RootSide
import Vendor.Whole.Dec24.PlaneJoins.NeighbourGenus16
import Vendor.Whole.Dec24.D16Rung.IdentifyFrames
import Vendor.Whole.Dec15.FamilyNodes.TwistStitch
import Vendor.Whole.Dec15.ShellInertia.ShellInertia

/-!
# LatticeCopies

Lattice copies tied to their proofs: the rank-16 neighbour count of the spectral shtuka (`RH.SpectralShtuka`, from Witt's
classification `RH.WittSixteen.wittRank16`), the rank-16 genus and root-side Witt statements of `RH.WittRoots` (from
`RH.PlaneJoins.nbrClause16` and `RH.D16Rung`'s frame identifications), and the twist stitch of `RH.FamilyNodes` (from the four
shells of `RH.ShellInertia`).

Each `supply` line adds one theorem, checked by the kernel; the hypotheses not proved anywhere stay as their source states them.
-/

namespace RH.TreeStitch.LatticeCopies

supply RH.SpectralShtuka.rank16_nbr_eq_nbCount using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as rank16_nbr_eq_nbCount
supply RH.SpectralShtuka.shtuka_picture_lattices using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as shtuka_picture_lattices
supply RH.SpectralShtuka.shtuka_picture_5040_lattices using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as shtuka_picture_5040_lattices
supply RH.SpectralShtuka.nbCount_eq_ramanujan using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as nbCount_eq_ramanujan
supply RH.SpectralShtuka.dvd_nbCount using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as dvd_nbCount
supply RH.SpectralShtuka.deligne_at_iff_lattice_window using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as deligne_at_iff_lattice_window
supply RH.SpectralShtuka.lehmer_at_iff_lattice_count using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as lehmer_at_iff_lattice_count
supply RH.WittRoots.isGenusOfLattices_rank16_of using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as isGenusOfLattices_rank16_of
supply RH.WittRoots.witt_of_rootData_of using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as witt_of_rootData_of
supply RH.FamilyNodes.conj_of_agree5040_shells using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as conj_of_agree5040_shells
supply RH.FamilyNodes.deligneDeltaShells_iff_mend using RH.WittSixteen.wittRank16 RH.PlaneJoins.nbrClause16 RH.D16Rung.identifyD16_frames RH.D16Rung.identifyE8E8_frames RH.ShellInertia.shellInertia_two RH.ShellInertia.shellInertia_three RH.ShellInertia.shellInertia_five RH.ShellInertia.shellInertia_seven as deligneDeltaShells_iff_mend

end RH.TreeStitch.LatticeCopies

#print axioms RH.TreeStitch.LatticeCopies.rank16_nbr_eq_nbCount
#print axioms RH.TreeStitch.LatticeCopies.shtuka_picture_lattices
#print axioms RH.TreeStitch.LatticeCopies.shtuka_picture_5040_lattices
#print axioms RH.TreeStitch.LatticeCopies.nbCount_eq_ramanujan
#print axioms RH.TreeStitch.LatticeCopies.dvd_nbCount
#print axioms RH.TreeStitch.LatticeCopies.deligne_at_iff_lattice_window
#print axioms RH.TreeStitch.LatticeCopies.lehmer_at_iff_lattice_count
#print axioms RH.TreeStitch.LatticeCopies.isGenusOfLattices_rank16_of
#print axioms RH.TreeStitch.LatticeCopies.witt_of_rootData_of
#print axioms RH.TreeStitch.LatticeCopies.conj_of_agree5040_shells
#print axioms RH.TreeStitch.LatticeCopies.deligneDeltaShells_iff_mend
