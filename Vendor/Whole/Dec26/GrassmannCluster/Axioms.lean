import Vendor.Whole.Dec26.GrassmannCluster.GrassmannE8
import Vendor.Whole.Dec26.GrassmannCluster.Triality
import Vendor.Whole.Dec26.GrassmannCluster.Seam
import Vendor.Whole.Dec26.GrassmannCluster.Ladder
import Vendor.Whole.Dec26.GrassmannCluster.LadderLattice
import Vendor.Whole.Dec26.GrassmannCluster.SurfaceMap
import Vendor.Whole.Dec26.GrassmannCluster.Friezes
import Vendor.Whole.Dec26.GrassmannCluster.Leech
import Vendor.Whole.Dec26.GrassmannCluster.X1152
import Vendor.Whole.Dec26.GrassmannCluster.Milnor
import Vendor.Whole.Dec26.GrassmannCluster.GompfNucleus
import Vendor.Whole.Dec26.GrassmannCluster.FibonacciOrder
import Vendor.Whole.Dec26.GrassmannCluster.PeriodGroup
import Vendor.Whole.Dec26.GrassmannCluster.X1152Point

/-! The axioms of the GrassmannCluster theorems (`lake env lean Vendor/Whole/Dec26/GrassmannCluster/Axioms.lean`). -/

#print axioms RH.GrassmannCluster.gr38_typeE8
#print axioms RH.GrassmannCluster.gr38_lattice
#print axioms RH.GrassmannCluster.gr47_typeE6
#print axioms RH.GrassmannCluster.grid_transpose_3_2
#print axioms RH.GrassmannCluster.gr48_elliptic_E7
#print axioms RH.GrassmannCluster.gr39_elliptic_E8
#print axioms RH.GrassmannCluster.gr36_star
#print axioms RH.GrassmannCluster.companion_Bstar
#print axioms RH.GrassmannCluster.pl_eq_det
#print axioms RH.GrassmannCluster.exchange_centre
#print axioms RH.GrassmannCluster.starVar_rot2
#print axioms RH.GrassmannCluster.X_rot2
#print axioms RH.GrassmannCluster.bas_roots
#print axioms RH.GrassmannCluster.lisi_tri_eq_rot2
#print axioms RH.GrassmannCluster.left_half
#print axioms RH.GrassmannCluster.seam
#print axioms RH.GrassmannCluster.A38_E8
#print axioms RH.GrassmannCluster.halves_D4
#print axioms RH.GrassmannCluster.glueClass_eq_zero_iff
#print axioms RH.GrassmannCluster.glueClass_tri
#print axioms RH.GrassmannCluster.rootsDbl_toFinset
#print axioms RH.GrassmannCluster.glue_root_counts
#print axioms RH.GrassmannCluster.penta_eq
#print axioms RH.GrassmannCluster.det_penta
#print axioms RH.GrassmannCluster.det_penta_periodic
#print axioms RH.GrassmannCluster.grid_snake
#print axioms RH.GrassmannCluster.ladder_periodic
#print axioms RH.GrassmannCluster.ladder_det_mod6
#print axioms RH.GrassmannCluster.allPlus_grid_2_4
#print axioms RH.GrassmannCluster.IsoZ.trans
#print axioms RH.GrassmannCluster.IsoZ.blocks
#print axioms RH.GrassmannCluster.Dinv_corner
#print axioms RH.GrassmannCluster.penta_split
#print axioms RH.GrassmannCluster.penta12_E8UU
#print axioms RH.GrassmannCluster.ladder_step
#print axioms RH.GrassmannCluster.ladder_base
#print axioms RH.GrassmannCluster.frame_base
#print axioms RH.GrassmannCluster.frame_step
#print axioms RH.GrassmannCluster.frame_chi2
#print axioms RH.GrassmannCluster.U_split
#print axioms RH.GrassmannCluster.fibre_section
#print axioms RH.GrassmannCluster.frame_E8
#print axioms RH.GrassmannCluster.ns_basis
#print axioms RH.GrassmannCluster.perp_mem_span
#print axioms RH.GrassmannCluster.gr38_is_frame
#print axioms RH.GrassmannCluster.frame_roots
#print axioms RH.GrassmannCluster.plucker_roots
#print axioms RH.GrassmannCluster.frame_height_pos
#print axioms RH.GrassmannCluster.fan_count
#print axioms RH.GrassmannCluster.fan_diagonals_one
#print axioms RH.GrassmannCluster.fan_rowForm_interior
#print axioms RH.GrassmannCluster.allPlus_grid1
#print axioms RH.GrassmannCluster.fan_lens_form
#print axioms RH.GrassmannCluster.zW_isotropic
#print axioms RH.GrassmannCluster.e8cube_leech
#print axioms RH.GrassmannCluster.rung_chi3_leech
#print axioms RH.GrassmannCluster.x1152_embedding
#print axioms RH.GrassmannCluster.IsoZ.embed
#print axioms RH.GrassmannCluster.x1152_in_rung
#print axioms RH.GrassmannCluster.IsoZ.symm
#print axioms RH.GrassmannCluster.milnorSign_sq
#print axioms RH.GrassmannCluster.arrow_pair
#print axioms RH.GrassmannCluster.milnor_ladder
#print axioms RH.GrassmannCluster.milnor_iso_ladder
#print axioms RH.GrassmannCluster.milnor_base
#print axioms RH.GrassmannCluster.milnor_step
#print axioms RH.GrassmannCluster.milnor_frame
#print axioms RH.GrassmannCluster.milnorSign_det
#print axioms RH.GrassmannCluster.milnor_det
#print axioms RH.GrassmannCluster.milnor_E8
#print axioms RH.GrassmannCluster.cert_E8_eq
#print axioms RH.GrassmannCluster.icosian_iso_E8
#print axioms RH.GrassmannCluster.milnor_icosian
#print axioms RH.GrassmannCluster.milnor_E8_det
#print axioms RH.GrassmannCluster.klein_relation
#print axioms RH.GrassmannCluster.klein_order_five
#print axioms RH.GrassmannCluster.IsoZ.neg
#print axioms RH.GrassmannCluster.milnor_cast
#print axioms RH.GrassmannCluster.milnor_frame_all
#print axioms RH.GrassmannCluster.milnor_rung_det
#print axioms RH.GrassmannCluster.nucleus_det
#print axioms RH.GrassmannCluster.nucleus_even
#print axioms RH.GrassmannCluster.nucleus_odd
#print axioms RH.GrassmannCluster.gompf_split
#print axioms RH.GrassmannCluster.gompf_rank
#print axioms RH.GrassmannCluster.gompf_det
#print axioms RH.GrassmannCluster.gompf_two
#print axioms RH.GrassmannCluster.Pg1_mul_Qg1
#print axioms RH.GrassmannCluster.Pg1_gram
#print axioms RH.GrassmannCluster.gompf_one
#print axioms RH.GrassmannCluster.cusp_monodromy
#print axioms RH.GrassmannCluster.chain_relation
#print axioms RH.GrassmannCluster.nucleus_milnor_monodromy
#print axioms RH.GrassmannCluster.fib_sq
#print axioms RH.GrassmannCluster.det_golden
#print axioms RH.GrassmannCluster.inFibOrder_iff
#print axioms RH.GrassmannCluster.InFibOrder.mul
#print axioms RH.GrassmannCluster.InFibOrder.adjugate
#print axioms RH.GrassmannCluster.golden_no_root_two
#print axioms RH.GrassmannCluster.golden_no_root_three
#print axioms RH.GrassmannCluster.gaussian_root_two
#print axioms RH.GrassmannCluster.eisenstein_root_three
#print axioms RH.GrassmannCluster.mem_dual_iff
#print axioms RH.GrassmannCluster.dualVec_injective
#print axioms RH.GrassmannCluster.det_dualVec
#print axioms RH.GrassmannCluster.gfib_form
#print axioms RH.GrassmannCluster.fib_T'
#print axioms RH.GrassmannCluster.fib_iso
#print axioms RH.GrassmannCluster.fib_complement
#print axioms RH.GrassmannCluster.fibUnit_acts
#print axioms RH.GrassmannCluster.bil_star_dual
#print axioms RH.GrassmannCluster.mem_star_iff
#print axioms RH.GrassmannCluster.star_cyclic
#print axioms RH.GrassmannCluster.w_order
#print axioms RH.GrassmannCluster.bil_w
#print axioms RH.GrassmannCluster.disc_aut
#print axioms RH.GrassmannCluster.cartan_disc
#print axioms RH.GrassmannCluster.cartan_trivial
#print axioms RH.GrassmannCluster.sigma_flip
#print axioms RH.GrassmannCluster.flip_classes
#print axioms RH.GrassmannCluster.sigma_lattice
#print axioms RH.GrassmannCluster.sigmaTwo_lattice
#print axioms RH.GrassmannCluster.sigmaThree_lattice
#print axioms RH.GrassmannCluster.sigma_disc
#print axioms RH.GrassmannCluster.sigmaTwo_disc
#print axioms RH.GrassmannCluster.sigmaThree_disc
#print axioms RH.GrassmannCluster.single_flips_not_sign
#print axioms RH.GrassmannCluster.cartan_sl2_card
#print axioms RH.GrassmannCluster.quartic_swap
#print axioms RH.GrassmannCluster.pts_on
#print axioms RH.GrassmannCluster.pts_swap
#print axioms RH.GrassmannCluster.jMap_of_cross
#print axioms RH.GrassmannCluster.jMap_X1152
#print axioms RH.GrassmannCluster.jMap_CM
#print axioms RH.GrassmannCluster.jS_cube
#print axioms RH.GrassmannCluster.point_E
#print axioms RH.GrassmannCluster.jS_E
#print axioms RH.GrassmannCluster.jS_CM
#print axioms RH.GrassmannCluster.points_CM
#print axioms RH.GrassmannCluster.curveE_Δ
#print axioms RH.GrassmannCluster.E_j
#print axioms RH.GrassmannCluster.jE_sub_1728
#print axioms RH.GrassmannCluster.cartan_disc_factor
#print axioms RH.GrassmannCluster.trace_197
#print axioms RH.GrassmannCluster.trace_223
