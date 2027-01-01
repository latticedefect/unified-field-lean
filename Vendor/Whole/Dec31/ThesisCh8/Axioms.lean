import Vendor.Whole.Dec31.ThesisCh8.HeckeT6
import Vendor.Whole.Dec31.ThesisCh8.Lattice26
import Vendor.Whole.Dec31.ThesisCh8.F4G2
import Vendor.Whole.Dec31.ThesisCh8.Hecke13
import Vendor.Whole.Dec31.ThesisCh8.Su3Stab
import Vendor.Whole.Dec31.ThesisCh8.Pentagon
import Vendor.Whole.Dec31.ThesisCh8.Closures
import Vendor.Whole.Dec31.ThesisCh8.Casimir
import Vendor.Whole.Dec31.ThesisCh8.Photon
import Vendor.Whole.Dec31.ThesisCh8.Tables
import Vendor.Whole.Dec31.ThesisCh8.FanoAut
import Vendor.Whole.Dec31.ThesisCh8.HeckeCharpoly
import Vendor.Whole.Dec31.ThesisCh8.DerOct
import Vendor.Whole.Dec31.ThesisCh8.FrameworkGauge
import Vendor.Whole.Dec31.ThesisCh8.Counts

/-! Axioms of every main theorem of `Vendor/Whole/Dec31/ThesisCh8/` (thesis chapter 8, September text). -/

#print axioms RH.ThesisCh8.Sept.nbr_orbits
#print axioms RH.ThesisCh8.Sept.invariant_dim
#print axioms RH.ThesisCh8.Sept.trace_ray
#print axioms RH.ThesisCh8.Sept.two_thirds
#print axioms RH.ThesisCh8.Sept.axis_shadow
#print axioms RH.ThesisCh8.Sept.Oh_facts
#print axioms RH.ThesisCh8.Sept.Oh_card_eq_f4
#print axioms RH.ThesisCh8.Sept.shell_sections
#print axioms RH.ThesisCh8.Sept.isco_extremal
#print axioms RH.ThesisCh8.Sept.string_dimension
#print axioms RH.ThesisCh8.Sept.spin_ladder
#print axioms RH.ThesisCh8.Sept.finrank_traceless
#print axioms RH.ThesisCh8.Sept.gluon_count
#print axioms RH.ThesisCh8.Sept.trace_split
#print axioms RH.ThesisCh8.Sept.scalar_central
#print axioms RH.ThesisCh8.Sept.jacobi
#print axioms RH.ThesisCh8.Sept.gm_traceless
#print axioms RH.ThesisCh8.Sept.gm_orth
#print axioms RH.ThesisCh8.Sept.gm_linearIndependent
#print axioms RH.ThesisCh8.Sept.casimir_fund
#print axioms RH.ThesisCh8.Sept.triality
#print axioms RH.ThesisCh8.Sept.centre_cube_roots
#print axioms RH.ThesisCh8.Sept.betaZero
#print axioms RH.ThesisCh8.Sept.colour_cycle
#print axioms RH.ThesisCh8.Sept.card_GL32
#print axioms RH.ThesisCh8.Sept.primes_168
#print axioms RH.ThesisCh8.Sept.fano_is_pg22
#print axioms RH.ThesisCh8.Sept.colour_matter_incidence
#print axioms RH.ThesisCh8.Sept.incidences
#print axioms RH.ThesisCh8.Sept.hamming
#print axioms RH.ThesisCh8.Sept.hamming_lines
#print axioms RH.ThesisCh8.Sept.lines_span
#print axioms RH.ThesisCh8.Sept.design_moments
#print axioms RH.ThesisCh8.Sept.structure_factor
#print axioms RH.ThesisCh8.Sept.second_bilinear
#print axioms RH.ThesisCh8.Sept.frame
#print axioms RH.ThesisCh8.Sept.rootMat_gram
#print axioms RH.ThesisCh8.Sept.gram
#print axioms RH.ThesisCh8.Sept.axis_cross_moments
#print axioms RH.ThesisCh8.Sept.rows
#print axioms RH.ThesisCh8.Sept.cavity
#print axioms RH.ThesisCh8.Sept.orbitB_hashimoto
#print axioms RH.ThesisCh8.Sept.orbitB_power_sums
#print axioms RH.ThesisCh8.Sept.golden_split
#print axioms RH.ThesisCh8.Sept.golden_collapse
#print axioms RH.ThesisCh8.Sept.cross_level
#print axioms RH.ThesisCh8.Sept.colour_split
#print axioms RH.ThesisCh8.Sept.three_references
#print axioms RH.ThesisCh8.Sept.pentagonal
#print axioms RH.Thesis.Framework.Substrate.GaugeGroupFCC.su3_gluon_count_tree
#print axioms RH.Thesis.Framework.Substrate.GaugeGroupFCC.gellmann_total_count_tree
#print axioms RH.Thesis.Framework.Substrate.GaugeGroupFCC.casimir_tree
#print axioms RH.Thesis.Framework.Substrate.GaugeGroupFCC.total_root_moment_tree
#print axioms RH.Thesis.Framework.Substrate.GaugeGroupFCC.oh_order_tree
#print axioms RH.Thesis.Framework.Substrate.GaugeGroupPhyslib.framework_gauge_total_tree
#print axioms RH.Thesis.Framework.Substrate.SU3Convergence.gauge_matter_partition_tree
#print axioms RH.Thesis.Framework.Substrate.MagicSquareColumn.mckay_tree
#print axioms RH.Thesis.Framework.Substrate.MagicSquareColumn.triality_corner
#print axioms RH.Thesis.Framework.Substrate.F4AsMatter.F4_tree
#print axioms RH.Thesis.Framework.Substrate.FanoOctonion.fano_aut_order_tree
#print axioms RH.Thesis.Framework.Substrate.FanoOctonion.fano_lines_eq_b
#print axioms RH.Thesis.Framework.Brandt.E8ColorDecomposition.c3_color_decomposition
#print axioms RH.Thesis.Framework.Brandt.RootSectorDecomposition.brandt_sector_correspondence_tree
#print axioms RH.Thesis.Framework.Brandt.RootSectorDecomposition.row_sums_tree
#print axioms RH.Thesis.Framework.YangMills.BetaZeroFactorization.β₀_is_orbit_b_3walk_tree
#print axioms RH.Thesis.Framework.YangMills.BetaZeroFactorization.betaZero_factorization
#print axioms RH.ThesisCh8.Sept.f4_frame
#print axioms RH.ThesisCh8.Sept.voronoi_vertices
#print axioms RH.ThesisCh8.Sept.rotation_classes
#print axioms RH.ThesisCh8.Sept.halves_not_designs
#print axioms RH.ThesisCh8.Sept.neighbours_coloured
#print axioms RH.ThesisCh8.Sept.fierz
#print axioms RH.ThesisCh8.Sept.sandwich
#print axioms RH.ThesisCh8.Sept.casimir_adj
#print axioms RH.ThesisCh8.Sept.photon_every_level
#print axioms RH.ThesisCh8.Sept.photon_is_eigenvalue
#print axioms RH.ThesisCh8.Sept.e8_eq
#print axioms RH.ThesisCh8.Sept.root_types
#print axioms RH.ThesisCh8.Sept.tables
#print axioms RH.ThesisCh8.Sept.neutral_to_coloured
#print axioms RH.ThesisCh8.Sept.not_a_duality
#print axioms RH.ThesisCh8.Sept.chirality
#print axioms RH.ThesisCh8.Sept.sector_frames
#print axioms RH.ThesisCh8.Sept.blockMat_eigen
#print axioms RH.ThesisCh8.Sept.eigP_inv
#print axioms RH.ThesisCh8.Sept.aut168
#print axioms RH.ThesisCh8.Sept.perms_ok
#print axioms RH.ThesisCh8.Sept.weight_thirteen_zero
#print axioms RH.ThesisCh8.Sept.charpoly_of_krylov
#print axioms RH.ThesisCh8.Sept.charpoly_B3
#print axioms RH.ThesisCh8.Sept.charpoly_B7
#print axioms RH.ThesisCh8.Sept.factor3
#print axioms RH.ThesisCh8.Sept.factor7
#print axioms RH.ThesisCh8.Sept.factor5
#print axioms RH.ThesisCh8.Sept.hashimoto_T3_T7
#print axioms RH.ThesisCh8.Sept.hashimoto_T5
#print axioms RH.ThesisCh8.Sept.finrank_der
#print axioms RH.ThesisCh8.Sept.finrank_stab
#print axioms RH.ThesisCh8.Sept.e7_images
#print axioms RH.ThesisCh8.Sept.adQ_in_G2
#print axioms RH.ThesisCh8.Sept.der_coord_injective
#print axioms RH.ThesisCh8.Sept.charpoly_B13
#print axioms RH.ThesisCh8.Sept.factor13
#print axioms RH.ThesisCh8.Sept.hashimoto_T13
#print axioms RH.ThesisCh8.Sept.Jm_is_left_mul
#print axioms RH.ThesisCh8.Sept.Jm_sq
#print axioms RH.ThesisCh8.Sept.stab_le_su3
#print axioms RH.ThesisCh8.Sept.su3_coord_injective
#print axioms RH.ThesisCh8.Sept.stab_eq_su3
#print axioms RH.ThesisCh8.Sept.finrank_su3Q
#print axioms RH.ThesisCh8.Sept.euler_pentagonal
#print axioms RH.ThesisCh8.Sept.gp_values
#print axioms RH.ThesisCh8.Sept.coeff_gp
#print axioms RH.ThesisCh8.Sept.t6_comm
#print axioms RH.ThesisCh8.Sept.t6_golden
#print axioms RH.ThesisCh8.Sept.t6_photon
#print axioms RH.ThesisCh8.Sept.p3_T6
#print axioms RH.ThesisCh8.Sept.no_even_unimodular_26
#print axioms RH.ThesisCh8.Sept.no_even_gram_26
#print axioms RH.ThesisCh8.Sept.phiF_root_system
#print axioms RH.ThesisCh8.Sept.phiG_root_system
#print axioms RH.ThesisCh8.Sept.branching
