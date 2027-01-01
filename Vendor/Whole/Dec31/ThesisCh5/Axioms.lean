import Vendor.Whole.Dec31.ThesisCh5.Wires3
import Vendor.Whole.Dec31.ThesisCh5.Wires2
import Vendor.Whole.Dec31.ThesisCh5.Wires
import Vendor.Whole.Dec31.ThesisCh5.GraphTriple
import Vendor.Whole.Dec31.ThesisCh5.Chirality
import Vendor.Whole.Dec31.ThesisCh5.HeckeTable
import Vendor.Whole.Dec31.ThesisCh5.DiracKernel
import Vendor.Whole.Dec31.ThesisCh5.VacuumPrime
import Vendor.Whole.Dec31.ThesisCh5.FlipOrbits
import Vendor.Whole.Dec31.ThesisCh5.FrameworkPorts
import Vendor.Whole.Dec31.ThesisCh5.GoldenSurface
import Vendor.Whole.Dec31.ThesisCh5.BowenLanford
import Vendor.Whole.Dec31.ThesisCh5.DiracTriple
import Vendor.Whole.Dec31.ThesisCh5.Quick
import Vendor.Whole.Dec31.ThesisCh5.SmallEigenvalue

/-! Axioms of chapter 5's main theorems (expected: `propext`, `Classical.choice`, `Quot.sound` only). -/

#print axioms RH.ThesisCh5.Triple.incid_sq
#print axioms RH.ThesisCh5.Triple.dstar_mul_incid
#print axioms RH.ThesisCh5.Triple.dstar_mul_swapMat
#print axioms RH.ThesisCh5.Triple.dirac_sq
#print axioms RH.ThesisCh5.Triple.grading_anticomm
#print axioms RH.ThesisCh5.Triple.weighted_dirac_symm
#print axioms RH.ThesisCh5.Triple.real_structure_sq
#print axioms RH.ThesisCh5.Triple.real_structure_dirac
#print axioms RH.ThesisCh5.Triple.real_structure_grading
#print axioms RH.ThesisCh5.Triple.order_zero
#print axioms RH.ThesisCh5.Triple.order_one
#print axioms RH.ThesisCh5.Triple.brandt_incid_sq
#print axioms RH.ThesisCh5.Triple.brandt_dstar_mul_incid
#print axioms RH.ThesisCh5.Triple.brandt_dirac_sq_vertex
#print axioms RH.ThesisCh5.Triple.brandt_triple
#print axioms RH.ThesisCh5.Triple.oriented_edges
#print axioms RH.Thesis.Framework.Brandt.chebyshev_swap
#print axioms RH.Thesis.Framework.Brandt.chebyshev_swap_sends_to_other
#print axioms RH.ThesisCh5.Chirality.heckePowM_golden
#print axioms RH.ThesisCh5.Chirality.golden_trace
#print axioms RH.ThesisCh5.Chirality.orbitA_table
#print axioms RH.ThesisCh5.Chirality.orbitA_recurrence
#print axioms RH.ThesisCh5.Chirality.orbitA_charpoly
#print axioms RH.ThesisCh5.Chirality.sector_table
#print axioms RH.ThesisCh5.Chirality.pk_golden
#print axioms RH.ThesisCh5.Chirality.fRR_eq
#print axioms RH.ThesisCh5.Chirality.two_fRR_int
#print axioms RH.ThesisCh5.Chirality.fRR_zero
#print axioms RH.ThesisCh5.Chirality.fRR_values
#print axioms RH.ThesisCh5.HeckeTable.hecke_traces
#print axioms RH.ThesisCh5.HeckeTable.cross_hecke
#print axioms RH.ThesisCh5.HeckeTable.hecke_six_traces
#print axioms RH.ThesisCh5.HeckeTable.hashimoto_table
#print axioms RH.ThesisCh5.HeckeTable.tower_walks
#print axioms RH.ThesisCh5.HeckeTable.tower_chords
#print axioms RH.ThesisCh5.HeckeTable.det_197_is_points_167
#print axioms RH.ThesisCh5.HeckeTable.phonon_product
#print axioms RH.ThesisCh5.HeckeTable.rational_ssj
#print axioms RH.ThesisCh5.HeckeTable.cm_j_mod_167
#print axioms RH.ThesisCh5.HeckeTable.e197_invariants
#print axioms RH.ThesisCh5.HeckeTable.e197_sym2_and_euler
#print axioms RH.ThesisCh5.HeckeTable.class_numbers_163
#print axioms RH.ThesisCh5.HeckeTable.kronecker_table
#print axioms RH.ThesisCh5.HeckeTable.closure_sums
#print axioms RH.ThesisCh5.Triple.connected
#print axioms RH.ThesisCh5.Triple.ker_dE
#print axioms RH.ThesisCh5.Triple.rank_dE
#print axioms RH.ThesisCh5.Triple.rank_dstarE
#print axioms RH.ThesisCh5.Triple.finrank_ker_dstarE
#print axioms RH.ThesisCh5.Triple.dirac_zero_modes
#print axioms RH.ThesisCh5.VacuumPrime.genus_167
#print axioms RH.ThesisCh5.VacuumPrime.genus_163
#print axioms RH.ThesisCh5.VacuumPrime.genus_shortlist
#print axioms RH.ThesisCh5.VacuumPrime.cusp_dims
#print axioms RH.ThesisCh5.VacuumPrime.cavity_lock
#print axioms RH.ThesisCh5.VacuumPrime.vacuum_prime_conditions
#print axioms RH.ThesisCh5.FlipOrbits.walks_are_orbit_sums
#print axioms RH.ThesisCh5.FlipOrbits.prime_orbits_167
#print axioms RH.ThesisCh5.FlipOrbits.prime_orbits_197
#print axioms RH.ThesisCh5.FlipOrbits.det_as_orbits
#print axioms RH.Thesis.Framework.Brandt.hss_167_grounded
#print axioms RH.Thesis.Framework.Brandt.brandt_weights_grounded
#print axioms RH.Thesis.Framework.Brandt.genusX0_is_riemann_hurwitz
#print axioms RH.Thesis.Framework.Brandt.Ch5.theorem_16L_conditions
#print axioms RH.Thesis.Framework.Brandt.Ch5.photon_zero_energy
#print axioms RH.Thesis.Framework.Brandt.Ch5.gap_positive
#print axioms RH.Thesis.Framework.Brandt.Ch5.hodge_matches_cp3
#print axioms RH.Thesis.Framework.Brandt.DiracResonance.chiral_167_grounded
#print axioms RH.Thesis.Framework.Brandt.LeptonPhiDepth.n_e_via_nb6
#print axioms RH.Thesis.Framework.Substrate.E8F4G2.e8_branching_dim
#print axioms RH.Thesis.Framework.Brandt.VelocitySpectrum.velocity_sum_rule
#print axioms RH.Thesis.Framework.OrbitPolynomials.qa_at_two
#print axioms RH.Thesis.Framework.YangMills.mass_gap_positive_at_q17
#print axioms RH.ThesisCh5.Wires.cusp_gap
#print axioms RH.ThesisCh5.Wires.cusp_ihara_circle
#print axioms RH.ThesisCh5.Wires.ramanujan_winding
#print axioms RH.ThesisCh5.Wires.gap_floor
#print axioms RH.ThesisCh5.Wires.deuring_every_level
#print axioms RH.ThesisCh5.Wires.class_relation_two
#print axioms RH.ThesisCh5.Wires.golden_census
#print axioms RH.ThesisCh5.Wires.golden_odd
#print axioms RH.ThesisCh5.Wires.hop_wires
#print axioms RH.ThesisCh5.Wires2.isogeny_graph
#print axioms RH.ThesisCh5.Wires2.network_shape
#print axioms RH.ThesisCh5.Wires2.fricke
#print axioms RH.ThesisCh5.Wires2.hecke_algebra
#print axioms RH.ThesisCh5.Wires2.pencil
#print axioms RH.ThesisCh5.Wires3.ogg_wire
#print axioms RH.ThesisCh5.Wires3.e197_wire
#print axioms RH.ThesisCh5.Wires3.golden_primes
#print axioms RH.ThesisCh5.Wires3.counts
#print axioms RH.ThesisCh5.Wires3.e8_wire
#print axioms RH.ThesisCh5.Wires3.golden_side
#print axioms RH.ThesisCh5.Wires3.landau
#print axioms RH.ThesisCh5.Wires3.alpha_backbones

-- GoldenSurface
#print axioms RH.ThesisCh5.GoldenSurface.goldenRep_injective
#print axioms RH.ThesisCh5.GoldenSurface.det_goldenRep
#print axioms RH.ThesisCh5.GoldenSurface.onGoldenZ_mul
#print axioms RH.ThesisCh5.GoldenSurface.golden_of_commute
#print axioms RH.ThesisCh5.GoldenSurface.golden_commutant
#print axioms RH.ThesisCh5.GoldenSurface.index_one
#print axioms RH.ThesisCh5.GoldenSurface.hecke_elements
#print axioms RH.ThesisCh5.GoldenSurface.rank_one_of_finrank_two
#print axioms RH.ThesisCh5.GoldenSurface.root_number
#print axioms RH.ThesisCh5.GoldenSurface.analytic_rank_one
#print axioms RH.ThesisCh5.GoldenSurface.rank_two
#print axioms RH.ThesisCh5.GoldenSurface.sha_finite
#print axioms RH.ThesisCh5.GoldenSurface.mordell_weil_golden
#print axioms RH.ThesisCh5.GoldenSurface.heegner_span
#print axioms RH.ThesisCh5.GoldenSurface.multiplier_norms
#print axioms RH.ThesisCh5.GoldenSurface.kohnen_inert
#print axioms RH.ThesisCh5.GoldenSurface.kohnen_values
#print axioms RH.ThesisCh5.GoldenSurface.heegner_unit
#print axioms RH.ThesisCh5.GoldenSurface.heegner_norms_below_200
#print axioms RH.ThesisCh5.GoldenSurface.heegner_571
#print axioms RH.ThesisCh5.GoldenSurface.moduli_dims

-- BowenLanford
#print axioms RH.ThesisCh5.BowenLanford.card_periodic_eq_sum
#print axioms RH.ThesisCh5.BowenLanford.card_exact_eq_mul
#print axioms RH.ThesisCh5.BowenLanford.periodic_eq_orbit_sum
#print axioms RH.ThesisCh5.BowenLanford.card_path
#print axioms RH.ThesisCh5.BowenLanford.card_fix
#print axioms RH.ThesisCh5.BowenLanford.edge_trace
#print axioms RH.ThesisCh5.BowenLanford.orbitWeight_eq_orbits
#print axioms RH.ThesisCh5.BowenLanford.prime_orbits_167_counted
#print axioms RH.ThesisCh5.BowenLanford.prime_orbits_197_counted
#print axioms RH.ThesisCh5.BowenLanford.prime_orbits_263_counted
#print axioms RH.ThesisCh5.BowenLanford.prime_orbits_349_counted
#print axioms RH.ThesisCh5.BowenLanford.pencil_rescale
#print axioms RH.ThesisCh5.BowenLanford.pencil_newforms
#print axioms RH.ThesisCh5.BowenLanford.pencil_parity

-- DiracTriple
#print axioms RH.ThesisCh5.DiracTriple.det_Q
#print axioms RH.ThesisCh5.DiracTriple.rank_Q
#print axioms RH.ThesisCh5.DiracTriple.lip_eq_zero_iff
#print axioms RH.ThesisCh5.DiracTriple.connes_two_eleven
#print axioms RH.ThesisCh5.DiracTriple.dirac_lift
#print axioms RH.ThesisCh5.DiracTriple.grading_lift
#print axioms RH.ThesisCh5.DiracTriple.realStr_lift
#print axioms RH.ThesisCh5.DiracTriple.repSource_lift
#print axioms RH.ThesisCh5.DiracTriple.frobenius_lift

-- Quick
#print axioms RH.ThesisCh5.Quick.supersingular_count
#print axioms RH.ThesisCh5.Quick.hss_167
#print axioms RH.ThesisCh5.Quick.hss_mod_twelve
#print axioms RH.ThesisCh5.Quick.prime_of_hss
#print axioms RH.ThesisCh5.Quick.census
#print axioms RH.ThesisCh5.Quick.golden_norms
#print axioms RH.ThesisCh5.Quick.voronoi_genus
#print axioms RH.ThesisCh5.Quick.braid_psl
#print axioms RH.ThesisCh5.Quick.stab_complex_linear
#print axioms RH.ThesisCh5.Quick.fano_b
#print axioms RH.ThesisCh5.Quick.colour_split
#print axioms RH.ThesisCh5.Quick.e6_count
#print axioms RH.ThesisCh5.Quick.rest_count
#print axioms RH.ThesisCh5.Quick.multigraph
#print axioms RH.ThesisCh5.Quick.gaussian_gram_det
#print axioms RH.ThesisCh5.Quick.gaussian_minimal
#print axioms RH.ThesisCh5.Quick.geodesic_selection
#print axioms RH.ThesisCh5.Quick.no_golden_geodesic

-- SmallEigenvalue
#print axioms RH.ThesisCh5.SmallEigenvalue.small_root
#print axioms RH.ThesisCh5.SmallEigenvalue.smallest_eigenvalue
#print axioms RH.ThesisCh5.SmallEigenvalue.near_right_angle
