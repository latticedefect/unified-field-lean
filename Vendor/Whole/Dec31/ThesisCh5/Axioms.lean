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
