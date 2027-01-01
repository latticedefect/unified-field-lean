import Vendor.Whole.Dec31.ThesisCh10.Colour
import Vendor.Whole.Dec31.ThesisCh10.Clifford
import Vendor.Whole.Dec31.ThesisCh10.Ihara
import Vendor.Whole.Dec31.ThesisCh10.Action
import Vendor.Whole.Dec31.ThesisCh10.Continuum
import Vendor.Whole.Dec31.ThesisCh10.Spacetime

/-! # Thesis chapter 10 (September text): the axioms of the main theorems. Work list
`dag/plans/2027-01-01_thesis_ch10_lean_todo.md`. -/

#print axioms RH.ThesisCh10.Colour.proper
#print axioms RH.ThesisCh10.Colour.split_sum
#print axioms RH.ThesisCh10.Colour.M3_eq
#print axioms RH.ThesisCh10.Colour.coarsened_invariants
#print axioms RH.ThesisCh10.Colour.M1_charpoly
#print axioms RH.ThesisCh10.Colour.eisenstein_mersenne
#print axioms RH.ThesisCh10.Colour.golden_sector_sums
#print axioms RH.ThesisCh10.Colour.only_green_commutes
#print axioms RH.ThesisCh10.Colour.commutator_norms
#print axioms RH.ThesisCh10.Colour.framework_arith
#print axioms RH.ThesisCh10.Clifford.asym_four
#print axioms RH.ThesisCh10.Clifford.antisym_sq
#print axioms RH.ThesisCh10.Clifford.block1_pauli
#print axioms RH.ThesisCh10.Clifford.block2_pauli
#print axioms RH.ThesisCh10.Clifford.block_charpolys
#print axioms RH.ThesisCh10.Clifford.ratio_product
#print axioms RH.ThesisCh10.Clifford.gam_squares
#print axioms RH.ThesisCh10.Clifford.g5_rel
#print axioms RH.ThesisCh10.Clifford.field_strengths
#print axioms RH.ThesisCh10.Clifford.quaternion_cl03
#print axioms RH.ThesisCh10.Clifford.correlator
#print axioms RH.ThesisCh10.Clifford.asym_levels
#print axioms RH.ThesisCh10.Clifford.residues
#print axioms RH.ThesisCh10.Clifford.finite_spin_coeffs
#print axioms RH.ThesisCh10.Clifford.quartic_cancels
#print axioms RH.ThesisCh10.Ihara.bass_change
#print axioms RH.ThesisCh10.Ihara.log_bass
#print axioms RH.ThesisCh10.Ihara.fugacity
#print axioms RH.ThesisCh10.Ihara.ramanujan_circle
#print axioms RH.ThesisCh10.Ihara.ramanujan_circle_167
#print axioms RH.ThesisCh10.Ihara.circle_to_segment
#print axioms RH.ThesisCh10.Ihara.ihara_exponent
#print axioms RH.ThesisCh10.Ihara.nb_vector
#print axioms RH.ThesisCh10.Ihara.p6_poly
#print axioms RH.ThesisCh10.Ihara.nb6_chebyshev
#print axioms RH.ThesisCh10.Ihara.two_counts
#print axioms RH.ThesisCh10.Ihara.s_eq_p
#print axioms RH.ThesisCh10.Ihara.bass_resolvent
#print axioms RH.ThesisCh10.Action.det_eq_prod
#print axioms RH.ThesisCh10.Action.gammaEff_eq_det
#print axioms RH.ThesisCh10.Action.hasDerivAt_gammaEff
#print axioms RH.ThesisCh10.Action.resolvent_shift
#print axioms RH.ThesisCh10.Action.saddle_identity
#print axioms RH.ThesisCh10.Action.saddle_iff
#print axioms RH.ThesisCh10.Action.gammaD_strictAnti
#print axioms RH.ThesisCh10.Action.saddle_exists_unique
#print axioms RH.ThesisCh10.Action.neg_gammaEff
#print axioms RH.ThesisCh10.Action.log_det_one_sub
#print axioms RH.ThesisCh10.Action.exp_gammaEff
#print axioms RH.ThesisCh10.Action.hasDerivAt_V
#print axioms RH.ThesisCh10.Action.link_V
#print axioms RH.ThesisCh10.Action.same_saddle
#print axioms RH.ThesisCh10.Action.hasDerivAt_Vd
#print axioms RH.ThesisCh10.Action.term_sign
#print axioms RH.ThesisCh10.Action.det_eq_poly
#print axioms RH.ThesisCh10.Action.gamma_integral
#print axioms RH.ThesisCh10.Action.wilson_det
#print axioms RH.ThesisCh10.Action.wilson_det_third
#print axioms RH.ThesisCh10.Action.laplacian_range
#print axioms RH.ThesisCh10.Action.margin
#print axioms RH.ThesisCh10.Action.carre_du_champ
#print axioms RH.ThesisCh10.Action.complete_square
#print axioms RH.ThesisCh10.Action.cubic_vertex
#print axioms RH.ThesisCh10.Action.gram_numerator
#print axioms RH.ThesisCh10.Continuum.tight
#print axioms RH.ThesisCh10.Continuum.quartic
#print axioms RH.ThesisCh10.Continuum.one_sub_cos_bounds
#print axioms RH.ThesisCh10.Continuum.symbol_rate
#print axioms RH.ThesisCh10.Continuum.symbol_limit
#print axioms RH.ThesisCh10.Continuum.cubicA_lipschitz
#print axioms RH.ThesisCh10.Continuum.cubic_rate
#print axioms RH.ThesisCh10.Continuum.cubic_limit
#print axioms RH.ThesisCh10.Spacetime.fcc_is_space
#print axioms RH.ThesisCh10.Spacetime.ways_two
#print axioms RH.ThesisCh10.Spacetime.ways_four
#print axioms RH.ThesisCh10.Spacetime.fcc_not_design
#print axioms RH.ThesisCh10.Spacetime.symbol4_rate
#print axioms RH.ThesisCh10.Spacetime.symbol4_limit
#print axioms RH.ThesisCh10.Spacetime.cubic4_rate
#print axioms RH.ThesisCh10.Spacetime.cubic4_limit
#print axioms RH.ThesisCh10.Spacetime.lattice_lagrangian
#print axioms RH.DiracTwistor.maxwell_iff
