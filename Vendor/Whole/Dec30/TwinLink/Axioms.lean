import Vendor.Whole.Dec30.TwinLink.TwinSquare
import Vendor.Whole.Dec30.TwinLink.TwinTilt
import Vendor.Whole.Dec30.TwinLink.PentagramTurn
import Vendor.Whole.Dec30.TwinLink.ThinRhomb
import Vendor.Whole.Dec30.TwinLink.OneChain
import Vendor.Whole.Dec30.TwinLink.NormPi
import Vendor.Whole.Dec30.TwinLink.EveryPrimeTwin
import Vendor.Whole.Dec30.TwinLink.SixthShell
import Vendor.Whole.Dec30.TwinLink.SixthChain
import Vendor.Whole.Dec30.TwinLink.TwinLadder
import Vendor.Whole.Dec30.TwinLink.CoxeterThirty
import Vendor.Whole.Dec30.TwinLink.LadderPhase
import Vendor.Whole.Dec30.TwinLink.CoxeterGolden
import Vendor.Whole.Dec30.TwinLink.CoxeterChain
import Vendor.Whole.Dec30.TwinLink.CoxeterIcosian
import Vendor.Whole.Dec30.TwinLink.CoxeterSteps
import Vendor.Whole.Dec30.TwinLink.IcosianChain
import Vendor.Whole.Dec30.TwinLink.CoxeterTwelve
import Vendor.Whole.Dec30.TwinLink.TwelveChain
import Vendor.Whole.Dec30.TwinLink.FifthOrbit
import Vendor.Whole.Dec30.TwinLink.OrbitChain
import Vendor.Whole.Dec30.TwinLink.FrameDecagons
import Vendor.Whole.Dec30.TwinLink.FramesChain
import Vendor.Whole.Dec30.TwinLink.HurwitzFrames
import Vendor.Whole.Dec30.TwinLink.SpinFrames
import Vendor.Whole.Dec30.TwinLink.ThirteenPrime
import Vendor.Whole.Dec30.TwinLink.ThirteenChain
import Vendor.Whole.Dec30.TwinLink.TetTurns
import Vendor.Whole.Dec30.TwinLink.BetweenChain
import Vendor.Whole.Dec30.TwinLink.CoxeterMiddles
import Vendor.Whole.Dec30.TwinLink.RungCoxeter
import Vendor.Whole.Dec30.TwinLink.PhaseCoxeter
import Vendor.Whole.Dec30.TwinLink.KuznetsovTerms
import Vendor.Whole.Dec30.TwinLink.ChiralChain
import Vendor.Whole.Dec30.TwinLink.CoxeterStack
import Vendor.Whole.Dec30.TwinLink.ChiralStack
import Vendor.Whole.Dec30.TwinLink.Rungs
import Vendor.Whole.Dec30.TwinLink.PairHole
import Vendor.Whole.Dec30.TwinLink.PairJoins
import Vendor.Whole.Dec30.TwinLink.LevelHoles
import Vendor.Whole.Dec30.TwinLink.WholeChain
import Vendor.Whole.Dec30.TwinLink.IcosianStack

/-! `#print axioms` for every theorem of `Vendor/Whole/Dec30/TwinLink/` (expected: `propext`, `Classical.choice`, `Quot.sound`). -/

#print axioms RH.TwinLink.twin_square
#print axioms RH.TwinLink.twin_product
#print axioms RH.TwinLink.not_dvd_twin
#print axioms RH.TwinLink.twin_link
#print axioms RH.TwinLink.wave_twin_link
#print axioms RH.TwinLink.middle_is_vacuum
#print axioms RH.TwinLink.twin_is_vacuum_square
#print axioms RH.TwinLink.shell_is_twin_square
#print axioms RH.TwinLink.twelve_is_vacuum
#print axioms RH.TwinLink.twin_phase
#print axioms RH.TwinLink.twin_phase_eleven
#print axioms RH.TwinLink.twin_log_bounds
#print axioms RH.TwinLink.twin_turn_untilted
#print axioms RH.TwinLink.twin_turn_tilted
#print axioms RH.TwinLink.arsinh_le_self
#print axioms RH.TwinLink.j_phase_rate
#print axioms RH.TwinLink.twin_first_term_tilt
#print axioms RH.TwinLink.twin_tilt_eleven
#print axioms RH.TwinLink.turn_normSq
#print axioms RH.TwinLink.two_add_re
#print axioms RH.TwinLink.two_add_imI
#print axioms RH.TwinLink.two_add_imJ
#print axioms RH.TwinLink.two_add_imK
#print axioms RH.TwinLink.quat_turn_normSq
#print axioms RH.TwinLink.inv_phi
#print axioms RH.TwinLink.cos_72
#print axioms RH.TwinLink.pentagon_step
#print axioms RH.TwinLink.pentagram_step
#print axioms RH.TwinLink.turns_eleven
#print axioms RH.TwinLink.icosian_steps_are_turns
#print axioms RH.TwinLink.fifth_is_turn
#print axioms RH.TwinLink.square_doubles
#print axioms RH.TwinLink.fifths_square_even
#print axioms RH.TwinLink.R_square
#print axioms RH.TwinLink.R_addInt_two
#print axioms RH.TwinLink.steps_are_turns
#print axioms RH.TwinLink.turn_traces_golden
#print axioms RH.TwinLink.eleven_from_vieta
#print axioms RH.TwinLink.norm_two_add_fifth
#print axioms RH.TwinLink.turns_are_norm
#print axioms RH.TwinLink.pentagram_twin
#print axioms RH.TwinLink.fifthTurn_sq
#print axioms RH.TwinLink.exp_eq_cos_add
#print axioms RH.TwinLink.arg_turn
#print axioms RH.TwinLink.thin_angles
#print axioms RH.TwinLink.thick_angles
#print axioms RH.TwinLink.thin_area
#print axioms RH.TwinLink.thick_area
#print axioms RH.TwinLink.two_cos_36
#print axioms RH.TwinLink.areas_ratio
#print axioms RH.TwinLink.area_inflates
#print axioms RH.TwinLink.inflated_area
#print axioms RH.TwinLink.areas_are_drift
#print axioms RH.TwinLink.diag_normSq
#print axioms RH.TwinLink.thin_short_diagonal
#print axioms RH.TwinLink.thick_long_diagonal
#print axioms RH.TwinLink.diagonals_unit
#print axioms RH.TwinLink.norm_one_add_fifth
#print axioms RH.TwinLink.step_from_diagonal
#print axioms RH.TwinLink.steps_from_diagonals
#print axioms RH.TwinLink.eleven_from_diagonals
#print axioms RH.TwinLink.one_add_re
#print axioms RH.TwinLink.one_add_imI
#print axioms RH.TwinLink.one_add_imJ
#print axioms RH.TwinLink.one_add_imK
#print axioms RH.TwinLink.quat_diag_normSq
#print axioms RH.TwinLink.icosian_thin_diagonal
#print axioms RH.TwinLink.icosian_thick_diagonal
#print axioms RH.TwinLink.R_one0
#print axioms RH.TwinLink.one_mem_ring
#print axioms RH.TwinLink.thin_diagonal_is_unit
#print axioms RH.TwinLink.thick_diagonal_is_unit
#print axioms RH.TwinLink.thin_rhomb_144
#print axioms RH.TwinLink.steps_are_vacuum
#print axioms RH.TwinLink.twin_chain
#print axioms RH.TwinLink.twin_chain_beam
#print axioms RH.TwinLink.pairsA_card
#print axioms RH.TwinLink.pairsB_card
#print axioms RH.TwinLink.mem_pairsA
#print axioms RH.TwinLink.mem_pairsB
#print axioms RH.TwinLink.threeTwo_ne
#print axioms RH.TwinLink.rd_eight_twenty
#print axioms RH.TwinLink.norm_pentagon_prime
#print axioms RH.TwinLink.norm_pentagram_prime
#print axioms RH.TwinLink.cancel_unit
#print axioms RH.TwinLink.stepB_nonempty
#print axioms RH.TwinLink.pairsA_injOn
#print axioms RH.TwinLink.pairsB_injOn
#print axioms RH.TwinLink.norm_pentagon_ncard
#print axioms RH.TwinLink.norm_pentagram_ncard
#print axioms RH.TwinLink.three_add_phi
#print axioms RH.TwinLink.norm_three_add_phi
#print axioms RH.TwinLink.norm_three_add_phi_ncard
#print axioms RH.TwinLink.vacuum_counts_icosians
#print axioms RH.TwinLink.vac
#print axioms RH.TwinLink.vacuum_counts_every_prime
#print axioms RH.TwinLink.twin_square_counts
#print axioms RH.TwinLink.inert_twin
#print axioms RH.TwinLink.twin_has_split
#print axioms RH.TwinLink.twin_chain_every_prime
#print axioms RH.TwinLink.twin_chain_primes
#print axioms RH.TwinLink.rung_square
#print axioms RH.TwinLink.rung_product
#print axioms RH.TwinLink.strip_card
#print axioms RH.TwinLink.square_is_strips
#print axioms RH.TwinLink.rung_adds_strip
#print axioms RH.TwinLink.three_pairs
#print axioms RH.TwinLink.rung_link
#print axioms RH.TwinLink.wave_rung_link
#print axioms RH.TwinLink.pair_as_exponent
#print axioms RH.TwinLink.pair_in_band
#print axioms RH.TwinLink.strip_is_height
#print axioms RH.TwinLink.rung_height
#print axioms RH.TwinLink.exp_half_log
#print axioms RH.TwinLink.pair_sinh
#print axioms RH.TwinLink.rung_sinh
#print axioms RH.TwinLink.clock_turn
#print axioms RH.TwinLink.rung_phase
#print axioms RH.TwinLink.rung_one
#print axioms RH.TwinLink.rung_phase_163
#print axioms RH.TwinLink.rung_phase_23
#print axioms RH.TwinLink.middle_is_light_iff
#print axioms RH.TwinLink.rung_chain
#print axioms RH.TwinLink.fib_twelve
#print axioms RH.TwinLink.twin_square_fib_iff
#print axioms RH.TwinLink.rung_twin_square_iff
#print axioms RH.TwinLink.sixth_shell_length
#print axioms RH.TwinLink.sixth_shell_count
#print axioms RH.TwinLink.twin_square_sixth_shell
#print axioms RH.TwinLink.wave_sixth_shell
#print axioms RH.TwinLink.link_fib_iff
#print axioms RH.TwinLink.twin_chain_sixth
#print axioms RH.TwinLink.lucas_twin_rung
#print axioms RH.TwinLink.twin_chain_on_rung
#print axioms RH.TwinLink.lucas_period
#print axioms RH.TwinLink.lucas_mod_three
#print axioms RH.TwinLink.twin_rung_mod_eight
#print axioms RH.TwinLink.lucas_twin_rungs
#print axioms RH.TwinLink.ladder_twin_chain
#print axioms RH.TwinLink.coxeter_thirty
#print axioms RH.TwinLink.lucas_binet
#print axioms RH.TwinLink.lucas_odd_add
#print axioms RH.TwinLink.lucas_odd_sub
#print axioms RH.TwinLink.twin_rung_middle
#print axioms RH.TwinLink.ladder_phase
#print axioms RH.TwinLink.ladder_phases
#print axioms RH.TwinLink.rung_seven_coxeter
#print axioms RH.TwinLink.sixth_shell_points
#print axioms RH.TwinLink.coxeter_golden
#print axioms RH.TwinLink.coxeter_steps
#print axioms RH.TwinLink.cayley_dickson_twin
#print axioms RH.TwinLink.coxeter_twin_chain
#print axioms RH.TwinLink.zeta5_fifth
#print axioms RH.TwinLink.omega6_hurwitz
#print axioms RH.TwinLink.coxT_basis
#print axioms RH.TwinLink.coxT_fold
#print axioms RH.TwinLink.coxW_isometry
#print axioms RH.TwinLink.coxW_inv
#print axioms RH.TwinLink.coxW_conj
#print axioms RH.TwinLink.coxeter_is_turn
#print axioms RH.TwinLink.coxeter_pow_turn
#print axioms RH.TwinLink.zeta5_pow_five
#print axioms RH.TwinLink.omega6_pow_six
#print axioms RH.TwinLink.coxeter_six
#print axioms RH.TwinLink.coxeter_twentyfive
#print axioms RH.TwinLink.zeta5_sq
#print axioms RH.TwinLink.omega6_sq
#print axioms RH.TwinLink.zeta5_pow_four
#print axioms RH.TwinLink.omega6_pow_five
#print axioms RH.TwinLink.coxeter_golden_turn
#print axioms RH.TwinLink.coxeter_five
#print axioms RH.TwinLink.two_add_mulVec
#print axioms RH.TwinLink.ico_W_zsmul
#print axioms RH.TwinLink.coxeter_twelve
#print axioms RH.TwinLink.coxeter_pentagon_step
#print axioms RH.TwinLink.coxeter_pentagram_step
#print axioms RH.TwinLink.coxeter_eleven
#print axioms RH.TwinLink.coxeter_step_pairs
#print axioms RH.TwinLink.zeta5_step_norms
#print axioms RH.TwinLink.coxeter_lands_eleven
#print axioms RH.TwinLink.coxeter_steps_hold
#print axioms RH.TwinLink.zeta5_shell_steps
#print axioms RH.TwinLink.icosian_twin_chain
#print axioms RH.TwinLink.fold_of_basis
#print axioms RH.TwinLink.raw_to_R
#print axioms RH.TwinLink.raw_one
#print axioms RH.TwinLink.transfer
#print axioms RH.TwinLink.iso_mul
#print axioms RH.TwinLink.conj_basis
#print axioms RH.TwinLink.conj_iso
#print axioms RH.TwinLink.conj_units
#print axioms RH.TwinLink.conj_cover
#print axioms RH.TwinLink.conj_add_two
#print axioms RH.TwinLink.fifth_is_coxeter
#print axioms RH.TwinLink.fifths_coxeter
#print axioms RH.TwinLink.twelve_coxeter_hold
#print axioms RH.TwinLink.steps_coxeter
#print axioms RH.TwinLink.twelve_twin_chain
#print axioms RH.TwinLink.ncard_units_filter
#print axioms RH.TwinLink.mulRaw_comm_iff
#print axioms RH.TwinLink.conj_raw_iff
#print axioms RH.TwinLink.centraliser_ten_raw
#print axioms RH.TwinLink.conj_lands
#print axioms RH.TwinLink.conj_reaches
#print axioms RH.TwinLink.fiber_ten
#print axioms RH.TwinLink.cyc_step
#print axioms RH.TwinLink.centraliser_cyc_raw
#print axioms RH.TwinLink.R_negZeta
#print axioms RH.TwinLink.cyc_pow
#print axioms RH.TwinLink.centraliser_ncard
#print axioms RH.TwinLink.centraliser_cyclic
#print axioms RH.TwinLink.orbit_eq
#print axioms RH.TwinLink.orbit_ncard
#print axioms RH.TwinLink.fiber_ncard
#print axioms RH.TwinLink.orbit_stabiliser
#print axioms RH.TwinLink.twelve_frames
#print axioms RH.TwinLink.orbit_twin_chain
#print axioms RH.TwinLink.negZeta_pow_plane
#print axioms RH.TwinLink.unit_star_mul
#print axioms RH.TwinLink.fiber_coset
#print axioms RH.TwinLink.fiber_plane
#print axioms RH.TwinLink.twelve_decagons
#print axioms RH.TwinLink.rhomb_turns_on_decagon
#print axioms RH.TwinLink.frames_twin_chain
#print axioms RH.TwinLink.hurwitz_length
#print axioms RH.TwinLink.hurwitz_mul
#print axioms RH.TwinLink.hurwitz_x0
#print axioms RH.TwinLink.torsor_raw
#print axioms RH.TwinLink.fix_hurwitz_raw
#print axioms RH.TwinLink.units_x0
#print axioms RH.TwinLink.chiA_sum
#print axioms RH.TwinLink.chiB_sum
#print axioms RH.TwinLink.ncard_list_filter
#print axioms RH.TwinLink.conj_raw_iff'
#print axioms RH.TwinLink.fixedFrames_ncard
#print axioms RH.TwinLink.fixed_frames_hurwitz
#print axioms RH.TwinLink.frames_torsor
#print axioms RH.TwinLink.halfReTr_qu
#print axioms RH.TwinLink.qu_rt_unit
#print axioms RH.TwinLink.chiK_rt
#print axioms RH.TwinLink.U11_neg
#print axioms RH.TwinLink.U11_one
#print axioms RH.TwinLink.U11_zero
#print axioms RH.TwinLink.U11_half
#print axioms RH.TwinLink.U11_gold
#print axioms RH.TwinLink.U11_gold_inv
#print axioms RH.TwinLink.spin_hurwitz
#print axioms RH.TwinLink.spin_frames_kind_by_kind
#print axioms RH.TwinLink.sum_lin
#print axioms RH.TwinLink.spin_sq_unit
#print axioms RH.TwinLink.icosahedral_mismatch
#print axioms RH.TwinLink.spin_frames_chain
#print axioms RH.TwinLink.pair_hole_factor
#print axioms RH.TwinLink.pair_hole_horizons
#print axioms RH.TwinLink.pair_hole_strip
#print axioms RH.TwinLink.three_pair_holes
#print axioms RH.TwinLink.pair_past_edge
#print axioms RH.TwinLink.spin_le_mass
#print axioms RH.TwinLink.pair_extremal_iff
#print axioms RH.TwinLink.pair_inversion
#print axioms RH.TwinLink.phase_is_extremality
#print axioms RH.TwinLink.phase_rung_extremality
#print axioms RH.TwinLink.golay_twist_hole
#print axioms RH.TwinLink.pair_hole_chain
#print axioms RH.TwinLink.pair_is_pairSum
#print axioms RH.TwinLink.pair_off_line
#print axioms RH.TwinLink.pair_heat_at_level
#print axioms RH.TwinLink.rung_heat_at_level
#print axioms RH.TwinLink.pair_launch
#print axioms RH.TwinLink.beam_at_rung
#print axioms RH.TwinLink.rung_first_term_tilt
#print axioms RH.TwinLink.vacuum_is_pair_hole
#print axioms RH.TwinLink.three_holes_one_spin
#print axioms RH.TwinLink.pair_joins_chain
#print axioms RH.TwinLink.prime_of_coprime_thirty
#print axioms RH.TwinLink.exponents_prime
#print axioms RH.TwinLink.thirteen_prime
#print axioms RH.TwinLink.twin_classes
#print axioms RH.TwinLink.classes_twin
#print axioms RH.TwinLink.twin_middle_turn
#print axioms RH.TwinLink.middle_turn
#print axioms RH.TwinLink.twin_powers
#print axioms RH.TwinLink.coxE8_same
#print axioms RH.TwinLink.twin_eigenvalues
#print axioms RH.TwinLink.thirteen_hold
#print axioms RH.TwinLink.thirteen_twin_chain
#print axioms RH.TwinLink.tet_card
#print axioms RH.TwinLink.tet_rot
#print axioms RH.TwinLink.tet_free
#print axioms RH.TwinLink.tet_147
#print axioms RH.TwinLink.tet_sums
#print axioms RH.TwinLink.hurwitz_sums
#print axioms RH.TwinLink.harmonics_143
#print axioms RH.TwinLink.harmonics_143_int
#print axioms RH.TwinLink.harmonics_144_int
#print axioms RH.TwinLink.list_sum_cast
#print axioms RH.TwinLink.hurwitz_143_sum
#print axioms RH.TwinLink.hurwitz_144_sum
#print axioms RH.TwinLink.between_twin_chain
#print axioms RH.TwinLink.coxE8_pow_mod
#print axioms RH.TwinLink.pentagram_middle_of
#print axioms RH.TwinLink.reverse_middle_of
#print axioms RH.TwinLink.identity_middle_of
#print axioms RH.TwinLink.lucas_period_five
#print axioms RH.TwinLink.lucas_mod_five
#print axioms RH.TwinLink.rung_middle_class
#print axioms RH.TwinLink.rung_coxeter_middle
#print axioms RH.TwinLink.twin_middle_coxeter
#print axioms RH.TwinLink.rung_not_reverse
#print axioms RH.TwinLink.rung_coxeter_chain
#print axioms RH.TwinLink.level_hole
#print axioms RH.TwinLink.level_hole_between
#print axioms RH.TwinLink.level_holes_trace
#print axioms RH.TwinLink.sigma_prime
#print axioms RH.TwinLink.semiprime_holes
#print axioms RH.TwinLink.prime_level_one_hole
#print axioms RH.TwinLink.vacuum_mass_level
#print axioms RH.TwinLink.e8_holes_are_level_holes
#print axioms RH.TwinLink.at_167
#print axioms RH.TwinLink.level_holes_chain
#print axioms RH.TwinLink.root_mem_powers_iff
#print axioms RH.TwinLink.root_pow_div
#print axioms RH.TwinLink.omega6_re
#print axioms RH.TwinLink.zeta5_re
#print axioms RH.TwinLink.phase_coxeter_middle
#print axioms RH.TwinLink.rung_phase_coxeter
#print axioms RH.TwinLink.phase_coxeter_chain
#print axioms RH.TwinLink.std_val
#print axioms RH.TwinLink.cast_of_mod
#print axioms RH.TwinLink.units_five
#print axioms RH.TwinLink.two_cos_fifth
#print axioms RH.TwinLink.kloost_two
#print axioms RH.TwinLink.kloost_three
#print axioms RH.TwinLink.kloost_five_identity
#print axioms RH.TwinLink.kloost_five_pentagram
#print axioms RH.TwinLink.second_phase
#print axioms RH.TwinLink.second_roots
#print axioms RH.TwinLink.kuznetsov_terms_chain
#print axioms RH.TwinLink.level_swap
#print axioms RH.TwinLink.vacuum_is_rung_hole
#print axioms RH.TwinLink.hole_touch
#print axioms RH.TwinLink.level_sigma_touch
#print axioms RH.TwinLink.vacuum_vs_pair
#print axioms RH.TwinLink.twin_iff_vacuum_is_pair_sq
#print axioms RH.TwinLink.twin_level_holes
#print axioms RH.TwinLink.eleven_thirteen_holes
#print axioms RH.TwinLink.whole_chain
#print axioms RH.TwinLink.mirror_turn
#print axioms RH.TwinLink.twin_hand
#print axioms RH.TwinLink.kuznetsov_mirror_blind
#print axioms RH.TwinLink.ladder_one_hand
#print axioms RH.TwinLink.chiral_twin_chain
#print axioms RH.TwinLink.coxeter_three_factors
#print axioms RH.TwinLink.stack_readings
#print axioms RH.TwinLink.layer_A_of
#print axioms RH.TwinLink.layer_B_of
#print axioms RH.TwinLink.layer_C_of
#print axioms RH.TwinLink.twin_stack
#print axioms RH.TwinLink.twin_stack_hand
#print axioms RH.TwinLink.mirror_stack_pentagram
#print axioms RH.TwinLink.chiral_stack_chain
#print axioms RH.TwinLink.screw_norm
#print axioms RH.TwinLink.screw_det
#print axioms RH.TwinLink.screw_icosian
#print axioms RH.TwinLink.omega_axis
#print axioms RH.TwinLink.omega_sq_value
#print axioms RH.TwinLink.cubocta_stack
#print axioms RH.TwinLink.golden_stack
#print axioms RH.TwinLink.mirror_stack
#print axioms RH.TwinLink.twist_factor
#print axioms RH.TwinLink.frames_stack
#print axioms RH.TwinLink.screw_zeta3
#print axioms RH.TwinLink.icosian_stack_chain
