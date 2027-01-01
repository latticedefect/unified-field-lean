import Vendor.Whole.Dec31.SpinningTop.MotionMeets
import Vendor.Whole.Dec31.SpinningTop.CircleHandle
import Vendor.Whole.Dec31.SpinningTop.HandleGap
import Vendor.Whole.Dec31.SpinningTop.HandleKerr
import Vendor.Whole.Dec31.SpinningTop.BounceHoles
import Vendor.Whole.Dec31.SpinningTop.EraEnd
import Vendor.Whole.Dec31.SpinningTop.OddCusps
import Vendor.Whole.Dec31.SpinningTop.TwoAdic
import Vendor.Whole.Dec31.SpinningTop.TwoAdicRest
import Vendor.Whole.Dec31.SpinningTop.RootTwo
import Vendor.Whole.Dec31.SpinningTop.RootTwoAdd
import Vendor.Whole.Dec31.SpinningTop.TwinRule
import Vendor.Whole.Dec31.SpinningTop.CycleHoles
import Vendor.Whole.Dec31.SpinningTop.CollatzEpoch
import Vendor.Whole.Dec31.SpinningTop.QubitHurwitz
import Vendor.Whole.Dec31.SpinningTop.QubitCircuit
import Vendor.Whole.Dec31.SpinningTop.QubitPrice
import Vendor.Whole.Dec31.SpinningTop.CoupledTops
import Vendor.Whole.Dec31.SpinningTop.UnequalTops
import Vendor.Whole.Dec31.SpinningTop.CoupledRackets
import Vendor.Whole.Dec31.SpinningTop.CasimirStability

/-! The axioms of `EulerFactors.lean` and `RationalSpins.lean` and `MotionMeets.lean`. -/

#print axioms RH.SpinningTop.level_mid
#print axioms RH.SpinningTop.level_first
#print axioms RH.SpinningTop.level_last
#print axioms RH.SpinningTop.root_mid
#print axioms RH.SpinningTop.root_first
#print axioms RH.SpinningTop.root_last
#print axioms RH.SpinningTop.factor_of_class
#print axioms RH.SpinningTop.factor_mid
#print axioms RH.SpinningTop.factor_first
#print axioms RH.SpinningTop.factor_last
#print axioms RH.SpinningTop.factor_mid_moving
#print axioms RH.SpinningTop.factor_first_moving
#print axioms RH.SpinningTop.factor_last_moving
#print axioms RH.SpinningTop.factor_mid_steady
#print axioms RH.SpinningTop.factor_first_steady
#print axioms RH.SpinningTop.factor_last_steady
#print axioms RH.SpinningTop.factor_whole
#print axioms RH.SpinningTop.factor_turn
#print axioms RH.SpinningTop.racket_in_factors
#print axioms RH.SpinningTop.top_product
#print axioms RH.SpinningTop.topQ_kept
#print axioms RH.SpinningTop.top_vanishes
#print axioms RH.SpinningTop.frey_equation_iff
#print axioms RH.SpinningTop.frey_negY
#print axioms RH.SpinningTop.frey_f_eval
#print axioms RH.SpinningTop.double_x
#print axioms RH.SpinningTop.val_shift
#print axioms RH.SpinningTop.val_double
#print axioms RH.SpinningTop.two_pow_points
#print axioms RH.SpinningTop.infinite_of_two
#print axioms RH.SpinningTop.add_half_x
#print axioms RH.SpinningTop.half_finite
#print axioms RH.SpinningTop.infinite_of_half
#print axioms RH.SpinningTop.descent_root
#print axioms RH.SpinningTop.odd_class
#print axioms RH.SpinningTop.odd_affine
#print axioms RH.SpinningTop.same_x
#print axioms RH.SpinningTop.odd_eq
#print axioms RH.SpinningTop.odd_neg
#print axioms RH.SpinningTop.topR_kept
#print axioms RH.SpinningTop.level_line
#print axioms RH.SpinningTop.rational_spins
#print axioms RH.SpinningTop.infinitely_many_spins
#print axioms RH.SpinningTop.spins_on_motion
#print axioms RH.SpinningTop.flip_on_level
#print axioms RH.SpinningTop.topQ_eq_topR
#print axioms RH.SpinningTop.two_adic_racket
#print axioms RH.SpinningTop.racket_level
#print axioms RH.SpinningTop.top_123
#print axioms RH.SpinningTop.ellipse_reach
#print axioms RH.SpinningTop.Motion.angle
#print axioms RH.SpinningTop.Motion.reach
#print axioms RH.SpinningTop.Motion.reach_end
#print axioms RH.SpinningTop.motion_reaches
#print axioms RH.SpinningTop.motion_meets_partners
#print axioms RH.SpinningTop.top_123_motion
#print axioms RH.SpinningTop.uIn_norm_one
#print axioms RH.SpinningTop.real_node_circle
#print axioms RH.SpinningTop.circle_and_handle
#print axioms RH.SpinningTop.handle_gap
#print axioms RH.SpinningTop.handle_is_kerr
#print axioms RH.SpinningTop.bounce_moves_holes
#print axioms RH.SpinningTop.era_end_moves_holes
#print axioms RH.SpinningTop.economical_of_c₄
#print axioms RH.SpinningTop.epoch_rescaled_odd
#print axioms RH.SpinningTop.epoch_ap_odd
#print axioms RH.SpinningTop.era_end_cusps
#print axioms RH.SpinningTop.economical_of_Δ_lt
#print axioms RH.SpinningTop.twoGood_card
#print axioms RH.SpinningTop.redPair_twoGood
#print axioms RH.SpinningTop.redPair_twoNode
#print axioms RH.SpinningTop.semistable_model
#print axioms RH.SpinningTop.two_good
#print axioms RH.SpinningTop.two_split
#print axioms RH.SpinningTop.two_additive
#print axioms RH.SpinningTop.two_odd
#print axioms RH.SpinningTop.two_P_even
#print axioms RH.SpinningTop.kraus_c₆
#print axioms RH.SpinningTop.c4_ne_four
#print axioms RH.SpinningTop.econ_kraus
#print axioms RH.SpinningTop.econ_c4_64
#print axioms RH.SpinningTop.redPair_twoGood'
#print axioms RH.SpinningTop.redPair_twoNode'
#print axioms RH.SpinningTop.two_P_16
#print axioms RH.SpinningTop.two_Q_odd
#print axioms RH.SpinningTop.two_Q_two
#print axioms RH.SpinningTop.two_Q_even_add
#print axioms RH.SpinningTop.semistable_Q
#print axioms RH.SpinningTop.two_Q_semistable
#print axioms RH.SpinningTop.tab_split
#print axioms RH.SpinningTop.tab_goodA
#print axioms RH.SpinningTop.tab_goodB
#print axioms RH.SpinningTop.tab_mult
#print axioms RH.SpinningTop.w₂E_split_odd
#print axioms RH.SpinningTop.w₂E_good_odd
#print axioms RH.SpinningTop.w₂E_good_even
#print axioms RH.SpinningTop.w₂E_mult_even
#print axioms RH.SpinningTop.w₂E_mult
#print axioms RH.SpinningTop.w₂E_good
#print axioms RH.SpinningTop.w₂L_eq
#print axioms RH.SpinningTop.epochRootSignTwo_iff
#print axioms RH.SpinningTop.chi4_eq
#print axioms RH.SpinningTop.two_decomp
#print axioms RH.SpinningTop.tabA1
#print axioms RH.SpinningTop.tabA2
#print axioms RH.SpinningTop.tabA3
#print axioms RH.SpinningTop.tabB1
#print axioms RH.SpinningTop.tabB2
#print axioms RH.SpinningTop.tabB3
#print axioms RH.SpinningTop.tabC1
#print axioms RH.SpinningTop.tabC1'
#print axioms RH.SpinningTop.tabC1''
#print axioms RH.SpinningTop.tabC2
#print axioms RH.SpinningTop.tabC3
#print axioms RH.SpinningTop.tabC3'
#print axioms RH.SpinningTop.w₂E_add
#print axioms RH.SpinningTop.w₂R_eq
#print axioms RH.SpinningTop.epochRootSignRule_iff
#print axioms RH.SpinningTop.twoClass_two
#print axioms RH.SpinningTop.w₂E_at_two
#print axioms RH.SpinningTop.chi4_nat
#print axioms RH.SpinningTop.epochRankSign_eq
#print axioms RH.SpinningTop.moebius_eq_rank
#print axioms RH.SpinningTop.twinParityZ_iff_rank_parity
#print axioms RH.SpinningTop.twin_twist_chi
#print axioms RH.SpinningTop.epoch_handle_dvr
#print axioms RH.SpinningTop.epoch_node_dvr
#print axioms RH.SpinningTop.fixed_root
#print axioms RH.SpinningTop.cycForm_disc
#print axioms RH.SpinningTop.cycForm_conj
#print axioms RH.SpinningTop.conj_root
#print axioms RH.SpinningTop.hole_divides_form
#print axioms RH.SpinningTop.cycle_holes
#print axioms RH.SpinningTop.one_era
#print axioms RH.SpinningTop.collatz_coprime
#print axioms RH.SpinningTop.collatz_heat
#print axioms RH.SpinningTop.collatz_two
#print axioms RH.SpinningTop.collatz_gap
#print axioms RH.SpinningTop.qRest_three_pow
#print axioms RH.SpinningTop.collatz_three
#print axioms RH.SpinningTop.collatz_parity
#print axioms RH.SpinningTop.Qubit.halfTurn_mul
#print axioms RH.SpinningTop.Qubit.motion_halfTurn
#print axioms RH.SpinningTop.Qubit.pauli_mul
#print axioms RH.SpinningTop.Qubit.pauli_conj_bloch
#print axioms RH.SpinningTop.Qubit.twoTors_add
#print axioms RH.SpinningTop.Qubit.two_torsion
#print axioms RH.SpinningTop.Qubit.symp_pv
#print axioms RH.SpinningTop.Qubit.pauli_comm_symp
#print axioms RH.SpinningTop.Qubit.toPt_add
#print axioms RH.SpinningTop.Qubit.toPt_injective
#print axioms RH.SpinningTop.Qubit.two_torsion_toPt
#print axioms RH.SpinningTop.Qubit.lagrangian_iff
#print axioms RH.SpinningTop.Qubit.span_pv_inj
#print axioms RH.SpinningTop.Qubit.phase_X
#print axioms RH.SpinningTop.Qubit.had_X
#print axioms RH.SpinningTop.Qubit.had_Y
#print axioms RH.SpinningTop.Qubit.shift_equation
#print axioms RH.SpinningTop.Qubit.flip_equation
#print axioms RH.SpinningTop.Qubit.rho_mul
#print axioms RH.SpinningTop.Qubit.conj_axis
#print axioms RH.SpinningTop.Qubit.omega_cycle
#print axioms RH.SpinningTop.Qubit.omega_cube
#print axioms RH.SpinningTop.Qubit.hurwitz_from_racket
#print axioms RH.SpinningTop.Qubit.hurwitz_count_is_node
#print axioms RH.SpinningTop.Qubit.had_eq_circuit
#print axioms RH.SpinningTop.Qubit.code_is_racket_hadamard
#print axioms RH.SpinningTop.Qubit.lmat_mulVec
#print axioms RH.SpinningTop.Qubit.lmat_euler
#print axioms RH.SpinningTop.Qubit.lmat_omega
#print axioms RH.SpinningTop.Qubit.orth_dot
#print axioms RH.SpinningTop.Qubit.gram_turn
#print axioms RH.SpinningTop.Qubit.circuit_turn
#print axioms RH.SpinningTop.Qubit.conjW_is_omega
#print axioms RH.SpinningTop.Qubit.racketTurns_orth
#print axioms RH.SpinningTop.Qubit.racket_turns_circuits
#print axioms RH.SpinningTop.Qubit.racket_is_qubitAxes
#print axioms RH.SpinningTop.Qubit.abs_i
#print axioms RH.SpinningTop.Qubit.racket_entry_le
#print axioms RH.SpinningTop.Qubit.racket_layer_free
#print axioms RH.SpinningTop.Qubit.cost_layers
#print axioms RH.SpinningTop.Qubit.racket_circuit_free
#print axioms RH.SpinningTop.Qubit.racket_no_bell
#print axioms RH.SpinningTop.Qubit.cnot_is_controlled_halfTurn
#print axioms RH.SpinningTop.Qubit.hadamardOn_racket
#print axioms RH.SpinningTop.Qubit.two_rackets_bell
#print axioms RH.SpinningTop.Qubit.coupled_rot
#print axioms RH.SpinningTop.Qubit.rot_unique
#print axioms RH.SpinningTop.Qubit.coupled_unique
#print axioms RH.SpinningTop.Qubit.coupled_controlled_halfTurn
#print axioms RH.SpinningTop.Qubit.ising_quarter
#print axioms RH.SpinningTop.Qubit.cz_to_cnot
#print axioms RH.SpinningTop.Qubit.ising_schmidt
#print axioms RH.SpinningTop.Qubit.ising_cost
#print axioms RH.SpinningTop.Qubit.zz_diag
#print axioms RH.SpinningTop.Qubit.isingZ_two
#print axioms RH.SpinningTop.Qubit.ising_two_spins
#print axioms RH.SpinningTop.Qubit.coupled_leeYang
#print axioms RH.SpinningTop.Qubit.boltzmann_imaginary
#print axioms RH.SpinningTop.Qubit.free_is_motion
#print axioms RH.SpinningTop.Qubit.energy_const
#print axioms RH.SpinningTop.Qubit.casimir_const
#print axioms RH.SpinningTop.Qubit.halfTurn_second
#print axioms RH.SpinningTop.Qubit.flip_reverses_coupling
#print axioms RH.SpinningTop.Qubit.axisym_unique
#print axioms RH.SpinningTop.Qubit.axisym_controlled_halfTurn
#print axioms RH.SpinningTop.Qubit.steady_rotations
#print axioms RH.SpinningTop.Qubit.partner_on_axis
#print axioms RH.SpinningTop.Qubit.gyrostat_energy
#print axioms RH.SpinningTop.Qubit.gyrostat_casimir
#print axioms RH.SpinningTop.Qubit.linearize
#print axioms RH.SpinningTop.Qubit.lin_conserved
#print axioms RH.SpinningTop.Qubit.lin_bounded
#print axioms RH.SpinningTop.Qubit.lin_grows
#print axioms RH.SpinningTop.Qubit.free_flip_unstable
#print axioms RH.SpinningTop.Qubit.partner_stops_flip
#print axioms RH.SpinningTop.Qubit.mutual_stop
#print axioms RH.SpinningTop.Qubit.lyapunov_conserved
#print axioms RH.SpinningTop.Qubit.casimir_stops_flip
#print axioms RH.SpinningTop.Qubit.casimir_stable
#print axioms RH.SpinningTop.Qubit.racket_in_field_stable
