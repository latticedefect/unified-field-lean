import Vendor.Whole.Jan01.LightVortex.SteadyLight
import Vendor.Whole.Jan01.LightVortex.ReturnTorus
import Vendor.Whole.Jan01.LightVortex.ReturnFactor
import Vendor.Whole.Jan01.LightVortex.ReturnStretch
import Vendor.Whole.Jan01.LightVortex.TwoPatterns
import Vendor.Whole.Jan01.LightVortex.Locking
import Vendor.Whole.Jan01.LightVortex.LockedLimits
import Vendor.Whole.Jan01.LightVortex.PrimeReturn
import Vendor.Whole.Jan01.LightVortex.Kronecker
import Vendor.Whole.Jan01.LightVortex.OneClock
import Vendor.Whole.Jan01.LightVortex.FourSpace
import Vendor.Whole.Jan01.LightVortex.Leaf
import Vendor.Whole.Jan01.LightVortex.FourJoins
import Vendor.Whole.Jan01.LightVortex.Shadow
import Vendor.Whole.Jan01.LightVortex.TimeCount
import Vendor.Whole.Jan01.LightVortex.Forced
import Vendor.Whole.Jan01.LightVortex.Masses
import Vendor.Whole.Jan01.LightVortex.ChargeNorm
import Vendor.Whole.Jan01.LightVortex.Resonance
import Vendor.Whole.Jan01.LightVortex.Twist
import Vendor.Whole.Jan01.LightVortex.Winding
import Vendor.Whole.Jan01.LightVortex.Mobius
import Vendor.Whole.Jan01.LightVortex.EnergySpin
import Vendor.Whole.Jan01.LightVortex.Racket
import Vendor.Whole.Jan01.LightVortex.Triangle
import Vendor.Whole.Jan01.LightVortex.Wave
import Vendor.Whole.Jan01.LightVortex.Leak
import Vendor.Whole.Jan01.LightVortex.ThreeLeptons
import Vendor.Whole.Jan01.LightVortex.WaveMasses
import Vendor.Whole.Jan01.LightVortex.Confinement
import Vendor.Whole.Jan01.LightVortex.Slip
import Vendor.Whole.Jan01.LightVortex.Twelve
import Vendor.Whole.Jan01.LightVortex.FlipTurn
import Vendor.Whole.Jan01.LightVortex.TwoPasses
import Vendor.Whole.Jan01.LightVortex.NodePass

/-! The axioms of `RH.LightVortex`. -/

#print axioms RH.LightVortex.lamb
#print axioms RH.LightVortex.lamb_sphere
#print axioms RH.LightVortex.hand_steady
#print axioms RH.LightVortex.light_flow
#print axioms RH.LightVortex.same_field
#print axioms RH.LightVortex.lowest_light_runs_forever
#print axioms RH.LightVortex.hopf_runs_forever
#print axioms RH.LightVortex.leftThree_mem
#print axioms RH.LightVortex.rightThree_mem
#print axioms RH.LightVortex.hands_push
#print axioms RH.LightVortex.limits_eq
#print axioms RH.LightVortex.limits_torus
#print axioms RH.LightVortex.limits_circle
#print axioms RH.LightVortex.limits_circle_pure
#print axioms RH.LightVortex.limits_torus_arms
#print axioms RH.LightVortex.step_is_nome
#print axioms RH.LightVortex.example_plain
#print axioms RH.LightVortex.torus_occurs
#print axioms RH.LightVortex.shell_step
#print axioms RH.LightVortex.ball_is_factor
#print axioms RH.LightVortex.ball_finite_iff
#print axioms RH.LightVortex.prime_factor
#print axioms RH.LightVortex.zoom_amount
#print axioms RH.LightVortex.return_rate
#print axioms RH.LightVortex.return_contracts_iff
#print axioms RH.LightVortex.two_papers
#print axioms RH.LightVortex.vorticity_mean
#print axioms RH.LightVortex.line_return
#print axioms RH.LightVortex.harmonic_home
#print axioms RH.LightVortex.harmonic_mass
#print axioms RH.LightVortex.half_turn_swaps
#print axioms RH.LightVortex.meet_still
#print axioms RH.LightVortex.meet_round
#print axioms RH.LightVortex.turn_det
#print axioms RH.LightVortex.turn_series
#print axioms RH.LightVortex.locks
#print axioms RH.LightVortex.finite_range_decay
#print axioms RH.LightVortex.small_slope
#print axioms RH.LightVortex.small_difference
#print axioms RH.LightVortex.vortex_is_area
#print axioms RH.LightVortex.area_shrinks
#print axioms RH.LightVortex.locked_returns
#print axioms RH.LightVortex.locked_path
#print axioms RH.LightVortex.locked_limits
#print axioms RH.LightVortex.locked_torus
#print axioms RH.LightVortex.locked_circle
#print axioms RH.LightVortex.angle_closes
#print axioms RH.LightVortex.prime_torus
#print axioms RH.LightVortex.prime_circle
#print axioms RH.LightVortex.curve_return
#print axioms RH.LightVortex.delta_never_closes_iff
#print axioms RH.LightVortex.lehmer_iff_never_closes
#print axioms RH.LightVortex.delta_torus_below
#print axioms RH.LightVortex.frobenius_factor
#print axioms RH.LightVortex.prime_hole
#print axioms RH.LightVortex.time_mean
#print axioms RH.LightVortex.visits
#print axioms RH.LightVortex.late_sequence
#print axioms RH.LightVortex.rates_free
#print axioms RH.LightVortex.limits_together
#print axioms RH.LightVortex.prime_spacetime
#print axioms RH.LightVortex.delta_spacetime
#print axioms RH.LightVortex.delta_spacetime_all
#print axioms RH.LightVortex.height_spacetime
#print axioms RH.LightVortex.curve_moves
#print axioms RH.LightVortex.carry_mul
#print axioms RH.LightVortex.carry_injective
#print axioms RH.LightVortex.star_euler
#print axioms RH.LightVortex.one_turn
#print axioms RH.LightVortex.two_steps_fill
#print axioms RH.LightVortex.two_fill_the_sky
#print axioms RH.LightVortex.delta_fills_the_sky
#print axioms RH.LightVortex.quint_irreducible
#print axioms RH.LightVortex.one_root_all
#print axioms RH.LightVortex.lehmer_degree
#print axioms RH.LightVortex.eigen_free
#print axioms RH.LightVortex.lor_is_boost
#print axioms RH.LightVortex.leaf
#print axioms RH.LightVortex.ray_fills
#print axioms RH.LightVortex.ray_hole
#print axioms RH.LightVortex.leaf_torus
#print axioms RH.LightVortex.leaf_dimension
#print axioms RH.LightVortex.colours_close
#print axioms RH.LightVortex.kerr_shape
#print axioms RH.LightVortex.return_is_kerr
#print axioms RH.LightVortex.curve_kerr
#print axioms RH.LightVortex.no_shared_hole
#print axioms RH.LightVortex.delta_holes_differ
#print axioms RH.LightVortex.leaf_kerr
#print axioms RH.LightVortex.return_splits
#print axioms RH.LightVortex.neighbour_scale
#print axioms RH.LightVortex.scale_is_energy
#print axioms RH.LightVortex.exists_free
#print axioms RH.LightVortex.golden_dim
#print axioms RH.LightVortex.golden_irrational
#print axioms RH.LightVortex.golden_ray
#print axioms RH.LightVortex.golden_ray_hole
#print axioms RH.LightVortex.lehmer_zoom
#print axioms RH.LightVortex.ray_knows_all
#print axioms RH.LightVortex.shade_orth
#print axioms RH.LightVortex.shade_step
#print axioms RH.LightVortex.shade_injective
#print axioms RH.LightVortex.shadow_mass
#print axioms RH.LightVortex.light_casts_mass
#print axioms RH.LightVortex.light_exists
#print axioms RH.LightVortex.the_shadow
#print axioms RH.LightVortex.weigh_eq
#print axioms RH.LightVortex.shadow_shell
#print axioms RH.LightVortex.prime_iff_shell
#print axioms RH.LightVortex.shadow_zeta
#print axioms RH.LightVortex.shadow_euler
#print axioms RH.LightVortex.shadow_zeros
#print axioms RH.LightVortex.light_shell
#print axioms RH.LightVortex.prime_iff_light
#print axioms RH.LightVortex.light_zeta
#print axioms RH.LightVortex.across_time
#print axioms RH.LightVortex.same_time
#print axioms RH.LightVortex.shadows_count_primes
#print axioms RH.LightVortex.mordell_two
#print axioms RH.LightVortex.perfect_split
#print axioms RH.LightVortex.perfect_dimension
#print axioms RH.LightVortex.ten_or_more
#print axioms RH.LightVortex.star_perfect
#print axioms RH.LightVortex.walls_are_charges
#print axioms RH.LightVortex.volume_is_time
#print axioms RH.LightVortex.perfect_ten
#print axioms RH.LightVortex.forced_shadow
#print axioms RH.LightVortex.turn_shadow
#print axioms RH.LightVortex.tt_eq
#print axioms RH.LightVortex.e8_perron
#print axioms RH.LightVortex.e8_turn
#print axioms RH.LightVortex.roots_are_places
#print axioms RH.LightVortex.e8_masses
#print axioms RH.LightVortex.golden_mass
#print axioms RH.LightVortex.mass_order
#print axioms RH.LightVortex.pr_gp
#print axioms RH.LightVortex.Planes.norm_prod
#print axioms RH.LightVortex.Planes.norm_form
#print axioms RH.LightVortex.Planes.five_shadows
#print axioms RH.LightVortex.chargeNorm_ne_zero
#print axioms RH.LightVortex.mass_costs_energy
#print axioms RH.LightVortex.least_mass
#print axioms RH.LightVortex.mode_mass
#print axioms RH.LightVortex.light_closes
#print axioms RH.LightVortex.light_is_least
#print axioms RH.LightVortex.electron_misses
#print axioms RH.LightVortex.electron_is_dirac
#print axioms RH.LightVortex.one_colour
#print axioms RH.LightVortex.half_round_is_lighter
#print axioms RH.LightVortex.frobenius_mass
#print axioms RH.LightVortex.twist_mass
#print axioms RH.LightVortex.spin_round
#print axioms RH.LightVortex.one_round_flips
#print axioms RH.LightVortex.twist_closes
#print axioms RH.LightVortex.electron_is_lightest
#print axioms RH.LightVortex.twist_top
#print axioms RH.LightVortex.light_turn
#print axioms RH.LightVortex.rung_turn
#print axioms RH.LightVortex.lightZ_ne_zero
#print axioms RH.LightVortex.rung_phase
#print axioms RH.LightVortex.every_lattice_has_a_rung
#print axioms RH.LightVortex.reset
#print axioms RH.LightVortex.eight_sixteen_twentyfour
#print axioms RH.LightVortex.rung_is_colour
#print axioms RH.LightVortex.level_reset
#print axioms RH.LightVortex.eta2_moves
#print axioms RH.LightVortex.light_moves
#print axioms RH.LightVortex.crossing_phase
#print axioms RH.LightVortex.light_blind_to_twist
#print axioms RH.LightVortex.eta_eq_exp
#print axioms RH.LightVortex.winding_is_character
#print axioms RH.LightVortex.light_round
#print axioms RH.LightVortex.round_closes
#print axioms RH.LightVortex.light_round_eras
#print axioms RH.LightVortex.winding_sign
#print axioms RH.LightVortex.round_winding
#print axioms RH.LightVortex.pair_closes
#print axioms RH.LightVortex.closes_iff
#print axioms RH.LightVortex.still_wave_iff
#print axioms RH.LightVortex.mobius_mass
#print axioms RH.LightVortex.mobius_least
#print axioms RH.LightVortex.mobius_two_turns
#print axioms RH.LightVortex.mobius_spin
#print axioms RH.LightVortex.square_closes
#print axioms RH.LightVortex.gives_off_light
#print axioms RH.LightVortex.light_is_matter
#print axioms RH.LightVortex.loop_is_large
#print axioms RH.LightVortex.field_outside
#print axioms RH.LightVortex.electron_ring_is_mobius
#print axioms RH.LightVortex.rest_is_all_spin
#print axioms RH.LightVortex.never_alone
#print axioms RH.LightVortex.light_makes_two
#print axioms RH.LightVortex.frobenius_shares
#print axioms RH.LightVortex.all_turned_iff
#print axioms RH.LightVortex.frobenius_is_half_round
#print axioms RH.LightVortex.hole_is_the_same
#print axioms RH.LightVortex.flip_up_and_down
#print axioms RH.LightVortex.no_light_in_it
#print axioms RH.LightVortex.racket_is_mobius
#print axioms RH.LightVortex.frobenius_is_stretch_and_flip
#print axioms RH.LightVortex.electron_is_between
#print axioms RH.LightVortex.no_blow_down
#print axioms RH.LightVortex.triangle_six
#print axioms RH.LightVortex.planes_turn_iff
#print axioms RH.LightVortex.many_triangles
#print axioms RH.LightVortex.one_half
#print axioms RH.LightVortex.own_mirror
#print axioms RH.LightVortex.gold_hop
#print axioms RH.LightVortex.gold_hops
#print axioms RH.LightVortex.electron_is_a_wave
#print axioms RH.LightVortex.one_step
#print axioms RH.LightVortex.ring_of_holes
#print axioms RH.LightVortex.vacuum_closes
#print axioms RH.LightVortex.leptons_miss
#print axioms RH.LightVortex.leak_many
#print axioms RH.LightVortex.cavity_share
#print axioms RH.LightVortex.cavity_leak
#print axioms RH.LightVortex.depth_is_rung_less_leak
#print axioms RH.LightVortex.mass_from_leak
#print axioms RH.LightVortex.three_leptons
#print axioms RH.LightVortex.electron_never_leaks
#print axioms RH.LightVortex.lepton_facts
#print axioms RH.LightVortex.triality_turns
#print axioms RH.LightVortex.three_turns
#print axioms RH.LightVortex.roots_weigh_the_same
#print axioms RH.LightVortex.kept_iff
#print axioms RH.LightVortex.states_are_waves
#print axioms RH.LightVortex.dimension_is_wave
#print axioms RH.LightVortex.three_dimensions
#print axioms RH.LightVortex.mass_is_square
#print axioms RH.LightVortex.rises_with_dimension
#print axioms RH.LightVortex.level_eq
#print axioms RH.LightVortex.koide_all
#print axioms RH.LightVortex.three_positive
#print axioms RH.LightVortex.tau_from_two
#print axioms RH.LightVortex.electron_closes
#print axioms RH.LightVortex.koide_is_two
#print axioms RH.LightVortex.third_is_frame
#print axioms RH.LightVortex.same_levels_iff
#print axioms RH.LightVortex.om_is_centre
#print axioms RH.LightVortex.elec_is_centre
#print axioms RH.LightVortex.elec_closes_iff
#print axioms RH.LightVortex.elec_turns
#print axioms RH.LightVortex.leptons_close
#print axioms RH.LightVortex.carries_twisted
#print axioms RH.LightVortex.steps_one
#print axioms RH.LightVortex.confined_iff
#print axioms RH.LightVortex.quark_power
#print axioms RH.LightVortex.line_pays
#print axioms RH.LightVortex.only_thirds_are_held
#print axioms RH.LightVortex.turns_closed
#print axioms RH.LightVortex.comes_back_iff
#print axioms RH.LightVortex.period_is_denominator
#print axioms RH.LightVortex.cellPhase_is_turn
#print axioms RH.LightVortex.cellPhase_pow
#print axioms RH.LightVortex.cellPhase_one
#print axioms RH.LightVortex.periods
#print axioms RH.LightVortex.misses_add_to_zero
#print axioms RH.LightVortex.defect_is_not_held
#print axioms RH.LightVortex.spin_back_iff
#print axioms RH.LightVortex.slips_through_the_colours
#print axioms RH.LightVortex.longer_is_lighter
#print axioms RH.LightVortex.rung_period
#print axioms RH.LightVortex.twice_twelve_iff
#print axioms RH.LightVortex.same_hand_iff
#print axioms RH.LightVortex.other_hand_iff
#print axioms RH.LightVortex.two_hands
#print axioms RH.LightVortex.smallest_cell
#print axioms RH.LightVortex.pairs_are_one_colour
#print axioms RH.LightVortex.three_clocks
#print axioms RH.LightVortex.who_is_open
#print axioms RH.LightVortex.both_pass
#print axioms RH.LightVortex.pass_exchanges
#print axioms RH.LightVortex.exchange_shape
#print axioms RH.LightVortex.exchange_squares
#print axioms RH.LightVortex.exchange_is_half_turn
#print axioms RH.LightVortex.four_passes
#print axioms RH.LightVortex.sign_forced_iff
#print axioms RH.LightVortex.roundTurn_pow
#print axioms RH.LightVortex.electron_forced
#print axioms RH.LightVortex.round_of_two_passes
#print axioms RH.LightVortex.scaled_flip
#print axioms RH.LightVortex.pass_entry
#print axioms RH.LightVortex.passes_are_components
#print axioms RH.LightVortex.kept_or_exchanged
#print axioms RH.LightVortex.two_passes_back
#print axioms RH.LightVortex.electron_pair
#print axioms RH.LightVortex.always_minus_one
#print axioms RH.LightVortex.number_moves_nothing
#print axioms RH.LightVortex.lightStep_pow
#print axioms RH.LightVortex.stretch_is_pass
#print axioms RH.LightVortex.mirror_is_half_turn
#print axioms RH.LightVortex.prime_mirror
#print axioms RH.LightVortex.every_node_twice
#print axioms RH.LightVortex.node_phase
#print axioms RH.LightVortex.node_is_twelvefold_iff
#print axioms RH.LightVortex.pair_is_light_and_return
#print axioms RH.LightVortex.steps_of_the_pair
#print axioms RH.LightVortex.electron_is_trapped_light
