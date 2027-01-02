import Vendor.Whole.Jan01.PrimeSpeeds.Golden
import Vendor.Whole.Jan01.PrimeSpeeds.Crystal
import Vendor.Whole.Jan01.PrimeSpeeds.Network
import Vendor.Whole.Jan01.PrimeSpeeds.Parity
import Vendor.Whole.Jan01.PrimeSpeeds.Joins
import Vendor.Whole.Jan01.PrimeSpeeds.Count
import Vendor.Whole.Jan01.PrimeSpeeds.Diode
import Vendor.Whole.Jan01.PrimeSpeeds.DiodeTree
import Vendor.Whole.Jan01.PrimeSpeeds.SpinCrystal
import Vendor.Whole.Jan01.PrimeSpeeds.SpinHole
import Vendor.Whole.Jan01.PrimeSpeeds.Segment
import Vendor.Whole.Jan01.PrimeSpeeds.Star
import Vendor.Whole.Jan01.PrimeSpeeds.Levels

#print axioms RH.PrimeSpeeds.PrimeSystem.exists_factor
#print axioms RH.PrimeSpeeds.PrimeSystem.exponents_unique
#print axioms RH.PrimeSpeeds.spd_eq_velocity
#print axioms RH.PrimeSpeeds.spd_eq_tanh
#print axioms RH.PrimeSpeeds.abs_spd_lt
#print axioms RH.PrimeSpeeds.spd_surj
#print axioms RH.PrimeSpeeds.spd_mul
#print axioms RH.PrimeSpeeds.rational_speed
#print axioms RH.PrimeSpeeds.boosts_add
#print axioms RH.PrimeSpeeds.rational_dilation_iff
#print axioms RH.PrimeSpeeds.textbook
#print axioms RH.PrimeSpeeds.prime_speeds
#print axioms RH.PrimeSpeeds.recoil
#print axioms RH.PrimeSpeeds.ladder_recoil
#print axioms RH.PrimeSpeeds.Golden.num_surj
#print axioms RH.PrimeSpeeds.Golden.num_inj
#print axioms RH.PrimeSpeeds.Golden.golden_speed
#print axioms RH.PrimeSpeeds.Golden.boosts_add
#print axioms RH.PrimeSpeeds.Golden.phi_speeds
#print axioms RH.PrimeSpeeds.Crystal.crystal_flow
#print axioms RH.PrimeSpeeds.Crystal.twin_speeds
#print axioms RH.PrimeSpeeds.Crystal.forward_less_back
#print axioms RH.PrimeSpeeds.Crystal.twelve_neighbours
#print axioms RH.PrimeSpeeds.Crystal.six_neighbours
#print axioms RH.PrimeSpeeds.Crystal.visits_le
#print axioms RH.PrimeSpeeds.Crystal.walk_mean
#print axioms RH.PrimeSpeeds.Crystal.walk_speed
#print axioms RH.PrimeSpeeds.Crystal.walk_twelve
#print axioms RH.PrimeSpeeds.Crystal.crystal_no_flow
#print axioms RH.PrimeSpeeds.Crystal.crystal_square
#print axioms RH.PrimeSpeeds.Crystal.crystal_stops
#print axioms RH.PrimeSpeeds.Network.prob_nonneg
#print axioms RH.PrimeSpeeds.Network.prob_sum
#print axioms RH.PrimeSpeeds.Network.mean_eq_sum
#print axioms RH.PrimeSpeeds.Network.hecke_step
#print axioms RH.PrimeSpeeds.Network.hecke_walk
#print axioms RH.PrimeSpeeds.Network.hecke_speed
#print axioms RH.PrimeSpeeds.Network.dilation
#print axioms RH.PrimeSpeeds.Network.ramanujan_iff_dilation
#print axioms RH.PrimeSpeeds.Network.wave_step
#print axioms RH.PrimeSpeeds.Network.nearer_unique
#print axioms RH.PrimeSpeeds.Network.tree_step
#print axioms RH.PrimeSpeeds.Network.tree_walk
#print axioms RH.PrimeSpeeds.Network.tree_speed
#print axioms RH.PrimeSpeeds.Parity.one_prime
#print axioms RH.PrimeSpeeds.Parity.two_states
#print axioms RH.PrimeSpeeds.Parity.mirror
#print axioms RH.PrimeSpeeds.Parity.even_add_odd
#print axioms RH.PrimeSpeeds.Parity.speeds_are_parity
#print axioms RH.PrimeSpeeds.Parity.two_fifths
#print axioms RH.PrimeSpeeds.Parity.seven_tenths
#print axioms RH.PrimeSpeeds.Parity.parity_eq
#print axioms RH.PrimeSpeeds.Parity.balance
#print axioms RH.PrimeSpeeds.Joins.kerr_speed
#print axioms RH.PrimeSpeeds.Joins.horizon_speed
#print axioms RH.PrimeSpeeds.Joins.wick_speed
#print axioms RH.PrimeSpeeds.Joins.duality_speed
#print axioms RH.PrimeSpeeds.Joins.universe_step
#print axioms RH.PrimeSpeeds.Joins.family_dilation
#print axioms RH.PrimeSpeeds.Joins.supersingular_dilation
#print axioms RH.PrimeSpeeds.Count.sq_prime_pow
#print axioms RH.PrimeSpeeds.Count.sq_square
#print axioms RH.PrimeSpeeds.Count.sq_mul_moebius
#print axioms RH.PrimeSpeeds.Count.L_eq
#print axioms RH.PrimeSpeeds.Count.count_sqrt
#print axioms RH.PrimeSpeeds.Count.L_evens
#print axioms RH.PrimeSpeeds.Count.half
#print axioms RH.PrimeSpeeds.Diode.no_diode
#print axioms RH.PrimeSpeeds.Diode.no_six_one
#print axioms RH.PrimeSpeeds.Diode.time_axis
#print axioms RH.PrimeSpeeds.Diode.across_hexagon
#print axioms RH.PrimeSpeeds.Diode.cube_axis
#print axioms RH.PrimeSpeeds.Diode.first_shell
#print axioms RH.PrimeSpeeds.Diode.second_shell
#print axioms RH.PrimeSpeeds.Diode.six_one_on_a_tree
#print axioms RH.PrimeSpeeds.Diode.spin_even
#print axioms RH.PrimeSpeeds.Diode.no_drift
#print axioms RH.PrimeSpeeds.Diode.push_drifts
#print axioms RH.PrimeSpeeds.Diode.six_one_push
#print axioms RH.PrimeSpeeds.Diode.kerr_up_down
#print axioms RH.PrimeSpeeds.Diode.kerr_hand
#print axioms RH.PrimeSpeeds.Diode.push_is_boost
#print axioms RH.PrimeSpeeds.Segment.brackets
#print axioms RH.PrimeSpeeds.Segment.positive_iff
#print axioms RH.PrimeSpeeds.Segment.boundary
#print axioms RH.PrimeSpeeds.Segment.doppler_bracket
#print axioms RH.PrimeSpeeds.Segment.canon_eq
#print axioms RH.PrimeSpeeds.Segment.canonical_form
#print axioms RH.PrimeSpeeds.Segment.canonical_coordinate
#print axioms RH.PrimeSpeeds.Segment.prime_coordinates
#print axioms RH.PrimeSpeeds.Star.roots_sum
#print axioms RH.PrimeSpeeds.Star.cos_pow
#print axioms RH.PrimeSpeeds.Star.mom_eq
#print axioms RH.PrimeSpeeds.Star.odd_vanish
#print axioms RH.PrimeSpeeds.Star.even_circle
#print axioms RH.PrimeSpeeds.Star.odd_first
#print axioms RH.PrimeSpeeds.Star.square_hexagon
#print axioms RH.PrimeSpeeds.Star.pentagon
#print axioms RH.PrimeSpeeds.Star.pentagon_fifth
#print axioms RH.PrimeSpeeds.Star.pentagon_sides
#print axioms RH.PrimeSpeeds.Levels.all_levels
#print axioms RH.PrimeSpeeds.Levels.even_sub_odd
#print axioms RH.PrimeSpeeds.Levels.even_add_odd
#print axioms RH.PrimeSpeeds.Levels.speeds_levels
#print axioms RH.PrimeSpeeds.Levels.speeds_levels_spd
#print axioms RH.PrimeSpeeds.Levels.levels_two_fifths
