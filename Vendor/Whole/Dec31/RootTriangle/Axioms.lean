import Vendor.Whole.Dec31.RootTriangle.RootTriangle
import Vendor.Whole.Dec31.RootTriangle.TrueFrobenius
import Vendor.Whole.Dec31.RootTriangle.EightTwentyFour
import Vendor.Whole.Dec31.RootTriangle.OneNode
import Vendor.Whole.Dec31.RootTriangle.FirstWave
import Vendor.Whole.Dec31.RootTriangle.NodeSymmetry
import Vendor.Whole.Dec31.RootTriangle.CyclotomicLattice
import Vendor.Whole.Dec31.RootTriangle.TrialityPlanes
import Vendor.Whole.Dec31.RootTriangle.ChainTwins
import Vendor.Whole.Dec31.RootTriangle.TrialityColours
import Vendor.Whole.Dec31.RootTriangle.NiemeierSilent
import Vendor.Whole.Dec31.RootTriangle.NodeUnits
import Vendor.Whole.Dec31.RootTriangle.NodeUnitsAll
import Vendor.Whole.Dec31.RootTriangle.DeuringNodes
import Vendor.Whole.Dec31.RootTriangle.DeuringLow
import Vendor.Whole.Dec31.RootTriangle.CasimirTwoForty

#print axioms RH.RootTriangle.triangle
#print axioms RH.RootTriangle.smallest_gap
#print axioms RH.RootTriangle.triangle_hole
#print axioms RH.RootTriangle.powers
#print axioms RH.RootTriangle.chain_numbers
#print axioms RH.RootTriangle.doubling
#print axioms RH.RootTriangle.exists_sq_sub_two_sq
#print axioms RH.RootTriangle.three_forms
#print axioms RH.RootTriangle.splits_and_adds
#print axioms RH.RootTriangle.signs_mod_120
#print axioms RH.RootTriangle.golden_pow
#print axioms RH.RootTriangle.frobenius_is_fib
#print axioms RH.RootTriangle.frobenius_fixes_or_swaps
#print axioms RH.RootTriangle.frobenius_adds
#print axioms RH.RootTriangle.two_swaps
#print axioms RH.RootTriangle.three_swaps
#print axioms RH.RootTriangle.five_meets
#print axioms RH.RootTriangle.eleven_fixes
#print axioms RH.RootTriangle.not_on_circle
#print axioms RH.RootTriangle.eight
#print axioms RH.RootTriangle.eight_sets_primes
#print axioms RH.RootTriangle.twentyfour
#print axioms RH.RootTriangle.nodes_formula
#print axioms RH.RootTriangle.waves_add_one
#print axioms RH.RootTriangle.nodes_eleven
#print axioms RH.RootTriangle.one_node_tfae
#print axioms RH.RootTriangle.first_wave
#print axioms RH.RootTriangle.eisen_num
#print axioms RH.RootTriangle.silent_iff_eisen_one
#print axioms RH.RootTriangle.five_dvd_eisen_iff
#print axioms RH.RootTriangle.fifth_turn_iff
#print axioms RH.RootTriangle.fifth_turn_has_wave
#print axioms RH.RootTriangle.golden_has_wave
#print axioms RH.RootTriangle.first_wave_is_light_mod_five
#print axioms RH.RootTriangle.golden_congruence
#print axioms RH.RootTriangle.golden_levels
#print axioms RH.RootTriangle.mass_check
#print axioms RH.RootTriangle.flux_j
#print axioms RH.RootTriangle.sch_j
#print axioms RH.RootTriangle.the_node
#print axioms RH.RootTriangle.node_five
#print axioms RH.RootTriangle.node_seven
#print axioms RH.RootTriangle.node_thirteen
#print axioms RH.RootTriangle.e8_cyclotomic
#print axioms RH.RootTriangle.fixes_nothing_of_cert
#print axioms RH.RootTriangle.e8_fixes_nothing
#print axioms RH.RootTriangle.node_thirteen_j
#print axioms RH.RootTriangle.silent_in_ogg
#print axioms RH.RootTriangle.turns_table
#print axioms RH.RootTriangle.four_planes
#print axioms RH.RootTriangle.triality_on_planes
#print axioms RH.RootTriangle.omega_fixes_nothing
#print axioms RH.RootTriangle.mass_is_zeta
#print axioms RH.RootTriangle.silent_above_five
#print axioms RH.RootTriangle.twins_round_six
#print axioms RH.RootTriangle.twins_round_twelve
#print axioms RH.RootTriangle.phase_closure
#print axioms RH.RootTriangle.fixed_planes_are_time
#print axioms RH.RootTriangle.turned_planes_are_charge
#print axioms RH.RootTriangle.frame_map
#print axioms RH.RootTriangle.triC_conj
#print axioms RH.RootTriangle.triC_colours
#print axioms RH.RootTriangle.mapW_inE8
#print axioms RH.RootTriangle.triC_inE8
#print axioms RH.RootTriangle.mapW_norm
#print axioms RH.RootTriangle.triC_norm
#print axioms RH.RootTriangle.triC_keeps_charge
#print axioms RH.RootTriangle.charged_moves
#print axioms RH.RootTriangle.prime_coxeter
#print axioms RH.RootTriangle.prime_coxeter_classes
#print axioms RH.RootTriangle.niemeier_silent
#print axioms RH.RootTriangle.lam1_coords
#print axioms RH.RootTriangle.nrd_coords
#print axioms RH.RootTriangle.units_three
#print axioms RH.RootTriangle.units_seven
#print axioms RH.RootTriangle.turns_match
#print axioms RH.RootTriangle.lam0_coords
#print axioms RH.RootTriangle.nrd_lam0
#print axioms RH.RootTriangle.units_five
#print axioms RH.RootTriangle.o13_coords
#print axioms RH.RootTriangle.nrd_o13
#print axioms RH.RootTriangle.units_thirteen
#print axioms RH.RootTriangle.all_turns
#print axioms RH.RootTriangle.deuring
#print axioms RH.RootTriangle.deuring_two
#print axioms RH.RootTriangle.deuring_three
#print axioms RH.RootTriangle.deuring_five
#print axioms RH.RootTriangle.deuring_seven
#print axioms RH.RootTriangle.deuring_thirteen
#print axioms RH.RootTriangle.ss_j_mem
#print axioms RH.RootTriangle.ss_j_zero_two
#print axioms RH.RootTriangle.ss_j_zero_three
#print axioms RH.RootTriangle.deuring_two_j
#print axioms RH.RootTriangle.deuring_three_j
#print axioms RH.RootTriangle.casimir_is_zeta
#print axioms RH.RootTriangle.casimir_is_e8
#print axioms RH.RootTriangle.casimir_is_two_three_five
