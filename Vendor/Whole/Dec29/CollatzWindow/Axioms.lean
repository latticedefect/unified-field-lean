import Vendor.Whole.Dec29.CollatzWindow.Window
import Vendor.Whole.Dec29.CollatzWindow.Twist
import Vendor.Whole.Dec29.CollatzWindow.Thermal
import Vendor.Whole.Dec29.CollatzWindow.Interference
import Vendor.Whole.Dec29.CollatzWindow.Escape
import Vendor.Whole.Dec29.CollatzWindow.Million
import Vendor.Whole.Dec29.CollatzWindow.TwoThree
import Vendor.Whole.Dec29.CollatzWindow.Boosts
import Vendor.Whole.Dec29.CollatzWindow.ApexSwap
import Vendor.Whole.Dec29.CollatzWindow.Crossing
import Vendor.Whole.Dec29.CollatzWindow.GapPhases
import Vendor.Whole.Dec29.CollatzWindow.PhaseShare
import Vendor.Whole.Dec29.CollatzWindow.Frozen
import Vendor.Whole.Dec29.CollatzWindow.Sandwich
import Vendor.Whole.Dec29.CollatzWindow.Plays
import Vendor.Whole.Dec29.CollatzWindow.FilterAttack

/-! The axioms of the cycle window against every other bound (`RH.CollatzWindow`). -/

#print axioms RH.CollatzWindow.heat_product
#print axioms RH.CollatzWindow.two_pow_le_four_pow
#print axioms RH.CollatzWindow.K_le_two_m
#print axioms RH.CollatzWindow.four_pow_iff
#print axioms RH.CollatzWindow.knot_zero_iff
#print axioms RH.CollatzWindow.cycle_knot_nonneg
#print axioms RH.CollatzWindow.cycle_knot_pos
#print axioms RH.CollatzWindow.heat_bounds
#print axioms RH.CollatzWindow.least_bracket
#print axioms RH.CollatzWindow.window_nonempty
#print axioms RH.CollatzWindow.window_point
#print axioms RH.CollatzWindow.convergent_or_small
#print axioms RH.CollatzWindow.small_heat
#print axioms RH.CollatzWindow.small_runs
#print axioms RH.CollatzWindow.convergent_heat
#print axioms RH.CollatzWindow.convergent_least
#print axioms RH.CollatzWindow.least_lower_bound
#print axioms RH.CollatzWindow.three_adic_iff_two_adic
#print axioms RH.CollatzWindow.runs_two_adic_max
#print axioms RH.CollatzWindow.runs_three_adic_max
#print axioms RH.CollatzWindow.max_window
#print axioms RH.CollatzWindow.letter_comm
#print axioms RH.CollatzWindow.holo_sub_same_count
#print axioms RH.CollatzWindow.same_count_cycle_iff

-- the cusp twist (Twist.lean)
#print axioms RH.CollatzWindow.twist_iff_closes
#print axioms RH.CollatzWindow.twist_iff_order_one
#print axioms RH.CollatzWindow.pattern_point
#print axioms RH.CollatzWindow.twist_nontrivial_of_negative_charge
#print axioms RH.CollatzWindow.twist_trivial_charge_zero
#print axioms RH.CollatzWindow.twist_nontrivial_one_run
#print axioms RH.CollatzWindow.twist_nontrivial_two_runs
#print axioms RH.CollatzWindow.twist_nontrivial_small_gap
#print axioms RH.CollatzWindow.noNontrivialCycle_iff_chargedTwist
#print axioms RH.CollatzWindow.chargedTwist_le_two_runs

-- the thermal and time-reversal forms (Thermal.lean)
#print axioms RH.CollatzWindow.prefix_product
#print axioms RH.CollatzWindow.second_law_least
#print axioms RH.CollatzWindow.second_law_max
#print axioms RH.CollatzWindow.heat_least
#print axioms RH.CollatzWindow.charge_window
#print axioms RH.CollatzWindow.charge_lower
#print axioms RH.CollatzWindow.corner_heights
#print axioms RH.CollatzWindow.reversal_mirror
#print axioms RH.CollatzWindow.reversal_uncertainty
#print axioms RH.CollatzWindow.cycle_reversal_uncertainty
#print axioms RH.CollatzWindow.ground_state_saturates

-- interference at the prime 5 (Interference.lean)
#print axioms RH.CollatzWindow.five_dvd_gap_charge
#print axioms RH.CollatzWindow.five_pow_dvd_gap_charge
#print axioms RH.CollatzWindow.two_is_i
#print axioms RH.CollatzWindow.five_interference
#print axioms RH.CollatzWindow.witness_thirteen
#print axioms RH.CollatzWindow.witness_fifteen

-- the escape half, pointwise (Escape.lean)
#print axioms RH.CollatzWindow.reachesOne_spec
#print axioms RH.CollatzWindow.checkUpTo_eq
#print axioms RH.CollatzWindow.verified
#print axioms RH.CollatzWindow.escape_avoids_small
#print axioms RH.CollatzWindow.escape_least
#print axioms RH.CollatzWindow.escape_second_law
#print axioms RH.CollatzWindow.winding_of_second_law
#print axioms RH.CollatzWindow.escape_winds
#print axioms RH.CollatzWindow.divergent_winds
#print axioms RH.CollatzWindow.cycle_below_critical
#print axioms RH.CollatzWindow.smallGapCheck_eq
#print axioms RH.CollatzWindow.small_cycles
#print axioms RH.CollatzWindow.chargedTwist_small
#print axioms RH.CollatzWindow.drops_spec
#print axioms RH.CollatzWindow.reach_of_drops
#print axioms RH.CollatzWindow.even_drops
#print axioms RH.CollatzWindow.one_mod_four_drops
#print axioms RH.CollatzWindow.drop3Range_spec
#print axioms RH.CollatzWindow.block_0
#print axioms RH.CollatzWindow.block_1
#print axioms RH.CollatzWindow.block_2
#print axioms RH.CollatzWindow.block_3
#print axioms RH.CollatzWindow.block_4
#print axioms RH.CollatzWindow.block_5
#print axioms RH.CollatzWindow.block_6
#print axioms RH.CollatzWindow.block_7
#print axioms RH.CollatzWindow.all_drop
#print axioms RH.CollatzWindow.verified_million
#print axioms RH.CollatzWindow.gap_step
#print axioms RH.CollatzWindow.gap_mono
#print axioms RH.CollatzWindow.pairCheck_spec
#print axioms RH.CollatzWindow.pairCheck_eq
#print axioms RH.CollatzWindow.cycle_trivial_of_reach
#print axioms RH.CollatzWindow.cycles_million
#print axioms RH.CollatzWindow.cycle_long
#print axioms RH.CollatzWindow.chargedTwist_million
#print axioms RH.CollatzWindow.escape_avoids_million
#print axioms RH.CollatzWindow.escape_winds_million
#print axioms RH.CollatzWindow.loop_three
#print axioms RH.CollatzWindow.three_pow_dvd_loop
#print axioms RH.CollatzWindow.loop_two_three
#print axioms RH.CollatzWindow.card_oddSteps_mod
#print axioms RH.CollatzWindow.ends_of_word
#print axioms RH.CollatzWindow.patGap_le
#print axioms RH.CollatzWindow.gapSum_le
#print axioms RH.CollatzWindow.orbit_bound
#print axioms RH.CollatzWindow.orbit_lt_three_pow
#print axioms RH.CollatzWindow.twoRead_natPat
#print axioms RH.CollatzWindow.threeRead_natPat
#print axioms RH.CollatzWindow.both_readings
#print axioms RH.CollatzWindow.word_readings
#print axioms RH.CollatzWindow.cycle_iff_readings
#print axioms RH.CollatzWindow.collatz_iff_readings
#print axioms RH.CollatzWindow.escape_reading
#print axioms RH.CollatzWindow.readings_seven
#print axioms RH.CollatzWindow.readings_27
#print axioms RH.CollatzWindow.readings_one
#print axioms RH.CollatzWindow.nullRot_det
#print axioms RH.CollatzWindow.nullRot_sky
#print axioms RH.CollatzWindow.sky_upper_mul
#print axioms RH.CollatzWindow.evenLorentz_det
#print axioms RH.CollatzWindow.evenLorentz_sky
#print axioms RH.CollatzWindow.oddLorentz_det
#print axioms RH.CollatzWindow.oddLorentz_sky
#print axioms RH.CollatzWindow.oddLorentz_fixes_infinity
#print axioms RH.CollatzWindow.axes_ends
#print axioms RH.CollatzWindow.patStep_sky
#print axioms RH.CollatzWindow.patStep_true_boost
#print axioms RH.CollatzWindow.patStep_false_boost
#print axioms RH.CollatzWindow.step_order
#print axioms RH.CollatzWindow.step_commutator
#print axioms RH.CollatzWindow.patOdd_mono'
#print axioms RH.CollatzWindow.patGap_ge
#print axioms RH.CollatzWindow.sorted_odd_gap
#print axioms RH.CollatzWindow.sorted_gap
#print axioms RH.CollatzWindow.patGap_swap
#print axioms RH.CollatzWindow.cycle_iff_nullTurn
#print axioms RH.CollatzWindow.past_sheet_minus_five
#print axioms RH.CollatzWindow.past_sheet_minus_seventeen
#print axioms RH.CollatzWindow.arrow_of_time
#print axioms RH.CollatzWindow.cycle_rapidity
#print axioms RH.CollatzWindow.cycle_levels
#print axioms RH.CollatzWindow.escape_deficit
#print axioms RH.CollatzWindow.parityPat_involutive
#print axioms RH.CollatzWindow.collatzSigns_parity
#print axioms RH.CollatzWindow.parity_flips_collatz
#print axioms RH.CollatzWindow.orbit_one_even
#print axioms RH.CollatzWindow.natPat_one
#print axioms RH.CollatzWindow.pastApex_loop
#print axioms RH.CollatzWindow.futureApex_loop
#print axioms RH.CollatzWindow.parity_past
#print axioms RH.CollatzWindow.parity_future
#print axioms RH.CollatzWindow.apex_flips
#print axioms RH.CollatzWindow.apex_swap
#print axioms RH.CollatzWindow.parity_zero_two
#print axioms RH.CollatzWindow.parity_sends_minus_five
#print axioms RH.CollatzWindow.parity_sends_minus_seventeen
#print axioms RH.CollatzWindow.future_integral_words
#print axioms RH.CollatzWindow.crossing_needs_length
#print axioms RH.CollatzWindow.count_three
#print axioms RH.CollatzWindow.count_eleven
#print axioms RH.CollatzWindow.no_swap_of_card
#print axioms RH.CollatzWindow.no_swap_three
#print axioms RH.CollatzWindow.no_swap_eleven
#print axioms RH.CollatzWindow.phaseSum_succ
#print axioms RH.CollatzWindow.three_mul_inv
#print axioms RH.CollatzWindow.patGap_phase
#print axioms RH.CollatzWindow.dvd_iff_phaseSum
#print axioms RH.CollatzWindow.cycle_iff_phases
#print axioms RH.CollatzWindow.phaseSum_classes
#print axioms RH.CollatzWindow.five_phases
#print axioms RH.CollatzWindow.sortedPhase_mul
#print axioms RH.CollatzWindow.nullTurn_phase
#print axioms RH.CollatzWindow.phaseSum_congr
#print axioms RH.CollatzWindow.lastAt_low
#print axioms RH.CollatzWindow.lastAt_odd_phase
#print axioms RH.CollatzWindow.phaseSum_lastAt
#print axioms RH.CollatzWindow.two_ne_zero_of_order
#print axioms RH.CollatzWindow.inv_three_ne_zero
#print axioms RH.CollatzWindow.window_distinct
#print axioms RH.CollatzWindow.window_at_most_one
#print axioms RH.CollatzWindow.window_exact
#print axioms RH.CollatzWindow.window_one_passes
#print axioms RH.CollatzWindow.cons_odd_gap
#print axioms RH.CollatzWindow.prepend_state
#print axioms RH.CollatzWindow.prependMap_bijective
#print axioms RH.CollatzWindow.share_thirteen_seven
#print axioms RH.CollatzWindow.prefix_rapidity
#print axioms RH.CollatzWindow.prefix_levels
#print axioms RH.CollatzWindow.above_start_iff
#print axioms RH.CollatzWindow.natPat_shift
#print axioms RH.CollatzWindow.periodic_stretch_cycle
#print axioms RH.CollatzWindow.periodic_word_cycle
#print axioms RH.CollatzWindow.bounded_of_return
#print axioms RH.CollatzWindow.unbounded_word_aperiodic
#print axioms RH.CollatzWindow.unbounded_no_long_repeat
#print axioms RH.CollatzWindow.escape_dichotomy
#print axioms RH.CollatzWindow.least_above_million
#print axioms RH.CollatzWindow.cycle_sandwich
#print axioms RH.CollatzWindow.least_rotation
#print axioms RH.CollatzWindow.noNontrivialCycle_of_leastBeatsAbc
#print axioms RH.CollatzWindow.cycle_gap_le_of_filters
#print axioms RH.CollatzWindow.collatz_of_frozenDips
#print axioms RH.CollatzWindow.patOdd_all_true
#print axioms RH.CollatzWindow.patOdd_all_false
#print axioms RH.CollatzWindow.parity_play
#print axioms RH.CollatzWindow.window_distinct_mod
#print axioms RH.CollatzWindow.patGap_lastAt_tail
#print axioms RH.CollatzWindow.window_at_most_one_mod
#print axioms RH.CollatzWindow.gap_coprime_two
#print axioms RH.CollatzWindow.gap_coprime_three
#print axioms RH.CollatzWindow.closing_window
#print axioms RH.CollatzWindow.filters_at_iff
