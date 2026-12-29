import Vendor.Whole.Dec29.CollatzWindow.Window
import Vendor.Whole.Dec29.CollatzWindow.Twist
import Vendor.Whole.Dec29.CollatzWindow.Thermal
import Vendor.Whole.Dec29.CollatzWindow.Interference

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
