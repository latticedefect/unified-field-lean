import Vendor.Whole.Dec28.CurvatureBite.Arc
import Vendor.Whole.Dec28.CurvatureBite.Sideways
import Vendor.Whole.Dec28.CurvatureBite.Spread
import Vendor.Whole.Dec28.CurvatureBite.Bite
import Vendor.Whole.Dec28.CurvatureBite.Flat
import Vendor.Whole.Dec28.CurvatureBite.SharpSpread
import Vendor.Whole.Dec28.CurvatureBite.SharpStep

/-! Axioms of every theorem of `CurvatureBite`. -/

#print axioms RH.CurvatureBite.sin_cube_le
#print axioms RH.CurvatureBite.turn_mono
#print axioms RH.CurvatureBite.arc_convex
#print axioms RH.CurvatureBite.four_point
#print axioms RH.CurvatureBite.diag_between
#print axioms RH.CurvatureBite.climbs
#print axioms RH.CurvatureBite.arc_bound
#print axioms RH.CurvatureBite.cross_eq
#print axioms RH.CurvatureBite.cross_nonneg
#print axioms RH.CurvatureBite.cross_commute
#print axioms RH.CurvatureBite.cos_angle
#print axioms RH.CurvatureBite.sin_angle_sq
#print axioms RH.CurvatureBite.rot_add
#print axioms RH.CurvatureBite.rot_neg
#print axioms RH.CurvatureBite.rot_eq
#print axioms RH.CurvatureBite.cartan_rot
#print axioms RH.CurvatureBite.angle_rot
#print axioms RH.CurvatureBite.weight_angle
#print axioms RH.CurvatureBite.continuous_rot1
#print axioms RH.CurvatureBite.peak_line
#print axioms RH.CurvatureBite.sideways
#print axioms RH.CurvatureBite.continuous_aside
#print axioms RH.CurvatureBite.aside_nonneg
#print axioms RH.CurvatureBite.aside_shift
#print axioms RH.CurvatureBite.continuous_glued
#print axioms RH.CurvatureBite.glued_pos
#print axioms RH.CurvatureBite.glued_shift
#print axioms RH.CurvatureBite.spread
#print axioms RH.CurvatureBite.share_nonneg
#print axioms RH.CurvatureBite.convW_glued
#print axioms RH.CurvatureBite.glue_aligned
#print axioms RH.CurvatureBite.peak_glue
#print axioms RH.CurvatureBite.share_bounds
#print axioms RH.CurvatureBite.peak_bite
#print axioms RH.CurvatureBite.peak_step
#print axioms RH.CurvatureBite.coupling_falls
#print axioms RH.CurvatureBite.falls_after
#print axioms RH.CurvatureBite.small_enough
#print axioms RH.CurvatureBite.steps_linear
#print axioms RH.CurvatureBite.gap_after
#print axioms RH.CurvatureBite.flat_glue
#print axioms RH.CurvatureBite.light_stays
#print axioms RH.CurvatureBite.bite_or_not
#print axioms RH.CurvatureBite.continuous_lean2
#print axioms RH.CurvatureBite.continuous_lean3
#print axioms RH.CurvatureBite.lean_sq
#print axioms RH.CurvatureBite.aside_le_one
#print axioms RH.CurvatureBite.lean2_turn
#print axioms RH.CurvatureBite.lean3_turn
#print axioms RH.CurvatureBite.rot_inv
#print axioms RH.CurvatureBite.pay
#print axioms RH.CurvatureBite.trade_at
#print axioms RH.CurvatureBite.trade
#print axioms RH.CurvatureBite.sq_le_of_trade
#print axioms RH.CurvatureBite.least_spread
#print axioms RH.CurvatureBite.cross_dot
#print axioms RH.CurvatureBite.c0_conj
#print axioms RH.CurvatureBite.cross_conj
#print axioms RH.CurvatureBite.continuous_cross
#print axioms RH.CurvatureBite.glued_conj
#print axioms RH.CurvatureBite.frame
#print axioms RH.CurvatureBite.least_cross
#print axioms RH.CurvatureBite.peak_of_small
#print axioms RH.CurvatureBite.peak_closed
#print axioms RH.CurvatureBite.saved_nonneg
#print axioms RH.CurvatureBite.saved_le
#print axioms RH.CurvatureBite.both_nonneg
#print axioms RH.CurvatureBite.continuous_both
#print axioms RH.CurvatureBite.other_side
#print axioms RH.CurvatureBite.mean_both
#print axioms RH.CurvatureBite.sideways_exp
#print axioms RH.CurvatureBite.both_at
#print axioms RH.CurvatureBite.turned
#print axioms RH.CurvatureBite.glue_both
#print axioms RH.CurvatureBite.small_saving
#print axioms RH.CurvatureBite.peak_glue_sharp
#print axioms RH.CurvatureBite.peak_step_sharp
#print axioms RH.CurvatureBite.fall_pos
#print axioms RH.CurvatureBite.fall_drop
#print axioms RH.CurvatureBite.falls
#print axioms RH.CurvatureBite.clock_mono
#print axioms RH.CurvatureBite.clock_end
#print axioms RH.CurvatureBite.steps_sharp
#print axioms RH.CurvatureBite.gap_after_sharp
