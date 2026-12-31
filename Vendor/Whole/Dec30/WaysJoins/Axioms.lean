import Vendor.Whole.Dec30.WaysJoins.Simplex
import Vendor.Whole.Dec30.WaysJoins.ReggeTable
import Vendor.Whole.Dec30.WaysJoins.ReggeTableB
import Vendor.Whole.Dec30.WaysJoins.Regge
import Vendor.Whole.Dec30.WaysJoins.Crosses
import Vendor.Whole.Dec30.WaysJoins.FrobeniusWays
import Vendor.Whole.Dec30.WaysJoins.Round
import Vendor.Whole.Dec30.WaysJoins.RoundEinstein
import Vendor.Whole.Dec30.WaysJoins.LightEinstein
import Vendor.Whole.Dec30.WaysJoins.HurwitzStars
import Vendor.Whole.Dec30.WaysJoins.Splitting

/-! `#print axioms` for every theorem of `RH.WaysJoins`. Only `propext`, `Classical.choice`, `Quot.sound` are acceptable. -/

#print axioms RH.WaysJoins.area_pull
#print axioms RH.WaysJoins.flat_mul
#print axioms RH.WaysJoins.flat_inv
#print axioms RH.WaysJoins.flat_det
#print axioms RH.WaysJoins.flat_normals
#print axioms RH.WaysJoins.inv_rate
#print axioms RH.WaysJoins.arccos_rate
#print axioms RH.WaysJoins.bary_flat
#print axioms RH.WaysJoins.flat_bary
#print axioms RH.WaysJoins.normZ_row
#print axioms RH.WaysJoins.normals_algebra
#print axioms RH.WaysJoins.normals_rate
#print axioms RH.WaysJoins.all_five
#print axioms RH.WaysJoins.vert_flat
#print axioms RH.WaysJoins.angle_table
#print axioms RH.WaysJoins.weight_table
#print axioms RH.WaysJoins.row_table
#print axioms RH.WaysJoins.list_sum_fin
#print axioms RH.WaysJoins.eval_append
#print axioms RH.WaysJoins.eval_flatMap
#print axioms RH.WaysJoins.canon_eq
#print axioms RH.WaysJoins.eval_put
#print axioms RH.WaysJoins.eval_collect
#print axioms RH.WaysJoins.eval_zero
#print axioms RH.WaysJoins.eval_coded
#print axioms RH.WaysJoins.table_a
#print axioms RH.WaysJoins.table_b
#print axioms RH.WaysJoins.table_c
#print axioms RH.WaysJoins.table_d
#print axioms RH.WaysJoins.table
#print axioms RH.WaysJoins.angles_close
#print axioms RH.WaysJoins.flat_angle
#print axioms RH.WaysJoins.mul_rate
#print axioms RH.WaysJoins.weight_eq
#print axioms RH.WaysJoins.term_rate
#print axioms RH.WaysJoins.simplex_rate
#print axioms RH.WaysJoins.ways_list
#print axioms RH.WaysJoins.sum_ways
#print axioms RH.WaysJoins.eval_curv
#print axioms RH.WaysJoins.eval_if
#print axioms RH.WaysJoins.eval_regge
#print axioms RH.WaysJoins.regge_is_wayCurv
#print axioms RH.WaysJoins.cross_counts
#print axioms RH.WaysJoins.cross_iff
#print axioms RH.WaysJoins.triangle_crosses
#print axioms RH.WaysJoins.metricOf_symm
#print axioms RH.WaysJoins.ways_length
#print axioms RH.WaysJoins.quad_metricOf
#print axioms RH.WaysJoins.corners_way
#print axioms RH.WaysJoins.rule_even
#print axioms RH.WaysJoins.even_curv
#print axioms RH.WaysJoins.split_rule
#print axioms RH.WaysJoins.split
#print axioms RH.WaysJoins.wayCurv_congr
#print axioms RH.WaysJoins.free_iff_metric
#print axioms RH.WaysJoins.curv_even
#print axioms RH.WaysJoins.left_over_twelve
#print axioms RH.WaysJoins.left_over_two
#print axioms RH.WaysJoins.left_over_any
#print axioms RH.WaysJoins.crosses_from_units
#print axioms RH.WaysJoins.two_threes
#print axioms RH.WaysJoins.frame_is_cross
#print axioms RH.WaysJoins.frob_sq
#print axioms RH.WaysJoins.ways_degree_two
#print axioms RH.WaysJoins.ways_are_frobenius
#print axioms RH.WaysJoins.way_equation
#print axioms RH.WaysJoins.curves_at_two
#print axioms RH.WaysJoins.res_add
#print axioms RH.WaysJoins.res_zero
#print axioms RH.WaysJoins.cross_is_residue
#print axioms RH.WaysJoins.omegaRes_field
#print axioms RH.WaysJoins.omega_residue
#print axioms RH.WaysJoins.frobTurn_is
#print axioms RH.WaysJoins.frob_residue
#print axioms RH.WaysJoins.curv_carried
#print axioms RH.WaysJoins.heavy_frobenius
#print axioms RH.WaysJoins.heavy_omega
#print axioms RH.WaysJoins.sum_quad_mul
#print axioms RH.WaysJoins.perfect
#print axioms RH.WaysJoins.quad_one
#print axioms RH.WaysJoins.einstein_on_perfect
#print axioms RH.WaysJoins.einstein_on_round
#print axioms RH.WaysJoins.action_on_round
#print axioms RH.WaysJoins.number_is_velocity
#print axioms RH.WaysJoins.star_nodup
#print axioms RH.WaysJoins.ways_round
#print axioms RH.WaysJoins.space_needs_time
#print axioms RH.WaysJoins.space_perfect
#print axioms RH.WaysJoins.space_carries
#print axioms RH.WaysJoins.msum_round_seven
#print axioms RH.WaysJoins.e8Shell_isDesign_seven
#print axioms RH.WaysJoins.e8Shell_round
#print axioms RH.WaysJoins.leech_round
#print axioms RH.WaysJoins.einstein_on_e8
#print axioms RH.WaysJoins.einstein_on_leech
#print axioms RH.WaysJoins.e8_number
#print axioms RH.WaysJoins.form_add_left
#print axioms RH.WaysJoins.form_add_right
#print axioms RH.WaysJoins.form_smul_left
#print axioms RH.WaysJoins.form_smul_right
#print axioms RH.WaysJoins.form_single
#print axioms RH.WaysJoins.form_symm
#print axioms RH.WaysJoins.light_flat
#print axioms RH.WaysJoins.light_point
#print axioms RH.WaysJoins.form_eq_quad
#print axioms RH.WaysJoins.einstein_from_light
#print axioms RH.WaysJoins.half_are_light
#print axioms RH.WaysJoins.qr_norm
#print axioms RH.WaysJoins.qr_mul
#print axioms RH.WaysJoins.turnBack_norm
#print axioms RH.WaysJoins.units_star
#print axioms RH.WaysJoins.star_average
#print axioms RH.WaysJoins.star_round
#print axioms RH.WaysJoins.einstein_on_star
#print axioms RH.WaysJoins.star_count
#print axioms RH.WaysJoins.departure
#print axioms RH.WaysJoins.departure_is_frobenius
#print axioms RH.WaysJoins.rounder
#print axioms RH.WaysJoins.rounder_by_three
#print axioms RH.WaysJoins.across_fourth
#print axioms RH.WaysJoins.qmat_vec
#print axioms RH.WaysJoins.carried_eq
#print axioms RH.WaysJoins.eighth_kept
#print axioms RH.WaysJoins.eighth_frobenius
#print axioms RH.WaysJoins.eighth_eigenform
#print axioms RH.WaysJoins.eighth_washed
