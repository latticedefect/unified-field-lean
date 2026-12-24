import CondMean
import CondMeanFloor
import CondMeanMarkov

set_option autoImplicit false

/-! Axiom audit of every declaration of the P1 conditional-mean packet. -/

#print axioms R35.P1.splice_in
#print axioms R35.P1.splice_out
#print axioms R35.P1.splice_congr
#print axioms R35.P1.splice_nest
#print axioms R35.P1.splice_cont
#print axioms R35.P1.splice_fst_cont
#print axioms R35.P1.splice_snd_cont
#print axioms R35.P1.supports_mono
#print axioms R35.P1.supports_const
#print axioms R35.P1.supports_sub
#print axioms R35.P1.supports_mul
#print axioms R35.P1.supports_splice
#print axioms R35.P1.integral_fun_congr
#print axioms R35.P1.splice_integral
#print axioms R35.P1.fiber
#print axioms R35.P1.fiber_cont
#print axioms R35.P1.fiber_supports
#print axioms R35.P1.splice_weight
#print axioms R35.P1.weight_cont
#print axioms R35.P1.mass_pos
#print axioms R35.P1.condMean
#print axioms R35.P1.condMean_apply
#print axioms R35.P1.condMean_mul
#print axioms R35.P1.condMean_cont
#print axioms R35.P1.condMean_supports
#print axioms R35.P1.expect_nonneg
#print axioms R35.P1.expect_congr
#print axioms R35.P1.expect_pythagoras
#print axioms R35.P1.expect_shift_sq
#print axioms R35.P1.average_sq_nonneg
#print axioms R35.P1.average_iter_snd
#print axioms R35.P1.condMean_integral
#print axioms R35.P1.condMean_project
#print axioms R35.P1.condMean_mean
#print axioms R35.P1.condMean_cross
#print axioms R35.P1.condMean_gain
#print axioms R35.P1.condMean_gain_nonneg
#print axioms R35.P1.condMean_sq_le
#print axioms R35.P1.rstar
#print axioms R35.P1.rstar_cont
#print axioms R35.P1.rstar_supports
#print axioms R35.P1.rstar_mean
#print axioms R35.P1.rstar_cross
#print axioms R35.P1.predictor_rstar
#print axioms R35.P1.score_rstar
#print axioms R35.P1.score_split
#print axioms R35.P1.rstar_le_score
#print axioms R35.P1.condMean_minimizes
#print axioms R35.P1.condMean_closest
#print axioms R35.P1.jump_split
#print axioms R35.P1.jump_lower
#print axioms R35.P1.jump_compose
#print axioms R35.P1.nested_weight
#print axioms R35.P1.tower_fiber
#print axioms R35.P1.condMean_tower
#print axioms R35.P1.condMean_nested_loss
#print axioms R35.P1.rstar_nested
#print axioms R35.P1.rstar_antitone
#print axioms R35.P1.pass_floor
#print axioms R35.P1.direct_floor
#print axioms R35.P1.predictor_floor
#print axioms R35.P1.weight_congr
#print axioms R35.P1.source_splice
#print axioms R35.P1.exterior
#print axioms R35.P1.collarLinks
#print axioms R35.P1.exterior_sub
#print axioms R35.P1.exterior_weight
#print axioms R35.P1.interior_weight
#print axioms R35.P1.boltzmann_splice
#print axioms R35.P1.condMean_markov
