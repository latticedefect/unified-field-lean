import Vendor.Whole.Dec29.CollatzKnot.CollatzKnot
import Vendor.Whole.Dec29.CollatzKnot.Length
import Vendor.Whole.Dec29.CollatzKnot.Minkowski

/-! The axioms of the Collatz patterns as closed orbits of the billiard (`RH.CollatzKnot`). -/

#print axioms RH.CollatzKnot.bword_turns_links
#print axioms RH.CollatzKnot.bword_dedekind
#print axioms RH.CollatzKnot.runs_word
#print axioms RH.CollatzKnot.cycle_eras
#print axioms RH.CollatzKnot.axis_of_pos
#print axioms RH.CollatzKnot.bword_axis
#print axioms RH.CollatzKnot.pattern_winds
#print axioms RH.CollatzKnot.pattern_link
#print axioms RH.CollatzKnot.pattern_ghys
#print axioms RH.CollatzKnot.cycle_letters
#print axioms RH.CollatzKnot.collatz_cycle_link
#print axioms RH.CollatzKnot.collatz_cycle_ghys
#print axioms RH.CollatzKnot.cycle_conj
#print axioms RH.CollatzKnot.cycle_link_floor
#print axioms RH.CollatzKnot.cycle_link_pos
#print axioms RH.CollatzKnot.trivial_link
#print axioms RH.CollatzKnot.no_link_criterion
#print axioms RH.CollatzKnot.bword_inj
#print axioms RH.CollatzKnot.cycle_iff_of_bword
#print axioms RH.CollatzKnot.every_word_is_a_pattern
#print axioms RH.CollatzKnot.test_words

-- the length against the gap (Length.lean)
#print axioms RH.CollatzKnot.patGap_head
#print axioms RH.CollatzKnot.rotate_gap
#print axioms RH.CollatzKnot.gcd_rotate
#print axioms RH.CollatzKnot.loopDen_rotate
#print axioms RH.CollatzKnot.bword_transpose
#print axioms RH.CollatzKnot.trace_bwordL
#print axioms RH.CollatzKnot.bwordL_time_reversal
#print axioms RH.CollatzKnot.pair_reversed
#print axioms RH.CollatzKnot.pair_words
#print axioms RH.CollatzKnot.pair_counts
#print axioms RH.CollatzKnot.pair_dedekind
#print axioms RH.CollatzKnot.pair_loop
#print axioms RH.CollatzKnot.no_trace_dedekind_criterion
#print axioms RH.CollatzKnot.mobR_mul
#print axioms RH.CollatzKnot.minkowski_word
#print axioms RH.CollatzKnot.fixPt_pos
#print axioms RH.CollatzKnot.mobR_fixPt
#print axioms RH.CollatzKnot.minkowski_loop
#print axioms RH.CollatzKnot.minkowski_scaling
#print axioms RH.CollatzKnot.mob_near_fix
#print axioms RH.CollatzKnot.rholo_eq
#print axioms RH.CollatzKnot.corner_one
#print axioms RH.CollatzKnot.rholo_three
#print axioms RH.CollatzKnot.corner_three
#print axioms RH.CollatzKnot.one_family

-- Minkowski's function from the continued fraction (Minkowski.lean)
#print axioms RH.CollatzKnot.summable_mink
#print axioms RH.CollatzKnot.mink_step
#print axioms RH.CollatzKnot.mink_nonneg
#print axioms RH.CollatzKnot.mink_le_one
#print axioms RH.CollatzKnot.minkowskiEq_mink
#print axioms RH.CollatzKnot.mink_zero
#print axioms RH.CollatzKnot.mink_one
#print axioms RH.CollatzKnot.mink_add_nat
#print axioms RH.CollatzKnot.mink_floor
#print axioms RH.CollatzKnot.mink_R_pow
#print axioms RH.CollatzKnot.mink_inv
#print axioms RH.CollatzKnot.mink_gauss
#print axioms RH.CollatzKnot.mink_bkl
#print axioms RH.CollatzKnot.mink_eq_question
#print axioms RH.CollatzKnot.question_half
#print axioms RH.CollatzKnot.question_flip
#print axioms RH.CollatzKnot.question_values
#print axioms RH.CollatzKnot.minkowski_loop_mink
#print axioms RH.CollatzKnot.one_family_mink
#print axioms RH.CollatzKnot.minkowski_scaling_mink
