import Vendor.Whole.Dec29.HurwitzP2.Relation

/-! The axioms of `Vendor/Whole/Dec29/HurwitzP2/`, on our pin. -/

-- Reduction.lean
#print axioms RH.HurwitzP2.act_mul
#print axioms RH.HurwitzP2.disc_act
#print axioms RH.HurwitzP2.le_val_of_ne
#print axioms RH.HurwitzP2.three_mul_le_four_val
#print axioms RH.HurwitzP2.exists_reduced
#print axioms RH.HurwitzP2.eq_of_reduced
#print axioms RH.HurwitzP2.mem_stabTuples
#print axioms RH.HurwitzP2.card_stab
#print axioms RH.HurwitzP2.finite_fiber
#print axioms RH.HurwitzP2.isReducedForm_of_mem
#print axioms RH.HurwitzP2.orbit_sum
-- Cosets.lean
#print axioms RH.HurwitzP2.idx_Ar_mul
#print axioms RH.HurwitzP2.Ar_mul_inj
#print axioms RH.HurwitzP2.exists_Ar_mul
#print axioms RH.HurwitzP2.card_det_eq_sum
#print axioms RH.HurwitzP2.card_det_eq_sum_left
#print axioms RH.HurwitzP2.act_Ar_transpose_iff
-- Lattices.lean
#print axioms RH.HurwitzP2.root_count
#print axioms RH.HurwitzP2.sCount_eq
-- Relation.lean
#print axioms RH.HurwitzP2.sum_over_g
#print axioms RH.HurwitzP2.sum_over_f
#print axioms RH.HurwitzP2.double_count
#print axioms RH.HurwitzP2.sum_dvdAll
#print axioms RH.HurwitzP2.hurwitz12_p2
#print axioms RH.HurwitzP2.hurwitzH_p2

/-- Check by the kernel, not a proof: at `p = 5`, `N = 3` (`(−3/5) = −1`) the relation reads `28 − 4 + 0 = 6 · 4`. -/
example : RH.Gross23.hurwitz12 (5 ^ 2 * 3) = 28 ∧ RH.Gross23.hurwitz12 3 = 4 := by decide +kernel
