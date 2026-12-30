import Vendor.Whole.Dec29.PositroidBoundary.Spec
import Vendor.Whole.Dec29.PositroidBoundary.Eulerian
import Vendor.Whole.Dec29.PositroidBoundary.CW
import Vendor.Whole.Dec29.PositroidBoundary.CWLarge
import Vendor.Whole.Dec29.PositroidBoundary.CWThreeSix

-- the cells, for every k, n
#print axioms RH.PositroidBoundary.mem_gen
#print axioms RH.PositroidBoundary.mem_cells_iff
-- Gr≥0(2, 4), Gr≥0(2, 5): counts, dimension (5.9), the rule (6.2), diamonds, Euler characteristic
#print axioms RH.PositroidBoundary.card_two_four
#print axioms RH.PositroidBoundary.fvec_two_four
#print axioms RH.PositroidBoundary.dimP_eq_two_four
#print axioms RH.PositroidBoundary.bdry_sound_two_four
#print axioms RH.PositroidBoundary.bdry_complete_two_four
#print axioms RH.PositroidBoundary.two_paths_two_four
#print axioms RH.PositroidBoundary.edge_two_four
#print axioms RH.PositroidBoundary.euler_two_four
#print axioms RH.PositroidBoundary.card_two_five
#print axioms RH.PositroidBoundary.fvec_two_five
#print axioms RH.PositroidBoundary.dimP_eq_two_five
#print axioms RH.PositroidBoundary.bdry_sound_two_five
#print axioms RH.PositroidBoundary.bdry_complete_two_five
#print axioms RH.PositroidBoundary.two_paths_two_five
#print axioms RH.PositroidBoundary.edge_two_five
#print axioms RH.PositroidBoundary.euler_two_five
-- Eulerian, closed cells
#print axioms RH.PositroidBoundary.closed_cells_two_four
#print axioms RH.PositroidBoundary.closed_cells_two_five
#print axioms RH.PositroidBoundary.eulerian_two_four
#print axioms RH.PositroidBoundary.closure_top_two_four
-- the sign rule: words
#print axioms RH.PositroidBoundary.erase_two_four
#print axioms RH.PositroidBoundary.erase_two_five
-- from a checked table to the tree's RegularCWComplex
#print axioms RH.PositroidBoundary.sum_exchange
#print axioms RH.PositroidBoundary.coeffC_ddRow
#print axioms RH.PositroidBoundary.dec_enc
#print axioms RH.PositroidBoundary.toCW
#print axioms RH.PositroidBoundary.toCW_bdry
-- ∂² = 0 over ℤ
#print axioms RH.PositroidBoundary.complex_two_four
#print axioms RH.PositroidBoundary.grTwoFour
#print axioms RH.PositroidBoundary.grTwoFour_bdry
#print axioms RH.PositroidBoundary.dd_two_four
#print axioms RH.PositroidBoundary.keys_two_four
#print axioms RH.PositroidBoundary.complex_two_five
#print axioms RH.PositroidBoundary.grTwoFive
#print axioms RH.PositroidBoundary.grTwoFive_bdry
#print axioms RH.PositroidBoundary.dd_two_five
#print axioms RH.PositroidBoundary.card_two_six
#print axioms RH.PositroidBoundary.fvec_two_six
#print axioms RH.PositroidBoundary.euler_two_six
#print axioms RH.PositroidBoundary.enc_two_six
#print axioms RH.PositroidBoundary.complex_two_six
#print axioms RH.PositroidBoundary.grTwoSix
#print axioms RH.PositroidBoundary.two_paths_two_six
#print axioms RH.PositroidBoundary.card_three_six
#print axioms RH.PositroidBoundary.fvec_three_six
#print axioms RH.PositroidBoundary.euler_three_six
#print axioms RH.PositroidBoundary.enc_three_six
#print axioms RH.PositroidBoundary.complex_three_six
#print axioms RH.PositroidBoundary.grThreeSix
#print axioms RH.PositroidBoundary.two_paths_three_six
