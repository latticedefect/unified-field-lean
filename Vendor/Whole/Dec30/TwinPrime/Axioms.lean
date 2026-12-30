import Vendor.Whole.Dec30.TwinPrime.TwinPrime
import Vendor.Whole.Dec30.TwinPrime.Pellet
import Vendor.Whole.Dec30.TwinPrime.QuadraticCount
import Vendor.Whole.Dec30.TwinPrime.CubicReduction
import Vendor.Whole.Dec30.TwinPrime.CubicTorus
import Vendor.Whole.Dec30.TwinPrime.CubicCharacter
import Vendor.Whole.Dec30.TwinPrime.QuarticReduction
import Vendor.Whole.Dec30.TwinPrime.QuarticNorm
import Vendor.Whole.Dec30.TwinPrime.QuarticCount
import Vendor.Whole.Dec30.TwinPrime.ParityInput
import Vendor.Whole.Dec30.TwinPrime.FrickeCharacter
import Vendor.Whole.Dec30.TwinPrime.OcticSums
import Vendor.Whole.Dec30.TwinPrime.HasseDavenport
import Vendor.Whole.Dec30.TwinPrime.Anderson
import Vendor.Whole.Dec30.TwinPrime.SelbergCubic

/-! The axioms of `RH.TwinPrime`. -/

#print axioms RH.TwinPrime.twinPrimeStatement_iff_infinite
#print axioms RH.TwinPrime.six_dvd_succ_of_twin
#print axioms RH.TwinPrime.twin_3_5
#print axioms RH.TwinPrime.twin_5_7
#print axioms RH.TwinPrime.twin_11_13
#print axioms RH.TwinPrime.twin_137_139
#print axioms RH.TwinPrime.discr_map_of_monic
#print axioms RH.TwinPrime.discr_prod_X_sub_C_mul
#print axioms RH.TwinPrime.discr_prod_X_sub_C
#print axioms RH.TwinPrime.discr_mul_of_monic
#print axioms RH.TwinPrime.quadraticChar_discr_of_irreducible
#print axioms RH.TwinPrime.pellet_of_squarefree
#print axioms RH.TwinPrime.pellet
#print axioms RH.TwinPrime.twinFq_characters
#print axioms RH.TwinPrime.irreducible_quadratic_iff
#print axioms RH.TwinPrime.twin_quadratic_iff
#print axioms RH.TwinPrime.discr_quad
#print axioms RH.TwinPrime.four_card_nonsq_pair
#print axioms RH.TwinPrime.card_twin_quadratic
#print axioms RH.TwinPrime.card_twin_quadratic_chi4
#print axioms RH.TwinPrime.three_rootless
#print axioms RH.TwinPrime.nine_depTwin
#print axioms RH.TwinPrime.card_twin_cubic
#print axioms RH.TwinPrime.nine_card_twin_cubic
#print axioms RH.TwinPrime.CubicTorus.card_T
#print axioms RH.TwinPrime.CubicTorus.exists_cube_root
#print axioms RH.TwinPrime.CubicTorus.card_trace_cube
#print axioms RH.TwinPrime.CubicTorus.card_surfW
#print axioms RH.TwinPrime.CubicTorus.nine_card_twin_cubic_two
#print axioms RH.TwinPrime.CubicChar.card_surfW_eq
#print axioms RH.TwinPrime.CubicChar.card_cube_eq_sum_char
#print axioms RH.TwinPrime.CubicChar.fermatStar_value
#print axioms RH.TwinPrime.CubicChar.sum_cube_values
#print axioms RH.TwinPrime.CubicChar.card_surfW_one
#print axioms RH.TwinPrime.CubicChar.nine_card_twin_cubic_one
#print axioms RH.TwinPrime.CubicChar.exists_cubic_char
#print axioms RH.TwinPrime.CubicChar.nine_card_twin_cubic_one_exists
#print axioms RH.TwinPrime.Quartic.card_twin_quartic
#print axioms RH.TwinPrime.Quartic.map_depQuartic_nmQ
#print axioms RH.TwinPrime.Quartic.irreducible_of_rootless
#print axioms RH.TwinPrime.Quartic.no_root_K
#print axioms RH.TwinPrime.Quartic.exists_norm_rep
#print axioms RH.TwinPrime.Quartic.card_norm_reps
#print axioms RH.TwinPrime.Quartic.four_card_depTwinQ
#print axioms RH.TwinPrime.Quartic.χK_e
#print axioms RH.TwinPrime.Quartic.rootless_iff_disc
#print axioms RH.TwinPrime.Quartic.sum_V
#print axioms RH.TwinPrime.Quartic.four_pow
#print axioms RH.TwinPrime.Quartic.sumA₁
#print axioms RH.TwinPrime.Quartic.sumA₂
#print axioms RH.TwinPrime.Quartic.sumA₃
#print axioms RH.TwinPrime.Quartic.sum_K1
#print axioms RH.TwinPrime.Quartic.sumM₁
#print axioms RH.TwinPrime.Quartic.sumM₂
#print axioms RH.TwinPrime.Quartic.line_sum
#print axioms RH.TwinPrime.Quartic.plane_sum
#print axioms RH.TwinPrime.Quartic.sumM₃
#print axioms RH.TwinPrime.Quartic.four_card_normPairs
#print axioms RH.TwinPrime.Quartic.four_card_normPairs_value
#print axioms RH.TwinPrime.Quartic.sixteen_card_twin_quartic
#print axioms RH.TwinPrime.Octic.sum_L
#print axioms RH.TwinPrime.Octic.sum_two_point
#print axioms RH.TwinPrime.Octic.sum_qc_psi_inv
#print axioms RH.TwinPrime.Octic.rho_sum
#print axioms RH.TwinPrime.Octic.r_sum
#print axioms RH.TwinPrime.Octic.S010
#print axioms RH.TwinPrime.Octic.S100
#print axioms RH.TwinPrime.Octic.Z_eq
#print axioms RH.TwinPrime.Octic.S011
#print axioms RH.TwinPrime.Octic.jacobi_dup
#print axioms RH.TwinPrime.Octic.Omega_sym
#print axioms RH.TwinPrime.Octic.Omega_main
#print axioms RH.TwinPrime.Octic.main_cay
#print axioms RH.TwinPrime.Octic.Omega_eq_Mp
#print axioms RH.TwinPrime.Octic.octic_lift
#print axioms RH.TwinPrime.Octic.Mp_eq
#print axioms RH.TwinPrime.Octic.Omega_eq
#print axioms RH.TwinPrime.Octic.S011_octic
#print axioms RH.TwinPrime.Octic.D_eq
#print axioms RH.TwinPrime.Octic.T_eq
#print axioms RH.TwinPrime.Octic.R12_eq
#print axioms RH.TwinPrime.Octic.U4c_eq
#print axioms RH.TwinPrime.Octic.Vs_C
#print axioms RH.TwinPrime.Octic.Hs_C
#print axioms RH.TwinPrime.Octic.U4c_S
#print axioms RH.TwinPrime.HD.lam_mul
#print axioms RH.TwinPrime.HD.sum_lam_monics
#print axioms RH.TwinPrime.HD.vonMangoldt
#print axioms RH.TwinPrime.HD.sum_lam_dvd
#print axioms RH.TwinPrime.HD.newton
#print axioms RH.TwinPrime.HD.newton_B
#print axioms RH.TwinPrime.HD.Bsum_eq
#print axioms RH.TwinPrime.HD.norm_trace_eq
#print axioms RH.TwinPrime.HD.sum_minpoly
#print axioms RH.TwinPrime.HD.hasse_davenport
#print axioms RH.TwinPrime.Anderson.gauss_param
#print axioms RH.TwinPrime.Anderson.gauss_jac3
#print axioms RH.TwinPrime.Anderson.sum_quad_split3
#print axioms RH.TwinPrime.Anderson.trNorm_cubic
#print axioms RH.TwinPrime.Anderson.trNorm_quad
#print axioms RH.TwinPrime.Anderson.mixed_sum
#print axioms RH.TwinPrime.Anderson.frob_fixed
#print axioms RH.TwinPrime.Anderson.card_trace_one
#print axioms RH.TwinPrime.Anderson.cubic_roots
#print axioms RH.TwinPrime.Anderson.da_irred
#print axioms RH.TwinPrime.Anderson.irred_disc_sq
#print axioms RH.TwinPrime.Anderson.da_mixed
#print axioms RH.TwinPrime.Anderson.mixed_disc
#print axioms RH.TwinPrime.Anderson.da_split
#print axioms RH.TwinPrime.Anderson.exists_ext_root
#print axioms RH.TwinPrime.Anderson.dixon_anderson
#print axioms RH.TwinPrime.Anderson.sum_cubic_four
#print axioms RH.TwinPrime.Anderson.gauss_jac4
#print axioms RH.TwinPrime.Anderson.jacK_eq
#print axioms RH.TwinPrime.Anderson.I4_split
#print axioms RH.TwinPrime.Anderson.I4_degen
#print axioms RH.TwinPrime.Anderson.I4_irred
#print axioms RH.TwinPrime.Anderson.I4_eq
#print axioms RH.TwinPrime.Anderson.P3_swap
#print axioms RH.TwinPrime.Anderson.da2_irred
#print axioms RH.TwinPrime.Anderson.da2
#print axioms RH.TwinPrime.Anderson.S2_eq
#print axioms RH.TwinPrime.Anderson.gauss_pair
#print axioms RH.TwinPrime.Anderson.P3_eq_J_P2
#print axioms RH.TwinPrime.Anderson.anderson_P3
#print axioms RH.TwinPrime.Selberg.card_quad
#print axioms RH.TwinPrime.Selberg.sum_pairs
#print axioms RH.TwinPrime.Selberg.sum_pairsK
#print axioms RH.TwinPrime.Selberg.sum_Lpp
#print axioms RH.TwinPrime.Selberg.sum_Delta_Lpp
#print axioms RH.TwinPrime.Selberg.sum_D_slice
#print axioms RH.TwinPrime.Selberg.sum_D
#print axioms RH.TwinPrime.Selberg.sum_Delta
#print axioms RH.TwinPrime.Selberg.Spm_diff
#print axioms RH.TwinPrime.Selberg.sum_Qt
#print axioms RH.TwinPrime.Selberg.weight_cross
#print axioms RH.TwinPrime.Selberg.Sel3_cover
#print axioms RH.TwinPrime.Selberg.Sel3_eq
#print axioms RH.TwinPrime.Selberg.sum_Q2
#print axioms RH.TwinPrime.Selberg.weight_psi
#print axioms RH.TwinPrime.Selberg.Psi_cover
#print axioms RH.TwinPrime.Selberg.Psi_eq
#print axioms RH.TwinPrime.Selberg.Sel3_sub_Psi
#print axioms RH.TwinPrime.jacobsthal_shift
#print axioms RH.TwinPrime.polyMoebius_quad
#print axioms RH.TwinPrime.chowla_quadratic
#print axioms RH.TwinPrime.moebius_fricke
#print axioms RH.TwinPrime.level_fricke_moebius
#print axioms RH.TwinPrime.holes_moebius_trace
#print axioms RH.TwinPrime.twin_parity_level
#print axioms RH.TwinPrime.parity_input_chain
#print axioms RH.TwinPrime.twin_frey_reduction
#print axioms RH.TwinPrime.jacobi_finset_prod
#print axioms RH.TwinPrime.frey_local_signs
#print axioms RH.TwinPrime.twin_frey_parity
#print axioms RH.TwinPrime.twin_fricke_not_periodic
#print axioms RH.TwinPrime.no_polynomial_character
#print axioms RH.TwinPrime.fricke_character_chain
