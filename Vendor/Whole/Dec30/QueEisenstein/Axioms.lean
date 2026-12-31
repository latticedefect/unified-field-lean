import Vendor.Whole.Dec30.QueEisenstein.RightOfLine

/-!
# QueEisenstein: the axioms of every theorem

`#print axioms` on every theorem of `Vendor/Whole/Dec30/QueEisenstein/`. Proved means each line shows only `propext`,
`Classical.choice`, `Quot.sound`.

Headline statements: `RH.QueEisenstein.profileApprox` (`ProfileApprox`), `mellinShift` (`MellinShift`),
`eisensteinPartR_of_que`, `eisensteinPartR_of_lindenstrauss`, `que_forces_symSq` (quantum unique ergodicity forces the
symmetric square to decay on the critical line), `eisensteinPartR_iff_symSqLine`.
-/

#print axioms RH.QueEisenstein.moll_dist
#print axioms RH.QueEisenstein.moll_smooth
#print axioms RH.QueEisenstein.moll_nonneg
#print axioms RH.QueEisenstein.moll_eq_zero
#print axioms RH.QueEisenstein.exists_Icc_of_testProfile
#print axioms RH.QueEisenstein.testProfile_of
#print axioms RH.QueEisenstein.profileApprox
#print axioms RH.QueEisenstein.normSq_pos_of_ne
#print axioms RH.QueEisenstein.cpTerm_le
#print axioms RH.QueEisenstein.summable_bound
#print axioms RH.QueEisenstein.cpTerm_nonneg
#print axioms RH.QueEisenstein.continuous_cpTerm
#print axioms RH.QueEisenstein.continuous_eisC
#print axioms RH.QueEisenstein.eisC_nonneg
#print axioms RH.QueEisenstein.incEis_eq_ofReal_eisC
#print axioms RH.QueEisenstein.isCompact_box
#print axioms RH.QueEisenstein.half_lt_im_of_tile
#print axioms RH.QueEisenstein.exists_test
#print axioms RH.QueEisenstein.eisensteinPartR_of_que
#print axioms RH.QueEisenstein.eisensteinPartR_of_lindenstrauss
#print axioms RH.QueEisenstein.eisensteinPart_of_lindenstrauss
#print axioms RH.QueEisenstein.eisensteinCoeff_of_lindenstrauss
#print axioms RH.QueEisenstein.symSqLineSmooth_of_coeff
#print axioms RH.QueEisenstein.symSqLineSmooth_of_que
#print axioms RH.QueEisenstein.symSqLineSmooth_of_lindenstrauss
#print axioms RH.QueEisenstein.eisensteinPartR_of_lineSmooth
#print axioms RH.QueEisenstein.eisensteinPartR_iff_lineSmooth
#print axioms RH.QueEisenstein.profOf_h
#print axioms RH.QueEisenstein.mellin_eq_hhat
#print axioms RH.QueEisenstein.h_inversion
#print axioms RH.QueEisenstein.hhat_one_eq
#print axioms RH.QueEisenstein.norm_hhat_le_cube
#print axioms RH.QueEisenstein.F_eq_ofReal
#print axioms RH.QueEisenstein.Fr_eq
#print axioms RH.QueEisenstein.Fr_nonneg
#print axioms RH.QueEisenstein.F_ne_top
#print axioms RH.QueEisenstein.ofReal_Fr
#print axioms RH.QueEisenstein.Fr_le
#print axioms RH.QueEisenstein.Fr_le_decay
#print axioms RH.QueEisenstein.continuousOn_Fr
#print axioms RH.QueEisenstein.integrableOn_rpow_Fr
#print axioms RH.QueEisenstein.norm_cpow_Fr
#print axioms RH.QueEisenstein.integrableOn_cpow_Fr
#print axioms RH.QueEisenstein.norm_Ic_le
#print axioms RH.QueEisenstein.unfolded_toReal
#print axioms RH.QueEisenstein.integrable_lineKernel
#print axioms RH.QueEisenstein.unfolded_eq_line
#print axioms RH.QueEisenstein.Ic_real
#print axioms RH.QueEisenstein.Ic_eq_mellin
#print axioms RH.QueEisenstein.differentiableAt_Ic
#print axioms RH.QueEisenstein.completedZeta_two_mul_ne
#print axioms RH.QueEisenstein.Ic_eq_rsR
#print axioms RH.QueEisenstein.norm_rsR_div_le
#print axioms RH.QueEisenstein.one_le_norm_shift
#print axioms RH.QueEisenstein.one_add_norm_le
#print axioms RH.QueEisenstein.norm_shift_le
#print axioms RH.QueEisenstein.sq_le_exp
#print axioms RH.QueEisenstein.pl_strip
#print axioms RH.QueEisenstein.rsG_eq
#print axioms RH.QueEisenstein.differentiable_rsW
#print axioms RH.QueEisenstein.Gamma_ne_zero_of_re_pos
#print axioms RH.QueEisenstein.completedZeta_two_mul_eq
#print axioms RH.QueEisenstein.rsW_eq_right
#print axioms RH.QueEisenstein.norm_cpow_pi
#print axioms RH.QueEisenstein.norm_rsW_right
#print axioms RH.QueEisenstein.norm_Gamma_ratio
#print axioms RH.QueEisenstein.rsM_nonneg
#print axioms RH.QueEisenstein.integral_Fr_nonneg
#print axioms RH.QueEisenstein.norm_rsW_left
#print axioms RH.QueEisenstein.norm_rsW_growth
#print axioms RH.QueEisenstein.rsW_poly
#print axioms RH.QueEisenstein.Zf_poly
#print axioms RH.QueEisenstein.differentiableAt_Zf
#print axioms RH.QueEisenstein.tendsto_two_mul_half
#print axioms RH.QueEisenstein.tendsto_Zf_half
#print axioms RH.QueEisenstein.Fc_of_ne
#print axioms RH.QueEisenstein.Fc_eventuallyEq
#print axioms RH.QueEisenstein.differentiableAt_F
#print axioms RH.QueEisenstein.differentiableAt_Fc
#print axioms RH.QueEisenstein.Fc_sub_pole
#print axioms RH.QueEisenstein.norm_Fc_le
#print axioms RH.QueEisenstein.continuous_Fc_line
#print axioms RH.QueEisenstein.integrable_Fc_two
#print axioms RH.QueEisenstein.integrable_Fc_half
#print axioms RH.QueEisenstein.mellinShift_of_zeta
#print axioms RH.QueEisenstein.zetaInvBound
#print axioms RH.QueEisenstein.mellinShift
#print axioms RH.QueEisenstein.que_forces_symSq
#print axioms RH.QueEisenstein.lindenstrauss_forces_symSq
#print axioms RH.QueEisenstein.eisensteinPartR_iff_symSqLine
#print axioms RH.QueEisenstein.eisensteinPartR_of_symSqLine
#print axioms RH.QueEisenstein.limitsAreArea_of_symSqLine
#print axioms RH.QueEisenstein.line_shift_right
#print axioms RH.QueEisenstein.lineIntegral_eq_right
#print axioms RH.QueEisenstein.symSqLineSmooth_iff_right
