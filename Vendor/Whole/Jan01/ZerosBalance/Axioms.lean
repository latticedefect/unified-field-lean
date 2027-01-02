import Vendor.Whole.Jan01.ZerosBalance.ZerosBalance
import Vendor.Whole.Jan01.ZerosBalance.Fields
import Vendor.Whole.Jan01.ZerosBalance.Gauss
import Vendor.Whole.Jan01.ZerosBalance.Hecke
import Vendor.Whole.Jan01.ZerosBalance.Eleven
import Vendor.Whole.Jan01.ZerosBalance.Exhaust
import Vendor.Whole.Jan01.ZerosBalance.Curves
import Vendor.Whole.Jan01.ZerosBalance.Three
import Vendor.Whole.Jan01.ZerosBalance.ThreeCurves
import Vendor.Whole.Jan01.ZerosBalance.Deuring
import Vendor.Whole.Jan01.ZerosBalance.JZero
import Vendor.Whole.Jan01.ZerosBalance.Instances
import Vendor.Whole.Jan01.ZerosBalance.Inert
import Vendor.Whole.Jan01.ZerosBalance.Network
import Vendor.Whole.Jan01.ZerosBalance.Closing
import Vendor.Whole.Jan01.ZerosBalance.Prices

#print axioms RH.ZerosBalance.arch_eq
#print axioms RH.ZerosBalance.deg_line
#print axioms RH.ZerosBalance.deg_line_smul
#print axioms RH.ZerosBalance.zeros_arakelov
#print axioms RH.ZerosBalance.drop_smul
#print axioms RH.ZerosBalance.scalar_balance
#print axioms RH.ZerosBalance.four_arakelov
#print axioms RH.ZerosBalance.Fields.archEu_smul
#print axioms RH.ZerosBalance.Fields.det_stretch
#print axioms RH.ZerosBalance.Fields.mem_lineLattice
#print axioms RH.ZerosBalance.Fields.span_lineBasis
#print axioms RH.ZerosBalance.Fields.cell_line
#print axioms RH.ZerosBalance.Fields.lineDeg_eq
#print axioms RH.ZerosBalance.Fields.lineDeg_smul
#print axioms RH.ZerosBalance.Fields.zeros_arakelov_field
#print axioms RH.ZerosBalance.Fields.drop_smul
#print axioms RH.ZerosBalance.Fields.field_balance
#print axioms RH.ZerosBalance.Fields.four_arakelov_field
#print axioms RH.ZerosBalance.Gauss.star_joined
#print axioms RH.ZerosBalance.Gauss.star_div
#print axioms RH.ZerosBalance.Gauss.star_law
#print axioms RH.ZerosBalance.Gauss.star_current
#print axioms RH.ZerosBalance.Gauss.sum_shtukaSource
#print axioms RH.ZerosBalance.Gauss.shtuka_gauss
#print axioms RH.ZerosBalance.Gauss.shtuka_current
#print axioms RH.ZerosBalance.Gauss.zeros_gauss
#print axioms RH.ZerosBalance.Gauss.divisor_gauss
#print axioms RH.ZerosBalance.Gauss.one_law
#print axioms RH.ZerosBalance.Hecke.degChangeInf_eq_arDeg
#print axioms RH.ZerosBalance.Hecke.voltage
#print axioms RH.ZerosBalance.Hecke.kirchhoff
#print axioms RH.ZerosBalance.Hecke.gauss
#print axioms RH.ZerosBalance.Hecke.equipotential
#print axioms RH.ZerosBalance.Hecke.finite_flux
#print axioms RH.ZerosBalance.Hecke.no_finite_potential
#print axioms RH.ZerosBalance.Hecke.div_loops
#print axioms RH.ZerosBalance.Hecke.kneser_no_flux
#print axioms RH.ZerosBalance.Hecke.cd_loop_flux
#print axioms RH.ZerosBalance.Hecke.cd_loop_closes
#print axioms RH.ZerosBalance.Hecke.cd_no_finite_potential
#print axioms RH.ZerosBalance.Hecke.supersingular_loops
#print axioms RH.ZerosBalance.Eleven.stepMod_finish
#print axioms RH.ZerosBalance.Eleven.det_vO
#print axioms RH.ZerosBalance.Eleven.det_vI
#print axioms RH.ZerosBalance.Eleven.maximal
#print axioms RH.ZerosBalance.Eleven.I_sub_O
#print axioms RH.ZerosBalance.Eleven.I_ideal
#print axioms RH.ZerosBalance.Eleven.no_norm_two
#print axioms RH.ZerosBalance.Eleven.two_classes
#print axioms RH.ZerosBalance.Eleven.brandt
#print axioms RH.ZerosBalance.Eleven.g_mem
#print axioms RH.ZerosBalance.Eleven.g_idx
#print axioms RH.ZerosBalance.Eleven.deg_diff
#print axioms RH.ZerosBalance.Eleven.div_cyc
#print axioms RH.ZerosBalance.Eleven.eleven
#print axioms RH.ZerosBalance.Eleven.reduce
#print axioms RH.ZerosBalance.Eleven.S_xor
#print axioms RH.ZerosBalance.Eleven.unit_mem
#print axioms RH.ZerosBalance.Eleven.line_mem
#print axioms RH.ZerosBalance.Eleven.in_mem
#print axioms RH.ZerosBalance.Eleven.two_le_Je
#print axioms RH.ZerosBalance.Eleven.kind_close
#print axioms RH.ZerosBalance.Eleven.Je_ideal
#print axioms RH.ZerosBalance.Eleven.not_L_le_Je
#print axioms RH.ZerosBalance.Eleven.Je_ne_two
#print axioms RH.ZerosBalance.Eleven.classify
#print axioms RH.ZerosBalance.Eleven.arrows_distinct
#print axioms RH.ZerosBalance.Eleven.arrows_are_ideals
#print axioms RH.ZerosBalance.Eleven.exhaustive
#print axioms RH.ZerosBalance.Curves.fibre_phiTwo
#print axioms RH.ZerosBalance.Curves.fibre_sj
#print axioms RH.ZerosBalance.Curves.sj_mem
#print axioms RH.ZerosBalance.Curves.place_surjective
#print axioms RH.ZerosBalance.Curves.hecke_entry
#print axioms RH.ZerosBalance.Curves.arrows_eq_B11
#print axioms RH.ZerosBalance.Curves.matching_unique
#print axioms RH.ZerosBalance.Curves.classes_are_curves
#print axioms RH.ZerosBalance.Eleven.brandt3
#print axioms RH.ZerosBalance.Eleven.g3_mem
#print axioms RH.ZerosBalance.Eleven.g3_idx
#print axioms RH.ZerosBalance.Eleven.three_no_potential
#print axioms RH.ZerosBalance.Eleven.reduce3
#print axioms RH.ZerosBalance.Eleven.S_add3
#print axioms RH.ZerosBalance.Eleven.unit_mem3
#print axioms RH.ZerosBalance.Eleven.line_mem3
#print axioms RH.ZerosBalance.Eleven.in_mem3
#print axioms RH.ZerosBalance.Eleven.kind3_close
#print axioms RH.ZerosBalance.Eleven.classify3
#print axioms RH.ZerosBalance.Eleven.arrows_distinct3
#print axioms RH.ZerosBalance.Eleven.exhaustive3
#print axioms RH.ZerosBalance.Curves.fibre3_sj
#print axioms RH.ZerosBalance.Curves.hecke_entry3
#print axioms RH.ZerosBalance.Curves.classes_are_curves3
#print axioms RH.ZerosBalance.Deuring.hdef11
#print axioms RH.ZerosBalance.Deuring.normTwo_iff
#print axioms RH.ZerosBalance.Deuring.normOne_iff
#print axioms RH.ZerosBalance.Deuring.conj_of_mk_one
#print axioms RH.ZerosBalance.Deuring.card_conj
#print axioms RH.ZerosBalance.Deuring.diag_one
#print axioms RH.ZerosBalance.Deuring.end_eq_O
#print axioms RH.ZerosBalance.Deuring.I_rideal
#print axioms RH.ZerosBalance.Deuring.two_O
#print axioms RH.ZerosBalance.Deuring.leftOrder_isOrder
#print axioms RH.ZerosBalance.Deuring.exists_idele
#print axioms RH.ZerosBalance.Deuring.box_mul
#print axioms RH.ZerosBalance.Deuring.conj_le_leftOrder
#print axioms RH.ZerosBalance.Deuring.conj_eq_leftOrder
#print axioms RH.ZerosBalance.Deuring.mk_ne_one
#print axioms RH.ZerosBalance.Deuring.end_eq_leftOrder
#print axioms RH.ZerosBalance.Deuring.vL_mul_vI
#print axioms RH.ZerosBalance.Deuring.leftOrder_le_span
#print axioms RH.ZerosBalance.Deuring.leftOrder_eq_span
#print axioms RH.ZerosBalance.Deuring.nrd_vL
#print axioms RH.ZerosBalance.Deuring.units_iff
#print axioms RH.ZerosBalance.Deuring.unitCount_leftOrder
#print axioms RH.ZerosBalance.Deuring.unitCount_O
#print axioms RH.ZerosBalance.Deuring.end_1728
#print axioms RH.ZerosBalance.Deuring.end_0
#print axioms RH.ZerosBalance.Deuring.two_curves
#print axioms RH.ZerosBalance.Inert.isOrder_mapE
#print axioms RH.ZerosBalance.Inert.isMaximalOrder_mapE
#print axioms RH.ZerosBalance.Inert.algHom_injective
#print axioms RH.ZerosBalance.Inert.parity_split
#print axioms RH.ZerosBalance.Inert.half_coords
#print axioms RH.ZerosBalance.Inert.classify
#print axioms RH.ZerosBalance.Inert.range_of_equiv
#print axioms RH.ZerosBalance.Inert.end_eq_Lam1
#print axioms RH.ZerosBalance.Network.realEmbHom_injective
#print axioms RH.ZerosBalance.Network.exists_basis
#print axioms RH.ZerosBalance.Network.stepGen_finish
#print axioms RH.ZerosBalance.Network.one_lt_stepIdx
#print axioms RH.ZerosBalance.Network.idl_span
#print axioms RH.ZerosBalance.Network.card_arr
#print axioms RH.ZerosBalance.Network.exists_arr
#print axioms RH.ZerosBalance.Network.down_up
#print axioms RH.ZerosBalance.Network.degChange_neg
#print axioms RH.ZerosBalance.Network.no_finite_potential
#print axioms RH.ZerosBalance.Network.ss_network
#print axioms RH.ZerosBalance.Closing.freyZ_degChange
#print axioms RH.ZerosBalance.Closing.legHeight_flag
#print axioms RH.ZerosBalance.Closing.closing_steps
#print axioms RH.ZerosBalance.Prices.noCrossing'
#print axioms RH.ZerosBalance.Prices.abs_v_le
#print axioms RH.ZerosBalance.Prices.toTerm_eq
#print axioms RH.ZerosBalance.Prices.term_err
#print axioms RH.ZerosBalance.Prices.toTerm_small
#print axioms RH.ZerosBalance.Prices.crossingRule_of_not
#print axioms RH.ZerosBalance.Prices.w026558_of_noCrossing
#print axioms RH.ZerosBalance.Prices.w026558_openai
#print axioms RH.ZerosBalance.Prices.alpoge_model_of_openai
#print axioms RH.ZerosBalance.Prices.openai_feeds_alpoge
