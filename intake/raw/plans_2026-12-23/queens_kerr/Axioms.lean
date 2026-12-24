import Vendor.Whole.Dec23.QueensKerr.QueensKerr
import Vendor.Whole.Dec23.QueensKerr.SurfaceCurvature
import Vendor.Whole.Dec23.QueensKerr.OblateSurface
import Vendor.Whole.Dec23.QueensKerr.ErgoMetric
import Vendor.Whole.Dec23.QueensKerr.HorizonMetric
import Vendor.Whole.Dec23.QueensKerr.StaticLimit
import Vendor.Whole.Dec23.QueensKerr.MyersPerry
import Vendor.Whole.Dec23.QueensKerr.MyersPerryErgo
import Vendor.Whole.Dec23.QueensKerr.RungDimension
import Vendor.Whole.Dec23.QueensKerr.HoleTriple
import Vendor.Whole.Dec23.QueensKerr.HorizonMap
import Vendor.Whole.Dec23.QueensKerr.CellRotations
import Vendor.Whole.Dec23.QueensKerr.IcosianHecke
import Vendor.Whole.Dec23.QueensKerr.IcosianLevels
import Vendor.Whole.Dec23.QueensKerr.IcosianCurve

#print axioms RH.QueensKerr.sqrt_one_sub_sq
#print axioms RH.QueensKerr.ergoCurvature_kappa
#print axioms RH.QueensKerr.ergoCurvature_temps
#print axioms RH.QueensKerr.ergoCurvature_hole
#print axioms RH.QueensKerr.ergoCurvature_hole_eq_zero_iff
#print axioms RH.QueensKerr.ergoCurvature_photon
#print axioms RH.QueensKerr.ergoCurvature_rung
#print axioms RH.QueensKerr.curvature_add_deficits
#print axioms RH.QueensKerr.poleDeficit_photon
#print axioms RH.QueensKerr.rp_sq_sub
#print axioms RH.QueensKerr.horizonPoleCurvature_nonneg_iff
#print axioms RH.QueensKerr.horizonPoleCurvature_rung
#print axioms RH.QueensKerr.horizonPoleCurvature_rung_nonpos_iff
#print axioms RH.QueensKerr.embeds_rung_iff
#print axioms RH.QueensKerr.embeds_prime_iff
#print axioms RH.QueensKerr.rh_iff_horizonPoleCurvature
#print axioms RH.QueensKerr.horizonArea_eq
#print axioms RH.QueensKerr.weyl_pole
#print axioms RH.QueensKerr.detectH_hole
#print axioms RH.QueensKerr.detectH_hole_eq_zero_iff
#print axioms RH.QueensKerr.detectE_hole_eq_zero_iff
#print axioms RH.QueensKerr.matter_ergosurfaces_meet_iff

#print axioms RH.QueensKerr.gaussK_mul_area
#print axioms RH.QueensKerr.Profile.smooth_slope
#print axioms RH.QueensKerr.Profile.area_eq
#print axioms RH.QueensKerr.Profile.continuousOn_deriv
#print axioms RH.QueensKerr.Profile.intervalIntegrable_gaussK
#print axioms RH.QueensKerr.Profile.totalCurvature_eq
#print axioms RH.QueensKerr.Profile.tendsto_slope_zero
#print axioms RH.QueensKerr.Profile.tendsto_gaussK_cusp
#print axioms RH.QueensKerr.gaussK_sphere

#print axioms RH.QueensKerr.oblE_pos
#print axioms RH.QueensKerr.oblF_pos
#print axioms RH.QueensKerr.hasDerivAt_oblE
#print axioms RH.QueensKerr.hasDerivAt_oblF
#print axioms RH.QueensKerr.contDiff_sqrt_oblE
#print axioms RH.QueensKerr.oblate_profile
#print axioms RH.QueensKerr.oblF_slope
#print axioms RH.QueensKerr.oblate_totalCurvature
#print axioms RH.QueensKerr.gaussK_oblate
#print axioms RH.QueensKerr.tendsto_gaussK_oblate
#print axioms RH.QueensKerr.oblate_embeds_at
#print axioms RH.QueensKerr.oblate_embeds_iff

#print axioms RH.QueensKerr.kerr_ergo_tangent
#print axioms RH.QueensKerr.disc_nonneg
#print axioms RH.QueensKerr.disc_pos
#print axioms RH.QueensKerr.ergoR_pos
#print axioms RH.QueensKerr.ergoR_sq
#print axioms RH.QueensKerr.kerr_dt_ergo
#print axioms RH.QueensKerr.deriv_ergoR
#print axioms RH.QueensKerr.ergoE_eq
#print axioms RH.QueensKerr.ergoG_eq
#print axioms RH.QueensKerr.profile_of_root
#print axioms RH.QueensKerr.slope_at
#print axioms RH.QueensKerr.exists_root
#print axioms RH.QueensKerr.ergo_totalCurvature
#print axioms RH.QueensKerr.ergo_intervalIntegrable
#print axioms RH.QueensKerr.ergo_cone
#print axioms RH.QueensKerr.ergo_totalCurvature_hole
#print axioms RH.QueensKerr.rp_pos
#print axioms RH.QueensKerr.horE_eq
#print axioms RH.QueensKerr.horG_eq
#print axioms RH.QueensKerr.horizon_totalCurvature

#print axioms RH.QueensKerr.gaussK_horizon
#print axioms RH.QueensKerr.tendsto_gaussK_horizon
#print axioms RH.QueensKerr.three_sq_le_iff
#print axioms RH.QueensKerr.horizon_embeds_iff
#print axioms RH.QueensKerr.rung_spin_le
#print axioms RH.QueensKerr.tendsto_gaussK_horizon_rung
#print axioms RH.QueensKerr.horizon_embeds_rung_iff
#print axioms RH.QueensKerr.horizon_embeds_prime_iff
#print axioms RH.QueensKerr.rh_iff_horizon_curvature

#print axioms RH.QueensKerr.mpMass_mul
#print axioms RH.QueensKerr.mpMass_pos
#print axioms RH.QueensKerr.hasDerivAt_statF
#print axioms RH.QueensKerr.contDiff_statF
#print axioms RH.QueensKerr.contDiff_statF'
#print axioms RH.QueensKerr.deriv_statF
#print axioms RH.QueensKerr.statF_horizon
#print axioms RH.QueensKerr.statF'_horizon
#print axioms RH.QueensKerr.mass_div_le
#print axioms RH.QueensKerr.statF'_pos
#print axioms RH.QueensKerr.statF_strictMonoOn
#print axioms RH.QueensKerr.exists_statF
#print axioms RH.QueensKerr.ergoRad_spec
#print axioms RH.QueensKerr.ergoRad_unique
#print axioms RH.QueensKerr.ergoRad_pos
#print axioms RH.QueensKerr.ergoRad_pole
#print axioms RH.QueensKerr.ergoRad_gt
#print axioms RH.QueensKerr.exists_smooth_inverse
#print axioms RH.QueensKerr.exists_radius_of_coordinate
#print axioms RH.QueensKerr.exists_root_extremal
#print axioms RH.QueensKerr.extremal_coordinate
#print axioms RH.QueensKerr.exists_smooth_radius

#print axioms RH.QueensKerr.myersPerry_slice
#print axioms RH.QueensKerr.mpSlice_kerr
#print axioms RH.QueensKerr.mpHor_eq
#print axioms RH.QueensKerr.mpHor_totalCurvature
#print axioms RH.QueensKerr.tendsto_gaussK_mpHor
#print axioms RH.QueensKerr.mpHor_embeds_iff

#print axioms RH.QueensKerr.mpSlice_dt_iff
#print axioms RH.QueensKerr.mass_on_ergo
#print axioms RH.QueensKerr.mpErgoG_eq
#print axioms RH.QueensKerr.statF'_mul_deriv
#print axioms RH.QueensKerr.mpErgoE_eq
#print axioms RH.QueensKerr.ergoN_smooth
#print axioms RH.QueensKerr.mpErgo_profile
#print axioms RH.QueensKerr.deriv_ergoF
#print axioms RH.QueensKerr.mpErgo_totalCurvature
#print axioms RH.QueensKerr.mpErgo_intervalIntegrable
#print axioms RH.QueensKerr.mpErgo_totalCurvature_extremal
#print axioms RH.QueensKerr.tendsto_gaussK_mpErgo_extremal
#print axioms RH.QueensKerr.mpKappa_kerr
#print axioms RH.QueensKerr.mpErgo_kerr
#print axioms RH.QueensKerr.cell_mass
#print axioms RH.QueensKerr.cell_extremal
#print axioms RH.QueensKerr.cell_ergosurface
#print axioms RH.QueensKerr.cell_horizon
#print axioms RH.QueensKerr.cell_ergo

#print axioms RH.QueensKerr.inner_eq
#print axioms RH.QueensKerr.rungOf_ge
#print axioms RH.QueensKerr.spinOf_sq
#print axioms RH.QueensKerr.spinOf_pos
#print axioms RH.QueensKerr.spinOf_le
#print axioms RH.QueensKerr.rm_rungOf
#print axioms RH.QueensKerr.partner_planes
#print axioms RH.QueensKerr.partner_axis
#print axioms RH.QueensKerr.partner_extremal
#print axioms RH.QueensKerr.partner_iff
#print axioms RH.QueensKerr.partner_horizon
#print axioms RH.QueensKerr.partner_omega
#print axioms RH.QueensKerr.partner_cold
#print axioms RH.QueensKerr.partner_mass
#print axioms RH.QueensKerr.partner_pole
#print axioms RH.QueensKerr.partner_pole_ratio
#print axioms RH.QueensKerr.cell_rung

#print axioms RH.QueensKerr.hole_triple
#print axioms RH.QueensKerr.invOrd_natCast
#print axioms RH.QueensKerr.triple_reciprocals
#print axioms RH.QueensKerr.triple_area_neg_iff
#print axioms RH.QueensKerr.triple_hyperbolic_iff
#print axioms RH.QueensKerr.triple_solution_iff
#print axioms RH.QueensKerr.triple_prime_iff
#print axioms RH.QueensKerr.cell_tfae
#print axioms RH.QueensKerr.cell_icosahedral

#print axioms RH.QueensKerr.horizonMap_horizon
#print axioms RH.QueensKerr.hasDerivAt_horizonMap
#print axioms RH.QueensKerr.deriv_horizonMap_eq_zero_iff
#print axioms RH.QueensKerr.horizonMap_values
#print axioms RH.QueensKerr.extremalValue_le
#print axioms RH.QueensKerr.cell_factor
#print axioms RH.QueensKerr.cell_other_horizons
#print axioms RH.QueensKerr.triKappa_eq
#print axioms RH.QueensKerr.cell_kappa
#print axioms RH.QueensKerr.triKappa_six
#print axioms RH.QueensKerr.triKappa_conj_pos
#print axioms RH.QueensKerr.cell_only_arithmetic
#print axioms RH.QueensKerr.cell_real_places
#print axioms RH.QueensKerr.golden_not_square_mod_three
#print axioms RH.QueensKerr.golden_square_mod_sqrt_five
#print axioms RH.QueensKerr.klein_icosahedral

#print axioms RH.QueensKerr.c_eq
#print axioms RH.QueensKerr.g_sq
#print axioms RH.QueensKerr.c_sq
#print axioms RH.QueensKerr.h_sq
#print axioms RH.QueensKerr.gh_sq
#print axioms RH.QueensKerr.gp_sq
#print axioms RH.QueensKerr.conj
#print axioms RH.QueensKerr.triangle
#print axioms RH.QueensKerr.hg
#print axioms RH.QueensKerr.h_sq'
#print axioms RH.QueensKerr.nrd_g
#print axioms RH.QueensKerr.nrd_h
#print axioms RH.QueensKerr.nrd_c
#print axioms RH.QueensKerr.nrd_gp
#print axioms RH.QueensKerr.nrd_gh
#print axioms RH.QueensKerr.pow_five_of_sq
#print axioms RH.QueensKerr.c_pow_three
#print axioms RH.QueensKerr.cell_triangle
#print axioms RH.QueensKerr.norm_one_triangle
#print axioms RH.QueensKerr.cos_pi_div_five'
#print axioms RH.QueensKerr.rotation_angles
#print axioms RH.QueensKerr.h_gap
#print axioms RH.QueensKerr.g_lag

#print axioms RH.QueensKerr.nbr_nrd
#print axioms RH.QueensKerr.nbr_inequiv
#print axioms RH.QueensKerr.lv31_valid
#print axioms RH.QueensKerr.lv31_orbits
#print axioms RH.QueensKerr.lv31_counts
#print axioms RH.QueensKerr.lv41_valid
#print axioms RH.QueensKerr.lv41_orbits
#print axioms RH.QueensKerr.lv41_counts
#print axioms RH.QueensKerr.lv61_valid
#print axioms RH.QueensKerr.lv61_orbits
#print axioms RH.QueensKerr.lv61_counts
#print axioms RH.QueensKerr.ramanujan31
#print axioms RH.QueensKerr.ramanujan41
#print axioms RH.QueensKerr.ramanujan61
#print axioms RH.QueensKerr.matter31
#print axioms RH.QueensKerr.matter41
#print axioms RH.QueensKerr.T61_relation
#print axioms RH.QueensKerr.matter61
#print axioms RH.QueensKerr.gap31
#print axioms RH.QueensKerr.gap41
#print axioms RH.QueensKerr.gap61
#print axioms RH.QueensKerr.HalfSteps.cls_smul
#print axioms RH.QueensKerr.HalfSteps.cnt_smul
#print axioms RH.QueensKerr.HalfSteps.cnt_eq
#print axioms RH.QueensKerr.HalfSteps.cnt_sum
#print axioms RH.QueensKerr.HalfSteps.size_mul_cnt
#print axioms RH.QueensKerr.HalfSteps.flip_injective
#print axioms RH.QueensKerr.HalfSteps.pairs_comm
#print axioms RH.QueensKerr.HalfSteps.family
#print axioms RH.QueensKerr.inv_check
#print axioms RH.QueensKerr.perm_check
#print axioms RH.QueensKerr.back_check
#print axioms RH.QueensKerr.unit_inv
#print axioms RH.QueensKerr.nbr_inv
#print axioms RH.QueensKerr.nbr_perm
#print axioms RH.QueensKerr.sig_inj
#print axioms RH.QueensKerr.nbr_back
#print axioms RH.QueensKerr.sU_val
#print axioms RH.QueensKerr.mkU
#print axioms RH.QueensKerr.IcoLevel.zr_add
#print axioms RH.QueensKerr.IcoLevel.zr_sub
#print axioms RH.QueensKerr.IcoLevel.zr_cm
#print axioms RH.QueensKerr.IcoLevel.qr_mulRaw
#print axioms RH.QueensKerr.IcoLevel.red_mulRaw
#print axioms RH.QueensKerr.IcoLevel.qr_sc
#print axioms RH.QueensKerr.IcoLevel.qr_e1
#print axioms RH.QueensKerr.IcoLevel.red_sc
#print axioms RH.QueensKerr.IcoLevel.red_sc_e1
#print axioms RH.QueensKerr.IcoLevel.four_val
#print axioms RH.QueensKerr.IcoLevel.twelve_val
#print axioms RH.QueensKerr.IcoLevel.six_val
#print axioms RH.QueensKerr.IcoLevel.uU
#print axioms RH.QueensKerr.IcoLevel.nU
#print axioms RH.QueensKerr.IcoLevel.steps
#print axioms RH.QueensKerr.IcoLevel.family
#print axioms RH.QueensKerr.IcoLevel.family_q
#print axioms RH.QueensKerr.IcoLevel.sqrt_family_q
#print axioms RH.QueensKerr.IcoLevel.gap
#print axioms RH.QueensKerr.exists_fieldLevel
#print axioms RH.QueensKerr.exists_level
#print axioms RH.QueensKerr.prime31
#print axioms RH.QueensKerr.prime41
#print axioms RH.QueensKerr.prime61
#print axioms RH.QueensKerr.levels_computed
#print axioms RH.QueensKerr.pairM_mul
#print axioms RH.QueensKerr.pairM_add
#print axioms RH.QueensKerr.pairM_sub
#print axioms RH.QueensKerr.pairM_smul
#print axioms RH.QueensKerr.one_eq_pairM
#print axioms RH.QueensKerr.IcoLevel.prod
#print axioms RH.QueensKerr.IcoLevel.one
#print axioms RH.QueensKerr.exists_weilPoly
#print axioms RH.QueensKerr.prime_three_fact
#print axioms RH.QueensKerr.IcoLevel.ramanujan_of_curve
#print axioms RH.QueensKerr.IcoLevel.gap_of_curve
