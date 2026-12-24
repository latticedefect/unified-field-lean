import Vendor.Whole.Dec23.FltInputs.ResidueFields
import Vendor.Whole.Dec23.FltInputs.FrobeniusPlace
import Vendor.Whole.Dec23.FltInputs.CorrespondenceSingle
import Vendor.Whole.Dec23.FltInputs.DegeneracyIntegral
import Vendor.Whole.Dec23.FltInputs.PrincipalRoof
import Vendor.Whole.Dec23.FltInputs.FromFlt
import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Whole.Dec23.FltInputs.Applied
import Vendor.Whole.Dec23.FltInputs.AppliedInner
import Vendor.Whole.Dec23.FltInputs.IharaEveryLevel
import Vendor.Whole.Dec23.FltInputs.EichlerTower
import Vendor.Whole.Dec23.FltInputs.DeuringDescent
import Vendor.Whole.Dec23.FltInputs.OggDeuringEnd
import Vendor.Whole.Dec23.FltInputs.OggFrobenius

#print axioms RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed
#print axioms RH.FltInputs.valuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat
#print axioms RH.FltInputs.exists_liesOverPrime_isFrobeniusAt_Ω
#print axioms RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
#print axioms RH.FltInputs.algebraicCurve_divisor_correspondence_single
#print axioms RH.FltInputs.ringHom_isIntegral_of_adjoin
#print axioms RH.FltInputs.phiAt_ne_zero
#print axioms RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional
#print axioms RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional
#print axioms RH.FltInputs.hasPrincipalDivisors_charLDegeneracyRoof
#print axioms RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof
#print axioms RH.FltInputs.modularCurve_ssPlaces_finite
#print axioms RH.FltInputs.modularCurve_ssPlaces_nonempty
#print axioms RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces
#print axioms RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
#print axioms RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
#print axioms RH.FltInputs.modularCurve_heckeOperatorsCommuteBar
#print axioms RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
#print axioms RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
#print axioms RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
#print axioms RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
#print axioms RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
#print axioms RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
#print axioms RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
#print axioms RH.FltInputs.modularCurve_frobeniusQuadratic_JZero
#print axioms RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
#print axioms RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
#print axioms RH.FltInputs.ramanujan_every_level
#print axioms RH.FltInputs.ihara_rh_every_level
#print axioms RH.FltInputs.esWeilDatum_of_bound
#print axioms RH.FltInputs.eichlerCorrespondence_ss
#print axioms RH.FltInputs.EsTower.ramanujan_of_eichler
#print axioms RH.FltInputs.EsTower.pencil_of_eichler
#print axioms RH.FltInputs.EsTower.lap_gap_of_eichler
#print axioms RH.FltInputs.evalEvalBC_algebraMap
#print axioms RH.FltInputs.exists_nonsingular
#print axioms RH.FltInputs.eq_zero_of_forall_map
#print axioms RH.FltInputs.exists_restrict
#print axioms RH.FltInputs.exists_mul_self_eq_neg_iff
#print axioms RH.FltInputs.map_frobenius_eq_smul
#print axioms RH.FltInputs.exists_frobenius_model
#print axioms RH.FltInputs.endHasSqrtNeg_iff_exists
#print axioms RH.FltInputs.endHasSqrtNeg_baseChange_iff
#print axioms RH.FltInputs.endHasSqrtNeg_congr
#print axioms RH.FltInputs.deuringFrobenius
#print axioms RH.FltInputs.OggShtuka.j_frob_iff_containsSqrtNeg
#print axioms RH.FltInputs.OggShtuka.ogg_rings_curve
#print axioms RH.FltInputs.OggShtuka.containsSqrtNeg_of_monster_of_curves
#print axioms RH.FltInputs.OggShtuka.monster_of_containsSqrtNeg_of_curves
#print axioms RH.FltInputs.OggShtuka.oggRings_of_deuring_of_curves
#print axioms RH.FltInputs.OggShtuka.oggRings_of_flt_of_curves
#print axioms RH.FltInputs.OggShtuka.monster_of_containsSqrtNeg_of_ogg
#print axioms RH.FltInputs.OggShtuka.oggRings_of_deuring_of_ogg
#print axioms RH.FltInputs.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves
#print axioms RH.FltInputs.HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt
#print axioms RH.FltInputs.HeckeMatchLevelOne.forall_j_frob_iff_forall_containsSqrtNeg
#print axioms RH.FltInputs.HeckeMatchLevelOne.oggCurves_of_oggRings
#print axioms RH.FltInputs.HeckeMatchLevelOne.oggRings_of_curves
#print axioms RH.FltInputs.OggShtuka.containsSqrtNeg_of_monster
#print axioms RH.FltInputs.OggShtuka.deuringFrobenius_two
#print axioms RH.FltInputs.OggShtuka.j_frob_of_sqrtNeg
#print axioms RH.FltInputs.OggShtuka.oggRings_of_deuring
#print axioms RH.FltInputs.OggShtuka.oggRings_of_flt
#print axioms RH.FltInputs.OggShtuka.sqrtNeg_two
#print axioms RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_of_deuring
#print axioms RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite
#print axioms RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_of_matching
#print axioms RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_of_matching_definite
#print axioms RH.FltInputs.fltLevelInputs
#print axioms RH.FltInputs.BrandtRamanujan.brandt_ramanujan_of_flt
#print axioms RH.FltInputs.BrandtRamanujan.weil_jZero_of_flt
#print axioms RH.FltInputs.CdBalance.cd_ss_shtuka_ramanujan
#print axioms RH.FltInputs.CdBalance.cd_ss_shtuka_ramanujan_maximal
#print axioms RH.FltInputs.CdData.brandt_ramanujan_of_flt_of_definite
#print axioms RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_five
#print axioms RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_seven
#print axioms RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_thirteen
#print axioms RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_three
#print axioms RH.FltInputs.CdData.cd_ss_shtuka_ramanujan_two
#print axioms RH.FltInputs.DeepEveryLevel.deepRH_every_level
#print axioms RH.FltInputs.EisensteinTorus.flux_quaternion_of_inert
#print axioms RH.FltInputs.EisensteinTorus.schwarzschild_quaternion_of_inert
#print axioms RH.FltInputs.ExponentEveryLevel.rung_every_level
#print axioms RH.FltInputs.GluedGenus.balancedAt_ssGenus
#print axioms RH.FltInputs.GluedGenus.ramanujan_ssGenus
#print axioms RH.FltInputs.HeckeMatchLevelOne.oggRings_iff_oggCurves
#print axioms RH.FltInputs.Levels.fltBrandtFacts
#print axioms RH.FltInputs.Levels.fltPencil_nonneg
#print axioms RH.FltInputs.Levels.flt_site_sq_le_four
#print axioms RH.FltInputs.Levels.rh_of_flt_banach
#print axioms RH.FltInputs.Levels.rh_of_flt_banach_heckeClip
#print axioms RH.FltInputs.Levels.rh_of_flt_deficit_limit
#print axioms RH.FltInputs.Levels.rh_of_flt_sites
#print axioms RH.FltInputs.Levels.rh_of_flt_sites_vitali
#print axioms RH.FltInputs.Levels.ssHeckeMatrixC_apply
#print axioms RH.FltInputs.Levels.ssHeckeMatrixC_balance
#print axioms RH.FltInputs.Levels.ssHeckeMatrixC_col_sum
#print axioms RH.FltInputs.OggShtuka.cm28Epoch_end
#print axioms RH.FltInputs.OggShtuka.cmEpoch_end
#print axioms RH.FltInputs.OggShtuka.deuringEnd_every_prime
#print axioms RH.FltInputs.OggShtuka.deuringEnd_of_flt
#print axioms RH.FltInputs.OggShtuka.deuringFrobenius_every_prime
#print axioms RH.FltInputs.OggShtuka.deuringFrobenius_of_flt
#print axioms RH.FltInputs.OggShtuka.deuringFrobenius_one_mod_four
#print axioms RH.FltInputs.OggShtuka.deuringFrobenius_three_mod_four
#print axioms RH.FltInputs.OggShtuka.deuringFrobenius_two_mod_three
#print axioms RH.FltInputs.OggShtuka.deuring_both_ways
#print axioms RH.FltInputs.OggShtuka.flux_quaternion_algClosed
#print axioms RH.FltInputs.OggShtuka.flux_quaternion_of_flt
#print axioms RH.FltInputs.OggShtuka.schwarzschild_quaternion_algClosed
#print axioms RH.FltInputs.OggShtuka.schwarzschild_quaternion_of_flt
#print axioms RH.FltInputs.ShtukaRungs.shtuka_rungs
#print axioms RH.FltInputs.ThetaLifts.theta_bound_every_level

-- each theorem's type is exactly its input
example : RHIntake.FLTInputs.ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0} :=
  RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed
example : RHIntake.FLTInputs.ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat.{0} :=
  RH.FltInputs.valuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat
example : RHIntake.FLTInputs.ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure :=
  RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
example : RHIntake.FLTInputs.AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0} :=
  RH.FltInputs.algebraicCurve_divisor_correspondence_single
example : RHIntake.FLTInputs.ModularCurve_heckeAlphaCIntegral_unconditional.{0} :=
  RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional
example : RHIntake.FLTInputs.ModularCurve_heckeBetaCIntegral_unconditional.{0} :=
  RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional
example : RHIntake.FLTInputs.ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0} :=
  RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof
example : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0} :=
  RH.FltInputs.modularCurve_ssPlaces_finite
example : RHIntake.FLTInputs.ModularCurve_ssPlaces_nonempty.{0} :=
  RH.FltInputs.modularCurve_ssPlaces_nonempty
example : RHIntake.FLTInputs.ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0} :=
  RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces
example : RHIntake.FLTInputs.ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar :=
  RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
example : RHIntake.FLTInputs.ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull :=
  RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
example : RHIntake.FLTInputs.ModularCurve_heckeOperatorsCommuteBar :=
  RH.FltInputs.modularCurve_heckeOperatorsCommuteBar
example : RHIntake.FLTInputs.ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt :=
  RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
example : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring :=
  RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
example : RHIntake.FLTInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0} :=
  RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
example : RHIntake.FLTInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0} :=
  RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
example : RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder :=
  RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
example : RHIntake.FLTInputs.ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd :=
  RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
example : RHIntake.FLTInputs.ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero :=
  RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
example : RHIntake.FLTInputs.ModularCurve_frobeniusQuadratic_JZero :=
  RH.FltInputs.modularCurve_frobeniusQuadratic_JZero
example : RHIntake.FLTInputs.ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0} :=
  RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
example : RHIntake.FLTInputs.ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC :=
  RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC

-- the door applied: its binders, with no FLT input among them
#check @RH.FltInputs.ramanujan_every_level
#check @RH.FltInputs.ihara_rh_every_level
example : RH.OggShtuka.DeuringFrobenius := RH.FltInputs.deuringFrobenius
