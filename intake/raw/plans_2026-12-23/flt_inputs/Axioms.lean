import Vendor.Whole.Dec23.FltInputs.ResidueFields
import Vendor.Whole.Dec23.FltInputs.FrobeniusPlace
import Vendor.Whole.Dec23.FltInputs.CorrespondenceSingle
import Vendor.Whole.Dec23.FltInputs.DegeneracyIntegral
import Vendor.Whole.Dec23.FltInputs.PrincipalRoof
import Vendor.Whole.Dec23.FltInputs.FromFlt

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
