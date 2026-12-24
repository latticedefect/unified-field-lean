import Vendor.Whole.Dec14.OggShtuka.OggDeuring
import Vendor.Whole.Dec15.CdData.CdInstances
import Vendor.Whole.Dec15.CdData.ClassFiniteDoors
import Vendor.Whole.Dec15.CdData.HeBridge
import Vendor.Whole.Dec23.DeuringBridge.DeuringEnd
import Vendor.Whole.Dec23.DeuringBridge.DeuringFrobenius
import Vendor.Whole.Dec24.HeckeMatchLevelOne.OggPlaces
import Vendor.Whole.Dec23.FltInputs.FromFlt
import Vendor.Whole.Dec23.FltInputs.ResidueFields
import Vendor.Whole.Dec23.FltInputs.FrobeniusPlace
import Vendor.Whole.Dec23.FltInputs.CorrespondenceSingle
import Vendor.Whole.Dec23.FltInputs.DegeneracyIntegral
import Vendor.Whole.Dec23.FltInputs.PrincipalRoof
import Vendor.Whole.Dec18.TurokCmHartnollMp.KroneckerDoors

namespace RH.FltInputs

/-- `RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves` with its 3 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves` has them, and the rest of its statement is `RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves`'s. On the proof path: the door `flipTrivial_iff_rings` with its `OggRings` node discharged. -/
theorem HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves
    {a : ℚ}
    {b : ℚ}
    (hO : RH.OggShtuka.Ogg) :
    type_of% (@RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves a b hO RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite) :=
  @RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves a b hO RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite

/-- `RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt` with its 3 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt` has them, and the rest of its statement is `RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt`'s. On the proof path: `flipTrivial_iff_rings` without its nodes `Ogg` and `OggRings`; the genus and ring readings of the shtuka at its own prime are one condition. -/
theorem HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt
    {a : ℚ}
    {b : ℚ} :
    type_of% (@RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt a b RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite) :=
  @RH.HeckeMatchLevelOne.flipTrivial_iff_rings_of_flt a b RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite

/-- `RH.HeckeMatchLevelOne.forall_j_frob_iff_forall_containsSqrtNeg` with its 3 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.HeckeMatchLevelOne.forall_j_frob_iff_forall_containsSqrtNeg` has them, and the rest of its statement is `RH.HeckeMatchLevelOne.forall_j_frob_iff_forall_containsSqrtNeg`'s. On the proof path: Deuring's Frobenius criterion enters the Ogg doors from the three Fermat statements, with no `DeuringFrobenius` hypothesis. -/
theorem HeckeMatchLevelOne.forall_j_frob_iff_forall_containsSqrtNeg
    {a : ℚ}
    {b : ℚ} :
    type_of% (@RH.HeckeMatchLevelOne.forall_j_frob_iff_forall_containsSqrtNeg a b RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite) :=
  @RH.HeckeMatchLevelOne.forall_j_frob_iff_forall_containsSqrtNeg a b RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite

/-- `RH.HeckeMatchLevelOne.oggCurves_of_oggRings` with its 3 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.HeckeMatchLevelOne.oggCurves_of_oggRings` has them, and the rest of its statement is `RH.HeckeMatchLevelOne.oggCurves_of_oggRings`'s. On the proof path: the route of `RH.HeckeMatchLevelOne.oggCurves_of_oggRings`, now with no FLT input. -/
theorem HeckeMatchLevelOne.oggCurves_of_oggRings
    (hR : RH.OggShtuka.OggRings) :
    type_of% (@RH.HeckeMatchLevelOne.oggCurves_of_oggRings hR RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite) :=
  @RH.HeckeMatchLevelOne.oggCurves_of_oggRings hR RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite

/-- `RH.HeckeMatchLevelOne.oggRings_of_curves` with its 3 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.HeckeMatchLevelOne.oggRings_of_curves` has them, and the rest of its statement is `RH.HeckeMatchLevelOne.oggRings_of_curves`'s. On the proof path: the rings' reading of the shtuka's flip is the curves' reading, with no `DeuringFrobenius` node. -/
theorem HeckeMatchLevelOne.oggRings_of_curves
    (hC : RH.OggShtuka.OggCurves) :
    type_of% (@RH.HeckeMatchLevelOne.oggRings_of_curves hC RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite) :=
  @RH.HeckeMatchLevelOne.oggRings_of_curves hC RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite

/-- `RH.OggShtuka.containsSqrtNeg_of_monster` with its 1 FLT input supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.OggShtuka.containsSqrtNeg_of_monster` has them, and the rest of its statement is `RH.OggShtuka.containsSqrtNeg_of_monster`'s. On the proof path: the route of `RH.OggShtuka.containsSqrtNeg_of_monster`, now with no FLT input. -/
theorem OggShtuka.containsSqrtNeg_of_monster
    {p : ℕ}
    [i_2 : Fact (Nat.Prime p)]
    {a : ℚ}
    {b : ℚ}
    (hC : RH.OggShtuka.OggCurves)
    (hF : RH.OggShtuka.DeuringFrobenius) :
    type_of% (@RH.OggShtuka.containsSqrtNeg_of_monster p i_2 a b hC hF RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder) :=
  @RH.OggShtuka.containsSqrtNeg_of_monster p i_2 a b hC hF RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-- `RH.OggShtuka.deuringFrobenius_two` with its 3 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.OggShtuka.deuringFrobenius_two` has them, and the rest of its statement is `RH.OggShtuka.deuringFrobenius_two`'s. On the proof path: the route of `RH.OggShtuka.deuringFrobenius_two`, now with no FLT input. -/
theorem OggShtuka.deuringFrobenius_two
    {κ : Type}
    [i_2 : Field κ]
    [i_3 : IsAlgClosed κ]
    [i_4 : DecidableEq κ] :
    type_of% (@RH.OggShtuka.deuringFrobenius_two κ i_2 i_3 i_4 RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite) :=
  @RH.OggShtuka.deuringFrobenius_two κ i_2 i_3 i_4 RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite

/-- `RH.OggShtuka.j_frob_of_sqrtNeg` with its 3 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.OggShtuka.j_frob_of_sqrtNeg` has them, and the rest of its statement is `RH.OggShtuka.j_frob_of_sqrtNeg`'s. On the proof path: it is the converse half of `DeuringFrobenius`, used by `monster_of_containsSqrtNeg`. -/
theorem OggShtuka.j_frob_of_sqrtNeg
    {κ : Type}
    [i_2 : Field κ]
    [i_3 : IsAlgClosed κ]
    [i_4 : DecidableEq κ]
    {p : ℕ}
    [i_6 : Fact (Nat.Prime p)]
    [i_7 : CharP κ p] :
    type_of% (@RH.OggShtuka.j_frob_of_sqrtNeg κ i_2 i_3 i_4 p i_6 i_7 RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite) :=
  @RH.OggShtuka.j_frob_of_sqrtNeg κ i_2 i_3 i_4 p i_6 i_7 RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite

/-- `RH.OggShtuka.oggRings_of_deuring` with its 1 FLT input supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.OggShtuka.oggRings_of_deuring` has them, and the rest of its statement is `RH.OggShtuka.oggRings_of_deuring`'s. On the proof path: the rings' reading of the shtuka's flip is the curves' reading, through Deuring. -/
theorem OggShtuka.oggRings_of_deuring
    (hC : RH.OggShtuka.OggCurves)
    (hF : RH.OggShtuka.DeuringFrobenius) :
    type_of% (@RH.OggShtuka.oggRings_of_deuring hC hF RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder) :=
  @RH.OggShtuka.oggRings_of_deuring hC hF RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-- `RH.OggShtuka.oggRings_of_flt` with its 3 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.OggShtuka.oggRings_of_flt` has them, and the rest of its statement is `RH.OggShtuka.oggRings_of_flt`'s. On the proof path: the shtuka's flip read in the rings needs only `OggCurves`, `DeuringFrobenius` and the Fermat tree's statements. -/
theorem OggShtuka.oggRings_of_flt
    (hC : RH.OggShtuka.OggCurves)
    (hF : RH.OggShtuka.DeuringFrobenius) :
    type_of% (@RH.OggShtuka.oggRings_of_flt hC hF RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite) :=
  @RH.OggShtuka.oggRings_of_flt hC hF RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite

/-- `RH.OggShtuka.sqrtNeg_two` with its 3 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.OggShtuka.sqrtNeg_two` has them, and the rest of its statement is `RH.OggShtuka.sqrtNeg_two`'s. On the proof path: the forward half of `DeuringFrobenius` at `2`. -/
theorem OggShtuka.sqrtNeg_two
    {κ : Type}
    [i_2 : Field κ]
    [i_3 : IsAlgClosed κ]
    [i_4 : DecidableEq κ] :
    type_of% (@RH.OggShtuka.sqrtNeg_two κ i_2 i_3 i_4 RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite) :=
  @RH.OggShtuka.sqrtNeg_two κ i_2 i_3 i_4 RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.modularCurve_ssPlaces_finite

/-- `RH.CdData.cd_ss_shtuka_ramanujan_of_deuring` with its 21 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.CdData.cd_ss_shtuka_ramanujan_of_deuring` has them, and the rest of its statement is `RH.CdData.cd_ss_shtuka_ramanujan_of_deuring`'s. On the proof path: the route of `RH.CdData.cd_ss_shtuka_ramanujan_of_deuring`, now with no FLT input. -/
theorem CdData.cd_ss_shtuka_ramanujan_of_deuring
    (q' : ℕ)
    [i_21 : Fact (Nat.Prime q')]
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime q')
    [i_24 : IsAlgClosed (IsLocalRing.ResidueField ↥A)]
    [i_25 : DecidableEq (IsLocalRing.ResidueField ↥A)]
    [i_26 : CharP (IsLocalRing.ResidueField ↥A) q']
    [i_27 : Algebra (ZMod q') (IsLocalRing.ResidueField ↥A)]
    [i_28 : Algebra.IsAlgebraic (ZMod q') (IsLocalRing.ResidueField ↥A)]
    (a : ℚ)
    (b : ℚ)
    (hdef : QuaternionAlgebra.IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ (QuaternionAlgebra ℚ a 0 b))
    (hΛ₁ : QuaternionAlgebra.IsMaximalOrder Λ₁)
    [i_34 : Fintype ↑(ModularCurve.ssPlaces q' 1 (IsLocalRing.ResidueField ↥A))]
    [i_35 : Fintype (QuaternionAlgebra.ClassSet Λ₁.finiteIdeleStabilizer)] :
    type_of% (@RH.CdData.cd_ss_shtuka_ramanujan_of_deuring RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC RH.FltInputs.modularCurve_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_frobeniusQuadratic_JZero RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed RH.KroneckerVanishing.modularCurve_kroneckerCongruence RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional RH.FltInputs.algebraicCurve_divisor_correspondence_single RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof q' i_21 A hA i_24 i_25 i_26 i_27 i_28 a b hdef Λ₁ hΛ₁ i_34 i_35 RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder) :=
  @RH.CdData.cd_ss_shtuka_ramanujan_of_deuring RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC RH.FltInputs.modularCurve_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_frobeniusQuadratic_JZero RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed RH.KroneckerVanishing.modularCurve_kroneckerCongruence RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional RH.FltInputs.algebraicCurve_divisor_correspondence_single RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof q' i_21 A hA i_24 i_25 i_26 i_27 i_28 a b hdef Λ₁ hΛ₁ i_34 i_35 RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-- `RH.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite` with its 21 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite` has them, and the rest of its statement is `RH.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite`'s. On the proof path: the route of `RH.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite`, now with no FLT input. -/
theorem CdData.cd_ss_shtuka_ramanujan_of_deuring_definite
    (q' : ℕ)
    [i_21 : Fact (Nat.Prime q')]
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime q')
    [i_24 : IsAlgClosed (IsLocalRing.ResidueField ↥A)]
    [i_25 : DecidableEq (IsLocalRing.ResidueField ↥A)]
    [i_26 : CharP (IsLocalRing.ResidueField ↥A) q']
    [i_27 : Algebra (ZMod q') (IsLocalRing.ResidueField ↥A)]
    [i_28 : Algebra.IsAlgebraic (ZMod q') (IsLocalRing.ResidueField ↥A)]
    (a : ℚ)
    (b : ℚ)
    (hdef : QuaternionAlgebra.IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ (QuaternionAlgebra ℚ a 0 b))
    (hΛ₁ : QuaternionAlgebra.IsMaximalOrder Λ₁)
    [i_34 : Fintype ↑(ModularCurve.ssPlaces q' 1 (IsLocalRing.ResidueField ↥A))] :
    type_of% (@RH.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC RH.FltInputs.modularCurve_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_frobeniusQuadratic_JZero RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed RH.KroneckerVanishing.modularCurve_kroneckerCongruence RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional RH.FltInputs.algebraicCurve_divisor_correspondence_single RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof q' i_21 A hA i_24 i_25 i_26 i_27 i_28 a b hdef Λ₁ hΛ₁ i_34 RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder) :=
  @RH.CdData.cd_ss_shtuka_ramanujan_of_deuring_definite RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC RH.FltInputs.modularCurve_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_frobeniusQuadratic_JZero RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed RH.KroneckerVanishing.modularCurve_kroneckerCongruence RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional RH.FltInputs.algebraicCurve_divisor_correspondence_single RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof q' i_21 A hA i_24 i_25 i_26 i_27 i_28 a b hdef Λ₁ hΛ₁ i_34 RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring RH.FltInputs.weierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-- `RH.CdData.cd_ss_shtuka_ramanujan_of_matching` with its 20 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.CdData.cd_ss_shtuka_ramanujan_of_matching` has them, and the rest of its statement is `RH.CdData.cd_ss_shtuka_ramanujan_of_matching`'s. On the proof path: the route of `RH.CdData.cd_ss_shtuka_ramanujan_of_matching`, now with no FLT input. -/
theorem CdData.cd_ss_shtuka_ramanujan_of_matching
    (q' : ℕ)
    [i_21 : Fact (Nat.Prime q')]
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime q')
    [i_24 : IsAlgClosed (IsLocalRing.ResidueField ↥A)]
    [i_25 : DecidableEq (IsLocalRing.ResidueField ↥A)]
    [i_26 : CharP (IsLocalRing.ResidueField ↥A) q']
    [i_27 : Algebra (ZMod q') (IsLocalRing.ResidueField ↥A)]
    [i_28 : Algebra.IsAlgebraic (ZMod q') (IsLocalRing.ResidueField ↥A)]
    (X₁ : WeierstrassCurve (IsLocalRing.ResidueField ↥A))
    [i_30 : X₁.IsElliptic]
    (hss : ∀ (P : X₁.toAffine.Point), q' • P = 0 → P = 0)
    (a : ℚ)
    (b : ℚ)
    (hdef : QuaternionAlgebra.IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ (QuaternionAlgebra ℚ a 0 b))
    (hΛ₁ : QuaternionAlgebra.IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring (IsLocalRing.ResidueField ↥A) X₁) →+* QuaternionAlgebra ℚ a 0 b)
    (hθ₁ : Function.Injective ⇑θ₁)
    (hθ₁Λ : Set.range ⇑θ₁ = ↑Λ₁)
    [i_40 : Fintype ↑(ModularCurve.ssPlaces q' 1 (IsLocalRing.ResidueField ↥A))]
    [i_41 : Fintype (QuaternionAlgebra.ClassSet Λ₁.finiteIdeleStabilizer)] :
    type_of% (@RH.CdData.cd_ss_shtuka_ramanujan_of_matching RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC RH.FltInputs.modularCurve_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_frobeniusQuadratic_JZero RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed RH.KroneckerVanishing.modularCurve_kroneckerCongruence RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional RH.FltInputs.algebraicCurve_divisor_correspondence_single RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof q' i_21 A hA i_24 i_25 i_26 i_27 i_28 X₁ i_30 hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ i_40 i_41 RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring) :=
  @RH.CdData.cd_ss_shtuka_ramanujan_of_matching RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC RH.FltInputs.modularCurve_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_frobeniusQuadratic_JZero RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed RH.KroneckerVanishing.modularCurve_kroneckerCongruence RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional RH.FltInputs.algebraicCurve_divisor_correspondence_single RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof q' i_21 A hA i_24 i_25 i_26 i_27 i_28 X₁ i_30 hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ i_40 i_41 RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring

/-- `RH.CdData.cd_ss_shtuka_ramanujan_of_matching_definite` with its 20 FLT inputs supplied by the theorems of `RH.FltInputs`, so it has no FLT hypothesis: its hypotheses before the last input are restated as `RH.CdData.cd_ss_shtuka_ramanujan_of_matching_definite` has them, and the rest of its statement is `RH.CdData.cd_ss_shtuka_ramanujan_of_matching_definite`'s. On the proof path: the route of `RH.CdData.cd_ss_shtuka_ramanujan_of_matching_definite`, now with no FLT input. -/
theorem CdData.cd_ss_shtuka_ramanujan_of_matching_definite
    (q' : ℕ)
    [i_21 : Fact (Nat.Prime q')]
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime q')
    [i_24 : IsAlgClosed (IsLocalRing.ResidueField ↥A)]
    [i_25 : DecidableEq (IsLocalRing.ResidueField ↥A)]
    [i_26 : CharP (IsLocalRing.ResidueField ↥A) q']
    [i_27 : Algebra (ZMod q') (IsLocalRing.ResidueField ↥A)]
    [i_28 : Algebra.IsAlgebraic (ZMod q') (IsLocalRing.ResidueField ↥A)]
    (X₁ : WeierstrassCurve (IsLocalRing.ResidueField ↥A))
    [i_30 : X₁.IsElliptic]
    (hss : ∀ (P : X₁.toAffine.Point), q' • P = 0 → P = 0)
    (a : ℚ)
    (b : ℚ)
    (hdef : QuaternionAlgebra.IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ (QuaternionAlgebra ℚ a 0 b))
    (hΛ₁ : QuaternionAlgebra.IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring (IsLocalRing.ResidueField ↥A) X₁) →+* QuaternionAlgebra ℚ a 0 b)
    (hθ₁ : Function.Injective ⇑θ₁)
    (hθ₁Λ : Set.range ⇑θ₁ = ↑Λ₁)
    [i_40 : Fintype ↑(ModularCurve.ssPlaces q' 1 (IsLocalRing.ResidueField ↥A))] :
    type_of% (@RH.CdData.cd_ss_shtuka_ramanujan_of_matching_definite RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC RH.FltInputs.modularCurve_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_frobeniusQuadratic_JZero RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed RH.KroneckerVanishing.modularCurve_kroneckerCongruence RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional RH.FltInputs.algebraicCurve_divisor_correspondence_single RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof q' i_21 A hA i_24 i_25 i_26 i_27 i_28 X₁ i_30 hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ i_40 RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring) :=
  @RH.CdData.cd_ss_shtuka_ramanujan_of_matching_definite RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC RH.FltInputs.modularCurve_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_frobeniusQuadratic_JZero RH.FltInputs.modularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar RH.FltInputs.modularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt RH.FltInputs.modularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt RH.FltInputs.modularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero RH.FltInputs.modularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd RH.FltInputs.modularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull RH.FltInputs.valuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed RH.KroneckerVanishing.modularCurve_kroneckerCongruence RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional RH.FltInputs.algebraicCurve_divisor_correspondence_single RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime RH.FltInputs.modularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime RH.FltInputs.modularCurve_one_le_placeWidthChar_of_mem_ssPlaces RH.FltInputs.modularCurve_hasPrincipalDivisors_charLDegeneracyRoof q' i_21 A hA i_24 i_25 i_26 i_27 i_28 X₁ i_30 hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ i_40 RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring

end RH.FltInputs
