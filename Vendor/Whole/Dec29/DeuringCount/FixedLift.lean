import Vendor.Whole.Dec29.DeuringCount.FixedLevelTwo
import Vendor.FLT.P2M.Sol.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul

/-!
# FLT's Deuring lifting at one fixed place

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

FLT's Deuring lifting theorem
(`WeierstrassCurve.exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul`)
lifts `(W, β₀)` over `k = k̄` of characteristic `p` to `(E', β')` over a valuation ring `B ⊂ Ω`, with `B` existential.
Its `B` is the place of `WittVector.exists_valuationSubring_residueField_equiv_of_isAlgebraic p k Ω`, which does not
see `W`. Here the place is an argument:

* **`exists_marked_lift_at`**, **`main_at`**: FLT's `exists_marked_lift` and `DeuringLocal.main` with `(B, φ)` given
  (`B ⊃ W(k)` dominating `W(k)`, `φ(a₀) = res(a)`), when `2 ≠ 0` in `k`. The proofs are FLT's, except the `obtain`s
  of the place and FLT's private `ReduceSurjectiveAux.isElliptic`, restated as `reduce_isElliptic`.

With `RH.DeuringCount.exists_fixedPlace` (`FixedTwoTorsion.lean`) one place serves every curve over `k`, so two lifts
can be compared at the same reduction map. The options are the FLT file's own (`maxHeartbeats 6400000`,
`synthInstance.maxHeartbeats 400000`, `backward.isDefEq.respectTransparency.types false`, its attribute lines).
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul
attribute [-instance] WeierstrassCurve.instIsEllipticBaseChange WeierstrassCurve.Univ.Affine.instAddGroupPointFieldBaseChangeMvPolynomialCoeffIntCurve WeierstrassCurve.Univ.instIsEllipticFieldPointedCurve WeierstrassCurve.Univ.instCommRingPoly AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation WeierstrassCurve.Affine.CoordinateRing.moduleFinite WeierstrassCurve.Affine.instDecidableEqFunctionField WeierstrassCurve.Affine.CoordinateRing.isIntegral WeierstrassCurve.Affine.instIsScalarTowerPolynomialRatFuncFunctionField_vendor WeierstrassCurve.Affine.instAlgebraRatFuncFunctionField_vendor WeierstrassCurve.Affine.instIsScalarTowerRatFuncFunctionField_vendor -- PORT: anonymous instance names follow the module root (Definitions -> Vendor)
attribute [-instance] AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue ModularCurve.PhiGen.instNeZeroPhiGenCosetA
attribute [-simp] compl₂EDSAux_neg_two compl₂EDSAux_zero WeierstrassCurve.ωe_zero WeierstrassCurve.Univ.pointedCurve_a₁ WeierstrassCurve.Univ.polyToField_polynomial WeierstrassCurve.Coeff.A₁.sizeOf_spec compl₂EDS_zero compl₂EDS_one WeierstrassCurve.Univ.Affine.smulY_zero Param.C.sizeOf_spec EllSequence.redInvarDenom_zero compl₂EDSAux_two compl₂EDSAux_neg_one compl₂EDSAux_one WeierstrassCurve.Coeff.A₆.sizeOf_spec WeierstrassCurve.ψc_neg WeierstrassCurve.Univ.Affine.smulY_one WeierstrassCurve.Univ.Affine.smulX_one WeierstrassCurve.Coeff.A₂.sizeOf_spec WeierstrassCurve.Univ.pointedCurve_a₄ compl₂EDS_neg WeierstrassCurve.Univ.pointedCurve_a₃ EllSequence.redInvarDenom_two WeierstrassCurve.Univ.pointedCurve_a₆ Param.D.sizeOf_spec WeierstrassCurve.ωe_one WeierstrassCurve.Univ.Affine.smulX_zero WeierstrassCurve.Coeff.A₃.sizeOf_spec EllSequence.redInvarDenom_one WeierstrassCurve.Coeff.A₄.sizeOf_spec WeierstrassCurve.Univ.pointedCurve_a₂ Param.B.sizeOf_spec compl₂EDS_two WeierstrassCurve.Universal.halveX_zero WeierstrassCurve.Universal.specialize_X_one WeierstrassCurve.Universal.coeff_halve WeierstrassCurve.Universal.specialize_X_two WeierstrassCurve.Universal.halveCoeff_zero WeierstrassCurve.Universal.specialize_X_four WeierstrassCurve.Universal.coeff_halveX
attribute [-simp] WeierstrassCurve.Universal.specialize_X_three WeierstrassCurve.Universal.specialize_X_zero AddMonoid.End.DualEndData.symm_trace AddMonoid.End.dualEndData_intCast_norm AddMonoid.End.DualEndData.ofCharPoly_norm AddMonoid.End.DualEndData.mk.sizeOf_spec AddMonoid.End.DualEndData.mk.injEq AddMonoid.End.DualEndData.ofCharPoly_dual AddMonoid.End.dualEndData_intCast_dual AddMonoid.End.DualEndData.intLinComb_norm AddMonoid.End.DualEndData.ofCharPoly_trace AddMonoid.End.DualEndData.intLinComb_dual AddMonoid.End.DualEndData.symm_dual AddMonoid.End.DualEndData.intLinComb_trace AddMonoid.End.dualEndData_intCast_trace AddMonoid.End.DualEndData.symm_norm WeierstrassCurve.Affine.IsogenyEndDatum.mk.injEq WeierstrassCurve.Affine.IsogenyHomDatum.mk.sizeOf_spec WeierstrassCurve.Affine.IsogenyHomDatum.mk.injEq WeierstrassCurve.Affine.IsogenyEndDatum.mk.sizeOf_spec AlgebraicCurve.Pic0.coe_pushforwardAlongDegZero WeierstrassCurve.Affine.pointMapOfPushforward_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap
attribute [-simp] AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul WeierstrassCurve.Affine.pointClass_zero WeierstrassCurve.Affine.pic0ToPoint_pointClass WeierstrassCurve.Affine.deg_placeOfPoint WeierstrassCurve.Affine.coe_pointDivisor WeierstrassCurve.Affine.pointEquivPlace_symm_placeOfPoint WeierstrassCurve.Affine.pointEquivPlace_apply WeierstrassCurve.Affine.genusOnePic0Equiv_symm_apply WeierstrassCurve.Affine.pointDivisor_zero WeierstrassCurve.Affine.pic0ToPoint_mk WeierstrassCurve.Affine.divisorSum_single WeierstrassCurve.Affine.genusOnePic0Equiv_apply AlgebraicCurve.Place.placeOfPrime_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint WeierstrassCurve.Affine.pointHom_mk_C_C WeierstrassCurve.Affine.Point.yc_some WeierstrassCurve.Affine.Point.xc_some WeierstrassCurve.Affine.pointPull_algebraMap WeierstrassCurve.Affine.pointHom_mk_C_X WeierstrassCurve.Affine.pointHom_mk_Y WeierstrassCurve.Affine.placeOf_asIdeal WeierstrassCurve.Affine.ratFuncToFunctionField_algebraMap AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jqNModC_one ModularCurve.reduceModBivar_C_X ModularCurve.laurentMap_coeff
attribute [-simp] ModularCurve.reduceModBivar_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jqNMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd WeierstrassCurve.vcInvEmbedding_apply WeierstrassCurve.map_veluU WeierstrassCurve.map_veluT WeierstrassCurve.map_veluW WeierstrassCurve.map_veluGy WeierstrassCurve.map_veluGx WeierstrassCurve.map_veluWSum_singleton WeierstrassCurve.map_veluTSum_singleton WeierstrassCurve.veluPointMap3_zero WeierstrassCurve.kernelPolynomial_singleton WeierstrassCurve.kernelPolynomial_empty WeierstrassCurve.kohelW_one Polynomial.rootESymm_zero_right WeierstrassCurve.kohelQuotient_a₂ WeierstrassCurve.kohelQuotient_a₃ WeierstrassCurve.kohelT_one WeierstrassCurve.kohelQuotient_one WeierstrassCurve.kohelQuotient_a₁ Polynomial.rootESymm_one WeierstrassCurve.veluQuotientOfSums_a₂ WeierstrassCurve.veluQuotientOfSums_a₁ WeierstrassCurve.veluQuotientOfSums_a₃ WeierstrassCurve.legendreVariableChange_s WeierstrassCurve.legendreVariableChange_t WeierstrassCurve.legendreVariableChange_r WeierstrassCurve.legendreVariableChange_u ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularCurve.evalAtJqN_X
attribute [-simp] ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL PeriodPair.weierstrassCurve_a₆ PeriodPair.weierstrassCurve_a₃ PeriodPair.weierstrassCurve_a₁ PeriodPair.ofTau_ω₂ PeriodPair.scale_ω₂ PeriodPair.ofTau_ω₁ PeriodPair.toPoint_zero PeriodPair.toPoint_of_mem PeriodPair.weierstrassCurve_a₂ PeriodPair.ofTau_lattice PeriodPair.scale_ω₁ PeriodPair.weierstrassCurve_a₄ WeierstrassCurve.deuringVariableChange_s WeierstrassCurve.deuringVariableChange_t WeierstrassCurve.deuringCurve_a₄ WeierstrassCurve.deuringCurve_a₂ WeierstrassCurve.deuringCurve_a₆ WeierstrassCurve.deuringCurve_a₁ WeierstrassCurve.deuringVariableChange_u WeierstrassCurve.deuringCurve_a₃ WeierstrassCurve.deuringVariableChange_r

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000

p2m_open "WeierstrassCurve P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve Polynomial"
open scoped Polynomial.Bivariate

namespace WeierstrassCurve
namespace DeuringLocal
p2m_open "WeierstrassCurve"

open IsLocalRing DeuringTransport

/-- FLT's private `ReduceSurjectiveAux.isElliptic`, restated. -/
theorem reduce_isElliptic {L : Type*} [Field L] {A : ValuationSubring L} {W : WeierstrassCurve A}
    (hΔ : (W.map (IsLocalRing.residue A)).Δ ≠ 0) : (W.map A.subtype).IsElliptic := by
  have hu : IsUnit W.Δ := (map_residue_Δ_ne_zero_iff W).mp hΔ
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
  exact hu.map A.subtype

open scoped Classical in

/-- **FLT's marked lift at the given place `(B, φ)`**, when `2 ≠ 0` in `k` (FLT's `exists_marked_lift`, level-two
branch). -/
theorem exists_marked_lift_at
    (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [DecidableEq k]
    (h2 : (2 : k) ≠ 0) (W : WeierstrassCurve k) [W.IsElliptic] (n : ℕ) (hm : ((2 * n + 1 : ℕ) : k) ≠ 0)
    (hsq : ¬ IsSquare (2 * n + 1)) (Q₀ : W.toAffine.Point) (hQ₀ : addOrderOf Q₀ = 2 * n + 1)
    (γ₀ : WeierstrassCurve.VariableChange k)
    (hγ₀ : γ₀ • W = W.veluQuotient (W.oddOrderSummingSet Q₀ n))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra (FractionRing (WittVector p k)) Ω]
    [Algebra.IsAlgebraic (FractionRing (WittVector p k)) Ω]
    (B : ValuationSubring Ω) (hV : ∀ a : WittVector p k, RH.DeuringCount.wittToΩ p k Ω a ∈ B)
    (φ : k ≃+* IsLocalRing.ResidueField B)
    (hdom : ∀ a ∈ IsLocalRing.maximalIdeal (WittVector p k), RH.DeuringCount.wittToΩ p k Ω a ∈ B.nonunits)
    (hφ : ∀ a : WittVector p k,
      φ (a.coeff 0) = IsLocalRing.residue B ⟨RH.DeuringCount.wittToΩ p k Ω a, hV a⟩) :
    ∃ ℓ : ℕ, (ℓ = 2 ∨ ℓ = 3) ∧ (ℓ : k) ≠ 0 ∧
      ∃ (E' : WeierstrassCurve B)
      (_ : E'.IsElliptic) (hΔ' : (E'.map (IsLocalRing.residue B)).Δ ≠ 0)
      (v' : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField B))
      (hv' : v' • E'.map (IsLocalRing.residue B) = W.map φ.toRingHom)
      (Q' : (E'.map B.subtype).toAffine.Point) (_ : addOrderOf Q' = 2 * n + 1)
      (_ : WeierstrassCurve.ratPointHom φ.toRingHom Q₀ =
        (WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hv').symm
          (WeierstrassCurve.reduceHom hΔ' Q'))
      (γ : WeierstrassCurve.VariableChange Ω)
      (hγ : γ • E'.map B.subtype =
        (E'.map B.subtype).veluQuotient ((E'.map B.subtype).oddOrderSummingSet Q' n)),
      ∀ (x' y' : Ω) (h' : (E'.map B.subtype).toAffine.Nonsingular x' y')
        (x y : k) (h : W.toAffine.Nonsingular x y),
        (ℓ : ℤ) • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point)
          ∈ AddSubgroup.zmultiples Q₀ →
        (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) ∉ AddSubgroup.zmultiples Q₀ →
        (ℓ : ℤ) • (WeierstrassCurve.Affine.Point.some x' y' h' : (E'.map B.subtype).toAffine.Point)
          ∈ AddSubgroup.zmultiples Q' →
        WeierstrassCurve.ratPointHom φ.toRingHom (.some x y h) =
          (WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hv').symm
            (WeierstrassCurve.reduceHom hΔ' (.some x' y' h')) →
        ∃ (h'' : ((E'.map B.subtype).veluQuotient
              ((E'.map B.subtype).oddOrderSummingSet Q' n)).toAffine.Nonsingular
              ((E'.map B.subtype).veluX ((E'.map B.subtype).oddOrderSummingSet Q' n) x')
              ((E'.map B.subtype).veluY ((E'.map B.subtype).oddOrderSummingSet Q' n) x' y'))
          (h₀'' : (W.veluQuotient (W.oddOrderSummingSet Q₀ n)).toAffine.Nonsingular
              (W.veluX (W.oddOrderSummingSet Q₀ n) x) (W.veluY (W.oddOrderSummingSet Q₀ n) x y)),
          WeierstrassCurve.ratPointHom φ.toRingHom
              (WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hγ₀ (.some _ _ h₀'')) =
            (WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hv').symm
              (WeierstrassCurve.reduceHom hΔ'
                (WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hγ (.some _ _ h''))) := by
  classical
  obtain ⟨E', hE', hΔ', v', hv', Q', hQ', hQ'red, γ, hγ, H⟩ :=
    P2MW.S_WeierstrassCurve_exists_valuationSubring_lift_variableChange_veluQuotient_reduceHom_eq_of_two_smul_mem_zmultiples.WeierstrassCurve.DeuringLevelTwo.main_at
      p h2 W n hm hsq Q₀ hQ₀ γ₀ hγ₀ Ω B hV φ hdom hφ
  refine ⟨2, Or.inl rfl, h2, E', hE', hΔ', v', hv', Q', hQ', hQ'red, γ, hγ, ?_⟩
  intro x' y' h' x y h hx1 hx2 hx3 hred
  exact H x' y' h' x y h (by simpa using hx1) hx2 (by simpa using hx3) hred


open scoped Classical in
/-- **FLT's Deuring lifting at the given place `(B, φ)`** (FLT's `DeuringLocal.main`, with the place given and
`2 ≠ 0` in `k`). -/
theorem main_at (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    [DecidableEq k] (h2 : (2 : k) ≠ 0) (W : WeierstrassCurve k) [W.IsElliptic]
    {β₀ : W.toAffine.Point →+ W.toAffine.Point} (hβ₀ : β₀ ∈ WeierstrassCurve.rationalHomSet k W W)
    (s : ℤ) (m : ℕ) (hchar : β₀.comp β₀ + (m : ℤ) • AddMonoidHom.id _ = s • β₀)
    (hirr : ∀ x : ℤ, x ^ 2 - s * x + m ≠ 0)
    (hprim : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ s → ¬ (ℓ : ℤ) ^ 2 ∣ (m : ℤ)) (hm : (m : k) ≠ 0)
    (hodd : Odd m) (hsq : ¬ IsSquare m) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra (FractionRing (WittVector p k)) Ω] [Algebra.IsAlgebraic (FractionRing (WittVector p k)) Ω]
    (B : ValuationSubring Ω) (hV : ∀ a : WittVector p k, RH.DeuringCount.wittToΩ p k Ω a ∈ B)
    (φ : k ≃+* IsLocalRing.ResidueField B)
    (hdom : ∀ a ∈ IsLocalRing.maximalIdeal (WittVector p k), RH.DeuringCount.wittToΩ p k Ω a ∈ B.nonunits)
    (hφ : ∀ a : WittVector p k,
      φ (a.coeff 0) = IsLocalRing.residue B ⟨RH.DeuringCount.wittToΩ p k Ω a, hV a⟩) :
    ∃ (E' : WeierstrassCurve B)
      (_ : E'.IsElliptic) (hΔ' : (E'.map (IsLocalRing.residue B)).Δ ≠ 0)
      (_ : IsAlgebraic ℚ (E'.map B.subtype).j)
      (v' : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField B))
      (hv' : v' • E'.map (IsLocalRing.residue B) = W.map φ.toRingHom),
      ∃ β' ∈ WeierstrassCurve.rationalHomSet Ω (E'.map B.subtype) (E'.map B.subtype),
        ∀ (Q : (E'.map B.subtype).toAffine.Point) (P₀ : W.toAffine.Point),
          WeierstrassCurve.ratPointHom φ.toRingHom P₀ =
            (WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hv').symm
              (WeierstrassCurve.reduceHom hΔ' Q) →
          WeierstrassCurve.ratPointHom φ.toRingHom (β₀ P₀) =
            (WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hv').symm
              (WeierstrassCurve.reduceHom hΔ' (β' Q)) := by
  classical

  obtain ⟨n, hn⟩ := hodd
  have hmn : m = 2 * n + 1 := hn
  have hn0 : m ≠ 0 := by omega
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hn0
  have hmk : ((2 * n + 1 : ℕ) : k) ≠ 0 := by rw [← hmn]; exact hm
  have hsq' : ¬ IsSquare (2 * n + 1) := by rw [← hmn]; exact hsq

  obtain ⟨hcyc, hcardβ⟩ :=
    W.isAddCyclic_ker_and_card_ker_eq_of_comp_self_add_smul_eq_smul hβ₀ s m hchar hm hirr hprim
  haveI hfinβ : Finite β₀.ker := Nat.finite_of_card_ne_zero (by rw [hcardβ]; exact hn0)
  obtain ⟨⟨Q₀, hQ₀ker⟩, hg⟩ := hcyc.exists_generator
  have hordg : addOrderOf (⟨Q₀, hQ₀ker⟩ : β₀.ker) = m :=
    (addOrderOf_eq_card_of_forall_mem_zmultiples hg).trans hcardβ
  have hordQ₀ : addOrderOf Q₀ = m := by
    rw [← hordg]
    exact (AddSubgroup.addOrderOf_mk (H := β₀.ker) Q₀ hQ₀ker).symm
  have hkerβ : β₀.ker = AddSubgroup.zmultiples Q₀ := by
    apply le_antisymm
    · intro P hP
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨P, hP⟩)
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨j, ?_⟩
      have := congrArg Subtype.val hj
      simpa using this
    · exact AddSubgroup.zmultiples_le.mpr hQ₀ker
  have hQ₀ : addOrderOf Q₀ = 2 * n + 1 := hordQ₀.trans hmn
  have hQ₀β : β₀ Q₀ = 0 := (AddMonoidHom.mem_ker).mp hQ₀ker

  obtain ⟨φb, hφbker, hφb⟩ :=
    W.exists_veluPointHom_oddOrderSummingSet_of_addOrderOf_eq_two_mul_add_one n hmk Q₀ hQ₀
  have hchar' : β₀.comp β₀ + ((2 * n + 1 : ℕ) : ℤ) • AddMonoidHom.id _ = s • β₀ := by rw [← hmn]; exact hchar
  have hirr' : ∀ x : ℤ, x ^ 2 - s * x + (2 * n + 1 : ℕ) ≠ 0 := by rw [← hmn]; exact hirr
  have hprim' : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ s → ¬ (ℓ : ℤ) ^ 2 ∣ ((2 * n + 1 : ℕ) : ℤ) := by
    rw [← hmn]; exact hprim
  obtain ⟨γ₀, hγ₀, hβ₀fac⟩ :=
    W.exists_variableChange_smul_eq_veluQuotient_forall_apply_eq_of_comp_self_add_smul_eq_smul
      hβ₀ s n hchar' hirr' hprim' hmk Q₀ hQ₀ hQ₀β φb hφbker hφb

  obtain ⟨ℓ, hℓ23, hℓk, E', hE', hΔ', v', hv', Q', hQ', hQ'red, γ, hγ, HMS⟩ :=
    exists_marked_lift_at p h2 W n hmk hsq' Q₀ hQ₀ γ₀ hγ₀ Ω B hV φ hdom hφ

  haveI : E'.IsElliptic := hE'
  haveI hBhens : HenselianLocalRing B := ValuationSubring.henselianLocalRing_of_isAlgClosed B
  haveI hκac : IsAlgClosed (IsLocalRing.ResidueField B) := ValuationSubring.isAlgClosed_residueField B
  haveI hEΩ : (E'.map B.subtype).IsElliptic :=
    reduce_isElliptic hΔ'
  have hmκ : (m : IsLocalRing.ResidueField B) ≠ 0 := by
    rw [← map_natCast φ.toRingHom m]; exact (map_ne_zero φ.toRingHom).mpr hm
  have hℓκ : (ℓ : IsLocalRing.ResidueField B) ≠ 0 := by
    rw [← map_natCast φ.toRingHom ℓ]; exact (map_ne_zero φ.toRingHom).mpr hℓk
  have hmΩ : ((2 * n + 1 : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmΩ' : (m : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hn0

  let e₁ : (W.map φ.toRingHom).toAffine.Point ≃+ (E'.map (IsLocalRing.residue B)).toAffine.Point :=
    vcAddEquiv hv'
  let Tr : W.toAffine.Point ≃+ (E'.map (IsLocalRing.residue B)).toAffine.Point :=
    (mapEquiv φ W).trans e₁
  let βt : (E'.map (IsLocalRing.residue B)).toAffine.Point →+
      (E'.map (IsLocalRing.residue B)).toAffine.Point := conj Tr β₀
  have hβt_apply : ∀ P, βt (Tr P) = Tr (β₀ P) := fun P => conj_apply_apply Tr β₀ P
  have hβtrat : βt ∈ rationalHomSet (IsLocalRing.ResidueField B) (E'.map (IsLocalRing.residue B))
      (E'.map (IsLocalRing.residue B)) := by
    have h1 := conj_mapEquiv_mem_rationalHomSet φ W hβ₀
    have h2 := WeierstrassCurve.comp_mem_rationalHomSet (IsLocalRing.ResidueField B)
      (E'.map (IsLocalRing.residue B)) (W.map φ.toRingHom) (W.map φ.toRingHom)
      (vcAddEquiv_symm_mem_rationalHomSet hv') h1
    have h3 := WeierstrassCurve.comp_mem_rationalHomSet (IsLocalRing.ResidueField B)
      (E'.map (IsLocalRing.residue B)) (W.map φ.toRingHom) (E'.map (IsLocalRing.residue B))
      h2 (vcAddEquiv_mem_rationalHomSet hv')
    exact h3
  have hβtchar : βt.comp βt + (m : ℤ) • AddMonoidHom.id _ = s • βt := conj_charPoly Tr hchar

  obtain ⟨φ', hφ'ker, hφ'⟩ :=
    (E'.map B.subtype).exists_veluPointHom_oddOrderSummingSet_of_addOrderOf_eq_two_mul_add_one
      n hmΩ Q' hQ'
  haveI hVell : ((E'.map B.subtype).veluQuotient ((E'.map B.subtype).oddOrderSummingSet Q' n)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (veluQuotient_oddOrderSummingSet_discriminant_ne_zero_of_addOrderOf_eq
      (E'.map B.subtype) n Q' hQ')⟩
  obtain ⟨hφ'rat, hφ'fac⟩ :=
    (E'.map B.subtype).veluPointHom_mem_rationalHomSet_and_exists_mem_rationalHomSet_comp_eq
      n Q' hQ' φ' hφ'ker hφ'
  let eγ : ((E'.map B.subtype).veluQuotient ((E'.map B.subtype).oddOrderSummingSet Q' n)).toAffine.Point ≃+
      (E'.map B.subtype).toAffine.Point := vcAddEquiv hγ
  have heγrat := vcAddEquiv_mem_rationalHomSet hγ
  have heγsymmrat := vcAddEquiv_symm_mem_rationalHomSet hγ
  let β' : (E'.map B.subtype).toAffine.Point →+ (E'.map B.subtype).toAffine.Point :=
    (eγ : _ →+ _).comp φ'
  have hβ'apply : ∀ P, β' P = eγ (φ' P) := fun P => rfl
  have hβ'rat : β' ∈ rationalHomSet Ω (E'.map B.subtype) (E'.map B.subtype) :=
    WeierstrassCurve.comp_mem_rationalHomSet Ω (E'.map B.subtype) _ (E'.map B.subtype) hφ'rat heγrat

  have hmid : ((m : ℤ) • AddMonoidHom.id (E'.map B.subtype).toAffine.Point) ∈
      rationalHomSet Ω (E'.map B.subtype) (E'.map B.subtype) := zsmul_id_mem_rationalHomSet _ (m : ℤ)
  have hmQ' : ((m : ℤ) • AddMonoidHom.id (E'.map B.subtype).toAffine.Point) Q' = 0 := by
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
    rw [natCast_zsmul, hmn, ← hQ', addOrderOf_nsmul_eq_zero]
  obtain ⟨ψ', hψ'rat, hψ'fac⟩ := hφ'fac (E'.map B.subtype) _ hmid hmQ'
  let ψ : ((E'.map B.subtype).veluQuotient ((E'.map B.subtype).oddOrderSummingSet Q' n)).toAffine.Point →+
      (E'.map B.subtype).toAffine.Point := ψ'
  have hψφ : ∀ P, ψ (φ' P) = (m : ℤ) • P := fun P => by
    have := DFunLike.congr_fun hψ'fac P
    first | simpa using this.symm | exact this.symm | (simp only [AddMonoidHom.comp_apply] at this; exact this.symm)
  have hφ'ne : φ' ≠ 0 := by
    intro h0
    obtain ⟨P, hP⟩ := exists_zsmul_ne_zero (E'.map B.subtype) hm0
    have hPker : P ∈ φ'.ker := by rw [h0]; exact AddMonoidHom.mem_ker.mpr rfl
    rw [hφ'ker] at hPker
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hPker
    apply hP
    rw [smul_comm, natCast_zsmul, hmn, ← hQ', addOrderOf_nsmul_eq_zero, zsmul_zero]
  have hφ'surj : Function.Surjective φ' :=
    WeierstrassCurve.surjective_of_mem_rationalHomSet Ω hφ'rat hφ'ne
  have hφψ : ∀ X, φ' (ψ X) = (m : ℤ) • X := fun X => by
    obtain ⟨P, rfl⟩ := hφ'surj X
    rw [hψφ, map_zsmul]
  let βd : (E'.map B.subtype).toAffine.Point →+ (E'.map B.subtype).toAffine.Point :=
    ψ.comp (eγ.symm : _ →+ _)
  have hβdrat : βd ∈ rationalHomSet Ω (E'.map B.subtype) (E'.map B.subtype) :=
    WeierstrassCurve.comp_mem_rationalHomSet Ω (E'.map B.subtype) _ (E'.map B.subtype) heγsymmrat hψ'rat
  have hβ'βd : ∀ X, β' (βd X) = (m : ℤ) • X := fun X => by
    change eγ (φ' (ψ (eγ.symm X))) = _
    rw [hφψ, map_zsmul, AddEquiv.apply_symm_apply]
  have hβdβ' : ∀ P, βd (β' P) = (m : ℤ) • P := fun P => by
    change ψ (eγ.symm (eγ (φ' P))) = _
    rw [AddEquiv.symm_apply_apply, hψφ]

  obtain ⟨ν', hνrat, hνred, -⟩ :=
    WeierstrassCurve.exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom E' E' hΔ' hΔ' hβ'rat
  obtain ⟨νd', hνdrat, hνdred, -⟩ :=
    WeierstrassCurve.exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom E' E' hΔ' hΔ' hβdrat
  let ν : (E'.map (IsLocalRing.residue B)).toAffine.Point →+ (E'.map (IsLocalRing.residue B)).toAffine.Point := ν'
  let νd : (E'.map (IsLocalRing.residue B)).toAffine.Point →+ (E'.map (IsLocalRing.residue B)).toAffine.Point := νd'
  have hνapply : ∀ P, ν (WeierstrassCurve.reduceHom hΔ' P) = WeierstrassCurve.reduceHom hΔ' (β' P) :=
    fun P => (DFunLike.congr_fun hνred P).symm
  have hνdapply : ∀ P, νd (WeierstrassCurve.reduceHom hΔ' P) = WeierstrassCurve.reduceHom hΔ' (βd P) :=
    fun P => (DFunLike.congr_fun hνdred P).symm

  have hredsurj : Function.Surjective (WeierstrassCurve.reduceHom hΔ') :=
    WeierstrassCurve.reduceHom_surjective_of_henselianLocalRing hΔ'
  have hννd : ν.comp νd = (m : ℤ) • AddMonoidHom.id _ := by
    ext X
    obtain ⟨P, rfl⟩ := hredsurj X
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [hνdapply, hνapply, hβ'βd, map_zsmul]
    rfl
  have hνdν : νd.comp ν = (m : ℤ) • AddMonoidHom.id _ := by
    ext X
    obtain ⟨P, rfl⟩ := hredsurj X
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [hνapply, hνdapply, hβdβ', map_zsmul]
    rfl

  have hTrQ₀ : Tr Q₀ = WeierstrassCurve.reduceHom hΔ' Q' := by
    change e₁ (mapEquiv φ W Q₀) = _
    rw [DeuringTransport.mapEquiv_apply, hQ'red]
    exact (Affine.Point.equivOfVariableChangeEq hv').apply_symm_apply _
  have hmemTr : ∀ P : W.toAffine.Point, Tr P ∈ AddSubgroup.zmultiples (Tr Q₀) ↔
      P ∈ AddSubgroup.zmultiples Q₀ := by
    intro P
    constructor
    · intro h
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      rw [← map_zsmul] at hj
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨j, Tr.injective hj⟩
    · intro h
      obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      rw [map_zsmul]
      exact AddSubgroup.zsmul_mem_zmultiples _ j
  have hkerβt : βt.ker = AddSubgroup.zmultiples (WeierstrassCurve.reduceHom hΔ' Q') := by
    ext X
    obtain ⟨P, rfl⟩ := Tr.surjective X
    rw [mem_ker_conj_iff, AddEquiv.symm_apply_apply, hkerβ, ← hTrQ₀, hmemTr]
  have hνQ' : ν (WeierstrassCurve.reduceHom hΔ' Q') = 0 := by
    rw [hνapply, hβ'apply]
    have : φ' Q' = 0 := by
      rw [← AddMonoidHom.mem_ker, hφ'ker]; exact AddSubgroup.mem_zmultiples Q'
    rw [this, map_zero, map_zero]
  have hker : βt.ker ≤ ν.ker := by
    rw [hkerβt, AddSubgroup.zmultiples_le]
    exact hνQ'

  have hker' : m ≤ Nat.card νd.ker := by

    have hcardT : Nat.card (Submodule.torsionBy ℤ (E'.map B.subtype).toAffine.Point (m : ℤ)) = m ^ 2 :=
      WeierstrassCurve.card_torsion_of_isAlgClosed (K := Ω) (E'.map B.subtype) hmΩ'
    have hkerβ' : β'.ker = AddSubgroup.zmultiples Q' := by
      rw [← hφ'ker]
      ext P
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hβ'apply, map_eq_zero_iff _ eγ.injective]
    have hQ'm : addOrderOf Q' = m := hQ'.trans hmn.symm
    have hX : Nat.card (β'.comp (Submodule.torsionBy ℤ (E'.map B.subtype).toAffine.Point
        (m : ℤ)).toAddSubgroup.subtype).range = m :=
      card_range_torsion β' hn0 Q' hQ'm hkerβ' hcardT
    set X := (β'.comp (Submodule.torsionBy ℤ (E'.map B.subtype).toAffine.Point
        (m : ℤ)).toAddSubgroup.subtype).range with hXdef

    have hcardTt : Nat.card (Submodule.torsionBy ℤ (E'.map (IsLocalRing.residue B)).toAffine.Point (m : ℤ))
        = m ^ 2 :=
      WeierstrassCurve.card_torsion_of_isAlgClosed (K := IsLocalRing.ResidueField B)
        (E'.map (IsLocalRing.residue B)) hmκ
    haveI : Finite (Submodule.torsionBy ℤ (E'.map (IsLocalRing.residue B)).toAffine.Point (m : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hcardTt]; exact pow_ne_zero 2 hn0)
    have hkerle : νd.ker ≤ (Submodule.torsionBy ℤ (E'.map (IsLocalRing.residue B)).toAffine.Point
        (m : ℤ)).toAddSubgroup := by
      intro X hX
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff]
      have := DFunLike.congr_fun hννd X
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, (AddMonoidHom.mem_ker).mp hX, map_zero] at this
      exact this.symm
    haveI : Finite νd.ker := Finite.of_injective _ (AddSubgroup.inclusion_injective hkerle)

    have hXtors : ∀ x : X, m • (x : (E'.map B.subtype).toAffine.Point) = 0 := by
      rintro ⟨x, hx⟩
      obtain ⟨⟨t, ht⟩, rfl⟩ := AddMonoidHom.mem_range.mp hx
      simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply]
      rw [← natCast_zsmul, ← map_zsmul]
      have ht' : (m : ℤ) • t = 0 := ht
      rw [ht', map_zero]
    have hXker : ∀ x : X, WeierstrassCurve.reduceHom hΔ' (x : (E'.map B.subtype).toAffine.Point) ∈ νd.ker := by
      rintro ⟨x, hx⟩
      obtain ⟨⟨t, ht⟩, rfl⟩ := AddMonoidHom.mem_range.mp hx
      rw [AddMonoidHom.mem_ker]
      simp only [AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply]
      rw [hνdapply, hβdβ']
      have ht' : (m : ℤ) • t = 0 := ht
      rw [ht', map_zero]
    let f : X → νd.ker := fun x => ⟨WeierstrassCurve.reduceHom hΔ' (x : (E'.map B.subtype).toAffine.Point), hXker x⟩
    have hf : Function.Injective f := by
      intro x₁ x₂ h12
      have h := congrArg Subtype.val h12
      exact Subtype.ext (WeierstrassCurve.eq_of_reduceHom_eq_of_nsmul_eq_zero hΔ' hmκ (hXtors x₁) (hXtors x₂) h)
    calc m = Nat.card X := hX.symm
      _ ≤ Nat.card νd.ker := Nat.card_le_card_of_injective f hf

  obtain ⟨ε, hε, ε', hε', hε'ε, hεε', hνfac⟩ :=
    (E'.map (IsLocalRing.residue B)).exists_unit_rationalHomSet_comp_eq_of_ker_le_of_comp_eq_smul_id
      hβtrat s m hβtchar hirr hprim hmκ ⟨n, hn⟩ hνrat hνdrat hννd hνdν hker hker'
  let ε₀ : (E'.map (IsLocalRing.residue B)).toAffine.Point →+ (E'.map (IsLocalRing.residue B)).toAffine.Point := ε
  have hνε : ∀ X, ν X = ε₀ (βt X) := fun X => by
    have := DFunLike.congr_fun hνfac X
    exact this

  have hβ₀ne : β₀ ≠ 0 := by
    intro h0
    obtain ⟨P, hP⟩ := exists_zsmul_ne_zero W hm0
    have := DFunLike.congr_fun hchar P
    simp only [h0, AddMonoidHom.add_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.zero_apply, zero_add, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, smul_zero] at this
    exact hP this
  have hβtne : βt ≠ 0 := by
    intro h0
    apply hβ₀ne
    ext P
    have := hβt_apply P
    rw [h0, AddMonoidHom.zero_apply] at this
    have h' : β₀ P = 0 := Tr.injective (by rw [← this, map_zero])
    rw [h', AddMonoidHom.zero_apply]
  have hβtsurj : Function.Surjective βt :=
    WeierstrassCurve.surjective_of_mem_rationalHomSet (IsLocalRing.ResidueField B) hβtrat hβtne
  have hmredQ' : (m : ℤ) • WeierstrassCurve.reduceHom hΔ' Q' = 0 := by
    rw [← map_zsmul, natCast_zsmul, hmn, ← hQ', addOrderOf_nsmul_eq_zero, map_zero]
  have hεfix : ∀ T : (E'.map (IsLocalRing.residue B)).toAffine.Point, (ℓ : ℤ) • T = 0 → ε₀ T = T := by
    intro T hT
    by_cases hT0 : T = 0
    · rw [hT0, map_zero]
    obtain ⟨Pt, hPt⟩ := hβtsurj T

    have hPtnot : Pt ∉ AddSubgroup.zmultiples (WeierstrassCurve.reduceHom hΔ' Q') := by
      intro hmem
      rw [← hkerβt] at hmem
      exact hT0 (hPt ▸ ((AddMonoidHom.mem_ker).mp hmem))
    have hℓPt : (ℓ : ℤ) • Pt ∈ AddSubgroup.zmultiples (WeierstrassCurve.reduceHom hΔ' Q') := by
      rw [← hkerβt, AddMonoidHom.mem_ker, map_zsmul, hPt, hT]
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hℓPt

    have hℓmκ : ((ℓ * m : ℕ) : IsLocalRing.ResidueField B) ≠ 0 := by
      rw [Nat.cast_mul]; exact mul_ne_zero hℓκ hmκ
    have hPttors : (ℓ * m) • Pt = 0 := by
      have e : (ℓ * m) • Pt = (m : ℤ) • ((ℓ : ℤ) • Pt) := by
        rw [← natCast_zsmul, Nat.cast_mul, mul_comm, mul_zsmul]
      rw [e]
      change (m : ℤ) • ((ℓ : ℤ) • Pt) = 0
      rw [← hj, smul_comm, hmredQ', zsmul_zero]
    obtain ⟨P', hP'tors, hP'red⟩ := exists_torsion_lift hΔ' hℓmκ Pt hPttors

    have hℓP' : (ℓ : ℤ) • P' ∈ AddSubgroup.zmultiples Q' := by
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨j, ?_⟩
      refine WeierstrassCurve.eq_of_reduceHom_eq_of_nsmul_eq_zero hΔ' hmκ (N := m) ?_ ?_ ?_
      · rw [smul_comm, hmn, ← hQ', addOrderOf_nsmul_eq_zero, zsmul_zero]
      · have e : (ℓ : ℤ) • (m • P') = (ℓ * m) • P' := by
          rw [← natCast_zsmul P' m, smul_smul, ← Nat.cast_mul, natCast_zsmul]
        rw [smul_comm, e, hP'tors]
      · rw [map_zsmul, map_zsmul, hP'red, hj]

    set Pb := Tr.symm Pt with hPbdef
    have hTrPb : Tr Pb = Pt := Tr.apply_symm_apply Pt
    have hPbnot : Pb ∉ AddSubgroup.zmultiples Q₀ := by
      rw [← hmemTr, hTrPb, hTrQ₀]; exact hPtnot
    have hℓPb : (ℓ : ℤ) • Pb ∈ AddSubgroup.zmultiples Q₀ := by
      rw [← hmemTr, map_zsmul, hTrPb, hTrQ₀]; exact hℓPt
    have hP'ne : P' ≠ 0 := by
      intro h0; apply hT0
      rw [← hPt, ← hP'red, h0, map_zero, map_zero]
    have hPbne : Pb ≠ 0 := by
      intro h0; apply hT0
      rw [← hPt, ← hTrPb, h0, map_zero, map_zero]
    have hP'not : P' ∉ AddSubgroup.zmultiples Q' := by
      intro hmem
      obtain ⟨i, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      apply hPtnot
      rw [← hP'red, map_zsmul]
      exact AddSubgroup.zsmul_mem_zmultiples _ i
    rcases hPb : Pb with _ | ⟨x, y, hxy⟩
    · exact absurd hPb hPbne
    rcases hP'c : P' with _ | ⟨x', y', hxy'⟩
    · exact absurd hP'c hP'ne
    rw [hPb] at hPbnot hℓPb hTrPb
    rw [hP'c] at hP'not hP'red hℓP'

    have hrel : WeierstrassCurve.ratPointHom φ.toRingHom (.some x y hxy) =
        (WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hv').symm
          (WeierstrassCurve.reduceHom hΔ' (.some x' y' hxy')) := by
      rw [hP'red, ← hTrPb]
      change _ = e₁.symm (e₁ (mapEquiv φ W _))
      rw [AddEquiv.symm_apply_apply]
      rfl
    obtain ⟨h'', h₀'', HEQ⟩ := HMS x' y' hxy' x y hxy hℓPb hPbnot hℓP' hrel

    obtain ⟨h₁, e₁'⟩ := hφb x y hxy hPbnot
    have hL : WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hγ₀
        (.some _ _ h₀'') = β₀ (.some x y hxy) := by
      rw [hβ₀fac, e₁']
    obtain ⟨h₂, e₂'⟩ := hφ' x' y' hxy' hP'not
    have hR : WeierstrassCurve.Affine.Point.equivOfVariableChangeEq hγ (.some _ _ h'') =
        β' (.some x' y' hxy') := by
      rw [hβ'apply, e₂']
      rfl
    rw [hL, hR] at HEQ

    have HEQ' : Tr (β₀ (.some x y hxy)) = WeierstrassCurve.reduceHom hΔ' (β' (.some x' y' hxy')) := by
      change e₁ (mapEquiv φ W (β₀ _)) = _
      rw [DeuringTransport.mapEquiv_apply, HEQ]
      exact (Affine.Point.equivOfVariableChangeEq hv').apply_symm_apply _
    rw [← hβt_apply, hTrPb, hPt, ← hνapply, hP'red, hνε, hPt] at HEQ'
    exact HEQ'.symm

  have hsign : ∃ σ : ℤ, σ * σ = 1 ∧ ∀ X, ν X = σ • βt X := by
    rcases hℓ23 with rfl | rfl
    · have h2κ : (2 : IsLocalRing.ResidueField B) ≠ 0 := by exact_mod_cast hℓκ
      rcases (E'.map (IsLocalRing.residue B)).eq_id_or_eq_neg_id_of_comp_eq_id_of_forall_two_torsion_apply_eq_self
          (IsLocalRing.ResidueField B) h2κ hε hε' hε'ε hεε' (fun P hP => hεfix P (by exact_mod_cast hP))
        with h1 | h1
      · refine ⟨1, by norm_num, fun X => ?_⟩
        rw [hνε, one_zsmul]
        exact DFunLike.congr_fun h1 (βt X)
      · refine ⟨-1, by norm_num, fun X => ?_⟩
        rw [hνε, neg_one_zsmul]
        exact DFunLike.congr_fun h1 (βt X)
    · have h3κ : ((3 : ℕ) : IsLocalRing.ResidueField B) ≠ 0 := hℓκ
      have h1 := (E'.map (IsLocalRing.residue B)).eq_id_of_comp_eq_id_of_forall_torsion_apply_eq_self
          (IsLocalRing.ResidueField B) (N := 3) le_rfl h3κ hε hε' hε'ε hεε' (fun P hP => hεfix P hP)
      refine ⟨1, by norm_num, fun X => ?_⟩
      rw [hνε, one_zsmul]
      exact DFunLike.congr_fun h1 (βt X)
  obtain ⟨σ, hσσ, hνσ⟩ := hsign

  have halg : IsAlgebraic ℚ (E'.map B.subtype).j :=
    isAlgebraic_j_of_smul_eq_veluQuotient (E'.map B.subtype) n hsq' Q' hQ' γ hγ

  refine ⟨E', hE', hΔ', halg, v', hv', σ • β', zsmul_mem_rationalHomSet hβ'rat σ, ?_⟩
  intro Q P₀ hQP
  have hTrP₀ : Tr P₀ = WeierstrassCurve.reduceHom hΔ' Q := by
    change e₁ (mapEquiv φ W P₀) = _
    rw [DeuringTransport.mapEquiv_apply, hQP]
    exact (Affine.Point.equivOfVariableChangeEq hv').apply_symm_apply _
  have key : Tr (β₀ P₀) = WeierstrassCurve.reduceHom hΔ' ((σ • β') Q) := by
    rw [AddMonoidHom.smul_apply, map_zsmul, ← hνapply, ← hTrP₀, hνσ, smul_smul, hσσ, one_zsmul,
      hβt_apply]
  have key' : mapEquiv φ W (β₀ P₀) = e₁.symm (WeierstrassCurve.reduceHom hΔ' ((σ • β') Q)) := by
    rw [← key]
    change _ = e₁.symm (e₁ _)
    rw [AddEquiv.symm_apply_apply]
    rfl
  exact key'


end DeuringLocal

end WeierstrassCurve

end P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul
