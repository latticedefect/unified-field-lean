import Vendor.FLT.P2M.Sol.S_WeierstrassCurve_exists_valuationSubring_lift_variableChange_veluQuotient_apply_twoTorsion_eq_of_smul_eq_veluQuotient

/-!
# FLT's marked two-torsion lift at a given place

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

FLT's `exists_valuationSubring_lift_variableChange_veluQuotient_apply_twoTorsion_eq_of_smul_eq_veluQuotient` produces its
valuation ring `B ⊂ Ω` from `WittVector.exists_valuationSubring_residueField_equiv_of_isAlgebraic p k Ω`, which depends
only on `p`, `k` and `Ω`, never on the curve. Here:

* `RH.DeuringCount.wittToΩ`: the ring map `W(k) → Frac W(k) → Ω`;
* **`RH.DeuringCount.exists_fixedPlace`**: a valuation subring `V ⊂ Ω` containing `W(k)`, dominating it, with
  `φ : k ≃ κ(V)`, `φ(a₀) = res(a)`: FLT's theorem, stated with the ring map explicit;
* **`main_at`**: FLT's proof (`DeuringMarkedLift.main`) with the place `(V, φ)` given instead of produced: the lift
  `E'` is over that `V` with that `φ`. The proof is FLT's, line for line, except the one `obtain` of the place.

The options below are the FLT file's own (`maxHeartbeats 4000000`, `synthInstance.maxHeartbeats 400000`,
`backward.isDefEq.respectTransparency.types false`, and its `attribute [-instance]`/`[-simp]` lines), kept so the
copied proof elaborates as it did there.
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

noncomputable section

namespace RH.DeuringCount

/-- The ring map `W(k) → Frac W(k) → Ω`. -/
abbrev wittToΩ (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (Ω : Type) [CommRing Ω]
    [Algebra (FractionRing (WittVector p k)) Ω] : WittVector p k →+* Ω :=
  (algebraMap (FractionRing (WittVector p k)) Ω).comp (algebraMap (WittVector p k) (FractionRing (WittVector p k)))

end RH.DeuringCount

end

namespace P2MW.S_WeierstrassCurve_exists_valuationSubring_lift_variableChange_veluQuotient_apply_twoTorsion_eq_of_smul_eq_veluQuotient
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup ModularCurve.PhiGen.instNeZeroPhiGenCosetA WeierstrassCurve.Affine.instIsScalarTowerPolynomialRatFuncFunctionField_vendor WeierstrassCurve.Affine.instAlgebraRatFuncFunctionField_vendor WeierstrassCurve.Affine.instIsScalarTowerRatFuncFunctionField_vendor AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation WeierstrassCurve.Affine.CoordinateRing.moduleFinite WeierstrassCurve.Affine.instDecidableEqFunctionField WeierstrassCurve.Affine.CoordinateRing.isIntegral AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors -- PORT: anonymous instance names follow the module root (Definitions -> Vendor)
attribute [-instance] AlgebraicCurve.IsCurveOver.instFiniteResidue WeierstrassCurve.instIsEllipticBaseChange WeierstrassCurve.Univ.Affine.instAddGroupPointFieldBaseChangeMvPolynomialCoeffIntCurve WeierstrassCurve.Univ.instIsEllipticFieldPointedCurve WeierstrassCurve.Univ.instCommRingPoly
attribute [-simp] ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jqN_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jq_neg_one ModularCurve.constantCoeff_jNumQ WeierstrassCurve.Affine.IsogenyEndDatum.mk.injEq WeierstrassCurve.Affine.IsogenyHomDatum.mk.sizeOf_spec WeierstrassCurve.Affine.IsogenyHomDatum.mk.injEq WeierstrassCurve.Affine.IsogenyEndDatum.mk.sizeOf_spec AlgebraicCurve.Pic0.coe_pushforwardAlongDegZero WeierstrassCurve.Affine.pointMapOfPushforward_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom
attribute [-simp] AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul WeierstrassCurve.Affine.pointClass_zero WeierstrassCurve.Affine.pic0ToPoint_pointClass WeierstrassCurve.Affine.deg_placeOfPoint WeierstrassCurve.Affine.coe_pointDivisor WeierstrassCurve.Affine.pointEquivPlace_symm_placeOfPoint WeierstrassCurve.Affine.pointEquivPlace_apply WeierstrassCurve.Affine.genusOnePic0Equiv_symm_apply WeierstrassCurve.Affine.pointDivisor_zero WeierstrassCurve.Affine.pic0ToPoint_mk WeierstrassCurve.Affine.divisorSum_single WeierstrassCurve.Affine.genusOnePic0Equiv_apply ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single
attribute [-simp] ModularCurve.evalAtJqN_X ModularCurve.qTwistFun_coeff ModularCurve.swapBivar_C_X ModularCurve.PhiGen.cosetA_succ ModularCurve.qTwist_coeff ModularCurve.PhiGen.cosetB_zero ModularCurve.PhiGen.cosetA_zero ModularCurve.qTwist_single ModularCurve.swapBivar_X ModularCurve.aeval_toRingHom_X ModularCurve.PhiGen.cosetB_succ ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL PeriodPair.weierstrassCurve_a₆ PeriodPair.weierstrassCurve_a₃ PeriodPair.weierstrassCurve_a₁ PeriodPair.ofTau_ω₂ PeriodPair.scale_ω₂ PeriodPair.ofTau_ω₁ PeriodPair.toPoint_zero PeriodPair.toPoint_of_mem PeriodPair.weierstrassCurve_a₂ PeriodPair.ofTau_lattice PeriodPair.scale_ω₁ PeriodPair.weierstrassCurve_a₄ WeierstrassCurve.Affine.ratFuncToFunctionField_algebraMap AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint WeierstrassCurve.Affine.pointHom_mk_C_C WeierstrassCurve.Affine.Point.yc_some WeierstrassCurve.Affine.Point.xc_some WeierstrassCurve.Affine.pointPull_algebraMap WeierstrassCurve.Affine.pointHom_mk_C_X WeierstrassCurve.Affine.pointHom_mk_Y WeierstrassCurve.Affine.placeOf_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jqNModC_one ModularCurve.reduceModBivar_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceModBivar_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jqNMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply
attribute [-simp] ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd compl₂EDSAux_neg_two compl₂EDSAux_zero WeierstrassCurve.ωe_zero WeierstrassCurve.Univ.pointedCurve_a₁ WeierstrassCurve.Univ.polyToField_polynomial WeierstrassCurve.Coeff.A₁.sizeOf_spec compl₂EDS_zero compl₂EDS_one WeierstrassCurve.Univ.Affine.smulY_zero Param.C.sizeOf_spec EllSequence.redInvarDenom_zero compl₂EDSAux_two compl₂EDSAux_neg_one compl₂EDSAux_one WeierstrassCurve.Coeff.A₆.sizeOf_spec WeierstrassCurve.ψc_neg WeierstrassCurve.Univ.Affine.smulY_one WeierstrassCurve.Univ.Affine.smulX_one WeierstrassCurve.Coeff.A₂.sizeOf_spec WeierstrassCurve.Univ.pointedCurve_a₄ compl₂EDS_neg WeierstrassCurve.Univ.pointedCurve_a₃ EllSequence.redInvarDenom_two WeierstrassCurve.Univ.pointedCurve_a₆ Param.D.sizeOf_spec WeierstrassCurve.ωe_one WeierstrassCurve.Univ.Affine.smulX_zero WeierstrassCurve.Coeff.A₃.sizeOf_spec EllSequence.redInvarDenom_one WeierstrassCurve.Coeff.A₄.sizeOf_spec WeierstrassCurve.Univ.pointedCurve_a₂ Param.B.sizeOf_spec compl₂EDS_two WeierstrassCurve.veluY_empty WeierstrassCurve.Universal.halveX_zero WeierstrassCurve.Universal.specialize_X_one WeierstrassCurve.Universal.coeff_halve WeierstrassCurve.Universal.specialize_X_two
attribute [-simp] WeierstrassCurve.Universal.halveCoeff_zero WeierstrassCurve.Universal.specialize_X_four WeierstrassCurve.Universal.coeff_halveX WeierstrassCurve.Universal.specialize_X_three WeierstrassCurve.Universal.specialize_X_zero

set_option autoImplicit false

open Polynomial IsLocalRing

namespace WeierstrassCurve
p2m_open "WeierstrassCurve"

namespace DeuringMarkedLift

/-- **A place of `Ω` over `W(k)`, as FLT's lifting uses it**: `V ⊃ W(k)` dominating it, `φ : k ≃ κ(V)` with
`φ(a₀) = res(a)`. FLT's `WittVector.exists_valuationSubring_residueField_equiv_of_isAlgebraic` with the ring map explicit. -/
theorem _root_.RH.DeuringCount.exists_fixedPlace (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    [CharP k p] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra (FractionRing (WittVector p k)) Ω]
    [Algebra.IsAlgebraic (FractionRing (WittVector p k)) Ω] :
    ∃ (V : ValuationSubring Ω) (hV : ∀ a : WittVector p k, RH.DeuringCount.wittToΩ p k Ω a ∈ V)
      (φ : k ≃+* ResidueField V),
      (∀ a ∈ maximalIdeal (WittVector p k), RH.DeuringCount.wittToΩ p k Ω a ∈ V.nonunits) ∧
        ∀ a : WittVector p k, φ (a.coeff 0) = residue V ⟨RH.DeuringCount.wittToΩ p k Ω a, hV a⟩ := by
  haveI : CharZero (WittVector p k) := charZero_wittVector p k
  letI : Algebra (WittVector p k) Ω :=
    ((algebraMap (FractionRing (WittVector p k)) Ω).comp
      (algebraMap (WittVector p k) (FractionRing (WittVector p k)))).toAlgebra
  haveI : IsScalarTower (WittVector p k) (FractionRing (WittVector p k)) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have halg_inj : Function.Injective (algebraMap (WittVector p k) Ω) :=
    (algebraMap (FractionRing (WittVector p k)) Ω).injective.comp
      (IsFractionRing.injective (WittVector p k) (FractionRing (WittVector p k)))
  haveI : FaithfulSMul (WittVector p k) Ω :=
    (faithfulSMul_iff_algebraMap_injective (WittVector p k) Ω).mpr halg_inj
  haveI : Algebra.IsAlgebraic (WittVector p k) Ω :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (WittVector p k))).mpr inferInstance
  exact WittVector.exists_valuationSubring_residueField_equiv_of_isAlgebraic p k Ω

open scoped Classical in
/-- **FLT's marked two-torsion lift at the given place `(V, φ)`** (FLT's `DeuringMarkedLift.main`, with the place
given). -/
theorem main_at (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] [DecidableEq k]
    (h2 : (2 : k) ≠ 0)
    (W : WeierstrassCurve k) [W.IsElliptic] (n : ℕ) (hm : ((2 * n + 1 : ℕ) : k) ≠ 0)
    (hsq : ¬ IsSquare (2 * n + 1)) (Q₀ : W.toAffine.Point) (hQ₀ : addOrderOf Q₀ = 2 * n + 1)
    (γ₀ : VariableChange k)
    (hγ₀ : γ₀ • W = W.veluQuotient (W.oddOrderSummingSet Q₀ n))
    {x₁ y₁ x₂ y₂ : k} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hP₁ : (2 : ℤ) • (Affine.Point.some x₁ y₁ h₁) = 0)
    (hP₂ : (2 : ℤ) • (Affine.Point.some x₂ y₂ h₂) = 0)
    (hx : x₁ ≠ x₂)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra (FractionRing (WittVector p k)) Ω]
    [Algebra.IsAlgebraic (FractionRing (WittVector p k)) Ω]
    (V : ValuationSubring Ω) (hV : ∀ a : WittVector p k, RH.DeuringCount.wittToΩ p k Ω a ∈ V)
    (φ : k ≃+* ResidueField V)
    (hdom : ∀ a ∈ maximalIdeal (WittVector p k), RH.DeuringCount.wittToΩ p k Ω a ∈ V.nonunits)
    (hφ : ∀ a : WittVector p k, φ (a.coeff 0) = residue V ⟨RH.DeuringCount.wittToΩ p k Ω a, hV a⟩) :
    ∃ (E' : WeierstrassCurve V)
      (_ : E'.IsElliptic) (hΔ' : (E'.map (residue V)).Δ ≠ 0)
      (hv' : (1 : VariableChange (ResidueField V)) • E'.map (residue V) = W.map φ.toRingHom)
      (Q' : (E'.map V.subtype).toAffine.Point) (_ : addOrderOf Q' = 2 * n + 1)
      (_ : ratPointHom φ.toRingHom Q₀ =
        (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' Q'))
      (γ : VariableChange Ω)
      (hγ : γ • E'.map V.subtype =
        (E'.map V.subtype).veluQuotient ((E'.map V.subtype).oddOrderSummingSet Q' n))
      (e₁ e₂ : V) (t₁ t₂ : Ω)
      (hT₁ : (E'.map V.subtype).toAffine.Nonsingular e₁ t₁)
      (hT₂ : (E'.map V.subtype).toAffine.Nonsingular e₂ t₂)
      (e'₁ e'₂ : V) (t'₁ t'₂ : Ω)
      (hT'₁ : ((E'.map V.subtype).veluQuotient
        ((E'.map V.subtype).oddOrderSummingSet Q' n)).toAffine.Nonsingular e'₁ t'₁)
      (hT'₂ : ((E'.map V.subtype).veluQuotient
        ((E'.map V.subtype).oddOrderSummingSet Q' n)).toAffine.Nonsingular e'₂ t'₂),
      (2 : ℤ) • Affine.Point.some _ _ hT₁ = 0 ∧ (2 : ℤ) • Affine.Point.some _ _ hT₂ = 0 ∧
      ratPointHom φ.toRingHom (.some x₁ y₁ h₁) =
        (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' (.some _ _ hT₁)) ∧
      ratPointHom φ.toRingHom (.some x₂ y₂ h₂) =
        (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' (.some _ _ hT₂)) ∧
      Affine.Point.equivOfVariableChangeEq hγ (.some _ _ hT'₁) = .some _ _ hT₁ ∧
      Affine.Point.equivOfVariableChangeEq hγ (.some _ _ hT'₂) = .some _ _ hT₂ ∧
      residue V e'₁ = φ (Affine.vcXInv γ₀ x₁) ∧ residue V e'₂ = φ (Affine.vcXInv γ₀ x₂) := by
  classical

  haveI : CharZero (WittVector p k) := charZero_wittVector p k
  let π : WittVector p k →+* k := WittVector.constantCoeff
  have hπ : Function.Surjective π := WittVector.constantCoeff_surjective p
  have hkerπ : RingHom.ker π = Ideal.span {(p : WittVector p k)} := WittVector.ker_constantCoeff
  haveI : IsAdicComplete (RingHom.ker π) (WittVector p k) := by rw [hkerπ]; infer_instance
  have hmax : maximalIdeal (WittVector p k) = RingHom.ker π := by
    rw [hkerπ]
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
      (WittVector.irreducible (p := p))
  haveI : IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) := by
    rw [hmax]; infer_instance

  letI : Algebra (WittVector p k) Ω :=
    ((algebraMap (FractionRing (WittVector p k)) Ω).comp
      (algebraMap (WittVector p k) (FractionRing (WittVector p k)))).toAlgebra
  haveI : IsScalarTower (WittVector p k) (FractionRing (WittVector p k)) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have halg_inj : Function.Injective (algebraMap (WittVector p k) Ω) :=
    (algebraMap (FractionRing (WittVector p k)) Ω).injective.comp
      (IsFractionRing.injective (WittVector p k) (FractionRing (WittVector p k)))
  haveI : FaithfulSMul (WittVector p k) Ω :=
    (faithfulSMul_iff_algebraMap_injective (WittVector p k) Ω).mpr halg_inj
  haveI : Algebra.IsAlgebraic (WittVector p k) Ω :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (WittVector p k))).mpr inferInstance
  obtain ⟨hV, hdom, hφ⟩ : ∃ hV : (∀ a : WittVector p k, algebraMap (WittVector p k) Ω a ∈ V),
      (∀ a ∈ maximalIdeal (WittVector p k), algebraMap (WittVector p k) Ω a ∈ V.nonunits) ∧
        ∀ a : WittVector p k, φ (a.coeff 0) = residue V ⟨algebraMap (WittVector p k) Ω a, hV a⟩ :=
    ⟨hV, hdom, hφ⟩
  haveI : HenselianLocalRing V := ValuationSubring.henselianLocalRing_of_isAlgClosed V
  haveI : IsAlgClosed (ResidueField V) := ValuationSubring.isAlgClosed_residueField V

  obtain ⟨E, hEell, hEW, hj, h, hh, hdvd, hmap, hE₁ell, e₁, e₂, e'₁, e'₂, he₁, he₂, he'₁, he'₂,
      he₁₀, he₂₀, he'₁₀, he'₂₀, hF0, hF⟩ :=
    exists_powerSeries_deformation_kohelQuotient_twoTorsion_legendreCross_of_smul_eq_veluQuotient
      π hπ h2 W n hm hsq Q₀ hQ₀ γ₀ hγ₀ h₁ h₂ hP₁ hP₂ hx
  subst hEW
  obtain ⟨FL, hFL_def⟩ : ∃ FL : PowerSeries (WittVector p k), FL =
      (-E.b₂ - 8 * e₁ - 4 * e₂) * (e'₂ - e'₁)
        - (-(E.kohelQuotient h).b₂ - 8 * e'₁ - 4 * e'₂) * (e₂ - e₁) := ⟨_, rfl⟩
  rw [← hFL_def] at hF0 hF

  have hFL0 : PowerSeries.constantCoeff FL ∈ maximalIdeal (WittVector p k) := by
    rw [hmax, RingHom.mem_ker]; exact hF0
  have hFL : PowerSeries.map (residue (WittVector p k)) FL ≠ 0 := by
    intro h0
    apply hF
    have hker : RingHom.ker (residue (WittVector p k)) ≤ RingHom.ker π := by
      rw [ker_residue, hmax]
    have hsurj : Function.Surjective (residue (WittVector p k)) := residue_surjective
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ResidueField (WittVector p k) →+* k, ψ.comp (residue _) = π :=
      ⟨(residue (WittVector p k)).liftOfRightInverse (Function.surjInv hsurj)
          (Function.rightInverse_surjInv hsurj) ⟨π, hker⟩,
        RingHom.ext fun x => (residue (WittVector p k)).liftOfRightInverse_comp_apply
          (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj) ⟨π, hker⟩ x⟩
    rw [← hψ, PowerSeries.map_comp, RingHom.comp_apply, h0, map_zero]
  obtain ⟨φsp, hφC, -, -, hφres, -, -, hφF⟩ :=
    PowerSeries.exists_ringHom_valuationSubring_map_eq_zero_of_constantCoeff_mem_maximalIdeal
      FL hFL0 hFL V hV hdom

  have hcomp : (residue V).comp φsp =
      φ.toRingHom.comp (π.comp (PowerSeries.constantCoeff (R := WittVector p k))) := by
    ext G
    rw [RingHom.comp_apply, RingHom.comp_apply, hφres G, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have e1 : φsp (PowerSeries.C (PowerSeries.constantCoeff G)) =
        ⟨algebraMap (WittVector p k) Ω (PowerSeries.constantCoeff G), hV _⟩ := Subtype.ext (hφC _)
    rw [e1, ← hφ]
    rfl
  rw [hFL_def] at hφF

  have hx' : Affine.vcXInv γ₀ x₁ ≠ Affine.vcXInv γ₀ x₂ := by
    intro h12
    apply hx
    rw [← Affine.vcX_vcXInv (C := γ₀) x₁, ← Affine.vcX_vcXInv (C := γ₀) x₂]
    exact congrArg _ h12
  obtain ⟨hΔ', hv', Q', hQ'ord, hRQ, γ, hγ, t₁, t₂, hT₁, hT₂, t'₁, t'₂, hT'₁, hT'₂, h2T₁, h2T₂,
      hR₁, hR₂, hγ₁, hγ₂, hr₁, hr₂⟩ :=
    specialise π h2 E n hm Q₀ hQ₀ hh hdvd hmap h₁ h₂ hP₁ hP₂ hx hx' he₁ he₂ he'₁ he'₂
      he₁₀ he₂₀ he'₁₀ he'₂₀ V φ φsp hcomp hφF
  exact ⟨E.map φsp, inferInstance, hΔ', hv', Q', hQ'ord, hRQ, γ, hγ, φsp e₁, φsp e₂, t₁, t₂,
    hT₁, hT₂, φsp e'₁, φsp e'₂, t'₁, t'₂, hT'₁, hT'₂, h2T₁, h2T₂, hR₁, hR₂, hγ₁, hγ₂, hr₁, hr₂⟩


end DeuringMarkedLift

end WeierstrassCurve

end P2MW.S_WeierstrassCurve_exists_valuationSubring_lift_variableChange_veluQuotient_apply_twoTorsion_eq_of_smul_eq_veluQuotient
