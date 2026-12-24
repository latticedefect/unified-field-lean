import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_LevelOneGlueData
import Vendor.FLT.Definitions.Def_ModularCurve_SpecializeModuli
import Vendor.P2M.Definitions.Def_AlgebraicCurve_RatFuncPlaceInfty
import Vendor.FLT.Definitions.Def_ModularCurve_AtkinLehner
import Vendor.FLT.Theorems.Thm_ModularCurve_PlaceSpecialization_redFst_eq_placeInfty_of_forall_ord_le_zero
import Vendor.FLT.Theorems.Thm_ModularCurve_ord_cuspInftyBar_coeffEmb_jq
import P2M.Util
namespace P2MW.S_ModularCurve_PlaceSpecialization_redFst_cuspInftyBar
-- PORT: removed instNontrivialSubtypeUnitsWithZeroMultip…: in Vendor/P2M's copy of Def_AlgebraicCurve_RatFuncPlaceInfty this fact is the theorem nontrivial_valueGroup_inftyValuation, not an instance (and: PORT: anonymous instance names follow the module root (Definitions -> Vendor))
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

open AlgebraicCurve IsLocalRing ModularCurve

theorem solution
    {q : ℕ} [Fact q.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
    {k : Type*} [Field k] [CharP k q] [DecidableEq (RatFunc k)] {red : A →+* k}
    {data : ModularPolynomialData q} {hKr : KroneckerCongruence q data}
    {hα : HeckeAlphaBarIntegral (AlgebraicClosure ℚ) 1 q} {hβ : HeckeBetaBarIntegral (AlgebraicClosure ℚ) 1 q}
    (P : PlaceSpecialization A q 1 data hKr k red hα hβ) :
    P.redFst (cuspInftyBar (1 * q)) = charLGeomPlaceEquiv k (AlgebraicCurve.RationalFunctionField.placeInfty k) := by
  refine P.redFst_eq_placeInfty_of_forall_ord_le_zero _ fun a => ?_
  by_contra hpos
  push_neg at hpos
  have hne : ((⟨coeffEmb (AlgebraicClosure ℚ) jq,
          coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ)
            (modularFunctionField_le_full (1 * q) (jq_mem (1 * q)))⟩ : modularFunctionFieldBar (1 * q))
      - algebraMap (AlgebraicClosure ℚ) (modularFunctionFieldBar (1 * q)) (a : AlgebraicClosure ℚ)) ≠ 0 := by
    intro h0
    rw [h0, Place.ord_zero] at hpos
    exact lt_irrefl _ hpos
  have hmem := Place.mem_of_ord_nonneg _ hne hpos.le
  have hj : (⟨coeffEmb (AlgebraicClosure ℚ) jq,
          coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ)
            (modularFunctionField_le_full (1 * q) (jq_mem (1 * q)))⟩ : modularFunctionFieldBar (1 * q)) ∈ (cuspInftyBar (1 * q)).toValuationSubring := by
    have := add_mem hmem ((cuspInftyBar (1 * q)).algebraMap_mem' (a : AlgebraicClosure ℚ))
    simpa using this
  have hord : (cuspInftyBar (1 * q)).ord (⟨coeffEmb (AlgebraicClosure ℚ) jq,
          coeffEmb_mem_laurentBaseChange (AlgebraicClosure ℚ)
            (modularFunctionField_le_full (1 * q) (jq_mem (1 * q)))⟩ : modularFunctionFieldBar (1 * q)) = -1 :=
    ord_cuspInftyBar_coeffEmb_jq (1 * q)
  have := Place.ord_nonneg_of_mem _ hj
  omega
